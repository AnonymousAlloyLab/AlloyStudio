package live;

import edu.mit.csail.sdg.alloy4.A4Reporter;
import edu.mit.csail.sdg.alloy4.Err;
import edu.mit.csail.sdg.alloy4.ErrorFatal;
import edu.mit.csail.sdg.ast.Func;
import edu.mit.csail.sdg.parser.CompModule;
import edu.mit.csail.sdg.parser.CompUtil;
import is.fivefivefive.CanDis.RawAstTrace;
import is.fivefivefive.CanDis.WorkBudget;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.List;

/** Compare both in-memory parser paths with the pinned Alloy file adapter. */
public final class ParserSourceMapSelfTest {
    private static int checks;
    public static void main(String[] args) throws Exception {
        compareParsers(Path.of(System.getProperty("java.io.tmpdir")));
        Path owned = Files.createTempDirectory("parser-owned-control-").toRealPath();
        WorkerSafety.begin(owned);
        int expected, count;
        try {
            expected = compareParsers(owned);
            try (var files = Files.list(owned)) {
                check(files.findAny().isEmpty(), "worker did not materialize parser inputs");
            }
        } finally {
            count = WorkerSafety.end();
            Files.delete(owned);
        }
        check(count == expected, "count every attempted parse, including invalid modules");
        checkWorkerLimit();
        System.out.println("ParserSourceMapSelfTest passed (" + checks + " checks)");
    }

    private static int compareParsers(Path directory) throws Exception {
        int count = 0;
        for (String source : List.of(
                "sig A { r: set A } pred p { all x:A | some x.r }",
                "open util/ordering[A]\nsig A {} pred p { some first }",
                "sig A {} pred p { always (some A implies after no A) }",
                "sig A {} pred p { let x = A | some x }",
                "sig A {}\r\n// Windows \u03b1\r\npred p { some A }",
                "// unicode comment: \u03b1\n sig A {} pred p { some A }")) {
            var disk = CompUtil.parseEverything_fromString(A4Reporter.NOP, source);
            var memory = WorkerSafety.parse(source);
            var a = RawAstTrace.prepare(disk, "p");
            var b = RawAstTrace.prepare(memory, "p");
            check(RawAstTrace.distance(a, b) == 0 && RawAstTrace.distance(b, a) == 0, "typed AST correspondence");
            check(RawAstTrace.trace(a, b, 0).edits().isEmpty(), "replay correspondence");
            var original = predicate(disk);
            var current = predicate(memory);
            var p = original.getBody().span();
            var q = current.getBody().span();
            check(p.x == q.x && p.y == q.y && p.x2 == q.x2 && p.y2 == q.y2, "source coordinates");
            check(!Files.exists(Path.of(q.filename)), "no source file materialized");
            check(!q.filename.equals(predicate(WorkerSafety.parse(source)).getBody().span().filename),
                    "separate source identities");
            count += 2;
        }
        for (String source : List.of("sig A {} pred p { some ( }", "sig A {} pred p { some UNKNOWN }",
                "sig A {} pred p { A and A }", "open missing_unique_module_4072\nsig A {} pred p { some A }")) {
            Err disk = error(source, false), memory = error(source, true);
            check(disk.getClass().equals(memory.getClass()), "same invalid-input rejection kind");
            check(disk.pos.x == memory.pos.x && disk.pos.y == memory.pos.y, "same error coordinates");
            count++;
        }
        String importedName = "parser_import_" + java.util.UUID.randomUUID().toString().replace("-", "");
        Path imported = directory.resolve(importedName + ".als");
        Files.writeString(imported, "module " + importedName + "\nsig A {}\npred ok { some A }");
        try {
            String source = "open " + importedName + "\npred p { ok }";
            Path main = Files.createTempFile(directory, "disk-control-", ".als");
            Files.writeString(main, source);
            RawAstTrace.Prepared a;
            try {
                a = RawAstTrace.prepare(CompUtil.parseEverything_fromFile(A4Reporter.NOP, null, main.toString()), "p");
            } finally { Files.delete(main); }
            var b = RawAstTrace.prepare(WorkerSafety.parse(source), "p");
            check(RawAstTrace.distance(a, b) == 0 && RawAstTrace.distance(b, a) == 0, "relative import directory preserved");
            count++;
        } finally { Files.delete(imported); }
        WorkBudget.begin(2);
        try {
            boolean rejected = false;
            try { WorkerSafety.parse("sig A {} pred p { some A }"); }
            catch (WorkBudget.Exhausted expected) { rejected = true; }
            check(rejected && WorkBudget.exhausted(), "input still charged before parsing");
        } finally { WorkBudget.end(); }
        return count;
    }

    private static void checkWorkerLimit() throws Exception {
        Path owned = Files.createTempDirectory("parser-byte-limit-");
        WorkerSafety.begin(owned);
        try {
            String source = "// \u03b1\r\nsig A {} pred p { some A }";
            // Exercise the exact byte boundary without allocating 64 MiB in a unit test.
            var bytes = WorkerSafety.class.getDeclaredField("sourceBytes");
            bytes.setAccessible(true);
            bytes.setLong(null, 67_108_864L - source.getBytes(StandardCharsets.UTF_8).length);
            WorkerSafety.parse(source);
            check(bytes.getLong(null) == 67_108_864L, "raw UTF-8 counted before normalization");
            try {
                WorkerSafety.parse(source);
                throw new AssertionError("worker exceeded cumulative parser allowance");
            } catch (ErrorFatal expected) {
                check(expected.getMessage().contains("storage limit"), "oversized parser input refused");
            }
        } finally {
            check(WorkerSafety.end() == 1, "owned parse accounting unchanged");
            Files.delete(owned);
        }
    }
    private static Func predicate(CompModule module) {
        for (Func function : module.getAllFunc()) if (function.label.equals("this/p")) return function;
        throw new AssertionError("Missing predicate");
    }
    private static Err error(String source, boolean memory) {
        try {
            if (memory) WorkerSafety.parse(source);
            else CompUtil.parseEverything_fromString(A4Reporter.NOP, source);
        } catch (Err error) { return error; }
        throw new AssertionError("Invalid source accepted");
    }
    private static void check(boolean condition, String message) {
        checks++;
        if (!condition) throw new AssertionError(message);
    }
}
