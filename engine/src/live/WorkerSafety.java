package live;

import edu.mit.csail.sdg.alloy4.A4Reporter;
import edu.mit.csail.sdg.alloy4.ErrorFatal;
import edu.mit.csail.sdg.alloy4.Util;
import edu.mit.csail.sdg.parser.CompModule;
import edu.mit.csail.sdg.parser.CompUtil;
import is.fivefivefive.CanDis.core.EGraphNode;
import java.nio.charset.StandardCharsets;
import java.nio.file.Path;
import java.util.Collections;
import java.util.IdentityHashMap;
import java.util.LinkedHashMap;
import java.util.Set;
import java.util.UUID;

/** Per-parse Alloy source maps and the persistent worker's poison boundary. */
final class WorkerSafety {
    static {
        // SLF4J 2 can cache stderr before a solver starts. Keep private solver
        // diagnostics out of all engine wire and captured CLI channels.
        System.setProperty("org.slf4j.simpleLogger.defaultLogLevel", "off");
    }
    private static final ThreadLocal<Path> JOB = new ThreadLocal<>();
    private static int parses;
    private static long sourceBytes;
    private WorkerSafety() { }

    static void begin(Path directory) {
        if (JOB.get() != null) throw new IllegalStateException();
        parses = 0;
        sourceBytes = 0;
        JOB.set(directory);
    }

    static int end() {
        // IR compilation already releases its arena in finally. Remove even the
        // empty replacement arena at this sequential request ownership boundary.
        EGraphNode.endGraph();
        JOB.remove();
        return parses;
    }

    static CompModule parse(String source) {
        // The external Alloy parser is a separately bounded boundary: its input
        // is capped upstream, and its size is charged before any parse work.
        is.fivefivefive.CanDis.WorkBudget.charge(source.length());
        Path directory = JOB.get();
        Path file;
        if (directory == null) {
            file = Path.of(System.getProperty("java.io.tmpdir"), "alloy_heredoc" + UUID.randomUUID() + ".als");
        } else {
            sourceBytes += source.getBytes(StandardCharsets.UTF_8).length;
            if (sourceBytes > 67_108_864L) throw new ErrorFatal("Owned parser storage limit reached");
            file = directory.resolve("source-" + (++parses) + ".als");
            // Match Util.readAll on the former worker file, after charging raw bytes.
            source = Util.convertLineBreak(source);
        }
        // Alloy mutates this map while resolving imports. Give every parse its
        // own map and canonical path for relative imports and source locations.
        String filename = Util.canon(file.toString());
        var sources = new LinkedHashMap<String, String>();
        sources.put(filename, source);
        return CompUtil.parseEverything_fromFile(A4Reporter.NOP, sources, filename);
    }

    static void rethrowFatal(Throwable error) {
        if (JOB.get() == null) return;
        Set<Throwable> seen = Collections.newSetFromMap(new IdentityHashMap<>());
        Throwable current = error;
        for (int depth = 0; current != null && depth < 64 && seen.add(current); depth++) {
            // Alloy wraps VM failures in ErrorFatal. An ErrorFatal or any JVM
            // Error is never an ordinary reusable unsupported learner result.
            if (current instanceof Error || current instanceof ErrorFatal)
                throw new PoisonedWorker();
            current = current.getCause();
        }
    }

    private static final class PoisonedWorker extends Error { }
}
