package is.fivefivefive.ACGN.learn;

import edu.mit.csail.sdg.alloy4.A4Reporter;
import edu.mit.csail.sdg.alloy4.Err;
import edu.mit.csail.sdg.parser.CompUtil;
import edu.mit.csail.sdg.translator.A4Options;
import edu.mit.csail.sdg.translator.A4Solution;
import is.fivefivefive.ACGN.util.InstancePool;
import is.fivefivefive.CanDis.augmentation.AlloyEquivalenceValidator.ExecutionOptions;
import java.util.ArrayList;
import java.util.List;
import java.util.concurrent.CountDownLatch;
import java.util.concurrent.Executors;
import java.util.concurrent.Future;
import java.util.concurrent.TimeUnit;
import java.util.concurrent.atomic.AtomicInteger;
import kodkod.engine.fol2sat.NestedSet;
import kodkod.engine.satlab.SATFactory;
import parser.etc.Pair;

/** Run in a fresh JVM: concurrent rewards must not discover unrelated solvers. */
public final class RewarderConcurrencyTest {
    private static void checkTranslatorScopes() {
        NestedSet<String> first = NestedSet.empty();
        first.add("outer");
        NestedSet<String> second = NestedSet.empty();
        if (second.iterator().hasNext() || first.parent() != null || second.parent() != null) {
            throw new AssertionError("Each solver translation must start with an empty root scope");
        }
        NestedSet<String> child = first.createNested();
        child.addAll(List.of("inner", "inner"));
        var contents = new ArrayList<String>();
        child.forEach(contents::add);
        if (child.parent() != first || !contents.equals(List.of("inner"))) {
            throw new AssertionError("A child scope must retain only its own variable set");
        }
        contents.clear();
        first.forEach(contents::add);
        if (!contents.equals(List.of("outer")) || second.iterator().hasNext()) {
            throw new AssertionError("Adding inner variables changed another solver scope");
        }
    }

    private record Usage(InstancePool pool, A4Solution solution, int expected) {}

    private static void checkCandidateEvaluation() throws Exception {
        // Scope three gives a hit and a miss in each class, independent of solver order.
        var module = CompUtil.parseEverything_fromString(A4Reporter.NOP,
                "sig A {} pred oracle { lone A } pred candidate { one A or #A = 2 }");
        var pools = Rewarder.instances(module, "oracle", Hyperparams.POOL_SIZE);
        var usage = new ArrayList<Usage>();
        var exhausted = new InstancePool(1);
        int correctProduct = 1;
        for (var pool : List.of(pools.a, pools.b)) {
            var solution = pool.getHead();
            int correct = 0;
            for (int i = 0; i < pool.size(); i++) {
                // Reference behavior resolves the text separately at every solution.
                boolean value = (boolean) solution.eval(CompUtil.parseOneExpression_fromString(module, "candidate[]"));
                boolean hit = value == (pool == pools.a);
                if (hit) correct++;
                usage.add(new Usage(pool, solution, pool.getUsageFrequency(solution) + (hit ? 0 : 1)));
                solution = solution.next();
            }
            if (correct == 0 || correct == pool.size() || solution.satisfiable()) {
                throw new AssertionError("Expected a complete mixed reward fixture for each polarity");
            }
            if (pool == pools.a) exhausted.add(solution);
            correctProduct *= correct;
        }
        double expected = (double) correctProduct / (pools.a.size() * pools.b.size());
        double actual = Rewarder.computeReward(module, pools, "oracle", "candidate", "candidate", Hyperparams.POOL_SIZE);
        if (actual != expected) throw new AssertionError("Partial reward changed from " + expected + " to " + actual);
        for (var entry : usage) {
            if (entry.pool().getUsageFrequency(entry.solution()) != entry.expected()) {
                throw new AssertionError("Only misclassified solutions should gain a use");
            }
        }

        if (Rewarder.computeReward(module, pools, "oracle", "invalid", "(", 1) != 0.0) {
            throw new AssertionError("Positive parse failure must return zero");
        }
        try {
            Rewarder.computeReward(module, Pair.of(exhausted, pools.b), "oracle", "invalid", "(", 1);
            throw new AssertionError("Expected a parse failure on the first negative solution");
        } catch (Err expectedFailure) {
            // With no positive solution, the negative loop owns the first parse.
        }

        for (boolean same : List.of(true, false)) {
            var other = CompUtil.parseEverything_fromString(A4Reporter.NOP,
                    "sig A {} pred oracle { some A } pred candidate { " + (same ? "some" : "no") + " A }");
            var otherPools = Rewarder.instances(other, "oracle", 2);
            double score = Rewarder.computeReward(other, otherPools, "oracle", "candidate", "candidate", 2);
            if (score != (same ? 1.0 : 0.0)) throw new AssertionError("Candidate binding escaped its module");
        }
    }

    public static void main(String[] args) throws Exception {
        checkTranslatorScopes();
        if (!SATFactory.DEFAULT.id().equals("sat4j")
                || SATFactory.DEFAULT.getLibraries().length != 0) {
            throw new AssertionError("Reward solver must remain pure-Java SAT4J");
        }
        AtomicInteger probes = new AtomicInteger();
        SATFactory sentinel = new SATFactory() {
            @Override public String id() { return "000-unrelated-discovery-sentinel"; }
            @Override public String type() { return "test"; }
            @Override public boolean isPresent() {
                probes.incrementAndGet();
                throw new AssertionError("Rewarder probed an unrelated solver");
            }
        };
        SATFactory.extensions.add(sentinel);
        var executor = Executors.newFixedThreadPool(16);
        CountDownLatch ready = new CountDownLatch(16);
        CountDownLatch start = new CountDownLatch(1);
        ArrayList<Future<Void>> tasks = new ArrayList<>();
        try {
            for (int i = 0; i < 16; i++) {
                final boolean temporal = i % 2 == 0;
                tasks.add(executor.submit(() -> {
                    ready.countDown();
                    if (!start.await(30, TimeUnit.SECONDS)) {
                        throw new AssertionError("Start barrier timed out");
                    }
                    var options = new A4Options();
                    options.solver = SATFactory.DEFAULT;
                    if (!ExecutionOptions.from(options).solverId().equals("sat4j")) {
                        throw new AssertionError("Semantic validation changed solver identity");
                    }
                    var module = CompUtil.parseEverything_fromString(A4Reporter.NOP,
                            temporal
                            ? "sig A {} var sig Live in A {} pred oracle { always some Live }"
                            : "sig A {} pred oracle { some A }");
                    var pools = Rewarder.instances(module, "oracle", 2);
                    double same = Rewarder.computeReward(module, pools,
                            "oracle", "same", "oracle", 2);
                    double opposite = Rewarder.computeReward(module, pools,
                            "oracle", "opposite", "not oracle[]", 2);
                    if (same != 1.0 || opposite != 0.0) {
                        throw new AssertionError("Reward changed: " + same + ", " + opposite);
                    }
                    return null;
                }));
            }
            if (!ready.await(30, TimeUnit.SECONDS)) throw new AssertionError("Workers not ready");
            start.countDown();
            for (Future<Void> task : tasks) task.get(120, TimeUnit.SECONDS);
            checkCandidateEvaluation();
            if (probes.get() != 0) throw new AssertionError("Global solver discovery occurred");
        } finally {
            start.countDown();
            executor.shutdownNow();
            if (!executor.awaitTermination(30, TimeUnit.SECONDS)) {
                throw new AssertionError("Reward workers did not terminate");
            }
            SATFactory.extensions.remove(sentinel);
        }
        System.out.println("RewarderConcurrencyTest passed with 16 workers, mixed rewards, LFU and parse checks, zero unrelated solver probes");
    }
}
