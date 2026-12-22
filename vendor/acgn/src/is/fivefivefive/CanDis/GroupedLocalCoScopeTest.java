package is.fivefivefive.CanDis;

import java.util.List;
import org.json.JSONArray;
import org.json.JSONObject;
import is.fivefivefive.CanDis.NativeOperationComparisonTest.Pair;

/** Each grouped member keeps its own guard; a nested ONE remains in the matrix. */
public final class GroupedLocalCoScopeTest {
    private static void require(boolean condition, String message) {
        if (!condition) throw new AssertionError(message);
    }

    private static void reject(Pair pair, JSONObject report, String message) {
        var result = NativeOperationComparison.compareCaptured(pair.left(), pair.right(), report);
        require(result.status() == NativeOperationComparison.Status.INVALID_REPLAY, message + ": " + result.reason());
    }

    private static void checkSlots(JSONArray slots, boolean grouped) {
        require(slots.length() == 4, "Expected four outer guards");
        for (int i = 0; i < slots.length(); i++) {
            var slot = slots.getJSONObject(i);
            require(slot.getInt("ordinal") == i && slot.getJSONArray("ownerOrdinals").toList()
                    .equals(i == 0 ? List.of() : List.of(0)), "Lost original domain owner at slot " + i);
        }
        var y = slots.getJSONObject(1);
        var z = slots.getJSONObject(2);
        require((y.getLong("declarationOccurrence") == z.getLong("declarationOccurrence")) == grouped
                && y.getLong("variableOccurrence") != z.getLong("variableOccurrence")
                && y.getLong("occurrence") != z.getLong("occurrence")
                && y.getString("domain").equals(z.getString("domain")), "Lost membership or binder identity");
    }

    private static void replaceLocalWithOuterRead(JSONObject capture) {
        var operations = capture.getJSONArray("phases").getJSONObject(0).getJSONObject("program")
                .getJSONArray("operations");
        JSONObject local = null;
        String outer = null;
        for (Object value : operations) {
            var before = ((JSONObject) value).optJSONObject("before");
            if (before == null || !new JSONArray(before.getString("head")).getString(0).equals("VARIABLE")) continue;
            String evidence = before.getString("nativeEvidence");
            var read = new JSONObject(evidence);
            if (read.optBoolean("localCoordinate") || read.optString("lexicalVariable").startsWith("@local[")) {
                local = before;
            } else {
                outer = evidence;
            }
        }
        require(local != null && outer != null, "Expected local and outer reads of A");
        local.put("nativeEvidence", outer);
    }

    private static void checkPair(String before, String after, boolean grouped, int cost) throws Exception {
        var forward = NativeOperationComparisonTest.pair("sig A { r,s:set A } pred p { " + before
                + " } pred q { " + after + " }", "p", "q");
        var reverse = new Pair(forward.right(), forward.left(), forward.exactRight(), forward.exactLeft());
        for (var pair : List.of(forward, reverse)) {
            var result = NativeOperationComparisonTest.compare(pair);
            NativeOperationComparisonTest.checkedMixedActions(pair, result);
            var report = result.evidence().getJSONObject("diagnostic");
            for (var arm : List.of("fast", "certified")) {
                var capture = report.getJSONObject(arm);
                require(capture.getInt("distance") == cost && capture.getInt("quantifierDistance") == 1
                        && capture.getInt("temporalDistance") == 0 && capture.getInt("matrixDistance") == cost - 1,
                        "Wrong native decomposition for " + arm);
                var domains = capture.getJSONObject("coScopedDeclarationDomains");
                for (var side : List.of("source", "target")) checkSlots(domains.getJSONArray(side), grouped);

                var forged = new JSONObject(report.toString());
                var slots = forged.getJSONObject(arm).getJSONObject("coScopedDeclarationDomains").getJSONArray("source");
                slots.getJSONObject(1).put("variableOccurrence", slots.getJSONObject(2).getLong("variableOccurrence"));
                reject(pair, forged, arm + " accepted another member of the same range");

                if (!grouped) {
                    forged = new JSONObject(report.toString());
                    replaceLocalWithOuterRead(forged.getJSONObject(arm));
                    reject(pair, forged, arm + " accepted outer evidence for a local ONE read");
                }
            }
        }
    }

    public static void main(String[] args) throws Exception {
        var groupedBody = " | x.r=y and z.s=w";
        checkPair("all x:one A, y,z:set x.r, w:lone x.s" + groupedBody,
                "all x:set A, y,z:lone x.r, w:one x.s" + groupedBody, true, 9);
        var localBody = " | one h:A | h in x.r and h in y and z.s=w";
        checkPair("all x:one A, y:set x.r, z:lone x.r, w:one x.s" + localBody,
                "all x:set A, y:lone x.r, z:one x.r, w:set x.s" + localBody, false, 6);
        System.out.println("GroupedLocalCoScopeTest passed");
    }
}
