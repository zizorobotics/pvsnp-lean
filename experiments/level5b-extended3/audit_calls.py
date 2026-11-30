"""Supporting generated-C symbol inspection; run after lake build.
This is not an independent whole-program complexity proof.
"""
from pathlib import Path
import json
import re

root = Path(__file__).resolve().parent
graph = {}
symbol = r"(?:lp_noFallbackAudit_|l_)[A-Za-z0-9_]+|_lean_main"
for path in (root / ".lake/build/ir").rglob("*.c"):
    source = path.read_text(encoding="utf-8")
    pattern = r"(?:LEAN_EXPORT\s+)?(?:static\s+)?(?:lean_object\*|uint\d+_t|size_t|double|float)\s+(" + symbol + r")\([^;{}]*\)\s*\{"
    for match in re.finditer(pattern, source):
        index = start = match.end()
        depth = 1
        while index < len(source) and depth:
            if source[index] == "{":
                depth += 1
            elif source[index] == "}":
                depth -= 1
            index += 1
        graph[match.group(1)] = set(re.findall(r"\b(?:" + symbol + r")\b", source[start:index]))
assert "_lean_main" in graph, "Build first; expected Lean 4.31 generated C entry point."
seen, pending = set(), ["_lean_main"]
while pending:
    name = pending.pop()
    if name in seen:
        continue
    seen.add(name)
    pending.extend(graph.get(name, set()) - seen)
forbidden = [name for name in seen if "_Unrestricted_" in name or "_Frontier_table" in name or "_Quotient_" in name]
assert not forbidden, forbidden
result = {
    "method": "Source-level traversal of generated C function symbols, including named closure references; supporting inspection only",
    "parsed_functions": len(graph),
    "reachable_symbols": len(seen),
    "forbidden_reachable": forbidden,
    "unrestricted_source_present": (root / "GuardedPooling/Unrestricted.lean").exists(),
    "bounded_assignment_helpers": [name for name in sorted(seen) if "Frontier_assignments" in name],
}
print(json.dumps(result, indent=2))
(root / "call-audit.json").write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")

