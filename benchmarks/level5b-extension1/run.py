"""Reproduce the random 60-variable benchmarks using the built Lean executable.
Run after lake build. Optional --oracle requires SymPy for an independent check.
"""
import argparse
import hashlib
import json
from pathlib import Path
import random
import subprocess
import time

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--exe", type=Path)
parser.add_argument("--oracle", action="store_true")
parser.add_argument("--output", type=Path, default=Path("extension1-results.json"))
args = parser.parse_args()
folder = Path(__file__).resolve().parent
root = folder.parent.parent
exe = args.exe or root / ".lake/build/bin/guarded-pooling"
if not exe.exists():
    exe = exe.with_suffix(".exe")
exe = exe.resolve()
expected = {601:"UNSAT", 602:"UNSAT", 603:"UNSAT", 604:"SAT", 605:"SAT",
            606:"UNSAT", 607:"SAT", 608:"SAT", 609:"SAT", 610:"SAT",
            611:"UNSAT", 612:"UNSAT", 613:"UNSAT"}
report = {"executable_sha256": hashlib.sha256(exe.read_bytes()).hexdigest(),
          "variables": 60, "clauses": 258, "timeout_seconds": 30,
          "timing_scope": "wall time including process startup and preprocessing",
          "oracle": "SymPy dpll2" if args.oracle else "previous independently checked verdicts",
          "cases": []}
for seed, verdict in expected.items():
    rng = random.Random(seed)
    rows, seen = [], set()
    while len(rows) < 258:
        row = tuple(v * rng.choice((-1, 1)) for v in rng.sample(range(1, 61), 3))
        key = tuple(sorted(row))
        if key not in seen:
            seen.add(key)
            rows.append(row)
    body = "p cnf 60 258\n" + "".join(" ".join(map(str, (*row, 0))) + "\n" for row in rows)
    path = folder / f"3sat-m258-seed{seed}.cnf"
    assert path.read_bytes() == body.encode("ascii"), "Fixture differs from seeded generation"
    assert len({abs(v) for row in rows for v in row}) == 60
    if args.oracle:
        import sympy
        from sympy.logic.inference import satisfiable
        xs = list(sympy.symbols("x1:61"))
        formula = sympy.And(*(sympy.Or(*(xs[abs(v)-1] if v > 0 else ~xs[abs(v)-1]
                                        for v in row)) for row in rows))
        model = satisfiable(formula, algorithm="dpll2")
        assert ("UNSAT" if model is False else "SAT") == verdict
    runs = []
    for _ in range(3 if seed <= 603 else 1):
        start = time.perf_counter()
        proc = subprocess.run([str(exe), "--3sat", str(path)], text=True,
                              capture_output=True, timeout=30)
        elapsed = time.perf_counter() - start
        assert proc.returncode == 0 and proc.stdout.split(" | ")[0] == verdict, (proc.stdout, proc.stderr)
        runs.append({"elapsed_seconds": elapsed, "output": proc.stdout.strip()})
    entry = {"seed": seed, "input_file": path.name, "verdict": verdict,
             "input_sha256": hashlib.sha256(path.read_bytes()).hexdigest(), "runs": runs}
    report["cases"].append(entry)
    args.output.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(seed, verdict, [round(run["elapsed_seconds"], 4) for run in runs], flush=True)
