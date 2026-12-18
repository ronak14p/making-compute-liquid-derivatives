#!/usr/bin/env python3
"""Formalization audit for the LiquidComputeDerivatives Lean library.

1. Scans every project ``*.lean`` file for forbidden tokens.
2. Compiles every module with ``lake env lean`` and requires zero warnings/errors.
3. Runs ``#print axioms`` on every ``theorem`` and requires the axioms used to be a
   subset of {propext, Classical.choice, Quot.sound}.
4. Writes ``lean_check.log`` and exits non-zero unless every check passes.
"""
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent
LIB = "LiquidComputeDerivatives"
NAMESPACE = "LiquidComputeDerivatives"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = [
    r"\bsorry\b", r"\badmit\b", r"\baxiom\b", r"\bnative_decide\b", r"\bunsafe\b",
    r"\bpartial\b", r"\bopaque\b", r"@\[\s*extern", r"\bimplemented_by\b",
]
THEOREM_RANGE = (50, 72)
NICE = ["nice", "-n", "15"]


def lean_files():
    files = [ROOT / f"{LIB}.lean"] + sorted((ROOT / LIB).glob("*.lean"))
    return [f for f in files if f.exists()]


def scan_forbidden(files, log):
    bad = 0
    for f in files:
        for lineno, line in enumerate(f.read_text(encoding="utf-8").splitlines(), 1):
            for pat in FORBIDDEN:
                if re.search(pat, line):
                    bad += 1
                    log.append(f"FORBIDDEN {f.relative_to(ROOT)}:{lineno}: {pat}: {line.strip()}")
    log.append(f"forbidden-token scan: {len(files)} files, {bad} hits")
    return bad


def collect_theorems(files, log):
    names = []
    other = 0
    for f in files:
        for line in f.read_text(encoding="utf-8").splitlines():
            m = re.match(r"^\s*(?:private\s+|protected\s+)?(theorem|lemma)\s+([^\s:({\[]+)", line)
            if m:
                names.append((f.relative_to(ROOT).as_posix(), m.group(2)))
                if m.group(1) != "theorem":
                    other += 1
    log.append(f"declarations found: {len(names)} theorems ({other} declared with `lemma`)")
    return names


def compile_modules(files, log):
    problems = 0
    for f in files:
        rel = f.relative_to(ROOT).as_posix()
        res = subprocess.run(NICE + ["lake", "env", "lean", rel], cwd=ROOT,
                             capture_output=True, text=True)
        out = (res.stdout + res.stderr).strip()
        n_warn = len(re.findall(r"\bwarning\b", out))
        n_err = len(re.findall(r"\berror\b", out))
        status = "ok" if (res.returncode == 0 and not out) else "FAIL"
        if status != "ok":
            problems += 1
        log.append(f"compile {rel}: rc={res.returncode} warnings={n_warn} errors={n_err} [{status}]")
        if out:
            log.append(out)
    return problems


def print_axioms(names, log):
    src = [f"import {LIB}", ""]
    for _, n in names:
        src.append(f"#print axioms {NAMESPACE}.{n}")
    res = subprocess.run(NICE + ["lake", "env", "lean", "--stdin"], cwd=ROOT,
                         input="\n".join(src) + "\n", capture_output=True, text=True)
    out = res.stdout + res.stderr
    # normalise line-wrapped output
    flat = re.sub(r"\s+", " ", out)
    failures = 0
    seen = 0
    for path, n in names:
        full = f"{NAMESPACE}.{n}"
        m = re.search(r"'" + re.escape(full) + r"' (depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", flat)
        if not m:
            failures += 1
            log.append(f"AXIOMS {full} ({path}): NO OUTPUT [FAIL]")
            continue
        seen += 1
        axioms = set()
        if m.group(2) is not None:
            axioms = {a.strip() for a in m.group(2).split(",") if a.strip()}
        ok = axioms <= ALLOWED
        if not ok:
            failures += 1
        shown = ", ".join(sorted(axioms)) if axioms else "(none)"
        log.append(f"AXIOMS {full} ({path}): [{shown}] [{'ok' if ok else 'FAIL'}]")
    if res.returncode != 0:
        failures += 1
        log.append(f"#print axioms run returned rc={res.returncode}")
        log.append(out.strip())
    log.append(f"axiom check: {seen}/{len(names)} theorems reported, {failures} failures")
    return failures


def main():
    log = []
    files = lean_files()
    bad_tokens = scan_forbidden(files, log)
    names = collect_theorems(files, log)
    dup = len(names) - len({n for _, n in names})
    compile_problems = compile_modules(files, log)
    axiom_failures = print_axioms(names, log)
    count_ok = THEOREM_RANGE[0] <= len(names) <= THEOREM_RANGE[1]
    passed = (bad_tokens == 0 and compile_problems == 0 and axiom_failures == 0
              and dup == 0 and count_ok)
    summary = (f"SUMMARY: files={len(files)} theorems={len(names)} forbidden_hits={bad_tokens} "
               f"compile_problems={compile_problems} axiom_failures={axiom_failures} "
               f"duplicate_names={dup} count_in_range={count_ok} -> "
               f"{'PASS (100%)' if passed else 'FAIL'}")
    log.append(summary)
    (ROOT / "lean_check.log").write_text("\n".join(log) + "\n", encoding="utf-8")
    print(summary)
    assert passed, "audit failed; see lean_check.log"
    return 0


if __name__ == "__main__":
    sys.exit(main())
