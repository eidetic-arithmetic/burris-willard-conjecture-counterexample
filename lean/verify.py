"""Rebuild both examples, audit all named theorems, and replay their proofs."""
from pathlib import Path
import os
import re
import subprocess

ROOT = Path(__file__).resolve().parent
OUTPUT = ROOT.parent / ".build"
MODULES = (
    "SquareTables", "Short", "Long", "Centralizer",
    "Carrier", "Passage", "Failure", "Conclusion", "Definitions", "Centralizers",
)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def run(*args, capture=False):
    proc = subprocess.run(args, cwd=ROOT, check=True, text=True,
                          stdout=subprocess.PIPE if capture else None)
    return proc.stdout


def main():
    OUTPUT.mkdir(exist_ok=True)
    version = run("lake", "env", "lean", "--version", capture=True)
    if not re.search(r"\bversion 4\.36\.0\b", version):
        raise SystemExit("Expected the pinned Lean 4.36.0 toolchain.")
    run("lake", "build")
    names = []
    for module in MODULES:
        source = (ROOT / (module + ".lean")).read_text()
        if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b", source):
            raise SystemExit("Unexpected proof shortcut in " + module)
        thms = re.findall(r"^(?:@\[[^\n]*\] )?theorem (\w+)", source, re.M)
        if thms:
            ns = re.search(r"^namespace (\w+)$", source, re.M)[1]
            names.extend(ns + "." + t for t in thms)
    declared = re.findall(r"^#print axioms (\S+)$", (ROOT / "Audit.lean").read_text(), re.M)
    if declared != names or len(set(names)) != len(names):
        raise SystemExit("Check the coverage of Audit.lean.")
    audit = run("lake", "env", "lean", "-DwarningAsError=true", "Audit.lean", capture=True)
    if audit != (ROOT / "AXIOM-AUDIT.txt").read_text():
        raise SystemExit("The axiom report differs from the recorded report.")
    seen = []
    for line in audit.splitlines():
        hit = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^]]*)\]|does not depend on any axioms)", line)
        if hit is None or (hit[2] and not set(hit[2].split(", ")) <= ALLOWED):
            raise SystemExit("Unexpected axiom report\n" + line)
        seen.append(hit[1])
    if seen != names:
        raise SystemExit("The reported declaration names differ from the source.")
    for module in MODULES:
        run("lake", "env", "leanchecker", "-v", module)
    tables = run("lake", "env", "lean", "--run", "Tables.lean", capture=True)
    for filename, body in (("tables.csv", tables), ("axioms.txt", audit)):
        temp = OUTPUT / (filename + ".tmp")
        temp.write_text(body)
        os.replace(temp, OUTPUT / filename)
    result = (f"Lean 4.36.0 verified {len(names)} named theorems in both examples.\n"
              "Checked Compact.burris_willard and Compact.two_clones on Fin 33.\n"
              "Checked MissingRow.counterexample on Fin 135.\n")
    if result != (ROOT / "run.txt").read_text():
        raise SystemExit("Run summary differs from the expected counts.")
    print(result, end="")


if __name__ == "__main__":
    main()
