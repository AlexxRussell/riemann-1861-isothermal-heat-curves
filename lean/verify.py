"""Rebuild all modules in an empty directory, audit axioms and replay the kernel.

Requires the release and prebuilt dependencies recorded in README.md. Run via env.sh.
"""
from pathlib import Path
import hashlib
import os
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic

HERE = Path(__file__).resolve().parent
SRC = HERE / "src"
PIN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
MODULES = ["Heat.Sweep", "Heat.Sextic", "Heat.Ordinary", "Heat.Gram",
           "Heat.Chord", "Heat.Iterates", "Heat.Obstructions",
           "Heat.Jets", "Heat.Fibre", "Referee"]
THEOREMS = ["Heat.sweep_zero", "Heat.generate_fixed", "Heat.classification", "Heat.ordinary",
            "Heat.gram_test", "Referee.sextics", "Referee.rows",
            "Heat.chord", "Heat.no_seven", "Heat.some_stable", "Heat.iterate_closure",
            "Heat.pole_excluded", "Heat.simple_excluded", "Heat.cubic_excluded",
            "Heat.harmonic_rigidity", "Heat.no_transverse", "Heat.dependent_stays",
            "Heat.trace_injective", "Heat.quartic_dichotomy", "Referee.quartic"]
ALLOWED = {"propext","Classical.choice","Quot.sound"}


def check(ok, note):
    if not ok:
        raise SystemExit(note)


def sources():
    return {p.relative_to(SRC).as_posix():hashlib.sha256(p.read_bytes()).hexdigest()
            for p in sorted(SRC.rglob("*.lean"))}


def main():
    expected = {line.split()[1]:line.split()[0] for line in (HERE/"sources.sha256").read_text().splitlines()}
    check(set(expected) == {m.replace(".","/")+".lean" for m in MODULES}, "Wrong module list")
    check(sources() == expected, "Source digest mismatch")
    for rel, h in expected.items():
        print(h,rel)
        text = (SRC/rel).read_text()
        check(not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|extern)\b',text),
              "Unexpected proof escape in "+rel)
    env = os.environ.copy()
    basepaths = env["LEAN_PATH"].split(os.pathsep)[1:]
    lib = next(Path(p).parents[3] for p in basepaths if '/mathlib/.lake/' in p)
    check((lib/"Mathlib").is_dir(), "Missing Mathlib")
    rev = subprocess.check_output(["git","-C",lib,"rev-parse","HEAD"],text=True).strip()
    check(rev == MATHLIB,"Mathlib commit changed")
    print("Mathlib",rev)
    env["LEAN_NUM_THREADS"]="2"
    with TemporaryDirectory(prefix="riemann-heat-") as td:
        dst = Path(td).resolve()
        env["LEAN_PATH"] = os.pathsep.join([str(dst)]+basepaths)
        def run(*args):
            start=monotonic()
            print("+"," ".join(map(str,args)),flush=True)
            result = subprocess.run(args,cwd=dst,env=env,timeout=10800,stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT,text=True)
            print(result.stdout, end="",flush=True)
            result.check_returncode()
            print("elapsed",round(monotonic()-start,2),flush=True)
            return result.stdout
        version=run("lean","--version")
        check("version 4.33.1," in version and PIN in version and "Release" in version, "Wrong Lean release")
        for mod in MODULES:
            file = Path(*mod.split("."))
            out = (dst/file).with_suffix(".olean")
            out.parent.mkdir(exist_ok=True,parents=True)
            output=run("lean","-j2","-DwarningAsError=true","-R",SRC,"-o",out,(SRC/file).with_suffix(".lean"))
        for name in THEOREMS:
            hits=re.findall(rf"'{re.escape(name)}' depends on axioms:\s*\[([^\]]*)\]",output)
            check(len(hits)==1 or f"'{name}' does not depend on any axioms" in output,"Missing audit: "+name)
            for names in hits:
                check({s.strip() for s in names.split(",") if s.strip()} <= ALLOWED,"Foreign axiom: "+name)
        print("All checked declarations use only the permitted axioms.",flush=True)
        for mod in MODULES:
            out=run("leanchecker","-v",mod)
            check("replaying "+mod in out,"No replay for "+mod)
        out=run("leanchecker","-v","--fresh","Referee")
        check("replaying Referee with --fresh" in out,"No fresh replay")
        check(sources()==expected,"Sources changed")
    print("PASS. Clean stock build, literal bindings, axiom audit, per-module and fresh replay.")


if __name__ == "__main__":
    main()
