"""Check the standalone project and its recorded Lean declarations."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
BASE = ROOT / "evidence"
ALLOWED = {"Classical.choice", "Quot.sound", "propext"}


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def verify_files():
    sources = json.loads((BASE / "lean-source-sha256.json").read_text())
    actual = {}
    for folder in ["OAI", "FixedQuery", "Extensions"]:
        for path in (ROOT / folder).rglob("*.lean"):
            name = ".".join(path.relative_to(ROOT).with_suffix("").parts)
            actual[name] = hashlib.sha256(path.read_bytes()).hexdigest()
    require(len(sources) == 116 and sources == actual, "Proof module inventory changed")
    require((ROOT / "Extensions.lean").read_text().strip() == "import Extensions.Exact",
            "Root import changed")
    lock = json.loads((ROOT / "lake-manifest.json").read_text())
    pins = {row["name"]: row["rev"] for row in lock["packages"]}
    require(pins["Matveev"] == "4ecdc9f1dc6bac40a7f61ca41f620b176704e550", "Matveev revision changed")
    require(pins["mathlib"] == "fc4f59e577feb1a4956671bc04ac18aaaf8cd842", "mathlib revision changed")
    inventory = json.loads((BASE / "declarations.json").read_text())
    index = {row["name"]: row for row in inventory["theorems"]}
    require(len(index) == len(inventory["theorems"]) == 403, "Incomplete declaration inventory")
    for decl in [*index.values(), inventory["dependency"]]:
        require(set(decl["axioms"]) <= ALLOWED, f"Unexpected axioms for {decl['name']}")
    require(inventory["dependency"]["name"] == "Matveev.matveev_rat'", "Wrong dependency")
    for name in ["two_powers", "fixed_queries", "fixed_witness"]:
        require("Extensions.Exact." + name in index, f"Missing main result {name}")
    tex = (ROOT / "article" / "two-powers.tex").read_text()
    claims = json.loads((ROOT / "article" / "claims.json").read_text())
    require(any(c["declaration"] == "Extensions.Exact.two_powers" for c in claims),
            "No degree theorem in claim map")
    for c in claims:
        row = index[c["declaration"]]
        source = row["module"].replace(".", "/") + ".lean"
        require(c["source"] == source and c["source_sha256"] == sources[row["module"]]
                and c["lean_type"] == row["statement"] and c["axioms"] == row["axioms"]
                and c["quote"] in tex, f"Claim map mismatch for {c['key']}")
    print("Source hashes, theorem inventory and claim map agree.", flush=True)
    return inventory


def audit(log):
    rows, counts, imports = [], [], []
    for line in log.splitlines():
        if line.startswith("AUDIT "):
            rows.append(json.loads(line[6:]))
        if line.startswith("TOTAL "):
            counts.append(int(line[6:]))
        if line.startswith("DEPENDENCY "):
            imports.append(json.loads(line[11:]))
    require(counts == [len(rows)] and len(imports) == 1, "Missing or duplicate audit records")
    return dict(dependency=imports[0], theorems=sorted(rows, key=lambda row: row["name"]))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sources-only", action="store_true", help="offline consistency check")
    parser.add_argument("--fresh", action="store_true", help="replay all dependencies too")
    args = parser.parse_args()
    require(not (args.sources_only and args.fresh), "Incompatible options")
    expected = verify_files()
    if args.sources_only:
        return
    subprocess.run(["lake", "build"], cwd=ROOT, check=True)
    result = subprocess.run(["lake", "env", "lean", "-j1", "-DautoImplicit=false", "Audit.lean"],
                            cwd=ROOT, encoding="utf-8", stdout=subprocess.PIPE)
    if result.returncode:
        print(result.stdout, file=sys.stderr)
        result.check_returncode()
    require(audit(result.stdout) == expected, "Lean declarations or dependencies changed")
    print("All recorded theorem types and axiom lists agree with Lean.", flush=True)
    replay = ["lake", "env", "leanchecker"]
    if args.fresh:
        replay.append("--fresh")
    subprocess.run(replay + ["-v", "Extensions.Exact"], cwd=ROOT, check=True)


if __name__ == "__main__":
    main()
