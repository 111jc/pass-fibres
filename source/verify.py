"""Rebuild the Lean package, replay its kernel declarations and compare independent outputs."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
ENV = os.environ.copy()
ENV["PYTHONIOENCODING"] = "utf-8"
ENV.pop("PYTHONOPTIMIZE", None)
if shutil.which("lake") is None and sys.platform == "win32":
    cached = Path(ENV.get("LOCALAPPDATA", ".")) / "codex-math-tools/lean-4.19.0-windows/bin"
    if (cached / "lake.exe").is_file():
        ENV["PATH"] = str(cached) + os.pathsep + ENV.get("PATH", "")


def command(args, display=True):
    exe = shutil.which(args[0], path=ENV.get("PATH"))
    if not exe:
        raise SystemExit(f"Missing {args[0]}. Install Lean as specified in lean-toolchain.")
    run = subprocess.run([exe, *args[1:]], cwd=ROOT, env=ENV, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, text=True, encoding="utf-8", errors="replace")
    if display or run.returncode:
        print(run.stdout.rstrip(), flush=True)
    if run.returncode:
        raise SystemExit(run.returncode)
    return run.stdout


def matches_manifest():
    path = ROOT/"SHA256SUMS.txt"
    if path.exists():
        for line in path.read_text(encoding="utf-8-sig").splitlines():
            expected, name = line.split("  ", 1)
            actual = hashlib.sha256((ROOT/name).read_bytes()).hexdigest()
            if actual != expected:
                raise SystemExit(f"SHA-256 mismatch for {name}")
        print("All listed release hashes matched.", flush=True)


def main():
    if hasattr(sys.stdout,"reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    matches_manifest()
    version = command(["lean","--version"])
    if "version 4.19.0" not in version:
        raise SystemExit("The pinned toolchain is Lean 4.19.0.")
    command(["lake","build"])
    audit = command(["lake","env","lean","-t","0","Fibres.lean"])
    if "sorryAx" in audit or "Lean.ofReduceBool" in audit:
        raise SystemExit("Unexpected dependency in audited results.")
    command(["lake","env","lean","--run","Replay.lean"])
    symbolic = command([sys.executable,"interval_certificate.py"])
    if symbolic.splitlines() != (ROOT/"interval-check.txt").read_text(encoding="utf-8-sig").splitlines():
        raise SystemExit("Interval certificate output differs.")
    computed = json.loads(command([sys.executable,"check.py"],display=False))
    saved = json.loads((ROOT/"independent-checks.json").read_text(encoding="utf-8-sig"))
    if computed != saved:
        raise SystemExit("Independent game computation differs.")
    print("Independent game computation matched the archived JSON.",flush=True)
    print(json.dumps(computed["forward"],sort_keys=True))
    for row in computed["unrestricted_bounded_inverse"]:
        print(f"d={row['d']}, e={row['e']}: {row['examined']} candidate sets, "
              f"{len(row['matching_rules'])} matches on {row['heap_prefix_length']} heaps.")


if __name__=="__main__":
    main()

