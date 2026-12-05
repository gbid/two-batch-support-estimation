"""Rebuild the repository's Lean modules sequentially in dependency order."""
from graphlib import TopologicalSorter
from pathlib import Path
import os
import subprocess

root = Path(__file__).resolve().parents[1]
src = root / "proofs"
out = root / ".lake/build/lib/lean"
out.mkdir(parents=True, exist_ok=True)
env = os.environ.copy()
env["LEAN_PATH"] = str(out) + os.pathsep + env.get("LEAN_PATH", "")
sources = {p.stem: p for p in src.glob("*.lean")}
order = TopologicalSorter()
for name, path in sources.items():
    imports = [w for line in path.read_text().splitlines() if line.startswith("import ")
               for w in line.split()[1:] if w in sources]
    order.add(name, *imports)
for name in order.static_order():
    print(f"Checking {name}", flush=True)
    subprocess.run(["lean", "-j1", "-R", str(src), "-o", str(out / (name + ".olean")),
                    str(sources[name])], cwd=root, env=env, check=True)
