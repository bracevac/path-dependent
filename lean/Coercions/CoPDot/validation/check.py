"""Build the CoPDot library from the repository root and audit every CoPDot module."""
import os
from pathlib import Path
import re
import subprocess
import tempfile

PKG_DIR = Path(__file__).resolve().parents[1]       # lean/Coercions/CoPDot
LEAN_SRC = PKG_DIR.parents[1]                       # lean/
REPO_ROOT = LEAN_SRC.parent                         # repository root
ROOT_FILE = PKG_DIR.with_suffix(".lean")            # lean/Coercions/CoPDot.lean

FORBIDDEN = re.compile(
    r"\b(sorry|admit|sorryAx|axiom|native_decide|ofReduceBool|ofReduceNat|unsafe|partial)\b"
)
TOKENS = re.compile(r'/-|-/|--[^\n]*|"(?:\\.|[^"\\])*"|\b\w+\b', re.DOTALL)
COMMENT_MARKERS = re.compile(r"/-|-/")


def check_source(path: Path) -> None:
    code = path.read_text()
    pos = 0
    depth = 0
    while pos < len(code):
        if depth:
            marker = COMMENT_MARKERS.search(code, pos)
            if marker is None:
                raise SystemExit(f"Unterminated comment in {path}")
            depth += 1 if marker[0] == "/-" else -1
        else:
            marker = TOKENS.search(code, pos)
            if marker is None:
                break
            token = marker[0]
            if token == "/-":
                depth = 1
            elif FORBIDDEN.fullmatch(token):
                line = code.count("\n", 0, marker.start()) + 1
                raise SystemExit(f"{path.relative_to(REPO_ROOT)}:{line}: {token}")
        pos = marker.end()


def main() -> None:
    modules: list[str] = []
    check_source(ROOT_FILE)
    modules.append(".".join(ROOT_FILE.relative_to(LEAN_SRC).with_suffix("").parts))
    for base, dirs, files in os.walk(PKG_DIR):
        dirs[:] = [d for d in dirs if not d.startswith(".") and d != "validation"]
        for file in files:
            if file.endswith(".lean"):
                path = Path(base) / file
                check_source(path)
                modules.append(".".join(path.relative_to(LEAN_SRC).with_suffix("").parts))
    modules.sort()
    subprocess.run(["lake", "build", "CoPDot"], cwd=REPO_ROOT, check=True)
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory)
        manifest = path / "modules"
        manifest.write_text("\n".join(modules) + "\n")
        driver = path / "Audit.lean"
        imports = "".join(f"import {m}\n" for m in modules)
        driver.write_text(imports + Path(__file__).with_name("Census.lean").read_text())
        env = {**os.environ, "COPDOT_CENSUS_MODULES": str(manifest)}
        subprocess.run(["lake", "env", "lean", str(driver)], cwd=REPO_ROOT, env=env, check=True)


if __name__ == "__main__":
    main()
