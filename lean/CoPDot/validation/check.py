"""Build the standalone package and audit every library module in the Lean environment."""
import os
from pathlib import Path
import re
import subprocess
import tempfile

PACKAGE = Path(__file__).resolve().parents[1]
FORBIDDEN = re.compile(r"\b(sorry|admit|sorryAx|axiom|native_decide|ofReduceBool|ofReduceNat|unsafe|partial)\b")
# Only tokens outside nested Lean comments and string literals are program text.
TOKENS = re.compile(r'/-|-/|--[^\n]*|"(?:\\.|[^"\\])*"|\b\w+\b', re.DOTALL)


def check_source(path):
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
                raise SystemExit(f"{path.relative_to(PACKAGE)}:{line}: {token}")
        pos = marker.end()


COMMENT_MARKERS = re.compile(r"/-|-/")


def main():
    modules = []
    for base, dirs, files in os.walk(PACKAGE):
        dirs[:] = [d for d in dirs if not d.startswith(".") and d != "validation"]
        for file in files:
            if file.endswith(".lean"):
                path = Path(base) / file
                check_source(path)
                modules.append(".".join(path.relative_to(PACKAGE).with_suffix("").parts))
    modules.sort()
    subprocess.run(["lake", "build"], cwd=PACKAGE, check=True)
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory)
        manifest = path / "modules"
        manifest.write_text("\n".join(modules) + "\n")
        driver = path / "Audit.lean"
        imports = "".join(f"import {m}\n" for m in modules)
        driver.write_text(imports + Path(__file__).with_name("Census.lean").read_text())
        env = {**os.environ, "COPDOT_CENSUS_MODULES": str(manifest)}
        subprocess.run(["lake", "env", "lean", str(driver)], cwd=PACKAGE, env=env, check=True)


if __name__ == "__main__":
    main()
