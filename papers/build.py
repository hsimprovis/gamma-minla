"""Build the five papers with the Typst CLI or the Python typst binding."""

from pathlib import Path
import shutil
import subprocess


PAPERS = Path(__file__).resolve().parent
ROOT = PAPERS.parent
DOCUMENTS = (
    "Three-partite-Gamma-MinLA",
    "Height-three-proof",
    "MinLA-2012-proof-audit",
    "MinLA-2012-annotated-excerpts",
    "MinLA-graph-family-map",
)


def main():
    cli = shutil.which("typst")
    if not cli:
        import typst

    for name in DOCUMENTS:
        source = PAPERS / "src" / f"{name}.typ"
        output = PAPERS / f"{name}.pdf"
        if cli:
            subprocess.run([cli, "compile", "--root", ROOT, source, output], check=True)
        else:
            typst.compile(str(source), root=str(ROOT), output=str(output))
        print(output.name)


if __name__ == "__main__":
    main()
