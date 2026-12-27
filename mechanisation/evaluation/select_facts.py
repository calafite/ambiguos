# author: Walter Linhares
# created: 2026-12-27
# modified: 2026-12-27
"""lists the native facts of the published study whose only listed obstacle is the loop constant."""
import collections, pathlib, sys

LOOP = "Lean.Loop.forIn"


def main():
    """reads the runs on the corpus and on the random sample, and prints the facts in order."""
    results = pathlib.Path(sys.argv[1]) / "study/results"
    obstacles = collections.defaultdict(set)
    for path in [*results.glob("m2/ax/*.ax.tsv"), *results.glob("sample/*.ax.tsv")]:
        for line in path.read_text(errors="replace").splitlines():
            cells = line.split("\t")
            if len(cells) > 10 and cells[5] == "FAILED" and LOOP in cells[10].split(";"):
                obstacles[tuple(cells[:3])].add(cells[10])
    alone = sorted(fact for fact, lists in obstacles.items() if lists == {LOOP})
    print(f"{len(obstacles)} facts with the loop among the obstacles, {len(alone)} with the loop alone", file=sys.stderr)
    print("package", "module", "theorem", sep="\t")
    for package, module, axiom in alone:
        print(package, module, axiom.split("._native")[0], sep="\t")


if __name__ == "__main__":
    main()
