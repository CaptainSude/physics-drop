"""Optional offline source comparison with openai/math. See PORT.md."""
from difflib import unified_diff
from hashlib import sha256
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
CHECKS = ROOT / "checks"
HEADER = "-- Adapted from OpenAI/math, Apache-2.0. See PORT.md for v4.24 changes.\n"
COMPAT = "import OAI.Analysis.LaughlinFock.Compat\n"
FOLDER = Path("OAI/Analysis/LaughlinFock")
EXTRA = {FOLDER / name for name in ("Challenge.lean", "Compat.lean", "TensorIdentity.lean")}


def compare_challenge(tree):
    old = (tree / "lean/ComparatorChallenges/LaughlinFock.lean").read_text()
    new = (ROOT / FOLDER / "Challenge.lean").read_text()
    # The upstream comparator resets its auxiliary proof cache between namespaces.
    reset = "run_cmd Lean.modifyEnv fun environment => Lean.Meta.auxLemmasExt.setState environment {}\n\n"
    defs = old.split("namespace OAI\n", 1)[1].split("theorem thm_fock", 1)[0]
    actual = new.split("namespace OAI.FockCheck\n", 1)[1].split("/-- The two Hamiltonian", 1)[0]
    if defs.replace(reset, "") != actual.replace("_root_.OAI.FockCheck.", "_root_.OAI."):
        raise SystemExit("Changed definition in comparator statement")
    def signature(text):
        return text.split("theorem thm_fock", 1)[1].split(" :=", 1)[0]
    if signature(old) != signature(new):
        raise SystemExit("Changed theorem signature in comparator statement")


def compare(tree):
    expected = {}
    for record in (CHECKS / "upstream.sha256").read_text().splitlines():
        digest, filename = record.split("  ", 1)
        data = (tree / filename).read_bytes()
        if sha256(data).hexdigest() != digest:
            raise SystemExit(f"Unexpected upstream bytes in {filename}")
        if filename.startswith("lean/OAI/"):
            expected[Path(filename).relative_to("lean")] = data.decode("utf-8")
    compare_challenge(tree)
    actual = {p.relative_to(ROOT) for p in (ROOT / "OAI").rglob("*.lean")}
    if set(expected) | EXTRA != actual:
        raise SystemExit("Unexpected files in the port or missing modules")
    changes = []
    modified = []
    for file, source in sorted(expected.items()):
        old = HEADER + source.replace("import Mathlib\n", COMPAT)
        new = (ROOT / file).read_text()
        if new == old:
            continue
        modified.append(file)
        changes.extend(unified_diff(old.splitlines(True), new.splitlines(True),
                                    "a/" + file.as_posix(), "b/" + file.as_posix()))
    for file in [FOLDER / "Main.lean", FOLDER / "Model.lean",
                 Path("OAI/Analysis/Laughlin/Model.lean")]:
        if file not in expected or file in modified:
            raise SystemExit(f"Unexpected change in {file}")
    return len(expected), len(modified), "".join(changes)


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("Usage: python3 checks/compare.py PATH_TO_OPENAI_MATH")
    count, changed, diff = compare(Path(sys.argv[1]))
    if diff != (CHECKS / "port.diff").read_text():
        raise SystemExit("The local changes differ from the recorded port")
    print(f"Matched {count} upstream proof files. {changed} have changes beyond the header and imports.")
    print("Matched the separate comparator definitions and theorem signature.")
    print("The two model files and the final Fock theorem match after import normalization.")
