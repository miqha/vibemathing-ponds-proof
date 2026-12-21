"""Replay the released certificates / Проверка опубликованных сертификатов."""
from pathlib import Path
import argparse
import os
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
RANK = Path("problems/three-resource-sharing/experiments/rank-extension")


def run(directory, script, *args, reference=None, save=None):
    cmd = [sys.executable, "-B", *map(str, (script, *args))]
    print("+ python3", *cmd[1:], flush=True)
    if reference is None:
        subprocess.run(cmd, check=True, cwd=directory)
        return
    actual = subprocess.check_output(cmd, cwd=directory)
    if actual != (directory / reference).read_bytes():
        raise SystemExit(f"Output mismatch / Расхождение с {reference}")
    if save is not None:
        save.write_bytes(actual)
    print("OK", reference, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=3, help="workers / число процессов")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs >= 1")
    if not __debug__ or os.environ.get("PYTHONOPTIMIZE"):
        parser.error("Enable assertions / Включите проверки assert")
    if not shutil.which("c++"):
        parser.error("C++17 compiler required / Требуется компилятор c++ с поддержкой C++17")
    with tempfile.TemporaryDirectory(prefix="ponds-") as work:
        root = Path(work) / "supplement"
        shutil.copytree(ROOT, root, ignore=shutil.ignore_patterns("__pycache__",".DS_Store"))
        run(root, "threshold/run.py")
        run(root, "experiments/short1217/check_four.py", reference="experiments/short1217/check_four.log")
        run(root, "experiments/pivot1216/check_figures.py")
        run(root, "-m", "unittest", "discover", "-s", "experiments", "-v")
        run(root, "experiments/pivot1215/two_paths.py")
        run(root, "experiments/positive1216/two-min.py", "replay",
            reference="experiments/positive1216/two-min/stdout.txt")
        run(root, "verify.py")
        run(root / RANK, "proof-replay.py", reference="proof-result.json")
        run(root / RANK, "proof-controls.py")
        five = Path("experiments/negative1215/all_five.py")
        cases = Path(work) / "cases.txt"
        run(root, five, "--list", reference=five.with_name("all_five-list.log"), save=cases)
        run(root, "experiments/pivot1215/five_cover.py", cases)
        run(root, five, "--jobs", args.jobs, reference=five.with_name("all_five.log"))
        print("PASS 103 certificates, 13345858 RUP clauses")
        print("All checks passed / Все проверки пройдены")


if __name__ == "__main__":
    main()
