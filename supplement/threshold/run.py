"""Run both proofs of the finite checks from any directory. Standard Python 3.10+."""
from pathlib import Path
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parent
if not __debug__ or sys.version_info < (3,10):
    raise SystemExit("Use Python 3.10 or later without -O or -OO.")

def run(name,*args):
    print(">>>",name,flush=True)
    subprocess.run([sys.executable,"-I","-B",str(root/name),*args],check=True,cwd=root)

if __name__=="__main__":
    run("check.py")
    run("replay.py")
    run("examples.py")
    run("check_moves.py")
    with tempfile.TemporaryDirectory() as d:
        run("extract.py",d)
        for file in ("trace.json","objects.json"):
            if (Path(d)/file).read_bytes() != (root/"tree"/file).read_bytes():
                # Iteration over sets need not have the same order across Python builds.
                print("Serialization differs. Checking the regenerated proof separately.")
                run("replay.py",d)
                break
        else:
            print("Recorded and reconstructed trees match byte for byte.")
    print("PASS threshold")
