"""Check from source in an empty directory. Requires Lean 4.19.0 and Std."""
from pathlib import Path
import os
import re
import shutil
import subprocess
import tempfile

here = Path(__file__).resolve().parent
lean = os.environ.get('LEAN', 'lean')
modules = ['SquareTables', 'Short', 'Long', 'StreamStep', 'Centralizer']
print(subprocess.check_output([lean, '--version'], text=True).strip(), flush=True)
with tempfile.TemporaryDirectory(prefix='check-square-') as d:
    env = dict(os.environ, LEAN_PATH=d)
    for name in modules:
        source = name + '.lean'
        print('Checking', source, flush=True)
        shutil.copyfile(here / source, Path(d) / source)
        step = subprocess.run([lean, '--trust=0', '-DwarningAsError=true',
                               '-o', name + '.olean', source],
                              cwd=d, env=env, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, text=True)
        print(step.stdout, end='', flush=True)
        step.check_returncode()
        if name == 'StreamStep':
            proof = re.search(r"'StreamStep.finite_drop' depends on axioms: \[([^\]]*)\]", step.stdout)
            if not proof or set(proof[1].split(', ')) != {'propext', 'Quot.sound'}:
                raise SystemExit('Unexpected stream certificate axiom report')
            print('Checked the finite stream inequalities.', flush=True)
    m = re.search(r"'MissingRow.counterexample' depends on axioms: \[([^\]]*)\]", step.stdout)
    if not m or set(m[1].split(', ')) != {'propext', 'Classical.choice', 'Quot.sound'}:
        raise SystemExit('Unexpected axiom report')
print('Checked the counterexample on Fin 135.')
