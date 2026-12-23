"""Run complete Python checks. Use --core to skip redundant audits."""
from pathlib import Path
import sys,subprocess
if not __debug__ or sys.version_info < (3,10): raise RuntimeError("Use Python >=3.10 without -O")
here=Path(__file__).resolve().parent
scripts=['tables','verify','axisaudit','register','bridge','frequencies','verify_ball56']
if '--core' not in sys.argv: scripts+=['crosscheck','solid','family','independent56']
for script in scripts:
    print('---',script,flush=True)
    subprocess.run([sys.executable,'-B',script+'.py'],cwd=here,check=True)
print('All requested checks passed.')
