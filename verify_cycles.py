"""Replay the new strip modules with Lean 4.36 and check 36 map bounds.

Run from the repository root with the pinned toolchain and PyYAML.
python3 verify_cycles.py

This is an external self-check, not a replacement for the project's CI.
The trust boundary is the unchanged upstream dependencies in this checkout.
Each of the five new modules is replayed with Lean's leanchecker. The separate
statement / axiom pass uses the project definitions, with their bodies copied
unchanged from scripts/check_lean.lean at run time.
Manas Agarwal with OpenAI Codex. MIT license.
"""
import json, os, subprocess, sys, tempfile
from pathlib import Path
import yaml

root=Path(__file__).resolve().parent
formal=root/'formal'
prefix='LeapsInBounds.Proofs.MapFoldingCycles'
groups={'9To12':range(8,13),'13To15':range(13,16),'16To18':range(16,19)}
modules=['LeapsInBounds.Proofs.MapFoldingStripStep','LeapsInBounds.Proofs.FoldingCycles']+[prefix+k for k in groups]

def run(*args):
    print('Running',*args,flush=True)
    subprocess.run(args,cwd=formal,check=True)

def targets(k):
    out=[]
    for w in groups[k]:
        for h,first in ((3,16),(4,13),(5,11),(6,9),(7,8)):
            if w<first or h==4 and w in (13,16):continue
            key=f'map-folding-{h}-{w}'
            name=key+('-upper-strip' if w>8 and h%2 else '-upper-cycle')
            c=yaml.safe_load((root/'certificates'/'map-folding'/(name+'.yml')).read_text('utf8'))
            mod=prefix+k
            thm=mod+f'.upper_{h}_{w}'
            if (c['constant'],c['bound'],c['kind'],c['lean'])!=(key,'upper','lean',dict(module=mod,theorem=thm)):
                raise ValueError(name)
            if type(c['value']) is not int or c['value']<=0:raise ValueError(name)
            out.append(dict(id=name,statementModule='LeapsInBounds.Statements.Folding',
                statement='LeapsInBounds.Folding.UpperBound',args=[h,w,c['value']],
                proofModule=mod,theorem=thm))
    return out

main=r'''
def main (args : List String) : IO UInt32 := do
  let [path] := args | throw <| IO.userError "expected a certificate file"
  let json ← IO.ofExcept <| Json.parse (← IO.FS.readFile path)
  let group ← IO.ofExcept <| json.getArr? >>= (·.toList.mapM Cert.ofJson)
  initSearchPath (← findSysroot)
  let modules := ((group.map (·.statementModule)) ++ (group.map (·.proofModule))).eraseDups
  let env ← importModules (modules.map ({ module := · })).toArray {}
  let disallowed := disallowedAxioms env (group.map (·.thm))
  for c in group do
    if let some err ← check env c then
      throw <| IO.userError s!"{c.id}: {err}"
    if let some axs := disallowed.get? c.thm then
      throw <| IO.userError s!"{c.id}: forbidden axioms {axs}"
    IO.println s!"Checked statement and axiom dependencies for {c.id}."
  return 0
'''

def verify():
    text=(root/'scripts'/'check_lean.lean').read_text('utf8')
    definitions=text[text.index('import Lean\n'):text.index('/-- Modules whose compiled files')]
    if 'def check (' not in definitions or 'def disallowedAxioms (' not in definitions:
        raise RuntimeError("Check the version of scripts/check_lean.lean.")
    for m in modules:
        run('leanchecker','-v',m)
        print('Kernel replay passed for',m,flush=True)
    count=0
    with tempfile.TemporaryDirectory() as d:
        script=Path(d)/'StatementChecks.lean'
        data=Path(d)/'strip-check.json'
        script.write_text(definitions+main,encoding='utf8',newline='\n')
        for k in groups:
            items=targets(k)
            count+=len(items)
            data.write_text(json.dumps(items),encoding='utf8')
            run('lean','--run',str(script),str(data))
    if count!=36:raise ValueError('certificate count')
    print('Checked all five new modules and all 36 bounds.',flush=True)

if __name__=='__main__':
    if sys.argv[1:]==['--inside-lake']:
        verify()
    elif not sys.argv[1:]:
        os.environ.setdefault('LEAN_NUM_THREADS','1')
        run('lake','build',*modules)
        run('lake','env',sys.executable,str(Path(__file__).resolve()),'--inside-lake')
    else:raise SystemExit('Usage: python3 verify_cycles.py')
