"""Fixed row budget and paired replay on the Sandia acquisition."""
from pathlib import Path
import json
import sys
import platform
import numpy as np
import scipy
from benchmark import run, setup, score, PASSES
from rvr import ROOT, load_rvr, SCALES

LENGTHS = (4096,16384)
METHODS = ('full','thin')


def test(folder: Path, name: str) -> None:
    """Check both nominal geometries without optimizing row count on the image."""
    args = load_rvr(folder,name)
    f,pos,data,x,y,_ = args
    ref = np.load(ROOT/(name+'.npy'),allow_pickle=False)
    ids,_,w = setup('thin',f,pos,y)
    cases = [(n,m) for n in LENGTHS for m in METHODS]
    out = dict(numpy=np.__version__, scipy=scipy.__version__,system=platform.platform(),
               shape=list(data.shape),ids=ids.tolist(),weight_norm=float(np.linalg.norm(w)),
               grid=[float(np.diff(v)[0]) for v in (x,y)],band=f[[0,-1]].tolist(),
               metrics={},times=[])
    images = {}
    for n in (2048,*LENGTHS):
        for m in METHODS:
            key = f'{n}-{m}'
            img,_ = run(args,n,m)
            images[key] = img
            out['metrics'][key] = dict(**score(ref,img),to_full=score(images[f'{n}-full'],img)['error'])
            print(name,key,out['metrics'][key],flush=True)
    for repeat in range(PASSES):
        for i in np.roll(np.arange(len(cases)),-repeat):
            n,m = cases[i]
            key = f'{n}-{m}'
            img,clock = run(args,n,m)
            np.testing.assert_array_equal(img,images[key])
            out['times'].append(dict(case=key,repeat=repeat,**clock))
    for n in LENGTHS:
        full,thin = (np.array([r['total'] for r in out['times'] if r['case']==f'{n}-{m}']) for m in METHODS)
        saved = 100*(1-thin/full)
        print(name,n,'medians (ms), paired min/median/max (%)',np.median(full),np.median(thin),
              saved.min(),np.median(saved),saved.max(),flush=True)
    (ROOT/(name+'.json')).write_text(json.dumps(out,allow_nan=False,indent=2)+'\n')


if __name__ == '__main__':
    for mode in SCALES:
        test(Path(sys.argv[1]),mode)
