"""Paired streaming spotlight tests against a direct spherical sum."""
import ctypes as ct
import json
import platform
import sys
from pathlib import Path
from time import perf_counter_ns
import numpy as np
import scipy
from scipy.linalg import qr
from data import C, N, ROOT, load

RANK = 64
LENGTHS = (2048,4096)
DESIGNS = ('full','pivot','uniform','thin')
PASSES = 16
REAL = np.ctypeslib.ndpointer(dtype=np.float64, flags='C_CONTIGUOUS')
COMPLEX = np.ctypeslib.ndpointer(dtype=np.complex128, flags='C_CONTIGUOUS')
lib = ct.CDLL(str(ROOT/'interp.so'))
update = lib.accumulate
update.argtypes = [ct.c_int]*3+[REAL]*3+[COMPLEX,ct.c_double,ct.c_double,COMPLEX]
update.restype = None


def setup(design: str, f: np.ndarray, pos: np.ndarray, ys: np.ndarray) -> tuple:
    """Select rows using geometry alone and store only missing-row weights."""
    if design == 'full':
        return np.arange(N),np.empty(0,int),np.empty((0,N),complex)
    slopes = (pos[:,1]/pos[:,3])[:,None]*f[[0,-1]]
    modes = np.exp(-4j*np.pi/C*ys[:,None]*slopes.ravel())
    if design == 'thin':
        modes = np.linalg.qr(modes.conj().T,mode='r').conj().T
    basis = np.linalg.svd(modes,full_matrices=False)[0][:,:RANK]
    if design in ('pivot','thin'):
        ids = qr(basis.T, pivoting=True,mode='economic')[2][:RANK]
    else:
        ids = np.rint(np.linspace(0,N-1,RANK)).astype(int)
    ids = np.sort(ids)
    missing = np.setdiff1d(np.arange(N),ids)
    weights = np.linalg.solve(basis[ids].T,basis[missing].T).T.copy()
    return ids,missing,weights


def run(args: tuple, length: int, design: str, section: slice = slice(None)) -> tuple:
    """Time a complete replay, including setup and output reconstruction."""
    f,pos,data,xs,ys,_ = args
    start = perf_counter_ns()
    ids,missing,weights = setup(design,f,pos,ys)
    rows = ys[ids]
    half = len(f)//2
    step = (f[-1]-f[0])/(len(f)-1)
    center = f[0]+half*step
    buf = np.zeros(length,complex)
    img = np.zeros((len(ids),N),complex)
    ready = perf_counter_ns()
    for p,raw in zip(pos[section],data[section],strict=True):
        buf[-half:] = raw[:half]
        buf[:len(f)-half] = raw[half:]
        z = np.fft.ifft(buf,norm='forward')
        update(len(ids),N,length,p,xs,rows,z,step,center,img)
    done = perf_counter_ns()
    if len(missing):
        expanded = np.empty((N,N),complex)
        expanded[ids] = img
        expanded[missing] = weights @ img
        img = expanded
    end = perf_counter_ns()
    return img,dict(setup=(ready-start)/1e6,stream=(done-ready)/1e6,
                    expand=(end-done)/1e6,total=(end-start)/1e6)


def score(ref: np.ndarray, img: np.ndarray) -> dict:
    """Evaluate all complex pixels without rescaling or rephasing."""
    assert np.isfinite(img).all() and np.linalg.norm(ref)>0
    return dict(error=float(np.linalg.norm(img-ref)/np.linalg.norm(ref)),
                peak=int(np.abs(img).argmax()),reference_peak=int(np.abs(ref).argmax()))


def main(folder: Path) -> None:
    """Run one warmup and a balanced sequence of cyclic presentation orders."""
    args = load(folder)
    ref = np.load(ROOT/'reference.npy',allow_pickle=False)
    out = dict(numpy=np.__version__,scipy=scipy.__version__,platform=platform.platform(),
               ends=args[-1].tolist(),results={},times=[])
    cases = [(n,m) for n in LENGTHS for m in DESIGNS]
    images = {}
    for n,m in cases:
        k = f'{n}-{m}'
        images[k],_ = run(args,n,m)
        row = score(ref.sum(axis=0),images[k])
        row['files'] = []
        for i,(a,b) in enumerate(zip([0,*args[-1][:-1]],args[-1],strict=True)):
            row['files'].append(score(ref[i],run(args,n,m,slice(a,b))[0]))
        row['relative_to_full'] = score(images[f'{n}-full'],images[k])['error']
        ids,_,weights = setup(m,args[0],args[1],args[4])
        row['ids'] = ids.tolist()
        row['norm'] = float(np.linalg.norm(weights)) 
        if m=='thin':
            row['relative_to_pivot'] = score(images[f'{n}-pivot'],images[k])['error']
        out['results'][k] = row
    for j in range(PASSES):
        for index in np.roll(np.arange(len(cases)), -j):
            n,m = cases[index]
            k = f'{n}-{m}'
            img,times = run(args,n,m)
            np.testing.assert_array_equal(img,images[k])
            out['times'].append(dict(case=k,repeat=j,**times))
    for k,v in out['results'].items():
        rows = [r for r in out['times'] if r['case']==k]
        med = {c:float(np.median([r[c] for r in rows])) for c in ('setup','stream','expand','total')}
        print(k,v['error'],max(s['error'] for s in v['files']),v['relative_to_full'],med)
    (ROOT/'results.json').write_text(json.dumps(out,indent=2,allow_nan=False)+'\n')


if __name__ == '__main__':
    main(Path(sys.argv[1]))
