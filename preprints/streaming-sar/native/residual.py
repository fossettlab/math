"""Full nominal operator residual over every frequency and every pulse."""
import json
import sys
from pathlib import Path
import numpy as np
from data import C, N, ROOT, load
from benchmark import setup

FFT = 4096


def kernels(f: np.ndarray, delta: np.ndarray) -> tuple:
    """Return direct and cubic-interpolated responses to all unit drives."""
    step = (f[-1]-f[0])/(len(f)-1)
    m = len(f)//2
    center = f[0]+m*step
    t = (2*delta*step*FFT/C)[:,:,None]
    k = np.floor(t)
    u = t-k
    q = 2j*np.pi*(np.arange(len(f))-m)/FFT
    phase = 4j*np.pi/C*delta[:,:,None]
    direct = np.exp(phase*f)
    coeff = (-u*(u-1)*(u-2)/6,(u+1)*(u-1)*(u-2)/2,
             -(u+1)*u*(u-2)/2,(u+1)*u*(u-1)/6)
    interp = np.exp(phase*center+k*q)*sum(
        w*np.exp(q*(j-1)) for j,w in enumerate(coeff))
    return direct.reshape(N,-1),interp.reshape(N,-1)


def main(folder: Path) -> None:
    """Accumulate squared residuals without forming the complete operator."""
    f,pos,data,xs,ys,_ = load(folder)
    ids,missing,weights = setup('thin',f,pos,ys)
    saved = json.loads((ROOT/'results.json').read_text())['results']['4096-thin']
    assert ids.tolist()==saved['ids']
    totals = np.zeros(3)
    image = np.zeros((N,N),complex)
    for i,((x,y,z,r),raw) in enumerate(zip(pos,data,strict=True)):
        delta = np.sqrt((x-xs)**2+(y-ys[:,None])**2+z*z)-r
        direct,fast = kernels(f,delta)
        totals[0] += np.linalg.norm(fast-direct)**2
        totals[1] += np.linalg.norm(weights@direct[ids]-direct[missing])**2
        fast[missing] = weights@fast[ids]
        totals[2] += np.linalg.norm(fast-direct)**2
        image += fast.reshape(N,N,-1)@raw
        if i%100==0:
            print(i,totals,flush=True)
    ref = np.load(ROOT/'reference.npy',allow_pickle=False).sum(axis=0)
    gain = np.linalg.norm(ref)/np.linalg.norm(data)
    error = np.linalg.norm(image-ref)/np.linalg.norm(ref)
    assert abs(error-saved['error'])<1e-8
    result = dict(frobenius=np.sqrt(totals).tolist(),gain=float(gain),
                  ratio=(np.sqrt(totals)/gain).tolist(),error=float(error))
    (ROOT/'residual.json').write_text(json.dumps(result,indent=2,allow_nan=False)+'\n')


if __name__=='__main__':
    main(Path(sys.argv[1]))
