"""Evaluate the stored finite model on both recorded drives through final lag."""
import hashlib
import json
from pathlib import Path
import sys
import numpy as np
from data import C, ROOT, load
sys.path.insert(0,str(ROOT.parent/'certificate'))
from stream import Stream


def compare(data: np.ndarray) -> dict:
    """Use independent linear convolution and range FFT accumulation."""
    stride,rest = divmod(data.shape[1]-1,257)
    ids = rest//2+stride*np.arange(258)
    drive = data[:,ids]
    assert stride>0 and np.isfinite(drive).all()
    pulses = np.pad(drive,((0,320),(0,0)))
    model = Stream()
    y = np.stack([model.step(v) for v in pulses])
    tail = 0.
    exact_tail = 0.
    # The homogeneous tail is estimated by a geometric series on the state.
    for p,_,state in model.groups:
        gram = 1/(1-p.conj()[:,None]*p[None,:])
        energy = np.vdot(state,gram@state)
        assert abs(energy.imag)<1e-9*max(1.,energy.real) and energy.real>=0.
        exact_tail += energy.real
        tail += len(p)*np.linalg.norm(state)**2/(1-np.max(abs(p))**2)
    r = 30+np.arange(256)*C/6e9
    d = np.hypot(r,((160-np.arange(321))/75)[:,None])
    step = 3e9/257
    f = 6e9+step*np.arange(258)
    ref = np.empty_like(y)
    freq = np.fft.fft(pulses,axis=0)
    for j in range(0,256,4):
        taps = np.exp(4j*np.pi/C*d[:,j:j+4,None]*f)/np.sqrt(258*321)
        a = np.fft.fft(taps,n=len(pulses),axis=0)
        ref[:,j:j+4] = np.fft.ifft(np.einsum('trq,tq->tr',a,freq),axis=0)
    size = 2048
    t = 2*d/C*step*size
    k = np.floor(t).astype(int)
    u = t-k
    weights = [-u*(u-1)*(u-2)/6,(u+1)*(u-1)*(u-2)/2,
               -(u+1)*u*(u-2)/2,(u+1)*u*(u-1)/6]
    carrier = np.exp(4j*np.pi/C*(6e9+129*step)*d)/np.sqrt(258*321)
    grid = np.zeros(size,complex)
    fft = np.zeros_like(y)
    indices = [(k+j-1)%size for j in range(4)]
    for i,v in enumerate(drive):
        grid[(np.arange(258)-129)%size] = v
        z = np.fft.ifft(grid,norm='forward')
        fft[i:i+321] += carrier*sum(w*z[idx] for w,idx in zip(weights,indices,strict=True))
    a = np.linalg.norm(y-ref)
    b = np.linalg.norm(ref)
    assert exact_tail <= tail
    return dict(infinite=np.sqrt(a*a+exact_tail)/b,samples=len(drive),observed=a/b,with_tail_upper=np.sqrt(a*a+tail)/b,
                fft=np.linalg.norm(fft-ref)/b, gain=b/np.linalg.norm(drive))


def main(folder: Path) -> None:
    """Verify source bytes before decoding little-endian Sandia samples."""
    for name,meta in json.loads((ROOT/'sandia.json').read_text()).items():
        assert hashlib.sha256((folder/name).read_bytes()).hexdigest()==meta['sha256']
    iq = np.fromfile(folder/'rvr.phs',dtype='<i2').reshape(1999,1800,2)
    rvr = iq[:,:,0].astype(float)+1j*iq[:,:,1].astype(float)
    results = dict(gotcha=compare(load(folder)[2]),sandia=compare(rvr))
    (ROOT/'lines.json').write_text(json.dumps(results,indent=2,allow_nan=False)+'\n')


if __name__=='__main__':
    main(Path(sys.argv[1]))
