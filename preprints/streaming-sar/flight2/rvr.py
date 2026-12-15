"""Sandia RVR nominal geometry. See METHODS.md for the units sensitivity."""
import ctypes as ct
import hashlib
import json
from pathlib import Path
import struct
import sys
import numpy as np
from benchmark import REAL, COMPLEX, lib
from data import ROOT, N, C

direct = lib.direct
direct.argtypes = [ct.c_int]*3+[REAL]*3+[COMPLEX,ct.c_double,ct.c_double,COMPLEX]
direct.restype = None
SCALES = {'au2':1., 'reader':1/(2*np.pi)}


def load_rvr(folder: Path, mode: str) -> tuple:
    """Keep all pulses and channels. Rotate pointing vectors to the focus plane."""
    for name,meta in json.loads((ROOT/'sandia.json').read_text()).items():
        if hashlib.sha256((folder/name).read_bytes()).hexdigest()!=meta['sha256']:
            raise ValueError(name)
    aux = (folder/'rvr.au2').read_bytes()
    pulses,count = struct.unpack_from('<ii',aux,44)
    assert (pulses,count)==(1999,1800) and len(aux)==44*(5+pulses)
    normal = np.array(struct.unpack_from('<3f',aux,88))
    normal /= np.linalg.norm(normal)
    f0,fs,rate,r0 = struct.unpack_from('<4f',aux,132)
    records = np.array([struct.unpack_from('<5f3d',aux,44*(t+5)) for t in range(pulses)])
    assert np.all(records[:,3:]==[0,1,0,0,0])
    xyz = records[:,:3]
    y = np.cross(normal,xyz[pulses//2])
    y /= np.linalg.norm(y)
    x = np.cross(y,normal)
    rot = np.stack([x,y,normal])
    np.testing.assert_allclose(rot@rot.T,np.eye(3),atol=1e-14)
    pos = np.ascontiguousarray(np.column_stack([xyz@rot.T,np.linalg.norm(xyz,axis=1)]))
    f = SCALES[mode]*(f0+np.linspace(0,count, count)*rate/fs)
    iq = np.fromfile(folder/'rvr.phs',dtype='<i2').reshape(pulses,count,2)
    data = iq[:,:,0].astype(float)+1j*iq[:,:,1].astype(float)
    axis = np.arange(N)-(N-1)/2
    xs = axis*C/(2*np.ptp(f))
    ys = axis*C/(4*f.mean()*np.ptp(pos[:,1]/pos[:,3]))
    assert all(np.isfinite(v).all() for v in (pos,f,xs,ys,data))
    return f,pos,data,xs,ys,np.array([pulses])


def control(args: tuple, mode: str) -> None:
    """Evaluate every pixel and check independent exponential sums at nine pixels."""
    f,pos,data,xs,ys,_ = args
    assert len(f)%8 == 0
    image = np.zeros((N,N),complex)
    step = np.ptp(f)/(len(f)-1)
    for p,row in zip(pos,data,strict=True):
        direct(N,N,len(f),p,xs,ys,row,float(f[0]),float(step),image)
    ids = [0,N//2,N-1]
    a,b = np.meshgrid(xs[ids],ys[ids])
    slow = np.zeros_like(a,dtype=complex)
    for (x,y,z,r),row in zip(pos,data,strict=True):
        d = np.sqrt((x-a)**2+((y-b)**2+z*z))-r
        slow += np.exp((4j*np.pi/C)*d[:,:,None]*f)@row
    assert np.isfinite(image).all()
    delta = np.linalg.norm(image[np.ix_(ids,ids)]-slow)/np.linalg.norm(slow)
    print(mode,f[[0,-1]],np.diff(xs)[0],np.diff(ys)[0],delta,flush=True)
    assert delta<1e-7
    np.save(ROOT/(mode+'.npy'),image,allow_pickle=False)


if __name__=='__main__':
    for name in SCALES:
        control(load_rvr(Path(sys.argv[1]),name),name)
