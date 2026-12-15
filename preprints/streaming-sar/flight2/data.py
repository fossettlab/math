"""Read pinned GOTCHA files and form the double-precision direct reference."""
from pathlib import Path
import hashlib
import json
import numpy as np
from scipy.io import loadmat

ROOT = Path(__file__).resolve().parent
C = 299792458.
N = 96


def load(folder: Path) -> tuple:
    """Verify hashes and preserve all measured samples and sensor positions."""
    blocks = []
    for name, source in sorted(json.loads((ROOT/'sources.json').read_text()).items()):
        file = folder / name
        if hashlib.sha256(file.read_bytes()).hexdigest() != source['sha256']:
            raise ValueError(name)
        blocks.append(loadmat(file, simplify_cells=True)['data'])
    f = blocks[0]['freq'].astype(float)
    assert all(np.array_equal(b['freq'], f) for b in blocks)
    pos = np.ascontiguousarray(np.column_stack([
        np.concatenate([b[key] for b in blocks]) for key in ('x','y','z','r0')]), float)
    data = np.ascontiguousarray(np.hstack([b['fp'] for b in blocks]).T, complex)
    assert pos.shape == (469,4) and data.shape == (469,424)
    assert all(np.isfinite(a).all() for a in (pos, data, f))
    ax = np.arange(N)-(N-1)/2
    xs = ax*C/(2*np.ptp(f))
    ys = ax*C/(4*f.mean()*np.ptp(pos[:,1]/pos[:,3]))
    return f,pos,data,xs,ys,np.cumsum([len(b['x']) for b in blocks])


def reference(folder: Path) -> None:
    """Sum the exact nominal spherical phase over each file separately."""
    f,pos,data,xs,ys,ends = load(folder)
    images = np.zeros((len(ends),N,N),complex)
    for t, ((x,y,z,r),raw) in enumerate(zip(pos,data,strict=True)):
        d = np.sqrt((x-xs)**2+(y-ys[:,None])**2+z*z)-r
        block = np.searchsorted(ends,t,side='right')
        for j in range(0,N,8):
            images[block,j:j+8] += np.exp(4j*np.pi/C*d[j:j+8,:,None]*f) @ raw
    assert np.isfinite(images).all()
    np.save(ROOT/'reference.npy',images,allow_pickle=False)


if __name__ == '__main__':
    import sys
    reference(Path(sys.argv[1]))
