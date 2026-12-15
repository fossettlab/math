"""Generate the image cross section at the brightest direct pixel."""
import sys
from pathlib import Path
import numpy as np
from data import ROOT, load
from benchmark import run


def main(folder: Path) -> None:
    """Report image and complex residuals relative to the global peak."""
    ref = np.load(ROOT/'reference.npy',allow_pickle=False).sum(axis=0)
    args = load(folder)
    full,_ = run(args,4096,'full')
    thin,_ = run(args,4096,'thin')
    i,j = np.unravel_index(abs(ref).argmax(),ref.shape)
    a = np.column_stack([abs(x[:,j])/abs(ref[i,j]) for x in (ref,full-ref,thin-ref)])
    if not np.isfinite(a).all() or np.min(a)<=0:
        raise ValueError("Nonpositive or nonfinite profile magnitude")
    np.savetxt(ROOT/'profile.dat',np.column_stack([args[4],20*np.log10(a)]),
               header='y direct full thin',comments='',fmt='%.9g')


if __name__=='__main__':
    main(Path(sys.argv[1]))
