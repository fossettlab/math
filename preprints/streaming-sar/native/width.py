"""Double only the cross-range spacing and compare with all rows at each width."""
import json
import sys
from pathlib import Path
import numpy as np
from benchmark import run, score, setup
from data import ROOT, load


def main(folder: Path) -> None:
    """Recompute the geometry-only interpolant for each width."""
    f,pos,data,x,y,ends = load(folder)
    out = {}
    for scale in (1,2):
        args = f,pos,data,x,y*scale,ends
        ref,_ = run(args,4096,'full')
        row = {}
        for method in ('pivot','thin','uniform'):
            z,_ = run(args,4096,method)
            ids,_,w = setup(method,f,pos,y*scale)
            row[method] = dict(error=score(ref,z)['error'],ids=ids.tolist(),
                               norm=float(np.linalg.norm(w)))
        out[str(scale)] = row
        print(scale,[(m,r['error']) for m,r in row.items()])
    (ROOT/'width.json').write_text(json.dumps(out,indent=2,allow_nan=False)+'\n')


if __name__ == '__main__':
    main(Path(sys.argv[1]))
