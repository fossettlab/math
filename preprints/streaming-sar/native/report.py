"""Regenerate the numerical table and paired ranges from both CPU traces."""
from pathlib import Path
from statistics import median
from math import sqrt
import json

ROOT = Path(__file__).resolve().parent


def main() -> None:
    """Summarize paired trials, preserving failed controls and file errors."""
    rows = []
    for host,name in [('Arm','results'),('Xeon','compute2')]:
        d = json.loads((ROOT/(name+'.json')).read_text())
        assert len(d['times']) == 128
        for length in [2048,4096]:
            baseline = None
            for method in ['full','pivot','thin','uniform']:
                key = f'{length}-{method}'
                result = d['results'][key]
                timings = sorted((r for r in d['times'] if r['case']==key),
                                 key=lambda r:r['repeat'])
                assert [r['repeat'] for r in timings] == list(range(16))
                times = [r['total'] for r in timings]
                if method=='full':
                    baseline = times
                saves = [100*(1-t/b) for b,t in zip(baseline,times,strict=True)]
                err = result['error']*100
                worst = max(a['error'] for a in result['files'])*100
                if method!='uniform':
                    assert all(r['peak']==r['reference_peak'] for r in [result,*result['files']])
                print(host,key, 'percent error, max file',err,worst,'paired % savings',
                      min(saves),median(saves),max(saves),'wins',sum(x>0 for x in saves))
                if method!='uniform':
                    setup = median(r['setup'] for r in timings)
                    rows.append(f'{host} & {length} & {method} & {err:.5f} & '
                                f'{setup:.2f} & {median(times):.2f} & {median(saves):.1f}'+r' \\')
    (ROOT/'paired.tex').write_text('\n'.join(rows)+'\n')
    residual = json.loads((ROOT/'residual.json').read_text())
    print('Residual / row norm', [v/sqrt(469*424) for v in residual['frobenius']])


if __name__ == '__main__':
    main()
