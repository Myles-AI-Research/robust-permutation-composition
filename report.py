"""Reconstruct aggregate summaries or compare a fixed-work rerun."""
import json,sys
from collections import defaultdict
from pathlib import Path
from statistics import mean,median
def load(path):
    rows={}
    for line in Path(path).read_text(encoding='utf-8').splitlines():
        a=json.loads(line)
        k=tuple(a[n] for n in ('design','case','name','seed'))
        assert k not in rows
        data=bytes.fromhex(a['mask'])
        assert sum(x.bit_count() for x in data)==a['a6'] and len(data)==160
        assert a['overrun']==bool(a['steps'] and a['sec']>2)
        rows[k]=a
    assert len(rows)==720,len(rows)
    for (d,c,n,s),a in rows.items():
        ref=rows[d,c,'plain',s]
        m=int(a['mask'],16); p=int(ref['mask'],16)
        assert a['gain']==(m&~p).bit_count() and a['harm']==(p&~m).bit_count()
        assert a['N']==(960 if d=='thin' else 1920)
        if n=='compiled':assert m==int(rows[d,c,'spectral-refit',s]['mask'],16)
    return rows
def summary(data):
    groups=defaultdict(list)
    for k,a in data.items():groups[k[:-1]].append(a)
    print('design case name a3 a6 min6 a12 raw6 bac reverse abstain% gains harms med_ms infer_ms timed6 timed_n bad/pairs corrected/harmed')
    for k,g in groups.items():
        assert len(g)==6
        def avg(col):return round(mean(x[col] for x in g)/12.8,2)
        timed=[x['timed6']/12.8 for x in g if x.get('timed6') is not None]
        def counts(name):
            v=[a[name] for a in g if a[name] is not None]
            return '/'.join(str(sum(u)) for u in zip(*v)) or '-'
        print(*k,avg('a3'),avg('a6'),round(min(x['a6'] for x in g)/12.8,2),
            *(avg(c) for c in ('a12','raw6','bac','reverse','abstain')),
            *(sum(x[c] for x in g) for c in ('gain','harm')),
            round(1000*median(x['sec'] for x in g),2),
            round(median(x['infer_ms'] for x in g),3),
            round(mean(timed),2) if timed else '-',len(timed),counts('pairs'),counts('label_edits'))
    print('Fixed-work timeouts', [k for k,x in data.items() if x['overrun']])
if __name__=='__main__':
    data=load(Path(__file__).with_name('results.jsonl'))
    if len(sys.argv)==1:summary(data)
    else:
        other=load(sys.argv[1])
        diff=[(k,n) for k,row in data.items() for n in row
            if n not in ('sec','infer_ms','timed6','timed_steps','overrun') and row[n]!=other[k][n]]
        if diff:raise SystemExit(str((len(diff),diff[:10])))
        print('All fixed-work fields match. Timings and deadline fields excluded.')
