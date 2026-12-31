"""Quick checks in a clean copy of the reproducibility package."""
from pathlib import Path
import csv, json, subprocess, sys, math
ROOT=Path(__file__).resolve().parent

def run(program):
    return subprocess.check_output([sys.executable,'-B',program+'.py'],cwd=ROOT,text=True)
def report(file):
    return json.loads((ROOT/(file+'.json')).read_text(encoding='utf-8-sig'))
def load(file):
    with (ROOT/file).open(encoding='utf-8-sig') as f:return list(csv.DictReader(f))
def key(r):return (round(float(r['e']),14),r['model'])

def check():
    if not __debug__:raise RuntimeError('Do not disable assertions')
    for script in ['exact_checks','certificate']:
        assert json.loads(run(script))==report(script)
        print(script,'matched')
    print(run('witness').strip())
    h=report('limits')
    assert h['stability_tuples']==16384 and h['precision']==76
    assert len(h['cyclic'])==36 and h['binary_residual']<1e-12
    for r in h['cyclic']:
        assert r['stationarity']<1e-30
        if r['delta']==1e-12:assert abs(r['ratio']-r['coefficient'])<1e-9
    result=report('optimization')
    vals={key(r):float(r['score']) for r in load('cyclic.csv')}
    assert len(vals)==840
    for r in load('cyclic.csv'):
        e=float(r['e'])
        assert abs((1+math.sqrt((1+8*e*(1-e))/3))/2-float(r['R']))<1.e-14
        assert abs(float(r['binary'])-float(r['loss'])/5-vals[key(r)])<1.e-14
        assert abs(float(r['gap'])+vals[key(r)]-float(r['R']))<1.e-14
        assert float(r['cover_margin'])<=1.e-8 and float(r['matrix_error'])<=1.e-13
        assert float(r['KKT_residual'])<1.e-9
    for rule in ('mean','cap'):
        assert result[rule]['samples']==420
        assert sum(k[1]==rule for k in vals)==420
    n=near=0
    for file in ('asymmetric.csv','dim6.csv','general.csv'):
        rr=load(file)
        assert len(rr)==len({key(r) for r in rr})==92
        n+=sum(int(r["starts"]) for r in rr)
        good=sum(int(r['within_1e_minus_10']) for r in rr)
        near+=good
        assert result[file]['near_best']==good
        for r in rr:
            assert abs(vals[key(r)]-float(r['score']))<1.e-12
            assert float(r['cyclic_spread'])<2.e-10
            t=[float(r['t'+str(j)]) for j in range(1,5)]
            assert (max(t) if r['model']=='cap' else sum(t)/4)<=float(r['e'])+1.e-11
    print(n,'starts,',near,'within 1e-10 of corresponding best')
    assert n==8832
    # The comparison points are graphical values, not optimization bounds.
    pts=load('comparison_points.csv')
    d=[float(r['pdf_y'])-vals[float(r['e']),'cap'] for r in pts]
    assert len(d)==9 and min(d)>0.000055 and max(d)<0.000210
    print('Checked 840 cyclic rows, 276 independent winners and nine plotted points.')
    print('Recorded results and exact checks are consistent.')
if __name__=='__main__':check()
