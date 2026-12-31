"""Cyclic optimization at gamma=1/5, with independent matrix and mixture checks.
Run from this directory: python cyclic.py. Python 3.12+, NumPy.
V = small Fourier eigenvalue, B = constant eigenvalue, A=3-B-V.
U = sqrt(3) * common real link. t is the search coordinate, not a leakage.
"""
import csv, json, math
from pathlib import Path
import numpy as np
from numpy import sqrt, maximum as mx, minimum as mn
STAR=(2-np.sqrt(3))/4
G=1/5
ROOT=Path(__file__).resolve().parent
def R(e): return .5+.5*sqrt((1+8*e*(1-e))/3)
def L3(e): return mx(sqrt(2*(1-e))-1-sqrt(2*e),0)**2/3
def coeff(cap):
    a=sqrt(2)*(5/18 if cap else 21/76)
    return 4*G*a/(a+3*G)

def maps(e,B,t,cap):
    if cap:
        V=3*e*(1-t*t)
        U=sqrt((1-e)*(B-3*e*t*t))-sqrt(3)*e*t
    else:
        V=4*e*(1-t)
        U=sqrt((1-4*e*t)*(B-4*e*t))
    return V,U

def calc(B,V,U,grad=False):
    """No differentiation of eigenvectors. At V=0 use the analytic rank-2
    restriction only if U^2=B. The ambient gradient is then arbitrary
    transverse to that face; the only derivative used is along the face."""
    A=3-B-V
    x=(B-1)/2
    y=(A-V)/(2*sqrt(3))
    r2=U*U/3
    c=2-x*x-y*y-r2
    k=2*(x*x+y*y-r2)+2*x*(r2-x*x+3*y*y)
    D=A*V*mx(B-U*U,0)
    # Positive root T = c + sqrt(4D+k^2/T). Use the equivalent
    # nonnegative T(T-c)^2 = 4DT+k^2 on T >= max(c,0).
    lo=mx(0,c)
    hi=4.
    for _ in range(54 if grad else 42):
        m=(lo+hi)/2
        gt=(m*(m-c)**2 > 4*D*m+k*k)
        hi=np.where(gt,m,hi)
        lo=np.where(gt,lo,m)
    face=(V==0)&(abs(U*U-B)<2e-14)
    T=np.where(face,c,(lo+hi)/2)
    binary=.5+sqrt(T)/4
    a,b,v=sqrt(A),sqrt(B),sqrt(V)
    # For the boxes used here V is the smallest mode.
    f=mx(abs(a-b)-v,0)
    loss=f*f/3
    score=binary-G*loss
    if not grad: return score
    d=np.where(face,1.,T-c)
    fac=1/(8*sqrt(T)*(1+np.where(face,0.,k*k/(2*d*T*T))))
    sign=np.sign(a-b)
    def derivative(db,dv,du):
        da=-db-dv
        dx=db/2
        dy=(da-dv)/(2*sqrt(3))
        dr2=2*U*du/3
        dc=-2*x*dx-2*y*dy-dr2
        dk=2*(2*x*dx+2*y*dy-dr2)+2*dx*(r2-x*x+3*y*y)+2*x*(dr2-2*x*dx+6*y*dy)
        dD=(da*V+A*dv)*(B-U*U)+A*V*(db-2*U*du)
        df=sign*(da/a-db/b)/2-dv/(2*np.where(V>0,v,1.))
        return fac*(dc+np.where(face,0.,(2*dD+k*dk/T)/d))-2*G*f*df/3
    return score,binary,loss,derivative(1.,0.,0.),derivative(0.,1.,0.),derivative(0.,0.,1.)

def evaluate(e,B,t,cap):
    V,U=maps(e,B,t,cap)
    s,binval,loss,gB,gV,gU=calc(B,V,U,True)
    if cap:
        w=sqrt((B-3*e*t*t)*(1-e))
        dB=(1-e)/(2*w)
        dt=-3*e*t*(1-e)/w-sqrt(3)*e
        de=(-(B-3*e*t*t)-3*t*t*(1-e))/(2*w)-sqrt(3)*t
        vt,ve=-6*e*t,3*(1-t*t)
    else:
        h=4*e*t
        dB=(1-h)/(2*U)
        d=-(B+1-2*h)/(2*U)
        dt,de=4*e*d,4*t*d
        vt,ve=-4*e,4*(1-t)
    return s,binval,loss,gB+gU*dB,gV*vt+gU*dt,gV*ve+gU*de

def solve(e,cap):
    """A two-dimensional scan followed by projected Newton polishing.
    All budgets solve independently. No continuation from contact."""
    e=np.atleast_1d(e).astype(float)
    B=np.empty_like(e)
    t=np.empty_like(e)
    # Include both edges. Small V is avoided during Newton polishing.
    for start in range(0,len(e),24):
        I=slice(start,start+24)
        b=np.linspace(.33,2.4,93)[None,:,None]
        z=np.linspace(0,1,65)[None,None,:]
        V,U=maps(e[I,None,None],b,z,cap)
        score=calc(b,V,U)
        l=np.argmax(score.reshape(len(e[I]),-1),axis=1)
        B[I]=b.ravel()[l//65]
        t[I]=z.ravel()[l%65]
    assert np.all((B>.91)&(B<1.45)&(t<.9))
    t=np.where(e==0,0.,t)
    for i in range(30):
        out=evaluate(e,B,t,cap)
        p,q=out[3:5]
        def grad(u,v):return evaluate(e,u,v,cap)[3:5]
        step=2e-5
        l,m=grad(B+step,t)
        r,s=grad(B-step,t)
        bb=(l-r)/(2*step)
        bt=(m-s)/(2*step)
        # Avoid stepping outside the h>=0 half-plane at a boundary.
        step2=mn(step,t/2)
        n=grad(B,t+step)[1]
        o=grad(B,t-step2)[1]
        tt=(n-o)/(step+step2)
        det=bb*tt-bt**2
        active=(e==0)|((t<1e-12)&(q<=0)&(q-bt*p/bb<=0))
        den=np.where(active,1.,det)
        db=np.where(active,-p/bb,(bt*q-tt*p)/den)
        dt=np.where(active,-t,(bt*p-bb*q)/den)
        keep=(det>0)&(bb<0)&(~active)
        dt=np.where(active,-t,np.where(keep,dt,np.sign(q)*.01))
        db=np.where(active|keep,db,-p/bb)
        dt=np.clip(dt,-t,.94-t)
        db=np.where(dt==-t,-(p+bt*dt)/bb,db)
        if np.max(abs(db)+abs(dt))<2e-13:break
        scale=1.
        for it in range(22):
            v=evaluate(e,B+scale*db,t+scale*dt,cap)[0]
            stop=(v>=out[0]-8e-16)
            if np.all(stop):break
            scale=np.where(stop,scale,scale*.5)
        B+=scale*db
        t+=scale*dt
    out=evaluate(e,B,t,cap)
    res=mx(abs(out[3]),abs(np.where((t==0)&(out[4]<0),0.,out[4])))
    if max(res)>3e-10:
        j=res.argmax()
        raise ArithmeticError((e[j],cap,B[j],t[j],res[j],out[3][j],out[4][j]))
    return B,t,out,res

def numerical_cover(e,cap,score,price,tol=1e-8):
    """Floating-point supporting-plane check. cap: rectangles (B,V).
    mean: boxes (B,V,h), supporting the sampled score even against mixtures.
    Concave A3 at the center in (B,V,U), before minimizing U.
    Never call with zero budget (rank-two formula). No interval rounding."""
    assert e>0
    mixed=not cap
    if mixed:
        assert price>=sqrt(2/3)-1.e-10
        assert R(STAR)-price*(STAR-e)<score+tol
    # Start with the whole domain. We can cover an enlarged set.
    n=3 if mixed else 2
    E=4*STAR if mixed else 3*e
    b0=np.array([[.33,0.,0.]])[:,:n]
    b1=np.array([[2.4,E,E]])[:,:n]
    total=0
    maxupper=score
    for j in range(42):
        total+=len(b0)
        z=(b0+b1)/2
        B,V=z[:,0],z[:,1]
        if mixed:
            h=z[:,2]
            U=sqrt((1-h)*(B-h))
        else:
            U=sqrt((1-e)*(B+V-3*e))-sqrt(e*(3*e-V))
        S,_,_,gb,gv,gu=calc(B,V,U,True)
        assert np.all(gu<1e-13)
        offset=S-gb*B-gv*V-gu*U
        if mixed:
            # price the actual cost (V+h)/4
            offset+=price*e
            gv-=price/4
            vu=mx(gv*b0[:,1],gv*b1[:,1])
        else:
            # Bound -sqrt(e)*sqrt(3e-V) below by its center tangent
            term=sqrt(e/(3*e-V))/2
        bound=np.full_like(S,-np.inf)
        for i in (b0,b1):
            b=i[:,0]
            for k in (b0,b1):
                if mixed:
                    a=k[:,2]
                    q=vu-price*a/4+gu*sqrt((1-a)*(b-a))
                else:
                    v=k[:,1]
                    u=sqrt((1-e)*(b+v-3*e))-sqrt(e*(3*e-V))+term*(v-V)
                    q=gv*v+gu*u
                bound=mx(bound,offset+gb*b+q)
        keep=bound>score+tol
        if (~keep).any():maxupper=max(maxupper,bound[~keep].max())
        if not keep.any():return total,j+1,maxupper-score
        if keep.sum()>80000: raise ArithmeticError('cover too large')
        b0,z,b1=b0[keep],z[keep],b1[keep]
        # Split each retained box into all its dyadic children.
        corners=np.indices((2,)*n).reshape(n,-1).T[:,None,:]
        b0=np.where(corners,z,b0).reshape(-1,n)
        b1=np.where(corners,b1,z).reshape(-1,n)
        if mixed:
            ok=(b0[:,1]+b0[:,2]<=E+1e-14)
            b0,b1=b0[ok],b1[ok]
            if not len(b0):return total,j+1,maxupper-score
    raise ArithmeticError(('cover failed',e,cap,len(b0),bound.max()-score))

def verify(e,B,t,cap,out):
    V,U=maps(e,B,t,cap)
    A=3-B-V
    # Canonical physical columns in the plane (rows 0,1) and exterior
    # (rows 2,3). Triple modes A,B,V. Only the constant mode overlaps 4.
    h=4*e*t
    t4=e if cap else h*(B-h)/(1+B-2*h)
    b=3*e*t*t if cap else h-t4
    assert mn(b,t4).min()>=-1.e-14
    assert (A>B).all() and (B>V).all()
    psi=np.zeros((len(e),4,4),complex)
    w=np.exp(2j*np.pi*np.arange(3)/3)
    psi[:,0,:3]=sqrt(A[:,None]/3)*w
    psi[:,1,:3]=sqrt((B-b)[:,None]/3)
    psi[:,2,:3]=sqrt(V[:,None]/3)*w.conj()
    psi[:,3,:3]=sqrt(b[:,None]/3)
    psi[:,1,3]=sqrt(1-t4)
    psi[:,3,3]=-sqrt(t4)
    m=np.sum(abs(psi[:,2:])**2,axis=1)
    costs=m.max(axis=1) if cap else m.mean(axis=1)
    assert abs(costs-e).max()<1.e-14
    assert abs(np.sum(abs(psi)**2,axis=1)-1).max()<1.e-14
    assert abs(np.sum(psi[:,:,0].conj()*psi[:,:,3],axis=1)*sqrt(3)-U).max()<1.e-14
    signs=np.array([[1,1,-1,-1],[1,-1,1,-1],[1,-1,-1,1]])
    y=psi[:,None]
    raw=(y*signs[None,:,None,:])@y.swapaxes(-1,-2).conj()
    prob=.5+abs(np.linalg.eigvalsh(raw)).sum((1,2))/24
    # Independently form the exclusion kets using the three Fourier modes.
    E=np.zeros_like(psi[:,:,:3])
    E[:,0,:]=w/sqrt(3)
    E[:,1,:]=-sqrt(((B-b)/B)[:,None]/3)
    E[:,2,:]=-w.conj()/sqrt(3)
    E[:,3,:]=-sqrt((b/B)[:,None]/3)
    assert abs(E.swapaxes(-1,-2).conj()@E-np.eye(3)).max()<1.e-14
    loss=(abs((E.conj()*psi[:,:,:3]).sum(1))**2).sum(1)
    err=mx(abs(prob-out[1]),abs(loss-out[2]))
    assert err.max()<2.e-14
    return t4,err

def landmarks(cap):
    target=np.array([R(0),.78514])
    e=np.array([.00278,.0005])
    for _ in range(5):
        B,t,out,_=solve(e,cap)
        e=e+(target-out[0])/out[5]
    result=dict(ideal=float(e[0]),experiment=float(e[1]))
    if not cap:
        left,right=.04,.0425
        # Solve for reversal of omitted leakage by bisection.
        for _ in range(34):
            z=(left+right)/2
            B,t,o,_=solve([z],False)
            if verify(np.array([z]),B,t,False,o)[0][0]<z:left=z
            else:right=z
        result["equal_allocation"]=(left+right)/2
        left,right=.00025,.0005
        for _ in range(33):
            z=(left+right)/2
            B,t,o,_=solve([z],False)
            if t[0]<1e-12:left=z
            else:right=z
        result["end_rank_three"]=(left+right)/2
    return result

def grid():
    with (ROOT/'asymmetric.csv').open() as f:
        anchors=[float(r['e']) for r in csv.DictReader(f)]
    with (ROOT/'comparison_points.csv').open() as f:
        marks=[float(r['e']) for r in csv.DictReader(f)]
    # Union a uniform scan with denser resolution near zero.
    e=np.r_[np.linspace(0,STAR,241),np.linspace(0,.01,101),
            np.linspace(.00001,.0005,50),anchors,marks,
            .0027489,.002749,.0027809,.002781,.04001,.04,.0425]
    return np.unique([round(x,14) if x<STAR-1e-10 else STAR for x in e])

def run():
    e=grid()
    keys=['e','model','B','V','U','binary','loss','score','gap','R','cost_t4',
          'slope','KKT_residual','matrix_error','cover_boxes','levels','cover_margin']
    answers={}
    rows=[]
    report={}
    for cap in [False,True]:
        name='cap' if cap else 'mean'
        B,t,out,res=solve(e,cap)
        V,U=maps(e,B,t,cap)
        score,binary,loss,_,_,slope=out
        t4,err=verify(e,B,t,cap,out)
        gaps=R(e)-score
        assert np.all(gaps>=-1e-14)
        # Test sampled mixtures under the mean constraint by the upper
        # concave hull. For q>=STAR, the analytic R and its tangent suffice.
        slopes=np.diff(score)/np.diff(e)
        assert np.all(slopes[:-1]>slopes[1:]) and slopes[-1]>sqrt(2/3)
        covers=[(0,0,0.)]+[numerical_cover(p,cap,a,k) for p,a,k in zip(e[1:],score[1:],slope[1:])]
        report[name]=dict(samples=len(e),gradient_max=float(res.max()),ED_max=float(err.max()),
                          boxes=sum(c[0] for c in covers),max_levels=max(c[1] for c in covers),
                          max_extra=float(max(c[2] for c in covers)),**landmarks(cap))
        for i,p in enumerate(e):
            answers[round(p,14),name]=score[i]
            rows.append([p,name,B[i],V[i],U[i],binary[i],loss[i],score[i],gaps[i],R(p),
                         t4[i],slope[i] if p else '',res[i],err[i],*covers[i]])
    with (ROOT/'cyclic.csv').open('w',newline='') as f:
        writer=csv.writer(f,lineterminator='\n')
        writer.writerow(keys)
        writer.writerows(rows)
    for path in ['asymmetric.csv','dim6.csv','general.csv']:
        with (ROOT/path).open() as f:records=list(csv.DictReader(f))
        differences=[float(a['score'])-answers[round(float(a['e']),14),a['model']] for a in records]
        report[path]=dict(starts=sum(int(a['starts']) for a in records),
                near_best=sum(int(a['within_1e_minus_10']) for a in records),
                max_abs_difference=max(map(abs,differences)),
                spread_max=max(float(a['cyclic_spread']) for a in records))
        assert max(map(abs,differences))<1e-11
    # Test the hull again with the best independent asymmetric scores.
    a=np.array([answers[round(x,14),'mean'] for x in e])
    u=a.copy()
    for path in ['asymmetric.csv','dim6.csv','general.csv']:
        with (ROOT/path).open() as f:
            for record in csv.DictReader(f):
                if record["model"]=='mean':
                    i=abs(e-float(record["e"])).argmin()
                    u[i]=max(u[i],float(record["score"]))
    secants=np.diff(u)/np.diff(e)
    assert np.all(np.diff(secants)<0.)
    report["largest_sampled_mixture_gain"]=float(max(u-a))
    with (ROOT/'comparison_points.csv').open() as f:
        diff=[float(a['pdf_y'])-answers[round(float(a['e']),14),'cap'] for a in csv.DictReader(f)]
        report['graph_minus_cap']=[min(diff),max(diff)]
    text=json.dumps(report,indent=2)
    (ROOT/'optimization.json').write_text(text+'\n')
    print(text)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run with assertions enabled')
    run()
