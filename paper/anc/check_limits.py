"""Auxiliary checks for the PRA paper. Python 3.12 and numpy, assertions enabled.
The weighted cost equations use an independent scalar elimination of the multiplier.
The proofs in the manuscript do not require these calculations."""
from decimal import Decimal as D, getcontext
from fractions import Fraction as F
import numpy as np
import itertools
import json
getcontext().prec=76
rng=np.random.default_rng(191216)
Z3=D(3).sqrt()
STAR=(2-Z3)/4
SIGNS=np.array([[1,1,-1,-1],[1,-1,1,-1],[1,-1,-1,1]])
tol=1e-10
def R(q):
    return (1+((1+8*q*(1-q))/3).sqrt())/2

def branch(gamma,delta,cap):
    A=5*D(2).sqrt()/18 if cap else 21*D(2).sqrt()/76
    # Newton iteration on the two cyclic coordinates using central differences
    # in Decimal arithmetic. The one-sided analytic branch is used throughout.
    q=STAR-delta
    k=2/Z3
    y=-3*gamma*k*delta/(A+3*gamma)
    x=-D(14)*y/9 if cap else -D(30)*y/19
    def evaluate(q,x,y):
        h=(1-2*q)/Z3
        v=h+y
        if cap:
            # At an interior maximum of the weighted minimum, equating
            # R_tau^2 with (2D-m+m*tau)^2 gives a double root in tau.
            d=1-2*q
            m=Z3*v
            B=1+2*x+3*d*d-2*d*m
            r2=(B-(B*B-4*(d*(x+2)-m)**2).sqrt())/6
        else:
            r2=(h-y)**2-x*x/3
        c=2-x*x-v*v-r2
        b=2*(x*x+v*v-r2)+2*x*(r2-x*x+3*v*v)
        a=((1-x)**2-3*v*v)*(1+2*x-3*r2)
        t=D(2)
        for _ in range(12):
            res=t*((t-c)**2-4*a)-b*b
            t-=res/((t-c)**2-4*a+2*t*(t-c))
        assert t>c and abs(t-c-(4*a+b*b/t).sqrt())<D('1e-60')
        success=D('0.5')+t.sqrt()/4
        residual=(1-x+Z3*v).sqrt()-(1+2*x).sqrt()-(1-x-Z3*v).sqrt()
        return R(q)-success+gamma*residual**2/3,success,residual,r2.sqrt()
    h=D('1e-18')
    def jet(x,y):
        def f(dx,dy):return evaluate(q,x+h*dx,y+h*dy)[0]
        u=f(0,0)
        e,w,n,s=f(1,0),f(-1,0),f(0,1),f(0,-1)
        dx=(e-w)/(2*h)
        dy=(n-s)/(2*h)
        a=(e+w-2*u)/h**2
        b=(f(1,1)+f(-1,-1)-f(-1,1)-f(1,-1))/(4*h*h)
        c=(n+s-2*u)/h**2
        assert a>0 and a*c>b*b
        return dx,dy,a,b,c
    for _ in range(12):
        dx,dy,a,b,c=jet(x,y)
        if max(abs(dx),abs(dy))<D('1e-31'):break
        x-=(c*dx-b*dy)/(a*c-b*b)
        y-=(a*dy-b*dx)/(a*c-b*b)
    assert max(abs(dx),abs(dy))<D('1e-31')
    g,success,residual,r=evaluate(q,x,y)
    assert g>0 and residual>0
    def opt(q0):return R(q0)-evaluate(q0,x,y)[0]
    price=(opt(q+h)-opt(q-h))/(2*h)
    coeff=4*gamma*A/(A+3*gamma)
    assert price>0
    sym=1-2*q+Z3*y
    if cap:
        t=(x*(x+2)-3*r*r+(2*(1-2*q)-sym)*sym)/((2+x)**2-9*r*r-sym**2)
    else:t=D(0)
    rt=(((1-t)*x-2*t)**2+3*r*r*(1-t)*(1+3*t)).sqrt()
    assert abs((2-(1-t)*sym-rt)/4-q)<D('1e-64')
    assert 1+3*t>0 and 1-t>0
    t4=(1+t+(1-t)*x-rt)*(1+((1-t)*x-2*t)/rt)/(2*(1+3*t))
    if cap:assert abs(t4-q)<D('1e-64')
    if delta==D('1e-12'):
        assert abs(g/delta**2-coeff)<D('1e-10')
        if not cap:assert abs((t4-q)/delta-3*gamma/(19*(A+3*gamma)))<D('1e-10')
    return dict(cap=cap,weight=float(t),omitted=float(t4),gamma=float(gamma),delta=float(delta),cost=float(q),x=float(x),
        y=float((1-2*q)/Z3+y),link=float(r),slope=float(price),success=float(success),
        loss=float(residual**2/3),gap=float(g),ratio=float(g/delta**2),
        coefficient=float(coeff),stationarity=float(max(abs(dx),abs(dy))))

def cyclic(r):
    z=r['x']+1j*r['y']
    s=r['link']
    return np.array([[1,z,z.conjugate(),s],[z.conjugate(),1,z,s],
                     [z,z.conjugate(),1,s],[s,s,s,1]],complex)

def adj(A):return A.conj().swapaxes(-1,-2)
def gram(psi):
    n=psi/np.linalg.norm(psi,axis=-2,keepdims=True)
    return adj(n)@n


def matrix_checks(row):
    # Reconstruct the optimum physical plane and its four populations.
    H=cyclic(row)
    lam,U=np.linalg.eigh(H)
    W=(U*np.sqrt(lam))@adj(U)
    t=row['weight']
    rho=(W*np.array([1-t]*3+[1+3*t]))@adj(W)/4
    m,V=np.linalg.eigh(rho)
    out=V[:,:2]
    costs=np.sum(abs(adj(out)@W)**2,axis=0)
    assert abs(costs[-1]-row['omitted'])<1e-13
    assert abs(sum(m[:2])-row['cost'])<1e-13
    if row['cap']:assert max(abs(costs-row['cost']))<1e-13
    sig=(W*SIGNS[:,None,:])@W
    prob=.5+np.sum(abs(np.linalg.eigvalsh(sig)))/24
    assert abs(prob-row['success'])<1e-13
    return float(abs(prob-row['success']))

def stability():
    blocks=[]
    for rank in (1,2,3,4):
        A=rng.normal(size=(4096,rank,4))+1j*rng.normal(size=(4096,rank,4))
        blocks.append(gram(A))
    H=np.concatenate(blocks)
    L,U=np.linalg.eigh(H)
    L=np.maximum(0,L)
    W=(U*np.sqrt(L)[:,None,:])@adj(U)
    sig=(W[:,None]*SIGNS[:,None,:])@W[:,None]
    beta=abs(np.linalg.eigvalsh(sig)).sum(-1)/4
    q=L[:,:2].sum(1)/4
    d=1-2*q
    m=((L[:,3]-L[:,2])**2+(L[:,1]-L[:,0])**2)/4
    gap=1+8*q*(1-q)-(beta**2).sum(1)
    assert min(gap-m/32)>-1e-12
    ii,jj=np.triu_indices(4,1)
    h=abs(H[:,ii,jj])
    idx=np.argmax(SIGNS[:,ii]==SIGNS[:,jj],axis=0)
    assert np.max(abs(h**2+4*(q*(1-q))[:,None]-beta[:,idx]**2)-11*(d*np.sqrt(m))[:,None])<1e-12
    for e in [0,.01,.1,.25,.49,.49999]:
        D=1-2*e
        C=np.sqrt((1+8*e*(1-e))/3)
        T=gap+8*(q-e)**2+((beta-C)**2).sum(1)
        N=m+((h-D/np.sqrt(3))**2).max(1)
        assert max(N*D**2-(8**.5+128*D)**2*T)<1e-11
    return len(H)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Use assertions')
    rows=[branch(D(g),D(x),b) for g,x,b in itertools.product(
          ['.0001','.01','.2','1','100','10000'],['1e-4','1e-8','1e-12'],[False,True])]
    residual=max(map(matrix_checks,rows))
    print(json.dumps(dict(stability_tuples=stability(),binary_residual=residual,
          precision=getcontext().prec,cyclic=rows),indent=2))
