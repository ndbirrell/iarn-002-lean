"""Exact lower witnesses, also feasible in the unrestricted optimization.
Run python witness.py. Standard-library integer and rational arithmetic.
"""
from fractions import Fraction as F
from math import isqrt
D=10**20
def low(x):
    n,d=x.numerator,x.denominator
    return F(isqrt(n*D**2//d),D)
def high(x):return low(x)+F(1,D)

def witness(cap, e, B, V, t):
    e,B,V,t=map(F,(e,B,V,t))
    A=3-B-V
    assert A>B>V>0 and B>4*e>V
    if cap:
        l=3*e-V
        u=low((B-l)*(1-e))-high(l*e)
        w=high((B-l)*(1-e))-low(l*e)
        assert w>=u>0
        r,s=u*u/3,w*w/3
    else:
        h=4*e-V
        r=s=(B-h)*(1-h)/3
    x=(B-1)/2
    y2=(A-V)**2/12
    cmin=2-x*x-y2-s
    cmax=2-x*x-y2-r
    k=lambda z:2*(x*x+y2-z)+2*x*(z-x*x+3*y2)
    assert k(s)*k(r)>0
    k2min=min(k(r)**2,k(s)**2)
    detmin=A*V*(B-3*s)
    # monotone branch t>=c, so this proves P_+^2 > t
    assert t>cmax>0 and detmin>0
    assert t*((t-cmin)**2-4*detmin)-k2min<0
    f=max(high(A)-low(B)-low(V),0)
    score=F(1,2)+low(t)/4-f*f/15
    target=F(1,2)+high(F(1,3))/2
    assert target<F("0.78867513460")
    assert score>(F("0.78867518") if cap else F("0.788675136"))
    print("cap" if cap else "mean","e",e,"margin greater than",
          (score-target)*10**12//1,"times 10^-12")

if __name__=="__main__":
    if not __debug__:raise RuntimeError("Enable assertions")
    witness(False,".0027490","1.216616",".00779885","1.345639297")
    witness(True, ".0027810","1.220155",".00697866","1.346018105")
