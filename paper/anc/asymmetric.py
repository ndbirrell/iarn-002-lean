"""Independent search for three-output strategies with gamma = 1/5.

Run python asymmetric.py > asymmetric.csv with Python 3.12 and NumPy.
Use python asymmetric.py --dimension 6 > dim6.csv for six dimensions.
Add --general for arbitrary three-outcome POVMs on the triple span.
All starts are random. This script does not read other files or assume cyclic
symmetry. The scores are feasible numerical lower bounds, not upper bounds.
"""
import argparse
import csv
import os
import sys
for name in ('OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'OMP_NUM_THREADS'):
    os.environ[name] = '1'
import numpy as np

GAMMA = 1/5
STAR = (2-np.sqrt(3))/4
SEED = 19261219
F = np.array([[1,1,-1,-1],[1,-1,1,-1],[1,-1,-1,1]])
ANCHORS = [0.,.00001,.0001,.00025,.0005,.00075,.001,.00125,.0015,.00175,
           .002,.0025,.00265,.0027,.00275,.00278,.00279,.0028,.003,.004,.005,.0075,
           .01,.0125,.015,.0175,.02,.0225,.025,.0275,.03,.0325,
           .035,.0375,.04,.0425,.045,.0475,.05,.0525,.055,.0575,
           .06,.0625,.065,STAR]


def adj(x):
    return x.conj().swapaxes(-1,-2)


def herm(x):
    return (x+adj(x))/2


def inner(x,y,axes=1):
    return (x.conj()*y).real.sum(axis=axes, keepdims=True)


def batchdot(x,y):
    return np.einsum('bi,bi->b',x,y)


def pack(*mats):
    return np.concatenate([m.reshape(len(m),-1) for m in mats],axis=1).view(float)


def split(x,general=False):
    z = np.ascontiguousarray(x).view(complex)
    m = 27 if general else 9
    return z[:,:8].reshape(-1,2,4),z[:,8:-m].reshape(len(x),-1,4),z[:,-m:].reshape(-1,3,m//3)


def polar(x):
    l,_,r = np.linalg.svd(x,full_matrices=False)
    return l@r


def normalize(x,axes=1):
    return x/np.sqrt(inner(x,x,axes))


def sphere_tangent(x,y,axes=1):
    return y-x*inner(x,y,axes)


def unitary_tangent(u,y):
    if u.shape[-1]!=3:
        return y-herm(y@adj(u))@u
    return y-u@herm(adj(u)@y)


class Problem:
    """Product of spheres for preparations and orthonormal rows for exclusion.

    The upper two components of each column are normalized directions
    scaled by sqrt(1-t_i). The remaining components are drawn from a ball
    by discarding an auxiliary last coordinate of a sphere. Under the mean
    constraint use one sphere for the tuple, otherwise one per column.
    The full interval has 4e<1, so these coordinates always give t_i<1.
    """
    def __init__(self,e,model,dimension=4,general=False):
        self.e = e
        self.dimension = dimension
        self.general = general
        self.mean = model=='mean'
        self.axes = (1,2) if self.mean else 1
        self.radius = np.sqrt(e*(4 if self.mean else 1))
        # Rescale the factors to reduce anisotropy for small leakage.
        self.scale = (.36, max(.01, .5*e**.25)*(2 if self.mean else 1), .55)

    def factors(self,x):
        return tuple(z/s for z,s in zip(split(x,self.general),self.scale))

    def retract(self,x):
        v,w,u = split(x,self.general)
        return pack(*(z*s for z,s in zip(
            (normalize(v),normalize(w,self.axes),polar(u)), self.scale)))

    def tangent(self,x,y):
        v,w,u = self.factors(x)
        a,b,c = split(y,self.general)
        return pack(sphere_tangent(v,a),sphere_tangent(w,b,self.axes),
                    unitary_tangent(u,c))

    def states(self,x):
        v,w,u = self.factors(x)
        low = w[:,:-1]*self.radius
        root = np.sqrt(1-inner(low,low))
        return np.concatenate([v*root,low],axis=1),u

    def evaluate(self,x,detail=False):
        # Binary signs optimize the three binary settings exactly.
        psi,u = self.states(x)
        signed = psi[:,None]*F[None,:,None,:]
        modes,vecs = np.linalg.eigh((signed@adj(psi[:,None]))/4)
        binary = .5+np.abs(modes).sum(axis=(1,2))/6
        signs = (vecs*np.sign(modes)[:,:,None,:])@adj(vecs)
        gpsi = (signs@signed).sum(axis=1)/12

        # Exclusion acts on columns of Z = sqrt(Psi_3^* Psi_3). Pull the
        # projectors of U back to their span, assigning unused space to
        # output 1. At e=0 the null mode is structural, not a small level.
        triple = psi[:,:,:3]
        vals,vectors = np.linalg.eigh(adj(triple)@triple)
        if self.e == 0:
            vals[:,0] = 0.
        roots = np.sqrt(np.maximum(vals,0.))
        z = (vectors*roots[:,None,:])@adj(vectors)
        if self.general:
            # U=[U1 U2 U3] with orthonormal rows. Keep only amplitudes
            # U_i^* Z_i for output i on input i.
            amplitudes = (adj(u)@z)*np.repeat(np.eye(3),3,axis=0)
            loss = np.sum(np.abs(amplitudes)**2,axis=(1,2))
        else:
            diag = (u.conj()*z).sum(axis=1)
            loss = np.sum(np.abs(diag)**2,axis=1)
        score = binary-GAMMA*loss
        if detail:
            return score,binary,loss,psi,u,z

        # Differentiate the Hermitian square root by the Sylvester
        # equation ZC+CZ=G. Use the tangent to the rank-two stratum at e=0.
        gz = herm(2*(u@amplitudes)) if self.general else herm(2*u*diag[:,None,:])
        denom = roots[:,:,None]+roots[:,None,:]
        c = adj(vectors)@gz@vectors
        c = vectors@(c/np.where(denom>0.,denom,np.inf))@adj(vectors)
        gpsi[:,:,:3] -= 2*GAMMA*(triple@c)
        gu = (-2*GAMMA*(z@adj(amplitudes)) if self.general
              else -2*GAMMA*z*diag[:,None,:].conj())

        # Riemannian gradient in the scaled ambient coordinates.
        v,w,_ = self.factors(x)
        low = psi[:,2:]
        root = np.sqrt(1-inner(low,low))
        gv = root*gpsi[:,:2]
        gw = np.zeros_like(w)
        gw[:,:-1] = self.radius*(gpsi[:,2:]-low*inner(v,gpsi[:,:2])/root)
        gradients = (sphere_tangent(v,gv),sphere_tangent(w,gw,self.axes),
                     unitary_tangent(u,gu))
        grad = pack(*(g/s for g,s in zip(gradients,self.scale)))
        return -score,-grad

    def starts(self,rng,n):
        x = rng.normal(size=(n,2*((self.dimension+1)*4+(27 if self.general else 9))))
        _,w,_ = split(x,self.general)
        # Half the starts are on the boundary and half in the interior.
        # For the mean rule boundary states can still redistribute leakage.
        w[::2,-1] = 0.
        return self.retract(x)


def optimize(problem,x,iterations=220,tol=3.e-9):
    """Batched inverse BFGS in the embedding, tangent search directions.

    Use chords and differences of projected gradients in the secant
    equation. All line-search candidates are retracted before evaluation.
    Safeguard the curvature and use an Armijo backtrack.
    """
    f,g = problem.evaluate(x)
    n,d = x.shape
    eye = np.eye(d)
    h = np.broadcast_to(eye,(n,d,d)).copy()
    steps = np.zeros(n,dtype=int)
    for it in range(iterations):
        idx = np.flatnonzero(batchdot(g,g)>tol**2)
        if not len(idx):
            break
        h0,g0,x0 = h[idx],g[idx],x[idx]
        direction = -problem.tangent(x0,(h0@g0[:,:,None])[:,:,0])
        descent = batchdot(direction,g0)
        newx,newg,newf = x0.copy(),g0.copy(),f[idx].copy()
        active = np.arange(len(idx))
        for back in range(25):
            length = 2.**(-back)
            trial = problem.retract(x0[active]+length*direction[active])
            value,gradient = problem.evaluate(trial)
            accept = (value<=f[idx[active]]+1.e-4*length*descent[active]+1.e-15)
            keep = active[accept]
            newx[keep],newf[keep],newg[keep] = trial[accept],value[accept],gradient[accept]
            active = active[~accept]
            if not len(active):
                break
        s = newx-x0
        y = newg-g0
        sy = batchdot(s,y)
        usable = (sy>1e-10*np.sqrt(batchdot(s,s)*batchdot(y,y))) & (sy>1e-28)
        hy = (h0@y[:,:,None])[:,:,0]
        sr = s/np.where(usable,sy,1.)[:,None]
        # H+ = H + (s.y+y.Hy) rr^T - r (Hy)^T - (Hy) r^T, r=s/(s.y).
        v = .5*(sy+batchdot(y,hy))[:,None]*sr-hy
        update = v[:,:,None]*sr[:,None,:]
        candidate = h0+update+update.swapaxes(-1,-2)
        usable &= np.max(np.abs(candidate),axis=(1,2))<1e7
        h[idx] = np.where(usable[:,None,None],candidate,eye)
        x[idx],f[idx],g[idx] = newx,newf,newg
        steps[idx] += 1
    return x,-f,np.sqrt(batchdot(g,g)),steps


def verify(problem,x):
    """Check measurement and cost residuals, recomputing physical scores.

    This check uses two separate SVDs. The polar isometry of the triple
    lifts the three measurement vectors into preparation space. At rank
    two its arbitrary extension has no effect on the error probabilities.
    """
    psi,u = problem.states(x)
    tri = psi[:,:,:3]
    lift = polar(tri)
    v = lift@u
    projector = lift@adj(lift)
    norm_error = np.max(abs(inner(psi,psi)-1))
    meas_error = np.max(abs(u@adj(u)-np.eye(3)))
    span_error = np.max(abs(projector@tri-tri))
    assert max(norm_error,meas_error,span_error)<1.e-11
    # Assign the complement of VV* to output 1. The error contribution
    # of the complement vanishes because all three states lie in span V.
    if problem.general:
        blocks = v.reshape(len(v),problem.dimension,3,3).swapaxes(1,2)
        effects = blocks@adj(blocks)
        identity = np.eye(problem.dimension)
        effects[:,0] += identity-projector
        assert np.max(abs(effects.sum(axis=1)-identity))<1.e-11
        assert np.max(abs(effects-adj(effects)))<1.e-11
        assert np.min(np.linalg.eigvalsh(effects))>-1.e-11
        loss = np.einsum('bki,bikl,bli->b',tri.conj(),effects,tri).real
    else:
        loss = np.sum(abs((v.conj()*tri).sum(axis=1))**2,axis=1)
    signed = (psi[:,None]*F[None,:,None,:])@adj(psi[:,None])/4
    binary = .5+np.linalg.svd(signed,compute_uv=False).sum(axis=(1,2))/6
    assert np.max(binary-(.5+.5*np.sqrt((1+8*problem.e*(1-problem.e))/3)))<1e-11
    t = np.sum(abs(psi[:,2:])**2,axis=1)
    cost = t.mean(axis=1) if problem.mean else t.max(axis=1)
    assert np.max(cost-problem.e)<1.e-11
    return binary-GAMMA*loss,binary,loss,t,psi


def gram_diagnostics(psi):
    # Rephase the first three columns to make links to label 4 real.
    # Summarize cyclic data only after running the unrestricted search.
    h = adj(psi)@psi
    links = h[:3,3]
    phases = links/np.where(abs(links)>0,abs(links),1.)
    tri = h[:3,:3]*phases[None,:]*phases[:,None].conj()
    edges = tri[[0,1,2],[1,2,0]]
    r = abs(links).mean()
    z = edges.mean()
    spread = max(np.max(abs(edges-z)),np.max(abs(abs(links)-r)))
    return z.real,abs(z.imag),r,spread


def one_case(e,model,seed,starts,iterations,tol,dimension=4,general=False):
    rng = np.random.default_rng(seed)
    problem = Problem(e,model,dimension,general)
    x,s,gradnorm,steps = optimize(problem,problem.starts(rng,starts),iterations,tol)
    scores,binary,loss,t,psi = verify(problem,x)
    # Break ties within floating point precision by the gradient norm.
    best = np.argmax(scores)
    tied = np.flatnonzero(scores>=scores[best]-2e-15)
    winner = tied[np.argmin(gradnorm[tied])]
    assert abs(s[winner]-scores[winner])<1e-11
    near = np.flatnonzero(scores>=scores[best]-1e-10)
    dx,dy,dr,spread = gram_diagnostics(psi[winner])
    a = scores[winner]
    return dict(e=e,model=model,seed=seed,starts=starts,within_1e_minus_10=len(near),
                score=a,binary=binary[winner],loss=loss[winner],
                gap=.5+.5*np.sqrt((1+8*e*(1-e))/3)-a,
                t1=t[winner,0],t2=t[winner,1],t3=t[winner,2],t4=t[winner,3],
                x=dx,y=dy,r=dr,cyclic_spread=spread,
                gradient_norm=gradnorm[winner],iterations=steps[winner])


def check_gradient(dimension=4,general=False):
    # Test both budget rules and the rank-deficient endpoint, at random
    # points independent of the starts used for the score comparison.
    rng = np.random.default_rng(712)
    worst = 0.
    for e in [0.,.0001,.003,.02,STAR]:
        for model in ('cap','mean'):
            p = Problem(e,model,dimension,general)
            x = p.starts(rng,12)
            _,grad = p.evaluate(x)
            y = p.tangent(x,rng.normal(size=x.shape))
            y /= np.sqrt(batchdot(y,y))[:,None]
            eps = 3e-6
            a = p.evaluate(p.retract(x+eps*y))[0]
            b = p.evaluate(p.retract(x-eps*y))[0]
            worst = max(worst,np.max(abs((a-b)/(2*eps)-batchdot(y,grad))))
    assert worst<3.e-7
    return worst


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--e',nargs='+',type=float,default=ANCHORS)
    ap.add_argument('--models',nargs='+',choices=['cap','mean'],default=['cap','mean'])
    ap.add_argument('--dimension',type=int,choices=[4,6],default=4)
    ap.add_argument('--general',action='store_true')
    ap.add_argument('--seed',type=int,default=SEED)
    ap.add_argument('--starts',type=int,default=32)
    ap.add_argument('--iterations',type=int,default=120)
    ap.add_argument('--tol',type=float,default=1e-10)
    args = ap.parse_args()
    if min(args.e)<0. or max(args.e)>STAR:
        ap.error('Leakage must be between 0 and (2-sqrt(3))/4.')
    if min(args.starts,args.iterations)<1 or args.tol<=0.:
        ap.error('Require positive starts, iterations and tolerance.')
    print('Largest gradient check error %.3g'%check_gradient(args.dimension,args.general),file=sys.stderr)
    writer = None
    for i,e in enumerate(args.e):
        for model in args.models:
            seed = args.seed+2*i+int(model=='mean')
            row = one_case(e,model,seed,args.starts,args.iterations,args.tol,args.dimension,args.general)
            if writer is None:
                writer = csv.DictWriter(sys.stdout,fieldnames=row.keys(),lineterminator='\n')
                writer.writeheader()
            writer.writerow(row)
            sys.stdout.flush()


if __name__=='__main__':
    main()
