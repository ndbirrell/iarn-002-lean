module

/-! Integer-only certificate language for Paper 1, Appendix C.
The checker takes no claimed floating-point scores, slopes or square roots. -/

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Cross

def scale : Int := 100000000000000000000
def unitD : Int := 10000000000
def lowMean : Int := 274890000000000000
def lowCap : Int := 278090000000000000

/-- Four parameters of the binary dual, two of the loss bound, one of
the affine estimate for the capped link. All have denominator unitD. -/
structure Dual where
  a : Int
  b : Int
  c : Int
  d : Int
  x : Int
  y : Int
  w : Int

structure Line where
  den : Int
  ca : Int
  cb : Int
  cv : Int
  cu : Int
  cd : Int
  w : Int

namespace Dual
variable (p : Dual)
def h := 3*unitD^2-2*p.a^2-6*p.b^2
def k := unitD^2-2*p.c^2-6*p.d^2
def l := 2*p.a*p.c+6*p.b*p.d
def det := p.h*p.k-p.l^2
def r := unitD*(p.x+p.y)+p.x*p.y
def diag (m n : Int) := p.k*m^2+2*p.l*m*n+p.h*n^2
def qa := p.diag (unitD+p.a+p.b) (p.c+p.d)
def qv := p.diag (unitD-p.a+p.b) (-p.c+p.d)
def qb := p.diag (unitD-2*p.b) (-2*p.d)
def qu := 2*(p.l*(unitD-2*p.b)*unitD-2*p.h*p.d*unitD)
def qd := p.h*unitD^2

def line : Line :=
  let m := 15*p.r*unitD
  let n := 4*p.det
  ⟨60*p.det*p.r*unitD,
    m*p.qa-n*unitD*p.x*p.y, m*p.qb+n*p.r*p.x, m*p.qv+n*p.r*p.y,
    m*p.qu, m*p.qd, p.w⟩

def valid : Bool :=
  0 < p.h && 0 < 6*unitD^2-4*p.a^2-12*p.c^2 && 0 < p.det &&
  0 < p.x && 0 < p.y && 0 < p.w && p.line.cu < 0
end Dual

/-- At one vertex prove x ≤ y √(m n) with y positive. -/
def radical (x y m n : Int) : Bool :=
  0 ≤ m && 0 ≤ n && (x ≤ 0 || x*x ≤ y*y*(m*n))

def debit (cap : Bool) (v h : Int) : Int :=
  if cap then 0 else 35334900*(4*lowMean-v-h)

def Line.amount (o : Line) (cap : Bool) (b v h : Int) :=
  100000000*(o.ca*(3*scale-b-v)+o.cb*b+o.cv*v+o.cd*scale) -
    o.den*(28867508*scale-debit cap v h)

def Line.vertex (o : Line) (cap : Bool) (b v h : Int) : Bool :=
  let x := o.amount cap b v h
  let y := -100000000*o.cu
  if cap then
    let z := 2*o.w*unitD
    radical (x*z+y*(lowCap*o.w^2+(3*lowCap-v)*unitD^2)) (y*z)
      (b+v-3*lowCap) (scale-lowCap)
  else radical x y (b-h) (scale-h)

structure Box where
  b : Int
  B : Int
  v : Int
  V : Int
  h : Int
  H : Int

def domain (cap : Bool) : Box :=
  ⟨33000000000000000000,240000000000000000000,0,
    if cap then 3*lowCap else 26800000000000000000,
    0,if cap then 0 else 26800000000000000000⟩

def Line.face (o : Line) (cap : Bool) (j : Box) (h : Int) :=
  o.vertex cap j.b j.v h && o.vertex cap j.b j.V h &&
  o.vertex cap j.B j.v h && o.vertex cap j.B j.V h

def Line.box (o : Line) (cap : Bool) (j : Box) :=
  o.face cap j j.h && (cap || o.face cap j j.H)

inductive Tree
  | tip (p : Dual)
  | cutB (l r : Tree)
  | cutV (l r : Tree)
  | cutH (l r : Tree)

def Tree.check (cap : Bool) (j : Box) : Tree → Bool
  | .tip p => p.valid && p.line.box cap j
  | .cutB l r =>
    let m := (j.b+j.B)/2
    l.check cap {j with B:=m} && r.check cap {j with b:=m}
  | .cutV l r =>
    let m := (j.v+j.V)/2
    l.check cap {j with V:=m} && r.check cap {j with v:=m}
  | .cutH l r =>
    let m := (j.h+j.H)/2
    l.check cap {j with H:=m} && r.check cap {j with h:=m}

end Birrell.Decode.Cross
