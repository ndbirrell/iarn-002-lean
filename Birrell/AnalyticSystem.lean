module

public import Birrell.AnalyticJet

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.LemmaFive
open Filter Topology
open scoped ContDiff
noncomputable section

variable {v : Budget} (m : Model v)

abbrev Domain := (ℝ × ℝ) × Triple
abbrev I := Set.Icc (0:ℝ) 1
def base (t : ℝ) : Domain := ((0,t),0)
def point (q : Domain) : Triple := (q.2.1,q.2.2.1,q.1.1)
def toPoint : Domain →L[ℝ] Triple :=
  let left := ContinuousLinearMap.fst ℝ (ℝ × ℝ) Triple
  let right := ContinuousLinearMap.snd ℝ (ℝ × ℝ) Triple
  (X.comp right).prod ((Y.comp right).prod ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp left))
def toW : Domain →L[ℝ] ℝ := Z.comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) Triple)
def toT : Domain →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) Triple)

def grad (u : Triple) (q : Domain) : ℝ :=
  dir m.D u (point q) + 2/3 * q.1.2 * q.2.2.2 * dir m.f u (point q)

def constraint (q : Domain) : ℝ := m.f (point q) - (1-q.1.2)*q.2.2.2

/-- Two partial derivatives at fixed budget and the auxiliary equation. -/
def system (q : Domain) : Triple := (grad m ex q, grad m ey q, constraint m q)

theorem system_zero (t : ℝ) : system m ((0,t),0) = 0 := by
  simp [system,grad,constraint,show point ((0,t),0) = 0 by rfl,(m.jet _).1,m.f0]

theorem system_an (t : ℝ) : AnalyticAt ℝ (system m) (base t) := by
  have a (u : Triple) : ContDiffAt ℝ ω (grad m u) (base t) := by
    have h : ContDiffAt ℝ ω (fun q => dir m.D u (point q)) (base t) :=
      (dir_analytic m.ad u).contDiffAt.comp (f:=⇑toPoint) (base t) toPoint.contDiff.contDiffAt
    have k : ContDiffAt ℝ ω (fun q => dir m.f u (point q)) (base t) :=
      (dir_analytic m.af u).contDiffAt.comp (f:=⇑toPoint) (base t) toPoint.contDiff.contDiffAt
    exact h.add (((contDiffAt_const (c:=((2:ℝ)/3))).mul (toT.contDiff.contDiffAt) |>.mul
      toW.contDiff.contDiffAt).mul k)
  have b : ContDiffAt ℝ ω (constraint m) (base t) := by
    have f : ContDiffAt ℝ ω (fun q => m.f (point q)) (base t) :=
      m.af.contDiffAt.comp (f:=⇑toPoint) (base t) toPoint.contDiff.contDiffAt
    exact f.sub (((contDiffAt_const (c:=(1:ℝ))).sub toT.contDiff.contDiffAt).mul toW.contDiff.contDiffAt)
  exact ((a ex).prodMk ((a ey).prodMk b)).analyticAt

theorem grad_diff (t : ℝ) (u : Triple) (q : Domain) :
    fderiv ℝ (grad m u) (base t) q =
    curvature v * (u.1*q.2.1+u.1*q.2.1) +
    (curvature v * shift v ^ 2 + alpha v) * (u.2.1*q.2.2.1+u.2.1*q.2.2.1) +
    2*curvature v*shift v*(u.2.1*q.2.1+u.1*q.2.2.1) + 2*t*q.2.2.2*u.2.1 +
    2*t*q.2.2.2*kappa*u.2.2 := by
  have a := (m.jet u).2.comp (f:=⇑toPoint) (base t) toPoint.hasFDerivAt
  have b := (dir_analytic m.af u).differentiableAt.hasFDerivAt.comp (f:=⇑toPoint) (base t) toPoint.hasFDerivAt
  have d := a.add (((toT.hasFDerivAt.const_mul ((2:ℝ)/3)).mul toW.hasFDerivAt).mul b)
  have z : fderiv ℝ (grad m u) (base t) q = _ := DFunLike.congr_fun d.fderiv q
  rw [z]
  simp [X,Y,Z,toPoint,toT,toW,base,m.a0,m.b0,m.h0,dir,show fderiv ℝ m.f (0,0,0) = _ from m.df.fderiv,ContinuousLinearMap.comp_apply]
  ring

theorem constraint_diff (t : ℝ) (q : Domain) :
    fderiv ℝ (constraint m) (base t) q = 3*(kappa*q.1.1+q.2.2.1)-(1-t)*q.2.2.2 := by
  have a := m.df.comp (f:=⇑toPoint) (base t) toPoint.hasFDerivAt
  have d := a.sub ((toT.hasFDerivAt.const_sub (1:ℝ)).mul toW.hasFDerivAt)
  have z : fderiv ℝ (constraint m) (base t) q = _ := DFunLike.congr_fun d.fderiv q
  rw [z]
  simp [X,Y,Z,toPoint,toT,toW,base,ContinuousLinearMap.comp_apply]
  ring

def jac (v : Budget) (t d : ℝ) (z : Triple) : Triple :=
  (2*curvature v*(z.1+shift v*z.2.1),
   2*curvature v*shift v*(z.1+shift v*z.2.1) + 2*alpha v*z.2.1 + 2*t*z.2.2,
   3*(kappa*d+z.2.1)-(1-t)*z.2.2)

theorem system_diff (t : ℝ) (q : Domain) :
    fderiv ℝ (system m) (base t) q = jac v t q.1.1 q.2 := by
  have d := (system_an m t).differentiableAt
  have a : DifferentiableAt ℝ (grad m ex) (base t) := d.fst
  have b : DifferentiableAt ℝ (grad m ey) (base t) := d.snd.fst
  have c : DifferentiableAt ℝ (constraint m) (base t) := d.snd.snd
  have z : fderiv ℝ (system m) (base t) q =
      (fderiv ℝ (grad m ex) (base t) q,fderiv ℝ (grad m ey) (base t) q,
        fderiv ℝ (constraint m) (base t) q) :=
    DFunLike.congr_fun (a.hasFDerivAt.prodMk (b.hasFDerivAt.prodMk c.hasFDerivAt)).fderiv q
  rw [z,grad_diff,grad_diff,constraint_diff]
  simp only [ex,ey,jac,Prod.mk.injEq]
  exact ⟨by ring,by ring,trivial⟩

end
end Birrell.Decode.LemmaFive
