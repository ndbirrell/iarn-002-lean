module

public import Birrell.CubicInverse

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.LemmaFive
open Filter Topology
noncomputable section


abbrev L := Triple →L[ℝ] ℝ
def X : L := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
def Y : L := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
def Z : L := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
def ex : Triple := (1,0,0)
def ey : Triple := (0,1,0)

def dir (a : Triple → ℝ) (u z : Triple) : ℝ := fderiv ℝ a z u

theorem dir_analytic {a : Triple → ℝ} (h : AnalyticAt ℝ a 0) (u : Triple) :
    AnalyticAt ℝ (dir a u) 0 := by
  apply ContDiffAt.analyticAt
  exact (h.fderiv.contDiffAt.clm_apply contDiffAt_const)

def piece (a : Triple → ℝ) (P Q : L) : Triple → ℝ := fun z => a z * (P z * Q z)
theorem piece_an {a : Triple → ℝ} (h : AnalyticAt ℝ a 0) (P Q : L) :
    AnalyticAt ℝ (piece a P Q) 0 :=
  h.mul ((P.analyticAt _).mul (Q.analyticAt _))

theorem piece_dir {a : Triple → ℝ} (h : AnalyticAt ℝ a 0) (P Q : L) (u : Triple) :
    dir (piece a P Q) u 0 = 0 ∧
    HasFDerivAt (dir (piece a P Q) u) (a 0 • (Q u • P + P u • Q)) 0 := by
  have e : dir (piece a P Q) u =ᶠ[𝓝 0]
      fun z => a z * (P z * Q u + Q z * P u) + (P z * Q z) * dir a u z := by
    filter_upwards [h.eventually_analyticAt] with z hz
    have d := hz.differentiableAt.hasFDerivAt.mul (P.hasFDerivAt.mul Q.hasFDerivAt)
    exact DFunLike.congr_fun d.fderiv u
  refine ⟨by rw [e.eq_of_nhds];simp,?_⟩
  have t := (h.differentiableAt.hasFDerivAt.mul
    ((P.hasFDerivAt.mul_const (Q u)).add (Q.hasFDerivAt.mul_const (P u)))).add
    ((P.hasFDerivAt.mul Q.hasFDerivAt).mul (dir_analytic h u).differentiableAt.hasFDerivAt)
  apply HasFDerivAt.congr_of_eventuallyEq _ e
  apply t.congr_fderiv
  simp

/-- A local inverse chart, the analytic lifted amplitude and the
three homogeneous quadratic coefficients of the binary deficit. -/
structure Model (v : Budget) where
  U : Triple → Triple
  au : AnalyticAt ℝ U 0
  at0 : U 0 = contact
  right : ∀ᶠ z in 𝓝 (0 : Triple), localCoords v (U z) = z
  left : ∀ᶠ p in 𝓝 contact, U (localCoords v p) = p
  A : Triple → ℝ
  B : Triple → ℝ
  H : Triple → ℝ
  a : AnalyticAt ℝ A 0
  b : AnalyticAt ℝ B 0
  h : AnalyticAt ℝ H 0
  a0 : A 0 = curvature v
  b0 : B 0 = curvature v * shift v ^ 2 + alpha v
  h0 : H 0 = 2 * curvature v * shift v
  form : ∀ᶠ z : Triple in 𝓝 0,
    piece A X X z + piece B Y Y z + piece H X Y z = R (critical-z.2.2)-score3 (U z)
  f : Triple → ℝ
  af : AnalyticAt ℝ f 0
  amp : ∀ z, f z = amplitude (U z).1 (U z).2.1
  f0 : f 0 = 0
  df : HasFDerivAt f ((3:ℝ) • (kappa • Z + Y)) 0

variable {v : Budget}
def Model.D (m : Model v) : Triple → ℝ :=
  fun z => piece m.A X X z + piece m.B Y Y z + piece m.H X Y z

theorem Model.ad (m : Model v) : AnalyticAt ℝ m.D 0 :=
  ((piece_an m.a X X).add (piece_an m.b Y Y)).add (piece_an m.h X Y)

theorem Model.jet (m : Model v) (u : Triple) :
    dir m.D u 0 = 0 ∧ HasFDerivAt (dir m.D u)
      (m.A 0 • (X u • X + X u • X) + m.B 0 • (Y u • Y + Y u • Y) +
       m.H 0 • (Y u • X + X u • Y)) 0 := by
  have e : dir m.D u =ᶠ[𝓝 0] fun z =>
      dir (piece m.A X X) u z + dir (piece m.B Y Y) u z + dir (piece m.H X Y) u z := by
    filter_upwards [(piece_an m.a X X).eventually_analyticAt,
      (piece_an m.b Y Y).eventually_analyticAt,(piece_an m.h X Y).eventually_analyticAt] with z a b h
    exact DFunLike.congr_fun ((a.differentiableAt.hasFDerivAt.add
      b.differentiableAt.hasFDerivAt).add h.differentiableAt.hasFDerivAt).fderiv u
  obtain ⟨a,da⟩ := piece_dir m.a X X u
  obtain ⟨b,db⟩ := piece_dir m.b Y Y u
  obtain ⟨c,dc⟩ := piece_dir m.h X Y u
  exact ⟨by rw [e.eq_of_nhds,a,b,c,add_zero,add_zero],
    ((da.add db).add dc).congr_of_eventuallyEq e⟩

end
end Birrell.Decode.LemmaFive
