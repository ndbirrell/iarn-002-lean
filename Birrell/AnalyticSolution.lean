module

public import Birrell.AnalyticSystem
public import Birrell.AnalyticTaylor

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.LemmaFive
open Filter Topology
open scoped ContDiff
noncomputable section

variable {v : Budget} (m : Model v)

def den (v : Budget) (t : ℝ) := alpha v*(1-t) + 3*t
def speedY (v : Budget) (t : ℝ) := -(3*t*kappa) / den v t
def speedW (v : Budget) (t : ℝ) := 3*kappa*alpha v / den v t
def speed (v : Budget) (t : ℝ) : Triple :=
  (-shift v*speedY v t,speedY v t,speedW v t)

theorem den_pos (v : Budget) {t : ℝ} (ht : t ∈ I) : 0 < den v t := by
  have n := alpha_pos v
  have a := ht.1
  rcases ht.2.eq_or_lt with rfl | b
  · norm_num [den]
  · have k : 0 < 1-t := sub_pos.mpr b
    unfold den
    positivity

theorem jac_solve {t : ℝ} (ht : t ∈ I) (d : ℝ) (z : Triple)
    (e : jac v t d z = 0) : z = d • speed v t := by
  have c : 0 < curvature v := by cases v <;> unfold curvature <;> positivity
  have a : 2*curvature v*(z.1+shift v*z.2.1) = 0 := by exact congrArg Prod.fst e
  have x := (mul_eq_zero.mp a).resolve_left (by positivity)
  have b := congrArg (fun q : Triple => q.2.1) e
  have r := congrArg (fun q : Triple => q.2.2) e
  simp only [jac,x,mul_zero,zero_add,Prod.snd_zero,Prod.fst_zero] at b r
  have n := (den_pos v ht).ne'
  have y : z.2.1 = d * speedY v t := by
    rw [speedY,← mul_div_assoc,eq_div_iff n,den]
    linear_combination (1-t)/2*b + t*r
  have w : z.2.2 = d * speedW v t := by
    rw [speedW,← mul_div_assoc,eq_div_iff n,den]
    linear_combination 3/2*b - alpha v*r
  refine Prod.ext ?_ (Prod.ext y w)
  change z.1 = d * (-shift v*speedY v t)
  rw [y] at x
  linarith only [x]

structure Branch {v : Budget} (m : Model v) where
  g : ℝ × ℝ → Triple
  near : ∀ t ∈ I, ∀ᶠ p in 𝓝 ((0,t) : ℝ × ℝ), AnalyticAt ℝ g p ∧ system m (p,g p) = 0
  zero : ∀ t ∈ I, g (0,t) = 0

theorem hasBranch : Nonempty (Branch m) := by
  have inj : ∀ t ∈ I, ∀ z : Triple, fderiv ℝ (system m) (base t) (0,z) = 0 → z = 0 := by
    intro t ht z h
    rw [system_diff] at h
    simpa using jac_solve ht 0 z h
  obtain ⟨g,h⟩ := analytic_strip (system m) (fun t _ => system_an m t) (system_zero m) inj
  exact ⟨⟨g,fun t ht => (h t ht).1,fun t ht => (h t ht).2⟩⟩

variable {m} (b : Branch m)
theorem Branch.an {t : ℝ} (ht : t ∈ I) : AnalyticAt ℝ b.g (0,t) :=
  ((b.near t ht).self_of_nhds).1

theorem Branch.deriv {t : ℝ} (ht : t ∈ I) :
    fderiv ℝ b.g (0,t) (1,0) = speed v t := by
  let F := fun p => (p,b.g p)
  have k : F (0,t) = base t := by simp [F,b.zero t ht,base]
  have d := (hasFDerivAt_id (𝕜:=ℝ) ((0,t) : ℝ × ℝ)).prodMk
    (b.an ht).differentiableAt.hasFDerivAt
  have a := (system_an m t).differentiableAt
  rw [← k] at a
  have comp := a.hasFDerivAt.comp (f:=F) (0,t) d
  have eq : (fun _ : ℝ × ℝ => (0:Triple)) =ᶠ[𝓝 (0,t)] system m ∘ F := by
    filter_upwards [b.near t ht] with p hp
    exact hp.2.symm
  have z := DFunLike.congr_fun ((comp.congr_of_eventuallyEq eq).unique
    (hasFDerivAt_const (𝕜:=ℝ) (0:Triple) (0,t))) (1,0)
  change fderiv ℝ (system m) (F (0,t)) ((1,0),fderiv ℝ b.g (0,t) (1,0)) = 0 at z
  rw [k,system_diff] at z
  simpa using jac_solve ht 1 _ z

theorem Branch.expansion : ∃ K : ℝ, 0 < K ∧ ∀ᶠ δ in 𝓝 (0:ℝ), ∀ t ∈ I,
    ‖b.g (δ,t) - δ • speed v t‖ ≤ K * δ^2 := by
  obtain ⟨K,hK,h⟩ := strip_taylor b.g (fun _ ht => b.an ht)
  refine ⟨K,hK,?_⟩
  filter_upwards [h] with δ e
  intro t ht
  simpa only [b.deriv ht,b.zero t ht,sub_zero] using e t ht

end
end Birrell.Decode.LemmaFive
