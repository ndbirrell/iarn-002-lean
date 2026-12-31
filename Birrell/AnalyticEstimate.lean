module

public import Birrell.AnalyticOptimal
public import Birrell.CubicTheorem

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.LemmaFive
open Filter Topology
open scoped ContDiff
noncomputable section

variable {v : Budget} {m : Model v} (b : Branch m)

/-- The continuous extension of c, expressed in the closed penalty coordinate. -/
def coeff (v : Budget) (t : ℝ) := 4*t*alpha v / den v t

theorem den_lam (v : Budget) {γ : ℝ} (hg : 0 < γ) :
    den v (lam γ) = (alpha v + 3*γ)/(1+γ) := by
  unfold den lam
  field_simp;ring

theorem coeff_eq (v : Budget) {γ : ℝ} (hg : 0 < γ) :
    coeff v (lam γ) = gapCoeff v γ := by
  rw [coeff,den_lam v hg,gapCoeff,lam]
  have a := alpha_pos v
  field_simp

theorem speed_eq (v : Budget) {γ : ℝ} (hg : 0 < γ) (δ : ℝ) :
    δ * speedY v (lam γ) = branchY v γ δ := by
  rw [speedY,den_lam v hg,lam,branchY]
  have a := alpha_pos v
  field_simp

theorem extend_bound (δ M : ℝ) (an : ∀ t ∈ I, AnalyticAt ℝ b.G (δ,t))
    (fin : ∀ γ : ℝ, 0 < γ →
      |b.G (δ,lam γ) - gapCoeff v γ * δ^2| ≤ M * lam γ * δ^3) :
    ∀ t ∈ I, |b.G (δ,t)-coeff v t * δ^2| ≤ M*t*δ^3 := by
  let f := fun t => |b.G (δ,t) - coeff v t * δ^2|
  let g := fun t => M*t*δ^3
  have a : ∀ t ∈ Set.Ioo (0:ℝ) 1, f t ≤ g t := by
    intro t ht
    let γ := t/(1-t)
    have h : 0 < γ := div_pos ht.1 (sub_pos.mpr ht.2)
    have d : lam γ = t := by
      rw [lam,div_eq_iff (by positivity : 1+γ ≠ 0)]
      unfold γ
      have p := sub_pos.mpr ht.2
      field_simp;ring
    have z := fin γ h
    rw [← coeff_eq v h,d] at z
    exact z
  have c : closure (Set.Ioo (0:ℝ) 1) = I := closure_Ioo zero_ne_one
  have h : ContinuousOn f I := by
    intro t ht
    have k : ContinuousAt (fun t => b.G (δ,t)) t :=
      (an t ht).continuousAt.comp (f:=fun t => (δ,t)) (by fun_prop)
    have n : ContinuousAt (coeff v) t := by
      unfold coeff
      apply ContinuousAt.div (by fun_prop) _ (den_pos v ht).ne'
      unfold den;fun_prop
    exact ((k.sub (n.mul continuousAt_const)).abs).continuousWithinAt
  intro t ht
  exact le_on_closure a (by rw [c];exact h) (by unfold g;fun_prop) (by rw [c]; exact ht : t ∈ _)

theorem uniform_cubic :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (v : Budget) (m : Model v) (b : Branch m),
    ∀ᶠ δ in 𝓝 (0:ℝ), 0 < δ → ∀ t ∈ I,
      |b.G (δ,t)-coeff v t * δ^2| ≤ M*t*δ^3 := by
  obtain ⟨r,M,hr,hM,h⟩ := theorem3_uniform
  refine ⟨M,hM,fun v m b => ?_⟩
  filter_upwards [b.band,b.optimal,Iio_mem_nhds hr] with δ reg opt u
  intro hd
  apply extend_bound b δ M (fun _ ht => (reg _ ht).self_of_nhds.2.2.1)
  intro γ hg
  rw [← (opt hd γ hg).2]
  exact (h v δ γ hd u hg).1

end
end Birrell.Decode.LemmaFive
