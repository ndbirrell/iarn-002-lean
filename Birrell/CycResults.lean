module

public import Birrell.CycComponent
public import Birrell.CrossEndpoints

/-! Paper 1, Proposition 1 and Appendix C, with the cyclic condition expressed
on unit columns in the original labelling of every component. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Cross.Cyc
open Matrix MeasureTheory Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {ν : Budget} {e p l : ℝ}

/-- Shared seeds in manuscript coordinates. No matrix-valued measurable
selection is assumed. Only the three statistics of each seed are averaged. -/
def shared (ν : Budget) (e p l : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
    (c u v : Ω → ℝ), Integrable c μ ∧ Integrable u μ ∧ Integrable v μ ∧
    (∀ᵐ w ∂μ, component ν e (c w) (u w) (v w)) ∧
    (ν = .mean → (∫ w,c w ∂μ) ≤ e) ∧ p = (∫ w,u w ∂μ) ∧ l = ∫ w,v w ∂μ

theorem shared_iff : shared ν e p l ↔ family ν e p l := by
  simp only [shared,family,component_iff]

theorem unrestricted (h : shared ν e p l) : strategy ν .three e p l :=
  family_strategy (shared_iff.mp h)

def scoreSet (ν : Budget) (e γ : ℝ) : Set ℝ :=
  {s | ∃ p l, shared ν e p l ∧ s = p-γ*l}

theorem all_penalties (ν : Budget) (e γ : ℝ) :
    scoreSet ν e γ = {s | ∃ p l, family ν e p l ∧ s = p-γ*l} := by
  simp only [scoreSet,shared_iff]

theorem score_set (ν : Budget) (e : ℝ) :
    scoreSet ν e (1/5) = cyclicScores ν e := by
  rw [all_penalties]
  simp only [cyclicScores,show ∀ l : ℝ, 1/5*l = l/5 by intro;ring]

def paperOptimum (ν : Budget) (e : ℝ) := sSup (scoreSet ν e (1/5))

theorem optimum_eq (ν : Budget) (e : ℝ) : paperOptimum ν e = cyclicOptimum ν e := by
  rw [paperOptimum,score_set,cyclicOptimum]

/-- The two-variable reduction concerns a single component of cost at most e.
The shared mean constraint above still allows more expensive components. -/
theorem rectangle (ν : Budget) (lo : 0 ≤ e) (hi : e ≤ critical) (t : ℝ) :
    (∀ q p l, component ν e q p l → q ≤ e → p-l/5 ≤ t) ↔
      (∀ B V, region ν e B V → planeValue ν e B V ≤ t) := by
  simp only [component_iff]
  exact two_variables ν lo hi t

theorem zero_budget :
    ∃ x ∈ Set.Icc (1.27615584:ℝ) 1.27615586,
      (∀ ν, paperOptimum ν 0 = zeroScore x) ∧
      ∀ y ∈ Set.Icc (0.33:ℝ) 2.4, y ≠ x → zeroScore y < zeroScore x := by
  simpa only [optimum_eq] using zero_optimum

theorem left_bounds :
    (∀ e : ℝ, e ≤ 0.0027489 → paperOptimum .mean e ≤ 0.78867508) ∧
    (∀ e : ℝ, e ≤ 0.0027809 → paperOptimum .cap e ≤ 0.78867508) := by
  simpa only [optimum_eq] using lower_endpoints

theorem right_bounds : R 0 < paperOptimum .mean 0.0027490 ∧
    R 0 < paperOptimum .cap 0.0027810 := by
  simpa only [optimum_eq] using upper_endpoints

/-- Use the budget range stated in the paper for both strict crossings. -/
def crossing (ν : Budget) :=
  sInf {e ∈ Set.Icc (0:ℝ) (1/2) | R 0 < paperOptimum ν e}

def unrestrictedCrossing (ν : Budget) :=
  sInf {e ∈ Set.Icc (0:ℝ) (1/2) | R 0 < optimum ν .three e (1/5)}

private theorem cut (f : ℝ → ℝ) {x : ℝ} (lo : 0 ≤ x) (hi : x ≤ 1/2) (h : R 0 < f x) :
    sInf {e ∈ Set.Icc (0:ℝ) (1/2) | R 0 < f e} =
      sInf {e | 0 ≤ e ∧ R 0 < f e} := by
  let s := {e ∈ Set.Icc (0:ℝ) (1/2) | R 0 < f e}
  let t := {e | 0 ≤ e ∧ R 0 < f e}
  have bs : BddBelow s := ⟨0,fun _ a => a.1.1⟩
  have bt : BddBelow t := ⟨0,fun _ a => a.1⟩
  have hx : x ∈ s := ⟨⟨lo,hi⟩,h⟩
  change sInf s = sInf t
  apply le_antisymm
  · apply le_csInf (show t.Nonempty from ⟨x,lo,h⟩)
    intro e he
    rcases le_total e (1/2) with a|a
    · exact csInf_le bs (show e ∈ s from ⟨⟨he.1,a⟩,he.2⟩)
    · exact (csInf_le bs hx).trans (hi.trans a)
  · apply le_csInf (show s.Nonempty from ⟨x,hx⟩)
    intro e he
    exact csInf_le bt (show e ∈ t from ⟨he.1.1,he.2⟩)

theorem crossing_eq (ν : Budget) : crossing ν = cyclicCrossing ν := by
  simp only [crossing,optimum_eq,crossing_inf]
  cases ν
  · exact cut _ (by norm_num) (by norm_num) upper_endpoints.1
  · exact cut _ (by norm_num) (by norm_num) upper_endpoints.2

theorem unrestricted_eq (ν : Budget) : unrestrictedCrossing ν = allCrossing ν := by
  unfold unrestrictedCrossing allCrossing
  cases ν
  · exact cut (fun e => optimum .mean .three e (1/5)) (by norm_num) (by norm_num)
      unrestricted_endpoints.1.1
  · exact cut (fun e => optimum .cap .three e (1/5)) (by norm_num) (by norm_num)
      unrestricted_endpoints.2.1

theorem all_le (ν : Budget) : unrestrictedCrossing ν ≤ crossing ν := by
  rw [unrestricted_eq,crossing_eq]
  exact all_le_cyclic ν

/-- Proposition 1 for the original, seed-dependent cyclic components. -/
theorem proposition1 :
    (0.0027489 ≤ crossing .mean ∧ crossing .mean ≤ 0.0027490) ∧
    (0.0027809 ≤ crossing .cap ∧ crossing .cap ≤ 0.0027810) ∧
    unrestrictedCrossing .mean ≤ 0.0027490 ∧ unrestrictedCrossing .cap ≤ 0.0027810 := by
  simpa only [crossing_eq,unrestricted_eq] using Cross.proposition1

end
end Birrell.Decode.Cross.Cyc
