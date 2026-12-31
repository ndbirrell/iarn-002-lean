module

public import Birrell.PairAverage
public import Birrell.ExGap

/-! Paper 1, loss at maximum binary bias. The fixed-bias constraint
is part of the feasible set in every minimum below. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Few
open Matrix MeasureTheory Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {e : ℝ}

/-- At success p the average binary bias is 2p−1. This restates the
constraint in terms of C(e), as in the definition of L_k. -/
theorem bias_constraint (ν : Budget) (n : ℕ) (e : ℝ) :
    atCeiling ν n e = {l | ∃ p, scheme ν n e p l ∧ 2*p-1 = C e} := by
  ext l
  constructor
  · intro h
    exact ⟨R e,h,by unfold R;ring⟩
  · rintro ⟨p,h,eq⟩
    have u : p = R e := by unfold R;linarith
    rw [u] at h
    exact h

/-- The displayed one- and two-output loss formulas, including the endpoints. -/
theorem one_two (ν : Budget) (lo : 0 ≤ e) (hi : e ≤ 1/2) :
    IsLeast {l | ∃ p, scheme ν 1 e p l ∧ 2*p-1 = C e} 1 ∧
    IsLeast {l | ∃ p, scheme ν 2 e p l ∧ 2*p-1 = C e}
      (1 - Real.sqrt (1-((1-2*e)/Real.sqrt 3)^2)) := by
  rw [← bias_constraint,← bias_constraint]
  exact ⟨one_minimum ν lo hi,two_minimum ν lo hi⟩

/-- The previous three- and four-output statements and the new minima
all refer to the same loss, output-count convention and binary ceiling. -/
theorem all_minima (ν : Budget) (lo : 0 ≤ e) (hi : e ≤ 1/2) :
    IsLeast (atCeiling ν 1 e) (L1 e) ∧ IsLeast (atCeiling ν 2 e) (L2 e) ∧
    IsLeast (atCeiling ν 3 e) (L3 e) ∧ IsLeast (atCeiling ν 4 e) 0 := by
  refine ⟨one_minimum ν lo hi,two_minimum ν lo hi,?_,?_⟩
  · have eq : atCeiling ν 3 e = {l | strategy ν .three e (R e) l} := by
      ext l
      exact scheme_agrees .three
    rw [eq]
    exact theorem3_loss ν lo hi
  · refine ⟨(scheme_agrees .four).mpr (four_perfect ν lo hi),?_⟩
    intro l h
    exact ((scheme_agrees .four).mp h).nonneg

theorem input_all_minima (lo : 0 ≤ e) (hi : e ≤ 1/2) :
    IsLeast (inputLosses 1 e) (L1 e) ∧ IsLeast (inputLosses 2 e) (L2 e) ∧
    IsLeast (inputLosses 3 e) (L3 e) ∧ IsLeast (inputLosses 4 e) 0 := by
  simp only [input_losses_eq]
  exact all_minima .mean lo hi

/-- Perfect exclusion at maximal binary success requires at least two
labels at the endpoint. With two it occurs only there. -/
theorem perfect_exclusion (ν : Budget) (lo : 0 ≤ e) (hi : e ≤ 1/2) :
    0 ∉ atCeiling ν 1 e ∧ (0 ∈ atCeiling ν 2 e ↔ e = 1/2) := by
  rw [one_ceiling ν lo hi]
  exact ⟨by simp,perfect_iff ν lo hi⟩

end
end Birrell.Decode.Few
