module

public import Birrell.GapTilt
public import Birrell.GapMotion
public import Birrell.GapReadout

/-! Paper 1, Theorem 3. A global two-sided estimate, with upper
constant 351 for both budgets. This proof uses only feasible strategies
and the binary ceiling, independently of local cyclic optimality. -/

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

/-- A single choice of optimal binary readouts at zero tilt loses at most
t² for any forward tilt up to 1/2. The backward tilt is feasible and hence
cannot beat the same ceiling. This replaces the second derivative argument
by an exact central difference bound, also at the endpoints. -/
theorem tilt_flat_global {e : ℝ} (lo : 0 ≤ e) (lt : e < critical) :
    ∃ O : Fin 3 → M 4 4, (∀ j, BinaryObservable (O j)) ∧
      success O (letters4 (Tilt.family e 0)) = R e ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ 1/2 →
        R e - success O (letters4 (Tilt.family e t)) ≤ t^2 := by
  have hi := (lt.trans critical_range.2).le
  obtain ⟨hm,h⟩ := Tilt.at_origin lo hi
  have hn : ∀ i, ((Tilt.family e 0)ᴴ * Tilt.family e 0) i i = 1/4 :=
    (wide_params (t:=0) lo lt (by norm_num) (by norm_num)).gram
  obtain ⟨O,ho,hs⟩ := win lo hi hn (mean_to_gram lo hi (diag_weighted.mpr hn) hm) h
  refine ⟨O,ho,hs,fun t ht hu => ?_⟩
  have hx : sqF (Tilt.family e 0) = 1 := by
    norm_num [sqF,Birrell.hs,Matrix.trace,Fin.sum_univ_four,hn]
  obtain ⟨a,b,c⟩ := Tilt.family_motion lt ht hu
  have d := (abs_le.mp (Tilt.score_diff hx a b c ho)).1
  linarith only [hs,d,negative_trial lo lt ht hu ho]

/-- The binary price of enforcing perfect exclusion with at most three
outcomes is at most 324 times the squared distance to contact. The success
and loss work for both constraints, independently of the penalty. -/
theorem zero_loss_324 {e : ℝ} (lo : 0 ≤ e) (hi : e ≤ critical) :
    ∃ p : ℝ, (∀ v : Budget, strategy v .three e p 0) ∧
      R e - p ≤ 324*(critical-e)^2 := by
  rcases hi.eq_or_lt with rfl | lt
  · have z := (loss_threshold lo critical_range.2.le).2.mpr le_rfl
    exact ⟨R critical,fun v => by
      simpa only [z] using three_at_ceiling v lo critical_range.2.le,by simp⟩
  obtain ⟨t,ht,hu,hb,hp⟩ := zero_loss_parameter lo lt
  obtain ⟨O,ho,_,hs⟩ := tilt_flat_global lo lt
  refine ⟨_,fun v => hp v O ho,(hs t ht hu).trans ?_⟩
  linarith only [pow_le_pow_left₀ ht hb 2]

/-- Either keep the optimal binary score or use the zero-loss tilt. -/
theorem gap_comparisons (v : Budget) {e γ : ℝ}
    (lo : 0 ≤ e) (hi : e ≤ critical) (hg : 0 < γ) :
    optimizedGap v e γ ≤ 27*γ*(critical-e)^2 ∧
    optimizedGap v e γ ≤ 324*(critical-e)^2 := by
  constructor
  · rcases hi.eq_or_lt with rfl | lt
    · rw [theorem3_above v le_rfl critical_range.2.le hg]
      simp
    exact quadratic_upper v lo lt hg
  · obtain ⟨p,hp,h⟩ := zero_loss_324 lo hi
    have b := score_bound (hp v) lo (hi.trans critical_range.2.le) hg
    rw [mul_zero,sub_zero] at b
    exact (sub_le_sub_left b (R e)).trans h

/-- The global upper bound. Adding the first comparison to γ times
the second yields the common factor γ/(1+γ) with constant 27+324. -/
theorem gap_upper_351 (v : Budget) {e γ : ℝ}
    (lo : 0 ≤ e) (hi : e ≤ critical) (hg : 0 < γ) :
    optimizedGap v e γ ≤ 351*(γ/(1+γ))*(critical-e)^2 := by
  obtain ⟨a,b⟩ := gap_comparisons v lo hi hg
  rw [← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [a,mul_le_mul_of_nonneg_left b hg.le]

/-- The global estimate for the unrestricted optimum, including zero
leakage and contact. The earlier lower constant is unchanged. -/
theorem uniform_order_351 (v : Budget) {e γ : ℝ}
    (lo : 0 ≤ e) (hi : e ≤ critical) (hg : 0 < γ) :
    γ/(1+γ)*(critical-e)^2/120000 ≤ optimizedGap v e γ ∧
    optimizedGap v e γ ≤ 351*(γ/(1+γ))*(critical-e)^2 := by
  refine ⟨?_,gap_upper_351 v lo hi hg⟩
  rcases hi.eq_or_lt with rfl | lt
  · rw [theorem3_above v le_rfl critical_range.2.le hg]
    simp
  exact quadratic_lower v lo lt hg

end
end Birrell.Decode
