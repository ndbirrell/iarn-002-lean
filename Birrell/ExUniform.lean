module

public import Birrell.ExCurve
public import Birrell.ExRate

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

open Tilt

theorem tilt_trial (ν : Budget) {e t : ℝ} (lo : 0 ≤ e) (hi : e ≤ 1/2)
    (a : -1/8 < t) (b : t < 1/8) {O : Fin 3 → M 4 4} (ho : ∀ j, BinaryObservable (O j)) :
    strategy ν .three e (success O (letters4 (family e t))) (tiltLoss e t) := by
  have h := params lo hi a b
  obtain ⟨D,hD,hl⟩ := exclusion lo hi a b
  apply trial.single (c:=e) _ le_rfl
  refine ⟨4,letters4 (family e t),P,O,D,fun i => (letters4_pure h.gram i).1,plane.1,plane.2,ho,
    ⟨hD.1,hD.2.1,fun _ => hD.2.2⟩,fun _ i => ?_,(full_cost h.cost).symm,rfl,hl.symm⟩
  have s : (P*letters4 (family e t) i).trace.re=1-e := h.cost i
  rw [s];linarith

theorem flat_score {e t : ℝ} (lo : 0 ≤ e) (hi : e ≤ 1/2) (ht : 0 ≤ t) (hu : t < 1/8) :
    ∃ O, (∀ j, BinaryObservable (O j)) ∧
      R e - success O (letters4 (family e t)) ≤ 32768*t^2 := by
  obtain ⟨hm,h⟩ := at_origin lo hi
  have hn : ∀ i, ((family e 0)ᴴ*family e 0) i i = 1/4 :=
    (params (t:=0) lo hi (by norm_num) (by norm_num)).gram
  obtain ⟨O,ho,hs⟩ := win lo hi hn (mean_to_gram lo hi (diag_weighted.mpr hn) hm) h
  refine ⟨O,ho,?_⟩
  have ub := (tilt_trial .cap (t:=-t) lo hi (by linarith) (by linarith) ho).ceiling lo hi
  simp only [success,letters4_prior,Fin.sum_univ_three] at hs ub ⊢
  have r (j) := (abs_le.mp (response_second lo hi ht hu.le O ho j)).1
  have h0 := r 0
  have h1 := r 1
  have h2 := r 2
  simp only [show ∀ A : M 4 4, colOuter A A = pureLetters A from fun _ => rfl] at hs ub ⊢
  linarith

theorem no_loss_tilt {e : ℝ} (lo : 0 ≤ e) (lt : e < critical)
    (small : critical-e < 1/216) :
    tiltLoss e (27*(critical-e)) = 0 := by
  let t := 27*(critical-e)
  have tp : 0 < t := by unfold t;linarith
  have th : t < 1/8 := by unfold t;linarith
  have s : 1+t/3 ≤ Real.sqrt (1+t) := Real.le_sqrt_of_sq_le (by nlinarith)
  have r := Real.sqrt_le_sqrt (show 2*(1-e)-t ≤ 2*(1-e) by linarith)
  have b : Real.sqrt (2*(1-e)-t)-Real.sqrt (1+t)-Real.sqrt (2*e) ≤ 0 := by
    linarith [contact_modulus lo lt,show t=27*(critical-e) from rfl]
  rw [tiltLoss,max_eq_right b];norm_num

/-- Uniform quadratic order, independent of local uniqueness or symmetry of any maximizer. -/
theorem uniform_order (v : Budget) {e γ : ℝ} (lo : 0 ≤ e)
    (lt : e < critical) (small : critical-e < 1/216) (hg : 0 < γ) :
    γ/(1+γ)*(critical-e)^2/120000 ≤ optimizedGap v e γ ∧
    optimizedGap v e γ ≤ 24000000 * (γ/(1+γ)) * (critical-e)^2 := by
  have hi := (lt.trans critical_range.2).le
  obtain ⟨O,ho,h⟩ := flat_score (t:=27*(critical-e)) lo hi (by linarith) (by linarith)
  have a := score_bound (tilt_trial v (t:=27*(critical-e)) lo hi
    (by linarith) (by linarith) ho) lo hi hg
  rw [no_loss_tilt lo lt small,mul_zero,sub_zero] at a
  have u : optimizedGap v e γ ≤ 32768*27^2*(critical-e)^2 := by
    unfold optimizedGap
    linarith
  refine ⟨quadratic_lower v lo lt hg,?_⟩
  rw [← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith [quadratic_upper v lo lt hg,mul_le_mul_of_nonneg_left u hg.le,
    mul_nonneg hg.le (sq_nonneg (critical-e))]

end
end Birrell.Decode
