module

public import Birrell.CrossPrepare
public import Birrell.CrossScores

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Cross
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section


/-- The two terminating-decimal parameter choices of Paper 1, Appendix C.
The existence statements include the full physical readouts. -/
theorem mean_witness :
    ∃ c : Choice .mean 0.0027490,
      fullGram c.z.1 = gram3 (point meanB meanV meanU) ∧
      0.788675136 < c.value (1/5) ∧ R 0 < c.value (1/5) := by
  obtain ⟨c,g,w,_⟩ := prepare_mean (B:=meanB) (V:=meanV) (e:=0.0027490)
    (by norm_num [meanB,meanV]) (by norm_num [meanB]) (by norm_num [meanV])
    (by norm_num [meanB,meanV]) (by norm_num [meanB,meanV])
    (by norm_num [meanV]) (by norm_num [meanB,meanV]) (by norm_num [meanV])
  have z : 0.788675136 < c.value (1/5) := by rw [w]; exact mean_score (W:=c.z.1) g
  exact ⟨c,g,z,lt_trans (by linarith [target_decimal.2]) z⟩

theorem cap_witness :
    ∃ c : Choice .cap 0.0027810,
      fullGram c.z.1 = gram3 (point capB capV capU) ∧
      (∀ i, 1-(J*letters4 c.z.1 i).trace.re = 0.0027810) ∧
      0.78867518 < c.value (1/5) ∧ R 0 < c.value (1/5) := by
  obtain ⟨c,g,w,h⟩ := prepare_cap (B:=capB) (V:=capV) (e:=0.0027810)
    (by norm_num [capB,capV]) (by norm_num [capB]) (by norm_num [capV])
    (by norm_num [capB,capV]) (by norm_num [capB,capV]) (by norm_num) (by norm_num)
    (by norm_num [capV]) (by norm_num [capB,capV])
  have z : 0.78867518 < c.value (1/5) := by rw [w]; exact cap_score (W:=c.z.1) g
  exact ⟨c,g,h,z,lt_trans (by linarith [target_decimal.2]) z⟩

def allCrossing (ν : Budget) :=
  sInf {e : ℝ | 0 ≤ e ∧ R 0 < optimum ν .three e (1/5)}

theorem all_upper {ν : Budget} {e : ℝ} (lo : 0 ≤ e) (hi : e ≤ 1/2)
    (c : Choice ν e) (h : R 0 < c.value (1/5)) :
    R 0 < optimum ν .three e (1/5) ∧ allCrossing ν ≤ e := by
  have t := h.trans_le (score_bound c.realizes lo hi (by norm_num : (0:ℝ)<1/5))
  exact ⟨t,csInf_le (show BddBelow {x : ℝ | 0 ≤ x ∧ R 0 < optimum ν .three x (1/5)}
    from ⟨0, fun _ hx => hx.1⟩) (show 0 ≤ e ∧ _ from ⟨lo,t⟩)⟩

theorem unrestricted_endpoints :
    (R 0 < optimum .mean .three 0.0027490 (1/5) ∧ allCrossing .mean ≤ 0.0027490) ∧
    (R 0 < optimum .cap .three 0.0027810 (1/5) ∧ allCrossing .cap ≤ 0.0027810) := by
  obtain ⟨m,_,_,hm⟩ := mean_witness
  obtain ⟨c,_,_,_,hc⟩ := cap_witness
  exact ⟨all_upper (by norm_num) (by norm_num) m hm,all_upper (by norm_num) (by norm_num) c hc⟩

end
end Birrell.Decode.Cross
