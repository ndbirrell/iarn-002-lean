module

public import Birrell.ExModel

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
noncomputable section

/-- Theorem 2's constant on a closed interval of leakage budgets. -/
def stabK (E : ℝ) := (Real.sqrt 8 / (1-2*E)+128)^2

/-- The overlap magnitude at mean-bias equality. -/
def targetH (e : ℝ) := (1-2*e)/Real.sqrt 3

theorem targetH_sq (e : ℝ) : (targetH e)^2=(1-2*e)^2/3 := by
  rw [targetH,div_pow,Real.sq_sqrt (by norm_num)]

/-- Factoring the difference of squares retains the leading coefficient
even when the actual overlap vanishes. -/
theorem stability_root {e E h m T : ℝ} (lo : 0 ≤ e) (le : e ≤ E) (hi : E < 1/2)
    (hn : 0 ≤ h) (tn : 0 ≤ T) (hm : m ≤ 32*T)
    (hh : |h^2-(1-2*e)^2/3| ≤ (Real.sqrt (8/3)+63*(1-2*e))*Real.sqrt T+45*T) :
    m+(h-targetH e)^2 ≤ stabK E*T := by
  let R := Real.sqrt 8 / (1-2*E)
  let A := R+110
  let x := |h-targetH e|
  let y := h+targetH e
  have large : 0 < 1-2*E := by linarith
  have small : 1-2*e ∈ Set.Ioc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have sr : 0 < Real.sqrt 3 := by positivity
  have pr : 0 ≤ R := by unfold R; positivity
  have pa : 0 ≤ A := by unfold A; positivity
  have ht : 0 ≤ targetH e := div_nonneg small.1.le sr.le
  have hx : 0 ≤ x := abs_nonneg _
  have hy : targetH e ≤ y := le_add_of_nonneg_left hn
  have hxy : x ≤ y := by
    apply abs_le.mpr
    unfold y
    constructor <;> linarith
  have coeff : Real.sqrt (8/3)+63*(1-2*e) ≤ A*targetH e := by
    have hr : Real.sqrt 8 ≤ R*(1-2*e) := by
      calc
        _ = R*(1-2*E) := (div_mul_cancel₀ _ large.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) pr
    have ht' : 63*Real.sqrt 3 ≤ 110 := by
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
    rw [targetH,← mul_div_assoc,le_div_iff₀ sr,add_mul,Real.sqrt_div (by norm_num),
      div_mul_cancel₀ _ sr.ne']
    unfold A
    linarith only [hr,mul_le_mul_of_nonneg_right ht' small.1.le]
  have main : (x-A*Real.sqrt T)*y ≤ 45*T := by
    have z : x*y ≤ (Real.sqrt (8/3)+63*(1-2*e))*Real.sqrt T+45*T := by
      unfold x y
      rw [← abs_of_nonneg (add_nonneg hn ht),← abs_mul,
        show (h-targetH e)*(h+targetH e)=h^2-(targetH e)^2 by ring,targetH_sq]
      exact hh
    have hc := coeff.trans (mul_le_mul_of_nonneg_left hy pa)
    linarith only [z,mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg T)]
  have bound : x ≤ (A+7)*Real.sqrt T := by
    have pt := Real.sqrt_nonneg T
    rcases le_total x (A*Real.sqrt T) with h₁|h₁
    · linarith only [pt,h₁]
    have u := sub_nonneg.mpr h₁
    have v := (sub_le_self x (mul_nonneg pa pt)).trans hxy
    have aux : x-A*Real.sqrt T ≤ 7*Real.sqrt T := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,Real.sq_sqrt tn,pow_two]
      exact (mul_le_mul_of_nonneg_left v u).trans (main.trans (by linarith))
    linarith only [aux]
  have square := pow_le_pow_left₀ hx bound 2
  rw [mul_pow,Real.sq_sqrt tn,show x=|h-targetH e| from rfl,sq_abs] at square
  have c : 32+(A+7)^2 ≤ (R+128)^2 := by unfold A;linarith only [pr]
  change _ ≤ (R+128)^2*T
  linarith only [hm,square,mul_le_mul_of_nonneg_right c tn]

end
end Birrell.Decode
