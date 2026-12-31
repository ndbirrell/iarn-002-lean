module

public import Birrell.CurvChart

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

open Filter Topology
local notation "Mat" => M 4 4

/-- Length of the two real components after weighting. -/
def mixLen (a b x y : ℝ) := Real.sqrt (a*x^2+b*y^2)

theorem mix_triangle {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x y u v : ℝ) :
    mixLen a b (x+u) (y+v) ≤ mixLen a b x y + mixLen a b u v := by
  have q (r s) : mixLen a b r s ^2 = a*r^2+b*s^2 := Real.sq_sqrt (by positivity)
  have nn (r s) : 0 ≤ mixLen a b r s := Real.sqrt_nonneg _
  have cs : a*x*u+b*y*v ≤ mixLen a b x y * mixLen a b u v := by
    apply le_of_sq_le_sq _ (mul_nonneg (nn _ _) (nn _ _))
    rw [mul_pow,q,q]
    nlinarith only [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x*v-y*u))]
  apply le_of_sq_le_sq _ (add_nonneg (nn _ _) (nn _ _))
  rw [q,add_sq (mixLen a b x y),q,q]
  nlinarith only [cs]

def loss3 (A B C : ℝ) :=
  max (Real.sqrt A - Real.sqrt B - Real.sqrt C) 0

theorem loss3_mix {a b A B C D E F : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hE : 0 ≤ E) (hF : 0 ≤ F) :
    (loss3 (a*A+b*D) (a*B+b*E) (a*C+b*F))^2 ≤
      a*(loss3 A B C)^2+b*(loss3 D E F)^2 := by
  have aux (r s t : ℝ) :
      r ≤ (loss3 r s t + Real.sqrt t + Real.sqrt s)^2 := by
    have l := le_max_left (Real.sqrt r-Real.sqrt s-Real.sqrt t) (0:ℝ)
    apply le_trans (b := (Real.sqrt r)^2)
    · rcases le_total r 0 with hr|hr
      · exact hr.trans (sq_nonneg _)
      · exact (Real.sq_sqrt hr).ge
    apply pow_le_pow_left₀ (Real.sqrt_nonneg _) _ 2
    unfold loss3
    linarith
  let x := loss3 A B C
  let y := loss3 D E F
  have step : Real.sqrt (a*A+b*D) ≤ mixLen a b x y + Real.sqrt (a*C+b*F) + Real.sqrt (a*B+b*E) := by
    apply le_trans (Real.sqrt_le_sqrt (add_le_add
      (mul_le_mul_of_nonneg_left (aux A B C) ha) (mul_le_mul_of_nonneg_left (aux D E F) hb)))
    have z := (mix_triangle ha hb (x+Real.sqrt C) (y+Real.sqrt F) (Real.sqrt B) (Real.sqrt E)).trans
      (add_le_add_left (mix_triangle ha hb x y (Real.sqrt C) (Real.sqrt F)) _)
    simpa only [mixLen,Real.sq_sqrt hB,Real.sq_sqrt hC,Real.sq_sqrt hE,Real.sq_sqrt hF] using z
  have l : loss3 (a*A+b*D) (a*B+b*E) (a*C+b*F) ≤ mixLen a b x y :=
    max_le (by linarith) (Real.sqrt_nonneg _)
  exact (pow_le_pow_left₀ (le_max_right _ 0) l 2).trans_eq (Real.sq_sqrt (by positivity))

abbrev Triple := ℝ × ℝ × ℝ

def validModes (p : Triple) := 0 ≤ 1+2*p.1 ∧ 0 ≤ 1-p.1-Real.sqrt 3*p.2.1

theorem cyclic_mix {p q : Triple} (hp : validModes p) (hq : validModes q)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    cyclicLoss (a*p.1+b*q.1) (a*p.2.1+b*q.2.1) ≤
    a*cyclicLoss p.1 p.2.1 + b*cyclicLoss q.1 q.2.1 := by
  have l := loss3_mix (A:=1-p.1+Real.sqrt 3*p.2.1) (D:=1-q.1+Real.sqrt 3*q.2.1)
    ha hb hp.1 hp.2 hq.1 hq.2
  rw [show a*(1-p.1+Real.sqrt 3*p.2.1)+b*(1-q.1+Real.sqrt 3*q.2.1) =
      1-(a*p.1+b*q.1)+Real.sqrt 3*(a*p.2.1+b*q.2.1) by linarith,
    show a*(1+2*p.1)+b*(1+2*q.1)=1+2*(a*p.1+b*q.1) by linarith,
    show a*(1-p.1-Real.sqrt 3*p.2.1)+b*(1-q.1-Real.sqrt 3*q.2.1)=
      1-(a*p.1+b*q.1)-Real.sqrt 3*(a*p.2.1+b*q.2.1) by linarith] at l
  unfold loss3 at l
  unfold cyclicLoss amplitude
  linarith only [l]

end
end Birrell.Decode
