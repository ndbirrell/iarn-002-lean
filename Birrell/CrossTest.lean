module

public import Birrell.CrossLink

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Cross
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section


variable {B V U t : ℝ}

def coeffC (B V z : ℝ) := 2-((B-1)/2)^2-(3-B-2*V)^2/12-z
def coeffK (B V z : ℝ) :=
  2*(((B-1)/2)^2+(3-B-2*V)^2/12-z) +
    (B-1)*(z-((B-1)/2)^2+3*((3-B-2*V)^2/12))
def coeffA (B V z : ℝ) := (3-B-V)*V*(B-3*z)

theorem coefficients (B V U : ℝ) :
    let p := point B V U
    let z := U^2/3
    biasC p = coeffC B V z ∧ biasK p = coeffK B V z ∧ biasA p = coeffA B V z := by
  have d : Real.sqrt 3 ^2=3 := Real.sq_sqrt (by norm_num)
  simp only [biasC,biasK,biasA,point,div_pow,mul_pow,d,coeffC,coeffK,coeffA]
  exact ⟨by ring,by ring,by ring⟩

def Test (B V U t : ℝ) : Prop :=
  let p := point B V U
  0 < t ∧ biasC p < t ∧ t*((t-biasC p)^2-4*biasA p) < biasK p ^ 2

/-- A lower bracket for the positive branch is checked using only outward
bounds on the three coefficients. Both examples have negative k. -/
theorem check_test {cl al kl : ℝ} (ht : 0 < t)
    (hc : cl ≤ coeffC B V (U^2/3)) (ct : coeffC B V (U^2/3) < t)
    (ha : al ≤ coeffA B V (U^2/3))
    (hk : coeffK B V (U^2/3) ≤ kl) (kn : kl ≤ 0)
    (test : t*((t-cl)^2-4*al) < kl^2) : Test B V U t := by
  obtain ⟨ec,ek,ea⟩ := coefficients B V U
  unfold Test
  dsimp only
  rw [ec,ek,ea]
  refine ⟨ht,ct,lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (sub_le_sub (pow_le_pow_left₀ (sub_nonneg.mpr ct.le) (sub_le_sub_left hc t) 2)
      (mul_le_mul_of_nonneg_left ha (by norm_num))) ht.le)
    (test.trans_le ?_)⟩
  nlinarith only [mul_nonneg (sub_nonneg.mpr hk) (show 0 ≤ -kl - coeffK B V (U^2/3) by linarith)]

theorem root_lower {T c k a : ℝ} (h : T*((T-c)^2-4*a) = k^2)
    (hb : c ≤ T) (ht : 0 < t) (f : t*((t-c)^2-4*a) < k^2)
    (cp : 0 < c) : t < T := by
  by_contra! e
  have ha : 0 ≤ (T-c)^2-4*a := nonneg_of_mul_nonneg_right
    (by rw [h];exact sq_nonneg k) (cp.trans_le hb)
  have q := pow_le_pow_left₀ (sub_nonneg.mpr hb) (sub_le_sub_right e c) 2
  rw [← h] at f
  exact f.not_ge (mul_le_mul e (sub_le_sub_right q _) ha ht.le)

end
end Birrell.Decode.Cross
