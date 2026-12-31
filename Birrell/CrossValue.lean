module

public import Birrell.CrossConcave
public import Birrell.CrossWitness

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Cross
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section


variable {B V U B' V' U' a b : ℝ} {W W' : M 4 4}

def value (B V U : ℝ) := score3 (point B V U) - loss3 (3-B-V) B V/5

theorem value_mono (g : fullGram W = gram3 (point B V U))
    (lo : 0 ≤ U') (hi : U' ≤ U) : value B V U ≤ value B V U' :=
  sub_le_sub_right (binary_mono g lo hi) _

private theorem loss_left (A B V : ℝ) :
    Decode.loss3 A B V ^ 2 ≤ 3 * loss3 A B V := by
  rw [loss3,show 3*(max (|Real.sqrt A - Real.sqrt B| - Real.sqrt V) 0 ^ 2/3) =
    max (|Real.sqrt A - Real.sqrt B| - Real.sqrt V) 0 ^ 2 by ring]
  exact pow_le_pow_left₀ (le_max_right _ _)
    (max_le_max (sub_le_sub_right (le_abs_self _) _) le_rfl) 2

private theorem loss_mix {A D : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (pa : 0 ≤ A) (pb : 0 ≤ B) (pv : 0 ≤ V)
    (pd : 0 ≤ D) (pe : 0 ≤ B') (pf : 0 ≤ V') :
    loss3 (a*A+b*D) (a*B+b*B') (a*V+b*V') ≤ a*loss3 A B V+b*loss3 D B' V' := by
  rcases le_total (Real.sqrt (a*B+b*B')) (Real.sqrt (a*A+b*D)) with s|s
  · have l := (loss3_mix (A:=A) (D:=D) ha hb pb pv pe pf).trans
      (add_le_add (mul_le_mul_of_nonneg_left (loss_left A B V) ha)
        (mul_le_mul_of_nonneg_left (loss_left D B' V') hb))
    unfold Decode.loss3 at l
    rw [loss3,abs_of_nonneg (sub_nonneg.mpr s)]
    linarith only [l]
  · have l := (loss3_mix (A:=B) (D:=B') ha hb pa pv pd pf).trans
      (add_le_add (mul_le_mul_of_nonneg_left (loss_left B A V) ha)
        (mul_le_mul_of_nonneg_left (loss_left B' D V') hb))
    have sym (x y z : ℝ) : loss3 x y z = loss3 y x z := by unfold loss3;rw [abs_sub_comm]
    rw [sym B A V,sym B' D V'] at l
    unfold Decode.loss3 at l
    rw [loss3,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr s)]
    linarith only [l]

/-- Joint concavity before imposing the leakage constraint. -/
theorem value_mix (g : fullGram W = gram3 (point B V U))
    (f : fullGram W' = gram3 (point B' V' U'))
    (pa : 0 ≤ 3-B-V) (pb : 0 ≤ B) (pv : 0 ≤ V)
    (pd : 0 ≤ 3-B'-V') (pe : 0 ≤ B') (pf : 0 ≤ V')
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : a+b=1) :
    a*value B V U+b*value B' V' U' ≤ value (a*B+b*B') (a*V+b*V') (a*U+b*U') := by
  have z := binary_mix g f ha hb ht
  have e : a • point B V U+b • point B' V' U' =
      point (a*B+b*B') (a*V+b*V') (a*U+b*U') := by
    have n : Real.sqrt 3 ≠ 0 := by positivity
    ext <;> simp [point] <;> field_simp <;> linarith
  rw [e] at z
  have m := loss_mix ha hb pa pb pv pd pe pf
  rw [show a*(3-B-V)+b*(3-B'-V')=3-(a*B+b*B')-(a*V+b*V') by linarith] at m
  unfold value
  linarith only [m,z]

/-- Positivity and the unsquared root equation in the retained range.
The formulation does not require invertibility of the Gram. -/
theorem evaluation (g : fullGram W = gram3 (point B V U))
    (bl : 0.33 ≤ B) (br : B ≤ 2.4) (pv : 0 ≤ V) (va : V ≤ 3-B-V) (u : U^2 ≤ B) :
    let p := point B V U
    let T := biasP p ^ 2
    0 < T ∧ T = biasC p + Real.sqrt (4*biasA p + biasK p^2/T) ∧
    value B V U = 1/2+Real.sqrt T/4-(max (|Real.sqrt (3-B-V)-Real.sqrt B|-Real.sqrt V) 0)^2/15 := by
  obtain ⟨hp,hc⟩ := cyclic_branch g
  have cp : 0 < biasC (point B V U) := by
    rw [(coefficients _ _ _).1,coeffC]
    nlinarith only [u,mul_nonneg pv (show 0 ≤ 3-B-V by linarith),
      mul_pos (show 0 < 3-B by linarith) (show 0 < B+1 by linarith)]
  have pos := cp.trans_le hc
  refine ⟨pos,cyclic_root g (lt_of_le_of_ne hp (by intro h; rw [← h] at pos;norm_num at pos)),?_⟩
  rw [Real.sqrt_sq hp]
  unfold value biasP score3 gram3 loss3
  ring

end
end Birrell.Decode.Cross
