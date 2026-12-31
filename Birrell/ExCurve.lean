module

public import Birrell.ExCoord

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

open Tilt

theorem Central.reverse {t k : ℝ} {f : ℝ → ℂ} (a : Central t k f) :
    Central t k (fun r => f (-r)) := by
  constructor
  · simpa only [neg_zero] using a.centre
  · simpa only [neg_zero] using a.minus
  · simpa only [neg_neg,neg_zero] using a.plus
  · rw [neg_neg,neg_zero,add_comm]; exact a.second

theorem family_entry {e t : ℝ} (lo : 0 ≤ e) (hi : e ≤ 1/2)
    (ht : 0 ≤ t) (hu : t ≤ 1/8) (i j : Fin 4) :
    Central t 16 (fun r => family e r i j) := by
  have ha := diag_weighted.mpr (params (t:=0) lo hi (by norm_num) (by norm_num)).gram
  have hn : ‖family e 0 i j‖ ≤ 1 := by
    have s : Complex.normSq (family e 0 i j) ≤ 1/4 :=
      (Finset.single_le_sum (f:=fun a => Complex.normSq (family e 0 a j))
        (fun k _ => Complex.normSq_nonneg _) (Finset.mem_univ i)).trans (ha j).le
    rw [Complex.normSq_eq_norm_sq] at s
    nlinarith
  have fixed (h : ∀ r, family e r i j=family e 0 i j) :
      Central t 16 (fun r => family e r i j) := by
    rw [show (fun r => family e r i j) = (fun _ : ℝ => family e 0 i j) from funext h]
    exact Central.const ht (hn.trans (by norm_num))
  have up (c : ℂ) (h : ∀ r, family e r i j=c*↑(Real.sqrt (1-e+r))) :
      Central t 16 (fun r => family e r i j) := by
    rw [funext h]
    rw [h,add_zero] at hn
    exact Central.root (by linarith) ht hu c hn
  have down (c : ℂ) (h : ∀ r, family e r i j=c*↑(Real.sqrt (2*(1-e)-r))) :
      Central t 16 (fun r => family e r i j) := by
    rw [funext h]
    rw [h,sub_zero] at hn
    have a := Central.root (x:=2*(1-e)) (by linarith) ht hu c hn
    simpa only [sub_eq_add_neg] using a.reverse
  rcases tilt_coord e i j with h | ⟨c,h⟩ | ⟨c,h⟩
  · exact fixed h
  · exact down c h
  · exact up c h

def second (t k : ℝ) (f : ℝ → ℂ) := ‖f t+f (-t)-2*f 0‖ ≤ k*t^2

theorem second.combine {t b c : ℝ} {f g : ℝ → ℂ} (a : second t b f) (d : second t c g) :
    second t (b+c) (fun x => f x+g x) ∧ second t (b+c) (fun x => f x-g x) := by
  unfold second at *
  constructor
  · rw [show f t + g t+(f (-t)+g (-t))-2*(f 0 + g 0) =
       (f t+f (-t)-2*f 0)+(g t+g (-t)-2*g 0) by ring,add_mul]
    exact (norm_add_le _ _).trans (add_le_add a d)
  · rw [show f t - g t+(f (-t)-g (-t))-2*(f 0 - g 0) =
       (f t+f (-t)-2*f 0)-(g t+g (-t)-2*g 0) by ring,add_mul]
    exact (norm_sub_le _ _).trans (add_le_add a d)

theorem response_second {e t : ℝ} (lo : 0 ≤ e) (hi : e ≤ 1/2)
    (ht : 0 ≤ t) (hu : t ≤ 1/8) (O : Fin 3 → M 4 4) (ho : ∀ j, BinaryObservable (O j))
    (j : Fin 3) :
    let v := fun r => response (pureLetters (family e r)) O j
    |v t + v (-t)-2*v 0| ≤ 65536*t^2 := by
  let X := fun r => pureLetters (family e r)
  have w (a b) : second t 4096 (fun r => walsh (X r) j a b) := by
    have u (i) : second t 1024 (fun r => X r i a b) := by
      have v := (family_entry lo hi ht hu a i).product ht (by linarith)
        (family_entry lo hi ht hu b i).conj
      rw [show (4:ℝ)*16*16=1024 by norm_num] at v
      exact v.second
    rw [show (4096:ℝ)=(1024+1024)+(1024+1024) by norm_num]
    fin_cases j
    · exact (((u 0).combine (u 1)).1.combine ((u 2).combine (u 3)).1).2
    · exact (((u 0).combine (u 1)).2.combine ((u 2).combine (u 3)).2).1
    · exact (((u 0).combine (u 1)).2.combine ((u 2).combine (u 3)).2).2
  let Y := fun r => walsh (X r) j
  let Z := Y t + Y (-t) - (2:ℂ) • Y 0
  have eq : (O j * Z).trace.re = response (X t) O j + response (X (-t)) O j -
      2*response (X 0) O j := by
    simp [Z,Y,response,Matrix.mul_sub,Matrix.mul_add]
  change |response (X t) O j + response (X (-t)) O j - 2*response (X 0) O j| ≤ _
  rw [← eq]
  apply (Complex.abs_re_le_norm _).trans
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply]
  calc
    _ ≤ ∑ _i : Fin 4, ∑ _k : Fin 4, 4096*t^2 := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [norm_mul]
      have h := (Matrix.norm_apply_le_l2_opNorm (O j) i k).trans (ho j).2
      exact (mul_le_of_le_one_left (norm_nonneg _) h).trans (w k i)
    _ = _ := by simp;ring

end
end Birrell.Decode
