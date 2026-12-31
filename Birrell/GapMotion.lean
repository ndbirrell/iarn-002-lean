module

public import Birrell.ExUniform

/-! The change in the prior-weighted preparation matrix is confined to two
Fourier modes. Its Frobenius norm and the norm of its central difference
can be bounded on the entire tilt interval, including the endpoints. -/

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
noncomputable section
namespace Tilt

/-- The two changing amplitudes, with the same phases and prior as in `family`. -/
def motion (a b : ℝ) : M 4 4 := X v3 s3 0 a b 0 0

theorem motion_sq (a b : ℝ) : sqF (motion a b) = (a^2+b^2)/4 := by
  have h : ((motion a b)ᴴ * motion a b).trace = (((a^2+b^2)/4 : ℝ) : ℂ) := by
    norm_num [motion,X,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_succ,
      Complex.star_def,map_ofNat,wave.sv,wave.ss]
    ring_nf
    norm_num [wave.vv,wave.sq]
    ring
  rw [sqF,hs,h,Complex.ofReal_re]

theorem motion_add (a b c d : ℝ) :
    motion a b + motion c d = motion (a+c) (b+d) := by
  ext i j : 2
  fin_cases i <;> fin_cases j <;> simp [motion,X] <;> ring

theorem family_diff (e t : ℝ) :
    family e t - family e 0 =
      motion (Real.sqrt (2*(1-e)-t) - Real.sqrt (2*(1-e)))
             (Real.sqrt (1-e+t) - Real.sqrt (1-e)) := by
  ext i j : 2
  fin_cases i <;> fin_cases j <;> simp [motion,family,X] <;> ring

/-- Rationalization at the centre of the interval bounds either increment. -/
theorem root_step {x r t : ℝ} (hx : 9/10 ≤ x) (hr : |r| ≤ t) (hu : t ≤ 1/2) :
    |Real.sqrt (x+r) - Real.sqrt x| ≤ 2*t/3 := by
  have a : 9/10 ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith)
  have b : 3/5 ≤ Real.sqrt (x+r) :=
    Real.le_sqrt_of_sq_le (by linarith [(abs_le.mp hr).1])
  have eq : |Real.sqrt (x+r) - Real.sqrt x| * (Real.sqrt (x+r) + Real.sqrt x) = |r| := by
    rw [← abs_of_nonneg (show 0 ≤ Real.sqrt (x+r) + Real.sqrt x by linarith),
        ← abs_mul,mul_comm,← sq_sub_sq,Real.sq_sqrt (by linarith [(abs_le.mp hr).1]),
        Real.sq_sqrt (by linarith),add_sub_cancel_left]
  linarith only [hr,eq,mul_le_mul_of_nonneg_left
    (show 3/2 ≤ Real.sqrt (x+r) + Real.sqrt x by linarith)
    (abs_nonneg (Real.sqrt (x+r) - Real.sqrt x))]

/-- The second difference is controlled by the sum of squares of the
first differences, by expanding the two radicands about the centre. -/
theorem root_pair {x t : ℝ} (hx : 9/10 ≤ x) (ht : 0 ≤ t) (hu : t ≤ 1/2) :
    let u := Real.sqrt (x+t) - Real.sqrt x
    let v := Real.sqrt (x+ -t) - Real.sqrt x
    u^2 ≤ t^2 ∧ v^2 ≤ t^2 ∧ (u+v)^2 ≤ (t^2/2)^2 := by
  let u := Real.sqrt (x+t) - Real.sqrt x
  let v := Real.sqrt (x+ -t) - Real.sqrt x
  have l : u^2 ≤ (2*t/3)^2 :=
    sq_le_sq.mpr ((root_step hx (abs_of_nonneg ht).le hu).trans (le_abs_self _))
  have r : v^2 ≤ (2*t/3)^2 :=
    sq_le_sq.mpr ((root_step hx (show |-t| ≤ t by rw [abs_neg,abs_of_nonneg ht]) hu).trans
      (le_abs_self _))
  have a : 9/10 ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith)
  have id : 2*Real.sqrt x*(u+v) + u^2 + v^2 = 0 := by
    unfold u v
    linarith only [Real.sq_sqrt (show 0 ≤ x+t by linarith),
      Real.sq_sqrt (show 0 ≤ x+ -t by linarith), Real.sq_sqrt (show 0 ≤ x by linarith)]
  have n : u+v ≤ 0 := by
    by_contra! p
    linarith only [id,sq_nonneg u,sq_nonneg v,
      mul_pos (show 0 < 2*Real.sqrt x by linarith) p]
  have m : -(t^2/2) ≤ u+v := by
    linarith only [l,r,id,sq_nonneg t,mul_le_mul_of_nonpos_right a n]
  exact ⟨by linarith only [l,sq_nonneg t],by linarith only [r,sq_nonneg t],
    sq_le_sq.mpr (by rw [abs_of_nonpos n,abs_of_nonneg (by positivity)]; linarith)⟩

/-- Frobenius bounds for the two first differences and their sum.
All matrices here include the factor 1/2 for the prior. -/
theorem family_motion {e t : ℝ} (lt : e < critical) (ht : 0 ≤ t) (hu : t ≤ 1/2) :
    let U := family e t - family e 0
    let V := family e (-t) - family e 0
    sqF U ≤ t^2/2 ∧ sqF V ≤ t^2/2 ∧ sqF (U+V) ≤ (t^2/2)^2 := by
  have he : 9/10 ≤ 1-e := by
    have z : 8/5 ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
    unfold critical at lt
    linarith
  obtain ⟨a,b,c⟩ := root_pair (show 9/10 ≤ 2*(1-e) by linarith) ht hu
  obtain ⟨d,f,g⟩ := root_pair he ht hu
  dsimp only
  rw [family_diff,family_diff,motion_add,motion_sq,motion_sq,motion_sq,
    sub_neg_eq_add,sub_eq_add_neg (2*(1-e)) t]
  constructor
  · linarith only [b,d]
  constructor
  · linarith only [a,f]
  · linarith only [c,g,sq_nonneg (t^2/2)]

end Tilt
end
end Birrell.Decode
