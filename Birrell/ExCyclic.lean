module

public import Birrell.ExModes

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

open Triple
local notation "Sq" => M 4 4

def amplitude (x y : ℝ) :=
  Real.sqrt (1-x+Real.sqrt 3*y) - Real.sqrt (1+2*x) - Real.sqrt (1-x-Real.sqrt 3*y)
def cyclicLoss (x y : ℝ) := (max (amplitude x y) 0)^2/3

theorem mode_value {H R : Sq} (h : cyclic H) (hh : H.IsHermitian)
    (ht : ∀ i,H i i=1) (hr : Mode 3 R) {t : ℝ} (he : Hrot*R=(t:ℂ) • R) :
    let x := (H 0 1).re
    let y := (H 0 1).im
    R*H*R = (↑(1+2*x+Real.sqrt 3*y*t - 3*x*t*t:ℝ):ℂ) • R := by
  have a : R*W=R := by rw [W,Matrix.mul_sub,Matrix.mul_one,hr.miss,sub_zero]
  have b := congrArg Matrix.conjTranspose a
  simp only [W,conjTranspose_mul,conjTranspose_sub,conjTranspose_one,axis_star,hr.herm] at b
  have eq : W*R=R := b
  have r : R*H*R = R*((W*H*W)*R) := by
    rw [Matrix.mul_assoc _ W R,eq,← Matrix.mul_assoc R,
      ← Matrix.mul_assoc R,a]
  dsimp only
  rw [r,triple_formula h hh ht,Matrix.sub_mul,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.smul_mul,eq,he,Matrix.mul_assoc Hrot,he,Matrix.mul_smul,he]
  simp only [Matrix.mul_sub,Matrix.mul_add,Matrix.mul_smul,hr.square,smul_smul]
  push_cast
  module

theorem three_lengths {a b c u q v y : ℝ} (hu : 0 ≤ u) (hq : 0 ≤ q) (hv : 0 ≤ v)
    (hy : 0 ≤ y) (us : u^2=a/3) (qs : q^2=b/3) (vs : v^2=c/3)
    (h : u ≤ y+q+v) : (max (Real.sqrt a-Real.sqrt b-Real.sqrt c) 0)^2/3 ≤ y^2 := by
  have len {r x : ℝ} (n : 0 ≤ r) (e : r^2=x/3) : Real.sqrt 3*r=Real.sqrt x := by
    rw [← Real.sqrt_sq n,← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3)]
    congr 1;linarith
  rw [← len hu us,← len hq qs,← len hv vs]
  have s : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  have g := max_le (show Real.sqrt 3*u-Real.sqrt 3*q-Real.sqrt 3*v ≤ Real.sqrt 3*y
    by linarith [mul_le_mul_of_nonneg_left h s]) (mul_nonneg s hy)
  have w := pow_le_pow_left₀ (le_max_right _ _) g 2
  rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] at w
  linarith

open scoped Matrix.Norms.Frobenius in
theorem cyclic_lower {A : Sq} (ha : WeightedFour A) (h : cyclic (fullGram A))
    {D : Fin 4 → Sq} (hd : NullExclusion D) (hm : D 3=0) :
    cyclicLoss ((fullGram A) 0 1).re ((fullGram A) 0 1).im ≤ matchLoss (letters4 A) D := by
  let X := (2:ℂ) • A
  have hx : Xᴴ*X=fullGram A := by
    simp only [X,fullGram,conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    norm_num
  have hh : (fullGram A).IsHermitian := hx ▸ (posSemidef_conjTranspose_mul_self X).isHermitian
  have ht (i) : fullGram A i i=1 := by
    rw [fullGram,Matrix.smul_apply,diag_weighted.mp ha,smul_eq_mul];norm_num
  let x := (fullGram A 0 1).re
  let y := (fullGram A 0 1).im
  obtain ⟨U,Q,Z,hu,hq,hz,sum,eu,eq,ez⟩ := cyclic_modes
  have us : ‖flashes D (X*U)‖ ^2 = (1-x+Real.sqrt 3*y)/3 := by
    apply hu.len hd hm X
    rw [hx,mode_value h hh ht hu (t:=1) (by simpa using eu)]
    dsimp [x,y];ring_nf
  have qs : ‖flashes D (X*Q)‖ ^2 = (1+2*x)/3 := by
    apply hq.len hd hm X
    rw [hx,mode_value h hh ht hq (t:=0) (by simpa using eq)]
    simp [x]
  have zs : ‖flashes D (X*Z)‖ ^2 = (1-x-Real.sqrt 3*y)/3 := by
    apply hz.len hd hm X
    rw [hx,mode_value h hh ht hz (t:= -1) (by simpa using ez)]
    dsimp [x,y];ring_nf
  rw [← flashes_loss hd]
  refine three_lengths (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    us qs zs ?_
  have z : flashes D (X*U) + flashes D (X*Q) + flashes D (X*Z) = flashes D X := by
    rw [← flashes_add,← flashes_add,← Matrix.mul_add,← Matrix.mul_add,sum,W,flashes_skip _ _ hm]
  have j := norm_sub_le (flashes D X) (flashes D (X*Z))
  rw [← z,add_sub_cancel_right] at j
  rw [z] at j
  have v := norm_sub_le (flashes D (X*U)+flashes D (X*Q)) (flashes D (X*Q))
  rw [add_sub_cancel_right] at v
  change ‖flashes D (X*U)‖ ≤ ‖flashes D X‖ + ‖flashes D (X*Q)‖ + ‖flashes D (X*Z)‖
  linarith

end
end Birrell.Decode
