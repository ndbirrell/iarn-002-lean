module

public import Birrell.StabPair

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

/-- Above unit deficit use the spectral bound on the splittings.
This avoids dividing by any target overlap, including at e = 1/2. -/
private theorem split_error {m Δ : ℝ} (hm : 0 ≤ m) (one : m ≤ 1)
    (le : m/32 ≤ Δ) (ub : Δ ≤ 3) :
    11*Real.sqrt m + Δ ≤ 127/2*Real.sqrt Δ := by
  have hd : 0 ≤ Δ := by linarith
  have hd' := Real.sqrt_nonneg Δ
  have eq := Real.sq_sqrt hd
  by_cases h : Δ ≤ 1
  · have b : Δ ≤ Real.sqrt Δ := by nlinarith [sq_nonneg (Δ-Real.sqrt Δ)]
    have r : 11*Real.sqrt m ≤ 125/2*Real.sqrt Δ := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,mul_pow,Real.sq_sqrt hm,eq]
      linarith
    linarith
  · nlinarith [Real.sqrt_le_one.mpr one]

private theorem three_error_terms (x y w : ℝ) :
    (127/2*x + 3*y + 4*w)^2 ≤ 4096*(x^2 + y^2 + 8*w^2) := by
  nlinarith only [sq_nonneg (127/2*y - 3*x),sq_nonneg (127/2*w - x/2),
    sq_nonneg (3*w-y/2),sq_nonneg x,sq_nonneg y,sq_nonneg w]

/-- Pointwise squared-overlap stability with a constant independent of the budget. -/
theorem stability_squared_pair {e q a b : ℝ} {X : M 4 4} {V : unitary (M 4 4)}
    (lo : 0 ≤ e) (hi : e ≤ 1/2) (hx : WeightedFour X) (ho : Ordered q a b)
    (he : Xᴴ*X = spectralMat V (spec q a b))
    (v : Fin 3 → ℝ) (hv : ∀ j, |v j| ≤ bias X j) (i l : Fin 4) (il : i ≠ l) :
    a^2+b^2+(overlap X i l - (1-2*e)^2/3)^2 ≤ 4128*margin e (fun _ => C e) v q := by
  obtain ⟨j,s⟩ := pair_index i l il
  let Δ := S q - ∑ k, (v k)^2
  let m := a^2+b^2
  obtain ⟨le,bd,dt,_⟩ := stability_control lo hi hx ho he v hv
  have d : 0 ≤ Δ := le_trans (by positivity) le
  have p : (v j)^2 ≤ ∑ k, (v k)^2 :=
    Finset.single_le_sum (fun k _ => sq_nonneg (v k)) (Finset.mem_univ j)
  have t : S q ≤ 3 := by unfold S;nlinarith [sq_nonneg (1-2*q)]
  have vt : (v j)^2 ≤ 3 := by unfold Δ at d;linarith
  have du : Δ ≤ 3 := by unfold Δ;linarith [sq_nonneg (v j)]
  have mn : 0 ≤ m := by unfold m;positivity
  have mu : m ≤ 1 := by
    unfold m
    nlinarith [ho.ab,ho.q0,ho.a0,ho.b0,mul_nonneg ho.a0 ho.b0]
  have z : |(v j)^2-(C e)^2| ≤ 3*|v j-C e| := by
    have c : (C e)^2 ≤ 1 := by rw [C_sq lo hi,S];nlinarith [sq_nonneg (1-2*e)]
    rw [sq_sub_sq,abs_mul]
    have va : |v j| ≤ 2 := le_of_sq_le_sq (by rw [sq_abs];linarith) (by norm_num)
    have ca : |C e| ≤ 1 := le_of_sq_le_sq (by rw [sq_abs];linarith) (by norm_num)
    exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _)
  have w : |4*(1-e)*e - 4*(1-q)*q| ≤ 4*|q-e| := by
    rw [show 4*(1-e)*e-4*(1-q)*q=(4*(e+q-1))*(q-e) by ring,abs_mul]
    exact mul_le_mul_of_nonneg_right
      (abs_le.mpr (by constructor <;> linarith [ho.q0,ho.qh])) (abs_nonneg _)
  have bnd : |overlap X i l - (1-2*e)^2/3| ≤
      127/2*Real.sqrt Δ + 3*|v j-C e| + 4*|q-e| := by
    have r := (gram_bound hx ho he).2.2 j i l il s
    have sc := C_sq lo hi
    unfold S at sc
    have u := split_error mn mu le du
    have f : 0 ≤ (bias X j)^2-(v j)^2 :=
      sub_nonneg.mpr (sq_le_sq.mpr ((hv j).trans (le_abs_self _)))
    have vq := mul_nonneg ho.q0 (Real.sqrt_nonneg m)
    simp only [m,Δ] at u vq ⊢
    rw [abs_le] at r z w ⊢
    constructor <;> linarith only [r,z,w,sc,u,f,vq,bd j]
  have c := (pow_le_pow_left₀ (abs_nonneg _) bnd 2).trans
    (three_error_terms (Real.sqrt Δ) |v j-C e| |q-e|)
  rw [sq_abs,Real.sq_sqrt d,sq_abs,sq_abs] at c
  have zsum : (v j-C e)^2 ≤ ∑ k, (v k-C e)^2 :=
    Finset.single_le_sum (fun k _ => sq_nonneg (v k-C e)) (Finset.mem_univ j)
  rw [stability_split lo hi] at dt ⊢
  unfold Δ at c
  linarith only [le,c,zsum,dt]

end
end Birrell.Decode
