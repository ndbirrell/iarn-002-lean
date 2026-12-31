module

public import Birrell.ExCert
public import Birrell.ExThreshold

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

theorem C_le {e : ℝ} (lo : 0 ≤ e) (hi : e ≤ 1/2) : C e ≤ 1 := by
  have h := C_sq lo hi
  unfold S at h
  nlinarith [sq_nonneg (1-2*e)]

/-- Control a single overlap by the square root of the supporting deficit.
Constants here are deliberately loose. -/
theorem recover_lower {e : ℝ} (lo : 0 ≤ e) (hi : e ≤ 1/2)
    {z : Data} (hz : z ∈ feasible) (i l : Fin 4) (il : i≠l) :
    (1-2*e)^2/3 ≤ overlap z.1 i l + 72*Real.sqrt (defect e z) := by
  let A := z.1
  let v := response (pureLetters A) z.2.1
  let c := projectorCost J (A*Aᴴ)
  have ha : WeightedFour A := hz.1
  obtain ⟨q,a,b,V,ho,he⟩ := gram_spectrum ha
  obtain ⟨T,ht,f,g⟩ := transport ho.nn he
  have hc : q ≤ c := (plane_bound ho ht J_proj J_rank.le f).1
  have bv (j) : v j ≤ bias A j := by
    have t := cmp_bound (hz.2.1 j) (T:=(1:M 4 4)) (by simp) A j
    rw [Matrix.one_mul] at t
    exact (le_abs_self _).trans t
  let u := fun j => (C e-bias A j)^2 + 2*C e*(bias A j - v j)
  have nn (j) (_ : j ∈ Finset.univ) : 0 ≤ u j :=
    add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) (C_pos lo hi).le)
      (sub_nonneg.mpr (bv j)))
  have d : defect e z = gap A q + (∑ j,u j) + 8*(q-e)^2 + 8*(1-2*e)*(c-q) := by
    change slack e c (1/2+(∑ j,v j)/6) = _
    rw [as_margin lo hi]
    simp only [margin,gap,u,S,Fin.sum_univ_three]
    ring
  have p := mul_nonneg (show 0 ≤ 8*(1-2*e) by linarith) (sub_nonneg.mpr hc)
  obtain ⟨h,_,r⟩ := gram_bound ha ho he
  have gn : 0 ≤ gap A q := le_trans (by positivity) h
  let t := Real.sqrt (defect e z)
  have ts : t^2 = defect e z := Real.sq_sqrt (by
    rw [d];linarith [sq_nonneg (q-e),Finset.sum_nonneg nn])
  have tn : 0 ≤ t := Real.sqrt_nonneg _
  have m : Real.sqrt (a^2+b^2) ≤ 6*t := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by linarith [Finset.sum_nonneg nn,sq_nonneg (q-e),sq_nonneg t,
      show (6*t)^2=36*t^2 by ring]⟩
  have qe : q-e ≤ t := by nlinarith [Finset.sum_nonneg nn,sq_nonneg (q-e)]
  have dq : 4*(1-q)*q ≤ 4*(1-e)*e+4*t := by
    nlinarith [mul_le_mul_of_nonneg_left qe (show 0 ≤ 1-2*e by linarith),sq_nonneg (q-e)]
  obtain ⟨j,s⟩ := pair_index i l il
  have uj : u j ≤ (∑ k,u k) := Finset.single_le_sum nn (Finset.mem_univ _)
  have bj : C e-bias A j ≤ t := by
    have b0 : (C e-bias A j)^2 ≤ u j := le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg (by norm_num) (C_pos lo hi).le) (sub_nonneg.mpr (bv j)))
    nlinarith [sq_nonneg (q-e)]
  have cb : (C e)^2 ≤ (bias A j)^2 + 2*t := by
    nlinarith [mul_le_mul_of_nonneg_left bj (C_pos lo hi).le,
      mul_le_mul_of_nonneg_right (C_le lo hi) tn,sq_nonneg (C e-bias A j)]
  have err := (neg_le_abs _).trans (r j i l il s)
  have rr : 11*(1-2*q)*Real.sqrt (a^2+b^2) ≤ 66*t := by
    nlinarith [mul_nonneg ho.q0 (Real.sqrt_nonneg (a^2+b^2))]
  have cs := C_sq lo hi
  unfold S at cs
  change _ ≤ overlap A i l + 72*t
  linarith

end
end Birrell.Decode
