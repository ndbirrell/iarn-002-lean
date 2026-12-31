module

public import Birrell.ExFrames
public import Birrell.ExModel

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

/-- On each refined draw the stability error T is the affine margin
evaluated at the minimal plane cost q. -/
theorem stability_split {e q : ℝ} (lo : 0 ≤ e) (hi : e ≤ 1/2) (v : Fin 3 → ℝ) :
    margin e (fun _ => C e) v q = (S q - ∑ j, (v j)^2) +
      (∑ j, (v j-C e)^2) + 8*(q-e)^2 := by
  have h := C_sq lo hi
  simp only [margin,Fin.sum_univ_three,S] at h ⊢
  linarith only [h]

theorem stability_control {e q a b : ℝ} {X : M 4 4} {V : unitary (M 4 4)}
    (lo : 0 ≤ e) (hi : e ≤ 1/2) (hx : WeightedFour X) (ho : Ordered q a b)
    (he : Xᴴ*X = spectralMat V (spec q a b))
    (v : Fin 3 → ℝ) (hv : ∀ j, |v j| ≤ bias X j) :
    let T := margin e (fun _ => C e) v q
    let Δ := S q - ∑ j, (v j)^2
    (a^2+b^2)/32 ≤ Δ ∧ (∀ j, (bias X j)^2-(v j)^2 ≤ Δ) ∧ Δ ≤ T ∧ 0 ≤ T := by
  let r := fun j => (bias X j)^2-(v j)^2
  have nn (j) (_ : j ∈ Finset.univ) : 0 ≤ r j :=
    sub_nonneg.mpr (sq_le_sq.mpr ((hv j).trans (le_abs_self _)))
  have eq : S q - (∑ j, (v j)^2) = gap X q + ∑ j, r j := by
    simp only [gap,r,Finset.sum_sub_distrib];ring
  have g := (gram_bound hx ho he).1
  have gn : 0 ≤ gap X q := le_trans (by positivity) g
  have gt := le_add_of_nonneg_right (a:=gap X q) (Finset.sum_nonneg nn)
  have u := g.trans (gt.trans_eq eq.symm)
  have s : 0 ≤ ∑ j, (v j-C e)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have l : S q - (∑ j, (v j)^2) ≤ margin e (fun _ => C e) v q := by
    rw [stability_split lo hi]
    linarith [sq_nonneg (q-e)]
  refine ⟨u,fun j => ?_,l,(gn.trans (gt.trans_eq eq.symm)).trans l⟩
  exact (Finset.single_le_sum nn (Finset.mem_univ j)).trans
    ((le_add_of_nonneg_left gn).trans_eq eq.symm)

private theorem centered_square (z : Fin 3 → ℝ) (j : Fin 3) :
    (z j - (∑ k, z k)/3)^2 ≤ 2/3*(∑ k, z k^2) := by
  simp only [Fin.sum_univ_three]
  fin_cases j <;> simp only [Fin.reduceFinMk,Fin.zero_eta] <;>
    nlinarith only [sq_nonneg (z 0-z 1),sq_nonneg (z 1-z 2),
      sq_nonneg (z 0-z 2),sq_nonneg (z 0+z 1+z 2)]

private theorem centered_linear {e T : ℝ} (lo : 0 ≤ e) (hi : e ≤ 1/2)
    (z : Fin 3 → ℝ) (j : Fin 3) (hz : (∑ k, z k^2) ≤ T) :
    |2*C e*(z j-(∑ k,z k)/3)| ≤ Real.sqrt (8/3)*Real.sqrt T := by
  have u : C e ^ 2 ≤ 1 := by
    rw [C_sq lo hi,S]; nlinarith [sq_nonneg (1-2*e)]
  have ht : 0 ≤ T := (Finset.sum_nonneg (s:=Finset.univ) fun k _ => sq_nonneg (z k)).trans hz
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt ht]
  have b := mul_le_mul_of_nonneg_right u (sq_nonneg (z j-(∑ k,z k)/3))
  linarith only [b,centered_square z j,hz]

private theorem centered_identity {e q : ℝ} (lo : 0 ≤ e) (hi : e ≤ 1/2)
    (v : Fin 3 → ℝ) (j : Fin 3) :
    let z := fun k => v k - C e
    (v j)^2 - 4*(1-q)*q - (1-2*e)^2/3 =
      2*C e*(z j-(∑ k,z k)/3) + (z j^2-((∑ k,z k^2)+(S q-∑ k,(v k)^2))/3) +
        ((1-2*q)^2-(1-2*e)^2)/3 := by
  have u := C_sq lo hi
  dsimp only
  simp only [S,Fin.sum_univ_three] at u ⊢
  linarith only [u]

/-- Joint contribution of the spectral and leakage perturbations.
The mixed term keeps the factor D = 1-2e in front of √T. -/
private theorem split_perturbation {d D m T : ℝ}
    (hd : 0 ≤ d) (hD : 0 ≤ D) (hm : 0 ≤ m) (ht : 0 ≤ T)
    (hs : m ≤ 32*T) (hc : (d-D)^2 ≤ T/2) :
    11*d*Real.sqrt m + |d^2-D^2|/3 ≤ 63*D*Real.sqrt T + (44+1/6)*T := by
  let s := Real.sqrt T
  let r := Real.sqrt 2
  have sn : 0 ≤ s := Real.sqrt_nonneg _
  have rn : 0 ≤ r := Real.sqrt_nonneg _
  have ss : s^2 = T := Real.sq_sqrt ht
  have rr : r^2 = 2 := Real.sq_sqrt (by norm_num)
  have rs : (r*s)^2 = 2*T := by rw [mul_pow,rr,ss]
  have z : |d-D| ≤ r*s/2 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,div_pow,rs]
    linarith
  have v : d ≤ D+r*s/2 := by linarith [(abs_le.mp z).2]
  have h : Real.sqrt m ≤ 4*(r*s) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt hm,mul_pow,rs]
    linarith
  have m1 : 11*d*Real.sqrt m ≤ 44*r*(D*s)+44*T := by
    apply (mul_le_mul (mul_le_mul_of_nonneg_left v (show (0:ℝ) ≤ 11 by norm_num)) h
      (Real.sqrt_nonneg _) (by positivity)).trans
    exact le_of_eq (by linear_combination 22*rs)
  have m2 : |d^2-D^2| ≤ r*(D*s)+T/2 := by
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg hd hD)]
    have b := mul_le_mul (add_le_add_left v D) z (abs_nonneg _) (by positivity)
    nlinarith only [b,rs]
  have g : (44+1/3)*r ≤ 63 := by nlinarith [rr]
  change _ ≤ 63*D*s + _
  linarith only [m1,m2,mul_le_mul_of_nonneg_right g (mul_nonneg hD sn)]

/-- Paper 1, Eq. (stabsq). Centering the three signed responses saves
a factor in the leading term that will survive the endpoint limit. -/
theorem stability_pair {e q a b : ℝ} {X : M 4 4} {V : unitary (M 4 4)}
    (lo : 0 ≤ e) (hi : e ≤ 1/2) (hx : WeightedFour X) (ho : Ordered q a b)
    (he : Xᴴ*X = spectralMat V (spec q a b))
    (v : Fin 3 → ℝ) (hv : ∀ j, |v j| ≤ bias X j)
    (i l : Fin 4) (il : i ≠ l) :
    let T := margin e (fun _ => C e) v q
    |overlap X i l - (1-2*e)^2/3| ≤ (Real.sqrt (8/3)+63*(1-2*e))*Real.sqrt T+45*T := by
  let T := margin e (fun _ => C e) v q
  let Δ := S q - ∑ j, (v j)^2
  let m := a^2+b^2
  let z := fun j => v j-C e
  let Z := ∑ j, z j^2
  have eq : T = Δ+Z+8*(q-e)^2 := stability_split lo hi v
  obtain ⟨hΔ,hb,hT,nt⟩ := stability_control lo hi hx ho he v hv
  change m/32 ≤ Δ at hΔ
  change Δ ≤ T at hT
  change 0 ≤ T at nt
  have mn : 0 ≤ m := by unfold m;positivity
  have dn : 0 ≤ Δ := by linarith
  have zn : 0 ≤ Z := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  obtain ⟨j,hj⟩ := pair_index i l il
  have pair := (gram_bound hx ho he).2.2 j i l il hj
  have gain : 0 ≤ (bias X j)^2-(v j)^2 :=
    sub_nonneg.mpr (sq_le_sq.mpr ((hv j).trans (le_abs_self _)))
  have upper : (bias X j)^2-(v j)^2 ≤ Δ := hb j
  have z1 : z j^2 ≤ Z := Finset.single_le_sum (fun k _ => sq_nonneg (z k)) (Finset.mem_univ j)
  have z2 : Δ + Z ≤ T := by nlinarith only [eq,sq_nonneg (q-e)]
  have a1 := centered_identity (q:=q) lo hi v j
  have a2 := centered_linear (T:=T) lo hi z j (by change Z ≤ T;linarith)
  have a3 := split_perturbation (d:=1-2*q) (D:=1-2*e)
    (by linarith [ho.qh]) (by linarith) mn nt
    (by linarith) (by linarith only [eq,dn,zn])
  change (v j)^2-4*(1-q)*q-(1-2*e)^2/3 =
    2*C e*(z j-(∑ k,z k)/3) + (z j^2-(Z+Δ)/3) +
    ((1-2*q)^2-(1-2*e)^2)/3 at a1
  let U := (1-2*q)^2-(1-2*e)^2
  change |overlap X i l + 4*(1-q)*q - (bias X j)^2| ≤
    11*(1-2*q)*Real.sqrt m at pair
  obtain ⟨r1,r2⟩ := abs_le.mp pair
  obtain ⟨s1,s2⟩ := abs_le.mp a2
  apply abs_le.mpr
  constructor <;> linarith only [a1,s1,s2,r1,r2,a3,gain,upper,z1,z2,nt,
    sq_nonneg (z j),le_abs_self U,neg_le_abs U]

end
end Birrell.Decode
