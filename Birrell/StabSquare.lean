module

public import Birrell.StabMetric
public import Birrell.StabLimit

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

/-- Optimal signed responses of the square frame. Question i is the
zero-weight question. -/
def squareVector (e : ℝ) (i j : Fin 3) :=
  if j=i then Real.sqrt (1-(1-2*e)^2) else Real.sqrt (1-(1-2*e)^2/2)

theorem square_mean (e : ℝ) (i : Fin 3) :
    meanBias (squareVector e i) = squareBias e := by
  fin_cases i <;> simp [meanBias,Fin.sum_univ_three,squareVector,squareBias] <;> ring

/-- The frame weight vanishes for exactly one question. The two pairs
in that partition have zero overlap, attaining the maximum error. -/
theorem square_frame {e : ℝ} (lo : 0 ≤ e) (hi : e < 1/2) (i : Fin 3) :
    ∃ (A P : M 4 4) (O : Fin 3 → M 4 4), WeightedFour A ∧
      IsStarProjection P ∧ P.rank=2 ∧ (∀ j, BinaryObservable (O j)) ∧
      (∀ k, 1-(P*letters4 A k).trace.re=e) ∧
      response (withPrior (letters4 A)) O = squareVector e i ∧
      tupleError 1 e A ((1-2*e)^2/3) := by
  let w := fun j : Fin 3 => if j=i then (0:ℝ) else 1/2
  have hw (j) : 0 ≤ w j := by unfold w;split <;> norm_num
  have hs : ∑ j, w j = 1 := by fin_cases i <;> norm_num [w,Fin.sum_univ_three]
  obtain ⟨A,P,V,a,g,p,r,c,f⟩ := lemma2_converse lo hi.le w hw hs
  choose O h using column_sign A
  have ho : Ordered e 0 0 := ⟨lo,hi.le,le_rfl,le_rfl,lo,by linarith⟩
  refine ⟨A,P,O,a,p,r,fun j => (h j).observable,c,?_,e,0,0,V,ho,g,?_⟩
  · rw [letters4_prior]
    have resp : response (colOuter A A) O=bias A := funext fun j => (h j).optimal
    rw [resp]
    funext j
    have eq := (f.2.2 j).1
    have sq : ∀ x : ℝ, (bias A j)^2=x → bias A j=Real.sqrt x :=
      fun _ e' => by rw [← e',Real.sqrt_sq (bias_nn _ _)]
    unfold squareVector
    unfold w at eq
    split
    · subst j; simp at eq; apply sq; linarith
    · rename_i u; simp [u] at eq; apply sq; linarith
  · apply le_antisymm
    · have hit : overlap A 0 i.succ = 0 := by
        rw [(f.2.2 i).2 0 i.succ (by fin_cases i <;> decide) (by fin_cases i <;> rfl)]
        simp [w]
      have h₀ := stabilityError_lower (show (0:Fin 4) < i.succ by fin_cases i <;> decide)
        1 e (Aᴴ*A) 0 0
      unfold overlap at hit
      simpa [hit,targetH_sq] using h₀
    · apply stabilityError_upper
      intro k l hkl
      obtain ⟨j,t⟩ := pair_index _ _ hkl.ne
      have u : 16*Complex.normSq ((Aᴴ*A) k l) ≤ 4*(targetH e)^2 := by
        change overlap A k l ≤ _
        rw [(f.2.2 j).2 k l hkl.ne t,targetH_sq]
        unfold w
        split <;> nlinarith [sq_nonneg (1-2*e)]
      have tn : 0 ≤ targetH e := div_nonneg (by linarith) (by positivity)
      have s : Real.sqrt (16*Complex.normSq ((Aᴴ*A) k l)) ≤ 2*targetH e := by
        apply Real.sqrt_le_iff.mpr
        exact ⟨by positivity,by linarith⟩
      rw [← targetH_sq]
      simp only [zero_pow (by decide : 2 ≠ 0),zero_add,pow_one]
      nlinarith only [mul_nonneg (Real.sqrt_nonneg (16*Complex.normSq ((Aᴴ*A) k l))) (sub_nonneg.mpr s)]

end
end Birrell.Decode
