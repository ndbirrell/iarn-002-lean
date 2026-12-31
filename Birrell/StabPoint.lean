module

public import Birrell.StabMetric
public import Birrell.StabSquared

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

open MeasureTheory Filter Topology

/-- Uniform bound on one spectral frame with its signed responses.
There is no comparison of q with e in this hypothesis. -/
def frameControl (k : ℕ) (e K : ℝ) : Prop :=
  ∀ {q a b : ℝ} {X : M 4 4} {V : unitary (M 4 4)},
    WeightedFour X → Ordered q a b → Xᴴ*X = spectralMat V (spec q a b) →
    ∀ v : Fin 3 → ℝ, (∀ j, |v j| ≤ bias X j) →
    stabilityError k e (Xᴴ*X) a b ≤ K*margin e (fun _ => C e) v q

theorem magnitude_frame {e E : ℝ} (lo : 0 ≤ e) (le : e ≤ E) (hi : E < 1/2) :
    frameControl 1 e (stabK E) := by
  intro q a b X V hx ho he v hv
  have l := (le.trans hi.le)
  obtain ⟨sm,_,st,nn⟩ := stability_control lo l hx ho he v hv
  apply stabilityError_upper
  intro i j h
  have t := stability_pair lo l hx ho he v hv i j h.ne
  simp only [pow_one]
  refine stability_root lo le hi (Real.sqrt_nonneg _) nn (by linarith only [sm,st]) ?_
  rw [Real.sq_sqrt (mul_nonneg (by norm_num) (Complex.normSq_nonneg _))]
  exact t

/-- Conversion to the signed-response comparison in the actual ambient
dimension. The extra cost of retaining the supplied plane has the right
sign, even on a draw for which the least cost exceeds the budget. -/
theorem frameControl.draw {e K : ℝ} {k d : ℕ} (hf : frameControl k e K)
    (hi : e ≤ 1/2) (hk : 0 ≤ K) {A : M d 4} {P : M d d} {O : Fin 3 → M d d}
    (hp : IsStarProjection P) (hr : P.rank ≤ 2) (hO : ∀ j, BinaryObservable (O j))
    (ha : WeightedFour A) {r : ℝ} (h : tupleError k e A r) :
    r ≤ K*margin e (fun _ => C e) (response (pureLetters A) O) (projectorCost P (A*Aᴴ)) := by
  obtain ⟨q,a,b,V,ho,he,rfl⟩ := h
  obtain ⟨T,ht,eq,_⟩ := transport ho.nn he
  have plane := (plane_bound ho ht hp hr eq).1
  let X := frame V (spec q a b)
  have gram : Xᴴ*X = spectralMat V (spec q a b) := frame_gram V ho.nn
  have hx : WeightedFour X := diag_weighted.mpr (by
    rw [gram,← he];exact diag_weighted.mp ha)
  have h0 := hf hx ho gram (response (pureLetters A) O)
    (fun j => by rw [← eq];exact cmp_bound (hO j) ht X j)
  rw [gram,← he] at h0
  apply le_trans h0
  apply mul_le_mul_of_nonneg_left _ hk
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub plane le_rfl)
    (by linarith : 0 ≤ 8*(1-2*e)))

theorem squared_frame {e : ℝ} (lo : 0 ≤ e) (hi : e ≤ 1/2) : frameControl 2 e 4128 := by
  intro q a b X V hx ho he v hv
  apply stabilityError_upper
  intro i j h
  rw [targetH_sq,Real.sq_sqrt (mul_nonneg (by norm_num) (Complex.normSq_nonneg _))]
  exact stability_squared_pair lo hi hx ho he v hv i j h.ne

end
end Birrell.Decode
