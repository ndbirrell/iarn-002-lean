module

public import Birrell.ExUniform
public import Birrell.PairBoundData
public import Birrell.Combine

/-! A central difference estimate for the binary score. Factoring the
signed sums before taking norms keeps the prior normalization intact. -/

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace Tilt

/-- Left multiplication by any allowed binary observable contracts the
Frobenius norm, including on unnormalized increments of the columns. -/
theorem readout_contracts {O : M 4 4} (ho : BinaryObservable O) (A : M 4 4) :
    sqF (O*A) ≤ sqF A := by
  have b : BinaryObservable (O*O) := by
    refine ⟨?_,(norm_mul_le _ _).trans ?_⟩
    · exact show (O*O)ᴴ=O*O by rw [conjTranspose_mul,ho.1.eq]
    · simpa using mul_le_mul ho.2 ho.2 (norm_nonneg _) zero_le_one
  have p := posSemidef_self_mul_conjTranspose A
  have h := trace_le_traceNorm p.isHermitian b.bounded
  rw [traceNorm,CFC.abs_of_nonneg _ p.nonneg] at h
  rw [sqF,hs,sqF,hs,conjTranspose_mul,ho.1.eq,Matrix.mul_assoc,
    trace_mul_comm Aᴴ,trace_mul_comm Aᴴ]
  simpa only [Matrix.mul_assoc] using h

/-- Changing the signs of whole columns leaves the norm invariant. -/
theorem signs_preserve (A : M 4 4) (j : Fin 3) :
    sqF (A * pairD j) = sqF A := by
  rw [sqF_entries,sqF_entries]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [pairD,Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;> simp [signD]

def reading (O : M 4 4) (j : Fin 3) (A B : M 4 4) : ℝ :=
  hs A (O * (B * pairD j))

theorem reading_eq (O : Fin 3 → M 4 4) (j : Fin 3) (A : M 4 4) :
    response (withPrior (letters4 A)) O j = reading (O j) j A A := by
  rw [response,letters4_prior,pair_factor,reading,hs,trace_mul_comm Aᴴ]
  simp only [Matrix.mul_assoc]

theorem reading_sq {O : M 4 4} (ho : BinaryObservable O) (j : Fin 3) (A B : M 4 4) :
    reading O j A B ^ 2 ≤ sqF A * sqF B := by
  have c := hs_sum_sq_le (fun _ => A) (fun _ => O * (B * pairD j))
  simp only [Fin.sum_univ_three] at c
  have r := readout_contracts ho (B * pairD j)
  rw [signs_preserve] at r
  unfold reading
  linarith only [c,mul_le_mul_of_nonneg_left r (sqF_nonneg A)]

/-- In the central difference the linear terms only see the sum of
the two matrix increments. -/
theorem reading_diff (O : M 4 4) (j : Fin 3) (A B X : M 4 4) :
    let U := A-X
    let V := B-X
    reading O j A A + reading O j B B - 2*reading O j X X =
      reading O j U U + reading O j V V +
      reading O j (U+V) X + reading O j X (U+V) := by
  simp only [reading,hs,conjTranspose_sub,conjTranspose_add,
    Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,
    trace_add,trace_sub,Complex.add_re,Complex.sub_re]
  ring

/-- A bound for both signs of the second difference of any one question. -/
theorem response_diff {A B X : M 4 4} {t : ℝ} (hx : sqF X = 1)
    (ha : sqF (A-X) ≤ t^2/2) (hb : sqF (B-X) ≤ t^2/2)
    (hc : sqF (A-X+(B-X)) ≤ (t^2/2)^2)
    {O : Fin 3 → M 4 4} (ho : ∀ j, BinaryObservable (O j)) (j : Fin 3) :
    let f := fun W => response (withPrior (letters4 W)) O j
    |f A + f B - 2*f X| ≤ 2*t^2 := by
  let U := A-X
  let V := B-X
  let q := reading (O j) j
  have bound (L R : M 4 4) (p : sqF L * sqF R ≤ (t^2/2)^2) :
      |q L R| ≤ t^2/2 := by
    rw [← abs_of_nonneg (show 0 ≤ t^2/2 by positivity)]
    exact sq_le_sq.mp ((reading_sq (ho j) j L R).trans p)
  have u := bound U U (by rw [← sq]; exact pow_le_pow_left₀ (sqF_nonneg _) ha 2)
  have v := bound V V (by rw [← sq]; exact pow_le_pow_left₀ (sqF_nonneg _) hb 2)
  have a := bound (U+V) X (by rw [hx,mul_one];exact hc)
  have b := bound X (U+V) (by rw [hx,one_mul];exact hc)
  simp only [reading_eq,reading_diff]
  exact (abs_add_le _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add u v)) a)) b).trans
    (by linarith))

/-- Three signed responses contribute with coefficient 1/6 to success. -/
theorem score_diff {A B X : M 4 4} {t : ℝ} (hx : sqF X = 1)
    (ha : sqF (A-X) ≤ t^2/2) (hb : sqF (B-X) ≤ t^2/2)
    (hc : sqF (A-X+(B-X)) ≤ (t^2/2)^2)
    {O : Fin 3 → M 4 4} (ho : ∀ j, BinaryObservable (O j)) :
    |success O (letters4 A) + success O (letters4 B) - 2*success O (letters4 X)| ≤ t^2 := by
  simp only [success, Fin.sum_univ_three]
  have h (j) := abs_le.mp (response_diff hx ha hb hc ho j)
  rw [abs_le]
  constructor <;> linarith only [h 0,h 1,h 2]

end Tilt
end
end Birrell.Decode
