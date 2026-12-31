module

public import Birrell.CurvFunctional

/-! Symmetry of the optimized binary score under the phases and ordering
of the four columns. The three Walsh splits are the three partitions of the
labels into pairs, and interchanging the two sides leaves the norm unchanged. -/

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

local notation "Mat" => M 4 4

theorem equal_gram_bias {A B : Mat} (he : Aᴴ*A=Bᴴ*B) : bias A=bias B := by
  have ps := posSemidef_conjTranspose_mul_self B
  have g := spectral_rep ps.1
  obtain ⟨_,ht,h,k⟩ := transport ps.eigenvalues_nonneg (he.trans g)
  obtain ⟨_,hs,m,n⟩ := transport ps.eigenvalues_nonneg g
  exact (same_bias ht h k).symm.trans (same_bias hs m n)

theorem raw_as_bias (A : Mat) :
    rawScore (fullGram A) = 1/2 + (∑ j, bias A j)/6 := by
  have h : priorGram (fullGram A) = Aᴴ*A := by rw [fullGram,priorGram,smul_smul]; norm_num
  rw [rawScore,h,beta,equal_gram_bias (sqrt_gram (posSemidef_conjTranspose_mul_self A))]

private theorem walsh_total (X : Fin 4 → Mat) :
    (∑ j, traceNorm (walsh X j)) =
      traceNorm (X 0+X 1-(X 2+X 3)) + traceNorm (X 0+X 2-(X 1+X 3)) +
      traceNorm (X 0+X 3-(X 1+X 2)) := by
  rw [Fin.sum_univ_three]
  change traceNorm (X 0+X 1-(X 2+X 3)) + traceNorm (X 0-X 1+(X 2-X 3)) +
    traceNorm (X 0-X 1-(X 2-X 3)) = _
  rw [show X 0-X 1+(X 2-X 3) = X 0+X 2-(X 1+X 3) by abel,
      show X 0-X 1-(X 2-X 3) = X 0+X 3-(X 1+X 2) by abel]

set_option maxHeartbeats 900000 in
private theorem abstract_swap {α : Type} [AddCommGroup α] (X : Fin 4 → α)
    (N : α → ℝ) (e : ∀ A B, N (A-B) = N (B-A)) (i k : Fin 4) :
    let s := Equiv.swap i k
    N (X (s 0)+X (s 1)-(X (s 2)+X (s 3))) + N (X (s 0)+X (s 2)-(X (s 1)+X (s 3))) +
      N (X (s 0)+X (s 3)-(X (s 1)+X (s 2))) =
    N (X 0+X 1-(X 2+X 3)) + N (X 0+X 2-(X 1+X 3)) + N (X 0+X 3-(X 1+X 2)) := by
  fin_cases i <;> fin_cases k <;>
    simp [Equiv.swap_apply_def,e,add_comm,add_assoc,add_left_comm]
  all_goals rw [add_comm (X 1) (X 0),add_comm (N (X 1 + X 2 - (X 0 + X 3))) (N (X 0 + X 2 - (X 1 + X 3)))]

private theorem walsh_swap (X : Fin 4 → Mat) (i k : Fin 4) :
    (∑ j, traceNorm (walsh (fun a => X (Equiv.swap i k a)) j)) =
      ∑ j, traceNorm (walsh X j) := by
  have e (A B : Mat) : traceNorm (A-B)=traceNorm (B-A) := by
    rw [traceNorm,traceNorm,← CFC.abs_neg (A-B),neg_sub]
  rw [walsh_total,walsh_total]
  exact abstract_swap X traceNorm e i k

theorem walsh_perm (X : Fin 4 → Mat) (p : Equiv.Perm (Fin 4)) :
    (∑ j, traceNorm (walsh (fun i => X (p i)) j)) = ∑ j, traceNorm (walsh X j) := by
  induction p using Equiv.Perm.swap_induction_on' with
  | one => rfl
  | mul_swap p i k _ ih =>
    exact (walsh_swap (fun a => X (p a)) i k).trans ih

def relabel (p : Equiv.Perm (Fin 4)) (u : Fin 4 → ℂ) (A : Mat) : Mat :=
  A.submatrix id p * Matrix.diagonal u

theorem relabel_gram (p : Equiv.Perm (Fin 4)) (u : Fin 4 → ℂ) (A : Mat) :
    fullGram (relabel p u A) = gauge p u (fullGram A) := by
  have h : (A.submatrix id p)ᴴ * A.submatrix id p = (Aᴴ*A).submatrix p p := by
    ext i j : 2
    simp [Matrix.mul_apply]
  rw [relabel,gauge,fullGram,fullGram,conjTranspose_mul,← Matrix.mul_assoc,
    Matrix.mul_assoc _ (A.submatrix id p)ᴴ,h]
  rw [show ((4:ℂ) • (Aᴴ*A)).submatrix p p = (4:ℂ) • (Aᴴ*A).submatrix p p by rfl,
    Matrix.mul_smul,Matrix.smul_mul]

theorem relabel_outer (p : Equiv.Perm (Fin 4)) {u : Fin 4 → ℂ}
    (hu : ∀ i, star (u i)*u i=1) (A : Mat) :
    colOuter (relabel p u A) (relabel p u A) = fun i => colOuter A A (p i) := by
  funext i
  ext a b : 2
  simp only [colOuter,relabel,of_apply,mul_diagonal,submatrix_apply,id_eq,star_mul]
  calc
    _ = A a (p i)*(star (u i)*u i)*star (A b (p i)) := by ring
    _ = _ := by rw [hu,mul_one]

theorem raw_gauge {H : Mat} (hh : H.PosSemidef) (p : Equiv.Perm (Fin 4)) (u : Fin 4 → ℂ)
    (hu : ∀ i, star (u i)*u i=1) : rawScore (gauge p u H)=rawScore H := by
  let A := (1/2:ℂ) • CFC.sqrt H
  have h : fullGram A=H := by
    unfold A
    rw [fullGram,conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,sqrt_gram hh,
      smul_smul,smul_smul]
    norm_num
  rw [← h,← relabel_gram,raw_as_bias,raw_as_bias]
  simp only [bias,relabel_outer p hu,walsh_perm]

end
end Birrell.Decode
