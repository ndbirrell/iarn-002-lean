module

public import Birrell.ExModel
public import Birrell.LatRefine
public import Birrell.ClassPerfect

/-! Pairwise geometry at a tight supporting plane for binary success. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Few
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
variable {d : ℕ} {ρ : Fin 4 → M d d} {P : M d d} {O : Fin 3 → M d d} {e : ℝ}

private theorem pair_trace (A : M d 4) (i j : Fin 4) :
    (pureLetters A i * pureLetters A j).trace = (Complex.normSq ((Aᴴ * A) i j) : ℂ) := by
  have e : (ray A i)ᴴ * ray A j = of (fun _ _ : Fin 1 => (Aᴴ*A) i j) := by
    ext a b : 2
    simp [ray,Matrix.mul_apply]
  have f : (ray A j)ᴴ * ray A i = ((ray A i)ᴴ * ray A j)ᴴ := by
    rw [conjTranspose_mul,conjTranspose_conjTranspose]
  rw [ray_outer,ray_outer,Matrix.mul_assoc,trace_mul_comm,
    ← Matrix.mul_assoc _ (ray A j) _, Matrix.mul_assoc, f, e]
  generalize (Aᴴ*A) i j = z
  simp [Matrix.trace,Matrix.mul_apply,Complex.mul_conj]

/-- Below one half the binary equality shape gives the same transition
probability for every distinct pair in the original state space. -/
theorem below_shape (lo : 0 ≤ e) (hi : e < 1/2) (hρ : ∀ i, Density (ρ i))
    (hp : IsStarProjection P) (hr : P.rank = 2) (ho : ∀ j, BinaryObservable (O j))
    (hz : slack e (paperCost P ρ) (success O ρ) = 0) :
    (∀ i, Lat.Ray (ρ i)) ∧ ∀ i j, i ≠ j → (ρ i * ρ j).trace.re = (1-2*e)^2/3 := by
  rw [success,as_margin lo hi.le,paper_cost_eq] at hz
  obtain ⟨A,ha,he,hs⟩ := (mixed_margin lo hi.le hp hr.le ho hρ _).2 hi rfl hz
  have z (i) : ρ i = (4:ℂ) • pureLetters A i := by
    rw [← he,withPrior,smul_smul]
    norm_num
  refine ⟨fun i => by rw [z]; exact Lat.rays_valid ha i,?_⟩
  intro i j ne
  rw [z i,z j,Matrix.smul_mul,Matrix.mul_smul,smul_smul,trace_smul,pair_trace,smul_eq_mul]
  norm_num [Complex.mul_re]
  linarith [(hs.2 i j ne).1]

/-- At probability one all three responses saturate individually, so
the four original densities have orthogonal supports even if mixed. -/
theorem endpoint_shape (hρ : ∀ i, Density (ρ i)) (ho : ∀ j, BinaryObservable (O j))
    (he : success O ρ = 1) : ∀ i j, i ≠ j → ρ i * ρ j = 0 := by
  have one : ∀ j : Fin 3, |(fun _ => (1:ℝ)) j| = 1 := by simp
  apply Classify.perfect_orth hρ ho one
  apply (Classify.perfect_iff hρ ho one).mp
  have b (j) : response (withPrior ρ) O j ≤ 1 :=
    (abs_le.mp (Classify.response_le_one hρ ho j)).2
  rw [success,Fin.sum_univ_three] at he
  funext j
  fin_cases j <;> simp only [Fin.zero_eta,Fin.reduceFinMk] <;> linarith [b 0,b 1,b 2]

end
end Birrell.Decode.Few
