module

public import Birrell.CurvGrowth

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

open Filter Topology
local notation "Mat" => M 4 4

/-- Entry bound without a dimension-dependent spectral perturbation lemma. -/
theorem spec_entry (V : unitary Mat) {s : Fin 4 → ℝ} {b : ℝ}
    (hs : ∀ k, |s k| ≤ b) (i j) : ‖spectralMat V s i j‖ ≤ 4*b := by
  have small (i k) : ‖(V:Mat) i k‖ ≤ 1 :=
    (Matrix.norm_apply_le_l2_opNorm _ i k).trans (CStarRing.norm_coe_unitary_le_one V)
  rw [spectralMat,Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _k : Fin 4, b := by
      apply Finset.sum_le_sum
      intro k _
      simp only [norm_mul,conjTranspose_apply,norm_star,Complex.norm_real,Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (by positivity) (small j k)).trans
        ((mul_le_of_le_one_left (abs_nonneg _) (small i k)).trans (hs k))
    _ = _ := by simp

theorem Control.residual {q a b t : ℝ} {A : Mat} {V : unitary Mat}
    (g : Control A q a b t) (ho : Ordered q a b) (he : Aᴴ*A=spectralMat V (spec q a b))
    (i j) (ne : i≠j) : ‖((fullGram A - 1)^2 : Mat) i j‖ ≤ 224*t := by
  let s := fun i => 4*spec q a b i
  have h : fullGram A = spectralMat V s := by
    rw [fullGram,he]
    simpa using spec_shift V (spec q a b) 4 0
  have step (x d : ℝ) (h1 : |x-d| ≤ 14*t) (h2 : |x+d| ≤ 4) (h3 : d^2=3/4) :
      |x^2-3/4| ≤ 56*t := by
    rw [← h3,sq_sub_sq,abs_mul]
    nlinarith only [mul_le_mul h2 h1 (abs_nonneg _) (show (0:ℝ) ≤ 4 by norm_num)]
  have k (l) : |(s l - 1)^2 - 3/4| ≤ 56*t := by
    obtain ⟨ht,hu⟩ := abs_le.mp g.tail
    obtain ⟨ha,hb⟩ := abs_le.mp g.top
    obtain ⟨hc,hd⟩ := abs_le.mp g.low
    have nq := ho.q0
    have mq := ho.qh
    have ne := critical_range.1
    have me := critical_range.2
    have ab := ho.ab
    have a0 := ho.a0
    have b0 := ho.b0
    fin_cases l
    · refine step _ (1-2*critical) ?_ ?_ critical_square <;> rw [abs_le] <;>
        simp [s,spec] <;> constructor <;> linarith
    · refine step _ (1-2*critical) ?_ ?_ critical_square <;> rw [abs_le] <;>
        simp [s,spec] <;> constructor <;> linarith
    · refine step _ (-(1-2*critical)) ?_ ?_ (by rw [neg_sq,critical_square]) <;> rw [abs_le] <;>
        simp [s,spec] <;> constructor <;> linarith
    · refine step _ (-(1-2*critical)) ?_ ?_ (by rw [neg_sq,critical_square]) <;> rw [abs_le] <;>
        simp [s,spec] <;> constructor <;> linarith
  have e := spec_entry V (s:=fun i => (s i-1)^2-3/4) k i j
  rw [← spec_residual,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply_ne ne,smul_zero,sub_zero] at e
  rw [h]
  linarith

end
end Birrell.Decode
