module

public import Birrell.ExModel

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

/-- A spectral refinement of four input states. Each column of X is
a unit eigenvector scaled by 1/2, so the prior is built into the tuple.
Zero eigenvalues may be kept or omitted. -/
structure SpectralDraw {d : ℕ} (ρ : Fin 4 → M d d) (n : ℕ) where
  w : Fin 4 → Fin n → ℝ
  X : Fin 4 → M d n
  nn : ∀ i j, 0 ≤ w i j
  total : ∀ i, ∑ j, w i j = 1
  orth : ∀ i, (X i)ᴴ * X i = (1/4:ℂ) • (1 : M n n)
  decomp : ∀ i, withPrior ρ i = X i * Matrix.diagonal (fun j => (w i j:ℂ)) * (X i)ᴴ

namespace SpectralDraw
variable {d n : ℕ} {ρ : Fin 4 → M d d} (s : SpectralDraw ρ n)

/-- One index is drawn independently for each of the four inputs. -/
def weight (x : Fin 4 → Fin n) := ∏ i, s.w i (x i)

def tuple (x : Fin 4 → Fin n) : M d 4 := Matrix.of fun a i => s.X i a (x i)

theorem weight_nonneg (x) : 0 ≤ s.weight x :=
  Finset.prod_nonneg fun i _ => s.nn i (x i)

theorem weight_total : ∑ x, s.weight x = 1 := draw_total s.w s.total

theorem normalized (x) : WeightedFour (s.tuple x) := by
  intro i
  have h := congrArg (fun B : M n n => (B (x i) (x i)).re) (s.orth i)
  simpa [tuple,Matrix.mul_apply,Complex.star_def,Complex.re_sum,
    ← Complex.normSq_eq_conj_mul_self] using h

theorem mixture (i) : withPrior ρ i = ∑ x, (s.weight x:ℂ) • pureLetters (s.tuple x) i := by
  rw [s.decomp i]
  ext a b : 2
  rw [Matrix.mul_apply,Matrix.sum_apply]
  change _ = ∑ x : Fin 4 → Fin n, (↑(∏ k, s.w k (x k)):ℂ) * (s.X i a (x i) * star (s.X i b (x i)))
  rw [draw_marginal s.w s.total i (fun j => s.X i a j * star (s.X i b j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_diagonal,Matrix.conjTranspose_apply]
  ring

theorem exists_draw (h : ∀ i, Density (ρ i)) : Nonempty (SpectralDraw ρ d) := by
  let w (i) := (h i).1.isHermitian.eigenvalues
  let V (i) := (h i).1.isHermitian.eigenvectorUnitary
  let U (i) : M d d := V i
  let X (i) := (1/2:ℂ) • U i
  have rep (i) : ρ i = spectralMat (V i) (w i) := spectral_rep (h i).1.isHermitian
  refine ⟨⟨w,X,fun i => (h i).1.eigenvalues_nonneg,?_,?_,?_⟩⟩
  · intro i
    have e := (h i).2
    rw [rep,spectral_trace] at e
    simpa using congrArg Complex.re e
  · intro i
    unfold X
    rw [conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      show (U i)ᴴ * U i = 1 from (V i).property.1]
    norm_num
  · intro i
    rw [withPrior,rep,spectralMat]
    unfold X
    rw [conjTranspose_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    norm_num [U]

theorem pure_draw {A : M 4 4} (h : WeightedFour A) :
    ∃ s : SpectralDraw (letters4 A) 1, ∀ x, s.tuple x = A := by
  let X (i : Fin 4) : M 4 1 := Matrix.of fun a _ => A a i
  have orth (i) : (X i)ᴴ * X i = (1/4:ℂ) • (1 : M 1 1) := by
    ext j k : 2
    simpa [X,Matrix.mul_apply,Subsingleton.elim j k] using (diag_weighted.mp h i)
  have dec (i) : withPrior (letters4 A) i =
      X i * Matrix.diagonal (fun _ : Fin 1 => ((1:ℝ):ℂ)) * (X i)ᴴ := by
    rw [letters4_prior]
    ext a b : 2
    simp [colOuter,Matrix.mul_apply,X]
  exact ⟨⟨fun _ _ => 1,X,by simp,by simp,orth,dec⟩,fun _ => rfl⟩

end SpectralDraw
end
end Birrell.Decode
