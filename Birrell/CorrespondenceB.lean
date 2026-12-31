module

public import Birrell.CrossDifferential
public import Birrell.CrossRoot
public import Birrell.BrFactor

/-! Independent checks of the intermediate algebra in Paper 1, Appendix B.
These results do not enter the proof of Theorem 3. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Review
open Matrix
noncomputable section

set_option maxHeartbeats 5000000 in
/-- Direct check with the printed order of the signs on the right of H. -/
theorem signed_charpoly (p : Triple) :
    (cyclicSigned p).charpoly =
      Polynomial.X ^ 4 - Polynomial.C (biasC p : ℂ) * Polynomial.X ^ 2 -
        Polynomial.C (biasK p : ℂ) * Polynomial.X + Polynomial.C (biasA p : ℂ) := by
  apply Polynomial.funext
  intro z
  rw [Matrix.eval_charpoly, det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, submatrix_apply,
    Matrix.sub_apply, cyclicSigned, pairDiag, mul_diagonal]
  norm_num [Matrix.scalar_apply, diagonal_apply, Fin.succAbove,
    chart, replicate3, biasC, biasK, biasA]
  ring_nf
  norm_num [Complex.I_sq]
  ring

/-- It is the positive solution of the unsquared equation that is unique. -/
theorem positive_root_unique {W : M 4 4} {p : Triple}
    (he : fullGram W = gram3 p) (hp : 0 < biasP p)
    {T : ℝ} (ht : 0 < T)
    (h : T = biasC p + Real.sqrt (4 * biasA p + biasK p ^ 2 / T)) :
    T = biasP p ^ 2 := by
  have r := Cross.cyclic_root he hp
  have hn := sq_nonneg (biasK p)
  have hs := pow_pos hp 2
  exact le_antisymm
    (Cross.root_compare ht hs hn le_rfl le_rfl le_rfl h r)
    (Cross.root_compare hs ht hn le_rfl le_rfl le_rfl r h)

/-- Quadratic term of a₀−1/16, and quadratic loss in T = P₊². -/
def detQuadratic (x Y : ℝ) := -7*x^2/2 - 12*x*Y - 21*Y^2/2
def rootDrop (x Y : ℝ) := 38*x^2/3 + 40*x*Y + 36*Y^2

/-- On q = e*, retain the full polynomial remainders in k and a₀. -/
theorem contact_coefficients {p : Triple} (hm : mid3 p = 1/2) :
    let x := p.1
    let Y := off3 p
    biasC p = 3/2 - 2*x^2/3 - 2*Y^2 ∧
    biasK p = 2*x + 4*Y + x*(8*x/3 + 4*Y + 8*Y^2 - 8*x^2/3) ∧
    biasA p = 1/16 + detQuadratic x Y + (x^2-3*Y^2)^2 := by
  obtain ⟨hc,hk,ha⟩ := moment_coordinates p
  obtain ⟨hy,_,hr⟩ := radial_coordinates p
  simp only [hc, hk, ha, kFirst, aPair, hy, hr, hm, detQuadratic]
  constructor
  · ring
  constructor <;> ring

/-- Exact remainder identities for the square root and the positive solution.
Here w is the change in the square root and L is the linear part of k. -/
theorem root_remainder {p : Triple} (hm : mid3 p = 1/2) {T : ℝ} (ht : 0 < T)
    (hp : T * ((T-biasC p)^2 - 4*biasA p) = biasK p ^ 2) :
    let x := p.1
    let Y := off3 p
    let L := 2*x + 4*Y
    let w := T-biasC p-1/2
    w*(1+w) = 4*(biasA p-1/16) + biasK p ^ 2/T ∧
    T - (2-rootDrop x Y) = 4*(x^2-3*Y^2)^2 - w^2 +
      (biasK p-L)*(biasK p+L)/T + L^2*(2-T)/(2*T) := by
  obtain ⟨hc,_,ha⟩ := contact_coefficients hm
  have h : biasK p ^ 2/T = (T-biasC p)^2 - 4*biasA p :=
    (div_eq_iff ht.ne').mpr (hp.symm.trans (mul_comm _ _))
  have diff (L : ℝ) : (biasK p-L)*(biasK p+L)/T + L^2*(2-T)/(2*T) =
      biasK p ^ 2/T - L^2/2 := by
    field_simp
    ring
  dsimp only
  constructor
  · rw [h]
    ring
  · rw [add_assoc, diff, h, hc, ha]
    unfold rootDrop detQuadratic
    ring

/-- Check the cap correction against the two literal quadratic forms. -/
theorem cap_increment (x Y : ℝ) :
    binaryForm .mean x Y = Real.sqrt 2/16 * rootDrop x Y ∧
    binaryForm .cap x Y - binaryForm .mean x Y =
      Real.sqrt 2 * (x/Real.sqrt 3 + Real.sqrt 3*Y/2)^2 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have e : x/Real.sqrt 3 + Real.sqrt 3*Y/2 = (2*x+3*Y)/(2*Real.sqrt 3) := by
    field_simp
    nlinarith only [congrArg (fun t => t*Y) h]
  refine ⟨rfl, ?_⟩
  rw [e, div_pow, mul_pow, h]
  simp only [binaryForm]
  ring

end
end Birrell.Decode.Review
