module

public import Birrell.CrossFamily

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Cross.Cyc
open Matrix Cost
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

/-- The constant mode and the lower of the two oriented modes are
nonnegative even when the physical Gram matrix is singular. -/
theorem physical_modes {x y r : ℝ} (h : (gram3 (x,y,r)).PosSemidef) :
    0 ≤ 1+2*x ∧ 0 ≤ 1-x-Real.sqrt 3*y := by
  have g : gram3 (x,y,r) = cyclicMat 1 x y r 1 := by
    simp [gram3,chart,replicate3,cyclicMat]
  have p := h.conjTranspose_mul_mul_same base
  have u : baseᴴ * base = 1 := base_unitary.1
  rw [g,Matrix.mul_assoc,transform,← Matrix.mul_assoc,u,Matrix.one_mul] at p
  constructor
  · exact Complex.zero_le_real.mp (p.diag_nonneg (i := 2))
  · exact Complex.zero_le_real.mp (p.diag_nonneg (i := 1))

/-- The coordinate change in Appendix C is reversible without division
by a mode weight, the link or the imaginary part. -/
theorem modes_iff {H : M 4 4} (h : H.PosSemidef) :
    (∃ x y r : ℝ, H = gram3 (x,y,r) ∧ 0 ≤ y ∧ 0 ≤ r) ↔
    ∃ B V U : ℝ, H = gram3 (point B V U) ∧ 0 ≤ B ∧ 0 ≤ V ∧ V ≤ 3-B-V ∧ 0 ≤ U := by
  have hd : 0 < Real.sqrt 3 := by positivity
  constructor
  · rintro ⟨x,y,r,rfl,hy,hr⟩
    obtain ⟨hb,hv⟩ := physical_modes h
    refine ⟨1+2*x,1-x-Real.sqrt 3*y,Real.sqrt 3*r,?_,hb,hv,?_,mul_nonneg hd.le hr⟩
    · congr 1
      simp only [point,Prod.mk.injEq]
      refine ⟨by ring,?_,?_⟩ <;> field_simp
      ring
    · linarith [mul_nonneg hd.le hy]
  · rintro ⟨B,V,U,rfl,_,_,hv,hu⟩
    exact ⟨_,_,_,rfl,div_nonneg (by linarith) (by positivity),div_nonneg hu hd.le⟩

/-- A transposition of two selected labels reverses all directed edges.
The omitted label and the three real links are fixed. -/
theorem reverse_gram (x y r : ℝ) :
    (gram3 (x,y,r)).map (fun z => star z) =
    (gram3 (x,y,r)).submatrix (Equiv.swap (0:Fin 4) 1) (Equiv.swap (0:Fin 4) 1) := by
  ext i j : 2
  fin_cases i <;> fin_cases j <;>
    simp [gram3,chart,replicate3,Equiv.swap_apply_def,sub_eq_add_neg]

end
end Birrell.Decode.Cross.Cyc
