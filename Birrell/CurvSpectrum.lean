module

public import Birrell.CurvChart

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

open Filter Topology
local notation "Mat" => M 4 4

def tube (H : Mat) : Prop := ‖(H-1)^2 - (3/4:ℂ) • (1:Mat)‖ < 1/8

theorem centre_id : (contactGram-1)^2=(3/4:ℂ) • (1:Mat) := by
  have c : contactGram = 1 + (1/2:ℂ) • rawK := rfl
  rw [c,add_sub_cancel_left,pow_two,Matrix.smul_mul,Matrix.mul_smul]
  have k : rawK*rawK=(3:ℂ) • (1:Mat) := by
    ext i j : 2
    fin_cases i <;> fin_cases j <;>
      norm_num [rawK,Matrix.mul_apply,Fin.sum_univ_four,Matrix.one_apply]
  rw [k,smul_smul,smul_smul]
  norm_num

theorem tube_open : IsOpen {H | tube H} := by
  unfold tube
  exact isOpen_lt (by fun_prop) continuous_const

theorem centre_mem : tube contactGram := by
  rw [tube,centre_id,sub_self,norm_zero]
  norm_num

theorem spec_shift (V : unitary Mat) (s : Fin 4 → ℝ) (a b : ℝ) :
    (a:ℂ) • spectralMat V s - (b:ℂ) • (1:Mat) = spectralMat V (fun i => a*s i-b) := by
  have eq : Matrix.diagonal (fun i => (↑(a*s i-b) : ℂ)) =
      (a:ℂ) • Matrix.diagonal (fun i => (s i:ℂ)) - (b:ℂ) • (1:Mat) := by
    ext i j : 2
    by_cases h : i=j <;> simp [h]
  simp only [spectralMat,eq,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_one,show (V:Mat)*(V:Mat)ᴴ=1 from V.property.2]

theorem spec_sub (V : unitary Mat) (s : Fin 4 → ℝ) :
    spectralMat V s - 1 = spectralMat V (fun i => s i - 1) := by
  simpa using spec_shift V s 1 1

theorem spec_residual (V : unitary Mat) (s : Fin 4 → ℝ) :
    (spectralMat V s - 1)^2 - (3/4:ℂ) • (1:Mat) =
      spectralMat V (fun i => (s i-1)^2-3/4) := by
  rw [spec_sub,pow_two,spectral_mul]
  simpa [sq] using spec_shift V (fun i => (s i-1)*(s i-1)) 1 (3/4)

theorem spec_abs_lt {V : unitary Mat} {s : Fin 4 → ℝ} (h : tube (spectralMat V s)) (i) :
    |(s i - 1)^2 - 3/4| < 1/8 := by
  let u := fun i => (s i-1)^2-3/4
  let B := spectralMat V u
  rw [tube,spec_residual] at h
  have vv : (V:Mat)ᴴ*(V:Mat)=1 := V.property.1
  have d : (V:Mat)ᴴ*B*(V:Mat) = Matrix.diagonal fun j => (u j : ℂ) := by
    rw [show B = spectralMat V u from rfl,spectralMat,← Matrix.mul_assoc,← Matrix.mul_assoc,
        vv,Matrix.one_mul,Matrix.mul_assoc,vv,Matrix.mul_one]
  have n : ‖(V:Mat)ᴴ*B*(V:Mat)‖ = ‖B‖ := by
    rw [CStarRing.norm_mul_coe_unitary]
    exact CStarRing.norm_coe_unitary_mul (star V) _
  have a := (Matrix.norm_apply_le_l2_opNorm ((V:Mat)ᴴ*B*(V:Mat)) i i).trans_lt (n.trans_lt h)
  rw [d,diagonal_apply_eq,Complex.norm_real,Real.norm_eq_abs] at a
  exact a

theorem tube_pos {H : Mat} (h : H.IsHermitian) (n : tube H) : H.PosDef := by
  rw [spectral_rep h] at n ⊢
  have l (i) : 0 < h.eigenvalues i := by
    have e := (abs_lt.mp (spec_abs_lt n i)).2
    by_contra! hi
    nlinarith [sq_nonneg (h.eigenvalues i)]
  let V := h.eigenvectorUnitary
  let d := fun i => (h.eigenvalues i : ℂ)
  have p : (Matrix.diagonal d).PosDef := posDef_diagonal_iff.mpr
    fun i => Complex.zero_lt_real.mpr (l i)
  exact p.mul_mul_conjTranspose_same (Matrix.vecMul_injective_iff_isUnit.mpr
    (show IsUnit (V:Mat) from ⟨⟨_,(V:Mat)ᴴ,V.property.2,V.property.1⟩,rfl⟩))

end
end Birrell.Decode
