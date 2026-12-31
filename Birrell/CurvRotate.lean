module

public import Birrell.CurvPerm
public import Birrell.CurvSmooth

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

open Filter Topology
local notation "Mat" => M 4 4

def rotateLabels : Equiv.Perm (Fin 4) :=
  ⟨cycle, fun i => cycle (cycle i), by intro i; fin_cases i <;> rfl,
    by intro i; fin_cases i <;> rfl⟩

theorem traceNorm_rotate {A : Mat} (ha : A.IsHermitian) :
    traceNorm (rot A) = traceNorm A := by
  let U : Mat := ha.eigenvectorUnitary
  let e := rotateLabels
  have v : U.submatrix e id ∈ unitary Mat := by
    constructor
    · change (U.submatrix e id)ᴴ * _ = 1
      have h : Uᴴ * U = 1 := ha.eigenvectorUnitary.property.1
      rw [conjTranspose_submatrix,submatrix_mul_equiv,h]
      rfl
    · change _ * (U.submatrix e id)ᴴ = 1
      have h : U * Uᴴ = 1 := ha.eigenvectorUnitary.property.2
      rw [conjTranspose_submatrix,← submatrix_mul _ _ e id e Function.bijective_id,h,
        submatrix_one_equiv]
  have eq : rot A = spectralMat ⟨_,v⟩ ha.eigenvalues := by
    let d := Matrix.diagonal fun i => (ha.eigenvalues i : ℂ)
    change A.submatrix e e = U.submatrix e id * d.submatrix id id * (U.submatrix e id)ᴴ
    rw [conjTranspose_submatrix,
      ← submatrix_mul U d e id id Function.bijective_id,
      ← submatrix_mul _ _ e id e Function.bijective_id]
    exact congrArg (fun B : Mat => B.submatrix e e) (spectral_rep ha)
  rw [eq,spectral_traceNorm]
  exact ((congrArg traceNorm (spectral_rep ha)).trans (spectral_traceNorm _ _)).symm

theorem weighted_rotate (τ : ℝ) (H : Mat) :
    weightedH τ (rot H)-1 = rot (weightedH τ H-1) := by
  have h (i) : wt τ 3 (cycle i)=wt τ 3 i := by fin_cases i <;> simp [cycle,wt]
  have f (i j) : cycle i = cycle j ↔ i = j := rotateLabels.injective.eq_iff
  ext i j : 2
  simp only [weightedH,scaled,rot,submatrix_apply,Matrix.sub_apply,mul_diagonal,diagonal_mul,
    h,Matrix.one_apply,f]

theorem functional_rotate {H : Mat} (hh : H.PosSemidef) (s τ : ℝ) :
    functional s τ (rot H) = functional s τ H := by
  have q : (weightedH τ H - 1).IsHermitian := by
    refine IsHermitian.sub ?_ isHermitian_one
    change (weightedH τ H)ᴴ = _
    simp only [weightedH,conjTranspose_mul,scaled_herm,hh.isHermitian.eq,Matrix.mul_assoc]
  have r : rawScore (rot H)=rawScore H := by
    have h := raw_gauge hh rotateLabels (fun _ => 1) (by simp)
    simp [gauge,diagonal_one] at h
    exact h
  rw [functional,functional,r,tailCost,tailCost,weighted_rotate,traceNorm_rotate q]

end
end Birrell.Decode
