module

public import Birrell.CrossSpecFan

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Cross
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

local notation "Mat" => M 4 4
set_option maxHeartbeats 2500000

open Cost

private theorem plane_exists_or_zero {z w t : ℝ} (hw : 0 ≤ w) (ht : t^2 = z^2+w^2) :
    ∃ a b : ℝ, a^2+b^2=1 ∧ z*a+w*b=t*a ∧ w*a-z*b=t*b := by
  rcases hw.eq_or_lt with h | h
  · rw [← h] at ht ⊢
    have e : (t-z)*(t+z)=0 := by linarith
    rcases mul_eq_zero.mp e with h|h
    · exact ⟨1,0,by norm_num,by linarith,by ring⟩
    · exact ⟨0,1,by norm_num,by ring,by linarith⟩
  exact plane_exists h ht

private def scale (ω : ℝ) : Mat :=
  Matrix.diagonal (fun i => if i=3 then ((Real.sqrt ω:ℝ):ℂ) else 1)

variable {B V U ω : ℝ}

private theorem scale_gram (B V U : ℝ) (ho : 0 ≤ ω) :
    (scale ω)ᴴ * gram3 (point B V U) * scale ω =
      cyclicMat 1 (point B V U).1 (point B V U).2.1 (Real.sqrt ω*(point B V U).2.2) ω := by
  have h : (Real.sqrt ω:ℂ)^2 = ω := by exact_mod_cast Real.sq_sqrt ho
  ext i j : 2
  simp only [scale,diagonal_conjTranspose,Matrix.mul_diagonal,Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;>
    simp [gram3,chart,replicate3,cyclicMat]
  all_goals first | ring1 | linear_combination h

private theorem weighted_spectral (B V : ℝ) (hu : 0 ≤ U) (ho : 0 ≤ ω) :
    ∃ Q : unitary Mat, (scale ω)ᴴ * gram3 (point B V U) * scale ω =
      spectralMat Q (weightedLevels B V U ω) := by
  let p := point B V U
  let x := p.1
  let y := p.2.1
  let r := Real.sqrt ω*p.2.2
  let c := (B+ω)/2
  let z := (B-ω)/2
  let t := Real.sqrt (z^2+ω*U^2)
  have ht : t^2 = z^2+ω*U^2 := Real.sq_sqrt (by positivity)
  have hw : 0 ≤ Real.sqrt ω*U := by positivity
  have eq : t^2 = z^2+(Real.sqrt ω*U)^2 := by rw [mul_pow,Real.sq_sqrt ho,ht]
  obtain ⟨a,b,e,f,g⟩ := plane_exists_or_zero hw eq
  let Q : unitary Mat := ⟨base,base_unitary⟩ * ⟨_,plane_unitary e⟩
  obtain ⟨hA,hB,hV,hU⟩ := modes B V U
  have hz : 1+2*x=c+z := by rw [show 1+2*x = B from hB]; unfold c z; ring
  have hl : ω=c-z := by unfold c z; ring
  have hr : d*r=Real.sqrt ω*U := by
    change d * (Real.sqrt ω*p.2.2) = _
    rw [mul_left_comm,show d*p.2.2=U from hU]
  have st : cyclicMat 1 x y r ω * (Q:Mat) =
      (Q:Mat) * Matrix.diagonal (fun i => (weightedLevels B V U ω i:ℂ)) := by
    change cyclicMat 1 x y r ω * (base * plane a b) = (base * plane a b) * _
    rw [← Matrix.mul_assoc,transform,Matrix.mul_assoc,show 1-x+d*y=3-B-V from hA,
      show 1-x-d*y=V from hV,hz,hr]
    have hl' := plane_diag f g (3-B-V) V c
    rw [← hl] at hl'
    rw [hl',← Matrix.mul_assoc]
    rfl
  refine ⟨Q,?_⟩
  rw [scale_gram B V U ho]
  have un : (Q:Mat)*(Q:Mat)ᴴ=1 := Q.property.2
  change cyclicMat 1 x y r ω =
    (Q:Mat) * Matrix.diagonal (fun i => (weightedLevels B V U ω i:ℂ)) * _
  rw [← st,Matrix.mul_assoc,un,Matrix.mul_one]

private theorem residual_trace (B V U : ℝ) (ho : 0 ≤ ω) (X : Mat) :
    ((scale ω)ᴴ * gram3 (point B V U) * scale ω - (scale ω)ᴴ * X * scale ω).trace.re =
      ∑ k : Fin 4, (if k=3 then ω else 1) * (1-(X k k).re) := by
  rw [← Matrix.sub_mul,← Matrix.mul_sub,Matrix.trace,Complex.re_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  by_cases hi : i=3
  · simp [scale,gram3,hi,chart_diag,Complex.mul_re,Complex.mul_im]
    linarith only [congrArg (fun z : ℝ => z*(1-(X 3 3).re)) (Real.sq_sqrt ho)]
  · simp [scale,gram3,hi,chart_diag]

/-- Weighted Ky Fan bound on leakage from a plane, allowing zero weight
on the omitted letter and a singular Gram matrix. The in-plane Gram matrix
can come from a realization in any dimension. -/
theorem weighted_leak {X : M 4 4} (hu : 0 ≤ U) (ho : 0 ≤ ω)
    (hx : X.PosSemidef) (hr : X.rank ≤ 2) (hle : X ≤ gram3 (point B V U)) :
    (∀ i, 0 ≤ weightedLevels B V U ω i) ∧
    ∃ i j : Fin 4, i ≠ j ∧ weightedLevels B V U ω i + weightedLevels B V U ω j ≤
      ∑ k : Fin 4, (if k=3 then ω else 1) * (1-(X k k).re) := by
  obtain ⟨Q,hq⟩ := weighted_spectral B V hu ho
  let Y := (scale ω)ᴴ * X * scale ω
  have hy : Y.PosSemidef := hx.conjTranspose_mul_mul_same _
  have ry : Y.rank ≤ 2 := (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans hr)
  have ly : Y ≤ spectralMat Q (weightedLevels B V U ω) := by
    rw [← hq]
    have p := ((sub_nonneg.mpr hle).posSemidef.conjTranspose_mul_mul_same (scale ω)).nonneg
    rw [Matrix.mul_sub,Matrix.sub_mul] at p
    exact sub_nonneg.mp p
  have h := pair_residual hy ry ly
  rw [← hq,show Y = (scale ω)ᴴ * X * scale ω from rfl,residual_trace B V U ho] at h
  exact h

end
end Birrell.Decode.Cross

