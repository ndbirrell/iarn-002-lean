module

public import Birrell.ExBase
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! Smoothness of the principal square root along PSD inputs at full rank.
The derivative of squaring is invertible by diagonalizing the positive root. -/

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

local notation "Mat" => M 4 4

theorem sylvester_kernel {B X : Mat} (h : B.PosDef)
    (hx : B*X + X*B = 0) : X = 0 := by
  let V : Mat := h.1.eigenvectorUnitary
  have v : V*Vᴴ=1 := h.1.eigenvectorUnitary.property.2
  let D := Matrix.diagonal (fun i => (h.1.eigenvalues i : ℂ))
  have e : Vᴴ*B*V = D := spectral_diag h.1
  have l : Vᴴ*B = D*Vᴴ := by rw [← e,Matrix.mul_assoc _ V,v,Matrix.mul_one]
  have r : B*V = V*D := by rw [← e,← Matrix.mul_assoc,← Matrix.mul_assoc,v,Matrix.one_mul]
  have z : D*(Vᴴ*X*V)+(Vᴴ*X*V)*D=0 := by
    have a := congrArg (fun Y : Mat => Vᴴ*Y*V) hx
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_zero,Matrix.zero_mul,
      ← Matrix.mul_assoc Vᴴ B X,l] at a
    simp only [Matrix.mul_assoc] at a ⊢
    rw [r] at a
    exact a
  have u : Vᴴ*X*V=0 := by
    ext i j : 2
    have a := congrArg (fun Y : Mat => Y i j) z
    simp only [D,Matrix.add_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.zero_apply] at a
    rw [mul_comm _ (↑(h.1.eigenvalues j) : ℂ),← add_mul] at a
    have nz : (↑(h.1.eigenvalues i) : ℂ)+↑(h.1.eigenvalues j) ≠ 0 := by
      rw [← Complex.ofReal_add]
      exact Complex.ofReal_ne_zero.mpr (add_pos (h.eigenvalues_pos i) (h.eigenvalues_pos j)).ne'
    exact (mul_eq_zero.mp a).resolve_left nz
  have w := congrArg (fun Y : Mat => V*Y*Vᴴ) u
  change V*(Vᴴ*X*V)*Vᴴ = V*0*Vᴴ at w
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,v,Matrix.one_mul,Matrix.mul_assoc,v,Matrix.mul_one,Matrix.mul_zero,Matrix.zero_mul] at w
  exact w

theorem square_regular {B : Mat} (h : B.PosDef) :
    ∃ D : Mat ≃L[ℝ] Mat, HasFDerivAt (fun X : Mat => X*X) (D : Mat →L[ℝ] Mat) B := by
  let I := ContinuousLinearMap.id ℝ Mat
  let L : Mat →L[ℝ] Mat := B • I + MulOpposite.op B • I
  have d : HasFDerivAt (fun X : Mat => X*X) L B :=
    (hasFDerivAt_id (𝕜:=ℝ) B).mul' (hasFDerivAt_id (𝕜:=ℝ) B)
  have hi : Function.Injective L.toLinearMap := by
    apply (injective_iff_map_eq_zero _).2
    intro X hx
    exact sylvester_kernel h hx
  have b := LinearMap.injective_iff_surjective (f:=L.toLinearMap) |>.mp hi
  let D := LinearEquiv.ofBijective L.toLinearMap ⟨hi,b⟩
  exact ⟨D.toContinuousLinearEquiv,d⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → Mat} {x : E}

theorem sqrt_smooth (hf : ContDiffAt ℝ 2 f x) (hp : (f x).PosDef)
    (hn : ∀ᶠ y in 𝓝 x, (f y).PosSemidef) :
    ContDiffAt ℝ 2 (fun y => CFC.sqrt (f y)) x := by
  let B := CFC.sqrt (f x)
  have ps : B.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have b : B*B=f x := CFC.sqrt_mul_sqrt_self _ hp.posSemidef.nonneg
  have hu : IsUnit (B*B) := b.symm ▸ hp.isUnit
  have pp : B.PosDef := ps.posDef_iff_isUnit.mpr (isUnit_of_mul_isUnit_right hu)
  obtain ⟨D,hd⟩ := square_regular pp
  let sqr := fun Z : Mat => Z*Z
  have sm : ContDiffAt ℝ 2 sqr B := contDiffAt_id.mul contDiffAt_id
  have nz : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  let g := sm.localInverse hd nz
  have gc : ContDiffAt ℝ 2 g (f x) := by
    rw [← b]
    exact sm.to_localInverse hd nz
  have tf : Tendsto f (𝓝 x) (𝓝[{Y : Mat | 0 ≤ Y}] f x) :=
    tendsto_nhdsWithin_iff.mpr ⟨hf.continuousAt,hn.mono fun _ h => h.nonneg⟩
  have ts : Tendsto (fun y => CFC.sqrt (f y)) (𝓝 x) (𝓝 B) :=
    (CFC.continuousOn_sqrt (f x) hp.posSemidef.nonneg).tendsto.comp tf
  have iv : ∀ᶠ Z in 𝓝 B, g (sqr Z)=Z :=
    (sm.hasStrictFDerivAt hd nz).eventually_left_inverse
  apply (gc.comp x hf).congr_of_eventuallyEq
  filter_upwards [hn,ts.eventually iv] with y hy ey
  unfold sqr at ey
  rw [CFC.sqrt_mul_sqrt_self _ hy.nonneg] at ey
  exact ey.symm

theorem norm_smooth (hf : ContDiffAt ℝ 2 f x) (hp : IsUnit (f x).det) :
    ContDiffAt ℝ 2 (fun y => traceNorm (f y)) x := by
  let starL : Mat →ₗ[ℝ] Mat :=
    { toFun := Matrix.conjTranspose
      map_add' := Matrix.conjTranspose_add
      map_smul' := fun r X => by simp }
  let tr : Mat →ₗ[ℝ] ℝ :=
    { toFun := fun X => X.trace.re
      map_add' := fun A B => by simp
      map_smul' := fun r X => by simp }
  have ds : ContDiffAt ℝ 2 (fun y => (f y)ᴴ) x :=
    starL.toContinuousLinearMap.contDiff.contDiffAt.comp x hf
  have hu := (Matrix.isUnit_iff_isUnit_det _).mpr hp
  have p : ((f x)ᴴ * f x).PosDef :=
    (posSemidef_conjTranspose_mul_self _).posDef_iff_isUnit.mpr
      (((Matrix.isUnit_conjTranspose _).mpr hu).mul hu)
  have a := sqrt_smooth (ds.mul hf) p (Eventually.of_forall fun y =>
    posSemidef_conjTranspose_mul_self (f y))
  exact tr.toContinuousLinearMap.contDiff.contDiffAt.comp x a

end
end Birrell.Decode
