module

public import Birrell.ExCyclic

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

local notation "Sq" => M 4 4

/-- Loss obstruction for the symmetrized measurement. Positive
definiteness is only needed here to transport the split back to a POVM. -/
theorem Split.obstruction {H : Sq} {Y : Fin 4 → Sq} (h : Split H 3 Y)
    (hc : cyclic H) (hd : ∀ i,H i i=1) (hu : IsUnit H.det) :
    cyclicLoss (H 0 1).re (H 0 1).im ≤ diagLoss Y := by
  have ps : H.PosSemidef := by
    rw [← h.sum]
    exact Matrix.posSemidef_sum _ (fun i _ => h.pos i)
  let A := (1/2:ℂ) • CFC.sqrt H
  have x : (2:ℂ) • A=CFC.sqrt H := by unfold A;rw [smul_smul]; norm_num
  have gram : fullGram A = H := by
    rw [fullGram]
    unfold A
    rw [conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,sqrt_gram ps,smul_smul,smul_smul]
    norm_num
  have a : WeightedFour A := by
    rw [diag_weighted]
    intro i
    have t : (4:ℂ)*(Aᴴ*A) i i=1 := by
      rw [← smul_eq_mul,← Matrix.smul_apply]; exact (congrArg (fun X : Sq => X i i) gram).trans (hd i)
    linear_combination t/4
  have inv : IsUnit ((2:ℂ) • A).det := by
    rw [x]
    rw [← sqrt_gram ps,Matrix.det_mul] at hu
    exact isUnit_of_mul_isUnit_right hu
  have hy : Split (fullGram A) 3 Y := by rw [gram];exact h
  obtain ⟨D,d,dm,dy⟩ := hy.realize inv
  let O : Fin 3 → Sq := fun _ => 0
  have ho (j) : BinaryObservable (O j) := ⟨isHermitian_zero,by simp [O]⟩
  have l : diagLoss (pieces A D) = matchLoss (letters4 A) D :=
    (measurement_split (A,O,D) ⟨a,ho,d⟩ 3 dm).2
  rw [dy] at l
  rw [l,← gram]
  exact cyclic_lower a (by rw [gram]; exact hc) d dm

/-- After normalizing a component, it suffices to bound the scalar
cyclic objective on a convex full-rank region. -/
theorem scalar_support {e γ V s τ : ℝ} {z : Data} (hz : z ∈ feasible) (hg : 0 ≤ γ)
    (F : Sq → ℝ) (U : Set Sq)
    (place : ∀ m, z.2.2 m = 0 →
      ∃ (p : Equiv.Perm (Fin 4)) (u : Fin 4 → ℂ), p 3=m ∧ (∀ i,star (u i)*u i=1) ∧
        gauge p u (fullGram z.1) ∈ U ∧
        pureScore z.1 z.2.1 - s*charge J (letters4 z.1) τ m ≤ F (gauge p u (fullGram z.1)))
    (rotU : ∀ H ∈ U, rot H ∈ U) (rotF : ∀ H ∈ U, F (rot H)=F H)
    (cf : ConcaveOn ℝ U F)
    (full : ∀ H ∈ U, (∀ i, H i i=1) ∧ IsUnit H.det)
    (bound : ∀ H ∈ U, cyclic H →
      F H - γ*cyclicLoss (H 0 1).re (H 0 1).im ≤ V-s*e) :
    supports e γ V s τ z := by
  refine support_from_orbit hz F U place (orbit_of_concavity rotU rotF cf) ?_
  intro H h hc Y hy
  have v := (full H h)
  linarith [bound H h hc,mul_le_mul_of_nonneg_left (hy.obstruction hc v.1 v.2) hg]

end
end Birrell.Decode
