module

public import Birrell.BrLossPhases

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Classify
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.Frobenius
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "Col" => Matrix ι (Fin 3) ℂ
local notation "Mat" => Matrix ι ι ℂ
local notation "Sq" => M 3 3
set_option maxHeartbeats 1800000

/-- The three effects sum to the identity on the original space. -/
def ThreePOVM (D : Fin 3 → Mat) := (∀ i, (D i).PosSemidef) ∧ ∑ i, D i = 1

/-- Sum of the conditional probabilities of naming the input. -/
def exclusionSum (X : Col) (D : Fin 3 → Mat) := ∑ i, ((Xᴴ * D i * X) i i).re

def triLoss (s : Fin 3 → ℝ) :=
  (max (Real.sqrt (s 0) - Real.sqrt (s 1) - Real.sqrt (s 2)) 0)^2/3

/-- Flat unitary eigenbasis. The order of the modes is specified separately. -/
structure FlatBasis (X : Col) (F : Sq) (s : Fin 3 → ℝ) : Prop where
  unit : F ∈ unitary Sq
  flat : ∀ i j, F i j * star (F i j) = 1/3
  gram : (X * F)ᴴ * (X * F) = Matrix.diagonal (fun i => (s i : ℂ))

variable {D : Fin 3 → Matrix ι ι ℂ} {X : Matrix ι (Fin 3) ℂ} {F : M 3 3} {s : Fin 3 → ℝ}

omit [DecidableEq ι] in
theorem FlatBasis.nn (h : FlatBasis X F s) (j : Fin 3) : 0 ≤ s j := by
  have p := posSemidef_conjTranspose_mul_self (X*F)
  rw [h.gram] at p
  exact Complex.zero_le_real.mp (posSemidef_diagonal_iff.mp p j)

private def emit (D : Fin 3 → Mat) (X : Col) : Col :=
  Matrix.of fun i j => (CFC.sqrt (D j) * X) i j

private theorem emit_add (D : Fin 3 → Mat) (X Y : Col) :
    emit D (X+Y) = emit D X + emit D Y := by
  ext i j : 2
  simp [emit,Matrix.mul_add]

private theorem emit_sq (hd : ThreePOVM D) (X : Col) :
    ‖emit D X‖ ^ 2 = exclusionSum X D := by
  have d : (↑‖emit D X‖ ^ 2 : ℂ) = ∑ i, (Xᴴ * D i * X) i i := by
    refine Eq.trans (Matrix.frobenius_norm_sq_eq_trace (emit D X)) ?_
    rw [trace_mul_comm,Matrix.trace]
    apply Finset.sum_congr rfl
    intro i _
    have p : (CFC.sqrt (D i)).PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
    have e : (CFC.sqrt (D i)*X)ᴴ * (CFC.sqrt (D i)*X) = Xᴴ*D i*X := by
      rw [conjTranspose_mul,p.isHermitian.eq,← Matrix.mul_assoc,
        Matrix.mul_assoc Xᴴ,CFC.sqrt_mul_sqrt_self _ (hd.1 i).nonneg]
    rw [← e]
    rw [Matrix.diag_apply,Matrix.mul_apply,Matrix.mul_apply]
    rfl
  rw [← Complex.ofReal_pow] at d
  simpa only [exclusionSum,Complex.re_sum,Complex.ofReal_re] using congrArg Complex.re d

private def pick (k : Fin 3) : Sq := Matrix.single k k 1

private theorem pick_sum : pick 0 + pick 1 + pick 2 = 1 := by
  ext i j : 2
  fin_cases i <;> fin_cases j <;> norm_num [pick,Matrix.single,Matrix.one_apply]

private theorem mode_len (h : FlatBasis X F s) (hd : ThreePOVM D) (k : Fin 3) :
    ‖emit D (X*F*pick k*Fᴴ)‖^2 = s k / 3 := by
  rw [emit_sq hd,exclusionSum]
  let W := X*F
  have each (i : Fin 3) :
      ((W*pick k*Fᴴ)ᴴ*D i*(W*pick k*Fᴴ)) i i =
      (Wᴴ * D i * W) k k * (1/3:ℂ) := by
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
        show (pick k)ᴴ = pick k by simp [pick]]
    have assoc : F*(pick k*Wᴴ)*D i*(W*pick k*Fᴴ) =
        F*pick k*(Wᴴ*D i*W)*pick k*Fᴴ := by simp only [Matrix.mul_assoc]
    rw [assoc]
    generalize Wᴴ*D i*W = Z
    have flat : F i k * starRingEnd ℂ (F i k) = 1/3 := h.flat i k
    rw [one_div] at flat
    fin_cases k <;> simp [pick,Matrix.mul_apply,Matrix.single,Fin.sum_univ_three] <;>
      rw [mul_comm (F _ _) (Z _ _), mul_assoc,← flat] <;> rfl
  have e : ∑ i, (Wᴴ * D i * W) k k = (s k:ℂ) := by
    rw [← Matrix.sum_apply,← Matrix.sum_mul,← Matrix.mul_sum,hd.2,Matrix.mul_one]
    change ((X*F)ᴴ*(X*F)) k k = _
    rw [h.gram,diagonal_apply_eq]
  change (∑ i, (((W*pick k*Fᴴ)ᴴ*D i*(W*pick k*Fᴴ)) i i).re) = _
  rw [← Complex.re_sum]
  simp only [each,← Finset.sum_mul,e]
  simp
  ring

theorem exclusion_lower (h : FlatBasis X F s) (hd : ThreePOVM D) :
    triLoss s ≤ exclusionSum X D := by
  rw [← emit_sq hd]
  let Y := fun k => emit D (X*F*pick k*Fᴴ)
  have sum : Y 0+Y 1+Y 2 = emit D X := by
    unfold Y
    rw [← emit_add,← emit_add,← Matrix.add_mul,← Matrix.add_mul,
      ← Matrix.mul_add,← Matrix.mul_add,pick_sum,Matrix.mul_one,Matrix.mul_assoc,
      show F*Fᴴ = 1 from h.unit.2,Matrix.mul_one]
  refine three_lengths (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (mode_len h hd 0) (mode_len h hd 1) (mode_len h hd 2) ?_
  have a := norm_sub_le (Y 0 + Y 1 + Y 2) (Y 2)
  have b := norm_sub_le (Y 0 + Y 1) (Y 1)
  rw [add_sub_cancel_right,sum] at a
  rw [add_sub_cancel_right] at b
  change ‖Y 0‖ ≤ ‖emit D X‖ + ‖Y 1‖ + ‖Y 2‖
  linarith

end
end Birrell.Decode.Classify

