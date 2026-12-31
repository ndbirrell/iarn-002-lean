module

public import Birrell.ClassCycUpper
public import Birrell.ClassCycFourier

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

omit [DecidableEq ι] in
theorem FlatBasis.spectrum {X : Matrix ι (Fin 3) ℂ} {F : M 3 3} {s : Fin 3 → ℝ}
    (h : FlatBasis X F s) : Xᴴ*X = spectralMat ⟨F,h.unit⟩ s := by
  have u : F*Fᴴ=1 := h.unit.2
  change Xᴴ*X = F*Matrix.diagonal (fun i => (s i:ℂ))*Fᴴ
  rw [← h.gram,conjTranspose_mul,← Matrix.mul_assoc F,
    ← Matrix.mul_assoc F,u,Matrix.one_mul,Matrix.mul_assoc Xᴴ,
    Matrix.mul_assoc X, u, Matrix.mul_one]

/-- Paper 1, Lemma 3 for any flat eigenbasis of the triple. -/
theorem lemma3_flat {X : Matrix ι (Fin 3) ℂ} {F : M 3 3} {s : Fin 3 → ℝ}
    (h : FlatBasis X F s) (hs : Antitone s) :
    IsLeast {l : ℝ | ∃ D : Fin 3 → Mat, ThreePOVM D ∧ exclusionSum X D = l}
      ((max (Real.sqrt (s 0)-Real.sqrt (s 1)-Real.sqrt (s 2)) 0)^2/3) := by
  refine ⟨exclusion_attains h hs,?_⟩
  rintro _ ⟨D,p,rfl⟩
  exact exclusion_lower h p

/-- Paper 1, Lemma 3. The columns are unit vectors with circulant Gram.
The sorted spectrum is supplied by an explicit unitary diagonalization.
The loss is a sum, with no averaging of the three conditional errors. -/
theorem lemma3 (X : Col)
    (hd : ∀ i, (Xᴴ*X) i i = 1)
    (rot : ∀ i j : Fin 3, (Xᴴ*X) (i+1) (j+1) = (Xᴴ*X) i j) :
    ∃ (s : Fin 3 → ℝ) (V : unitary Sq), Antitone s ∧ (∀ i, 0 ≤ s i) ∧
      Xᴴ*X = spectralMat V s ∧
      IsLeast {l : ℝ | ∃ D : Fin 3 → Mat, ThreePOVM D ∧ exclusionSum X D = l}
        ((max (Real.sqrt (s 0)-Real.sqrt (s 1)-Real.sqrt (s 2)) 0)^2/3) := by
  obtain ⟨F,s,o,h⟩ := flat_circulant X hd rot
  exact ⟨s,⟨F,h.unit⟩,o,h.nn,h.spectrum,lemma3_flat h o⟩

end
end Birrell.Decode.Classify

