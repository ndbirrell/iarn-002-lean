module

public import Birrell.CrossFamily

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Cross
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

/-- The remaining box estimate in Appendix C after discarding the high
mean-cost and large-mode tails. The dummy variable h vanishes for caps. -/
def Covered (cap : Bool) : Prop :=
  ∀ (B V U h : ℝ) (W : M 4 4), fullGram W = gram3 (point B V U) →
    0.33 ≤ B → B ≤ 2.4 → 0 ≤ V → 0 ≤ 3-B-V → 0 ≤ h →
    (if cap then V ≤ 3*0.0027809 ∧ h=0 ∧ capLink B (3*0.0027809-V) 0.0027809 ≤ U
      else V ≤ 0.268 ∧ h ≤ 0.268 ∧ meanLink B h ≤ U) →
    score3 (point B V U) - loss3 (3-B-V) B V / 5 +
      (if cap then 0 else 1.413396*(0.0027489-(V+h)/4)) ≤ 0.78867508

end
end Birrell.Decode.Cross
