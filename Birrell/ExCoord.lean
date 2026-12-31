module

public import Birrell.ExCentral

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
open Tilt

theorem variable_entries (v s p c d : ℂ) (a b : ℝ → ℂ) (i j : Fin 4) :
    (∀ r, X v s p (a r) (b r) c d i j=X v s p (a 0) (b 0) c d i j) ∨
    (∃ u : ℂ, ∀ r, X v s p (a r) (b r) c d i j=u*a r) ∨
    (∃ u : ℂ, ∀ r, X v s p (a r) (b r) c d i j=u*b r) := by
  fin_cases i <;> fin_cases j
  · left;intro r;simp [X]
  · refine .inr (.inl ⟨s/2,fun r => ?_⟩);simp [X];ring
  · refine .inr (.inl ⟨s*(v-1)/4,fun r => ?_⟩);simp [X];ring
  · refine .inr (.inl ⟨s*(-v-1)/4,fun r => ?_⟩);simp [X];ring
  · left;intro r;simp [X]
  · refine .inr (.inr ⟨s/2,fun r => ?_⟩);simp [X];ring
  · refine .inr (.inr ⟨s/2,fun r => ?_⟩);simp [X];ring
  · refine .inr (.inr ⟨s/2,fun r => ?_⟩);simp [X];ring
  all_goals left;intro r;simp [X]


theorem tilt_coord (e : ℝ) (i j : Fin 4) :
    (∀ r, family e r i j=family e 0 i j) ∨
    (∃ c : ℂ, ∀ r, family e r i j=c*↑(Real.sqrt (2*(1-e)-r))) ∨
    (∃ c : ℂ, ∀ r, family e r i j=c*↑(Real.sqrt (1-e+r))) := by
  exact variable_entries v3 s3 ↑(Real.sqrt (1-e)) ↑(Real.sqrt e) ↑(Real.sqrt (2*e))
    (fun r => ↑(Real.sqrt (2*(1-e)-r))) (fun r => ↑(Real.sqrt (1-e+r))) i j

end
end Birrell.Decode
