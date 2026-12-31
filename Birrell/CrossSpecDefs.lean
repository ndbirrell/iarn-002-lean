module

public import Birrell.CrossLink

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Cross
noncomputable section

/-- The two uncoupled modes and the two eigenvalues of the weighted block. -/
def weightedLevels (B V U ω : ℝ) : Fin 4 → ℝ :=
  Cost.levels (3-B-V) V ((B+ω)/2) (Real.sqrt (((B-ω)/2)^2+ω*U^2))

end
end Birrell.Decode.Cross

