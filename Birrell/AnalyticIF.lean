module

public import Birrell.CubicInverse

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Filter Topology
noncomputable section

/-- Analyticity and the two local inverse identities, with the derivative
presented as a continuous linear equivalence. -/
theorem analytic_inverse {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : E → E} {x : E} {A : E ≃L[ℝ] E} (ha : AnalyticAt ℝ f x)
    (hd : HasStrictFDerivAt f (A : E →L[ℝ] E) x) :
    ∃ g : E → E, AnalyticAt ℝ g (f x) ∧
      (∀ᶠ y in 𝓝 (f x), f (g y) = y) ∧ (∀ᶠ z in 𝓝 x, g (f z) = z) := by
  let R := hd.toOpenPartialHomeomorph f
  have hx : x ∈ R.source := hd.mem_toOpenPartialHomeomorph_source
  refine ⟨R.symm, R.analyticAt_symm' hx ha (i := A) hd.hasFDerivAt.fderiv, ?_, ?_⟩
  · filter_upwards [R.open_target.mem_nhds (R.map_source hx)] with y hy
    exact R.right_inv hy
  · filter_upwards [R.open_source.mem_nhds hx] with z hz
    exact R.left_inv hz

end
end Birrell.Decode
