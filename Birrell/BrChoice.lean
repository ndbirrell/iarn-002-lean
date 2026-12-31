module

public import Birrell.BrRealize
public import Birrell.BrLossLift
public import Birrell.BrBias

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

open Filter Topology
local notation "Mat" => M 4 4

theorem realize_cyclic (v : Budget) :
    ∀ᶠ p in 𝓝 contact, ∀ e, costFor v p = e → ∃ c : Choice v e,
      fullGram c.z.1 = gram3 p ∧ pureScore c.z.1 c.z.2.1 = score3 p ∧
      loss c.z = penalty3 p ∧
      (v = .cap → ∀ i, 1-(J * letters4 c.z.1 i).trace.re = e) := by
  filter_upwards [realize_cost v,cyclic_attains] with p cost read
  rintro _ rfl
  obtain ⟨A,a,g,r,cap⟩ := cost
  obtain ⟨D,d,h,l⟩ := read A g
  choose O ho using column_sign A
  have w : pureScore A O=score3 p := by
    rw [score3,← g,raw_as_bias,pureScore]
    have f : response (pureLetters A) O=bias A := funext (fun j => (ho j).optimal)
    rw [f]
  exact ⟨⟨(A,O,D),⟨a,fun j => (ho j).observable,d⟩,h,by
    change cyclic (fullGram A);rw [g];exact cyclic_chart p,r,fun hv i => (cap hv i).le⟩,
    g,w,l,cap⟩

theorem cyclic_value (v : Budget) :
    ∀ᶠ p in 𝓝 contact, ∀ e, costFor v p = e → ∃ c : Choice v e, ∀ γ,
      c.value γ = score3 p - γ * penalty3 p := by
  filter_upwards [realize_cyclic v] with p hp
  intro e he
  obtain ⟨c,_,b,l,_⟩ := hp e he
  exact ⟨c,fun γ => by rw [Choice.value,b,l]⟩

end
end Birrell.Decode
