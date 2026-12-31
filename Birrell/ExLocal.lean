module

public import Birrell.ExUniform
public import Birrell.ExTube
public import Birrell.ExSharp
public import Birrell.ExContact
public import Birrell.ExWeights

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

open Filter Topology

/-- Coordinates use the last label as the omitted one. In particular
the cyclic Gram condition refers to the three labels actually tested. -/
def cycle : Fin 4 → Fin 4 := ![1,2,0,3]

def cyclic (H : M 4 4) : Prop := ∀ i j, H (cycle i) (cycle j) = H i j

/-- One physical pure ensemble and readouts in the fixed plane coordinates. -/
structure Choice (v : Budget) (e : ℝ) where
  z : Data
  ok : z ∈ feasible
  omitted : z.2.2 3 = 0
  symmetry : cyclic (fullGram z.1)
  cost : paperCost J (letters4 z.1) = e
  cap : v = .cap → ∀ i, 1 - (J*letters4 z.1 i).trace.re ≤ e

namespace Choice
variable {v : Budget} {e : ℝ}

def value (c : Choice v e) (γ : ℝ) := pureScore c.z.1 c.z.2.1 - γ*loss c.z

theorem realizes (c : Choice v e) : strategy v .three e (pureScore c.z.1 c.z.2.1) (loss c.z) := by
  apply trial.single (c:=e) _ le_rfl
  refine ⟨4,letters4 c.z.1,J,c.z.2.1,c.z.2.2,
    fun i => (letters4_pure (diag_weighted.mp c.ok.1) i).1,
    J_proj,J_rank,c.ok.2.1,⟨c.ok.2.2.1,c.ok.2.2.2.1,fun _ => ⟨3,c.omitted⟩⟩,
    c.cap,c.cost.symm,?_,rfl⟩
  rw [success,letters4_prior];rfl

theorem member (c : Choice v e) (γ : ℝ) : c.value γ ∈ attainable v .three e γ :=
  ⟨_,_,c.realizes,rfl⟩

end Choice

theorem local_optimum {N : Set Data} (op : IsOpen N)
    (cover : ∀ z ∈ feasible, defect critical z=0 → z ∈ N) :
    ∃ W ∈ 𝓝 centre, ∀ (v : Budget) (e γ s τ : ℝ) (c : Choice v e),
      0 < γ → (e,c.value γ,s,τ) ∈ W → (v = .mean → τ=0) →
      (∀ z ∈ feasible, z ∈ N → supports e γ (c.value γ) s τ z) →
      IsGreatest (attainable v .three e γ) (c.value γ) ∧
      optimum v .three e γ = c.value γ := by
  have ev := local_to_global op cover
  refine ⟨_,ev,?_⟩
  intro v e γ s τ c hg hw hm inside
  have h : IsGreatest (attainable v .three e γ) (c.value γ) := by
    refine ⟨c.member γ,?_⟩
    rintro _ ⟨p,l,hp,rfl⟩
    exact hw γ hg.le v hm inside p l hp
  exact ⟨h,h.csSup_eq⟩

/-- Local input for the sharp asymptotic. These conditions concern a
neighborhood of the contact set. They do not refer to the global supremum.
The error estimates are needed at two points only. -/
def localData (N : Set Data) (M : ℝ) : Prop :=
  ∀ W ∈ 𝓝 centre, ∃ η : ℝ, 0 < η ∧ ∀ (v : Budget) (δ γ : ℝ), 0 < δ → δ < η → 0 < γ →
    ∃ (s τ : ℝ) (c : Choice v (critical-δ)),
      (critical-δ,c.value γ,s,τ) ∈ W ∧ (v = .mean → τ=0) ∧
      (∀ z ∈ feasible, z ∈ N → supports (critical-δ) γ (c.value γ) s τ z) ∧
      nearForm v δ γ (M*δ) (R (critical-δ)-c.value γ)

/-- Conditional reduction of the last two clauses of Theorem 3.
The neighborhood, radius and remainder constant have the same quantifier
order as in the paper, including arbitrarily small and large penalties. -/
theorem sharp_of_local {N : Set Data} (op : IsOpen N)
    (cover : ∀ z ∈ feasible, defect critical z=0 → z ∈ N)
    {M : ℝ} (hm : 0 ≤ M) (model : localData N M) :
    ∃ δ₀ B : ℝ, 0 < δ₀ ∧ 0 ≤ B ∧ ∀ (v : Budget) (δ γ : ℝ), 0 < δ → δ < δ₀ → 0 < γ →
      |optimizedGap v (critical-δ) γ - gapCoeff v γ * δ^2| ≤ B*(γ/(1+γ))*δ^3 ∧
      ∃ c : Choice v (critical-δ), IsGreatest (attainable v .three (critical-δ) γ) (c.value γ) := by
  obtain ⟨W,w,transfer⟩ := local_optimum op cover
  obtain ⟨η,hη,h⟩ := model W w
  refine ⟨min η (1/(1+M)),28*M,by positivity,by positivity,?_⟩
  intro v δ γ hd hu hg
  obtain ⟨u,l⟩ := lt_min_iff.mp hu
  obtain ⟨s,τ,c,p,wt,inside,q⟩ := h v δ γ hd u hg
  obtain ⟨best,val⟩ := transfer v _ γ s τ c hg p wt inside
  refine ⟨?_,c,best⟩
  rw [optimizedGap,val]
  exact cubic_transfer hg hd.le hm (by linarith [(lt_div_iff₀ (by positivity)).mp l]) q

end
end Birrell.Decode
