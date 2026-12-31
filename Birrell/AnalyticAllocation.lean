module

public import Birrell.AnalyticEstimate
public import Birrell.AnalyticExcess

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.LemmaFive
open Filter Topology
open scoped ContDiff
noncomputable section


variable {m : Model .mean} (b : Branch m)

/-- The coefficient is uniform even as the finite penalty varies. -/
theorem Branch.excess_estimate :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ δ in 𝓝 (0:ℝ), 0 < δ → ∀ γ : ℝ, 0 < γ →
      |excess (b.physical (δ,lam γ)) - 3*γ*δ/(19*(alpha .mean + 3*γ))| ≤ M * δ^2 := by
  obtain ⟨B,hB,u⟩ := excess_branch
  obtain ⟨K,hK,a⟩ := b.expansion
  obtain ⟨L,hL,e⟩ := strip_bound b.physical (fun _ ht => (b.regular ht).self_of_nhds.2.1)
  let A := max K L
  have ha : 0 < A := lt_max_of_lt_left hK
  refine ⟨B*(A^2+A),by positivity,?_⟩
  filter_upwards [a,e,b.small u,b.band] with δ o k j r
  intro hd γ hg
  have h := (compactify hg).1
  have hr := (r _ h).self_of_nhds.2.2.2.2.1
  have hx := congrArg Prod.fst hr
  change (b.physical (δ,lam γ)).1 = (b.g (δ,lam γ)).1 at hx
  have hy : off3 (b.physical (δ,lam γ)) = (b.g (δ,lam γ)).2.1 :=
    congrArg (fun z : Triple => z.2.1) hr
  have d : ‖b.g (δ,lam γ) - δ • speed .mean (lam γ)‖ ≤ A * δ^2 :=
    (o _ h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  apply j _ h δ γ A hd hg ha
  · have c := k _ h
    rw [b.physical0 h,abs_of_pos hd] at c
    exact c.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hd.le)
  · rw [hx,← speed_eq .mean hg]
    have z := (norm_fst_le _).trans d
    change |(b.g (δ,lam γ)).1 - δ*(-shift .mean * speedY .mean (lam γ))| ≤ _ at z
    convert z using 2
    ring
  · rw [hy,← speed_eq .mean hg]
    exact (norm_fst_le _).trans ((norm_snd_le _).trans d)

def Allocation (p : Triple) (δ γ : ℝ) : Prop :=
  ∃ c : Choice .mean (critical-δ),
    fullGram c.z.1 = gram3 p ∧ IsGreatest (attainable .mean .three (critical-δ) γ) (c.value γ) ∧
    paperCost J (letters4 c.z.1) = critical-δ ∧
    1-(J*letters4 c.z.1 3).trace.re - (critical-δ) = excess p ∧
    ∀ i : Fin 4, i ≠ 3 → 1-(J*letters4 c.z.1 i).trace.re = critical-δ-excess p/3

theorem Branch.allocation :
    ∀ᶠ δ in 𝓝 (0:ℝ), 0 < δ → ∀ γ : ℝ, 0 < γ →
      Allocation (b.physical (δ,lam γ)) δ γ := by
  filter_upwards [b.small excess_physical,b.optimal,b.band] with δ u o r
  intro hd γ hg
  have h := (compactify hg).1
  obtain ⟨c,q,s,l,p,d,f⟩ := u _ h _ (b.cost (r _ h).self_of_nhds)
  obtain ⟨x,_,sx,lx,_,opt⟩ := (o hd γ hg).1
  have e : c.value γ = x.value γ := by rw [Choice.value,Choice.value,s,l,sx,lx]
  exact ⟨c,q,e.symm ▸ opt,p,d,f⟩

end
end Birrell.Decode.LemmaFive
