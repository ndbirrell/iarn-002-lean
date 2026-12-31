module

public import Birrell.CubicRegion

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

open Filter Topology

/-- A larger comparison constant can be used on the same neighbourhood.
The comparison point will be chosen only after fixing this constant. -/
theorem ComparisonRegion.enlarge {v : Budget} {A M : ℝ} {p : Triple}
    (h : ComparisonRegion v A p) (ha : A ≤ M) : ComparisonRegion v M p := by
  refine ⟨h.optimizer,?_,h.feasible⟩
  intro δ hd c z
  have q := h.bounds δ hd c z
  have e := mul_le_mul_of_nonneg_right ha hd.le
  have b := mul_le_mul_of_nonneg_right e (binary_nonneg v p.1 (off3 p))
  have k := mul_le_mul_of_nonneg_left e (mul_pos kappa_pos hd).le
  constructor
  · linarith only [q.lower,b]
  · linarith only [q.upper,b]
  · linarith only [q.left,k]
  · linarith only [q.right,k]

theorem common_comparison :
    ∃ M : ℝ, 0 < M ∧ ∀ v : Budget, ∀ᶠ p in 𝓝 contact, ComparisonRegion v M p := by
  obtain ⟨a,ha,u⟩ := comparison_region .mean
  obtain ⟨b,_,w⟩ := comparison_region .cap
  refine ⟨max a b,lt_max_of_lt_left ha,?_⟩
  intro v
  cases v with
  | mean => exact u.mono (fun _ h => h.enlarge (le_max_left _ _))
  | cap => exact w.mono (fun _ h => h.enlarge (le_max_right _ _))

/-- Lower comparison at the physical optimizer. Upper comparison at
the exact minimizer of the quadratic model with the displacement increased.
The latter is lifted to the original physical budget before comparison. -/
theorem comparison_pair {v : Budget} {δ γ M : ℝ} {p : Triple}
    (hd : 0 < δ) (small : δ < 1/216) (he : δ < critical)
    (hg : 0 < γ) (hm : 0 < M) (hu : M*δ ≤ 1)
    (hp : ComparisonRegion v M p) (cost : costFor v p=critical-δ)
    {c : Choice v (critical-δ)} (val : c.value γ=profit γ p)
    (opt : IsGreatest (attainable v .three (critical-δ) γ) (c.value γ))
    (lift : ∀ x y : ℝ, ‖(x,y,δ)‖ ≤ 40000*δ →
      ∃ z : Triple, ComparisonRegion v M z ∧ costFor v z=critical-δ ∧
        z.1=x ∧ off3 z=y ∧ CyclicBounds v z δ (M*δ)) :
    nearForm v δ γ (M*δ) (R (critical-δ)-c.value γ) := by
  have q : optimizedGap v (critical-δ) γ = R (critical-δ)-profit γ p := by
    rw [optimizedGap,optimum,opt.csSup_eq,val]
  have b := hp.bounds δ hd cost (hp.optimizer δ γ hd small he hg cost q)
  constructor
  · refine ⟨p.1,off3 p,R (costFor v p)-score3 p,amplitude p.1 p.2.1,?_,b.lower,b.left⟩
    rw [← gap_at_point,cost,val]
  · let y := branchY v γ (δ*(1+M*δ))
    let x := -shift v*y
    obtain ⟨z,hz,hc,hx,hy,w⟩ := lift x y (comparison_size v hg hd (mul_pos hm hd).le hu)
    obtain ⟨d,vd⟩ := hz.feasible _ hc
    have sup := opt.2 (d.member γ)
    rw [vd] at sup
    refine ⟨R (costFor v z)-score3 z,amplitude z.1 z.2.1,?_,?_,?_⟩
    · rw [← gap_at_point,hc]
      exact sub_le_sub_left sup _
    · have a := w.upper
      rw [hx,hy] at a
      exact a
    · have a := w.right
      rw [hy] at a
      exact a

end
end Birrell.Decode
