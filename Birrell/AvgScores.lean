module

public import Birrell.AvgHull

/-! Exact correspondence with the scalar mean-cost model used for Paper 1's
optimisation theorems. The scalar strategy need only report cost, success
probability and loss as integrable random variables. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.PerInput
open Matrix MeasureTheory Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {n : ℕ} {k : Count} {c e p l : ℝ} {v : Bias}

theorem seed_mean :
    (∃ t, (t,v,l) ∈ plays n ∧ cost t = c) ↔
    ∃ (d : ℕ) (ρ : Fin 4 → M d d) (P : M d d) (O : Fin 3 → M d d) (D : Fin 4 → M d d),
      (∀ i, Density (ρ i)) ∧ IsStarProjection P ∧ P.rank = 2 ∧
      (∀ j, BinaryObservable (O j)) ∧ outputs n D ∧ c = paperCost P ρ ∧
      v = response (withPrior ρ) O ∧ l = matchLoss ρ D := by
  constructor
  · rintro ⟨t,⟨d,ρ,P,O,D,hρ,hp,hr,ho,hd,hz⟩,rfl⟩
    simp only [Prod.mk.injEq] at hz
    exact ⟨d,ρ,P,O,D,hρ,hp,hr,ho,hd,by rw [hz.1,cost_leaks],hz.2⟩
  · rintro ⟨d,ρ,P,O,D,hρ,hp,hr,ho,hd,rfl,rfl,rfl⟩
    exact ⟨_,⟨d,ρ,P,O,D,hρ,hp,hr,ho,hd,rfl⟩,cost_leaks P ρ⟩

theorem trial_iff :
    trial .mean k e c p l ↔
      ∃ v, (∃ t, (t,v,l) ∈ plays (limit k) ∧ cost t = c) ∧ p = probability v := by
  simp only [seed_mean,outputs_iff]
  constructor
  · rintro ⟨d,ρ,P,O,D,hρ,hp,hr,ho,hd,_,rfl,rfl,rfl⟩
    exact ⟨_,⟨d,ρ,P,O,D,hρ,hp,hr,ho,hd,rfl,rfl,rfl⟩,rfl⟩
  · rintro ⟨_,⟨d,ρ,P,O,D,hρ,hp,hr,ho,hd,rfl,rfl,rfl⟩,rfl⟩
    exact ⟨d,ρ,P,O,D,hρ,hp,hr,ho,hd,by simp,rfl,rfl,rfl⟩

theorem to_strategy (h : meanBudget (limit k) e v l) :
    strategy .mean k e (probability v) l := by
  obtain ⟨Ω,m,μ,hμ,c,b,u,ic,ib,iu,hw,hc,rfl,rfl⟩ := h
  have hb : Integrable b μ := Integrable.of_eval ib
  obtain ⟨ip,hp⟩ := integral_probability hb
  exact ⟨Ω,m,μ,hμ,c,fun w => probability (b w),u,ic,ip,iu,
    hw.mono (fun w ht => trial_iff.mpr ⟨b w,ht,rfl⟩),fun _ => hc,
    by rw [avg_integral hb,hp],rfl⟩

/-- The three coordinates observed in Decode.strategy. -/
def report (z : Outcome) : ℝ × ℝ × ℝ :=
  (cost z.1,probability z.2.1,z.2.2)

theorem compact_reports (n : ℕ) : IsCompact (report '' hull n) :=
  (compact_hull n).image (by unfold report cost probability;fun_prop)

theorem convex_reports (n : ℕ) : Convex ℝ (report '' hull n) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b ha hb hab
  refine ⟨_,convex_hull n hx hy ha hb hab,Prod.ext ?_ (Prod.ext ?_ rfl)⟩
  · change cost (a • x.1 + b • y.1) = a * cost x.1 + b * cost y.1
    simp only [cost,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum]
    ring
  · change probability (a • x.2.1 + b • y.2.1) = a * probability x.2.1 + b * probability y.2.1
    simp only [probability,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum]
    linarith

theorem from_strategy (h : strategy .mean k e p l) :
    ∃ v, meanBudget (limit k) e v l ∧ p = probability v := by
  obtain ⟨Ω,m,μ,hμ,c,u,w,ic,iu,iw,ht,hc,rfl,rfl⟩ := h
  have hm : ∀ᵐ x ∂μ, (c x,u x,w x) ∈ report '' hull (limit k) := by
    filter_upwards [ht] with x hx
    obtain ⟨b,⟨t,hp,he⟩,hb⟩ := trial_iff.mp hx
    exact ⟨(t,b,w x),play_mem hp,Prod.ext he (Prod.ext hb.symm rfl)⟩
  have hv := (convex_reports _).integral_mem (compact_reports _).isClosed hm
    (ic.prodMk (iu.prodMk iw))
  rw [integral_pair ic (iu.prodMk iw),integral_pair iu iw] at hv
  obtain ⟨⟨t,b,z⟩,hz,he⟩ := hv
  simp only [report,Prod.mk.injEq] at he
  refine ⟨b,meanBudget_of_mean ⟨t,?_,he.1.trans_le (hc rfl)⟩,he.2.1.symm⟩
  rw [← he.2.2]
  exact law_iff.mpr hz

/-- Every scalar strategy in the existing model has a full-bias realisation
with equal expected leakage per input. Conversely any input-wise strategy
attains its reported success and loss in the existing model. -/
theorem strategy_iff :
    strategy .mean k e p l ↔ ∃ v, inputBudget (limit k) e v l ∧ p = probability v := by
  simp only [equivalence]
  constructor
  · exact from_strategy
  · rintro ⟨v,hv,rfl⟩
    exact to_strategy hv

end
end Birrell.Decode.PerInput
