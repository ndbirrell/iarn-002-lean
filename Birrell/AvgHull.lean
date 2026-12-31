module

public import Birrell.AvgObservations
public import Birrell.AvgCompact
public import Birrell.AvgSix

/-! Recover observable laws without measurable choices of matrices or of the
four individual costs from a seed's reported mean cost. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.PerInput
open Matrix MeasureTheory Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {n : ℕ} {e l : ℝ} {v : Bias} {z : Outcome}

def hull (n : ℕ) := convexHull ℝ (records 6 n)

theorem compact_hull (n : ℕ) : IsCompact (hull n) :=
  Monitor.compact_hull (compact_records 6 n)

theorem convex_hull (n : ℕ) : Convex ℝ (hull n) := convex_convexHull _ _

theorem play_mem (h : z ∈ plays n) : z ∈ hull n := by
  obtain ⟨_,hd⟩ := (plays_iff n).mp h
  exact lift_record hd

/-- The full law, including every expected leakage and signed bias, has an
exact finite-dimensional representation. -/
theorem law_iff : law (plays n) z ↔ z ∈ hull n := by
  constructor
  · rintro ⟨Ω,m,μ,hμ,f,hi,hf,rfl⟩
    exact (convex_hull n).integral_mem (compact_hull n).isClosed
      (hf.mono fun _ h => play_mem h) hi
  · intro h
    obtain ⟨μ,hμ,hi,hf,he⟩ := Att.hull_law h
    exact ⟨_,_,μ,hμ,fun x => x,hi,hf.mono (fun _ hz => (plays_iff n).mpr ⟨6,hz⟩),he⟩

theorem equalized_play (h : z ∈ plays n) : equalize z ∈ hull n :=
  law_iff.mp ((law_iff.mpr (play_mem h)).equalized (plays_stable n))

/-- A mean-budget strategy need only report one integrable cost per seed.
Equality of the four expected leakages holds at that very cost, with no slack. -/
theorem equalized_integral {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {c : Ω → ℝ} {b : Ω → Bias} {u : Ω → ℝ}
    (ic : Integrable c μ) (ib : ∀ j, Integrable (fun w => b w j) μ)
    (iu : Integrable u μ)
    (h : ∀ᵐ w ∂μ, ∃ t, (t,b w,u w) ∈ plays n ∧ cost t = c w) :
    (fun _ => ∫ w,c w ∂μ, avg μ b, ∫ w,u w ∂μ) ∈ hull n := by
  let a : Ω → Leakage := fun w _ => c w
  have ia : Integrable a μ := Integrable.of_eval fun _ => ic
  have iv : Integrable b μ := Integrable.of_eval ib
  have law' : ∀ᵐ w ∂μ, (a w,b w,u w) ∈ hull n := by
    filter_upwards [h] with w hw
    obtain ⟨t,ht,he⟩ := hw
    have hm := equalized_play ht
    change (fun _ => cost t,b w,u w) ∈ hull n at hm
    rw [he] at hm
    exact hm
  have r := (convex_hull n).integral_mem (compact_hull n).isClosed law'
    (ia.prodMk (iv.prodMk iu))
  have ha : (fun _ : Fin 4 => ∫ w,c w ∂μ) = ∫ w,a w ∂μ := by
    funext i
    exact (eval_integral ia.eval i).symm
  rw [ha,avg_integral iv]
  rwa [integral_pair ia (iv.prodMk iu),integral_pair iv iu] at r

theorem mean_iff_uniform :
    meanBudget n e v l ↔ ∃ c ≤ e, law (plays n) (fun _ => c,v,l) := by
  constructor
  · rintro ⟨Ω,m,μ,hμ,c,b,u,ic,ib,iu,hw,hc,rfl,rfl⟩
    exact ⟨_,hc,law_iff.mpr (equalized_integral ic ib iu hw)⟩
  · intro h
    exact meanBudget_of_mean ((uniform_region n).mpr h)

/-- Paper 1, the two conventions with expectations over the shared seed. -/
theorem equivalence : inputBudget n e v l ↔ meanBudget n e v l := by
  rw [input_iff,averaged_iff (plays_stable n),mean_iff_uniform,uniform_region]

theorem region_eq (n : ℕ) (e : ℝ) :
    {z : Bias × ℝ | inputBudget n e z.1 z.2} =
    {z : Bias × ℝ | meanBudget n e z.1 z.2} := by
  ext z
  exact equivalence

/-- Carathéodory in four leakage, three bias and one loss coordinates. -/
theorem finite_form (h : law (plays n) z) :
    ∃ m ≤ 9, ∃ (w : Fin m → ℝ) (a : Fin m → Outcome),
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ i, a i ∈ records 6 n) ∧
      ∑ i, w i • a i = z := by
  have b := law_iff.mp h
  rw [hull,Monitor.finite_hull] at b
  simp only [Set.mem_iUnion,exists_prop] at b
  obtain ⟨m,hm,⟨w,a⟩,⟨⟨hw,hs⟩,ha⟩,he⟩ := b
  refine ⟨m,?_,w,a,hw,hs,ha,he⟩
  simp [Outcome,Leakage,Bias,Module.finrank_prod] at hm
  omega

theorem finite_equalized (h : meanBudget n e v l) :
    ∃ c ≤ e, ∃ m ≤ 9, ∃ (w : Fin m → ℝ) (a : Fin m → Outcome),
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ i, a i ∈ records 6 n) ∧
      ∑ i, w i • a i = (fun _ => c,v,l) := by
  obtain ⟨c,hc,hl⟩ := mean_iff_uniform.mp h
  exact ⟨c,hc,finite_form hl⟩

end
end Birrell.Decode.PerInput
