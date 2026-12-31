module

public import Birrell.StabDraw
public import Birrell.StabMetric

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

open MeasureTheory Filter Topology

/-- One fixed seed, with leakage c, three signed responses v and conditional
mean error N. The operator P and all three readouts are held fixed in the
spectral draws. In the cap model the bound applies to each original density
matrix, before refining. -/
def refinedSeed (ν : Budget) (k : ℕ) (e c : ℝ) (v : Fin 3 → ℝ) (N : ℝ) : Prop :=
  ∃ (d n : ℕ) (ρ : Fin 4 → M d d) (P : M d d) (O : Fin 3 → M d d)
    (s : SpectralDraw ρ n) (r : (Fin 4 → Fin n) → ℝ),
    (∀ i, Density (ρ i)) ∧ IsStarProjection P ∧ P.rank = 2 ∧
    (∀ j, BinaryObservable (O j)) ∧ (ν = .cap → ∀ i, 1-(P*ρ i).trace.re ≤ e) ∧
    (∀ x, tupleError k e (s.tuple x) (r x)) ∧
    c = paperCost P ρ ∧ v = response (withPrior ρ) O ∧ N = ∑ x, s.weight x * r x

/-- All observed triples of the two budget models. The seed distribution
may be arbitrary and the finite dimension may vary with the seed. The
three responses and cost are integrable. For the conditional error only
measurability is needed, since the estimate will prove integrability. -/
def refinedLaw (ν : Budget) (k : ℕ) (e : ℝ) (v : Fin 3 → ℝ) (N : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
    (c : Ω → ℝ) (b : Ω → Fin 3 → ℝ) (u : Ω → ℝ),
    Integrable c μ ∧ (∀ j, Integrable (fun w => b w j) μ) ∧ AEStronglyMeasurable u μ ∧
    (∀ᵐ w ∂μ, refinedSeed ν k e (c w) (b w) (u w)) ∧
    (ν = .mean → (∫ w,c w ∂μ) ≤ e) ∧ v = avg μ b ∧ N = ∫ w,u w ∂μ

variable {ν : Budget} {k : ℕ} {e c N : ℝ} {v : Fin 3 → ℝ}

theorem refinedSeed.cap (h : refinedSeed .cap k e c v N) : c ≤ e := by
  obtain ⟨_,_,ρ,P,_,_,_,_,_,_,_,bd,_,rfl,_⟩ := h
  rw [paperCost,Matrix.mul_sum,trace_sum,Complex.re_sum]
  simp [Fin.sum_univ_four]
  linarith [bd rfl 0,bd rfl 1,bd rfl 2,bd rfl 3]

theorem refinedSeed.nonneg (h : refinedSeed ν k e c v N) : 0 ≤ N := by
  obtain ⟨_,_,_,_,_,s,_,_,_,_,_,_,u,_,_,rfl⟩ := h
  exact Finset.sum_nonneg fun x _ => mul_nonneg (s.weight_nonneg x) (u x).nonneg

theorem refinedSeed.single (h : refinedSeed ν k e c v N) (hc : c ≤ e) :
    refinedLaw ν k e v N := by
  refine ⟨Unit,⊤,Measure.dirac (),inferInstance,fun _ => c,fun _ => v,fun _ => N,
    integrable_const _,fun _ => integrable_const _,aestronglyMeasurable_const,
    Eventually.of_forall fun _ => h,fun _ => ?_,?_,?_⟩
  · simpa using hc
  · funext j; simp [avg]
  · simp

/-- A spectral refinement and ordered Gram parameters exist for every
finite-dimensional admissible seed, including spectral ties. -/
theorem refinement_exists {d : ℕ} {ρ : Fin 4 → M d d} {P : M d d} {O : Fin 3 → M d d}
    (hρ : ∀ i, Density (ρ i)) (hp : IsStarProjection P) (hr : P.rank=2)
    (ho : ∀ j, BinaryObservable (O j))
    (cap : ν = .cap → ∀ i, 1-(P*ρ i).trace.re ≤ e) (k : ℕ) :
    ∃ u, refinedSeed ν k e (paperCost P ρ) (response (withPrior ρ) O) u := by
  obtain ⟨s⟩ := SpectralDraw.exists_draw hρ
  choose r h using fun x => tupleError_exists k e (s.normalized x)
  exact ⟨_,d,d,ρ,P,O,s,r,hρ,hp,hr,ho,cap,h,rfl,rfl,rfl⟩

/-- A constant must work at every budget in the specified interval
and for every distribution of the refined seeds. -/
def admissibleStability (ν : Budget) (E K : ℝ) : Prop :=
  ∀ e : ℝ, 0 ≤ e → e ≤ E → ∀ (b : Fin 3 → ℝ) (u : ℝ),
    refinedLaw ν 1 e b u → u ≤ K * stabilityDeficit e b

def optimalStability (ν : Budget) (E : ℝ) :=
  sInf {K : ℝ | admissibleStability ν E K}

end
end Birrell.Decode
