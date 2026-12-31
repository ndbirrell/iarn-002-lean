module

public import Birrell.PairBase
public import Birrell.AvgProtocol

/-! Use a natural number of output labels in the shared-seed model.
This agrees with Decode.strategy at both of its existing output limits. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Few
open Matrix MeasureTheory Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

open PerInput (outputs limit outputs_iff)
variable {n : ℕ} {ν : Budget} {e c p l : ℝ}

def run (ν : Budget) (n : ℕ) (e c p l : ℝ) : Prop :=
  ∃ (d : ℕ) (ρ : Fin 4 → M d d) (P : M d d) (O : Fin 3 → M d d) (D : Fin 4 → M d d),
    (∀ i, Density (ρ i)) ∧ IsStarProjection P ∧ P.rank = 2 ∧
    (∀ j, BinaryObservable (O j)) ∧ outputs n D ∧
    (ν = .cap → ∀ i, 1-(P*ρ i).trace.re ≤ e) ∧
    c = paperCost P ρ ∧ p = success O ρ ∧ l = matchLoss ρ D

/-- The selected labels, dimension and plane may depend on the shared seed.
Only the three scalar observations are required to be integrable. -/
def scheme (ν : Budget) (n : ℕ) (e p l : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
    (c u v : Ω → ℝ), Integrable c μ ∧ Integrable u μ ∧ Integrable v μ ∧
    (∀ᵐ w ∂μ, run ν n e (c w) (u w) (v w)) ∧
    (ν = .mean → (∫ w,c w ∂μ) ≤ e) ∧ p = (∫ w,u w ∂μ) ∧ l = ∫ w,v w ∂μ

def atCeiling (ν : Budget) (n : ℕ) (e : ℝ) := {l | scheme ν n e (R e) l}

theorem run_agrees (k : Count) : run ν (limit k) e c p l ↔ trial ν k e c p l := by
  simp only [run,trial,outputs_iff]

theorem scheme_agrees (k : Count) : scheme ν (limit k) e p l ↔ strategy ν k e p l := by
  simp only [scheme,strategy,run_agrees]

theorem run.forget (h : run ν n e c p l) : trial ν .four e c p l := by
  obtain ⟨d,ρ,P,O,D,hρ,hp,hr,ho,hd,hc,rfl,rfl,rfl⟩ := h
  exact ⟨d,ρ,P,O,D,hρ,hp,hr,ho,⟨hd.1,hd.2.1,by simp⟩,hc,rfl,rfl,rfl⟩

theorem scheme.forget (h : scheme ν n e p l) : strategy ν .four e p l := by
  obtain ⟨Ω,m,μ,hμ,c,u,v,ic,iu,iv,ht,hc,rfl,rfl⟩ := h
  exact ⟨Ω,m,μ,hμ,c,u,v,ic,iu,iv,ht.mono (fun _ a => a.forget),hc,rfl,rfl⟩

theorem run.single (h : run ν n e c p l) (hc : c ≤ e) : scheme ν n e p l := by
  refine ⟨Unit,⊤,Measure.dirac (),inferInstance,fun _ => c,fun _ => p,fun _ => l,
    integrable_const _,integrable_const _,integrable_const _,Eventually.of_forall fun _ => h,
    fun _ => ?_,?_,?_⟩ <;> simp [hc]

theorem ceiling (h : scheme ν n e p l) (lo : 0 ≤ e) (hi : e ≤ 1/2) : p ≤ R e :=
  h.forget.ceiling lo hi

theorem constant_one (h : scheme ν 1 e p l) : l = 1 := by
  obtain ⟨Ω,m,μ,hμ,c,u,v,_,_,_,ht,_,_,rfl⟩ := h
  have h1 : ∀ᵐ w ∂μ, v w = 1 := by
    filter_upwards [ht] with w hw
    obtain ⟨d,ρ,P,O,D,hρ,_,_,_,hd,_,_,_,hl⟩ := hw
    exact hl.trans (one_loss hρ hd)
  rw [integral_congr_ae (show v =ᵐ[μ] fun _ => 1 from h1)]
  simp

/-- At maximal binary success the nonnegative affine slack must vanish
almost surely, even if different components have different leakage costs. -/
theorem tight_ae {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a b z : Ω → ℝ} (lo : 0 ≤ e) (hi : e ≤ 1/2)
    (ia : Integrable a μ) (ib : Integrable b μ)
    (ht : ∀ᵐ w ∂μ, run ν n e (a w) (b w) (z w))
    (bd : ν = .mean → (∫ w,a w ∂μ) ≤ e) (eq : R e = ∫ w,b w ∂μ) :
    ∀ᵐ w ∂μ, slack e (a w) (b w) = 0 := by
  have hc : (∫ w,a w ∂μ) ≤ e := by
    cases ν with
    | mean => exact bd rfl
    | cap => simpa using integral_mono_ae ia (integrable_const e) (ht.mono fun _ t => t.forget.cap)
  have h : ∀ᵐ w ∂μ, 0 ≤ slack e (a w) (b w) :=
    ht.mono fun _ t => t.forget.base lo hi
  have i : Integrable (fun w => 12*C e*(R e-b w)) μ := ((integrable_const _).sub ib).const_mul _
  have j : Integrable (fun w => 8*(1-2*e)*(a w-e)) μ := (ia.sub (integrable_const _)).const_mul _
  have it : Integrable (fun w => slack e (a w) (b w)) μ := i.add j
  apply (integral_eq_zero_iff_of_nonneg_ae h it).mp
  apply le_antisymm _ (integral_nonneg_of_ae h)
  simp only [slack,integral_add i j,integral_const_mul,integral_sub (integrable_const _) ib,
    integral_sub ia (integrable_const _),integral_const,probReal_univ,one_smul,
    ← eq,sub_self,mul_zero,zero_add]
  exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr hc)

end
end Birrell.Decode.Few
