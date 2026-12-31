module

public import Birrell.PairModel
public import Birrell.PairComponent
public import Birrell.ExWin

/-! Exact loss minima at the binary ceiling, with a single common
four-dimensional alphabet attaining all the displayed fixed-pair values. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Few
open Matrix MeasureTheory Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

open PerInput (outputs)
variable {ν : Budget} {e c p l : ℝ}

/-- The same optimal alphabet and binary observables work for every
pair of selected labels and both budget conventions. -/
theorem joint_witness (lo : 0 ≤ e) (hi : e ≤ 1/2) :
    ∃ (ρ : Fin 4 → M 4 4) (P : M 4 4) (O : Fin 3 → M 4 4),
      (∀ i, Density (ρ i)) ∧ IsStarProjection P ∧ P.rank = 2 ∧
      (∀ j, BinaryObservable (O j)) ∧ (∀ i, 1-(P*ρ i).trace.re = e) ∧
      paperCost P ρ = e ∧ success O ρ = R e ∧
      (∀ i j, i ≠ j → ∃ D, Selected i j D ∧ matchLoss ρ D = L2 e) := by
  let z := Real.sqrt (1/3)
  have hz : z^2 = 1/3 := Real.sq_sqrt (by norm_num)
  obtain ⟨A,P,hn,hp,hr,hc,hg,_,h⟩ := witness_linear (x:=z) (y:=z) (z:=z)
    lo hi (by linarith)
  obtain ⟨O,ho,hs⟩ := win lo hi hn hg (fun j => by
    rw [h,show ![z,z,z] j=z by fin_cases j <;> rfl,hz];ring)
  have hρ i := (letters4_pure hn i).1
  refine ⟨letters4 A,P,O,hρ,hp,hr,ho,fun i => ?_,full_cost hc,hs,?_⟩
  · rw [hc]
    ring
  · have ha : slack e (paperCost P (letters4 A)) (success O (letters4 A)) = 0 := by
      rw [hs,full_cost hc]
      simp [slack]
    intro i j hij
    obtain ⟨D,hd,hl⟩ := (fixed_pair lo hi hρ hp hr ho ha hij).1
    exact ⟨D,hd,hl.symm⟩

theorem realised (ν : Budget) (lo : 0 ≤ e) (hi : e ≤ 1/2) :
    run ν 1 e e (R e) (L1 e) ∧ run ν 2 e e (R e) (L2 e) := by
  obtain ⟨ρ,P,O,hρ,hp,hr,ho,ha,hc,hs,h⟩ := joint_witness lo hi
  obtain ⟨D,hd,hl⟩ := h 0 1 (by decide)
  exact ⟨⟨4,ρ,P,O,_,hρ,hp,hr,ho,one_exists 4 0,fun _ i => (ha i).le,hc.symm,hs.symm,
      (one_loss hρ (one_exists 4 0)).symm⟩,
    ⟨4,ρ,P,O,D,hρ,hp,hr,ho,selected_outputs hd,fun _ i => (ha i).le,hc.symm,hs.symm,hl.symm⟩⟩

theorem run.lower (h : run ν 2 e c p l) (lo : 0 ≤ e) (hi : e ≤ 1/2)
    (hz : slack e c p = 0) : L2 e ≤ l := by
  obtain ⟨d,ρ,P,O,D,hρ,hp,hr,ho,hd,_,rfl,rfl,rfl⟩ := h
  exact (component_min lo hi hρ hp hr ho hz).2 ⟨D,hd,rfl⟩

theorem two_lower (h : scheme ν 2 e (R e) l) (lo : 0 ≤ e) (hi : e ≤ 1/2) :
    L2 e ≤ l := by
  obtain ⟨Ω,m,μ,hμ,a,b,z,ia,ib,iz,ht,bd,eq,rfl⟩ := h
  have hz := tight_ae lo hi ia ib ht bd eq
  have lower : ∀ᵐ w ∂μ, L2 e ≤ z w :=
    (ht.and hz).mono fun _ hw => hw.1.lower lo hi hw.2
  simpa using integral_mono_ae (integrable_const (L2 e)) iz lower

theorem one_ceiling (ν : Budget) (lo : 0 ≤ e) (hi : e ≤ 1/2) :
    atCeiling ν 1 e = {1} := by
  ext l
  constructor
  · exact fun h => constant_one h
  · intro h
    rw [show l = 1 from h]
    exact (realised ν lo hi).1.single le_rfl

theorem one_minimum (ν : Budget) (lo : 0 ≤ e) (hi : e ≤ 1/2) :
    IsLeast (atCeiling ν 1 e) (L1 e) := by
  rw [one_ceiling ν lo hi,L1]
  exact ⟨rfl,fun _ a => le_of_eq (Eq.symm a)⟩

theorem two_minimum (ν : Budget) (lo : 0 ≤ e) (hi : e ≤ 1/2) :
    IsLeast (atCeiling ν 2 e) (L2 e) :=
  ⟨(realised ν lo hi).2.single le_rfl,fun _ h => two_lower h lo hi⟩

theorem perfect_iff (ν : Budget) (lo : 0 ≤ e) (hi : e ≤ 1/2) :
    0 ∈ atCeiling ν 2 e ↔ e = 1/2 := by
  constructor
  · intro h
    exact hi.eq_or_lt.resolve_right fun lt => (L2_pos lo lt).not_ge ((two_minimum ν lo hi).2 h)
  · rintro rfl
    exact L2_zero ▸ (two_minimum ν lo hi).1

end
end Birrell.Decode.Few
