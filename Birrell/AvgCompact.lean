module

public import Birrell.AvgBase
public import Birrell.MonitorDomain

/-! Compactness of the full bias vector, exclusion loss and four individual
leakages in fixed dimension, allowing arbitrary density matrices. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.PerInput
open Matrix Birrell.Monitor
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {d : ℕ}
private abbrev Effects (d : ℕ) := Fin 4 → M d d

private theorem compact_outputs (k : ℕ) : IsCompact {D : Effects d | outputs k D} := by
  have a : IsClosed {D : Effects d | ∀ i, (D i).PosSemidef} := by
    simp only [← Matrix.nonneg_iff_posSemidef]
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  have b : IsClosed {D : Effects d | (∑ i, D i) = 1} := isClosed_eq (by fun_prop) continuous_const
  have c : IsClosed {D : Effects d | ∃ s : Finset (Fin 4), s.card ≤ k ∧ ∀ i ∉ s, D i = 0} := by
    rw [Set.ofPred_exists]
    apply isClosed_iUnion_of_finite
    intro s
    by_cases hs : s.card ≤ k
    · simp only [hs,true_and]
      rw [Set.ofPred_forall]
      apply isClosed_iInter
      intro i
      by_cases hi : i ∈ s
      · simp [hi]
      · simp only [hi,not_false_eq_true,true_implies]
        exact isClosed_eq (continuous_apply i) continuous_const
    · simp [hs]
  apply (isCompact_closedBall (0 : Effects d) (d : ℝ)).of_isClosed_subset (a.inter (b.inter c))
  rintro D ⟨hd,hs,_⟩
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by positivity)]
  exact fun i => by simpa using povm_bound hd hs i

private theorem compact_binary (d : ℕ) : IsCompact {A : M d d | BinaryObservable A} := by
  have h : IsClosed {A : M d d | A.IsHermitian} :=
    isClosed_eq continuous_id.matrix_conjTranspose continuous_id
  apply (isCompact_closedBall (0 : M d d) 1).of_isClosed_subset
    (h.inter (isClosed_le continuous_id.norm continuous_const))
  exact fun _ ha => by simpa [Metric.mem_closedBall] using ha.2

private theorem compact_array {X : Type} [TopologicalSpace X] {p : X → Prop}
    (h : IsCompact {x | p x}) (n : ℕ) : IsCompact {y : Fin n → X | ∀ i, p (y i)} := by
  have eq : {y : Fin n → X | ∀ i, p (y i)} = Set.univ.pi (fun _ => {x | p x}) := by
    ext; simp [Set.mem_pi]
  rw [eq]
  exact isCompact_univ_pi fun _ => h

private abbrev Domain (d : ℕ) := (Fin 4 → M d d) × M d d × (Fin 3 → M d d) × Effects d

private def readout (x : Domain d) : Outcome :=
  (leaks x.2.1 x.1,response (withPrior x.1) x.2.2.1,matchLoss x.1 x.2.2.2)

private theorem continuous_readout : Continuous (readout (d := d)) := by
  unfold readout
  refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)
  · apply continuous_pi
    intro i
    unfold leaks
    fun_prop
  · apply continuous_pi
    intro j
    have h : Continuous (fun x : Domain d => walsh (withPrior x.1) j) := by
      fin_cases j <;> simp [walsh,withPrior] <;> fun_prop
    exact Complex.continuous_re.comp ((show Continuous (fun x : Domain d => x.2.2.1 j)
      by fun_prop).mul h).matrix_trace
  · unfold matchLoss
    fun_prop

theorem compact_records (d k : ℕ) : IsCompact (records d k) := by
  have eq : records d k = readout ''
      ({ρ : Fin 4 → M d d | ∀ i, Density (ρ i)} ×ˢ projections d 2 ×ˢ
       {O : Fin 3 → M d d | ∀ j, BinaryObservable (O j)} ×ˢ {D : Effects d | outputs k D}) := by
    ext z
    constructor
    · rintro ⟨ρ,P,O,D,hρ,hp,hr,ho,hd,rfl⟩
      exact ⟨(ρ,P,O,D),⟨hρ,⟨hp,hr⟩,ho,hd⟩,rfl⟩
    · rintro ⟨⟨ρ,P,O,D⟩,⟨hρ,⟨hp,hr⟩,ho,hd⟩,rfl⟩
      exact ⟨ρ,P,O,D,hρ,hp,hr,ho,hd,rfl⟩
  rw [eq]
  exact ((compact_array (compact_densities d) 4).prod ((compact_projections d 2).prod
    ((compact_array (compact_binary d) 3).prod (compact_outputs k)))).image continuous_readout

end
end Birrell.Decode.PerInput
