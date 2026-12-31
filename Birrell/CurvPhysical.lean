module

public import Birrell.CurvPerm

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

open Filter Topology
local notation "Mat" => M 4 4

theorem cost_le_charge {τ : ℝ} (hl : -1/3 < τ) (hr : τ < 1) {A : Mat}
    (ha : WeightedFour A) (htube : tube (weightedH τ (fullGram A))) :
    tailCost (weightedH τ (fullGram A)) ≤ charge J (letters4 A) τ 3 := by
  let w := wt τ 3
  let U := scaled w
  let B := A*U
  have nn (i) := (wt_pos hl hr 3 i).le
  have tr : (B*Bᴴ).trace=1 := by
    rw [trace_mul_comm]
    unfold B U
    rw [conjTranspose_mul,scaled_herm,← Matrix.mul_assoc,Matrix.mul_assoc (scaled w) Aᴴ A]
    simp only [Matrix.trace,diag_apply,scaled,mul_diagonal,
      diagonal_mul,diag_weighted.mp ha]
    have s (i) : (↑(Real.sqrt (w i)) : ℂ)*(1/4)*↑(Real.sqrt (w i))=↑(w i)/4 := by
      rw [mul_right_comm,← Complex.ofReal_mul,Real.mul_self_sqrt (nn i)]
      ring
    simp only [s,← Finset.sum_div,← Complex.ofReal_sum,w,wt_sum];norm_num
  obtain ⟨q,a,b,V,ho,he⟩ := ordered_scaled tr
  obtain ⟨T,ht,e,f⟩ := transport ho.nn he
  let Y := frame V (spec q a b)

  have eq : priorGram (weightedH τ (fullGram A)) = Bᴴ * B := by
    simp only [priorGram,weightedH,fullGram,B,U,w,Matrix.mul_smul,Matrix.smul_mul,smul_smul,
      conjTranspose_mul,scaled_herm,Matrix.mul_assoc]
    norm_num
  rw [tail_spec htube ho (eq.trans he)]
  exact (plane_bound ho ht J_proj J_rank.le e).1.trans_eq (scaled_cost hl hr 3 J A).symm

theorem relabel_charge (p : Equiv.Perm (Fin 4)) {u : Fin 4 → ℂ}
    (hu : ∀ i, star (u i)*u i=1) (A : Mat) (τ : ℝ) :
    charge J (letters4 (relabel p u A)) τ 3 = charge J (letters4 A) τ (p 3) := by
  simp only [charge,letters4_prior,relabel_outer p hu]
  rw [← Equiv.sum_comp p (fun i => wt τ (p 3) i * (J*colOuter A A i).trace.re)]
  simp [wt]

theorem physical_bound {z : Data} (hz : z ∈ feasible)
    {p : Equiv.Perm (Fin 4)} {u : Fin 4 → ℂ} (hu : ∀ i, star (u i)*u i=1)
    {s τ : ℝ} (hs : 0 ≤ s) (hl : -1/3 < τ) (hr : τ < 1)
    {H : Mat} (e : H = gauge p u (fullGram z.1)) (hd : ∀ i, H i i=1)
    (ht : tube (weightedH τ H)) :
    pureScore z.1 z.2.1 - s*charge J (letters4 z.1) τ (p 3) ≤ -functional s τ H := by
  let A := relabel p u z.1
  have eg : H = fullGram A := e.trans (relabel_gram _ _ _).symm
  have ha : WeightedFour A := by
    apply diag_weighted.mpr
    intro i
    specialize hd i
    rw [eg,fullGram,Matrix.smul_apply,smul_eq_mul] at hd
    linear_combination (1/4:ℂ)*hd
  have hc : tailCost (weightedH τ H) ≤ charge J (letters4 z.1) τ (p 3) := by
    rw [← relabel_charge p hu,eg]
    exact cost_le_charge hl hr ha (eg ▸ ht)
  have hp : (fullGram z.1).PosSemidef := by
    exact (posSemidef_conjTranspose_mul_self z.1).smul (by norm_num : (0:ℂ) ≤ 4)
  have hb : pureScore z.1 z.2.1 ≤ rawScore H := by
    rw [e,raw_gauge hp p u hu,raw_as_bias,pureScore]
    refine add_le_add le_rfl (div_le_div_of_nonneg_right (Finset.sum_le_sum ?_) (by norm_num))
    intro j _
    have t := cmp_bound (hz.2.1 j) (T:=(1:M 4 4)) (by simp) z.1 j
    rw [Matrix.one_mul] at t
    exact (le_abs_self _).trans t
  rw [functional,neg_sub]
  exact sub_le_sub hb (mul_le_mul_of_nonneg_left hc hs)

end
end Birrell.Decode
