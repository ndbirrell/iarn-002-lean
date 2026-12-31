module

public import Birrell.BrChoice
import all Birrell.BrLossLift

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Cross
open Matrix Triple
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
local notation "Sq" => M 4 4

def loss3 (A B V : ℝ) := (max (|Real.sqrt A-Real.sqrt B|-Real.sqrt V) 0)^2/3

private theorem phase_pair {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    (hca : c ≤ a) (hcb : c ≤ b) :
    ∃ u q v : ℂ, star u*u=↑(a^2) ∧ star q*q=↑(b^2) ∧ star v*v=↑(c^2) ∧
      u+q+v=↑(max (|a-b|-c) 0) := by
  rcases le_total b a with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact loss_phases hb hc h hca
  · obtain ⟨q,u,v,hq,hu,hv,s⟩ := loss_phases ha hc h hcb
    refine ⟨u,q,v,hu,hq,hv,?_⟩
    rw [add_comm u q,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h),s]

variable {p : Triple} {W : Sq} {A B V : ℝ}

theorem loss_attained (hw : fullGram W = gram3 p)
    (ea : 1-p.1+Real.sqrt 3*p.2.1 = A) (eb : 1+2*p.1 = B) (ev : 1-p.1-Real.sqrt 3*p.2.1 = V)
    (ha : 0 < A) (hb : 0 < B) (hv : 0 ≤ V) (va : V ≤ A) (vb : V ≤ B) :
    ∃ D : Fin 4 → Sq, NullExclusion D ∧ D 3=0 ∧ matchLoss (letters4 W) D = loss3 A B V := by
  obtain ⟨u,q,w,hu,hq,hw',s⟩ := phase_pair (Real.sqrt_pos.mpr ha) (Real.sqrt_pos.mpr hb)
    (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt va) (Real.sqrt_le_sqrt vb)
  rw [Real.sq_sqrt ha.le] at hu
  rw [Real.sq_sqrt hb.le] at hq
  rw [Real.sq_sqrt hv] at hw'
  have h : cyclic (fullGram W) := by rw [hw]; exact cyclic_chart _
  have hd : ∀ i,fullGram W i i=1 := by rw [hw]; exact chart_diag _
  have wa : WeightedFour W := by
    apply diag_weighted.mpr
    intro i
    specialize hd i
    rw [fullGram,Matrix.smul_apply,smul_eq_mul] at hd
    linear_combination (1/4:ℂ)*hd
  have r : (fullGram W 0 1).re=p.1 := by simp [hw,gram3,chart,replicate3]
  have j : (fullGram W 0 1).im=p.2.1 := by simp [hw,gram3,chart,replicate3]
  obtain ⟨Y,g,z,d⟩ := loss_factor h (by rw [hw];exact chart_herm _) hd
    (u:=u) (q:=q) (v:=w) (by rw [r,j,ea];exact hu) (by rw [r,eb];exact hq)
    (by rw [r,j,ev];exact hw')
  simp only [s] at d
  exact loss_lift wa g z d

/- The alternative mode ordering, using the same three flashes
as in `cyclic_lower`, with the constant mode first. -/
open scoped Matrix.Norms.Frobenius in
private theorem constant_lower {L : Sq} (ha : WeightedFour L) (h : cyclic (fullGram L))
    {D : Fin 4 → Sq} (hd : NullExclusion D) (hm : D 3=0) :
    let x := (fullGram L 0 1).re
    let y := (fullGram L 0 1).im
    (max (Real.sqrt (1+2*x)-Real.sqrt (1-x+Real.sqrt 3*y)-Real.sqrt (1-x-Real.sqrt 3*y))
      0)^2/3 ≤ matchLoss (letters4 L) D := by
  let X := (2:ℂ) • L
  have hx : Xᴴ*X=fullGram L := by
    simp only [X,fullGram,conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    norm_num
  have hh : (fullGram L).IsHermitian := hx ▸ (posSemidef_conjTranspose_mul_self X).isHermitian
  have ht (i) : fullGram L i i=1 := by
    rw [fullGram,Matrix.smul_apply,diag_weighted.mp ha,smul_eq_mul];norm_num
  intro x y
  obtain ⟨U,Q,Z,hu,hq,hz,sum,eu,eq,ez⟩ := cyclic_modes
  have us : ‖flashes D (X*U)‖ ^2 = (1-x+Real.sqrt 3*y)/3 := by
    apply hu.len hd hm X
    rw [hx,mode_value h hh ht hu (t:=1) (by simpa using eu)]
    dsimp [x,y];ring_nf
  have qs : ‖flashes D (X*Q)‖ ^2 = (1+2*x)/3 := by
    apply hq.len hd hm X
    rw [hx,mode_value h hh ht hq (t:=0) (by simpa using eq)]
    simp [x]
  have zs : ‖flashes D (X*Z)‖ ^2 = (1-x-Real.sqrt 3*y)/3 := by
    apply hz.len hd hm X
    rw [hx,mode_value h hh ht hz (t:= -1) (by simpa using ez)]
    dsimp [x,y];ring_nf
  rw [← flashes_loss hd]
  refine three_lengths (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    qs us zs ?_
  have z : flashes D (X*Q) + flashes D (X*U) + flashes D (X*Z) = flashes D X := by
    rw [add_comm (flashes D (X*Q)),← flashes_add,← flashes_add,← Matrix.mul_add,
      ← Matrix.mul_add,sum,Birrell.Decode.W,flashes_skip _ _ hm]
  have j := norm_sub_le (flashes D X) (flashes D (X*Z))
  rw [← z,add_sub_cancel_right] at j
  rw [z] at j
  have v := norm_sub_le (flashes D (X*Q)+flashes D (X*U)) (flashes D (X*U))
  rw [add_sub_cancel_right] at v
  change ‖flashes D (X*Q)‖ ≤ ‖flashes D X‖ + ‖flashes D (X*U)‖ + ‖flashes D (X*Z)‖
  linarith

/-- Lower bound for either ordering of the two major modes, allowing singular tuples. -/
theorem loss_bound (hw : fullGram W = gram3 p)
    (ea : 1-p.1+Real.sqrt 3*p.2.1 = A) (eb : 1+2*p.1 = B) (ev : 1-p.1-Real.sqrt 3*p.2.1 = V)
    {D : Fin 4 → Sq} (hd : NullExclusion D) (hm : D 3=0) :
    loss3 A B V ≤ matchLoss (letters4 W) D := by
  have h : cyclic (fullGram W) := by rw [hw]; exact cyclic_chart _
  have hv : WeightedFour W := by
    apply diag_weighted.mpr
    intro i
    have e : fullGram W i i=1 := by rw [hw]; exact chart_diag _ _
    rw [fullGram,Matrix.smul_apply,smul_eq_mul] at e
    linear_combination (1/4:ℂ)*e
  have r : (fullGram W 0 1).re=p.1 := by simp [hw,gram3,chart,replicate3]
  have j : (fullGram W 0 1).im=p.2.1 := by simp [hw,gram3,chart,replicate3]
  unfold loss3
  rcases le_total B A with ba|ab
  · have z := cyclic_lower hv h hd hm
    rw [cyclicLoss,amplitude,r,j,ea,eb,ev] at z
    rwa [abs_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt ba))]
  · have z := constant_lower hv h hd hm
    dsimp only at z
    rw [r,j,ea,eb,ev] at z
    rwa [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt ab))]

end
end Birrell.Decode.Cross
