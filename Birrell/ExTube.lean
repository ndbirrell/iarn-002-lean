module

public import Birrell.ExSupport
public import Birrell.ExThreshold

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

open Filter Topology
abbrev Parameters := ℝ × ℝ × ℝ × ℝ

def tangentSlope (e : ℝ) := 8*(1-2*e)/(12*C e)
def centre : Parameters := (critical,R critical,tangentSlope critical,0)

theorem slope_at_contact : tangentSlope critical = Real.sqrt (2/3) := by
  have sc := C_sq critical_range.1.le critical_range.2.le
  have cp := C_pos critical_range.1.le critical_range.2.le
  have sq := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have h : (1-2*critical)^2=3/4 := by unfold critical;nlinarith
  have cs : (C critical)^2=1/2 := by unfold S at sc;nlinarith
  have rt := Real.sq_sqrt (show (0:ℝ) ≤ 2/3 by norm_num)
  rw [tangentSlope,div_eq_iff (by positivity)]
  have q : (Real.sqrt (2/3)*(12*C critical))^2=48 := by rw [mul_pow,mul_pow,cs,rt];norm_num
  nlinarith [critical_range.2,show 0 ≤ Real.sqrt (2/3)*(12*C critical) by positivity]

theorem support_at_contact {z : Data} (hz : z ∈ feasible) (hn : defect critical z ≠ 0)
    (m : Fin 4) : pureScore z.1 z.2.1 < R critical +
      tangentSlope critical * (charge J (letters4 z.1) 0 m - critical) := by
  have lo := critical_range.1.le
  have hi := critical_range.2
  have pc : paperCost J (letters4 z.1) = projectorCost J (z.1*z.1ᴴ) := by
    rw [paper_cost_eq,show meanState (letters4 z.1) = ∑ i, withPrior (letters4 z.1) i by
      rw [meanState,Finset.smul_sum];rfl,letters4_prior]
    exact congrArg (projectorCost J) (pure_mean z.1)
  have hh := lt_of_le_of_ne (defect_zero lo hi hz).1 (Ne.symm hn)
  rw [defect,slack] at hh
  rw [charge_eq,pc,tangentSlope,zero_mul,add_zero,sub_zero,one_mul]
  have cp := C_pos lo hi.le
  field_simp
  linarith

/-- Outside any open neighborhood of contact strategies, the same
comparison works for all sufficiently close support parameters.
The neighborhood is independent of the penalty and omitted label. -/
theorem outside {N : Set Data} (op : IsOpen N)
    (cover : ∀ z ∈ feasible, defect critical z=0 → z ∈ N) :
    ∀ᶠ a : Parameters in 𝓝 centre, ∀ γ : ℝ, 0 ≤ γ → ∀ z ∈ feasible, z ∉ N →
      supports a.1 γ a.2.1 a.2.2.1 a.2.2.2 z := by
  let U (m : Fin 4) : Set (Data × Parameters) :=
    {w | pureScore w.1.1 w.1.2.1 < w.2.2.1 + w.2.2.2.1 *
      (charge J (letters4 w.1.1) w.2.2.2.2 m - w.2.1)}
  have ou (m) : IsOpen (U m) := by
    have cp : Continuous (fun z : Data => pureScore z.1 z.2.1) := by
      have hs : Continuous (fun z : Data => ∑ j, response (pureLetters z.1) z.2.1 j) :=
        continuous_finsetSum _ (fun i _ => feasible_cont.2.2 i)
      unfold pureScore
      fun_prop
    have tr (i) : Continuous (fun w : Data × Parameters =>
        (J * withPrior (letters4 w.1.1) i).trace.re) := by
      have hc : Continuous (fun w : Data × Parameters => pureLetters w.1.1 i) := by
        apply continuous_matrix
        intro a b
        simp only [pureLetters,of_apply];fun_prop
      simp only [letters4_prior]
      exact Complex.continuous_re.comp ((continuous_const.mul hc).matrix_trace)
    apply isOpen_lt (cp.comp continuous_fst)
    unfold charge wt
    simp only [add_mul,ite_mul,zero_mul]
    have tmp (i : Fin 4) : Continuous (fun w : Data × Parameters =>
        if i=m then 4*w.2.2.2.2*(J * withPrior (letters4 w.1.1) i).trace.re else 0) := by
      by_cases h : i=m <;> simp only [h,ite_true,ite_false] <;> fun_prop
    fun_prop
  have hc := feasible_compact.inter_right op.isClosed_compl
  have sub : (feasible ∩ Nᶜ) ×ˢ ({centre} : Set Parameters) ⊆ ⋂ m,U m := by
    rintro ⟨z,a⟩ ⟨⟨hz,hn⟩,ha⟩
    change a = centre at ha
    subst a
    exact Set.mem_iInter.mpr fun m => support_at_contact hz (fun h => hn (cover z hz h)) m
  obtain ⟨W,B,_,bo,w,b,k⟩ := generalized_tube_lemma hc isCompact_singleton
    (isOpen_iInter_of_finite ou) sub
  filter_upwards [bo.mem_nhds (b (Set.mem_singleton centre))] with a ha
  intro γ hg z hz hn m _
  have nn : 0 ≤ loss z := loss_nonneg (fun i => (letters4_pure (diag_weighted.mp hz.1) i).1) hz.2.2
  have t : (z,a) ∈ U m := Set.mem_iInter.mp (k ⟨w ⟨hz,hn⟩,ha⟩) m
  exact (sub_le_self _ (mul_nonneg hg nn)).trans (le_of_lt t)

theorem local_to_global {N : Set Data} (op : IsOpen N)
    (cover : ∀ z ∈ feasible, defect critical z=0 → z ∈ N) :
    ∀ᶠ a : Parameters in 𝓝 centre, ∀ γ : ℝ, 0 ≤ γ → ∀ ν : Budget,
      (ν = .mean → a.2.2.2=0) →
      (∀ z ∈ feasible, z ∈ N → supports a.1 γ a.2.1 a.2.2.1 a.2.2.2 z) →
      ∀ p l, strategy ν .three a.1 p l → p-γ*l ≤ a.2.1 := by
  have pos : 0 < centre.2.2.1 := by
    change 0 < tangentSlope critical
    rw [slope_at_contact];positivity
  have c1 : Continuous (fun a : Parameters => a.2.2.1) := by fun_prop
  have c2 : Continuous (fun a : Parameters => a.2.2.2) := by fun_prop
  have b : ∀ᶠ a : Parameters in 𝓝 centre, a.2.2.2 ∈ Set.Ioo (-1/3:ℝ) 1 :=
    c2.continuousAt.eventually (Ioo_mem_nhds (by norm_num [centre]) (by norm_num [centre]))
  filter_upwards [outside op cover,b,c1.continuousAt.eventually (lt_mem_nhds pos)] with a ha ht hs
  intro γ hg ν hm inside p l h
  apply support_global ht.1 ht.2 (show 0 < a.2.2.1 from hs).le hm _ h
  intro z hz
  by_cases n : z ∈ N
  · exact inside z hz n
  · exact ha γ hg z hz n

end
end Birrell.Decode
