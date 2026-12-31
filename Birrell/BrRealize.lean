module

public import Birrell.BrCap
public import Birrell.BrBasis
public import Birrell.BrCost

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

open Filter Topology
local notation "Mat" => M 4 4

theorem weight_region (v : Budget) : ∀ᶠ p in 𝓝 contact,
    tube (gram3 p) ∧ (∀ᶠ t in 𝓝 (weightFor v p),
     -1/3 < t ∧ t < 1 ∧ tube (weightedH t (gram3 p)) ∧
     tailCost (weightedH t (gram3 p)) = wtCost p t ∧ 0 < wtRad p t) := by
  have g : gram3 contact = contactGram := chart_center
  have t0 : tube (gram3 contact) := g.symm ▸ centre_mem
  have k : tube (weightedH 0 (gram3 contact)) := by rw [weighted_zero]; exact t0
  have u : ContinuousAt (fun z : Triple × ℝ => scaled (wt z.2 3)) (contact,0) :=
    (show ContinuousAt (fun t => scaled (wt t 3)) (contact,(0:ℝ)).2 from
      scaling_smooth.continuousAt).comp (f:=Prod.snd) continuousAt_snd
  have w : ContinuousAt (fun z : Triple × ℝ => weightedH z.2 (gram3 z.1)) (contact,0) :=
    (u.mul (gram3_cont.comp continuous_fst).continuousAt).mul u
  have r : Continuous (fun z : Triple × ℝ => wtRad z.1 z.2) := by unfold wtRad;fun_prop
  have s : ∀ᶠ z : Triple × ℝ in 𝓝 (contact,0), -1/3 < z.2 ∧ z.2 < 1 ∧
      tube (weightedH z.2 (gram3 z.1)) ∧ tailCost (weightedH z.2 (gram3 z.1)) = wtCost z.1 z.2 ∧
      0 < wtRad z.1 z.2 := by
    filter_upwards [cyclic_tail,w.eventually (tube_open.mem_nhds k),
      (r.tendsto (contact,0)).eventually (Ioi_mem_nhds (show 0 < wtRad contact 0 by norm_num [wtRad,contact])),
      (continuous_snd.tendsto (contact,(0:ℝ))).eventually
        (Ioo_mem_nhds (show (-1:ℝ)/3<0 by norm_num) zero_lt_one)] with z e t j l
    exact ⟨l.1,l.2,t,e,j⟩
  obtain ⟨X,hX,Y,hY,q⟩ := mem_nhds_prod_iff.mp s
  filter_upwards [hX,(weight_tends v).eventually ((show ∀ᶠ y in 𝓝 (0:ℝ), y ∈ Y from hY).eventually_nhds),
    gram3_cont.continuousAt.eventually (tube_open.mem_nhds t0)] with p a b c
  exact ⟨c,Filter.Eventually.mono b (fun t ht => q (show (p,t) ∈ X ×ˢ Y from ⟨a,ht⟩))⟩

theorem realize_cost (v : Budget) : ∀ᶠ p in 𝓝 contact,
    ∃ X : Mat, WeightedFour X ∧ fullGram X = gram3 p ∧
      paperCost J (letters4 X) = costFor v p ∧
      (v=.cap → ∀ i, 1-(J*letters4 X i).trace.re = costFor v p) := by
  filter_upwards [weight_region v,cap_weight_optimum] with p reg opt
  let A := CFC.sqrt (priorGram (gram3 p))
  obtain ⟨ha,hg⟩ := tube_prior (chart_herm _) (chart_diag _) reg.1
  have f : Aᴴ*A=priorGram (gram3 p) := hg
  have g : fullGram A=gram3 p := by rw [fullGram,f,priorGram,smul_smul];norm_num
  obtain ⟨hl,hr,h,r,pos⟩ := reg.2.self_of_nhds
  obtain ⟨X,hx,gx,hq,hc⟩ := cyclic_plane (A:=A) hl hr ha
    (by rw [g];exact cyclic_chart p) (by rw [g];exact h)
  rw [g] at gx hq
  rw [r] at hq
  refine ⟨X,hx,gx,?_⟩
  cases v with
  | mean =>
    refine ⟨?_,by simp⟩
    simpa [charge_eq,weightFor,costFor] using hq
  | cap =>
    have bal : 1-(J*letters4 X 3).trace.re = paperCost J (letters4 X) := by
      apply wt_max pos opt.2.2 hq
      filter_upwards [reg.2] with t ht
      rw [← ht.2.2.2.1,← gx]
      exact cost_le_charge ht.1 ht.2.1 hx (by rw [gx]; exact ht.2.2.1)
    have eq : paperCost J (letters4 X) = costFor .cap p := by
      rw [charge_eq,bal] at hq
      unfold costFor
      linarith
    exact ⟨eq,fun _ i => (balanced_all hc bal i).trans eq⟩

end
end Birrell.Decode
