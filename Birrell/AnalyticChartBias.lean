module

public import Birrell.AnalyticIF

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Filter Topology
open scoped ContDiff
noncomputable section

/-- Implicit polynomial in the squared optimal bias. The first component
retains the physical parameters, so the derivative only needs testing on
the last coordinate. -/
private def biasMap (z : Triple × ℝ) : Triple × ℝ :=
  (z.1, z.2*((z.2-biasC z.1)^2 - 4*biasA z.1) - (biasK z.1)^2)

private theorem biasMap_smooth : ContDiffAt ℝ ω biasMap (contact,2) := by
  unfold biasMap biasC biasA biasK
  fun_prop

private theorem biasMap_regular :
    ∃ A : (Triple × ℝ) ≃L[ℝ] (Triple × ℝ),
      HasStrictFDerivAt biasMap (A : (Triple × ℝ) →L[ℝ] (Triple × ℝ)) (contact,2) := by
  let F := fderiv ℝ biasMap (contact,2)
  have d : HasFDerivAt biasMap F (contact,2) :=
    (biasMap_smooth.differentiableAt (by simp)).hasFDerivAt
  have a (z : Triple × ℝ) : (F z).1=z.1 :=
    DFunLike.congr_fun (d.fst.unique (hasFDerivAt_fst (𝕜:=ℝ))) z
  have b : (F (0,1)).2=2 := by
    have l : HasDerivAt (fun t : ℝ => (contact,t)) (0,1) 2 :=
      ((hasFDerivAt_const (𝕜:=ℝ) contact (2:ℝ)).prodMk
        (hasFDerivAt_id (𝕜:=ℝ) (2:ℝ))).hasDerivAt
    have h := d.snd.comp_hasDerivAt_of_eq 2 l rfl
    have g := ((hasDerivAt_id' (2:ℝ)).mul
      ((((hasDerivAt_id' (2:ℝ)).sub_const (biasC contact)).pow 2).sub_const
        (4*biasA contact))).sub_const ((biasK contact)^2)
    change (F (0,1)).2 = 2
    refine (h.unique g).trans ?_
    norm_num [biasC,biasA,contact]
  have inj : Function.Injective F := by
    intro x y e
    have w : F (x-y)=0 := by rw [map_sub,e,sub_self]
    have j : (x-y).1=0 := by rw [← a,w];rfl
    have r : x-y=(x-y).2 • ((0,1) : Triple × ℝ) := by
      apply Prod.ext
      · simp only [Prod.smul_fst,j,smul_zero]
      · simp
    have k := congrArg Prod.snd w
    rw [r,map_smul,Prod.smul_snd,b,smul_eq_mul,Prod.snd_zero] at k
    exact sub_eq_zero.mp (Prod.ext j (by change (x-y).2=0;linarith))
  have sur : Function.Surjective F :=
    LinearMap.surjective_of_injective (f:=F.toLinearMap) inj
  let A : (Triple × ℝ) ≃L[ℝ] (Triple × ℝ) :=
    (LinearEquiv.ofBijective F.toLinearMap ⟨inj,sur⟩).toContinuousLinearEquiv
  exact ⟨A,biasMap_smooth.hasStrictFDerivAt_fderiv (by simp)⟩

/-- The continuous physical root of the cyclic polynomial agrees locally
with the branch through the simple root at the contact point. -/
theorem biasP_analytic : ContDiffAt ℝ ω biasP contact := by
  obtain ⟨A,h⟩ := biasMap_regular
  obtain ⟨g,ha,_,hl⟩ := analytic_inverse biasMap_smooth.analyticAt h
  have c : ContinuousAt biasP contact :=
    (continuousAt_const.mul (score_smooth.continuousAt.sub continuousAt_const))
  have r : biasP contact ^ 2 = 2 := by rw [P_at_contact, Real.sq_sqrt (by norm_num)]
  have k : 0 < biasP contact := by rw [P_at_contact];positivity
  have t : ContinuousAt (fun p => (p,biasP p ^ 2)) contact :=
    continuousAt_id.prodMk (c.pow 2)
  have u : ∀ᶠ p in 𝓝 contact, biasMap (p,biasP p ^ 2) = (p,0) := by
    filter_upwards [cyclic_bias] with p hp
    exact Prod.ext rfl (sub_eq_zero.mpr hp)
  have hc := u.self_of_nhds
  rw [r] at hc
  rw [hc] at ha
  have b : ContDiffAt ℝ ω (fun p => (g (p,0)).2) contact :=
    ((show ContDiffAt ℝ ω g (contact,0) from ha.contDiffAt).comp contact
      (show ContDiffAt ℝ ω (fun p : Triple => (p, (0:ℝ))) contact by fun_prop)).snd
  have w := t.tendsto.eventually (show ∀ᶠ z in 𝓝 (contact, biasP contact ^ 2),
    g (biasMap z) = z from by rw [r];exact hl)
  have e : (fun p => biasP p ^ 2) =ᶠ[𝓝 contact] fun p => (g (p,0)).2 := by
    filter_upwards [w,u] with p hp hu
    rw [← hu,hp]
  have q := b.congr_of_eventuallyEq e
  apply (q.sqrt (pow_ne_zero 2 k.ne')).congr_of_eventuallyEq
  filter_upwards [c.tendsto.eventually (Ioi_mem_nhds k)] with p hp
  exact (Real.sqrt_sq (le_of_lt hp)).symm

end
end Birrell.Decode
