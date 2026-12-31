module

public import Birrell.BrRelative
public import Birrell.BrOptimal

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Filter Topology
noncomputable section

/-- The signed displacement is positive below the threshold. -/
def localCoords (v : Budget) (p : Triple) : Triple := (p.1, off3 p, critical-costFor v p)

theorem coords_contact (v : Budget) : localCoords v contact=0 := by
  rw [localCoords,off3,rad_at_contact,cost_contact,sub_self]
  norm_num [contact]

private def level (z : Triple) := (1-2*(critical-z.2.2))/Real.sqrt 3

private def uncoords (z : Triple) : Triple :=
  (z.1,level z+z.2.1,Real.sqrt ((level z-z.2.1)^2-z.1^2/3))

private theorem recover_mean : uncoords ∘ localCoords .mean =ᶠ[𝓝 contact] id := by
  have c : Continuous (fun p : Triple => p.2.2) := by fun_prop
  filter_upwards [(c.tendsto contact).eventually
    (Ioi_mem_nhds (show 0<contact.2.2 by norm_num [contact]))] with p hp
  have h : level (localCoords .mean p) = mid3 p := by
    rw [level,localCoords]
    simp only [mean_mid]
    field_simp
    ring
  obtain ⟨a,_,b⟩ := radial_coordinates p
  change uncoords (localCoords .mean p)=p
  rw [uncoords,h]
  change (p.1,mid3 p+off3 p,Real.sqrt ((mid3 p-off3 p)^2-p.1^2/3))=p
  rw [← a,← b,Real.sqrt_sq (le_of_lt hp)]

private theorem uncoords_smooth : ContDiffAt ℝ 1 uncoords 0 := by
  have c : ContDiff ℝ 1 level := by unfold level;fun_prop
  have a : level 0 = 1/2 := by
    simp only [level,critical,Prod.snd_zero,sub_zero]
    field_simp
    ring
  unfold uncoords
  fun_prop (disch := (rw [a]; norm_num))

private theorem off_smooth : ContDiffAt ℝ 1 off3 contact := by
  have a : ContDiffAt ℝ 1 (fun p => Real.sqrt (wtC p)) contact :=
    (show ContDiffAt ℝ 1 wtC contact by unfold wtC;fun_prop).sqrt
      (by norm_num [wtC,contact])
  have b : ContDiffAt ℝ 1 rad3 contact := a.div_const (Real.sqrt 3)
  unfold off3
  fun_prop

theorem localCoords_smooth (v : Budget) : ContDiffAt ℝ 1 (localCoords v) contact := by
  have a := off_smooth
  have b : ContDiffAt ℝ 1 (costFor v) contact := (cost_smooth v).of_le (by norm_num)
  unfold localCoords
  fun_prop

theorem localCoords_deriv (v : Budget) :
    fderiv ℝ (localCoords v) contact = fderiv ℝ (localCoords .mean) contact := by
  have h := (frozen_cost v).self_of_nhds.2
  rw [weight_zero] at h
  have t : HasFDerivAt (costFor .mean) (fderiv ℝ (costFor v) contact) contact := h
  have b := (off_smooth.differentiableAt (by norm_num)).hasFDerivAt
  have f := (show DifferentiableAt ℝ (fun p : Triple => p.1) contact by fun_prop).hasFDerivAt
  have u := ((cost_smooth v).differentiableAt (by norm_num)).hasFDerivAt
  exact (f.prodMk (b.prodMk (u.const_sub critical))).fderiv.trans
    (f.prodMk (b.prodMk (t.const_sub critical))).fderiv.symm

theorem localCoords_regular (v : Budget) :
    ∃ A : Triple ≃L[ℝ] Triple, HasStrictFDerivAt (localCoords v) (A : Triple →L[ℝ] Triple) contact := by
  let F := fderiv ℝ (localCoords .mean) contact
  have a : DifferentiableAt ℝ uncoords (localCoords .mean contact) := by
    rw [coords_contact]
    exact uncoords_smooth.differentiableAt (by norm_num)
  have b : HasFDerivAt (localCoords .mean) F contact :=
    ((localCoords_smooth .mean).differentiableAt (by norm_num)).hasFDerivAt
  have d := ((a.hasFDerivAt.comp contact b).congr_of_eventuallyEq recover_mean.symm).unique
    (hasFDerivAt_id (𝕜:=ℝ) contact)
  have inj : Function.Injective F := by
    intro x y e
    have l (z : Triple) :
        (fderiv ℝ uncoords (localCoords .mean contact)) (F z) = z :=
      DFunLike.congr_fun d z
    exact (l x).symm.trans ((congrArg _ e).trans (l y))
  have sur : Function.Surjective F :=
    LinearMap.surjective_of_injective (f:=F.toLinearMap) inj
  let A : Triple ≃L[ℝ] Triple :=
    (LinearEquiv.ofBijective F.toLinearMap ⟨inj,sur⟩).toContinuousLinearEquiv
  refine ⟨A,?_⟩
  have u := (localCoords_smooth v).hasStrictFDerivAt_fderiv (by norm_num)
  rw [localCoords_deriv] at u
  exact u

theorem invert_coords (v : Budget) : ∃ K : ℝ, 0 < K ∧
    (∀ᶠ p in 𝓝 contact, ‖p-contact‖ ≤ K*‖localCoords v p‖) ∧
    (∀ U ∈ 𝓝 contact, ∀ᶠ z in 𝓝 (0:Triple), ∃ p ∈ U, localCoords v p = z) := by
  obtain ⟨A,h⟩ := localCoords_regular v
  obtain ⟨K,hK,e⟩ := h.to_localInverse.hasFDerivAt.differentiableAt.isBigO_sub.exists_pos
  refine ⟨K,hK,?_,?_⟩
  · have t := h.hasFDerivAt.continuousAt.tendsto.eventually e.bound
    filter_upwards [t,h.eventually_left_inverse] with p hp hq
    rw [hq,h.localInverse_apply_image,coords_contact,sub_zero] at hp
    exact hp
  · intro U hU
    rw [← coords_contact v,← h.map_nhds_eq_of_equiv,eventually_map]
    filter_upwards [hU] with p hp
    exact ⟨p,hp,rfl⟩

end
end Birrell.Decode
