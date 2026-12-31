module

public import Birrell.BrRelative
public import Birrell.BrOptimal

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Filter Topology
noncomputable section

/-- The additional cost of separate caps vanishes to second order.
The exact rationalization expresses it as a square divided by a
denominator that stays positive near contact. -/
theorem weight_error (v : Budget) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ p in 𝓝 contact,
      |costFor v p - costFor .mean p| ≤ K*‖p-contact‖^2 := by
  cases v with
  | mean =>
    refine ⟨1,one_pos,?_⟩
    filter_upwards with p
    simpa only [sub_self,abs_zero,one_mul] using sq_nonneg ‖p-contact‖
  | cap =>
    let f := fun p : Triple => 2*p.1*(1+p.1)+6*off3 p*rad3 p
    have z : f contact = 0 := by
      simp only [f,off3,rad_at_contact]
      norm_num [contact]
    have df : ContDiffAt ℝ 1 f contact := by
      have r : ContDiffAt ℝ 1 (fun p => Real.sqrt (wtC p)) contact :=
        (show ContDiffAt ℝ 1 wtC contact by unfold wtC;fun_prop).sqrt (by norm_num [wtC,contact])
      have i : ContDiffAt ℝ 1 rad3 contact := by
        unfold rad3
        exact r.div_const (Real.sqrt (3:ℝ))
      unfold f off3
      fun_prop
    obtain ⟨k,hk,dk⟩ := (df.differentiableAt (by norm_num)).isBigO_sub.exists_pos
    have b : ∀ᶠ p in 𝓝 contact, |f p| ≤ k*‖p-contact‖ := by
      simpa only [z,sub_zero,Real.norm_eq_abs] using dk.bound
    have g : Continuous wtGap := by unfold wtGap wtA wtK;fun_prop
    have d : Continuous wtDisc := by unfold wtDisc wtA wtB wtC;fun_prop
    have pn : ContinuousAt capDen contact := by
      have t : ContinuousAt wtS contact :=
        (d.continuousAt.div g.continuousAt wt_contact.1.ne').sqrt
      unfold capDen wtGap wtA wtK wtB wtC
      fun_prop
    have pos : 1 < capDen contact := by
      rw [capDen_at_contact]
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num),Real.sqrt_nonneg (3:ℝ)]
    refine ⟨k^2,by positivity,?_⟩
    filter_upwards [b,pn.eventually (Ioi_mem_nhds pos),
      g.continuousAt.eventually (Ioi_mem_nhds wt_contact.1),
      d.continuousAt.eventually (Ioi_mem_nhds wt_contact.2.1)] with p hp e u t
    have he : 1 < capDen p := e
    have q := congrArg abs (cap_rationalized u t)
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4),abs_of_pos (by linarith : 0 < capDen p),
      abs_of_nonneg (sq_nonneg (2*p.1*(1+p.1)+6*off3 p*rad3 p))] at q
    have s := pow_le_pow_left₀ (abs_nonneg _) hp 2
    rw [sq_abs,mul_pow] at s
    apply le_trans _ s
    unfold f
    nlinarith only [q,abs_nonneg (costFor .cap p - costFor .mean p),
      mul_nonneg (abs_nonneg (costFor .cap p - costFor .mean p)) (sub_nonneg.mpr he.le)]

end
end Birrell.Decode
