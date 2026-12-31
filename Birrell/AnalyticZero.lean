module

public import Birrell.AnalyticBand

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.LemmaFive
open Filter Topology
open scoped ContDiff
noncomputable section

variable {v : Budget} {m : Model v} (b : Branch m)

private theorem piece_zero {a : Triple → ℝ} (P Q : L) {z : Triple}
    (h : AnalyticAt ℝ a z) (p : P z = 0) (q : Q z = 0) :
    HasFDerivAt (piece a P Q) (0 : L) z := by
  apply (h.differentiableAt.hasFDerivAt.mul (P.hasFDerivAt.mul Q.hasFDerivAt)).congr_fderiv
  simp [p,q]

/-- At zero penalty the analytic solution stays on the binary optimum,
even when the signed displacement is negative. -/
theorem Branch.free :
    ∀ᶠ δ in 𝓝 (0:ℝ), b.g (δ,0) = (0,0,m.f (0,0,δ)) ∧ b.G (δ,0) = 0 := by
  have i : (0:ℝ) ∈ I := ⟨le_rfl,zero_le_one⟩
  have inj (z : Triple) (h : fderiv ℝ (system m) (base 0) (0,z) = 0) : z = 0 := by
    rw [system_diff] at h
    simpa using jac_solve i 0 z h
  obtain ⟨R,_,_,l⟩ := invert_system (system m) (0,0) (system_an m 0) (system_zero m 0) inj
  have t : Tendsto (fun d : ℝ => (d,(0:ℝ))) (𝓝 0) (𝓝 (0,0)) := tendsto_id.prodMk_nhds tendsto_const_nhds
  have u : Tendsto (fun d : ℝ => ((0,0,d) : Triple)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id)
  have f := m.af.continuousAt.tendsto.comp u
  have a := (b.an i).continuousAt.tendsto.comp t
  rw [m.f0] at f
  rw [b.zero 0 i] at a
  have k := t.prodMk_nhds (tendsto_const_nhds (x:=(0:ℝ)) |>.prodMk_nhds
    ((tendsto_const_nhds (x:=(0:ℝ))).prodMk_nhds f))
  filter_upwards [(t.prodMk_nhds a).eventually l,k.eventually l,t.eventually (b.near 0 i),
    u.eventually m.a.eventually_analyticAt,u.eventually m.b.eventually_analyticAt,
    u.eventually m.h.eventually_analyticAt] with d left right obj da db dh
  have e : HasFDerivAt m.D (0:L) (0,0,d) := by
    apply (((piece_zero X X da rfl rfl).add (piece_zero Y Y db rfl rfl)).add
      (piece_zero X Y dh rfl rfl)).congr_fderiv
    simp
  let z : Triple := (0,0,m.f (0,0,d))
  have st : system m ((d,0),z) = 0 := by
    simp [system,grad,dir,e.fderiv,constraint,z,point]
  change R ((d,0),system m ((d,0),b.g (d,0))) = ((d,0),b.g (d,0)) at left
  change R ((d,0),system m ((d,0),z)) = ((d,0),z) at right
  rw [obj.2] at left
  rw [st] at right
  have h : b.g (d,0) = z := congrArg Prod.snd (left.symm.trans right)
  refine ⟨h,?_⟩
  simp [Branch.G,Branch.z,point,h,z,Model.D,piece,X,Y,ContinuousLinearMap.comp_apply]

end
end Birrell.Decode.LemmaFive
