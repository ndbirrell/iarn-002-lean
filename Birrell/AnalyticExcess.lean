module

public import Birrell.CubicInverse

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

open Filter Topology
local notation "Mat" => M 4 4

/-- Derivative of the weighted plane cost when the omitted preparation
is given extra weight and the mean constraint is in force. -/
def excess (p : Triple) : ℝ := deriv (wtCost p) 0

private theorem excess_deriv {p : Triple} (pc : 0 < wtC p) :
    HasDerivAt (wtCost p) (Real.sqrt 3*off3 p/2+p.1*((1+p.1)/(2*Real.sqrt (wtC p)))) 0 := by
  have er : wtRad p 0 = wtC p := by simp [wtRad,wtC]
  have dr : HasDerivAt (wtRad p) (2*wtB p) 0 := by
    rw [show wtRad p = fun t => wtA p*t^2+2*wtB p*t+wtC p from by
      funext t;unfold wtRad wtA wtB wtC;ring]
    have z := hasDerivAt_id' (0:ℝ)
    simpa using! ((((z.pow 2).const_mul (wtA p)).add (z.const_mul (2*wtB p))).add_const (wtC p))
  have x := (((((hasDerivAt_id' (0:ℝ)).const_sub 1).mul_const (wtK p)).const_sub 2).sub
    (dr.sqrt (by rw [er];exact pc.ne'))).div_const 4
  rw [er] at x
  convert x using 1
  · rfl
  unfold wtK off3 rad3
  rw [show wtB p = wtC p-2*p.1*(1+p.1) from by unfold wtB wtC;ring]
  field_simp
  linear_combination -4*Real.sq_sqrt pc.le

theorem excess_formula :
    ∀ᶠ p in 𝓝 contact, HasDerivAt (wtCost p) (excess p) 0 ∧
      excess p = Real.sqrt 3*off3 p/2+p.1*((1+p.1)/(2*Real.sqrt (wtC p))) := by
  have c : Continuous wtC := by unfold wtC; fun_prop
  filter_upwards [(c.tendsto contact).eventually
    (Ioi_mem_nhds (show 0 < wtC contact by norm_num [wtC,contact]))] with p hp
  have h := excess_deriv hp
  exact ⟨by rw [excess,h.deriv];exact h,h.deriv⟩

theorem excess_linear : ∃ K : ℝ, 0 < K ∧ ∀ᶠ p : Triple in 𝓝 contact,
    |excess p - (p.1/Real.sqrt 3 + Real.sqrt 3*off3 p/2)| ≤ K * ‖p-contact‖^2 := by
  let f (p : Triple) := (1+p.1)/(2*Real.sqrt (wtC p))
  have d : DifferentiableAt ℝ f contact := by
    have pc : 0 < wtC contact := by norm_num [wtC,contact]
    have c : DifferentiableAt ℝ wtC contact := by unfold wtC;fun_prop
    unfold f
    fun_prop (disch := positivity)
  have m : f contact = 1/Real.sqrt 3 := by
    have rr : Real.sqrt (wtC contact) = 1/2*Real.sqrt 3 :=
      (div_eq_iff (show Real.sqrt 3 ≠ 0 by positivity)).mp rad_at_contact
    unfold f
    rw [rr];simp only [contact,add_zero]; field_simp
  obtain ⟨k,hk,r⟩ := d.isBigO_sub.exists_pos
  refine ⟨k,hk,?_⟩
  filter_upwards [r.bound,excess_formula] with p a h
  change ‖f p - f contact‖ ≤ _ at a
  rw [Real.norm_eq_abs] at a
  have u : |p.1| ≤ ‖p-contact‖ := by simpa [contact] using norm_fst_le (p-contact)
  rw [show excess p - (p.1/Real.sqrt 3 + Real.sqrt 3*off3 p/2) = p.1*(f p-f contact)
      from by rw [m,h.2]; unfold f;ring, abs_mul]
  exact (mul_le_mul u a (abs_nonneg _) (norm_nonneg _)).trans_eq (by ring)

/-- The weighted plane formula gives the excess of the fourth leakage
over the mean for every realization attaining the minimum mean cost. -/
theorem excess_fourth : ∀ᶠ p in 𝓝 contact, ∀ A : Mat, WeightedFour A →
    fullGram A = gram3 p → paperCost J (letters4 A) = costFor .mean p →
    1-(J*letters4 A 3).trace.re - costFor .mean p = excess p := by
  filter_upwards [weight_region .mean,excess_formula] with p reg e
  intro A ha g h
  let b := 1-(J*letters4 A 3).trace.re
  let a := paperCost J (letters4 A)
  have q : IsLocalMin (fun s => (1-s)*a+s*b-wtCost p s) 0 := by
    change ∀ᶠ s in 𝓝 (weightFor .mean p), _
    filter_upwards [reg.2] with s hs
    have k : wtCost p s ≤ charge J (letters4 A) s 3 := by
      rw [← hs.2.2.2.1,← g]
      exact cost_le_charge hs.1 hs.2.1 ha (by rw [g];exact hs.2.2.1)
    rw [charge_eq] at k
    change (1-(0:ℝ))*a+0*b-wtCost p 0 ≤ _
    have ea : a = wtCost p 0 := h
    rw [sub_zero,one_mul,zero_mul,add_zero,ea,sub_self]
    exact sub_nonneg.mpr (by rw [← ea]; exact k)
  have t := q.hasDerivAt_eq_zero ((((hasDerivAt_id' (0:ℝ)).const_sub 1).mul_const a |>.add
    ((hasDerivAt_id' (0:ℝ)).mul_const b)).sub e.1)
  rw [← h]
  change b - a = _
  linarith

private theorem selected_share {ρ : Fin 4 → Mat}
    (hc : ∀ i, (J*ρ (cycle i)).trace = (J*ρ i).trace) {s : ℝ}
    (h : 1-(J*ρ 3).trace.re - paperCost J ρ = s) (i : Fin 4) (hi : i ≠ 3) :
    1-(J*ρ i).trace.re = paperCost J ρ - s/3 := by
  have x : (J*ρ 1).trace = (J*ρ 0).trace := hc 0
  have y : (J*ρ 2).trace = (J*ρ 1).trace := hc 1
  simp only [paperCost,Fin.sum_univ_four,Matrix.mul_add,trace_add,Complex.add_re,y,x] at h ⊢
  fin_cases i <;> first | contradiction | (simp only [Fin.zero_eta,Fin.reduceFinMk,y,x];linarith)


/-- A physical realization of the cyclic point. The fourth letter
carries the excess, split equally in compensation by the other three. -/
theorem excess_physical : ∀ᶠ p in 𝓝 contact, ∀ e, costFor .mean p = e →
    ∃ c : Choice .mean e, fullGram c.z.1 = gram3 p ∧ pureScore c.z.1 c.z.2.1 = score3 p ∧
      loss c.z = penalty3 p ∧ paperCost J (letters4 c.z.1) = e ∧
      1-(J*letters4 c.z.1 3).trace.re - e = excess p ∧
      ∀ i : Fin 4, i ≠ 3 → 1-(J*letters4 c.z.1 i).trace.re = e - excess p/3 := by
  filter_upwards [weight_region .mean,excess_fourth,cyclic_attains] with p reg u read
  rintro _ rfl
  let A := CFC.sqrt (priorGram (gram3 p))
  obtain ⟨ha,hg⟩ := tube_prior (chart_herm _) (chart_diag _) reg.1
  have f : Aᴴ*A=priorGram (gram3 p) := hg
  have g : fullGram A=gram3 p := by rw [fullGram,f,priorGram,smul_smul];norm_num
  obtain ⟨hl,hr,h,r,_⟩ := reg.2.self_of_nhds
  obtain ⟨X,hx,gx,hq,hc⟩ := cyclic_plane (A:=A) hl hr ha
    (by rw [g];exact cyclic_chart p) (by rw [g];exact h)
  rw [g] at gx hq
  rw [r] at hq
  have cc : paperCost J (letters4 X) = costFor .mean p := by
    simpa [charge_eq,weightFor,costFor] using hq
  have t := u X hx gx cc
  have si : ∀ i : Fin 4, i ≠ 3 →
      1-(J*letters4 X i).trace.re = costFor .mean p - excess p/3 := by
    rw [← cc] at t ⊢
    exact selected_share hc t
  obtain ⟨D,d,b,l⟩ := read X gx
  choose O ho using column_sign X
  have w : pureScore X O=score3 p := by
    rw [score3,← gx,raw_as_bias,pureScore]
    have f : response (pureLetters X) O=bias X := funext (fun j => (ho j).optimal)
    rw [f]
  exact ⟨⟨(X,O,D),⟨hx,fun j => (ho j).observable,d⟩,b,by
    change cyclic (fullGram X);rw [gx];exact cyclic_chart p,cc,by simp⟩,
    gx,w,l,cc,t,si⟩

/-- Transfer the uniform expansions of the two stationary coordinates to
the omitted preparation. The constant is independent of the penalty. -/
theorem excess_branch : ∃ B : ℝ, 0 < B ∧ ∀ᶠ p in 𝓝 contact, ∀ (δ γ K : ℝ),
    0 < δ → 0 < γ → 0 < K → ‖p-contact‖ ≤ K * δ →
    |p.1 + shift .mean * branchY .mean γ δ| ≤ K * δ^2 →
    |off3 p - branchY .mean γ δ| ≤ K * δ^2 →
    |excess p - 3*γ*δ/(19*(alpha .mean + 3*γ))| ≤ (B*(K^2 + K)) * δ^2 := by
  obtain ⟨A,hA,t⟩ := excess_linear
  let a := 1/Real.sqrt 3
  let b := Real.sqrt 3/2
  have pa : 0 < a := by unfold a;positivity
  have pb : 0 < b := by unfold b;positivity
  refine ⟨A+a+b,by positivity,?_⟩
  filter_upwards [t] with p hp
  intro δ γ K hd hg hk u x y
  have lin : -a * (shift .mean * branchY .mean γ δ) + b * branchY .mean γ δ =
      3*γ*δ/(19*(alpha .mean + 3*γ)) := by
    have pos := alpha_pos .mean
    unfold a b branchY shift kappa
    field_simp
    ring_nf
    rw [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
    ring
  let c := p.1/Real.sqrt 3 + Real.sqrt 3*off3 p/2
  rw [← lin,show excess p - (-a * (shift .mean * branchY .mean γ δ) +
      b * branchY .mean γ δ) = (excess p - c) + a*(p.1 + shift .mean * branchY .mean γ δ) +
      b*(off3 p - branchY .mean γ δ) from by unfold c a b;ring]
  have e : |excess p - c| ≤ A * (K*δ)^2 :=
    hp.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) u 2) hA.le)
  apply le_trans (abs_add_le _ _)
  apply le_trans (add_le_add (abs_add_le _ _) le_rfl)
  rw [abs_mul,abs_of_pos pa,abs_mul,abs_of_pos pb]
  apply le_trans (add_le_add (add_le_add e (mul_le_mul_of_nonneg_left x pa.le))
    (mul_le_mul_of_nonneg_left y pb.le))
  linarith only [show 0 ≤ A*K*δ^2 by positivity,show 0 ≤ (a+b)*K^2*δ^2 by positivity]

end
end Birrell.Decode

