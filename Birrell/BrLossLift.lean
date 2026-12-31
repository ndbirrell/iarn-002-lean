module

public import Birrell.BrLossModes

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix Filter Topology Triple
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
local notation "Sq" => M 4 4

private theorem congr_transport {Y B : Sq} (e : Bᴴ*B = Yᴴ*Y) :
    ∃ T : Sq, ‖T‖ ≤ 1 ∧ T*Y=B ∧ Tᴴ*B=Y := by
  have ps := posSemidef_conjTranspose_mul_self Y
  have g := spectral_rep ps.1
  obtain ⟨S,hs,m,n⟩ := transport ps.eigenvalues_nonneg (e.trans g)
  obtain ⟨R,hr,p,q⟩ := transport ps.eigenvalues_nonneg g
  refine ⟨S*Rᴴ,?_,?_,?_⟩
  · exact (norm_mul_le S Rᴴ).trans (by
      rw [l2_opNorm_conjTranspose]
      exact (mul_le_mul_of_nonneg_right hs (norm_nonneg _)).trans (by simpa using hr))
  · rw [Matrix.mul_assoc,q,m]
  · rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,n,p]

private theorem complete_effects {Y B : Sq} (e : Bᴴ*B = Yᴴ*Y) (z : axis 3 * B = 0) :
    ∃ D : Fin 4 → Sq, NullExclusion D ∧ D 3=0 ∧
      ∀ i : Fin 4, i ≠ 3 → Yᴴ * D i * Y = Bᴴ * axis i * B := by
  obtain ⟨T,ht,t,u⟩ := congr_transport e
  let E := fun i => Tᴴ * axis i * T
  let S := 1 - Tᴴ*T
  have hS : S.PosSemidef := by
    have h : S.IsHermitian := isHermitian_one.sub
      (posSemidef_conjTranspose_mul_self T).isHermitian
    let V := h.eigenvectorUnitary
    let X := Tᴴ*T
    have n : ‖(V:Sq)ᴴ*X*(V:Sq)‖ ≤ 1 := by
      rw [CStarRing.norm_mul_coe_unitary,show ‖(V:Sq)ᴴ*X‖ = ‖X‖ from
        CStarRing.norm_coe_unitary_mul (star V) _]
      unfold X
      rw [l2_opNorm_conjTranspose_mul_self]
      nlinarith [norm_nonneg T]
    have d : (V:Sq)ᴴ*X*(V:Sq) = 1-Matrix.diagonal (fun i => (h.eigenvalues i:ℂ)) := by
      have g : (V:Sq)ᴴ*(V:Sq)=1 := V.property.1
      rw [← spectral_diag h]
      change _ = 1-(V:Sq)ᴴ*(1-X)*(V:Sq)
      rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,g,sub_sub_cancel]
    have non (i) : 0 ≤ (h.eigenvalues i:ℂ) := by
      have l := (Matrix.norm_apply_le_l2_opNorm _ i i).trans n
      rw [d,Matrix.sub_apply,Matrix.one_apply_eq,diagonal_apply_eq,← Complex.ofReal_one,
        ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_le] at l
      exact_mod_cast (show 0 ≤ h.eigenvalues i by linarith)
    exact (spectral_rep h).symm ▸ (posSemidef_diagonal_iff.mpr non).mul_mul_conjTranspose_same (V:Sq)
  have hE (i) : (E i).PosSemidef := by
    have h : (axis i).PosSemidef := by simpa using posSemidef_conjTranspose_mul_self (axis i)
    exact h.conjTranspose_mul_mul_same T
  let D : Fin 4 → Sq := ![E 0 + E 3 + S,E 1,E 2,0]
  have sum : axis 0 + axis 1 + axis 2 + axis 3 = 1 := by
    ext i j : 2
    fin_cases i <;> fin_cases j <;> norm_num [axis,Matrix.single,Matrix.one_apply]
  have h : E 0 + E 1 + E 2 + E 3 = Tᴴ*T := by
    simp only [E,← Matrix.add_mul,← Matrix.mul_add,sum,Matrix.mul_one]
  refine ⟨D,⟨?_,?_,3,rfl⟩,rfl,?_⟩
  · intro i
    fin_cases i
    · exact ((hE 0).add (hE 3)).add hS
    · exact hE 1
    · exact hE 2
    · exact PosSemidef.zero
  · rw [Fin.sum_univ_four]
    change E 0 + E 3 + S + E 1 + E 2 + 0 = 1
    unfold S
    rw [← h]
    abel
  · have k (i) : Yᴴ * E i * Y = Bᴴ * axis i * B := by
      unfold E
      rw [← t,conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    have v : Yᴴ * S * Y = 0 := by
      rw [Matrix.mul_assoc]
      simp [S,Matrix.sub_mul,Matrix.mul_assoc,t,u]
    intro i hi
    fin_cases i
    · change Yᴴ * (E 0 + E 3 + S) * Y = Bᴴ * axis 0 * B
      rw [Matrix.mul_add,Matrix.mul_add,Matrix.add_mul,Matrix.add_mul,k,k,v,
        Matrix.mul_assoc _ (axis 3),z,Matrix.mul_zero,add_zero,add_zero]
    · exact k 1
    · exact k 2
    · contradiction

private theorem loss_diag (X : Sq) {i : Fin 4} (hi : i ≠ 3) :
    (W*X*W) i i = X i i := by
  have a : axis i * W = axis i := by simp [W,Matrix.mul_sub,axis_orth hi]
  have b : W * axis i = axis i := by simp [W,Matrix.sub_mul,axis_orth hi.symm]
  have h : axis i*(W*X*W)*axis i=axis i*X*axis i := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,a,Matrix.mul_assoc,b]
  rw [axis_pin,axis_pin] at h
  simpa [Matrix.smul_apply,axis,Matrix.single] using congrArg (fun Z : Sq => Z i i) h

private theorem loss_lift {A B : Sq} (ha : WeightedFour A)
    (e : Bᴴ*B = W*fullGram A*W) (z : axis 3 * B=0)
    {t : ℝ} (bd : ∀ i : Fin 4, i ≠ 3 → B i i=(t:ℂ)/3) :
    ∃ D : Fin 4 → Sq, NullExclusion D ∧ D 3=0 ∧ matchLoss (letters4 A) D=t^2/3 := by
  let X := (2:ℂ) • A
  have h : Xᴴ*X=fullGram A := by
    simp only [X,fullGram,conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    norm_num
  have w : Wᴴ=W := by simp [W]
  have g : Bᴴ*B=(X*W)ᴴ*(X*W) := by
    rw [e,conjTranspose_mul,w,← h]
    simp only [Matrix.mul_assoc]
  obtain ⟨D,hd,hm,hb⟩ := complete_effects g z
  refine ⟨D,hd,hm,?_⟩
  let O : Fin 3 → Sq := fun _ => 0
  have ho (j) : BinaryObservable (O j) := ⟨isHermitian_zero,by simp [O]⟩
  have l : diagLoss (pieces A D) = matchLoss (letters4 A) D :=
    (measurement_split (A,O,D) ⟨ha,ho,hd⟩ 3 hm).2
  have v (i) (hi : i ≠ 3) : (pieces A D i i i).re=t^2/9 := by
    have u : W*(Xᴴ*D i*X)*W=Bᴴ * axis i * B := by
      rw [← hb i hi,conjTranspose_mul,w]
      simp only [Matrix.mul_assoc]
    change ((Xᴴ*D i*X) i i).re=_
    rw [← loss_diag (Xᴴ*D i*X) hi,u,sandwich,conjTranspose_apply,bd i hi]
    simp [Complex.mul_re]
    ring
  have d : pieces A D 3=0 := by simp [pieces,hm]
  rw [← l,diagLoss,Fin.sum_univ_four,v 0 (by decide),v 1 (by decide),v 2 (by decide),d]
  simp
  ring

theorem cyclic_attains : ∀ᶠ p : Triple in 𝓝 contact, ∀ A : Sq,
    fullGram A = chart (replicate3 p) →
    ∃ D : Fin 4 → Sq, NullExclusion D ∧ D 3=0 ∧
      matchLoss (letters4 A) D=cyclicLoss p.1 p.2.1 := by
  let a := fun p : Triple => 1-p.1+Real.sqrt 3*p.2.1
  let b := fun p : Triple => 1+2*p.1
  let c := fun p : Triple => 1-p.1-Real.sqrt 3*p.2.1
  have fa : Continuous a := by unfold a;fun_prop
  have fb : Continuous b := by unfold b;fun_prop
  have fc : Continuous c := by unfold c;fun_prop
  have v : 0 < c contact ∧ c contact < b contact ∧ b contact < a contact := by
    simp only [a,b,c,contact]
    have s := Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<3)
    constructor
    · nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
    · constructor <;> linarith
  filter_upwards [(fc.tendsto _).eventually (Ioi_mem_nhds v.1),
    (fb.sub fc).continuousAt.eventually (Ioi_mem_nhds (sub_pos.mpr v.2.1)),
    (fa.sub fb).continuousAt.eventually (Ioi_mem_nhds (sub_pos.mpr v.2.2))] with p cp cb ba
  have hc : 0 < c p := cp
  have e : c p < b p := sub_pos.mp cb
  have f : b p < a p := sub_pos.mp ba
  have hb := hc.trans e
  have ha := hb.trans f
  obtain ⟨u,q,w,hu,hq,hw,s⟩ := loss_phases (Real.sqrt_pos.mpr hb) (Real.sqrt_nonneg (c p))
    (Real.sqrt_le_sqrt f.le) (Real.sqrt_le_sqrt (e.trans f).le)
  rw [Real.sq_sqrt ha.le] at hu
  rw [Real.sq_sqrt hb.le] at hq
  rw [Real.sq_sqrt hc.le] at hw
  intro A hA
  have h : cyclic (fullGram A) := by
    rw [hA];intro i j;fin_cases i <;> fin_cases j <;> rfl
  have hd : ∀ i,fullGram A i i=1 := hA.symm ▸ chart_diag (replicate3 p)
  have wa : WeightedFour A := by
    apply diag_weighted.mpr
    intro i
    specialize hd i
    rw [fullGram,Matrix.smul_apply,smul_eq_mul] at hd
    linear_combination (1/4:ℂ)*hd
  have r : (fullGram A 0 1).re=p.1 := by simp [hA,chart,replicate3]
  have j : (fullGram A 0 1).im=p.2.1 := by simp [hA,chart,replicate3]
  obtain ⟨B,g,z,d⟩ := loss_factor h (by rw [hA];exact chart_herm _) hd
    (u:=u) (q:=q) (v:=w) (by rw [r,j];exact hu) (by rw [r];exact hq) (by rw [r,j];exact hw)
  simp only [s] at d
  exact loss_lift wa g z d

end
end Birrell.Decode
