module

public import Birrell.CurvGrowth
public import Birrell.CurvSmooth

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

open Filter Topology
local notation "Mat" => M 4 4

theorem tube_prior {H : Mat} (h : H.IsHermitian) (hd : ∀ i,H i i=1) (n : tube H) :
    let A := CFC.sqrt (priorGram H)
    WeightedFour A ∧ Aᴴ*A = priorGram H := by
  have e := sqrt_gram (prior_pos (tube_pos h n)).posSemidef
  refine ⟨diag_weighted.mpr (fun i => ?_),e⟩
  rw [e,priorGram,Matrix.smul_apply,hd,smul_eq_mul,mul_one]

theorem spec_zero {V : unitary Mat} {s : Fin 4 → ℝ} (h : spectralMat V s = 0) (i) :
    s i=0 := by
  have vv : (V:Mat)ᴴ*(V:Mat)=1 := V.property.1
  have d : (V:Mat)ᴴ*spectralMat V s*(V:Mat) = Matrix.diagonal fun j => (s j : ℂ) := by
    rw [spectralMat,← Matrix.mul_assoc,← Matrix.mul_assoc,
        vv,Matrix.one_mul,Matrix.mul_assoc,vv,Matrix.mul_one]
  rw [h,Matrix.mul_zero,Matrix.zero_mul] at d
  simpa using congrArg (fun A : Mat => A i i) d.symm

theorem centre_ordered {q a b : ℝ} {V : unitary Mat}
    (ho : Ordered q a b) (he : priorGram contactGram=spectralMat V (spec q a b)) :
    q=critical ∧ a=0 ∧ b=0 := by
  let s := fun i => 4 * spec q a b i
  have h : contactGram=spectralMat V s := four_spec he
  have z := sub_eq_zero.mpr centre_id
  rw [h,spec_residual] at z
  have e (i) : (s i-1)^2=3/4 := sub_eq_zero.mp (spec_zero z i)
  have hs : Antitone s := fun _ _ l => mul_le_mul_of_nonneg_left (ho.desc l) (by norm_num)
  obtain ⟨_,l,r⟩ := separated (h ▸ centre_mem : tube (spectralMat V s)) hs
    (by unfold s;rw [← Finset.mul_sum,spec_sum,mul_one])
  have f (i) (hi : 1 < s i) : s i=2-2*critical := by
    nlinarith [e i,critical_square,critical_range.2]
  have g (i) (hi : s i < 1) : s i=2*critical := by
    nlinarith [e i,critical_square,critical_range.2]
  have u := f 0 (l.trans_le (hs (show (0:Fin 4) ≤ 1 by decide)))
  have v := f 1 l
  have w := g 2 r
  simp [s,spec] at u v w
  exact ⟨by linarith,by linarith,by linarith⟩

theorem centre_values : tailCost contactGram = critical ∧ rawScore contactGram = R critical := by
  let A := CFC.sqrt (priorGram contactGram)
  have hm : contactGram.IsHermitian := by rw [← chart_center];exact chart_herm _
  have hd (i) : contactGram i i=1 := by rw [← chart_center];exact chart_diag _ _
  obtain ⟨ha,hg⟩ := tube_prior hm hd centre_mem
  obtain ⟨q,a,b,V,ho,he⟩ := gram_spectrum ha
  rw [hg] at he
  obtain ⟨rfl',az,bz⟩ := centre_ordered ho he
  subst q a b
  refine ⟨tail_spec centre_mem ho he,?_⟩
  have t : Aᴴ*A=spectralMat V (spec critical 0 0) := hg.trans he
  have pair := (frame_pairs critical_range.1.le critical_range.2.le ha t).2
  have be (j : Fin 3) : bias A j = C critical := by
    have e : overlap A 0 j.succ=1/4 := by
      rw [overlap,show Aᴴ*A=priorGram contactGram from hg]
      fin_cases j <;> norm_num [priorGram,contactGram,Matrix.one_apply]
    rw [pair j 0 j.succ (by fin_cases j <;> decide) (by fin_cases j <;> rfl)] at e
    have z := C_sq critical_range.1.le critical_range.2.le
    unfold S at z
    nlinarith [critical_square,bias_nn A j,C_pos critical_range.1.le critical_range.2.le]
  change best A = _
  simp [best,be,R]
  ring

end
end Birrell.Decode
