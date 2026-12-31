module

public import Birrell.BrBiasScalar
public import Birrell.BrBiasMoments

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
local notation "Mat" => M 4 4
set_option maxHeartbeats 3500000


theorem cyclic_raw {A : Mat} {p : Triple} (he : fullGram A = chart (replicate3 p)) :
    biasP p = 2*bias A 0 := by
  let B := relabel rotateLabels (fun _ => 1) A
  have e : fullGram B = fullGram A := by
    unfold B
    rw [relabel_gram,he]
    simp only [gauge,diagonal_one,conjTranspose_one,Matrix.one_mul,Matrix.mul_one]
    exact (chart_spin (replicate3 p)).symm
  have b : bias A=bias B := equal_gram_bias (by
    unfold fullGram at e
    exact (smul_right_injective _ (by norm_num : (4:ℂ) ≠ 0)) e.symm)
  have h := relabel_outer rotateLabels (u:=fun _ => 1) (by simp) A
  have u : bias A 0 = bias A 2 := by
    apply (congrFun b 0).trans
    unfold bias
    unfold B
    rw [h]
    have l : walsh (fun i => colOuter A A (rotateLabels i)) 0 = -walsh (colOuter A A) 2 := by
      simp [walsh,rotateLabels,cycle]; abel
    rw [l,traceNorm,traceNorm,CFC.abs_neg]
  have v : bias A 2 = bias A 1 := by
    apply (congrFun b 2).trans
    unfold bias
    unfold B
    rw [h]
    have l : walsh (fun i => colOuter A A (rotateLabels i)) 2 = -walsh (colOuter A A) 1 := by
      simp [walsh,rotateLabels,cycle]; abel
    rw [l,traceNorm,traceNorm,CFC.abs_neg]
  rw [biasP,← he,raw_as_bias]
  simp [Fin.sum_univ_succ,u,v]
  ring

theorem cyclic_polynomial {A : Mat} {p : Triple} (he : fullGram A = chart (replicate3 p)) :
    biasP p ^ 2 * ((biasP p ^ 2 - biasC p) ^ 2 - 4 * biasA p) = biasK p ^ 2 := by
  let X := (4:ℂ) • (A * pairDiag)
  let Y := Aᴴ
  let Z := walsh (colOuter A A) 0
  have xy : X*Y = (4:ℂ) • Z := by
    rw [show X = (4:ℂ) • (A * pairDiag) from rfl, Matrix.smul_mul]
    congr 1
    ext i j : 2
    simp [Y,Z,walsh,colOuter,pairDiag,Matrix.mul_apply,Fin.sum_univ_succ]
    ring
  have yx : Y*X = cyclicSigned p := by
    rw [cyclicSigned,← he,fullGram]
    simp only [Y,X,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc]
  obtain ⟨W,h⟩ := column_sign A 0
  rw [cyclic_raw he]
  refine bias_polynomial h ?_ ?_ ?_ ?_
  · have ht := cyclicSigned_one p
    rw [← yx,trace_mul_comm,xy,trace_smul,smul_eq_mul] at ht
    exact (mul_eq_zero.mp ht).resolve_left (by norm_num)
  · have t : (X*Y*(X*Y)).trace = (Y*X*(Y*X)).trace := by
      rw [← Matrix.mul_assoc,trace_mul_comm _ Y]
      simp only [Matrix.mul_assoc]
    rw [xy,yx,Matrix.smul_mul,Matrix.mul_smul,smul_smul,trace_smul,smul_eq_mul,cyclicSigned_two] at t
    norm_num at t
    exact t
  · have t : (X*Y*(X*Y)*(X*Y)).trace = (Y*X*(Y*X)*(Y*X)).trace := by
      rw [← Matrix.mul_assoc (X*Y*(X*Y)) X Y,trace_mul_comm _ Y]
      simp only [Matrix.mul_assoc]
    simp only [xy,yx,Matrix.smul_mul,Matrix.mul_smul,smul_smul,trace_smul,smul_eq_mul,cyclicSigned_three] at t
    norm_num at t
    exact t
  · have t : (X*Y).det = (Y*X).det := by rw [det_mul,det_mul,mul_comm]
    rw [xy,yx,det_smul,cyclicSigned_det] at t
    norm_num at t
    exact t

theorem cyclic_bias : ∀ᶠ p : Triple in 𝓝 contact,
    biasP p ^ 2 * ((biasP p ^ 2 - biasC p) ^ 2 - 4 * biasA p) = biasK p ^ 2 := by
  have c : Continuous (fun p : Triple => chart (replicate3 p)) :=
    chart_cont.comp (show Continuous replicate3 by unfold replicate3;fun_prop)
  have n : tube (chart (replicate3 contact)) := by
    change tube (chart centerH)
    rw [chart_center]
    exact centre_mem
  filter_upwards [(c.tendsto contact).eventually (tube_open.mem_nhds n)] with p hp
  obtain ⟨_,e⟩ := tube_prior (chart_herm (replicate3 p)) (chart_diag _) hp
  exact cyclic_polynomial (A:=CFC.sqrt (priorGram (chart (replicate3 p)))) (by
    rw [fullGram,e,priorGram,smul_smul]; norm_num)

end
end Birrell.Decode
