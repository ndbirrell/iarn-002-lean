module

public import Birrell.ExWeighted
public import Birrell.ExTransfer

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

open MeasureTheory Filter

/-- It suffices to check each possible omitted label for this single
four-dimensional, compact domain with one fixed projector. -/
def supports (e γ V s τ : ℝ) (z : Data) : Prop :=
  ∀ m, z.2.2 m = 0 →
    pureScore z.1 z.2.1 - γ*loss z ≤ V + s*(charge J (letters4 z.1) τ m - e)

variable {e γ V s τ : ℝ}

theorem support_pure (hl : -1/3 < τ) (hr : τ < 1) (hs : 0 ≤ s)
    (bound : ∀ z ∈ feasible, supports e γ V s τ z)
    {P : Mat} {O : Fin 3 → Mat} {D : Fin 4 → Mat}
    (hp : IsStarProjection P) (rank : P.rank=2)
    (ho : ∀ j, BinaryObservable (O j)) (hd : NullExclusion D) {m} (hm : D m=0)
    {A : Matrix ι (Fin 4) ℂ} (ha : WeightedFour A) :
    pureScore A O - γ*matchLoss (fun i => (4:ℂ) • pureLetters A i) D ≤
      V+s*(charge P (fun i => (4:ℂ) • pureLetters A i) τ m-e) := by
  obtain ⟨T,X,ht,f,g,hx,hc⟩ := scaled_reduce hl hr m hp rank ha
  let W := fun j => Tᴴ * O j * T
  have eq : pureScore X W = pureScore A O := by
    have u (j) : response (pureLetters X) W j = response (pureLetters A) O j := by
      rw [response,response,← f,cmp_walsh,compression_pairing];rfl
    simp only [pureScore,u]
  obtain ⟨F,hF,h0,el⟩ := compress_omitted (X:=X) ht (by rw [f];exact g) hd hm
  rw [f] at el
  have b : pureScore X W - γ*matchLoss (letters4 X) F ≤ V+s*(charge J (letters4 X) τ m-e) :=
    bound (X,W,F) ⟨hx,fun j => (ho j).compress ht,hF⟩ m h0
  rw [eq,el] at b
  linarith [mul_le_mul_of_nonneg_left hc hs]

omit [DecidableEq ι] in
theorem support_average {α : Type} [Fintype α] {v : α → ℝ} {A : α → Matrix ι (Fin 4) ℂ}
    {ρ : Fin 4 → Mat} (hv : ∑ x,v x=1)
    (mix : ∀ i, withPrior ρ i = ∑ x, (v x : ℂ) • pureLetters (A x) i)
    (P : Mat) (O : Fin 3 → Mat) (m : Fin 4) (τ : ℝ) :
    success O ρ = (∑ x, v x * pureScore (A x) O) ∧
    charge P ρ τ m = ∑ x,v x * charge P (fun i => (4:ℂ) • pureLetters (A x) i) τ m := by
  have add (b : ℝ) : b = ∑ x,v x*b := by rw [← Finset.sum_mul,hv,one_mul]
  constructor
  · have avg (j) : response (withPrior ρ) O j = ∑ x, v x * response (pureLetters (A x)) O j := by
      have z : walsh (withPrior ρ) j = ∑ x, (v x : ℂ) • walsh (pureLetters (A x)) j := by
        fin_cases j <;> simp [walsh,mix,smul_add,smul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
      simp [response,z,Matrix.mul_sum,Matrix.mul_smul,trace_sum,Complex.re_sum]
    unfold success
    simp_rw [avg]
    rw [Finset.sum_comm,add (1/2),Finset.sum_div,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by unfold pureScore;rw [← Finset.mul_sum];ring
  · have term (i) : wt τ m i * (P*withPrior ρ i).trace.re =
        ∑ x,v x * (wt τ m i * (P*pureLetters (A x) i).trace.re) := by
      simp only [mix,Matrix.mul_smul,trace_sum,trace_smul,smul_eq_mul,
        Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
        Finset.mul_sum,mul_left_comm (wt τ m i)]
    have u (x i) : withPrior (fun j => (4:ℂ) • pureLetters (A x) j) i = pureLetters (A x) i :=
      by rw [withPrior,smul_smul];norm_num
    simp only [charge,term,u]
    rw [Finset.sum_comm]
    conv_lhs => rw [add 1]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by rw [mul_sub,mul_one,Finset.mul_sum]

theorem support_mixed (hl : -1/3 < τ) (hr : τ < 1) (hs : 0 ≤ s)
    (bound : ∀ z ∈ feasible, supports e γ V s τ z)
    {P : Mat} {O : Fin 3 → Mat} {D : Fin 4 → Mat} {ρ : Fin 4 → Mat}
    (hp : IsStarProjection P) (rank : P.rank=2)
    (ho : ∀ j, BinaryObservable (O j)) (hd : NullExclusion D) {m} (hm : D m=0)
    (hρ : ∀ i, Density (ρ i)) :
    success O ρ - γ*matchLoss ρ D ≤ V+s*(charge P ρ τ m-e) := by
  obtain ⟨v,A,nn,hv,ha,mix⟩ := simultaneous_refinement hρ
  obtain ⟨a,b⟩ := support_average hv mix P O m τ
  rw [a,b,loss_average mix]
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => mul_le_mul_of_nonneg_left
    (support_pure hl hr hs bound hp rank ho hd hm (ha x)) (nn x))
  simp only [mul_add,mul_sub,mul_left_comm (v _),Finset.sum_add_distrib,Finset.sum_sub_distrib] at sum
  simp only [Finset.mul_sum,mul_sub]
  have q : (∑ x, s*(v x*e))=s*e := by rw [← Finset.mul_sum,← Finset.sum_mul,hv,one_mul]
  rw [q] at sum
  simp only [← Finset.sum_mul,hv,one_mul] at sum
  linarith

theorem support_global {ν : Budget} (hl : -1/3 < τ) (hr : τ < 1) (hs : 0 ≤ s)
    (wtmean : ν = .mean → τ = 0)
    (bound : ∀ z ∈ feasible, supports e γ V s τ z)
    {p l : ℝ} (h : strategy ν .three e p l) : p-γ*l ≤ V := by
  obtain ⟨Ω,ms,μ,hμ,c,u,f,ic,iu,if',ht,bd,rfl,rfl⟩ := h
  let q := match ν with | .mean => s | .cap => 0
  have point : ∀ᵐ w ∂μ, u w - γ*f w ≤ V+q*(c w-e) := by
    filter_upwards [ht] with w hw
    obtain ⟨d,ρ,P,O,D,hρ,hp,rank,ho,hd,cap,ec,eu,ef⟩ := hw
    obtain ⟨m,hm⟩ := hd.2.2 rfl
    have t := support_mixed hl hr hs bound hp rank ho ⟨hd.1,hd.2.1,hd.2.2 rfl⟩ hm hρ
    rw [eu,ef,ec]
    cases ν with
    | mean => simpa [charge_eq,wtmean rfl,q] using t
    | cap =>
      simp only [q,zero_mul,add_zero]
      linarith [mul_nonpos_of_nonneg_of_nonpos hs (sub_nonpos.mpr (charge_cap (cap rfl) hl hr m))]
  have le := integral_mono_ae (iu.sub (if'.const_mul γ))
    ((integrable_const V).add ((ic.sub (integrable_const e)).const_mul q)) point
  simp only [Pi.sub_apply,Pi.add_apply,integral_sub iu (if'.const_mul γ),
    integral_const_mul] at le
  have t : Integrable (fun w => q*(c w-e)) μ := (ic.sub (integrable_const e)).const_mul q
  rw [integral_add (integrable_const _) t,integral_const_mul,integral_sub ic (integrable_const _)] at le
  simp only [integral_const,probReal_univ,one_smul] at le
  have z : q*((∫ w,c w ∂μ)-e) ≤ 0 := by
    cases ν
    · exact mul_nonpos_of_nonneg_of_nonpos hs (sub_nonpos.mpr (bd rfl))
    · simp [q]
  linarith

end
end Birrell.Decode
