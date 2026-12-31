module

public import Birrell.DecodeTheorem
public import Birrell.PriceDomain

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Classify
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

variable {ρ : Fin 4 → Matrix ι ι ℂ} {P A : Matrix ι ι ℂ}

private theorem spectrum_unit (h : Density A) :
    ∃ (V : unitary Mat) (d : ι → ℝ), A = spectralMat V d ∧
      (∀ i, 0 ≤ d i) ∧ (∑ i, d i) = 1 := by
  let V := h.1.isHermitian.eigenvectorUnitary
  let d := h.1.isHermitian.eigenvalues
  have he : A = spectralMat V d := spectral_rep h.1.isHermitian
  refine ⟨V,d,he,h.1.eigenvalues_nonneg,?_⟩
  have ht := h.2
  rw [he,spectral_trace] at ht
  simpa using congrArg Complex.re ht

private theorem density_residual (h : Density A) : (A-A*A).PosSemidef := by
  obtain ⟨V,d,hA,p,s⟩ := spectrum_unit h
  have r (i) : 0 ≤ d i - d i*d i := by
    have l := (Finset.single_le_sum (f:=d) (fun j _ => p j) (Finset.mem_univ i)).trans_eq s
    nlinarith [p i]
  have t : (Matrix.diagonal (fun i => ((d i-d i*d i:ℝ):ℂ))).PosSemidef :=
    posSemidef_diagonal_iff.mpr fun i => Complex.zero_le_real.mpr (r i)
  rw [hA,spectral_mul,spectralMat,spectralMat,← Matrix.sub_mul,← Matrix.mul_sub]
  have e : Matrix.diagonal (fun i => (d i:ℂ)) - Matrix.diagonal (fun i => (↑(d i*d i):ℂ)) =
      Matrix.diagonal (fun i => ((d i-d i*d i:ℝ):ℂ)) := by
    ext i j : 2; by_cases hi : i=j <;> simp [hi]
  rw [e]
  exact t.mul_mul_conjTranspose_same _

private theorem pure_of_unit (h : Density A) {X : Mat} (e : A*X=X) (x : X ≠ 0) :
    A*A=A := by
  obtain ⟨V,d,hA,p,s⟩ := spectrum_unit h
  have idV : (V:Mat)ᴴ*(V:Mat) = 1 := V.property.1
  have ir : (V:Mat)*(V:Mat)ᴴ = 1 := V.property.2
  let B := (V:Mat)ᴴ*X
  have b : B ≠ 0 := by
    intro r
    apply x
    have z := congrArg ((V:Mat)*·) r
    change (V:Mat)*((V:Mat)ᴴ*X) = (V:Mat)*0 at z
    rwa [← Matrix.mul_assoc,ir,Matrix.one_mul,Matrix.mul_zero] at z
  have point : ∃ i j, B i j ≠ 0 := by
    by_contra! z
    exact b (by ext i j : 2; exact z i j)
  obtain ⟨i,j,y⟩ := point
  have w : Matrix.diagonal (fun i => (d i:ℂ)) * B = B := by
    rw [hA,spectralMat] at e
    have z := congrArg ((V:Mat)ᴴ*·) e
    change (V:Mat)ᴴ*((V:Mat)*Matrix.diagonal (fun i => (d i:ℂ))*(V:Mat)ᴴ*X) = _ at z
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,idV,Matrix.one_mul,
      Matrix.mul_assoc] at z
    exact z
  have di : d i = 1 := by
    have z := congrArg (fun L : Mat => L i j) w
    rw [Matrix.diagonal_mul] at z
    exact_mod_cast (mul_right_cancel₀ y (z.trans (one_mul _).symm))
  rw [hA,spectral_mul]
  apply congrArg (spectralMat V)
  funext k
  by_cases ne : k=i
  · simp [ne,di]
  have z : d k = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),di] at s
    have l := Finset.single_le_sum (f:=d) (fun j _ => p j)
      (Finset.mem_erase.mpr ⟨ne,Finset.mem_univ k⟩ : k ∈ Finset.univ.erase i)
    linarith [p k]
  simp [z]

/-- Positivity of the slack in the bound on the total population. -/
theorem population_slack (hd : ∀ i, Density (ρ i))
    (orth : ∀ i j, i ≠ j → ρ i * ρ j = 0) : (1 - ∑ i, ρ i).PosSemidef := by
  let S := ∑ i, ρ i
  have sr (i) : S * ρ i = ρ i * ρ i := by
    unfold S
    rw [Finset.sum_mul]
    exact Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ ne => orth j i ne)
  have sy : (S-S*S).PosSemidef := by
    have w : S*S = ∑ i, ρ i*ρ i := by
      change S*(∑ i, ρ i) = _
      rw [Matrix.mul_sum]
      exact Finset.sum_congr rfl fun i _ => sr i
    rw [w,show S = ∑ i, ρ i from rfl,← Finset.sum_sub_distrib]
    exact Matrix.posSemidef_sum _ (fun i _ => density_residual (hd i))
  have sh : Sᴴ=S := (Matrix.posSemidef_sum _ (fun i _ => (hd i).1)).isHermitian.eq
  have v := (posSemidef_conjTranspose_mul_self (1-S)).add sy
  simp only [conjTranspose_sub,conjTranspose_one,sh,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.one_mul,Matrix.mul_one] at v
  convert v using 1
  unfold S
  abel

/-- A mixed state has no component in the eigenspace of total population one. -/
theorem mixed_misses (hd : ∀ i, Density (ρ i))
    (orth : ∀ i j, i ≠ j → ρ i * ρ j = 0)
    (unit : (∑ i, ρ i)*P=P) (i) (h : ρ i * ρ i ≠ ρ i) : ρ i * P = 0 := by
  have sr : ρ i * (∑ j, ρ j) = ρ i * ρ i := by
    rw [Matrix.mul_sum]
    exact Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ ne => orth i j ne.symm)
  by_contra y
  apply h
  apply pure_of_unit (hd i) _ y
  rw [← Matrix.mul_assoc,← sr,Matrix.mul_assoc,unit]

private theorem projection_le (hp : IsStarProjection P) (ha : A.PosSemidef) :
    0 ≤ (A*P).trace.re ∧ ((A*P).trace.re = 0 → A*P=0) := by
  have pr : P*P=P := hp.isIdempotentElem
  have ph : Pᴴ=P := hp.isSelfAdjoint
  have tr : (Pᴴ*A*P).trace=(A*P).trace := by
    rw [ph,Matrix.mul_assoc,trace_mul_comm,Matrix.mul_assoc,pr]
  have v := Complex.nonneg_iff.mp (ha.conjTranspose_mul_mul_same P).trace_nonneg
  rw [tr] at v
  refine ⟨v.1,?_⟩
  intro t
  have z : (A*P).trace=0 := Complex.ext t v.2.symm
  obtain ⟨C,hc⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha.nonneg
  rw [star_eq_conjTranspose] at hc
  have ce : C*P=0 := by
    apply trace_conjTranspose_mul_self_eq_zero_iff.mp
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Pᴴ Cᴴ,← hc,tr,z]
  rw [hc,Matrix.mul_assoc,ce,Matrix.mul_zero]

open scoped Classical in
def pureLettersSet (ρ : Fin 4 → Mat) : Finset (Fin 4) :=
  Finset.univ.filter (fun i => ρ i * ρ i = ρ i)

omit [DecidableEq ι] in
theorem pure_member (i) : i ∈ pureLettersSet ρ ↔ ρ i * ρ i = ρ i := by
  simp [pureLettersSet]

theorem pure_rank (ha : Density A) (h : A*A=A) : A.rank = 1 := by
  have p : IsStarProjection A := ⟨h,ha.1.isHermitian.eq⟩
  have e := projection_rank_trace p
  rw [ha.2,Complex.one_re] at e
  exact_mod_cast e.symm

variable (hd : ∀ i, Density (ρ i)) (orth : ∀ i j, i ≠ j → ρ i * ρ j = 0)
    (hp : IsStarProjection P) (hr : P.rank = 2)
include hd orth hp hr

theorem endpoint_cost : 1/2 ≤ paperCost P ρ := by
  have tr := projection_rank_trace hp
  have t := (projection_le hp (population_slack hd orth)).1
  rw [hr] at tr
  norm_num at tr
  rw [Matrix.sub_mul,Matrix.one_mul,trace_sub,trace_mul_comm,Complex.sub_re] at t
  unfold paperCost
  linarith

private theorem unit_iff : paperCost P ρ = 1/2 ↔ (∑ i, ρ i)*P=P := by
  have tr := projection_rank_trace hp
  rw [hr] at tr
  norm_num at tr
  unfold paperCost
  rw [trace_mul_comm]
  constructor
  · intro h
    have z := (projection_le hp (population_slack hd orth)).2
      (by rw [Matrix.sub_mul,Matrix.one_mul,trace_sub,Complex.sub_re];linarith)
    rw [Matrix.sub_mul,Matrix.one_mul,sub_eq_zero] at z
    exact z.symm
  · intro e
    rw [e,tr]
    norm_num

/-- At the mean endpoint the supplied projection lies inside the direct
sum of the pure-letter rays. -/
theorem endpoint_mean :
    paperCost P ρ = 1/2 ↔ (∑ i ∈ pureLettersSet ρ, ρ i)*P = P := by
  rw [unit_iff hd orth hp hr]
  constructor
  · intro u
    have f : ∑ i ∈ pureLettersSet ρ, ρ i * P = ∑ i, ρ i * P :=
      Finset.sum_subset (Finset.subset_univ _) fun i _ ne =>
        mixed_misses hd orth u i (mt (pure_member i).mpr ne)
    rw [Finset.sum_mul,f,← Finset.sum_mul,u]
  · intro h
    let S := ∑ i, ρ i
    have f (i) (hi : i ∈ pureLettersSet ρ) : S * ρ i = ρ i := by
      unfold S
      rw [Finset.sum_mul,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
        (fun j _ ne => orth j i ne),(pure_member i).mp hi]
    have e : S * (∑ i ∈ pureLettersSet ρ, ρ i) = ∑ i ∈ pureLettersSet ρ, ρ i := by
      rw [Matrix.mul_sum]
      exact Finset.sum_congr rfl f
    calc
      S*P = S*((∑ i ∈ pureLettersSet ρ, ρ i)*P) := by rw [h]
      _ = P := by rw [← Matrix.mul_assoc,e,h]

theorem endpoint_count (hc : paperCost P ρ = 1/2) : 2 ≤ (pureLettersSet ρ).card := by
  have h := (endpoint_mean hd orth hp hr).mp hc
  have t := (projection_le hp.one_sub
    (Matrix.posSemidef_sum (pureLettersSet ρ) (fun i _ => (hd i).1))).1
  have tr := projection_rank_trace hp
  rw [hr] at tr
  norm_num at tr
  rw [Matrix.mul_sub,Matrix.mul_one,h,trace_sub,Complex.sub_re,tr,trace_sum,Complex.re_sum] at t
  simp [fun i => (hd i).2] at t
  exact_mod_cast t

theorem endpoint_cap (cap : ∀ i, 1-(P*ρ i).trace.re ≤ 1/2) :
    ∀ i, ρ i * ρ i = ρ i ∧ (ρ i).rank = 1 ∧ (P*ρ i).trace.re=1/2 := by
  have lo := endpoint_cost hd orth hp hr
  rw [paperCost,Matrix.mul_sum,trace_sum,Complex.re_sum,Fin.sum_univ_four] at lo
  have e : paperCost P ρ = 1/2 := by
    rw [paperCost,Matrix.mul_sum,trace_sum,Complex.re_sum,Fin.sum_univ_four]
    linarith [cap 0,cap 1,cap 2,cap 3]
  intro i
  have h : (P*ρ i).trace.re=1/2 := by
    have w0 := cap 0
    have w1 := cap 1
    have w2 := cap 2
    have w3 := cap 3
    fin_cases i <;> norm_num <;> linarith
  have a : ρ i * ρ i = ρ i := by
    by_contra z
    rw [trace_mul_comm,mixed_misses hd orth ((unit_iff hd orth hp hr).mp e) i z,
      trace_zero,Complex.zero_re] at h
    norm_num at h
  exact ⟨a,pure_rank (hd i) a,h⟩

end
end Birrell.Decode.Classify

