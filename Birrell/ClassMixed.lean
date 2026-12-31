module

public import Birrell.ClassPaired
public import Birrell.ClassSignTransfer

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Classify
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ
local notation "Cols" => Matrix ι (Fin 4) ℂ
variable {P : Matrix ι ι ℂ} {O : Fin 3 → Matrix ι ι ℂ} {ρ : Fin 4 → Matrix ι ι ℂ}
    {A : Matrix ι (Fin 4) ℂ} {e : ℝ} {u : Fin 3 → ℝ}

/-- Equality in any supporting direction below the endpoint excludes
every nontrivial spectral mixture, including directions with zero entries. -/
theorem mixed_paired {e : ℝ} (lo : 0 ≤ e) (hi : e ≤ 1/2)
    (hp : IsStarProjection P) (hr : P.rank ≤ 2)
    (hO : ∀ j, BinaryObservable (O j)) (hρ : ∀ i, Density (ρ i)) (u : Fin 3 → ℝ) :
    e < 1/2 →
      margin e u (response (withPrior ρ) O) (projectorCost P (meanState ρ)) = 0 →
      ∃ A, (∀ i, withPrior ρ i = pureLetters A i) ∧ Paired e P A ∧
      projectorCost P (A*Aᴴ) = e := by
  choose w X sp using fun i => density_spectrum (hρ i)
  let v (x : Fin 4 → ι) := ∏ i, w i (x i)
  let A (x : Fin 4 → ι) : Matrix ι (Fin 4) ℂ := of fun a i => X i a (x i)
  have hw (i : Fin 4) := (sp i).2.1
  have hv : ∑ x, v x = 1 := draw_total w hw
  have ha (x) : WeightedFour (A x) := fun i => (sp i).2.2.1 (x i)
  have mix (i) : withPrior ρ i = ∑ x, (v x : ℂ) • pureLetters (A x) i := by
    ext a b : 2
    rw [withPrior, (sp i).2.2.2 a b, Matrix.sum_apply]
    exact (draw_marginal w hw i (fun k => X i a k * star (X i b k))).symm
  rw [margin_average hv mix]
  have pp (x) := paired_margin lo hi hp hr hO u (ha x)
  have nn (x) (_ : x ∈ Finset.univ) := mul_nonneg
    (show 0 ≤ v x from Finset.prod_nonneg fun i _ => (sp i).1 (x i)) (pp x).1
  intro lt hz
  have same (x) (nx : v x ≠ 0) := (pp x).2 lt
    ((mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg nn).mp hz x (Finset.mem_univ _))).resolve_left nx)
  obtain ⟨x,_,nx⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ x,v x ≠ 0 by rw [hv];norm_num)
  obtain ⟨top,_,pair,cost⟩ := same x nx
  refine ⟨A x,fun i => ?_,⟨ha x,pair,top⟩,cost⟩
  rw [mix]
  have eq (y) (ny : v y ≠ 0) : pureLetters (A y) i = pureLetters (A x) i := by
    let z := Function.update x i (y i)
    have nz : v z ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro k hk
      by_cases h : k=i
      · subst k
        simpa [z] using (Finset.prod_ne_zero_iff.mp ny i hk)
      · simpa [z,h] using (Finset.prod_ne_zero_iff.mp nx k hk)
    have m := (same z nz).1.trans (same x nx).1.symm
    rw [← pure_mean,← pure_mean,Finset.sum_mul,Finset.sum_mul,← sub_eq_zero,← Finset.sum_sub_distrib,
      Finset.sum_eq_single i] at m
    · rw [show pureLetters (A y) i = pureLetters (A z) i by ext a b : 2; simp [pureLetters,A,z]]
      exact one_letter lt hp (same z nz).2.1 (same x nx).2.1 i (sub_eq_zero.mp m)
    · intro k _ h
      simp [pureLetters,A,z,h]
    · simp
  calc
    _ = ∑ y, (v y : ℂ) • pureLetters (A x) i := Finset.sum_congr rfl fun y _ => by
      by_cases ny : v y = 0
      · simp [ny]
      · rw [eq y ny]
    _ = _ := by rw [← Finset.sum_smul,← Complex.ofReal_sum,hv];simp

/-- The norm formula and the paired overlaps for the actual signed
operators, also when the signal space is larger than four dimensions. -/
theorem paired_law (lo : 0 ≤ e) (hi : e ≤ 1/2) (ha : Paired e P A) :
    let β := fun j => traceNorm (walsh (pureLetters A) j)
    (∑ j, (β j)^2) = S e ∧
    ∀ j i l, i ≠ l → signD j i = signD j l →
      16*Complex.normSq ((Aᴴ*A) i l) = (β j)^2 - 4*(1-e)*e := by
  obtain ⟨hw,⟨V,hg⟩,_⟩ := ha
  have ho : Ordered e 0 0 := ⟨lo,hi,le_rfl,le_rfl,lo,by linarith⟩
  obtain ⟨T,ht,f,g⟩ := transport ho.nn hg
  have hx : WeightedFour (frame V (spec e 0 0)) := by
    rw [diag_weighted,frame_gram V ho.nn,← hg]
    exact diag_weighted.mp hw
  obtain ⟨z,k⟩ := frame_pairs lo hi hx (frame_gram V ho.nn)
  simp only [transport_norm ht f g]
  refine ⟨(sub_eq_zero.mp z).symm,?_⟩
  intro j i l h s
  simpa only [overlap,frame_gram V ho.nn,hg] using k j i l h s

theorem norm_bound (hO : ∀ j, BinaryObservable (O j)) (A : Cols) (j : Fin 3) :
    |response (pureLetters A) O j| ≤ traceNorm (walsh (pureLetters A) j) := by
  have hh := signed_hermitian A j
  have o : BinaryObservable (-O j) := ⟨(hO j).1.neg,by rw [norm_neg];exact (hO j).2⟩
  have h := trace_le_traceNorm hh o.bounded
  rw [neg_mul,trace_neg,Complex.neg_re] at h
  exact abs_le.mpr ⟨neg_le.mp h,trace_le_traceNorm hh (hO j).bounded⟩

theorem paired_best (lo : 0 ≤ e) (hi : e ≤ 1/2) (hO : ∀ j, BinaryObservable (O j))
    (ha : Paired e P A) (eq : ∑ j, (response (pureLetters A) O j)^2 = S e) :
    ∀ j, |response (pureLetters A) O j| = traceNorm (walsh (pureLetters A) j) := by
  let β := fun j => traceNorm (walsh (pureLetters A) j)
  let v := response (pureLetters A) O
  have t (j) (_ : j ∈ Finset.univ) : 0 ≤ (β j)^2 - (v j)^2 :=
    sub_nonneg.mpr (sq_le_sq.mpr ((norm_bound hO A j).trans (le_abs_self _)))
  have z : ∑ j, ((β j)^2 - (v j)^2) = 0 := by
    rw [Finset.sum_sub_distrib,show ∑ j, (β j)^2 = S e from (paired_law lo hi ha).1,← eq]
    exact sub_self _
  intro j
  have n : |v j| ≤ β j := norm_bound hO A j
  have q := (Finset.sum_eq_zero_iff_of_nonneg t).mp z j (Finset.mem_univ _)
  exact (sq_eq_sq₀ (abs_nonneg _) ((abs_nonneg _).trans n)).mp (by rw [sq_abs];exact (sub_eq_zero.mp q).symm)

end
end Birrell.Decode.Classify
