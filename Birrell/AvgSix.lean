module

public import Birrell.AvgBase
public import Birrell.AttSix
public import Birrell.AttFixed
public import Birrell.LatRefine

/-! Compress the four individual leakages, three signed responses and exclusion
loss in a single finite lottery. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.PerInput
open Matrix
open Att (letters)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
variable {d : ℕ} {k : ℕ}

/-- A contraction may leave an unmeasured subspace. Assign the extra
effect to one of the selected labels, so the output bound still holds. -/
private theorem exclusion {T : M d 6} {X : M 6 4} {P : M d d} {D : Fin 4 → M d d}
    (ht : ‖T‖ ≤ 1) (hx : Tᴴ*(T*X)=X) (hr : P.rank = 2) (hd : outputs k D) :
    ∃ G : Fin 4 → M 6 6, outputs k G ∧
      matchLoss (letters (T*X)) D = matchLoss (letters X) G := by
  let B : M 6 6 := 1-Tᴴ*T
  have bp : B.PosSemidef := by
    have norm : ‖Tᴴ*T‖ ≤ 1 := by
      apply (Matrix.l2_opNorm_mul _ _).trans
      rw [Matrix.l2_opNorm_conjTranspose]
      nlinarith [norm_nonneg T]
    have o : BinaryObservable (Tᴴ*T) := ⟨(posSemidef_conjTranspose_mul_self T).isHermitian,norm⟩
    have h : B.IsHermitian := isHermitian_one.sub o.1
    have eig (i) : 0 ≤ h.eigenvalues i := by
      have d := (le_abs_self _).trans (o.bounded h.eigenvectorUnitary i)
      have v := spectral_diag h
      unfold B at v
      rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,
        show (h.eigenvectorUnitary : M 6 6)ᴴ*(h.eigenvectorUnitary : M 6 6) = 1 from
          h.eigenvectorUnitary.property.1] at v
      rw [← Complex.ofReal_re (h.eigenvalues i),← Matrix.diagonal_apply_eq
        (fun j => (h.eigenvalues j : ℂ)) i,← v]
      simp only [Matrix.sub_apply,Matrix.one_apply_eq,Complex.sub_re,Complex.one_re]
      linarith
    rw [spectral_rep h,spectralMat]
    exact (posSemidef_diagonal_iff.mpr (fun i => Complex.zero_le_real.mpr (eig i))).mul_mul_conjTranspose_same _
  have bx : B*X=0 := by rw [show B = 1-Tᴴ*T from rfl,Matrix.sub_mul,Matrix.one_mul,
    Matrix.mul_assoc,hx,sub_self]
  obtain ⟨s,hs,hz⟩ := hd.2.2
  have ne : s.Nonempty := by
    by_contra hn
    have h (i) : D i = 0 := hz i (fun h => hn ⟨i,h⟩)
    have he : (1:M d d) = 0 := by rw [← hd.2.1]; simp [h]
    have he' : P = 0 := by rw [← Matrix.one_mul P,he,Matrix.zero_mul]
    simp [he'] at hr
  obtain ⟨a,ha⟩ := ne
  let G := fun i => Tᴴ*D i*T + if i=a then B else 0
  refine ⟨G,⟨fun i => ?_,?_,s,hs,?_⟩,?_⟩
  · apply ((hd.1 i).conjTranspose_mul_mul_same T).add
    split
    · exact bp
    · exact PosSemidef.zero
  · simp only [G,Finset.sum_add_distrib,← Matrix.sum_mul,← Matrix.mul_sum,hd.2.1,
      Matrix.mul_one,Finset.sum_ite_eq',Finset.mem_univ,ite_true,B]
    abel
  · intro i hi
    have hia : i ≠ a := fun h => hi (h.symm ▸ ha)
    simp [G,hz i hi,hia]
  · apply Finset.sum_congr rfl
    intro i _
    have kill : B*letters X i=0 := by
      rw [letters,Matrix.mul_smul,ray_outer,← Matrix.mul_assoc,show B*ray X i=0 by
        ext a b : 2
        exact congrArg (fun H : M 6 4 => H a i) bx,Matrix.zero_mul,smul_zero]
    have z : (if i=a then B else (0:M 6 6))*letters X i=0 := by
      split
      · exact kill
      · exact Matrix.zero_mul _
    rw [Att.letters_mul,compression_pairing,show G i = Tᴴ*D i*T + if i=a then B else 0 from rfl,
      Matrix.add_mul,z,add_zero]

/-- The span of the four prepared vectors and the two directions in the plane
suffices to realise all eight coordinates of a pure record simultaneously. -/
theorem six_record {A : M d 4} {P : M d d} {O : Fin 3 → M d d} {D : Fin 4 → M d d}
    (ha : WeightedFour A) (hp : IsStarProjection P)
    (hr : P.rank = 2) (ho : ∀ j, BinaryObservable (O j)) (hd : outputs k D) :
    (leaks P (letters A),response (pureLetters A) O,matchLoss (letters A) D) ∈ records 6 k := by
  obtain ⟨T,ht,he,hp'⟩ := Att.plane_contraction A hp hr
  obtain ⟨hpT,hrT⟩ := Att.plane_preserved hp hp'
  let X := Tᴴ*A
  have tx : T*X = A := he
  have hx : Tᴴ * (T*X) = X := by rw [tx]
  have hw : WeightedFour X := by
    apply Att.weights_gram ha
    change (Tᴴ*A)ᴴ * X = _
    rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,tx]
  obtain ⟨G,hg,hl⟩ := exclusion ht hx hr hd
  rw [tx] at hl
  have eq (i) : (P*letters A i).trace = (Tᴴ*P*T*letters X i).trace := by
    rw [← tx,Att.letters_mul,compression_pairing]
  refine ⟨letters X,Tᴴ*P*T,fun j => Tᴴ*O j*T,G,fun i => (Lat.rays_valid hw i).1,
    hpT,hrT.trans hr,fun j => (ho j).compress ht,hg,Prod.ext ?_ (Prod.ext ?_ hl)⟩
  · funext i
    exact congrArg (fun z : ℂ => 1-z.re) (eq i)
  · have u (i) : pureLetters A i = T * pureLetters X i * Tᴴ := by
      rw [← Att.prior,← Att.prior X,← tx]
      rw [withPrior,Att.letters_mul,withPrior,Matrix.mul_smul,Matrix.smul_mul]
    have w (j) : walsh (pureLetters A) j = T * walsh (pureLetters X) j * Tᴴ := by
      fin_cases j <;> simp [walsh,u,Matrix.mul_add,Matrix.mul_sub,Matrix.add_mul,Matrix.sub_mul]
    funext j
    change response (pureLetters A) O j =
      response (withPrior (letters X)) (fun i => Tᴴ*O i*T) j
    simp only [Att.prior,response,w,compression_pairing]

/-- Fixed-population refinement preserves each of the four leakages in every
branch. The other coordinates are recovered with the same probability weights. -/
theorem lift_record {z : Outcome} (h : z ∈ records d k) :
    z ∈ convexHull ℝ (records 6 k) := by
  obtain ⟨ρ,P,O,D,hρ,hp,hr,ho,hd,rfl⟩ := h
  obtain ⟨α,f,v,A,hn,hv,ha,mix,fix⟩ := Att.fixed_refinement hρ hp
  have avg (j) : response (withPrior ρ) O j = ∑ x, v x * response (pureLetters (A x)) O j := by
    have z : walsh (withPrior ρ) j = ∑ x, (v x : ℂ) • walsh (pureLetters (A x)) j := by
      fin_cases j <;> simp [walsh,mix,smul_add,smul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    simp [response,z,Matrix.mul_sum,trace_sum,Complex.re_sum]
  have pl : matchLoss ρ D = ∑ x, v x * matchLoss (letters (A x)) D := by
    have u (i) : ρ i = ∑ x, (v x:ℂ) • letters (A x) i := by
      have s := congrArg (fun B : M d d => (4:ℂ) • B) (mix i)
      simp only [withPrior,smul_smul,Finset.smul_sum] at s
      norm_num at s
      simpa only [letters,smul_smul,mul_comm (4:ℂ)] using s
    simp only [matchLoss,u,Matrix.mul_smul,trace_sum,trace_smul,Complex.re_sum,
      smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Finset.mul_sum]
    rw [Finset.sum_comm]
  let a (x : α) : Outcome :=
    (leaks P ρ,response (pureLetters (A x)) O,matchLoss (letters (A x)) D)
  have mem (x) : a x ∈ records 6 k := by
    have eq : leaks P (letters (A x)) = leaks P ρ := by
      funext i
      rw [leaks,letters,fix]
      rfl
    have h := six_record (ha x) hp hr ho hd
    rw [eq] at h
    exact h
  have tot : ∑ x, v x • a x = (leaks P ρ,response (withPrior ρ) O,matchLoss ρ D) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rw [Prod.fst_sum]
      change ∑ x, v x • leaks P ρ = leaks P ρ
      rw [← Finset.sum_smul,hv,one_smul]
    · rw [Prod.snd_sum,Prod.fst_sum]
      funext j
      rw [Finset.sum_apply]
      exact (avg j).symm
    · rw [Prod.snd_sum,Prod.snd_sum]
      exact pl.symm
  rw [← tot]
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => hn i) hv
    (fun i _ => subset_convexHull ℝ _ (mem i))

end
end Birrell.Decode.PerInput
