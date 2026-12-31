module

public import Birrell.ExTransfer

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

/-- A two-index principal minor controls each coherence. -/
theorem minor {B : M 4 4} (h : B.PosSemidef) (i j : Fin 4) :
    ‖B i j‖^2 ≤ (B i i).re * (B j j).re := by
  have z := (Complex.nonneg_iff.mp (h.submatrix ![i,j]).det_nonneg).1
  have d := (Complex.nonneg_iff.mp (h.diag_nonneg (i:=i))).2
  have e : B j i = star (B i j) := (congrArg (fun X : M 4 4 => X j i) h.isHermitian.eq).symm
  simp only [det_fin_two,submatrix_apply,Matrix.cons_val_zero,Matrix.cons_val_one] at z
  rw [e,Complex.star_def,Complex.mul_conj,Complex.sub_re,Complex.ofReal_re,
    Complex.mul_re,← d,zero_mul,sub_zero] at z
  rw [← Complex.normSq_eq_norm_sq]
  linarith

theorem small_row (u : Fin 4 → Fin 4 → ℝ) (m : Fin 4)
    (nn : ∀ i j, 0 ≤ u i j) (ms : ∀ i, u m i=0)
    (cs : ∀ i, ∑ k,u k i=1) :
    ∃ i j k : Fin 4, i≠j ∧ u k i + u k j ≤ 1 ∧
      ∀ f : Fin 4 → M 4 4, f m=0 → ∑ a,f a = f i + f j + f k := by
  have aux (a b c : Fin 4) (f : ∀ g : Fin 4 → M 4 4, g m=0 → ∑ x,g x=g a+g b+g c)
      (p : a≠b) (q : a≠c) (r : b≠c)
      (t : u a b+u a c+u b a+u b c+u c a+u c b ≤ 3) :
      ∃ i j k : Fin 4, i≠j ∧ u k i + u k j ≤ 1 ∧
      ∀ f : Fin 4 → M 4 4, f m=0 → ∑ x,f x = f i + f j + f k := by
    by_cases x : u a b+u a c ≤ 1
    · exact ⟨b,c,a,r,x,fun g h => by rw [f g h]; abel⟩
    by_cases y : u b a+u b c ≤ 1
    · exact ⟨a,c,b,q,y,fun g h => by rw [f g h]; abel⟩
    exact ⟨a,b,c,p,by linarith,f⟩
  have z := cs 0
  have x := cs 1
  have y := cs 2
  have v := cs 3
  fin_cases m
  · apply aux 1 2 3 ?_ (by decide) (by decide) (by decide)
    · change ∀ i, u 0 i = 0 at ms
      simp [Fin.sum_univ_succ,ms] at x y v
      linarith [nn 1 1,nn 2 2,nn 3 3]
    · intro g h; change g 0=0 at h; simp [Fin.sum_univ_succ,h,add_assoc]
  · apply aux 0 2 3 ?_ (by decide) (by decide) (by decide)
    · change ∀ i, u 1 i = 0 at ms
      simp [Fin.sum_univ_succ,ms] at z y v
      linarith [nn 0 0,nn 2 2,nn 3 3]
    · intro g h; change g 1=0 at h; simp [Fin.sum_univ_succ,h,add_assoc]
  · apply aux 0 1 3 ?_ (by decide) (by decide) (by decide)
    · change ∀ i, u 2 i = 0 at ms
      simp [Fin.sum_univ_succ,ms] at z x v
      linarith [nn 0 0,nn 1 1,nn 3 3]
    · intro g h; change g 2=0 at h; simp [Fin.sum_univ_succ,h,add_assoc]
  · apply aux 0 1 2 ?_ (by decide) (by decide) (by decide)
    · change ∀ i, u 3 i = 0 at ms
      simp [Fin.sum_univ_succ,ms] at z x y
      linarith [nn 0 0,nn 1 1,nn 2 2]
    · intro g h; change g 3=0 at h; simp [Fin.sum_univ_succ,h,add_assoc]

theorem obstruction {A : M 4 4} (ha : WeightedFour A)
    {D : Fin 4 → M 4 4} (hd : NullExclusion D) :
    ∃ i j, i≠j ∧ overlap A i j ≤
      (1/2+2*Real.sqrt (matchLoss (letters4 A) D))^2 := by
  let B := fun k => Aᴴ*D k*A
  let u := fun k i => 4*(B k i i).re
  have ps (k) : (B k).PosSemidef := (hd.1 k).conjTranspose_mul_mul_same A
  have nn (k i) : 0 ≤ u k i :=
    mul_nonneg (by norm_num) (Complex.nonneg_iff.mp (ps k).diag_nonneg).1
  have sb : ∑ k, B k = Aᴴ*A := by
    simp only [B,← Matrix.sum_mul,← Matrix.mul_sum,hd.2.1,Matrix.mul_one]
  have cs (i) : ∑ k, u k i = 1 := by
    unfold u
    rw [← Finset.mul_sum,← Complex.re_sum,← Matrix.sum_apply,sb,diag_weighted.mp ha]
    norm_num
  have col (k i) : u k i ≤ 1 := (Finset.single_le_sum (f:=fun j => u j i)
    (fun j _ => nn j i) (Finset.mem_univ k)).trans (cs i).le
  have tr (i) : u i i = (D i*letters4 A i).trace.re := by
    have eq : (D i * letters4 A i).trace = 4 * (B i i i) := by
      rw [letters4,Matrix.mul_smul,trace_smul,smul_eq_mul]
      congr 1
      simp only [B,Matrix.mul_assoc,Matrix.trace,diag_apply,Matrix.mul_apply,conjTranspose_apply,
        colOuter,of_apply,Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [eq];simp [u]
  let l := matchLoss (letters4 A) D
  have loss : l = ∑ i, u i i := by simp only [l,matchLoss,tr]
  have diag (k) : u k k ≤ l := by
    rw [loss]
    exact Finset.single_le_sum (fun j _ => nn j j) (Finset.mem_univ _)
  have mn (k i j) : (4*‖B k i j‖)^2 ≤ u k i * u k j := by
    unfold u
    nlinarith only [minor (ps k) i j]
  obtain ⟨m,hm⟩ := hd.2.2
  have bm : B m=0 := by simp [B,hm]
  obtain ⟨i,j,k,hij,b,f⟩ := small_row u m nn (by simp [u,bm]) cs
  have ii : 4*‖B i i j‖ ≤ Real.sqrt l := by
    apply Real.le_sqrt_of_sq_le
    exact (mn i i j).trans ((mul_le_of_le_one_right (nn i i) (col i j)).trans (diag i))
  have jj : 4*‖B j i j‖ ≤ Real.sqrt l := by
    apply Real.le_sqrt_of_sq_le
    exact (mn j i j).trans ((mul_le_of_le_one_left (nn j j) (col j i)).trans (diag j))
  have kk : 4*‖B k i j‖ ≤ 1/2 := by
    nlinarith [sq_nonneg (u k i - u k j),mn k i j,nn k i,nn k j]
  have le : 4*‖(Aᴴ*A) i j‖ ≤ 1/2+2*Real.sqrt l := by
    rw [← sb,f B bm,Matrix.add_apply,Matrix.add_apply]
    linarith [norm_add_le (B i i j+B j i j) (B k i j),norm_add_le (B i i j) (B j i j)]
  refine ⟨i,j,hij,?_⟩
  rw [overlap,Complex.normSq_eq_norm_sq]
  nlinarith [pow_le_pow_left₀ (show 0 ≤ 4*‖(Aᴴ*A) i j‖ by positivity) le 2]

end
end Birrell.Decode
