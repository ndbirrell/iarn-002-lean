module

public import Birrell.CrossSpecDefs

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Cross
noncomputable section
set_option maxHeartbeats 750000

variable {B V U q e ω l : ℝ}

/-- Since the two block levels together already exceed the allowance, at
least one of the uncoupled modes must contribute. -/
private theorem pair_cases {A c t L : ℝ} (v : 0 ≤ V) (va : V ≤ A)
    (ht : 0 ≤ t) (hc : t ≤ c) (h : L < 2*c)
    (hp : ∃ i j, i ≠ j ∧ Cost.levels A V c t i + Cost.levels A V c t j ≤ L) :
    V ≤ L ∧ (L-V < A → c-t ≤ L-V) := by
  have p : V + A ≤ L ∨ V + (c-t) ≤ L := by
    obtain ⟨i,j,d,g⟩ := hp
    fin_cases i <;> fin_cases j <;> try exact (d rfl).elim
    all_goals simp [Cost.levels] at g
    all_goals first | (left; linarith) | (right; linarith)
  rcases p with h|h <;> constructor
  · linarith
  · intro; linarith
  · linarith
  · intro; linarith

/-- The smaller block level lies below the residual allowance. Testing the
characteristic polynomial there gives a bound on the link. -/
private theorem pair_bound (b : 0 ≤ B) (v : 0 ≤ V) (av : V ≤ 3-B-V)
    (sq : U^2 ≤ B) (w : 0 ≤ ω) (hi : q < B+ω)
    (hp : ∃ i j, i ≠ j ∧ weightedLevels B V U ω i + weightedLevels B V U ω j ≤ q) :
    V ≤ q ∧ (q-V < 3-B-V → (q-V ≤ B ∨ q-V ≤ ω) →
      (B-(q-V))*(ω-(q-V)) ≤ ω*U^2) := by
  let t := Real.sqrt (((B-ω)/2)^2+ω*U^2)
  have t0 : 0 ≤ t := Real.sqrt_nonneg _
  have ts : t^2 = ((B-ω)/2)^2+ω*U^2 := Real.sq_sqrt (by positivity)
  have tc : t ≤ (B+ω)/2 := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [ts,mul_le_mul_of_nonneg_left sq w]
  have tm : |(B-ω)/2| ≤ t := by
    apply le_of_sq_le_sq _ t0
    rw [sq_abs,ts]
    exact le_add_of_nonneg_right (by positivity)
  obtain ⟨h,f⟩ := pair_cases (t := t) (c := (B+ω)/2) v av t0 tc (by linarith only [hi]) hp
  refine ⟨h, ?_⟩
  intro a x
  have r := f a
  have z : q-V ≤ (B+ω)/2+t := by
    rcases x with x|x
    · linarith only [x,(le_abs_self _).trans tm]
    · linarith only [x,(neg_le_abs _).trans tm]
  nlinarith only [ts,mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr z)]

/-- Mean-budget part of Appendix C. The allowance need only be an upper
bound on the cost, and equality is not needed in the spectral estimate. -/
theorem reduce_mean (b : 0 ≤ B) (v : 0 ≤ V) (av : V ≤ 3-B-V) (u : 0 ≤ U)
    (sq : U^2 ≤ B) (hi : 4*q ≤ 268/1000)
    (hp : ∃ i j, i ≠ j ∧ weightedLevels B V U 1 i + weightedLevels B V U 1 j ≤ 4*q) :
    V ≤ 4*q ∧ (33/100 ≤ B → B ≤ 24/10 → meanLink B (4*q-V) ≤ U) := by
  obtain ⟨l,f⟩ := pair_bound b v av sq (by norm_num) (by linarith) hp
  refine ⟨l,?_⟩
  intro _ _
  exact (Real.sqrt_le_iff).mpr ⟨u, by simpa using f (by linarith) (.inr (by linarith))⟩

/-- Optimize the weighted estimate, also when the minimizing positive
weight degenerates to zero. In the latter case testing a weight proportional
to a putative gap suffices. -/
private theorem cap_dual {a D : ℝ} (ha : 0 ≤ a) (h : a ≤ (36/5)*e)
    (he : 0 ≤ e) (hi : e ≤ 67/1000) (hd : D ≤ 4)
    (hp : ∀ w : ℝ, 0 ≤ w → w*e ≤ 19/100 → w*D ≤ a+w^2*(e*(1-e))) :
    D ≤ 2 * Real.sqrt (a*(e*(1-e))) := by
  have he' : 0 < 1-e := by linarith
  rcases ha.eq_or_lt with z|p
  · rw [← z,zero_mul,Real.sqrt_zero,mul_zero]
    by_contra! d
    let w := D/16
    have hw : 0 < w := by unfold w; positivity
    have hw' : w ≤ 1/4 := by unfold w; linarith
    have r := hp w hw.le (by nlinarith only [mul_le_mul hw' hi he (by norm_num)])
    have g : e*(1-e) ≤ 1 := by nlinarith [sq_nonneg e]
    have l : w^2*(e*(1-e)) ≤ w^2 := by simpa using mul_le_mul_of_nonneg_left g (sq_nonneg w)
    have b : D = 16*w := by unfold w; ring
    rw [← z,b] at r
    nlinarith only [l,r,sq_pos_of_pos hw]
  · have ep : 0 < e := by linarith
    let w := Real.sqrt (a/(e*(1-e)))
    have hw : 0 < w := by unfold w; positivity
    have hw2 : w^2 * (e*(1-e)) = a := by
      unfold w
      rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ (by positivity)]
    have he2 : (w*e)^2 * (1-e) = a*e := by linear_combination e*hw2
    have u : w*e ≤ 19/100 := by
      apply le_of_sq_le_sq _ (by norm_num)
      apply le_of_mul_le_mul_right _ he'
      rw [he2]
      nlinarith only [mul_le_mul_of_nonneg_right h he, pow_le_pow_left₀ he hi 2,hi]
    have rt : Real.sqrt (a*(e*(1-e))) = w*(e*(1-e)) := by
      rw [← hw2,show w^2*(e*(1-e))*(e*(1-e))=(w*(e*(1-e)))^2 by ring,
        Real.sqrt_sq (by positivity)]
    rw [rt]
    apply le_of_mul_le_mul_left _ hw
    nlinarith only [hp w hw.le u,hw2]

/-- The smallest admissible link under individual caps. The weight bound
`ω*e ≤ .19` keeps the necessary pair in the lower part of the spectrum
throughout the retained rectangle, including the zero budget. -/
theorem reduce_cap (bl : 33/100 ≤ B) (br : B ≤ 24/10) (v : 0 ≤ V) (av : V ≤ 3-B-V)
    (u : 0 ≤ U) (sq : U^2 ≤ B) (he : 0 ≤ e) (hi : e ≤ 67/1000)
    (hp : ∀ ω, 0 ≤ ω → ∃ i j, i ≠ j ∧
      weightedLevels B V U ω i + weightedLevels B V U ω j ≤ 3*e+ω*e) :
    V ≤ 3*e ∧ capLink B (3*e-V) e ≤ U := by
  have b : 0 ≤ B := by linarith
  have h0 := (pair_bound b v av sq le_rfl (by linarith) (hp 0 le_rfl)).1
  have vl : V ≤ 3*e := by linarith
  refine ⟨vl,?_⟩
  let l := 3*e-V
  have hl : 0 ≤ l := sub_nonneg.mpr vl
  have le : l ≤ 3*e := by unfold l; linarith
  have ll : l ≤ 201/1000 := by linarith
  have r : 0 ≤ B-l := by linarith
  have g : 0 ≤ 1-e := by linarith
  let a := l*(B-l)
  let D := (B-l)*(1-e)+l*e-U^2
  have ah : a ≤ (36/5)*e := by
    unfold a
    nlinarith only [mul_le_mul le (show B-l ≤ 24/10 by linarith) r (by positivity)]
  have dh : D ≤ 4 := by
    unfold D
    nlinarith only [sq_nonneg U,
      mul_le_mul (show B-l ≤ 24/10 by linarith) (show 1-e ≤ 1 by linarith) g (by norm_num),
      mul_le_mul ll hi he (by norm_num)]
  have m : D ≤ 2 * Real.sqrt (a*(e*(1-e))) := by
    refine cap_dual (by unfold a; positivity) ah he hi dh ?_
    intro w hw we
    have wb : 3*e+w*e < B+w := by nlinarith only [bl,hi,mul_nonneg hw g]
    have m := (pair_bound b v av sq hw wb (hp w hw)).2
      (by linarith only [hi,we,br])
    have p : 3*e+w*e-V ≤ B ∨ 3*e+w*e-V ≤ w := by
      rcases le_total w B with x|x
      · left
        linarith only [hi,v,bl,mul_le_mul_of_nonneg_left hi hw,x]
      · right
        linarith only [hi,v,bl,mul_le_mul_of_nonneg_left hi hw,x]
    unfold D a l
    linear_combination m p
  have r' : 0 ≤ (B-l)*(1-e) := by positivity
  have r'' : 0 ≤ l*e := by positivity
  have k : Real.sqrt (a*(e*(1-e))) =
      Real.sqrt ((B-l)*(1-e))*Real.sqrt (l*e) := by
    rw [← Real.sqrt_mul r']
    unfold a
    ring_nf
  rw [k] at m
  unfold D at m
  change Real.sqrt ((B-l)*(1-e)) - Real.sqrt (l*e) ≤ U
  apply le_of_sq_le_sq _ u
  nlinarith only [m,Real.sq_sqrt r',Real.sq_sqrt r'']

end
end Birrell.Decode.Cross
