module

public import Birrell.CrossCovered
public import Birrell.CrossSpec
public import Birrell.CrossReduce

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Cross
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
set_option maxHeartbeats 900000

variable {ν : Budget} {e q p l B V U : ℝ}

/-- The smaller eigenvalue of the coupled block is nonnegative, so
the squared link is bounded by the weight of the constant mode. -/
private theorem link_sq (h : ∀ i, 0 ≤ weightedLevels B V U 1 i) : U^2 ≤ B := by
  have t : Real.sqrt (((B-1)/2)^2+1*U^2) ≤ (B+1)/2 := sub_nonneg.mp (h 3)
  have b := pow_le_pow_left₀ (Real.sqrt_nonneg _) t 2
  rw [Real.sq_sqrt (by positivity)] at b
  linarith

/-- Apply the weighted spectral inequality before removing the ambient
dimension. The mean-cost pair uses the actual supplied plane. For caps
one may instead use any common upper allowance for all four letters. -/
theorem seed_coordinates (h : seed ν e q p l) :
    ∃ (B V U : ℝ) (W : M 4 4), fullGram W = gram3 (point B V U) ∧
      0 ≤ B ∧ 0 ≤ V ∧ V ≤ 3-B-V ∧ 0 ≤ U ∧ U^2 ≤ B ∧
      p ≤ score3 (point B V U) ∧ loss3 (3-B-V) B V ≤ l ∧
      p ≤ R 0 + 2/Real.sqrt 3 * q ∧ 0 ≤ q ∧
      (∃ i j, i ≠ j ∧ weightedLevels B V U 1 i + weightedLevels B V U 1 j ≤ 4*q) ∧
      (ν = .cap → ∀ t, e ≤ t → ∀ ω, 0 ≤ ω → ∃ i j, i ≠ j ∧
        weightedLevels B V U ω i + weightedLevels B V U ω j ≤ 3*t+ω*t) := by
  obtain ⟨d,A,P,O,D,B,V,U,hw,hp,hr,ho,hd,hm,hg,hB,hV,hVA,hU,cap,rfl,rfl,rfl⟩ := h
  obtain ⟨X,hX,rX,lX,dX⟩ := project_gram hp hr hg
  obtain ⟨⟨W,g⟩,s,z,r⟩ := transfer hw hp hr ho hd hm hg
  obtain ⟨nn,i,j,ij,pair⟩ := weighted_leak hU (show (0:ℝ) ≤ 1 by norm_num) hX rX lX
  have f : weightedLevels B V U 1 i + weightedLevels B V U 1 j ≤ 4*paperCost P (physical A) := by
    refine pair.trans (le_of_eq ?_)
    rw [paperCost,Matrix.mul_sum,trace_sum,Complex.re_sum]
    simp only [Fin.sum_univ_four,ite_self,one_mul,dX]
    ring
  have q0 : 0 ≤ paperCost P (physical A) := by linarith only [nn i,nn j,f]
  refine ⟨B,V,U,W,g,hB,hV,hVA,hU,link_sq nn,s,z,r,q0,⟨i,j,ij,f⟩,?_⟩
  intro hc t ht ω hω
  obtain ⟨_,a,b,ab,bound⟩ := weighted_leak hU hω hX rX lX
  refine ⟨a,b,ab,bound.trans ?_⟩
  have c (k) := (cap hc k).trans ht
  simp only [Fin.sum_univ_four,dX]
  norm_num
  linarith only [c 0,c 1,c 2,mul_le_mul_of_nonneg_left (c 3) hω]

private theorem retained (n : ¬ 2.4 ≤ max (3-B-V) B) (v : V ≤ 0.268) :
    0.33 ≤ B ∧ B ≤ 2.4 := by
  obtain ⟨l,r⟩ := max_lt_iff.mp (lt_of_not_ge n)
  constructor <;> linarith

/-- The mean certificate is affine in the cost of the component, which
can itself be above the threshold. Apply the tangent tail in that case
when the cost reaches contact. -/
theorem mean_component (cover : Covered false) (h : seed .mean e q p l) :
    p-l/5+1.413396*(0.0027489-q) ≤ 0.78867508 := by
  obtain ⟨B,V,U,W,g,hB,hV,hVA,hU,sq,w,z,r,q0,pair,_⟩ := seed_coordinates h
  rcases le_or_gt critical q with high|low
  · linarith only [mean_tail high r,(seed_trial h).nonneg]
  have q4 : 4*q ≤ 268/1000 := by linarith only [low,critical_cutoffs.2]
  obtain ⟨v,link⟩ := reduce_mean hB hV hVA hU sq q4 pair
  have a := hV.trans hVA
  by_cases big : 2.4 ≤ max (3-B-V) B
  · have t := (large_bounds a hB hV (by ring) big q0 r).1
    linarith only [t,z]
  have vm : V ≤ 0.268 := by linarith only [v,q4]
  obtain ⟨bl,br⟩ := retained big vm
  have u := link (by linarith only [bl]) (by linarith only [br])
  have c := cover B V U (4*q-V) W g bl br hV a (sub_nonneg.mpr v)
    (by simpa only [Bool.false_eq_true,ite_false] using
      And.intro vm (And.intro (by linarith only [hV,q4] : 4*q-V ≤ 0.268) u))
  simp only [Bool.false_eq_true,ite_false] at c
  linarith only [c,w,z]

/-- The caps at any smaller budget also satisfy the weighted inequalities
at the certified endpoint. This permits a single cap rectangle. -/
theorem cap_component (cover : Covered true) (he : e ≤ 0.0027809) (h : seed .cap e q p l) :
    p-l/5 ≤ 0.78867508 := by
  obtain ⟨B,V,U,W,g,hB,hV,hVA,hU,sq,w,z,r,q0,pair,weights⟩ := seed_coordinates h
  have q1 := (seed_trial h).cap.trans he
  have v := (reduce_mean hB hV hVA hU sq (by linarith only [q1]) pair).1
  have a := hV.trans hVA
  by_cases big : 2.4 ≤ max (3-B-V) B
  · have t := (large_bounds a hB hV (by ring) big q0 r).2 q1
    linarith only [t,z]
  obtain ⟨bl,br⟩ := retained big (by linarith only [v,q1])
  obtain ⟨vm,u⟩ := reduce_cap (by linarith only [bl] : 33/100 ≤ B)
    (by linarith only [br]) hV hVA hU sq (by norm_num : (0:ℝ) ≤ 0.0027809)
    (by norm_num) (weights rfl _ he)
  have c := cover B V U 0 W g bl br hV a le_rfl (by simp only [ite_true]; exact ⟨vm,True.intro,u⟩)
  simp only [ite_true,add_zero] at c
  linarith only [c,w,z]

/-- Proposition 1 reduced to the two deterministic box estimates. -/
theorem crossings (hm : Covered false) (hc : Covered true) :
    (0.0027489 ≤ cyclicCrossing .mean ∧ cyclicCrossing .mean ≤ 0.0027490) ∧
    (0.0027809 ≤ cyclicCrossing .cap ∧ cyclicCrossing .cap ≤ 0.0027810) := by
  refine ⟨⟨?_,cyclic_upper.1⟩,⟨?_,cyclic_upper.2⟩⟩
  · apply lower_crossing (s:=1.413396) (by norm_num) (by intro h; cases h)
    intro e _ q p l h
    exact (mean_component hm h).trans (by linarith [target_decimal.1])
  · apply lower_crossing (s:=0) le_rfl (fun _ => rfl)
    intro e he q p l h
    rw [zero_mul,add_zero]
    exact (cap_component hc he.2 h).trans (by linarith [target_decimal.1])

end
end Birrell.Decode.Cross
