module

public import Birrell.CrossNumbers
public import Birrell.CrossLoss
public import Birrell.CrossRoot

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Cross
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section


variable {B V U t a b v r z : ℝ} {W : M 4 4}

theorem test_lower (he : fullGram W = gram3 (point B V U))
    (f : Test B V U t ∧ 0 < biasC (point B V U)) :
    t < (biasP (point B V U))^2 ∧ 1/2+Real.sqrt t/4 < score3 (point B V U) := by
  obtain ⟨n,h⟩ := cyclic_branch he
  have l := root_lower (cyclic_polynomial he) h f.1.1 f.1.2.2 f.2
  have d : Real.sqrt t < biasP (point B V U) :=
    (Real.sqrt_lt_sqrt f.1.1.le l).trans_eq (Real.sqrt_sq n)
  refine ⟨l,?_⟩
  unfold biasP at d
  unfold score3 gram3
  linarith

theorem witness_score (he : fullGram W = gram3 (point B V U))
    (f : Test B V U t ∧ 0 < biasC (point B V U))
    (hab : B ≤ 3-B-V) (ha : 0 ≤ a) (ea : 3-B-V ≤ a^2)
    (eb : b^2 ≤ B) (ev : v^2 ≤ V) (er : r^2 ≤ t) (d : 0 ≤ a-b-v)
    (z0 : z ≤ 1/2+r/4-(a-b-v)^2/15) :
    z < score3 (point B V U) - loss3 (3-B-V) B V / 5 := by
  have a1 := Real.sqrt_le_iff.mpr ⟨ha,ea⟩
  have b1 := Real.le_sqrt_of_sq_le eb
  have v1 := Real.le_sqrt_of_sq_le ev
  have r1 := Real.le_sqrt_of_sq_le er
  have m : max (|Real.sqrt (3-B-V)-Real.sqrt B|-Real.sqrt V) 0 ≤ a-b-v := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt hab))]
    exact max_le (by linarith) d
  have m2 := pow_le_pow_left₀ (le_max_right _ _) m 2
  unfold loss3
  linarith only [m2,r1,z0,(test_lower he f).2]

theorem mean_score (he : fullGram W = gram3 (point meanB meanV meanU)) :
    0.788675136 < score3 (point meanB meanV meanU) -
      loss3 (3-meanB-meanV) meanB meanV / 5 := by
  apply witness_score he mean_test (a:=1.33251084424) (b:=1.10300317315)
    (v:=0.08831109783) (r:=1.16001693823) <;> norm_num [meanB,meanV]

theorem cap_score (he : fullGram W = gram3 (point capB capV capU)) :
    0.78867518 < score3 (point capB capV capU) -
      loss3 (3-capB-capV) capB capV / 5 := by
  apply witness_score he cap_test (a:=1.33149027034) (b:=1.10460626469)
    (v:=0.08353837441) (r:=1.16018020367) <;> norm_num [capB,capV]

end
end Birrell.Decode.Cross
