module

public import Birrell.CrossTransfer
public import Birrell.CrossWitness

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Cross
open Matrix MeasureTheory Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {d : ℕ} {W : M d 4} {P : M d d} {O : Fin 3 → M d d}
    {D : Fin 4 → M d d} {ν : Budget} {e q p l t s : ℝ}

theorem physical_density (hw : WeightedFour W) (i : Fin 4) : Density (physical W i) := by
  constructor
  · rw [physical,ray_outer]
    exact (posSemidef_self_mul_conjTranspose _).smul (by norm_num)
  · have h : (pureLetters W i).trace = 1/4 := by
      have eq := diag_weighted.mp hw i
      simpa [Matrix.trace,Matrix.mul_apply,pureLetters,mul_comm] using eq
    rw [physical,trace_smul,h]
    norm_num

theorem physical_trial (hw : WeightedFour W) (hp : IsStarProjection P) (hr : P.rank = 2)
    (ho : ∀ j, BinaryObservable (O j)) (hd : NullExclusion D)
    (cap : ν = .cap → ∀ i, 1-(P*physical W i).trace.re ≤ e) :
    trial ν .three e (paperCost P (physical W)) (pureScore W O) (matchLoss (physical W) D) := by
  refine ⟨d,physical W,P,O,D,physical_density hw,hp,hr,ho,
    ⟨hd.1,hd.2.1,fun _ => hd.2.2⟩,cap,rfl,?_,rfl⟩
  have prior : withPrior (physical W) = pureLetters W := by
    funext i
    rw [withPrior,physical,smul_smul]
    norm_num
  rw [success,prior]
  rfl

/-- A single cyclic component in canonical label and phase coordinates.
Its ambient dimension and plane are arbitrary. The omitted label is 3. -/
def seed (ν : Budget) (e q p l : ℝ) : Prop :=
  ∃ (d : ℕ) (W : M d 4) (P : M d d) (O : Fin 3 → M d d) (D : Fin 4 → M d d)
    (B V U : ℝ), WeightedFour W ∧ IsStarProjection P ∧ P.rank = 2 ∧
    (∀ j, BinaryObservable (O j)) ∧ NullExclusion D ∧ D 3 = 0 ∧
    (4:ℂ) • (Wᴴ*W) = gram3 (point B V U) ∧
    0 ≤ B ∧ 0 ≤ V ∧ V ≤ 3-B-V ∧ 0 ≤ U ∧
    (ν = .cap → ∀ i, 1-(P*physical W i).trace.re ≤ e) ∧
    q = paperCost P (physical W) ∧ p = pureScore W O ∧ l = matchLoss (physical W) D

/-- Arbitrary shared randomness. The canonically labelled data can vary
with the seed and only their three recorded real statistics are integrated. -/
def family (ν : Budget) (e p l : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
    (c u v : Ω → ℝ), Integrable c μ ∧ Integrable u μ ∧ Integrable v μ ∧
    (∀ᵐ w ∂μ, seed ν e (c w) (u w) (v w)) ∧
    (ν = .mean → (∫ w,c w ∂μ) ≤ e) ∧ p = (∫ w,u w ∂μ) ∧ l = ∫ w,v w ∂μ

def improving (ν : Budget) (e : ℝ) : Prop :=
  0 ≤ e ∧ ∃ p l, family ν e p l ∧ R 0 < p-l/5

def cyclicCrossing (ν : Budget) := sInf {e | improving ν e}

theorem seed_trial (h : seed ν e q p l) : trial ν .three e q p l := by
  obtain ⟨d,A,P,O,D,B,V,U,hw,hp,hr,ho,hd,_,_,_,_,_,_,cap,rfl,rfl,rfl⟩ := h
  exact physical_trial hw hp hr ho hd cap

theorem family_strategy (h : family ν e p l) : strategy ν .three e p l := by
  obtain ⟨Ω,m,μ,hμ,c,u,v,ic,iu,iv,ht,bd,rfl,rfl⟩ := h
  exact ⟨Ω,m,μ,hμ,c,u,v,ic,iu,iv,ht.mono (fun _ a => seed_trial a),bd,rfl,rfl⟩

theorem single_family (h : seed ν e q p l) (hc : q ≤ e) : family ν e p l := by
  refine ⟨Unit,⊤,Measure.dirac (),inferInstance,fun _ => q,fun _ => p,fun _ => l,
    integrable_const _,integrable_const _,integrable_const _,Eventually.of_forall fun _ => h,
    fun _ => ?_,?_,?_⟩ <;> simp [hc]

theorem choice_improving {B V U : ℝ} (c : Choice ν e) (he : 0 ≤ e)
    (hg : fullGram c.z.1 = gram3 (point B V U)) (hb : 0 ≤ B) (hv : 0 ≤ V)
    (hva : V ≤ 3-B-V) (hu : 0 ≤ U) (h : R 0 < c.value (1/5)) :
    improving ν e := by
  have z : seed ν e e (pureScore c.z.1 c.z.2.1) (loss c.z) :=
    ⟨4,c.z.1,J,c.z.2.1,c.z.2.2,B,V,U,c.ok.1,J_proj,J_rank,c.ok.2.1,c.ok.2.2,c.omitted,
      hg,hb,hv,hva,hu,c.cap,c.cost.symm,rfl,rfl⟩
  refine ⟨he,_,_,single_family z le_rfl,?_⟩
  rw [Choice.value] at h
  linarith only [h]

theorem improving_endpoints :
    improving .mean 0.0027490 ∧ improving .cap 0.0027810 := by
  obtain ⟨m,gm,_,hm⟩ := mean_witness
  obtain ⟨c,gc,_,_,hc⟩ := cap_witness
  refine ⟨choice_improving m (by norm_num) gm (by norm_num [meanB]) (by norm_num [meanV])
    (by norm_num [meanB,meanV]) (Real.sqrt_nonneg _) hm,
    choice_improving c (by norm_num) gc (by norm_num [capB]) (by norm_num [capV])
    (by norm_num [capB,capV]) ?_ hc⟩
  unfold capU capLink
  exact sub_nonneg.mpr (Real.sqrt_le_sqrt (by norm_num [capB,capV]))

theorem crossing_nonempty (ν : Budget) : {e | improving ν e}.Nonempty := by
  cases ν with
  | mean => exact ⟨_,improving_endpoints.1⟩
  | cap => exact ⟨_,improving_endpoints.2⟩

theorem cyclic_upper : cyclicCrossing .mean ≤ 0.0027490 ∧ cyclicCrossing .cap ≤ 0.0027810 := by
  have bounded (ν : Budget) : BddBelow {e | improving ν e} := ⟨0,fun _ a => a.1⟩
  exact ⟨csInf_le (bounded .mean) improving_endpoints.1,
    csInf_le (bounded .cap) improving_endpoints.2⟩

theorem all_le_cyclic (ν : Budget) : allCrossing ν ≤ cyclicCrossing ν := by
  apply le_csInf (crossing_nonempty ν)
  rintro e ⟨he,p,l,hf,h⟩
  by_cases hi : e ≤ 1/2
  · have b := score_bound (family_strategy hf) he hi (by norm_num : (0:ℝ)<1/5)
    have g : R 0 < optimum ν .three e (1/5) := by linarith only [h,b]
    exact csInf_le (show BddBelow {x : ℝ | 0 ≤ x ∧ R 0 < optimum ν .three x (1/5)}
      from ⟨0,fun _ a => a.1⟩) (show 0 ≤ e ∧ _ from ⟨he,g⟩)
  · cases ν with
    | mean => linarith only [hi,unrestricted_endpoints.1.2]
    | cap => linarith only [hi,unrestricted_endpoints.2.2]

/-- Integrate the affine component bound. For caps the auxiliary term
vanishes. Under the mean constraint its average is nonnegative. -/
theorem family_bound_at {T : ℝ} (hs : 0 ≤ s) (hc : ν = .cap → s = 0) (he : e ≤ t)
    (bound : ∀ q p l, seed ν e q p l → p-l/5+s*(t-q) ≤ T)
    (h : family ν e p l) : p-l/5 ≤ T := by
  obtain ⟨Ω,m,μ,hμ,c,u,v,ic,iu,iv,ht,bd,rfl,rfl⟩ := h
  have point : ∀ᵐ w ∂μ, u w - (1/5)*v w ≤ T + s*(c w-t) := by
    filter_upwards [ht] with w hw
    linarith only [bound _ _ _ hw]
  have le := integral_mono_ae (iu.sub (iv.const_mul (1/5)))
    ((integrable_const (T)).add ((ic.sub (integrable_const t)).const_mul s)) point
  simp only [Pi.sub_apply,Pi.add_apply,integral_sub iu (iv.const_mul (1/5)),
    integral_const_mul] at le
  have a : Integrable (fun w => s*(c w-t)) μ := (ic.sub (integrable_const t)).const_mul s
  rw [integral_add (integrable_const _) a,integral_const_mul,integral_sub ic (integrable_const _)] at le
  simp only [integral_const,probReal_univ,one_smul] at le
  have b : s*((∫ w,c w ∂μ)-t) ≤ 0 := by
    cases ν with
    | mean => exact mul_nonpos_of_nonneg_of_nonpos hs (sub_nonpos.mpr ((bd rfl).trans he))
    | cap => simp [hc rfl]
  linarith only [b,le]

theorem family_bound (hs : 0 ≤ s) (hc : ν = .cap → s = 0) (he : e ≤ t)
    (bound : ∀ q p l, seed ν e q p l → p-l/5+s*(t-q) ≤ R 0)
    (h : family ν e p l) : p-l/5 ≤ R 0 :=
  family_bound_at hs hc he bound h

theorem lower_crossing (hs : 0 ≤ s) (hc : ν = .cap → s = 0)
    (bound : ∀ e ∈ Set.Icc (0:ℝ) t, ∀ q p l, seed ν e q p l → p-l/5+s*(t-q) ≤ R 0) :
    t ≤ cyclicCrossing ν := by
  apply le_csInf (crossing_nonempty ν)
  rintro e ⟨he,p,l,hf,h⟩
  by_contra! lt
  exact (not_le_of_gt h) (family_bound hs hc lt.le (bound e ⟨he,lt.le⟩) hf)

end
end Birrell.Decode.Cross
