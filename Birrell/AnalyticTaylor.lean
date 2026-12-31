module

public import Birrell.AnalyticStrip

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Filter Topology
noncomputable section

private def testBand (δ t : ℝ) : Set (ℝ × ℝ) := Set.Icc (-|δ|) |δ| ×ˢ {t}

private theorem in_testBand {δ t : ℝ} {x : ℝ × ℝ} :
    x ∈ testBand δ t ↔ |x.1| ≤ |δ| ∧ x.2 = t := by
  simp [testBand, abs_le]

private theorem norm_eq_test (δ t : ℝ) : ‖((δ,t) : ℝ × ℝ) - (0,t)‖ = |δ| := by
  simp [Prod.norm_def]

private theorem band_origin (δ t : ℝ) : (0,t) ∈ testBand δ t :=
  in_testBand.mpr ⟨by simp,rfl⟩

private theorem band_end (δ t : ℝ) : (δ,t) ∈ testBand δ t :=
  in_testBand.mpr ⟨le_rfl,rfl⟩

private theorem band_convex (δ t : ℝ) : Convex ℝ (testBand δ t) :=
  (convex_Icc _ _).prod (convex_singleton _)

/-- Make a bound uniform in the penalty and valid on every shorter
displacement segment. -/
private theorem band_extend {P : ℝ × ℝ → Prop}
    (h : ∀ᶠ u in 𝓝 (0:ℝ), ∀ t ∈ Set.Icc (0:ℝ) 1, P (u,t)) :
    ∀ᶠ δ in 𝓝 (0:ℝ), ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ x ∈ testBand δ t, P x := by
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hε] with δ hδ
  intro t ht x hx
  obtain ⟨a,b⟩ := in_testBand.mp hx
  rw [Metric.mem_ball,Real.dist_eq,sub_zero] at hδ
  have c : x.1 ∈ Metric.ball (0:ℝ) ε := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    exact lt_of_le_of_lt a hδ
  exact hb c x.2 (b.symm ▸ ht)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Uniform first-order bound on the whole compact interval of penalties. -/
theorem strip_bound (g : ℝ × ℝ → E)
    (ha : ∀ t ∈ Set.Icc (0:ℝ) 1, AnalyticAt ℝ g (0,t)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ δ in 𝓝 (0:ℝ), ∀ t ∈ Set.Icc (0:ℝ) 1,
      ‖g (δ,t) - g (0,t)‖ ≤ K * |δ| := by
  have c : ContinuousOn (fun t => fderiv ℝ g (0,t)) (Set.Icc (0:ℝ) 1) := by
    intro t ht
    exact ((ha t ht).fderiv.continuousAt.comp (f := fun u : ℝ => ((0:ℝ),u)) (by fun_prop)).continuousWithinAt
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn c
  let K := |M| + 1
  have h : ∀ᶠ u in 𝓝 (0:ℝ), ∀ t ∈ Set.Icc (0:ℝ) 1,
      AnalyticAt ℝ g (u,t) ∧ ‖fderiv ℝ g (u,t)‖ ≤ K := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have k : ‖fderiv ℝ g (0,t)‖ < K :=
      lt_of_le_of_lt ((hM t ht).trans (le_abs_self M)) (lt_add_one _)
    filter_upwards [(ha t ht).eventually_analyticAt,
      (ha t ht).fderiv.continuousAt.norm.tendsto.eventually (Iio_mem_nhds k)] with x hx he
    exact ⟨hx,le_of_lt he⟩
  refine ⟨K, by unfold K; positivity, ?_⟩
  filter_upwards [band_extend (P := fun x => AnalyticAt ℝ g x ∧ ‖fderiv ℝ g x‖ ≤ K) h] with δ hδ
  intro t ht
  rw [← norm_eq_test δ t]
  exact (band_convex δ t).norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => (hδ t ht x hx).1.differentiableAt) (fun x hx => (hδ t ht x hx).2)
    (band_origin δ t) (band_end δ t)

/-- A second application of the mean value inequality, now to the
remainder after subtracting the first variation in displacement. -/
theorem strip_taylor (g : ℝ × ℝ → E)
    (ha : ∀ t ∈ Set.Icc (0:ℝ) 1, AnalyticAt ℝ g (0,t)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ δ in 𝓝 (0:ℝ), ∀ t ∈ Set.Icc (0:ℝ) 1,
      ‖g (δ,t) - g (0,t) - δ • fderiv ℝ g (0,t) (1,0)‖ ≤ K * δ^2 := by
  obtain ⟨K,hK,h⟩ := strip_bound (fderiv ℝ g) (fun t ht => (ha t ht).fderiv)
  have a : ∀ᶠ u in 𝓝 (0:ℝ), ∀ t ∈ Set.Icc (0:ℝ) 1, AnalyticAt ℝ g (u,t) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    exact fun t ht => (ha t ht).eventually_analyticAt
  refine ⟨K,hK,?_⟩
  filter_upwards [band_extend (P := AnalyticAt ℝ g) a,
    band_extend (P := fun x => ‖fderiv ℝ g x - fderiv ℝ g (0,x.2)‖ ≤ K * |x.1|) h] with δ d b
  intro t ht
  have z : ∀ x ∈ testBand δ t, ‖fderiv ℝ g x - fderiv ℝ g (0,t)‖ ≤ K * |δ| := by
    intro x hx
    obtain ⟨i,j⟩ := in_testBand.mp hx
    have u := b t ht x hx
    rw [j] at u
    exact u.trans (mul_le_mul_of_nonneg_left i hK.le)
  have q := (band_convex δ t).norm_image_sub_le_of_norm_fderiv_le'
    (fun x hx => (d t ht x hx).differentiableAt) z (band_origin δ t) (band_end δ t)
  have e : ((δ,t) : ℝ × ℝ) - (0,t) = δ • ((1,0) : ℝ × ℝ) := by ext <;> simp
  rw [norm_eq_test, e, map_smul, mul_assoc, ← sq, sq_abs] at q
  exact q

end
end Birrell.Decode
