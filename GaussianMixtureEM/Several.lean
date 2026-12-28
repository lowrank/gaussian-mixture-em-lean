module

public import GaussianMixtureEM.Target
public import GaussianMixtureEM.Iteration

/-! # Population EM with a finite mixture as the target

A partition of the fitted labels is represented by a dependent sum. The fiber
over a label contains its copies, so different labels can have different numbers
of copies. Each copy retains its prescribed fraction of the original weight.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal BigOperators

namespace GaussianMixtureEM.GaussianFit

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem eq_of_parameters {θ σ : GaussianFit ι} (hw : θ.weight = σ.weight)
    (hm : θ.mean = σ.mean) (hv : θ.variance = σ.variance) : θ = σ := by
  cases θ
  cases σ
  congr

/-- The three defining update equations, with the target law fixed. -/
def IsEMStep (P : Measure ℝ) (θ σ : GaussianFit ι) : Prop :=
  ∀ i, let R := responsibility θ.weight θ.component i
       σ.weight i = posteriorWeight P R ∧ σ.mean i = posteriorMoment P R id ∧
       (σ.variance i : ℝ) = posteriorMoment P R (fun x ↦ (x - σ.mean i) ^ 2)

variable [Nonempty ι] (τ : GaussianFit κ) (θ : GaussianFit ι)

/-- The exact update for any finite Gaussian target mixture. -/
noncomputable def stepTo : GaussianFit ι := θ.stepUnder τ.law τ.memLp_id_law

theorem isEMStep_stepTo : IsEMStep τ.law θ (stepTo τ θ) := fun _ ↦ ⟨rfl, rfl, rfl⟩

theorem eq_stepTo {σ : GaussianFit ι} (h : IsEMStep τ.law θ σ) : σ = stepTo τ θ := by
  refine eq_of_parameters (funext fun i ↦ (h i).1) (funext fun i ↦ (h i).2.1) ?_
  apply funext
  intro i
  apply NNReal.eq
  change (σ.variance i : ℝ) = posteriorMoment _ _ (fun x ↦ (x - posteriorMoment _ _ id) ^ 2)
  simpa only [(h i).2.1] using (h i).2.2

theorem stepTo_moments :
    let σ := stepTo τ θ
    (∑ i, σ.weight i * σ.mean i) = ∑ a, τ.weight a * τ.mean a ∧
    (∑ i, σ.weight i * (σ.mean i ^ 2 + (σ.variance i : ℝ))) =
      ∑ a, τ.weight a * (τ.mean a ^ 2 + (τ.variance a : ℝ)) :=
  ⟨(θ.stepUnder_matches_mean τ.law τ.memLp_id_law).trans τ.mean_law,
   (θ.stepUnder_matches_second τ.law τ.memLp_id_law).trans τ.second_law⟩

theorem stepTo_of_coincident (m : ℝ) (v : ℝ≥0) (hv : 0 < v)
    (hm : ∀ i, θ.mean i = m) (hvar : ∀ i, θ.variance i = v) (i : ι) :
    let σ := stepTo τ θ
    σ.weight i = θ.weight i ∧ σ.mean i = ∫ x, x ∂τ.law ∧
    (σ.variance i : ℝ) = ∫ x, (x - ∫ u, u ∂τ.law) ^ 2 ∂τ.law := by
  have hr (x : ℝ) : θ.posterior i x = θ.weight i := by
    simp only [posterior, responsibility, mixture, component, hm, hvar, ← Finset.sum_mul,
      θ.sum_weight, one_mul]
    exact mul_div_cancel_right₀ _ (gaussianPDFReal_pos _ _ _ hv.ne').ne'
  have hw : posteriorWeight τ.law (θ.posterior i) = θ.weight i := by
    simp [posteriorWeight, hr]
  have moment (f : ℝ → ℝ) : posteriorMoment τ.law (θ.posterior i) f = ∫ x, f x ∂τ.law := by
    simp [posteriorMoment, hr, hw, integral_const_mul, (θ.weight_pos i).ne']
  refine ⟨hw, moment id, ?_⟩
  change posteriorMoment _ _ (fun x ↦ (x - posteriorMoment _ _ id) ^ 2) = _
  rw [moment id, moment]
  rfl

omit [Nonempty ι] in
theorem density_measurable : Measurable (mixture θ.weight θ.component) := by
  unfold mixture component
  fun_prop

/-- At an exact density fit, weighting the data law by a responsibility recovers
the corresponding weighted Gaussian, for every statistic. -/
theorem integral_posterior_of_exact
    (h : ∀ x, mixture τ.weight τ.component x = mixture θ.weight θ.component x)
    (i : ι) (f : ℝ → ℝ) :
    (∫ x, θ.posterior i x * f x ∂τ.law) =
      θ.weight i * ∫ x, f x ∂gaussianReal (θ.mean i) (θ.variance i) := by
  rw [τ.law_eq_withDensity, integral_withDensity_eq_integral_toReal_smul
    τ.density_measurable.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    integral_gaussianReal_eq_integral_smul (θ.variance_pos i).ne', ← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun x ↦ ?_
  simp only [h, ENNReal.toReal_ofReal (θ.mixture_pos x).le, smul_eq_mul, posterior, responsibility,
    component]
  field_simp [(θ.mixture_pos x).ne']

theorem stepTo_of_exact
    (h : ∀ x, mixture τ.weight τ.component x = mixture θ.weight θ.component x) :
    stepTo τ θ = θ := by
  have hw (i : ι) : posteriorWeight τ.law (θ.posterior i) = θ.weight i := by
    simpa [posteriorWeight] using integral_posterior_of_exact τ θ h i (fun _ ↦ 1)
  have hm (i : ι) (f : ℝ → ℝ) : posteriorMoment τ.law (θ.posterior i) f =
      ∫ x, f x ∂gaussianReal (θ.mean i) (θ.variance i) := by
    rw [posteriorMoment, integral_posterior_of_exact τ θ h, hw]
    exact mul_div_cancel_left₀ _ (θ.weight_pos i).ne'
  apply eq_of_parameters (funext hw)
    (funext fun i ↦ (hm i id).trans integral_id_gaussianReal)
  apply funext
  intro i
  apply NNReal.eq
  change posteriorMoment _ _ (fun x ↦ (x - posteriorMoment _ _ id) ^ 2) = _
  rw [hm i id, show (∫ x, id x ∂gaussianReal (θ.mean i) (θ.variance i)) = θ.mean i
    from integral_id_gaussianReal, hm]
  simpa only [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] using
    (variance_fun_id_gaussianReal (μ := θ.mean i) (v := θ.variance i))

/-- Every valid start has exactly one infinite EM trajectory. -/
theorem existsUnique_run :
    ∃! σ : ℕ → GaussianFit ι, σ 0 = θ ∧ ∀ t, IsEMStep τ.law (σ t) (σ (t+1)) := by
  refine ⟨fun t ↦ (stepTo τ)^[t] θ, ⟨rfl, fun t ↦ ?_⟩, ?_⟩
  · dsimp only
    rw [Function.iterate_succ_apply']
    exact isEMStep_stepTo τ _
  · intro σ h
    funext t
    induction t with
    | zero => exact h.1
    | succ t ih => rw [eq_stepTo τ _ (h.2 t), Function.iterate_succ_apply', ih]

/-- Sum of the fitted weights assigned to a particular true component. -/
noncomputable def groupWeight [DecidableEq κ] (g : ι → κ) (θ : GaussianFit ι) (a : κ) : ℝ :=
  ∑ i, if g i = a then θ.weight i else 0

/-- For a partition into nonempty groups this is the inequality e ≤ δ in (1.1). -/
def WithinError [DecidableEq κ] (τ : GaussianFit κ) (g : ι → κ) (θ : GaussianFit ι) (δ : ℝ) :
    Prop := ∀ i, |groupWeight g θ (g i) - τ.weight (g i)| +
      (|θ.mean i - τ.mean (g i)| + |(θ.variance i : ℝ) - (τ.variance (g i) : ℝ)|) ≤ δ

section Split

variable {J : ι → Type*} [∀ i, Fintype (J i)]
variable (c : ∀ i, J i → ℝ) (hc : ∀ i j, 0 < c i j) (hs : ∀ i, ∑ j, c i j = 1)

omit [Nonempty ι] in
/-- Split each fitted label into identical Gaussians in given positive proportions. -/
noncomputable def split : GaussianFit (Σ i, J i) where
  weight z := c z.1 z.2 * θ.weight z.1
  mean z := θ.mean z.1
  variance z := θ.variance z.1
  weight_pos z := mul_pos (hc _ _) (θ.weight_pos _)
  variance_pos z := θ.variance_pos z.1
  sum_weight := by
    rw [Fintype.sum_sigma]
    simp only [← Finset.sum_mul, hs, one_mul, θ.sum_weight]

omit [Nonempty ι] in
theorem split_density (x : ℝ) :
    mixture (θ.split c hc hs).weight (θ.split c hc hs).component x =
      mixture θ.weight θ.component x := by
  unfold mixture
  rw [Fintype.sum_sigma]
  change (∑ i, ∑ j, c i j * θ.weight i * θ.component i x) = _
  simp only [mul_assoc, ← Finset.sum_mul, hs, one_mul]

omit [Nonempty ι] in
theorem split_posterior (i : ι) (j : J i) (x : ℝ) :
    (θ.split c hc hs).posterior ⟨i, j⟩ x = c i j * θ.posterior i x := by
  simp only [posterior, responsibility, θ.split_density c hc hs]
  change c i j * θ.weight i * θ.component i x / _ = _
  ring

private theorem scaled_moment (P : Measure ℝ) (R f : ℝ → ℝ) {a : ℝ} (ha : a ≠ 0) :
    posteriorMoment P (fun x ↦ a * R x) f = posteriorMoment P R f := by
  simp only [posteriorMoment, posteriorWeight, mul_assoc, integral_const_mul]
  exact mul_div_mul_left _ _ ha

/-- Refinement commutes with one full EM update, including its variance update. -/
theorem stepTo_split [Nonempty (Σ i, J i)] :
    stepTo τ (θ.split c hc hs) = (stepTo τ θ).split c hc hs := by
  have hr (i : ι) (j : J i) :
      (θ.split c hc hs).posterior ⟨i, j⟩ = fun x ↦ c i j * θ.posterior i x :=
    funext (θ.split_posterior c hc hs i j)
  have hm (i : ι) (j : J i) (f : ℝ → ℝ) :
      posteriorMoment τ.law ((θ.split c hc hs).posterior ⟨i,j⟩) f =
        posteriorMoment τ.law (θ.posterior i) f := by
    rw [hr, scaled_moment _ _ _ (hc i j).ne']
  apply eq_of_parameters
  · funext ⟨i,j⟩
    change posteriorWeight _ ((θ.split c hc hs).posterior ⟨i,j⟩) = c i j * posteriorWeight _ _
    simp only [hr, posteriorWeight, integral_const_mul]
  · funext ⟨i,j⟩
    exact hm i j id
  · funext ⟨i,j⟩
    apply NNReal.eq
    change posteriorMoment _ _ (fun x ↦ (x - posteriorMoment _ _ id) ^ 2) = _
    rw [hm i j id, hm]
    rfl

/-- Splitting with the same proportions at every time gives exactly the refined trajectory. -/
theorem iterate_split [Nonempty (Σ i, J i)] (t : ℕ) :
    (stepTo τ)^[t] (θ.split c hc hs) = ((stepTo τ)^[t] θ).split c hc hs := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [Function.iterate_succ_apply', ih, stepTo_split]

omit [Nonempty ι] [Fintype κ] in
theorem split_groupWeight [DecidableEq κ] (g : ι → κ) (a : κ) :
    groupWeight (fun z ↦ g z.1) (θ.split c hc hs) a = groupWeight g θ a := by
  classical
  unfold groupWeight
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : g i = a
  · simp only [hi, ite_true, split, ← Finset.sum_mul, hs, one_mul]
  · simp [hi]

omit [Nonempty ι] in
theorem split_withinError [DecidableEq κ] [∀ i, Nonempty (J i)] (g : ι → κ) (δ : ℝ) :
    WithinError τ (fun z ↦ g z.1) (θ.split c hc hs) δ ↔ WithinError τ g θ δ := by
  unfold WithinError
  simp only [θ.split_groupWeight c hc hs g]
  exact ⟨fun h i ↦ h ⟨i, Classical.choice (inferInstance : Nonempty (J i))⟩,
    fun h z ↦ h z.1⟩

/-- Pointwise description of duplicating each fitted label in given proportions. -/
def IsSplit (c : ∀ i, J i → ℝ) (θ : GaussianFit ι) (σ : GaussianFit (Σ i, J i)) : Prop :=
  ∀ i j, σ.weight ⟨i,j⟩ = c i j * θ.weight i ∧
    σ.mean ⟨i,j⟩ = θ.mean i ∧ σ.variance ⟨i,j⟩ = θ.variance i

omit [Nonempty ι] in
theorem isSplit_iff_eq (σ : GaussianFit (Σ i, J i)) :
    IsSplit c θ σ ↔ σ = θ.split c hc hs := by
  constructor
  · intro h
    exact eq_of_parameters (funext fun ⟨i,j⟩ ↦ (h i j).1)
      (funext fun ⟨i,j⟩ ↦ (h i j).2.1) (funext fun ⟨i,j⟩ ↦ (h i j).2.2)
  · rintro rfl i j
    exact ⟨rfl, rfl, rfl⟩

include hc hs in
/-- Any two runs whose initial states are related by splitting have identical
fitted densities and identical grouped error at every time. -/
theorem split_runs [Nonempty (Σ i, J i)] [∀ i, Nonempty (J i)] [DecidableEq κ]
    (g : ι → κ) (θs : ℕ → GaussianFit ι) (σs : ℕ → GaussianFit (Σ i, J i))
    (hθ : ∀ t, IsEMStep τ.law (θs t) (θs (t+1)))
    (hσ : ∀ t, IsEMStep τ.law (σs t) (σs (t+1)))
    (hinit : IsSplit c (θs 0) (σs 0)) (t : ℕ) :
    IsSplit c (θs t) (σs t) ∧ (σs t).law = (θs t).law ∧
      ∀ δ, WithinError τ (fun z ↦ g z.1) (σs t) δ ↔ WithinError τ g (θs t) δ := by
  have h (k : ℕ) : σs k = (θs k).split c hc hs := by
    induction k with
    | zero => exact ((θs 0).isSplit_iff_eq c hc hs _).mp hinit
    | succ k ih => rw [eq_stepTo τ _ (hσ k), eq_stepTo τ _ (hθ k), ih, stepTo_split]
  refine ⟨((θs t).isSplit_iff_eq c hc hs _).mpr (h t), ?_, ?_⟩
  · rw [h t, law_eq_withDensity, (θs t).law_eq_withDensity]
    simp only [split_density]
  · rw [h t]
    exact (fun δ ↦ split_withinError τ (θs t) c hc hs g δ)

end Split
end GaussianMixtureEM.GaussianFit
