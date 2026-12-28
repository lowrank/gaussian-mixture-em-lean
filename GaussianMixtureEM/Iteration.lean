module

public import GaussianMixtureEM.Population
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-! # The exact univariate Gaussian population EM iteration

The updated mixture again has strictly positive weights and strictly positive variances.
Consequently its iterates are defined for every natural time without an extra domain
hypothesis.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal BigOperators

namespace GaussianMixtureEM

/-- Data distribution in the one-dimensional standardized model. -/
noncomputable abbrev standardNormal : Measure ℝ := gaussianReal 0 1

private lemma integral_pos_of_pos_ae {P : Measure ℝ} [IsProbabilityMeasure P] {f : ℝ → ℝ} (hi : Integrable f P)
    (hpos : ∀ᵐ x ∂P, 0 < f x) : 0 < ∫ x, f x ∂P := by
  apply (integral_pos_iff_support_of_nonneg_ae (hpos.mono fun _ hx ↦ hx.le) hi).2
  have heq : Function.support f =ᵐ[P] Set.univ := by
    filter_upwards [hpos] with x hx
    simp [Function.mem_support, hx.ne']
  rw [measure_congr heq, measure_univ]
  norm_num

namespace GaussianFit

variable {ι : Type*} [Fintype ι] [Nonempty ι] (θ : GaussianFit ι)

/-- Responsibility computed from the current Gaussian mixture. -/
noncomputable abbrev posterior (i : ι) : ℝ → ℝ := responsibility θ.weight θ.component i

theorem posterior_le_one (i : ι) (x : ℝ) : θ.posterior i x ≤ 1 := by
  rw [← sum_responsibility θ.weight θ.component x (θ.mixture_pos x).ne']
  exact Finset.single_le_sum (fun j _ ↦ (θ.posterior_pos j x).le) (Finset.mem_univ i)

omit [Nonempty ι] in
theorem posterior_measurable (i : ι) : Measurable (θ.posterior i) := by
  unfold posterior responsibility mixture component
  fun_prop

section GeneralTarget

variable (P : Measure ℝ)

theorem weighted_integrable_under (i : ι) {f : ℝ → ℝ} (hf : Integrable f P) :
    Integrable (fun x ↦ θ.posterior i x * f x) P := by
  apply hf.bdd_mul (c := 1) (θ.posterior_measurable i).aestronglyMeasurable
  exact Eventually.of_forall fun x ↦ by
    simpa [Real.norm_eq_abs, abs_of_pos (θ.posterior_pos i x)] using θ.posterior_le_one i x

variable [IsProbabilityMeasure P]

theorem posterior_integrable_under (i : ι) : Integrable (θ.posterior i) P := by
  simpa using θ.weighted_integrable_under P i (integrable_const (1 : ℝ))

theorem updatedWeight_pos_under (i : ι) : 0 < posteriorWeight P (θ.posterior i) :=
  integral_pos_of_pos_ae (θ.posterior_integrable_under P i) (Eventually.of_forall (θ.posterior_pos i))

theorem sum_updatedWeights_under : ∑ i, posteriorWeight P (θ.posterior i) = 1 := by
  unfold posteriorWeight
  rw [← integral_finsetSum _ (fun i _ ↦ θ.posterior_integrable_under P i)]
  simp_rw [posterior, sum_responsibility θ.weight θ.component _ (θ.mixture_pos _).ne']
  simp

variable [NullSingletonClass P] (h₂ : MemLp (id : ℝ → ℝ) 2 P)

include h₂ in
theorem centeredMoment_pos_under (i : ι) (m : ℝ) :
    0 < posteriorMoment P (θ.posterior i) (fun x ↦ (x - m) ^ 2) := by
  have hx : MemLp (fun x : ℝ ↦ x - m) 2 P :=
    h₂.sub (memLp_const m)
  have hInt := θ.weighted_integrable_under P i hx.integrable_sq
  have hne : ∀ᵐ x ∂P, x ≠ m := by
    rw [ae_iff]
    simp
  apply div_pos _ (θ.updatedWeight_pos_under P i)
  apply integral_pos_of_pos_ae hInt
  filter_upwards [hne] with x h
  exact mul_pos (θ.posterior_pos i x) (sq_pos_of_ne_zero (sub_ne_zero.mpr h))

include h₂ in
/-- One ordinary population EM step with all weights, means and variances fitted. -/
noncomputable def stepUnder : GaussianFit ι where
  weight i := posteriorWeight P (θ.posterior i)
  mean i := posteriorMoment P (θ.posterior i) id
  variance i := ⟨posteriorMoment P (θ.posterior i)
    (fun x ↦ (x - posteriorMoment P (θ.posterior i) id) ^ 2),
    (θ.centeredMoment_pos_under P h₂ i _).le⟩
  weight_pos := θ.updatedWeight_pos_under P
  sum_weight := θ.sum_updatedWeights_under P
  variance_pos := fun i ↦ θ.centeredMoment_pos_under P h₂ i _

/-- The first raw moment of the updated fit matches that of the target. -/
theorem stepUnder_matches_mean : ∑ i, (θ.stepUnder P h₂).weight i * (θ.stepUnder P h₂).mean i = ∫ x, x ∂P := by
  have hInt : Integrable id P :=
    h₂.integrable one_le_two
  change ∑ i, posteriorWeight _ _ * posteriorMoment _ _ id = ∫ x, x ∂P
  rw [recombine_posteriorMoments P θ.posterior id
    (fun x ↦ sum_responsibility _ _ _ (θ.mixture_pos x).ne')
    (fun i ↦ (θ.updatedWeight_pos_under P i).ne') (fun i ↦ θ.weighted_integrable_under P i hInt)]
  rfl

omit [NullSingletonClass P] in
include h₂ in
theorem weighted_sq_center_under (i : ι) (m : ℝ) :
    (∫ x, θ.posterior i x * (x - m) ^ 2 ∂P) =
      (∫ x, θ.posterior i x * x ^ 2 ∂P) -
      (∫ x, θ.posterior i x * x ∂P) * (2 * m) +
      posteriorWeight P (θ.posterior i) * m ^ 2 := by
  have hid : Integrable id P :=
    h₂.integrable one_le_two
  have hs := θ.weighted_integrable_under P i h₂.integrable_sq
  have hl := (θ.weighted_integrable_under P i hid).mul_const (2 * m)
  have hc := (θ.posterior_integrable_under P i).mul_const (m ^ 2)
  change Integrable (fun x ↦ θ.posterior i x * x ^ 2) P at hs
  change Integrable (fun x ↦ θ.posterior i x * x * (2 * m)) P at hl
  have hsub : Integrable (fun x ↦ θ.posterior i x * x ^ 2 -
      θ.posterior i x * x * (2 * m)) P := hs.sub hl
  calc
    _ = ∫ x, (θ.posterior i x * x ^ 2 - θ.posterior i x * x * (2 * m)
        + θ.posterior i x * m ^ 2) ∂P := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x ↦ by ring
    _ = _ := by
      rw [integral_add hsub hc, integral_sub hs hl, integral_mul_const,
        integral_mul_const]
      rfl

/-- The fitted second raw moment equals the target second moment immediately after each step. -/
theorem stepUnder_matches_second : ∑ i, (θ.stepUnder P h₂).weight i *
    ((θ.stepUnder P h₂).mean i ^ 2 + ((θ.stepUnder P h₂).variance i : ℝ)) = ∫ x, x ^ 2 ∂P := by
  have hn (i : ι) : posteriorWeight P (θ.posterior i) ≠ 0 :=
    (θ.updatedWeight_pos_under P i).ne'
  calc
    _ = ∑ i, posteriorWeight P (θ.posterior i) *
        posteriorMoment P (θ.posterior i) (fun x ↦ x ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _
      change posteriorWeight _ _ * ((posteriorMoment _ _ id) ^ 2 +
        posteriorMoment _ _ (fun x ↦ (x - posteriorMoment _ _ id) ^ 2)) = _
      unfold posteriorMoment
      rw [θ.weighted_sq_center_under P h₂ i]
      simp only [id_eq]
      field_simp [hn i]
      ring
    _ = _ := by
      rw [recombine_posteriorMoments P θ.posterior (fun x ↦ x ^ 2)
        (fun x ↦ sum_responsibility _ _ _ (θ.mixture_pos x).ne') hn
        (fun i ↦ θ.weighted_integrable_under P i h₂.integrable_sq)]

end GeneralTarget

local instance : NullSingletonClass standardNormal := nullSingletonClass_gaussianReal (by norm_num)

theorem standardNormal_memLp : MemLp (id : ℝ → ℝ) 2 standardNormal :=
  memLp_id_gaussianReal' 2 (by norm_num)

theorem weighted_integrable (i : ι) {f : ℝ → ℝ} (hf : Integrable f standardNormal) :
    Integrable (fun x ↦ θ.posterior i x * f x) standardNormal :=
  θ.weighted_integrable_under standardNormal i hf

theorem posterior_integrable (i : ι) : Integrable (θ.posterior i) standardNormal :=
  θ.posterior_integrable_under standardNormal i

theorem updatedWeight_pos (i : ι) : 0 < posteriorWeight standardNormal (θ.posterior i) :=
  θ.updatedWeight_pos_under standardNormal i

theorem sum_updatedWeights : ∑ i, posteriorWeight standardNormal (θ.posterior i) = 1 :=
  θ.sum_updatedWeights_under standardNormal

theorem centeredMoment_pos (i : ι) (m : ℝ) :
    0 < posteriorMoment standardNormal (θ.posterior i) (fun x ↦ (x - m) ^ 2) :=
  θ.centeredMoment_pos_under standardNormal standardNormal_memLp i m

/-- Population EM for the standardized one-component target. -/
noncomputable def step : GaussianFit ι := θ.stepUnder standardNormal standardNormal_memLp

theorem step_matches_mean : ∑ i, θ.step.weight i * θ.step.mean i = 0 := by
  simpa [step, standardNormal] using θ.stepUnder_matches_mean standardNormal standardNormal_memLp

/-- Standard Gaussian second raw moment. -/
theorem integral_sq_standardNormal : (∫ x : ℝ, x ^ 2 ∂standardNormal) = 1 := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable] at h
  simpa [standardNormal] using h

theorem step_matches_second : ∑ i, θ.step.weight i *
    (θ.step.mean i ^ 2 + (θ.step.variance i : ℝ)) = 1 := by
  simpa only [step, integral_sq_standardNormal] using
    θ.stepUnder_matches_second standardNormal standardNormal_memLp

/-- When all fitted components coincide, one full EM step recovers the target
in each component, with the initial weights preserved. -/
theorem step_of_coincident (m : ℝ) (v : ℝ≥0) (hv : 0 < v)
    (hm : ∀ i, θ.mean i = m) (hvar : ∀ i, θ.variance i = v) (i : ι) :
    θ.step.weight i = θ.weight i ∧ θ.step.mean i = 0 ∧ θ.step.variance i = 1 := by
  have hr (j : ι) (x : ℝ) : θ.posterior j x = θ.weight j := by
    simp only [posterior, responsibility, mixture, component, hm, hvar, ← Finset.sum_mul,
      θ.sum_weight, one_mul]
    exact mul_div_cancel_right₀ _ (gaussianPDFReal_pos _ _ _ hv.ne').ne'
  have hw : θ.step.weight i = θ.weight i := by
    change (∫ x, θ.posterior i x ∂standardNormal) = _
    simp [hr]
  have hω : posteriorWeight standardNormal (θ.posterior i) = θ.weight i := hw
  have hμ : θ.step.mean i = 0 := by
    change posteriorMoment _ _ id = _
    simp only [posteriorMoment, hr, id_eq]
    rw [integral_const_mul (θ.weight i) (fun x : ℝ ↦ x)]
    simp [standardNormal]
  refine ⟨hw, hμ, ?_⟩
  apply NNReal.eq
  change posteriorMoment _ _ (fun x ↦ (x - θ.step.mean i) ^ 2) = 1
  rw [hμ]
  simp only [sub_zero, posteriorMoment, hω, hr, integral_const_mul, integral_sq_standardNormal]
  simp [(θ.weight_pos i).ne']


end GaussianFit
end GaussianMixtureEM
