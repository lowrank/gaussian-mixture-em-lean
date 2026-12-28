module

public import GaussianMixtureEM.Population

/-! # A finite Gaussian mixture as the data law -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal BigOperators

namespace GaussianMixtureEM.GaussianFit

universe uTarget

variable {κ : Type uTarget} [Fintype κ] (τ : GaussianFit κ)

/-- The data law with the given true weights, means and variances. -/
noncomputable def law : Measure ℝ :=
  ∑ a, ENNReal.ofReal (τ.weight a) • gaussianReal (τ.mean a) (τ.variance a)

instance lawProbability : IsProbabilityMeasure τ.law where
  measure_univ := by
    simp only [law, Measure.finsetSum_apply, Measure.smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ (τ.weight_pos a).le), τ.sum_weight]
    simp

instance lawNullSingleton : NullSingletonClass τ.law where
  measure_singleton x := by
    simp only [law, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
    apply Finset.sum_eq_zero
    intro a _
    let := nullSingletonClass_gaussianReal (μ := τ.mean a) (τ.variance_pos a).ne'
    simp

theorem integrable_law_of_components {f : ℝ → ℝ}
    (hf : ∀ a, Integrable f (gaussianReal (τ.mean a) (τ.variance a))) : Integrable f τ.law :=
  integrable_finsetSum_measure.2 fun a _ ↦ (hf a).smul_measure ENNReal.ofReal_ne_top

theorem integral_law {f : ℝ → ℝ}
    (hf : ∀ a, Integrable f (gaussianReal (τ.mean a) (τ.variance a))) :
    ∫ x, f x ∂τ.law = ∑ a, τ.weight a * ∫ x, f x ∂gaussianReal (τ.mean a) (τ.variance a) := by
  rw [law, integral_finsetSum_measure (fun a _ ↦ (hf a).smul_measure ENNReal.ofReal_ne_top)]
  simp [integral_smul_measure, ENNReal.toReal_ofReal (τ.weight_pos _).le]

theorem memLp_id_law : MemLp (id : ℝ → ℝ) 2 τ.law :=
  (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).2 <|
    τ.integrable_law_of_components fun _ ↦ (memLp_id_gaussianReal' 2 (by norm_num)).integrable_sq

theorem mean_law : (∫ x, x ∂τ.law) = ∑ a, τ.weight a * τ.mean a := by
  rw [τ.integral_law (f := fun x ↦ x) (fun _ ↦ (memLp_id_gaussianReal' 1 (by norm_num)).integrable le_rfl)]
  simp

theorem second_law : (∫ x, x ^ 2 ∂τ.law) =
    ∑ a, τ.weight a * (τ.mean a ^ 2 + (τ.variance a : ℝ)) := by
  rw [τ.integral_law (f := fun x ↦ x ^ 2) (fun _ ↦ (memLp_id_gaussianReal' 2 (by norm_num)).integrable_sq)]
  apply Finset.sum_congr rfl
  intro a _
  have h := variance_fun_id_gaussianReal (μ := τ.mean a) (v := τ.variance a)
  rw [variance_eq_sub (X := fun x : ℝ ↦ x) (memLp_id_gaussianReal' 2 (by norm_num)),
    integral_id_gaussianReal] at h
  change (∫ x, x ^ 2 ∂gaussianReal (τ.mean a) (τ.variance a)) - τ.mean a ^ 2 = _ at h
  rw [← h]
  ring

/-- In a nondegenerate finite mixture, the probability law has the fitted Lebesgue density. -/
theorem law_eq_withDensity :
    τ.law = volume.withDensity (fun x ↦ ENNReal.ofReal (mixture τ.weight τ.component x)) := by
  have density (x : ℝ) : ENNReal.ofReal (mixture τ.weight τ.component x) =
      ∑ a, ENNReal.ofReal (τ.weight a) * gaussianPDF (τ.mean a) (τ.variance a) x := by
    unfold mixture component
    rw [ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ mul_nonneg (τ.weight_pos a).le
      (gaussianPDFReal_nonneg _ _ _))]
    simp only [ENNReal.ofReal_mul (τ.weight_pos _).le, gaussianPDF_def]
  ext s hs
  simp only [law, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul,
    gaussianReal_apply _ (τ.variance_pos _).ne', withDensity_apply _ hs, density]
  rw [lintegral_finsetSum _ (fun a _ ↦ by fun_prop)]
  apply Finset.sum_congr rfl
  intro a _
  rw [lintegral_const_mul _ (measurable_gaussianPDF _ _)]

end GaussianMixtureEM.GaussianFit
