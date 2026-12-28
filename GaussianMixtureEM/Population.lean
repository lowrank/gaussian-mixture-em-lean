module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! # Responsibilities and population EM moments

All integrals use the target law. The real-valued moment functions below give the
weight, mean, and centered second moment in the exact EM update.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

@[expose] public section

namespace GaussianMixtureEM

variable {ι X : Type*} [Fintype ι]

/-- Density of a finite mixture with weights `w` and component densities `p`. -/
noncomputable def mixture (w : ι → ℝ) (p : ι → X → ℝ) (x : X) : ℝ :=
  ∑ i, w i * p i x

/-- Posterior weight of a component at an observation. -/
noncomputable def responsibility (w : ι → ℝ) (p : ι → X → ℝ) (i : ι) (x : X) : ℝ :=
  w i * p i x / mixture w p x

theorem sum_responsibility (w : ι → ℝ) (p : ι → X → ℝ) (x : X) (h : mixture w p x ≠ 0) :
    ∑ i, responsibility w p i x = 1 := by
  simp only [responsibility, ← Finset.sum_div]
  exact div_self h

universe uFit

/-- Parameters of a univariate Gaussian mixture with positive weights and variances. -/
structure GaussianFit (ι : Type uFit) [Fintype ι] where
  weight : ι → ℝ
  mean : ι → ℝ
  variance : ι → ℝ≥0
  weight_pos : ∀ i, 0 < weight i
  sum_weight : ∑ i, weight i = 1
  variance_pos : ∀ i, 0 < variance i

namespace GaussianFit

variable (θ : GaussianFit ι)

/-- Density of the component having label `i`. -/
noncomputable def component (i : ι) (x : ℝ) : ℝ := gaussianPDFReal (θ.mean i) (θ.variance i) x

theorem mixture_pos [Nonempty ι] (x : ℝ) : 0 < mixture θ.weight θ.component x :=
  Finset.sum_pos (fun i _ ↦ mul_pos (θ.weight_pos i)
    (gaussianPDFReal_pos _ _ _ (θ.variance_pos i).ne')) Finset.univ_nonempty

theorem posterior_pos [Nonempty ι] (i : ι) (x : ℝ) :
    0 < responsibility θ.weight θ.component i x :=
  div_pos (mul_pos (θ.weight_pos i) (gaussianPDFReal_pos _ _ _ (θ.variance_pos i).ne'))
    (θ.mixture_pos x)

end GaussianFit

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Updated component weight, given its responsibility function. -/
noncomputable def posteriorWeight (P : Measure Ω) (r : Ω → ℝ) : ℝ := ∫ x, r x ∂P

/-- Posterior expectation of a statistic. The denominator is the updated weight. -/
noncomputable def posteriorMoment (P : Measure Ω) (r f : Ω → ℝ) : ℝ :=
  (∫ x, r x * f x ∂P) / posteriorWeight P r

/-- One entry of the updated covariance matrix, in terms of two coordinate functions. -/
noncomputable def posteriorCov (P : Measure Ω) (r f g : Ω → ℝ) : ℝ :=
  posteriorMoment P r fun x ↦ (f x - posteriorMoment P r f) * (g x - posteriorMoment P r g)

/-- Recombining updated component moments gives the target moment of the same statistic. -/
theorem recombine_posteriorMoments (P : Measure Ω) (r : ι → Ω → ℝ) (f : Ω → ℝ)
    (hr : ∀ x, ∑ i, r i x = 1) (hp : ∀ i, posteriorWeight P (r i) ≠ 0)
    (hf : ∀ i, Integrable (fun x ↦ r i x * f x) P) :
    ∑ i, posteriorWeight P (r i) * posteriorMoment P (r i) f = ∫ x, f x ∂P := by
  calc
    _ = ∑ i, ∫ x, r i x * f x ∂P := by
      apply Finset.sum_congr rfl
      intro i _
      unfold posteriorMoment
      field_simp [hp i]
    _ = ∫ x, ∑ i, r i x * f x ∂P := (integral_finsetSum _ (fun i _ ↦ hf i)).symm
    _ = _ := by simp_rw [← Finset.sum_mul, hr, one_mul]

end GaussianMixtureEM
