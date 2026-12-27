module

public import GaussianMixtureEM.Population

/-! # An independent transverse factor

Under a product target law, lift each fitted component by the same positive density.
These identities give the weight, first moments and covariance entries of the lifted
EM update, as well as preservation of the relative entropy.
-/

open MeasureTheory

@[expose] public section

namespace GaussianMixtureEM

variable {ι X Y : Type*} [Fintype ι]

/-- A common density factor passes through the mixture sum. -/
theorem mixture_product (w : ι → ℝ) (p : ι → X → ℝ) (q : Y → ℝ) (x : X) (y : Y) :
    mixture w (fun i z ↦ p i z.1 * q z.2) (x, y) = mixture w p x * q y := by
  simp [mixture, Finset.sum_mul, mul_assoc]

/-- The posterior probabilities are independent of the transverse observation. -/
theorem responsibility_product (w : ι → ℝ) (p : ι → X → ℝ) (q : Y → ℝ)
    (i : ι) (x : X) (y : Y) (hq : q y ≠ 0) :
    responsibility w (fun j z ↦ p j z.1 * q z.2) i (x, y) = responsibility w p i x := by
  rw [responsibility, mixture_product, ← mul_assoc, mul_div_mul_right _ _ hq]
  rfl

variable [MeasurableSpace X] [MeasurableSpace Y] (P : Measure X) (Q : Measure Y)
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem posteriorWeight_product (r : X → ℝ) :
    posteriorWeight (P.prod Q) (fun z ↦ r z.1) = posteriorWeight P r := by
  simp [posteriorWeight, integral_fun_fst]

theorem posteriorMoment_product (r f : X → ℝ) (g : Y → ℝ) :
    posteriorMoment (P.prod Q) (fun z ↦ r z.1) (fun z ↦ f z.1 * g z.2) =
      posteriorMoment P r f * ∫ y, g y ∂Q := by
  simp only [posteriorMoment, posteriorWeight_product, ← mul_assoc]
  rw [integral_prod_mul (μ := P) (ν := Q) (fun x ↦ r x * f x) g]
  ring

theorem posteriorMoment_axial (r f : X → ℝ) :
    posteriorMoment (P.prod Q) (fun z ↦ r z.1) (fun z ↦ f z.1) = posteriorMoment P r f := by
  simpa using posteriorMoment_product P Q r f (fun _ ↦ 1)

theorem posteriorMoment_transverse (r : X → ℝ) (g : Y → ℝ) (hr : posteriorWeight P r ≠ 0) :
    posteriorMoment (P.prod Q) (fun z ↦ r z.1) (fun z ↦ g z.2) = ∫ y, g y ∂Q := by
  have hx : posteriorMoment P r (fun _ ↦ 1) = 1 := by
    simp only [posteriorMoment, mul_one]
    exact div_self hr
  simpa [hx] using posteriorMoment_product P Q r (fun _ ↦ 1) g

theorem posteriorCov_axial (r f g : X → ℝ) :
    posteriorCov (P.prod Q) (fun z ↦ r z.1) (fun z ↦ f z.1) (fun z ↦ g z.1) =
      posteriorCov P r f g := by
  simp only [posteriorCov, posteriorMoment_axial]
  exact posteriorMoment_axial P Q r (fun x ↦ (f x - posteriorMoment P r f) *
    (g x - posteriorMoment P r g))

theorem posteriorCov_transverse (r : X → ℝ) (f g : Y → ℝ) (hr : posteriorWeight P r ≠ 0) :
    posteriorCov (P.prod Q) (fun z ↦ r z.1) (fun z ↦ f z.2) (fun z ↦ g z.2) =
      ∫ y, (f y - ∫ u, f u ∂Q) * (g y - ∫ u, g u ∂Q) ∂Q := by
  simp only [posteriorCov, posteriorMoment_transverse P Q r _ hr]
  exact posteriorMoment_transverse P Q r
    (fun y ↦ (f y - ∫ u, f u ∂Q) * (g y - ∫ u, g u ∂Q)) hr

theorem posteriorCov_cross (r f : X → ℝ) (g : Y → ℝ) (hr : posteriorWeight P r ≠ 0)
    (hg : Integrable g Q) :
    posteriorCov (P.prod Q) (fun z ↦ r z.1) (fun z ↦ f z.1) (fun z ↦ g z.2) = 0 := by
  rw [posteriorCov, posteriorMoment_axial, posteriorMoment_transverse P Q r g hr]
  have hz : (∫ y, g y - ∫ u, g u ∂Q ∂Q) = 0 := by
    rw [integral_sub hg (integrable_const _)]
    simp
  simpa [hz] using posteriorMoment_product P Q r
    (fun x ↦ f x - posteriorMoment P r f) (fun y ↦ g y - ∫ u, g u ∂Q)

/-- The KL integrand for a product fit has exactly the same target expectation. -/
theorem relativeEntropy_product (p f : X → ℝ) (q : Y → ℝ) (hq : ∀ y, q y ≠ 0) :
    (∫ z, Real.log ((p z.1 * q z.2) / (f z.1 * q z.2)) ∂P.prod Q) =
      ∫ x, Real.log (p x / f x) ∂P := by
  simp_rw [mul_div_mul_right _ _ (hq _)]
  simpa using (integral_fun_fst (μ := P) (ν := Q) (fun x ↦ Real.log (p x / f x)))

end GaussianMixtureEM
