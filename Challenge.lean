module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Population EM for a Gaussian merger

We specify the one-dimensional update by integrals under the standard normal law.
The targets also give the two-component moment obstruction and coefficient, a rate
from a scalar loss decrease, and the identities for adjoining an independent
transverse factor. All mathematical definitions below are fixed.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace GaussianMixtureEM

section Definitions

variable {ι X : Type*} [Fintype ι]

/-- Finite sum of weighted component densities. -/
noncomputable def mixture (w : ι → ℝ) (p : ι → X → ℝ) (x : X) : ℝ :=
  ∑ i, w i * p i x

/-- Posterior probability of label `i` at `x` for positive densities and weights. -/
noncomputable def responsibility (w : ι → ℝ) (p : ι → X → ℝ) (i : ι) (x : X) : ℝ :=
  w i * p i x / mixture w p x

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Expected responsibility under the target law. -/
noncomputable def posteriorWeight (P : Measure Ω) (r : Ω → ℝ) : ℝ := ∫ x, r x ∂P

/-- Expectation of a statistic under the component's normalized posterior law. -/
noncomputable def posteriorMoment (P : Measure Ω) (r f : Ω → ℝ) : ℝ :=
  (∫ x, r x * f x ∂P) / posteriorWeight P r

/-- Posterior covariance of two real-valued statistics. -/
noncomputable def posteriorCov (P : Measure Ω) (r f g : Ω → ℝ) : ℝ :=
  posteriorMoment P r fun x ↦ (f x - posteriorMoment P r f) * (g x - posteriorMoment P r g)

/-- Variance offset on the normalized two-point branch with zero third Hermite moment. -/
noncomputable def twoVarianceOffset (τ a : ℝ) : ℝ := -1 - τ * a / 3

/-- Fourth Hermite coefficient for a mean `a` and a signed variance offset `b`. -/
def fourthMoment (a b : ℝ) : ℝ := a ^ 4 + 6 * a ^ 2 * b + 3 * b ^ 2

end Definitions

namespace Palomar

universe u v w

section Univariate

variable {ι : Type u} [Fintype ι] [Nonempty ι]

/-- From positive weights of sum one and positive variances, one exact population EM step
gives positive weights and variances, and matches the target's first two raw moments. -/
theorem univariate_update (w m : ι → ℝ) (v : ι → ℝ≥0)
    (hw : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1) (hv : ∀ i, 0 < v i) :
    let P := gaussianReal 0 1
    let r := responsibility w (fun i ↦ gaussianPDFReal (m i) (v i))
    let mass := fun i ↦ posteriorWeight P (r i)
    let mean := fun i ↦ posteriorMoment P (r i) id
    let variance := fun i ↦ posteriorMoment P (r i) (fun x ↦ (x - mean i) ^ 2)
    (∀ i, 0 < mass i ∧ 0 < variance i) ∧ (∑ i, mass i = 1) ∧
      (∑ i, mass i * mean i = 0) ∧ (∑ i, mass i * (mean i ^ 2 + variance i) = 1) := by
  sorry

/-- When all fitted components coincide, the next step preserves each weight and
sets every mean to zero and every variance to one. The common initial Gaussian is arbitrary. -/
theorem coincident_update (w : ι → ℝ) (m : ℝ) (v : ℝ≥0)
    (hw : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1) (hv : 0 < v) (i : ι) :
    let P := gaussianReal 0 1
    let r := responsibility w (fun _ ↦ gaussianPDFReal m v) i
    let mean := posteriorMoment P r id
    posteriorWeight P r = w i ∧ mean = 0 ∧
      posteriorMoment P r (fun x ↦ (x - mean) ^ 2) = 1 := by
  sorry

end Univariate

/-- With two positive weights, the first four Hermite moment equations force
both locations and both signed variance offsets to vanish. -/
theorem fourth_order_rigidity (p u v b c : ℝ) (hp : 0 < p) (hq : 0 < 1 - p)
    (h₁ : p * u + (1 - p) * v = 0)
    (h₂ : p * (u ^ 2 + b) + (1 - p) * (v ^ 2 + c) = 0)
    (h₃ : p * (u ^ 3 + 3 * u * b) + (1 - p) * (v ^ 3 + 3 * v * c) = 0)
    (h₄ : p * fourthMoment u b + (1 - p) * fourthMoment v c = 0) :
    u = 0 ∧ v = 0 ∧ b = 0 ∧ c = 0 := by
  sorry

/-- The normalized two-point equations determine the fourth Hermite coefficient
and the expression for the leading scale coefficient appearing in equation (7.8). -/
theorem two_point_coefficient {ι : Type u} [Fintype ι] (π a : ι → ℝ) (τ : ℝ)
    (hsum : ∑ i, π i = 1) (hcenter : ∑ i, π i * a i = 0)
    (hroot : ∀ i, a i ^ 2 = 1 + τ * a i) :
    let b := fun i ↦ twoVarianceOffset τ (a i)
    let κ := ∑ i, π i * fourthMoment (a i) (b i)
    (∑ i, π i * (a i ^ 2 + b i)) = 0 ∧ (∑ i, π i * (a i ^ 3 + 3 * a i * b i)) = 0 ∧
      κ = -2 - 2 * τ ^ 2 / 3 ∧ 4 * κ ^ 2 / 24 = (2 / 3 : ℝ) * (1 + τ ^ 2 / 3) ^ 2 := by
  sorry

/-- A nonnegative loss sequence with a power decrease at every step has this
explicit bound at every positive iteration, including if it reaches zero. -/
theorem power_loss_bound (L : ℕ → ℝ) {c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ)
    (hL : ∀ t, 0 ≤ L t) (hstep : ∀ t, c * (L t) ^ (1 + γ) ≤ L t - L (t + 1))
    {t : ℕ} (ht : 0 < t) :
    L t ≤ (c * γ * t) ^ (-(γ⁻¹)) := by
  sorry

section Product

variable {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
variable (P : Measure X) (Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- A common nonzero transverse density factor cancels from the responsibilities and
from the KL integrand. In the density interpretation, `t` denotes the axial target density. -/
theorem product_density {ι : Type w} [Fintype ι] (w : ι → ℝ) (p : ι → X → ℝ)
    (t : X → ℝ) (q : Y → ℝ) (hq : ∀ y, q y ≠ 0) :
    let component := fun (i : ι) (z : X × Y) ↦ p i z.1 * q z.2
    (∀ i x y, responsibility w component i (x, y) = responsibility w p i x) ∧
      (∫ z, Real.log ((t z.1 * q z.2) / mixture w component z) ∂P.prod Q) =
        ∫ x, Real.log (t x / mixture w p x) ∂P := by
  sorry

/-- For a responsibility depending only on the axial observation, one product-law update
preserves axial moments and transverse target moments, with zero cross-covariance. -/
theorem product_update (r f g : X → ℝ) (u v : Y → ℝ)
    (hr : posteriorWeight P r ≠ 0) (hu : Integrable u Q) :
    let R := fun z : X × Y ↦ r z.1
    posteriorWeight (P.prod Q) R = posteriorWeight P r ∧
      posteriorMoment (P.prod Q) R (fun z ↦ f z.1) = posteriorMoment P r f ∧
      posteriorMoment (P.prod Q) R (fun z ↦ u z.2) = (∫ y, u y ∂Q) ∧
      posteriorCov (P.prod Q) R (fun z ↦ f z.1) (fun z ↦ g z.1) = posteriorCov P r f g ∧
      posteriorCov (P.prod Q) R (fun z ↦ u z.2) (fun z ↦ v z.2) =
        (∫ y, (u y - ∫ z, u z ∂Q) * (v y - ∫ z, v z ∂Q) ∂Q) ∧
      posteriorCov (P.prod Q) R (fun z ↦ f z.1) (fun z ↦ u z.2) = 0 := by
  sorry

end Product
end Palomar
end GaussianMixtureEM
