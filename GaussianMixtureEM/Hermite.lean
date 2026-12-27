module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! # The normalized two-component Hermite coefficients

For a centered, unit-second-moment distribution supported on two values, each support
point solves $a^2 = 1 + τa$. Section 7.3 chooses the variance offset so that the
third Hermite coefficient vanishes.
-/

@[expose] public section
open scoped BigOperators

namespace GaussianMixtureEM

/-- Variance offset on the centered, normalized, third-moment-matched branch. -/
noncomputable def twoVarianceOffset (τ a : ℝ) : ℝ := -1 - τ * a / 3

/-- Fourth Hermite coefficient of one normalized component. -/
def fourthMoment (a b : ℝ) : ℝ := a ^ 4 + 6 * a ^ 2 * b + 3 * b ^ 2

/-- Values of the three low Hermite polynomials on this branch. -/
private theorem two_root_polynomials {a τ : ℝ} (ha : a ^ 2 = 1 + τ * a) :
    a ^ 2 + twoVarianceOffset τ a = (2 * τ / 3) * a ∧
    a ^ 3 + 3 * a * twoVarianceOffset τ a = -2 * a ∧
    fourthMoment a (twoVarianceOffset τ a) =
      (-2 - 2 * τ ^ 2 / 3) + (-4 * τ - 2 * τ ^ 3 / 3) * a := by
  unfold twoVarianceOffset fourthMoment
  refine ⟨?_, ?_, ?_⟩
  · linear_combination ha
  · linear_combination a * ha
  · linear_combination (a ^ 2 - a * τ - 2 * τ ^ 2 / 3 - 5) * ha

/-- On the centered two-point branch the second and third coefficients vanish, and
the fourth coefficient is explicit for every value of the asymmetry parameter. -/
theorem two_hermite_coefficients {ι : Type*} [Fintype ι] (π a : ι → ℝ) (τ : ℝ)
    (hπ : ∑ i, π i = 1) (hcenter : ∑ i, π i * a i = 0)
    (hroot : ∀ i, a i ^ 2 = 1 + τ * a i) :
    (∑ i, π i * (a i ^ 2 + twoVarianceOffset τ (a i))) = 0 ∧
    (∑ i, π i * (a i ^ 3 + 3 * a i * twoVarianceOffset τ (a i))) = 0 ∧
    (∑ i, π i * fourthMoment (a i) (twoVarianceOffset τ (a i))) = -2 - 2 * τ ^ 2 / 3 := by
  have mean_affine (u v : ℝ) : (∑ i, π i * (u + v * a i)) = u := by
    calc
      _ = ∑ i, (π i * u + v * (π i * a i)) :=
        Finset.sum_congr rfl fun i _ ↦ by ring
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hπ, hcenter]; ring
  constructor
  · simpa only [(two_root_polynomials (hroot _)).1, zero_add] using mean_affine 0 (2 * τ / 3)
  constructor
  · simpa only [(two_root_polynomials (hroot _)).2.1, zero_add] using mean_affine 0 (-2)
  · simp_rw [(two_root_polynomials (hroot _)).2.2]
    apply mean_affine

/-- Substitution of the fourth coefficient into the leading constant for two components. -/
theorem two_scale_coefficient (τ : ℝ) :
    4 * (-2 - 2 * τ ^ 2 / 3) ^ 2 / 24 = (2 / 3 : ℝ) * (1 + τ ^ 2 / 3) ^ 2 := by ring

/-- Two positive components cannot match the first four Hermite moments of the standard
normal unless both means and both variance offsets vanish. The offsets may have either sign. -/
theorem two_component_rigidity (p u v b c : ℝ) (hp : 0 < p) (hq : 0 < 1 - p)
    (h₁ : p * u + (1 - p) * v = 0)
    (h₂ : p * (u ^ 2 + b) + (1 - p) * (v ^ 2 + c) = 0)
    (h₃ : p * (u ^ 3 + 3 * u * b) + (1 - p) * (v ^ 3 + 3 * v * c) = 0)
    (h₄ : p * fourthMoment u b + (1 - p) * fourthMoment v c = 0) :
    u = 0 ∧ v = 0 ∧ b = 0 ∧ c = 0 := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, u - v = a := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, b - c = s := ⟨_, rfl⟩
  have hu : u = (1 - p) * a := by linear_combination h₁ + (1 - p) * ha
  have hv : v = -p * a := by linear_combination h₁ - p * ha
  rw [hu, hv] at h₂ h₃ h₄
  have hm : p * b + (1 - p) * c = -p * (1 - p) * a ^ 2 := by linear_combination h₂
  have hb : b = -p * (1 - p) * a ^ 2 + (1 - p) * s := by
    linear_combination hm + (1 - p) * hs
  have hc : c = -p * (1 - p) * a ^ 2 - p * s := by linear_combination hm - p * hs
  rw [hb, hc] at h₃ h₄
  unfold fourthMoment at h₄
  by_cases haz : a = 0
  · rw [haz] at h₄
    have hz : 3 * p * (1 - p) * s ^ 2 = 0 := by linear_combination h₄
    have hsz : s = 0 := by
      by_contra hn
      have hpos := mul_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 3) hp) hq)
        (sq_pos_of_ne_zero hn)
      exact hpos.ne' hz
    simp [hu, hv, hb, hc, haz, hsz]
  · have hz : (p * (1 - p) * a) * (((1 - p) - p) * a ^ 2 + 3 * s) = 0 := by
      linear_combination h₃
    have hr := (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero hp.ne' hq.ne') haz)
    have hsz : s = (p - (1 - p)) * a ^ 2 / 3 := by linarith only [hr]
    rw [hsz] at h₄
    have hz₄ : 2 * p * (1 - p) * a ^ 4 * (1 - p * (1 - p)) = 0 := by
      linear_combination -3 * h₄
    have hlast : 0 < 1 - p * (1 - p) := by nlinarith [sq_nonneg (p - 1 / 2)]
    have ha₄ : 0 < a ^ 4 := by simpa only [← pow_mul] using pow_pos (sq_pos_of_ne_zero haz) 2
    exact False.elim <| (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) hp) hq) ha₄)
      hlast).ne' hz₄

end GaussianMixtureEM
