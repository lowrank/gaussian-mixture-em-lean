module

public import GaussianMixtureEM.Independence
import GaussianMixtureEM.Iteration
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # Independence of the location derivatives at every true component -/

@[expose] public section
open MeasureTheory ProbabilityTheory Polynomial Filter
open scoped Polynomial BigOperators NNReal ENNReal

namespace GaussianMixtureEM

/-- Polynomial multiplying a Gaussian density in its n-th spatial derivative. -/
noncomputable def gaussianJet (m v : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | n+1 => (gaussianJet m v n).derivative + gaussianScore m v * gaussianJet m v n

theorem gaussianJet_degree (m : ℝ) {v : ℝ} (hv : v ≠ 0) (n : ℕ) :
    (gaussianJet m v n).degree = n := by
  have hscore : (gaussianScore m v).degree = 1 := by
    have H := degree_C_mul_X (R := ℝ) (one_div_ne_zero hv)
    rw [gaussianScore, degree_sub_eq_right_of_degree_lt (degree_C_lt.trans_eq H.symm), H]
  induction n with
  | zero => simp [gaussianJet]
  | succ n ih =>
    have hprod : (gaussianScore m v * gaussianJet m v n).degree = (n+1 : ℕ) := by
      rw [degree_mul, hscore, ih, Nat.cast_add, Nat.cast_one, add_comm]
    have hlt : (gaussianJet m v n).derivative.degree < (gaussianScore m v * gaussianJet m v n).degree := by
      rw [hprod]
      exact degree_derivative_le.trans_lt (ih.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n)))
    rw [gaussianJet, degree_add_eq_right_of_degree_lt hlt, hprod]

theorem spatial_gaussian_jet (m : ℝ) (v : ℝ≥0) (hv : 0 < v) (n : ℕ) :
    iteratedDeriv n (gaussianPDFReal m v) =
      fun x ↦ (gaussianJet m v n).eval x * gaussianPDFReal m v x := by
  induction n with
  | zero => simp [gaussianJet]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    have h := (((gaussianJet m v n).hasDerivAt x).mul (gaussian_hasDerivAt m v hv x)).deriv
    change deriv (fun y ↦ (gaussianJet m v n).eval y * gaussianPDFReal m v y) x = _ at h
    rw [h]
    simp [gaussianJet]
    ring

theorem location_gaussian_jet (m : ℝ) (v : ℝ≥0) (hv : 0 < v) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun u ↦ gaussianPDFReal u v x) m =
      (-1 : ℝ)^n * (gaussianJet m v n).eval x * gaussianPDFReal m v x := by
  have hμ : (fun u ↦ gaussianPDFReal u v x) = fun u ↦ gaussianPDFReal 0 v (x-u) := by
    simp [gaussianPDFReal]
  have hx : gaussianPDFReal m v = fun y ↦ gaussianPDFReal 0 v (y-m) := by
    funext y
    simp [gaussianPDFReal]
  have h := congrFun (spatial_gaussian_jet m v hv n) x
  rw [hx, iteratedDeriv_comp_sub_const] at h
  rw [hμ, iteratedDeriv_comp_const_sub]
  change (-1 : ℝ)^n * iteratedDeriv n (gaussianPDFReal 0 v) (x-m) = _
  dsimp only at h
  rw [h, hx]
  ring

private theorem integrable_polynomial_law {κ : Type*} [Fintype κ] (τ : GaussianFit κ)
    (P : ℝ[X]) : Integrable (fun x : ℝ ↦ P.eval x) τ.law := by
  apply τ.integrable_law_of_components
  intro a
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    exact (hp.add hq).congr (Eventually.of_forall fun x ↦ (Polynomial.eval_add (x := x)).symm)
  | monomial n c =>
    have hx : Integrable (fun x : ℝ ↦ x^n) (gaussianReal (τ.mean a) (τ.variance a)) :=
      integrable_pow_of_mem_interior_integrableExpSet (X := id) (by simp) n
    simpa only [eval_monomial] using hx.const_mul c

/-- A normalized location derivative is a polynomial times a bounded responsibility. -/
theorem location_jet_memLp {κ : Type*} [Fintype κ] [Nonempty κ] (τ : GaussianFit κ)
    (a : κ) (n : ℕ) : MemLp (fun x : ℝ ↦
      iteratedDeriv n (fun m ↦ gaussianPDFReal m (τ.variance a) x) (τ.mean a) /
        mixture τ.weight τ.component x) 2 τ.law := by
  let P := gaussianJet (τ.mean a) (τ.variance a) n
  have hP : MemLp (fun x : ℝ ↦ P.eval x) 2 τ.law := by
    apply (memLp_two_iff_integrable_sq P.continuous.aestronglyMeasurable).2
    have h := integrable_polynomial_law τ (P^2)
    exact h.congr (Eventually.of_forall fun x ↦ Polynomial.eval_pow 2)
  have hr : MemLp (τ.posterior a) ∞ τ.law := by
    apply memLp_top_of_bound (τ.posterior_measurable a).aestronglyMeasurable 1
    exact Eventually.of_forall fun x ↦ by
      simpa [Real.norm_eq_abs, abs_of_pos (τ.posterior_pos a x)] using τ.posterior_le_one a x
  have hp : MemLp (fun x : ℝ ↦ τ.posterior a x * P.eval x) 2 τ.law := hr.mul hP
  refine MemLp.ae_eq ?_ (hp.const_mul ((-1 : ℝ)^n / τ.weight a))
  exact Eventually.of_forall fun x ↦ by
    dsimp only
    rw [location_gaussian_jet _ _ (τ.variance_pos a)]
    unfold GaussianFit.posterior responsibility GaussianFit.component
    dsimp only [P]
    field_simp [(τ.weight_pos a).ne']

private theorem triangular_coefficients (J : ℕ → ℝ[X]) (hdeg : ∀ i, (J i).degree = i)
    (b : ℕ → ℝ) (N : ℕ) (hz : ∑ i ∈ Finset.range N, C (b i) * J i = 0) :
    ∀ i < N, b i = 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ] at hz
    have h := congrArg (fun p : ℝ[X] ↦ p.coeff N) hz
    simp only [coeff_add, finsetSum_coeff, coeff_C_mul, coeff_zero] at h
    have hlow : ∑ i ∈ Finset.range N, b i * (J i).coeff N = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [coeff_eq_zero_of_degree_lt ((hdeg i).trans_lt
        (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hi))), mul_zero]
    have htop : (J N).coeff N ≠ 0 := by
      have hJ : J N ≠ 0 := by
        intro e
        have hh := hdeg N
        rw [e, degree_zero] at hh
        exact WithBot.bot_ne_coe hh
      simpa only [leadingCoeff, natDegree_eq_of_degree_eq_some (hdeg N)] using
        leadingCoeff_ne_zero.mpr hJ
    rw [hlow, zero_add] at h
    have hb := (mul_eq_zero.mp h).resolve_right htop
    simp only [hb, map_zero, zero_mul, add_zero] at hz
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact ih hz i hi
    · exact hb

/-- For distinct true parameter pairs, an almost-everywhere linear relation among
the normalized location derivatives of any finite orders has all coefficients zero. -/
theorem location_jets_independent {κ : Type*} [Fintype κ] [Nonempty κ] (τ : GaussianFit κ)
    (hd : Function.Injective (fun a ↦ (τ.mean a, τ.variance a))) (N : ℕ) (b : κ → ℕ → ℝ)
    (hz : ∀ᵐ x ∂τ.law, ∑ a, ∑ i ∈ Finset.range N, b a i *
      (iteratedDeriv i (fun m ↦ gaussianPDFReal m (τ.variance a) x) (τ.mean a) /
        mixture τ.weight τ.component x) = 0) : ∀ a i, i < N → b a i = 0 := by
  let P (a : κ) := ∑ i ∈ Finset.range N,
    C (b a i * (-1 : ℝ)^i) * gaussianJet (τ.mean a) (τ.variance a) i
  have heq : ∀ a, P a = 0 := by
    apply gaussian_polynomial_independence τ hd P
    filter_upwards [hz] with x h
    have hq := (τ.mixture_pos x).ne'
    have hex (a : κ) : (P a).eval x * τ.component a x / mixture τ.weight τ.component x =
        ∑ i ∈ Finset.range N, b a i * (iteratedDeriv i
          (fun m ↦ gaussianPDFReal m (τ.variance a) x) (τ.mean a) / mixture τ.weight τ.component x) := by
      simp only [P, eval_finsetSum, eval_mul, eval_C, Finset.sum_mul, Finset.sum_div,
        location_gaussian_jet _ _ (τ.variance_pos a), GaussianFit.component]
      apply Finset.sum_congr rfl
      intro i _
      ring
    simp_rw [← hex] at h
    rw [← Finset.sum_div, div_eq_zero_iff] at h
    exact h.resolve_right hq
  intro a i hi
  have hcoeff := triangular_coefficients _ (gaussianJet_degree (τ.mean a)
    (show (τ.variance a : ℝ) ≠ 0 from (NNReal.coe_pos.mpr (τ.variance_pos a)).ne'))
    _ N (heq a) i hi
  exact (mul_eq_zero.mp hcoeff).resolve_right (by positivity)

end GaussianMixtureEM
