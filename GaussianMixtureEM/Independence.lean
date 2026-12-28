module

public import GaussianMixtureEM.Target
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! # Independence of the Gaussian terms in the density expansion

If a positive function has polynomial logarithmic derivative L, differentiating
P f and subtracting L₀ P f changes its polynomial coefficient to P' + (L - L₀) P.
Choosing L₀ to be one component's score eliminates that component after finitely
many differentiations. The operation preserves every other nonzero coefficient.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Polynomial
open scoped Polynomial NNReal BigOperators

namespace GaussianMixtureEM

private noncomputable def eliminate (L L₀ P : ℝ[X]) : ℝ[X] := P.derivative + (L - L₀) * P

private theorem eliminate_ne_zero {L L₀ P : ℝ[X]} (hL : L ≠ L₀) (hP : P ≠ 0) :
    eliminate L L₀ P ≠ 0 := by
  have hdeg := (degree_derivative_lt hP).trans_le (degree_le_mul_left P (sub_ne_zero.mpr hL))
  rw [mul_comm P] at hdeg
  intro h
  have heq : P.derivative = -((L - L₀) * P) := eq_neg_of_add_eq_zero_left h
  rw [heq, degree_neg] at hdeg
  exact lt_irrefl _ hdeg

private theorem eliminate_relation {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (L : ι → ℝ[X])
    (hd : ∀ i x, HasDerivAt (f i) ((L i).eval x * f i x) x)
    (P : ι → ℝ[X]) (L₀ : ℝ[X]) (h : ∀ x, ∑ i ∈ s, (P i).eval x * f i x = 0) (x : ℝ) :
    ∑ i ∈ s, (eliminate (L i) L₀ (P i)).eval x * f i x = 0 := by
  have hder := HasDerivAt.fun_sum (u := s) (fun i _ ↦ ((P i).hasDerivAt x).mul (hd i x))
  have hz := hder.deriv
  change deriv (fun y ↦ ∑ i ∈ s, (P i).eval y * f i y) x = _ at hz
  simp only [h, deriv_const] at hz
  calc
    _ = (∑ i ∈ s, ((P i).derivative.eval x * f i x + (P i).eval x * ((L i).eval x * f i x))) -
        L₀.eval x * ∑ i ∈ s, (P i).eval x * f i x := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp [eliminate]
      ring
    _ = 0 := by rw [← hz, h]; ring

private theorem independent_of_scores {ι : Type*} {f : ι → ℝ → ℝ} {L : ι → ℝ[X]}
    (hf : ∀ i x, f i x ≠ 0) (hd : ∀ i x, HasDerivAt (f i) ((L i).eval x * f i x) x)
    (hL : Function.Injective L) (s : Finset ι) (P : ι → ℝ[X])
    (hz : ∀ x, ∑ i ∈ s, (P i).eval x * f i x = 0) : ∀ i ∈ s, P i = 0 := by
  classical
  induction s using Finset.induction_on generalizing P with
  | empty => simp
  | @insert j s hj ih =>
    let T (i : ι) := eliminate (L i) (L j)
    let N := (P j).natDegree + 1
    have hT (n : ℕ) (x : ℝ) : ∑ i ∈ insert j s, ((T i)^[n] (P i)).eval x * f i x = 0 := by
      induction n generalizing x with
      | zero => exact hz x
      | succ n hn =>
        simp only [Function.iterate_succ_apply']
        exact eliminate_relation _ f L hd _ (L j) hn x
    have kill : (T j)^[N] (P j) = 0 := by
      have heq : T j = (derivative : ℝ[X] → ℝ[X]) := by funext q; simp [T, eliminate]
      rw [heq]
      exact iterate_derivative_eq_zero (Nat.lt_succ_self _)
    have rest : ∀ i ∈ s, (T i)^[N] (P i) = 0 := ih _ (fun x ↦ by
      simpa only [Finset.sum_insert hj, kill, eval_zero, zero_mul, zero_add] using hT N x)
    have hother (i : ι) (hi : i ∈ s) : P i = 0 := by
      by_contra hP
      have hne : L i ≠ L j := fun e ↦ hj (hL e ▸ hi)
      have never (n : ℕ) : (T i)^[n] (P i) ≠ 0 := by
        induction n with
        | zero => exact hP
        | succ n hn => simpa only [Function.iterate_succ_apply'] using eliminate_ne_zero hne hn
      exact never N (rest i hi)
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · apply Polynomial.funext
      intro x
      have hsum : ∑ i ∈ s, (P i).eval x * f i x = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [hother i hi]
      have hprod : (P i).eval x * f i x = 0 := by simpa [hj, hsum] using hz x
      simpa using (mul_eq_zero.mp hprod).resolve_right (hf i x)
    · exact hother i hi

/-- The logarithmic derivative of a nondegenerate Gaussian, as a polynomial in x. -/
noncomputable def gaussianScore (m v : ℝ) : ℝ[X] := C (m / v) - C (1 / v) * X

theorem gaussian_hasDerivAt (m : ℝ) (v : ℝ≥0) (hv : 0 < v) (x : ℝ) :
    HasDerivAt (gaussianPDFReal m v)
      ((gaussianScore m v).eval x * gaussianPDFReal m v x) x := by
  have h := ((((((hasDerivAt_id x).sub_const m).pow 2).neg).div_const (2 * (v : ℝ))).exp).const_mul
    (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹
  convert h using 1
  · rfl
  · simp [gaussianScore, gaussianPDFReal, id_eq]
    field_simp [show (v : ℝ) ≠ 0 from (NNReal.coe_pos.mpr hv).ne']
    ring

private theorem score_injective {κ : Type*} (m : κ → ℝ) (v : κ → ℝ≥0)
    (hv : ∀ i, 0 < v i) (h : Function.Injective (fun i ↦ (m i, v i))) :
    Function.Injective (fun i ↦ gaussianScore (m i) (v i)) := by
  intro i j he
  have h0 := congrArg (Polynomial.eval 0) he
  have h1 := congrArg (Polynomial.eval 1) he
  simp [gaussianScore] at h0 h1
  have heinv : (v i : ℝ)⁻¹ = (v j : ℝ)⁻¹ := by linarith
  have hevar : v i = v j := NNReal.eq (inv_injective heinv)
  rw [hevar] at h0
  have hemean := (div_left_inj' (show (v j : ℝ) ≠ 0 from (NNReal.coe_pos.mpr (hv j)).ne')).mp h0
  exact h (Prod.ext hemean hevar)

/-- Pointwise polynomial independence on any finite collection of distinct Gaussians. -/
theorem gaussian_polynomials_on {κ : Type*} (m : κ → ℝ) (v : κ → ℝ≥0) (hv : ∀ a, 0 < v a)
    (hd : Function.Injective (fun a ↦ (m a, v a))) (s : Finset κ) (P : κ → ℝ[X])
    (hz : ∀ x, ∑ a ∈ s, (P a).eval x * gaussianPDFReal (m a) (v a) x = 0) :
    ∀ a ∈ s, P a = 0 :=
  independent_of_scores (fun i x ↦ (gaussianPDFReal_pos (m i) (v i) x (hv i).ne').ne')
    (fun i x ↦ gaussian_hasDerivAt (m i) (v i) (hv i) x) (score_injective _ _ hv hd) s P hz

/-- A polynomial-weighted relation among distinct true Gaussian densities, even just
almost everywhere under their mixture law, forces every coefficient polynomial to vanish. -/
theorem gaussian_polynomial_independence {κ : Type*} [Fintype κ] [Nonempty κ]
    (τ : GaussianFit κ) (hd : Function.Injective (fun a ↦ (τ.mean a, τ.variance a)))
    (P : κ → ℝ[X]) (hz : ∀ᵐ x ∂τ.law, ∑ a, (P a).eval x * τ.component a x = 0) :
    ∀ a, P a = 0 := by
  have hμ : (volume : Measure ℝ) ≪ τ.law := by
    rw [τ.law_eq_withDensity]
    apply withDensity_absolutelyContinuous'
    · unfold mixture GaussianFit.component
      fun_prop
    · exact ae_of_all _ fun x ↦ (ENNReal.ofReal_pos.mpr (τ.mixture_pos x)).ne'
  have hc : Continuous fun x ↦ ∑ a, (P a).eval x * τ.component a x := by
    unfold GaussianFit.component gaussianPDFReal
    fun_prop
  have he := (hc.ae_eq_iff_eq volume continuous_zero).mp (hμ.ae_le hz)
  have H := gaussian_polynomials_on τ.mean τ.variance τ.variance_pos hd Finset.univ P (congrFun he)
  exact fun a ↦ H a (Finset.mem_univ a)

end GaussianMixtureEM
