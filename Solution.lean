module

public import GaussianMixtureEM

/-! # Proofs of the Palomar statements for Gaussian mixture EM

The solution covers single-Gaussian and finite-mixture target laws. The two
rate arguments expose their local estimates and invariant-region hypotheses.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace GaussianMixtureEM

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
  let θ : GaussianFit ι := ⟨w, m, v, hw, hsum, hv⟩
  exact ⟨fun i ↦ ⟨θ.updatedWeight_pos i, θ.centeredMoment_pos i _⟩, θ.step.sum_weight,
    θ.step_matches_mean, θ.step_matches_second⟩

/-- When all fitted components coincide, the next step preserves each weight and
sets every mean to zero and every variance to one. The common initial Gaussian is arbitrary. -/
theorem coincident_update (w : ι → ℝ) (m : ℝ) (v : ℝ≥0)
    (hw : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1) (hv : 0 < v) (i : ι) :
    let P := gaussianReal 0 1
    let r := responsibility w (fun _ ↦ gaussianPDFReal m v) i
    let mean := posteriorMoment P r id
    posteriorWeight P r = w i ∧ mean = 0 ∧
      posteriorMoment P r (fun x ↦ (x - mean) ^ 2) = 1 := by
  let θ : GaussianFit ι := ⟨w, fun _ ↦ m, fun _ ↦ v, hw, hsum, fun _ ↦ hv⟩
  obtain ⟨h₁, h₂, h₃⟩ := θ.step_of_coincident m v hv (fun _ ↦ rfl) (fun _ ↦ rfl) i
  exact ⟨h₁, h₂, congrArg (fun s : ℝ≥0 ↦ (s : ℝ)) h₃⟩

end Univariate

/-- With two positive weights, the first four Hermite moment equations force
both locations and both signed variance offsets to vanish. -/
theorem fourth_order_rigidity (p u v b c : ℝ) (hp : 0 < p) (hq : 0 < 1 - p)
    (h₁ : p * u + (1 - p) * v = 0)
    (h₂ : p * (u ^ 2 + b) + (1 - p) * (v ^ 2 + c) = 0)
    (h₃ : p * (u ^ 3 + 3 * u * b) + (1 - p) * (v ^ 3 + 3 * v * c) = 0)
    (h₄ : p * fourthMoment u b + (1 - p) * fourthMoment v c = 0) :
    u = 0 ∧ v = 0 ∧ b = 0 ∧ c = 0 := by
  exact two_component_rigidity p u v b c hp hq h₁ h₂ h₃ h₄

/-- The normalized two-point equations determine the fourth Hermite coefficient
and the expression for the leading scale coefficient appearing in equation (7.8). -/
theorem two_point_coefficient {ι : Type u} [Fintype ι] (π a : ι → ℝ) (τ : ℝ)
    (hsum : ∑ i, π i = 1) (hcenter : ∑ i, π i * a i = 0)
    (hroot : ∀ i, a i ^ 2 = 1 + τ * a i) :
    let b := fun i ↦ twoVarianceOffset τ (a i)
    let κ := ∑ i, π i * fourthMoment (a i) (b i)
    (∑ i, π i * (a i ^ 2 + b i)) = 0 ∧ (∑ i, π i * (a i ^ 3 + 3 * a i * b i)) = 0 ∧
      κ = -2 - 2 * τ ^ 2 / 3 ∧ 4 * κ ^ 2 / 24 = (2 / 3 : ℝ) * (1 + τ ^ 2 / 3) ^ 2 := by
  obtain ⟨h₂, h₃, h₄⟩ := two_hermite_coefficients π a τ hsum hcenter hroot
  refine ⟨h₂, h₃, h₄, ?_⟩
  dsimp only
  rw [h₄]
  exact two_scale_coefficient τ

/-- A nonnegative loss sequence with a power decrease at every step has this
explicit bound at every positive iteration, including if it reaches zero. -/
theorem power_loss_bound (L : ℕ → ℝ) {c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ)
    (hL : ∀ t, 0 ≤ L t) (hstep : ∀ t, c * (L t) ^ (1 + γ) ≤ L t - L (t + 1))
    {t : ℕ} (ht : 0 < t) :
    L t ≤ (c * γ * t) ^ (-(γ⁻¹)) := by
  exact loss_bound L hc hγ hL hstep ht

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
  refine ⟨fun i x y ↦ responsibility_product w p q i x y (hq y), ?_⟩
  calc
    _ = ∫ z, Real.log ((t z.1 * q z.2) / (mixture w p z.1 * q z.2)) ∂P.prod Q := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun ⟨x, y⟩ ↦ ?_
      dsimp only
      rw [mixture_product w p q x y]
    _ = _ := relativeEntropy_product P Q t (mixture w p) q hq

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
  exact ⟨posteriorWeight_product P Q r, posteriorMoment_axial P Q r f,
    posteriorMoment_transverse P Q r u hr, posteriorCov_axial P Q r f g,
    posteriorCov_transverse P Q r u v hr, posteriorCov_cross P Q r f u hr hu⟩

end Product

section SeveralTargets

open GaussianFit InformationTheory Matrix
open scoped Topology

/-- Every valid initial fit has a unique infinite EM run. Each step matches both raw target moments. -/
theorem mixture_em_update {ι : Type u} {κ : Type v} [Fintype ι] [Nonempty ι] [Fintype κ]
    (τ : GaussianFit κ) (start : GaussianFit ι) :
    (∃! θ : ℕ → GaussianFit ι, θ 0 = start ∧ ∀ t, IsEMStep τ.law (θ t) (θ (t+1))) ∧
    ∀ σ : GaussianFit ι, IsEMStep τ.law start σ →
      (∑ i, σ.weight i * σ.mean i) = ∑ a, τ.weight a * τ.mean a ∧
      (∑ i, σ.weight i * (σ.mean i^2 + (σ.variance i : ℝ))) =
        ∑ a, τ.weight a * (τ.mean a^2 + (τ.variance a : ℝ)) := by
  refine ⟨existsUnique_run τ start, fun σ h ↦ ?_⟩
  rw [eq_stepTo τ start h]
  exact stepTo_moments τ start

/-- Every trajectory starting at an exact density fit remains there with zero forward KL. -/
theorem exact_fit_stationary {ι : Type u} {κ : Type v} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    (τ : GaussianFit κ) (θ : ℕ → GaussianFit ι)
    (hrun : ∀ t, IsEMStep τ.law (θ t) (θ (t+1)))
    (h : ∀ x, mixture τ.weight τ.component x = mixture (θ 0).weight (θ 0).component x) :
    ∀ t, θ t = θ 0 ∧ klDiv τ.law (θ t).law = 0 := by
  have eqt (t : ℕ) : θ t = θ 0 := by
    induction t with
    | zero => rfl
    | succ t ih => rw [eq_stepTo τ _ (hrun t), ih, stepTo_of_exact τ _ h]
  intro t
  exact ⟨eqt t, klDiv_eq_zero_iff.mpr (by rw [eqt t]; exact (law_eq_iff_density τ _).mpr h)⟩

/-- Coincident fitted components reach a fixed point of strictly positive forward KL for any target with two or more distinct true Gaussians. -/
theorem coincident_mixture_obstruction {ι : Type u} {κ : Type v} [Fintype ι] [Nonempty ι]
    [Fintype κ] [Nontrivial κ] (τ : GaussianFit κ)
    (hd : Function.Injective (fun a ↦ (τ.mean a, τ.variance a))) (θ : ℕ → GaussianFit ι)
    (hrun : ∀ t, IsEMStep τ.law (θ t) (θ (t+1)))
    (hc : ∀ i j, (θ 0).atom i = (θ 0).atom j) :
    (∀ i, (θ 1).weight i = (θ 0).weight i ∧ (θ 1).mean i = ∫ x, x ∂τ.law ∧
      ((θ 1).variance i : ℝ) = ∫ x, (x - ∫ y, y ∂τ.law)^2 ∂τ.law) ∧
    (∀ t, θ (t+1) = θ 1) ∧ 0 < klDiv τ.law (θ 1).law := by
  exact coincident_run τ hd θ hrun hc

/-- At every EM step, splitting in fixed positive proportions preserves the fitted law and the grouped parameter error. -/
theorem split_trajectories {ι : Type u} {κ : Type v} {J : ι → Type w}
    [Fintype ι] [Nonempty ι] [Fintype κ] [DecidableEq κ] [∀ i, Fintype (J i)] [∀ i, Nonempty (J i)]
    (τ : GaussianFit κ) (g : ι → κ) (c : ∀ i, J i → ℝ)
    (hc : ∀ i j, 0 < c i j) (hs : ∀ i, ∑ j, c i j = 1)
    (θ : ℕ → GaussianFit ι) (σ : ℕ → GaussianFit (Σ i, J i))
    (hθ : ∀ t, IsEMStep τ.law (θ t) (θ (t+1))) (hσ : ∀ t, IsEMStep τ.law (σ t) (σ (t+1)))
    (hinit : IsSplit c (θ 0) (σ 0)) (t : ℕ) :
    IsSplit c (θ t) (σ t) ∧ (σ t).law = (θ t).law ∧
      ∀ δ, WithinError τ (fun z ↦ g z.1) (σ t) δ ↔ WithinError τ g (θ t) δ := by
  let i := Classical.choice (inferInstance : Nonempty ι)
  let : Nonempty (Σ i, J i) := ⟨⟨i, Classical.choice (inferInstance : Nonempty (J i))⟩⟩
  exact split_runs τ c hc hs g θ σ hθ hσ hinit t

/-- The forward KL is finite, decreases at every EM step, and its decrease dominates the complete-data KL gain. -/
theorem mixture_kl_decrease {ι : Type u} {κ : Type v} [Fintype ι] [Nonempty ι] [Fintype κ]
    [Nonempty κ] (τ : GaussianFit κ) (θ σ : GaussianFit ι) (h : IsEMStep τ.law θ σ) :
    klDiv τ.law θ.law = ENNReal.ofReal (forwardKL τ θ) ∧ 0 ≤ forwardKL τ θ ∧
    forwardKL τ σ ≤ forwardKL τ θ ∧
    (∑ i, σ.weight i * (Real.log (σ.weight i / θ.weight i) +
      (Real.log ((θ.variance i : ℝ)/(σ.variance i : ℝ)) +
      ((σ.variance i : ℝ) + (σ.mean i-θ.mean i)^2)/(θ.variance i : ℝ) - 1)/2)) ≤
        forwardKL τ θ - forwardKL τ σ := by
  rw [eq_stepTo τ θ h]
  exact ⟨(forwardKL_eq τ θ).1, (forwardKL_eq τ θ).2, em_kl_monotone τ θ, em_gain τ θ⟩

/-- Normalized location derivatives at distinct true Gaussians are linearly independent modulo equality almost everywhere. -/
theorem gaussian_location_jets {κ : Type*} [Fintype κ] [Nonempty κ] (τ : GaussianFit κ)
    (hd : Function.Injective (fun a ↦ (τ.mean a, τ.variance a))) (N : ℕ) :
    let ψ (a : κ) (i : ℕ) (x : ℝ) :=
      iteratedDeriv i (fun m ↦ gaussianPDFReal m (τ.variance a) x) (τ.mean a) /
        mixture τ.weight τ.component x
    (∀ a i, MemLp (ψ a i) 2 τ.law) ∧
    ∀ b : κ → ℕ → ℝ, (∀ᵐ x ∂τ.law, ∑ a, ∑ i ∈ Finset.range N, b a i * ψ a i x = 0) →
      ∀ a i, i < N → b a i = 0 := by
  exact ⟨location_jet_memLp τ, location_jets_independent τ hd N⟩

/-- At two distinct shapes the derivative exists in every direction and the four-by-four Jacobian determinant is strictly positive. -/
theorem two_shape_rank (p q a b c d : ℝ) (hp : 0 < p) (hq : 0 < q) (h : (a,b) ≠ (c,d)) :
    (∀ (u : Fin 4 → ℝ) (j : Fin 4),
      HasDerivAt (fun t : ℝ ↦ p * firstFourMoments (a+t*u 0) (b+t*u 1) j +
        q * firstFourMoments (c+t*u 2) (d+t*u 3) j) ((momentJacobian p q a b c d *ᵥ u) j) 0) ∧
    (momentJacobian p q a b c d).det = p^2*q^2*((a-c)^4/12+(b-d)^2) ∧
    0 < (momentJacobian p q a b c d).det := by
  exact ⟨momentJacobian_derivative p q a b c d, momentJacobian_det p q a b c d,
    momentJacobian_det_pos hp hq h⟩

/-- Differentiating the fitted mixture along OU evolution gives its second spatial derivative plus the derivative of x times the density. -/
theorem ou_generator {ι : Type*} [Fintype ι] (θ : GaussianFit ι) (x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ∑ i, θ.weight i * gaussianPDFReal (Real.exp (-s) * θ.mean i)
      (1 + Real.exp (-2*s)*((θ.variance i : ℝ)-1)).toNNReal x)
      (iteratedDeriv 2 (mixture θ.weight θ.component) x +
        deriv (fun y ↦ y * mixture θ.weight θ.component y) x) 0 := by
  exact ou_mixture_derivative θ x

/-- Local squared-step descent and a slope estimate imply trapping, finite length, convergence, and the two upper powers. -/
theorem local_descent_rates {E : Type*} [MetricSpace E] [CompleteSpace E] (x : ℕ → E)
    (center : E) (R : ℝ) (n : ℕ) (hn : 0 < n) (a : ℕ → ℝ) {A B : ℝ}
    (hA : 0 < A) (hB : 0 < B) (ha : ∀ t, 0 ≤ a t)
    (hlocal : ∀ t, dist (x t) center < R →
      dist (x t) (x (t+1))^2 ≤ A*(a t^(n+2)-a (t+1)^(n+2)) ∧
      a t^(n+1) ≤ B * dist (x t) (x (t+1)))
    (hstart : dist (x 0) center + A*(n+2 : ℕ)*B*a 0 < R) :
    (∀ t, dist (x t) center < R) ∧ Summable (fun t ↦ dist (x t) (x (t+1))) ∧
    (∃ z : E, Filter.Tendsto x Filter.atTop (nhds z)) ∧
    ∀ t : ℕ, 0 < t →
      let u := (A*B^2)⁻¹ * ((n : ℝ)/(n+2 : ℕ)) * t
      a t ≤ u ^ (-(n : ℝ)⁻¹) ∧ a t ^ (n+2) ≤ u ^ (-((n+2 : ℕ) : ℝ) / n) := by
  exact local_convergence x center R n hn a hA hB ha hlocal hstart

/-- A positive splitting scale with controlled jumps and loss in the invariant region has a pointwise lower bound after its first factor-two decrease. -/
theorem last_crossing_bound (n : ℕ) (hn : 0 < n) (e L : ℕ → ℝ) {A B : ℝ}
    (hA : 0 < A) (hB : 0 < B) (he : ∀ i, 0 < e i) (hL : ∀ i, 0 ≤ L i)
    (hjump : ∀ i, e i ≤ 2 * e (i+1))
    (hdec : ∀ i, (e i - e (i+1))^2 ≤ A * (L i - L (i+1)))
    (htube : ∀ i, L i ≤ B * e i ^ (n+2))
    {t : ℕ} (ht : 2 * e t ≤ e 0) :
    ((A * B * 4^(n+2) * t)⁻¹ : ℝ) ^ (n : ℝ)⁻¹ ≤ e t := by
  exact crossing_lower_rate n hn e L hA hB he hL hjump hdec htube ht

/-- The squared parameter changes in a full EM step are controlled by forward KL decrease
on a box with updated weights bounded below and variances bounded above. -/
theorem quadratic_em_step {ι : Type u} {κ : Type v} [Fintype ι] [Nonempty ι] [Fintype κ]
    [Nonempty κ] (τ : GaussianFit κ) (θ σ : GaussianFit ι) (h : IsEMStep τ.law θ σ)
    {w V : ℝ} (hw : 0 < w) (hV : 0 < V) (i : ι)
    (hw' : w ≤ σ.weight i) (ho : (θ.variance i : ℝ) ≤ V) (hn : (σ.variance i : ℝ) ≤ V) :
    let G := forwardKL τ θ - forwardKL τ σ
    (θ.weight i-σ.weight i)^2 ≤ 4*G ∧ (σ.mean i-θ.mean i)^2 ≤ (2*V/w)*G ∧
      ((σ.variance i : ℝ)-(θ.variance i : ℝ))^2 ≤ (8*V^2/w)*G := by
  obtain rfl := eq_stepTo τ θ h
  exact quadratic_step τ θ i hw hV hw' ho hn

/-- Local slope and error estimates for the actual EM updates imply convergence
to a positive exact split and the two upper rates. The largest group sets the powers. -/
theorem local_mixture_rates {ι : Type u} {κ : Type v} [Fintype ι] [Nonempty ι]
    [Fintype κ] [Nonempty κ] [DecidableEq κ] (τ : GaussianFit κ) (g : ι → κ)
    (θ : ℕ → GaussianFit ι) (center : GaussianFit ι) (hrun : ∀ t, IsEMStep τ.law (θ t) (θ (t+1)))
    {w V B C R : ℝ} (hw : 0 < w) (hV : 0 < V) (hB : 0 < B) (hC : 0 ≤ C) :
    let r := Finset.univ.sup fun a : κ ↦ (Finset.univ.filter fun i : ι ↦ g i = a).card
    let n := 4*r-2
    let A := 4 + 2*V/w + 8*V^2/w
    let x (σ : GaussianFit ι) := (σ.weight, σ.mean, fun i ↦ (σ.variance i : ℝ))
    let D (t : ℕ) := forwardKL τ (θ t)
    let a (t : ℕ) := (D t)^(((n+2 : ℕ) : ℝ)⁻¹)
    (∀ t, dist (x (θ t)) (x center) < R →
      (∀ i, w ≤ (θ (t+1)).weight i ∧ ((θ t).variance i : ℝ) ≤ V ∧ ((θ (t+1)).variance i : ℝ) ≤ V) ∧
      a t^(n+1) ≤ B*dist (x (θ t)) (x (θ (t+1))) ∧ WithinError τ g (θ t) (C*a t)) →
    dist (x (θ 0)) (x center) + A*(n+2 : ℕ)*B*a 0 < R →
    Summable (fun t ↦ dist (x (θ t)) (x (θ (t+1)))) ∧
    (∃ limit : GaussianFit ι, WithinError τ g limit 0 ∧
      Filter.Tendsto (fun t ↦ x (θ t)) Filter.atTop (nhds (x limit))) ∧
    ∀ t : ℕ, 0 < t →
      let z := (A*B^2)⁻¹ * ((n : ℝ)/(n+2 : ℕ)) * t
      WithinError τ g (θ t) (C*z^(-(n : ℝ)⁻¹)) ∧ D t ≤ z^(-((n+2 : ℕ) : ℝ)/n) := by
  intro r n A x D a hloc hstart
  have hr : 0 < r := by
    let i : ι := Classical.choice inferInstance
    have hi : 0 < (Finset.univ.filter fun j : ι ↦ g j = g i).card :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
    exact hi.trans_le (Finset.le_sup (f := fun a ↦ (Finset.univ.filter fun j : ι ↦ g j = a).card)
      (Finset.mem_univ (g i)))
  have h := rates_of_local_estimates τ g θ center hrun r hr hw hV hB hC (fun t ht ↦
    ⟨(hloc t ht).1, (hloc t ht).2.1, (groupedError_le_iff _ _ _ _).2 (hloc t ht).2.2⟩) hstart
  obtain ⟨limit,he,ht⟩ := h.2.1
  refine ⟨h.1, ⟨limit, (groupedError_le_iff _ _ _ _).mp he.le, ?_⟩,
    fun t hpos ↦ ⟨(groupedError_le_iff _ _ _ _).mp ((h.2.2 t hpos).1), (h.2.2 t hpos).2⟩⟩
  exact Metric.tendsto_nhds.mpr fun ε hε ↦ by
    simpa only [show x = coordinates from rfl, dist_coordinates] using (Metric.tendsto_nhds.mp ht ε hε)

end SeveralTargets

end Palomar
end GaussianMixtureEM
