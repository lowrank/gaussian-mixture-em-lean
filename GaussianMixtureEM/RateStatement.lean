module

public import GaussianMixtureEM.Coercivity
public import GaussianMixtureEM.LocalRates

/-! # The endpoint of the several-component manuscript

The predicate below specifies both parts of Theorem 1.1 for the actual EM map.
The Palomar targets verify parts of its proof. The full predicate remains unproved.
-/

@[expose] public section
open Filter MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators Topology Asymptotics

namespace GaussianMixtureEM.GaussianFit

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Parameter coordinates with the sup norm on the three finite vectors. -/
def coordinates (θ : GaussianFit ι) : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) :=
  (θ.weight, θ.mean, fun i ↦ (θ.variance i : ℝ))

noncomputable instance : MetricSpace (GaussianFit ι) := MetricSpace.induced coordinates (by
  intro θ σ h
  exact eq_of_parameters (congrArg Prod.fst h) (congrArg (fun z ↦ z.2.1) h)
    (funext fun i ↦ NNReal.eq (congrFun (congrArg (fun z ↦ z.2.2) h) i))) inferInstance

theorem dist_coordinates (θ σ : GaussianFit ι) : dist θ.coordinates σ.coordinates = dist θ σ := rfl

noncomputable def groupedError [Nonempty ι] [DecidableEq κ] (τ : GaussianFit κ) (g : ι → κ)
    (θ : GaussianFit ι) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ |groupWeight g θ (g i) - τ.weight (g i)| +
    (|θ.mean i - τ.mean (g i)| + |(θ.variance i : ℝ) - (τ.variance (g i) : ℝ)|)

theorem groupedError_le_iff [Nonempty ι] [DecidableEq κ] (τ : GaussianFit κ) (g : ι → κ)
    (θ : GaussianFit ι) (δ : ℝ) : groupedError τ g θ ≤ δ ↔ WithinError τ g θ δ := by
  simp [groupedError, WithinError, Finset.sup'_le_iff]

/-- In the parameter metric the squared step is controlled by KL decrease on
any box with updated weights bounded below and variances bounded above. -/
theorem dist_sq_step_le [Nonempty ι] [Nonempty κ] (τ : GaussianFit κ) (θ : GaussianFit ι)
    {w V : ℝ} (hw : 0 < w) (hV : 0 < V) :
    let σ := stepTo τ θ
    (∀ i, w ≤ σ.weight i ∧ (θ.variance i : ℝ) ≤ V ∧ (σ.variance i : ℝ) ≤ V) →
    dist θ σ ^ 2 ≤ (4 + 2*V/w + 8*V^2/w)*(forwardKL τ θ - forwardKL τ σ) := by
  intro σ hbox
  let G := forwardKL τ θ - forwardKL τ σ
  let A := 4 + 2*V/w + 8*V^2/w
  have hG : 0 ≤ G := sub_nonneg.mpr (em_kl_monotone τ θ)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hbound (i : ι) := quadratic_step τ θ i hw hV (hbox i).1 (hbox i).2.1 (hbox i).2.2
  have h₁ : 4 ≤ A := by
    dsimp [A]
    linarith [div_nonneg (by positivity : 0 ≤ 2*V) hw.le, div_nonneg (by positivity : 0 ≤ 8*V^2) hw.le]
  have h₂ : 2*V/w ≤ A := by dsimp [A]; linarith [div_nonneg (by positivity : 0 ≤ 8*V^2) hw.le]
  have h₃ : 8*V^2/w ≤ A := by dsimp [A]; linarith [div_nonneg (by positivity : 0 ≤ 2*V) hw.le]
  have hab {x y c : ℝ} (hc : c ≤ A) (h : (x-y)^2 ≤ c*G) : dist x y ≤ Real.sqrt (A*G) := by
    rw [Real.dist_eq]
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact h.trans (mul_le_mul_of_nonneg_right hc hG)
  have hd : dist θ σ ≤ Real.sqrt (A*G) := by
    rw [← dist_coordinates, coordinates, coordinates, Prod.dist_eq, Prod.dist_eq]
    rw [max_le_iff, max_le_iff]
    exact ⟨dist_pi_le_iff'.mpr (fun i ↦ hab h₁ (hbound i).1),
      dist_pi_le_iff'.mpr (fun i ↦ (dist_comm _ _).le.trans (hab h₂ (hbound i).2.1)),
      dist_pi_le_iff'.mpr (fun i ↦ (dist_comm _ _).le.trans (hab h₃ (hbound i).2.2))⟩
  exact (pow_le_pow_left₀ dist_nonneg hd 2).trans_eq (Real.sq_sqrt (mul_nonneg hA hG))

/-- Application of the descent argument to the actual grouped error and forward
KL of an EM trajectory. The local slope and error estimates are hypotheses of
this theorem. The length estimate proves that the trajectory stays inside the ball. -/
theorem rates_of_local_estimates [Nonempty ι] [Nonempty κ] [DecidableEq κ]
    (τ : GaussianFit κ) (g : ι → κ) (start center : GaussianFit ι)
    (r : ℕ) (hr : 0 < r) {w V B C R : ℝ} (hw : 0 < w) (hV : 0 < V)
    (hB : 0 < B) (hC : 0 ≤ C) :
    let n := 4*r-2
    let A := 4 + 2*V/w + 8*V^2/w
    let θ := fun t : ℕ ↦ (stepTo τ)^[t] start
    let D := fun t ↦ forwardKL τ (θ t)
    let a := fun t ↦ (D t)^(((n+2 : ℕ) : ℝ)⁻¹)
    (∀ t, dist (θ t) center < R →
      (∀ i, w ≤ (θ (t+1)).weight i ∧ ((θ t).variance i : ℝ) ≤ V ∧ ((θ (t+1)).variance i : ℝ) ≤ V) ∧
      a t^(n+1) ≤ B*dist (θ t) (θ (t+1)) ∧ groupedError τ g (θ t) ≤ C*a t) →
    dist start center + A*(n+2 : ℕ)*B*a 0 < R →
    Summable (fun t ↦ dist (θ t) (θ (t+1))) ∧
    (∃ z, Tendsto (fun t ↦ (θ t).coordinates) atTop (𝓝 z)) ∧
    ∀ t : ℕ, 0 < t →
      let u := (A*B^2)⁻¹ * ((n : ℝ)/(n+2 : ℕ)) * t
      groupedError τ g (θ t) ≤ C*u^(-(n : ℝ)⁻¹) ∧
      D t ≤ u^(-((n+2 : ℕ) : ℝ)/n) := by
  intro n A θ D a hl hstart
  have hA : 0 < A := by dsimp [A]; positivity
  have hdec (t : ℕ) (ht : dist (θ t) center < R) :
      dist (θ t) (θ (t+1))^2 ≤ A*(D t-D (t+1)) := by
    have hbox := (hl t ht).1
    have he : θ (t+1) = stepTo τ (θ t) := Function.iterate_succ_apply' _ _ _
    change _ ≤ A*(forwardKL τ (θ t)-forwardKL τ (θ (t+1)))
    rw [he] at hbox ⊢
    exact dist_sq_step_le τ (θ t) hw hV hbox
  have hD (t : ℕ) : 0 ≤ D t := (forwardKL_eq τ (θ t)).2
  have hpow (t : ℕ) : a t^(n+2) = D t := Real.rpow_inv_natCast_pow (hD t) (by omega)
  have H := local_convergence (fun t ↦ (θ t).coordinates) center.coordinates R n
    (by dsimp [n]; omega) a hA hB (fun t ↦ Real.rpow_nonneg (hD t) _)
    (fun t ht ↦ ⟨by simpa only [dist_coordinates, hpow] using hdec t ht, (hl t ht).2.1⟩) hstart
  refine ⟨H.2.1, H.2.2.1, fun t ht ↦ ⟨(hl t (H.1 t)).2.2.trans ?_, ?_⟩⟩
  · exact mul_le_mul_of_nonneg_left ((H.2.2.2 t ht).1) hC
  · simpa only [hpow] using (H.2.2.2 t ht).2

/-- The main claim for a fixed true mixture, allocation and prescribed positive split.
Every fitted label is a pair consisting of its true group and its index within that group. -/
def SeveralTrueComponentsRateClaim [Nontrivial κ] [DecidableEq κ]
    {J : κ → Type*} [∀ a, Fintype (J a)] [∀ a, Nonempty (J a)] [Nonempty (Σ a, J a)]
    (τ : GaussianFit κ) (split₀ : GaussianFit (Σ a, J a)) : Prop :=
  let r : ℕ := Finset.univ.sup fun a ↦ Fintype.card (J a)
  let E := groupedError τ Sigma.fst
  let D := forwardKL τ
  let path (start : GaussianFit (Σ a, J a)) (t : ℕ) := (stepTo τ)^[t] start
  let parameterRate (t : ℕ) := (t : ℝ) ^ (-(4*(r : ℝ)-2)⁻¹)
  let lossRate (t : ℕ) := (t : ℝ) ^ (-(2*(r : ℝ))/(2*(r : ℝ)-1))
  let sharp (start : GaussianFit (Σ a, J a)) :=
    ((fun t ↦ E (path start t)) =Θ[atTop] parameterRate) ∧
    ((fun t ↦ D (path start t)) =Θ[atTop] lossRate)
  Function.Injective (fun a ↦ (τ.mean a, τ.variance a)) →
  Fintype.card κ < Fintype.card (Σ a, J a) → E split₀ = 0 →
    (∃ δ > 0, ∀ start ∈ Metric.ball split₀ δ,
      Summable (fun t ↦ dist (path start t) (path start (t+1))) ∧
      (∃ limit : GaussianFit (Σ a, J a), E limit = 0 ∧ Tendsto (path start) atTop (𝓝 limit)) ∧
      ((fun t ↦ E (path start t)) =O[atTop] parameterRate) ∧
      ((fun t ↦ D (path start t)) =O[atTop] lossRate)) ∧
    (∀ δ > 0, ∃ start ∈ Metric.ball split₀ δ, Tendsto (path start) atTop (𝓝 split₀) ∧ sharp start) ∧
    ((∃ a, ∀ b ≠ a, Fintype.card (J b) = 1) →
      ∀ δ > 0, ∃ U : Set (GaussianFit (Σ a, J a)), U.Nonempty ∧ IsOpen U ∧
        U ⊆ Metric.ball split₀ δ ∧ ∀ start ∈ U, sharp start)

end GaussianMixtureEM.GaussianFit
