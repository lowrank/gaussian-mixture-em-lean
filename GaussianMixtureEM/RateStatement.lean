module

public import GaussianMixtureEM.Coercivity
public import GaussianMixtureEM.LocalRates
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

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

private theorem groupedError_nonneg [Nonempty ι] [DecidableEq κ] (τ : GaussianFit κ)
    (g : ι → κ) (θ : GaussianFit ι) : 0 ≤ groupedError τ g θ := by
  let i : ι := Classical.choice inferInstance
  have h := ((groupedError_le_iff τ g θ _).mp le_rfl) i
  exact (add_nonneg (abs_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))).trans h

/-- The limit of the fitted coordinates is a positive exact split if the grouped error
vanishes and every fitted weight is eventually bounded away from zero. -/
theorem exact_limit_of_coordinates [Nonempty ι] [DecidableEq κ] (τ : GaussianFit κ) (g : ι → κ)
    (θ : ℕ → GaussianFit ι) (z : (ι → ℝ) × (ι → ℝ) × (ι → ℝ)) {w : ℝ} (hw : 0 < w)
    (hz : Tendsto (fun t ↦ (θ t).coordinates) atTop (𝓝 z))
    (hweight : ∀ᶠ t in atTop, ∀ i, w ≤ (θ t).weight i)
    (herr : Tendsto (fun t ↦ groupedError τ g (θ t)) atTop (𝓝 0)) :
    ∃ limit : GaussianFit ι, groupedError τ g limit = 0 ∧ Tendsto θ atTop (𝓝 limit) := by
  have weight (i) : Tendsto (fun t ↦ (θ t).weight i) atTop (𝓝 (z.1 i)) :=
    tendsto_pi_nhds.mp hz.fst_nhds i
  have mean (i) : Tendsto (fun t ↦ (θ t).mean i) atTop (𝓝 (z.2.1 i)) :=
    tendsto_pi_nhds.mp hz.snd_nhds.fst_nhds i
  have var (i) : Tendsto (fun t ↦ ((θ t).variance i : ℝ)) atTop (𝓝 (z.2.2 i)) :=
    tendsto_pi_nhds.mp hz.snd_nhds.snd_nhds i
  let G (a : κ) := ∑ j, if g j = a then z.1 j else 0
  have groups (a) : Tendsto (fun t ↦ groupWeight g (θ t) a) atTop (𝓝 (G a)) := by
    apply tendsto_finsetSum
    intro i _
    by_cases h : g i = a
    · simpa only [h, ite_true] using weight i
    · simp only [h, ite_false]; exact tendsto_const_nhds
  have vanish (i) : G (g i) = τ.weight (g i) ∧ z.2.1 i = τ.mean (g i) ∧
      z.2.2 i = (τ.variance (g i) : ℝ) := by
    have h := (((groups (g i)).sub_const (τ.weight (g i))).abs).add
      ((((mean i).sub_const (τ.mean (g i))).abs).add (((var i).sub_const (τ.variance (g i) : ℝ)).abs))
    have hzero := le_of_tendsto_of_tendsto' h herr (fun t ↦
      ((groupedError_le_iff τ g (θ t) _).mp le_rfl) i)
    change |G (g i) - τ.weight (g i)| + (|z.2.1 i - τ.mean (g i)| +
      |z.2.2 i - (τ.variance (g i) : ℝ)|) ≤ 0 at hzero
    have hz₁ := abs_nonneg (G (g i) - τ.weight (g i))
    have hz₂ := abs_nonneg (z.2.1 i - τ.mean (g i))
    have hz₃ := abs_nonneg (z.2.2 i - (τ.variance (g i) : ℝ))
    exact ⟨sub_eq_zero.mp (abs_eq_zero.mp (by linarith : |G (g i)-τ.weight (g i)|=0)),
      sub_eq_zero.mp (abs_eq_zero.mp (by linarith : |z.2.1 i-τ.mean (g i)|=0)),
      sub_eq_zero.mp (abs_eq_zero.mp (by linarith : |z.2.2 i-(τ.variance (g i) : ℝ)|=0))⟩
  have sumw : ∑ i, z.1 i = 1 := by
    have hs := tendsto_finsetSum Finset.univ (fun i _ ↦ weight i)
    exact tendsto_nhds_unique hs (by simpa only [GaussianFit.sum_weight] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1)))
  let limit : GaussianFit ι := {
    weight := z.1
    mean := fun i ↦ τ.mean (g i)
    variance := fun i ↦ τ.variance (g i)
    weight_pos := fun i ↦ hw.trans_le (le_of_tendsto_of_tendsto tendsto_const_nhds (weight i) (hweight.mono fun _ ht ↦ ht i))
    sum_weight := sumw
    variance_pos := fun i ↦ τ.variance_pos (g i) }
  have coords : limit.coordinates = z :=
    Prod.ext rfl (Prod.ext (funext fun i ↦ (vanish i).2.1.symm) (funext fun i ↦ (vanish i).2.2.symm))
  refine ⟨limit, le_antisymm ((groupedError_le_iff _ _ _ _).2 ?_) (groupedError_nonneg _ _ _), ?_⟩
  · intro i
    change |G (g i) - τ.weight (g i)| + (|τ.mean (g i) - τ.mean (g i)| +
      |(τ.variance (g i) : ℝ) - (τ.variance (g i) : ℝ)|) ≤ 0
    simp [(vanish i).1]
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    have h := (Metric.tendsto_nhds.mp hz) ε hε
    simpa only [← coords, dist_coordinates] using h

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
    (τ : GaussianFit κ) (g : ι → κ) (θ : ℕ → GaussianFit ι) (center : GaussianFit ι)
    (hrun : ∀ t, IsEMStep τ.law (θ t) (θ (t+1))) (r : ℕ) (hr : 0 < r) {w V B C R : ℝ} (hw : 0 < w) (hV : 0 < V)
    (hB : 0 < B) (hC : 0 ≤ C) :
    let n := 4*r-2
    let A := 4 + 2*V/w + 8*V^2/w
    let D := fun t ↦ forwardKL τ (θ t)
    let a := fun t ↦ (D t)^(((n+2 : ℕ) : ℝ)⁻¹)
    (∀ t, dist (θ t) center < R →
      (∀ i, w ≤ (θ (t+1)).weight i ∧ ((θ t).variance i : ℝ) ≤ V ∧ ((θ (t+1)).variance i : ℝ) ≤ V) ∧
      a t^(n+1) ≤ B*dist (θ t) (θ (t+1)) ∧ groupedError τ g (θ t) ≤ C*a t) →
    dist (θ 0) center + A*(n+2 : ℕ)*B*a 0 < R →
    Summable (fun t ↦ dist (θ t) (θ (t+1))) ∧
    (∃ limit : GaussianFit ι, groupedError τ g limit = 0 ∧ Tendsto θ atTop (𝓝 limit)) ∧
    ∀ t : ℕ, 0 < t →
      let u := (A*B^2)⁻¹ * ((n : ℝ)/(n+2 : ℕ)) * t
      groupedError τ g (θ t) ≤ C*u^(-(n : ℝ)⁻¹) ∧
      D t ≤ u^(-((n+2 : ℕ) : ℝ)/n) := by
  intro n A D a hl hstart
  have hA : 0 < A := by dsimp [A]; positivity
  have hdec (t : ℕ) (ht : dist (θ t) center < R) :
      dist (θ t) (θ (t+1))^2 ≤ A*(D t-D (t+1)) := by
    have hbox := (hl t ht).1
    have he : θ (t+1) = stepTo τ (θ t) := eq_stepTo τ _ (hrun t)
    change _ ≤ A*(forwardKL τ (θ t)-forwardKL τ (θ (t+1)))
    rw [he] at hbox ⊢
    exact dist_sq_step_le τ (θ t) hw hV hbox
  have hD (t : ℕ) : 0 ≤ D t := (forwardKL_eq τ (θ t)).2
  have hpow (t : ℕ) : a t^(n+2) = D t := Real.rpow_inv_natCast_pow (hD t) (by omega)
  have H := local_convergence (fun t ↦ (θ t).coordinates) center.coordinates R n
    (by dsimp [n]; omega) a hA hB (fun t ↦ Real.rpow_nonneg (hD t) _)
    (fun t ht ↦ ⟨by simpa only [dist_coordinates, hpow] using hdec t ht, (hl t ht).2.1⟩) hstart
  let c := (A*B^2)⁻¹ * ((n : ℝ)/(n+2 : ℕ))
  have eRate (t : ℕ) (ht : 0 < t) :
      groupedError τ g (θ t) ≤ C*(c*t)^(-(n : ℝ)⁻¹) :=
    (hl t (H.1 t)).2.2.trans (mul_le_mul_of_nonneg_left ((H.2.2.2 t ht).1) hC)
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by dsimp [n]; omega)
  have hc : 0 < c := by dsimp [c]; positivity
  have hbase : Tendsto (fun t : ℕ ↦ c*(t : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hc tendsto_natCast_atTop_atTop
  have herr : Tendsto (fun t ↦ groupedError τ g (θ t)) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ ↦ groupedError_nonneg _ _ _)
      ((eventually_gt_atTop 0).mono eRate)
    simpa only [Function.comp_apply, mul_zero] using
      (tendsto_const_nhds (x := C)).mul ((tendsto_rpow_neg_atTop (inv_pos.mpr hn)).comp hbase)
  have hweight : ∀ᶠ t in atTop, ∀ i, w ≤ (θ t).weight i := by
    filter_upwards [eventually_gt_atTop 0] with t ht
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
    exact fun i ↦ ((hl j (H.1 j)).1 i).1
  obtain ⟨z,hz⟩ := H.2.2.1
  refine ⟨H.2.1, exact_limit_of_coordinates τ g θ z hw hz hweight herr, fun t ht ↦ ⟨eRate t ht, ?_⟩⟩
  simpa only [hpow] using (H.2.2.2 t ht).2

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
