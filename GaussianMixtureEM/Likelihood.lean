module

public import GaussianMixtureEM.Identifiability

/-! # Forward KL divergence and the increase of the EM objective -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter InformationTheory
open scoped NNReal BigOperators

namespace GaussianMixtureEM.GaussianFit

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]

theorem log_gaussian (m : ℝ) (v : ℝ≥0) (hv : 0 < v) (x : ℝ) :
    Real.log (gaussianPDFReal m v x) =
      -(Real.log (2*Real.pi) + Real.log (v:ℝ))/2 - (x-m)^2/(2*(v:ℝ)) := by
  have h : 0 < 2 * Real.pi * (v : ℝ) := by positivity
  rw [gaussianPDFReal, Real.log_mul (inv_ne_zero (Real.sqrt_pos_of_pos h).ne') (Real.exp_ne_zero _),
    Real.log_inv, Real.log_sqrt h.le, Real.log_mul (by positivity) (NNReal.coe_pos.mpr hv).ne',
    Real.log_exp]
  ring

omit [Nonempty ι] [Nonempty κ] in
theorem log_joint_integrable (τ : GaussianFit κ) (θ : GaussianFit ι) (i : ι) :
    Integrable (fun x ↦ Real.log (θ.weight i * θ.component i x)) τ.law := by
  simp only [Real.log_mul (θ.weight_pos i).ne' (gaussianPDFReal_pos _ _ _ (θ.variance_pos i).ne').ne',
    component, log_gaussian _ _ (θ.variance_pos i)]
  have h : MemLp (fun x : ℝ ↦ x - θ.mean i) 2 τ.law := τ.memLp_id_law.sub (memLp_const _)
  exact (integrable_const _).add ((integrable_const _).sub (h.integrable_sq.div_const _))

omit [Nonempty κ] in
theorem log_density_integrable (τ : GaussianFit κ) (θ : GaussianFit ι) :
    Integrable (fun x ↦ Real.log (mixture θ.weight θ.component x)) τ.law := by
  let i := Classical.choice (inferInstance : Nonempty ι)
  let M := ∑ j, θ.weight j * (Real.sqrt (2*Real.pi*(θ.variance j : ℝ)))⁻¹
  refine integrable_of_le_of_le (Real.measurable_log.comp θ.density_measurable).aestronglyMeasurable
    (g₁ := fun x ↦ Real.log (θ.weight i * θ.component i x)) (g₂ := fun _ ↦ Real.log M)
    (ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_) (τ.log_joint_integrable θ i) (integrable_const _)
  · apply Real.log_le_log (mul_pos (θ.weight_pos i) (gaussianPDFReal_pos _ _ _ (θ.variance_pos i).ne'))
    exact Finset.single_le_sum (fun j _ ↦ mul_nonneg (θ.weight_pos j).le (gaussianPDFReal_nonneg _ _ _))
      (Finset.mem_univ i)
  · apply Real.log_le_log (θ.mixture_pos x)
    apply Finset.sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_left _ (θ.weight_pos j).le
    unfold component gaussianPDFReal
    apply mul_le_of_le_one_right (by positivity)
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))

/-- The forward KL expressed by the densities in the paper. -/
noncomputable def forwardKL (τ : GaussianFit κ) (θ : GaussianFit ι) : ℝ :=
  ∫ x, Real.log (mixture τ.weight τ.component x) - Real.log (mixture θ.weight θ.component x) ∂τ.law

theorem forwardKL_eq (τ : GaussianFit κ) (θ : GaussianFit ι) :
    klDiv τ.law θ.law = ENNReal.ofReal (forwardKL τ θ) ∧ 0 ≤ forwardKL τ θ := by
  let p := fun x ↦ ENNReal.ofReal (mixture τ.weight τ.component x)
  let q := fun x ↦ ENNReal.ofReal (mixture θ.weight θ.component x)
  have hp : Measurable p := τ.density_measurable.ennreal_ofReal
  have hq : Measurable q := θ.density_measurable.ennreal_ofReal
  have hμ : τ.law ≪ volume := by rw [τ.law_eq_withDensity]; exact withDensity_absolutelyContinuous _ _
  have hν : (volume : Measure ℝ) ≪ θ.law := by
    rw [θ.law_eq_withDensity]
    exact withDensity_absolutelyContinuous' hq.aemeasurable (ae_of_all _ fun x ↦
      (ENNReal.ofReal_pos.mpr (θ.mixture_pos x)).ne')
  have hrn : τ.law.rnDeriv θ.law =ᵐ[volume] fun x ↦ p x / q x := by
    have h := Measure.rnDeriv_mul_rnDeriv (μ := τ.law) (ν := θ.law) (κ := volume)
    have Hp := Measure.rnDeriv_withDensity volume hp
    have Hq := Measure.rnDeriv_withDensity volume hq
    rw [← τ.law_eq_withDensity] at Hp
    rw [← θ.law_eq_withDensity] at Hq
    filter_upwards [h (hμ.trans hν),
      Hp, Hq] with x hx hp' hq'
    change τ.law.rnDeriv θ.law x * θ.law.rnDeriv volume x = τ.law.rnDeriv volume x at hx
    rw [hq', hp'] at hx
    exact (ENNReal.eq_div_iff (ENNReal.ofReal_pos.mpr (θ.mixture_pos x)).ne' ENNReal.ofReal_ne_top).mpr (by simpa only [mul_comm] using hx)
  have hllr : llr τ.law θ.law =ᵐ[τ.law] fun x ↦
      Real.log (mixture τ.weight τ.component x) - Real.log (mixture θ.weight θ.component x) := by
    filter_upwards [hμ.ae_le hrn] with x hx
    simp only [llr, hx, ENNReal.toReal_div, p, q, ENNReal.toReal_ofReal (τ.mixture_pos x).le,
      ENNReal.toReal_ofReal (θ.mixture_pos x).le, Real.log_div (τ.mixture_pos x).ne' (θ.mixture_pos x).ne']
  have hi := (integrable_congr hllr).mpr ((τ.log_density_integrable τ).sub (τ.log_density_integrable θ))
  have hac := hμ.trans hν
  have heq := klDiv_of_ac_of_integrable hac hi
  simp only [integral_congr_ae hllr, probReal_univ, add_sub_cancel_right] at heq
  refine ⟨heq, ?_⟩
  have hpos := integral_llr_add_sub_measure_univ_nonneg hac hi
  simpa only [forwardKL, integral_congr_ae hllr, probReal_univ, add_sub_cancel_right] using hpos

omit [Nonempty ι] in
/-- For positive probability vectors, their cross-entropy gain relative to the
current posterior is nonpositive. -/
private theorem discrete_log_ratio (a b : ι → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (h₁ : ∑ i, a i = 1) (h₂ : ∑ i, b i = 1) :
    ∑ i, a i * (Real.log (b i) - Real.log (a i)) ≤ 0 := by
  calc
    _ ≤ ∑ i, (b i-a i) := by
      apply Finset.sum_le_sum
      intro i _
      rw [← Real.log_div (hb i).ne' (ha i).ne']
      calc
        _ ≤ a i * (b i / a i - 1) := mul_le_mul_of_nonneg_left
          (Real.log_le_sub_one_of_pos (div_pos (hb i) (ha i))) (ha i).le
        _ = _ := by field_simp [(ha i).ne']
    _ = 0 := by rw [Finset.sum_sub_distrib, h₁, h₂, sub_self]

/-- The Jensen step of EM, pointwise in the observation. -/
private theorem joint_log_gain (θ σ : GaussianFit ι) (x : ℝ) :
    ∑ i, θ.posterior i x * (Real.log (σ.weight i * σ.component i x) -
      Real.log (θ.weight i * θ.component i x)) ≤
      Real.log (mixture σ.weight σ.component x) - Real.log (mixture θ.weight θ.component x) := by
  let gain := Real.log (mixture σ.weight σ.component x) - Real.log (mixture θ.weight θ.component x)
  have logR (γ : GaussianFit ι) (i : ι) : Real.log (γ.posterior i x) =
      Real.log (γ.weight i * γ.component i x) - Real.log (mixture γ.weight γ.component x) :=
    Real.log_div (mul_pos (γ.weight_pos i) (gaussianPDFReal_pos _ _ _ (γ.variance_pos i).ne')).ne'
      (γ.mixture_pos x).ne'
  have hs (γ : GaussianFit ι) : ∑ i, γ.posterior i x = 1 :=
    sum_responsibility _ _ _ (γ.mixture_pos x).ne'
  have hratio := discrete_log_ratio _ _ (fun i ↦ θ.posterior_pos i x) (fun i ↦ σ.posterior_pos i x)
    (hs θ) (hs σ)
  calc
    _ = (∑ i, θ.posterior i x * (Real.log (σ.posterior i x) - Real.log (θ.posterior i x))) +
        ∑ i, θ.posterior i x * gain := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [logR, logR]
      dsimp [gain]
      ring
    _ ≤ 0 + ∑ i, θ.posterior i x * gain := add_le_add_left hratio _
    _ = _ := by rw [← Finset.sum_mul, hs, one_mul, zero_add]

omit [Nonempty κ] in
/-- The posterior second moment about any m equals the updated variance plus the
squared displacement of the updated mean. -/
theorem weighted_center (τ : GaussianFit κ) (θ : GaussianFit ι) (i : ι) (m : ℝ) :
    let σ := stepTo τ θ
    (∫ x, θ.posterior i x * (x-m)^2 ∂τ.law) =
      σ.weight i * ((σ.variance i : ℝ) + (σ.mean i-m)^2) := by
  let σ := stepTo τ θ
  change _ = σ.weight i * ((σ.variance i : ℝ) + (σ.mean i-m)^2)
  have hμ : (∫ x, θ.posterior i x * x ∂τ.law) = σ.weight i * σ.mean i := by
    change _ = posteriorWeight _ _ * posteriorMoment _ _ id
    unfold posteriorMoment
    simp only [id_eq]
    field_simp [(θ.updatedWeight_pos_under τ.law i).ne']
  have hv : (∫ x, θ.posterior i x * (x-σ.mean i)^2 ∂τ.law) = σ.weight i * (σ.variance i : ℝ) := by
    change _ = σ.weight i * ((∫ x, θ.posterior i x * (x-σ.mean i)^2 ∂τ.law) / σ.weight i)
    field_simp [(σ.weight_pos i).ne']
  rw [θ.weighted_sq_center_under τ.law τ.memLp_id_law i (σ.mean i), hμ] at hv
  rw [θ.weighted_sq_center_under τ.law τ.memLp_id_law, hμ]
  change _ - _ + σ.weight i * m^2 = _
  change _ - _ + σ.weight i * σ.mean i ^ 2 = _ at hv
  linarith only [hv]

private noncomputable def logJointConst (θ : GaussianFit ι) (i : ι) : ℝ :=
  Real.log (θ.weight i) - (Real.log (2*Real.pi) + Real.log (θ.variance i : ℝ))/2

omit [Nonempty κ] in
private theorem posterior_log_joint (τ : GaussianFit κ) (θ γ : GaussianFit ι) (i : ι) :
    let σ := stepTo τ θ
    (∫ x, θ.posterior i x * Real.log (γ.weight i * γ.component i x) ∂τ.law) =
      σ.weight i * (logJointConst γ i -
        ((σ.variance i : ℝ) + (σ.mean i-γ.mean i)^2) / (2*(γ.variance i : ℝ))) := by
  let σ := stepTo τ θ
  have hInt : Integrable (fun x : ℝ ↦ (x-γ.mean i)^2) τ.law :=
    (τ.memLp_id_law.sub (memLp_const (γ.mean i))).integrable_sq
  calc
    _ = ∫ x, (θ.posterior i x * logJointConst γ i -
        (θ.posterior i x * (x-γ.mean i)^2) / (2*(γ.variance i : ℝ))) ∂τ.law := by
      apply integral_congr_ae
      refine ae_of_all _ fun x ↦ ?_
      simp only [component]
      rw [Real.log_mul (γ.weight_pos i).ne' (gaussianPDFReal_pos _ _ _ (γ.variance_pos i).ne').ne']
      simp only [log_gaussian _ _ (γ.variance_pos i), logJointConst]
      ring
    _ = _ := by
      rw [integral_sub ((θ.posterior_integrable_under τ.law i).mul_const _)
        ((θ.weighted_integrable_under τ.law i hInt).div_const _), integral_mul_const, integral_div,
        weighted_center]
      change σ.weight i * _ - _ = σ.weight i * _
      ring

/-- The actual forward KL decrease bounds the gain in the complete-data model.
The fitted component weights, means and variances are all updated. -/
theorem em_gain (τ : GaussianFit κ) (θ : GaussianFit ι) :
    let σ := stepTo τ θ
    (∑ i, σ.weight i * (Real.log (σ.weight i / θ.weight i) +
      (Real.log ((θ.variance i : ℝ)/(σ.variance i : ℝ)) +
      ((σ.variance i : ℝ) + (σ.mean i-θ.mean i)^2)/(θ.variance i : ℝ) - 1)/2))
      ≤ forwardKL τ θ - forwardKL τ σ := by
  let σ := stepTo τ θ
  have hInt (γ : GaussianFit ι) (i : ι) := θ.weighted_integrable_under τ.law i (τ.log_joint_integrable γ i)
  let gain (i : ι) (x : ℝ) := θ.posterior i x * (Real.log (σ.weight i * σ.component i x) -
    Real.log (θ.weight i * θ.component i x))
  have hg (i : ι) : Integrable (gain i) τ.law :=
    θ.weighted_integrable_under τ.law i ((τ.log_joint_integrable σ i).sub (τ.log_joint_integrable θ i))
  calc
    _ = ∑ i, ∫ x, gain i x ∂τ.law := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [gain, mul_sub, integral_sub (hInt σ i) (hInt θ i), posterior_log_joint, logJointConst]
      simp only [← show σ = stepTo τ θ from rfl]
      rw [Real.log_div (σ.weight_pos i).ne' (θ.weight_pos i).ne',
        Real.log_div (NNReal.coe_pos.mpr (θ.variance_pos i)).ne' (NNReal.coe_pos.mpr (σ.variance_pos i)).ne']
      field_simp [(NNReal.coe_pos.mpr (θ.variance_pos i)).ne', (NNReal.coe_pos.mpr (σ.variance_pos i)).ne']
      ring
    _ = ∫ x, ∑ i, gain i x ∂τ.law := (integral_finsetSum _ (fun i _ ↦ hg i)).symm
    _ ≤ ∫ x, Real.log (mixture σ.weight σ.component x) - Real.log (mixture θ.weight θ.component x) ∂τ.law :=
      integral_mono (integrable_finsetSum _ (fun i _ ↦ hg i))
        ((τ.log_density_integrable σ).sub (τ.log_density_integrable θ)) (joint_log_gain θ σ)
    _ = _ := by
      change _ = forwardKL τ θ - forwardKL τ σ
      rw [forwardKL, forwardKL, integral_sub (τ.log_density_integrable σ) (τ.log_density_integrable θ),
        integral_sub (τ.log_density_integrable τ) (τ.log_density_integrable θ),
        integral_sub (τ.log_density_integrable τ) (τ.log_density_integrable σ)]
      ring

theorem em_kl_monotone (τ : GaussianFit κ) (θ : GaussianFit ι) :
    forwardKL τ (stepTo τ θ) ≤ forwardKL τ θ := by
  let σ := stepTo τ θ
  have hw := discrete_log_ratio σ.weight θ.weight σ.weight_pos θ.weight_pos σ.sum_weight θ.sum_weight
  have hv (i : ι) : 0 ≤ Real.log ((θ.variance i : ℝ)/(σ.variance i : ℝ)) +
      ((σ.variance i : ℝ)+(σ.mean i-θ.mean i)^2)/(θ.variance i : ℝ) - 1 := by
    have Ho := NNReal.coe_pos.mpr (θ.variance_pos i)
    have Hn := NNReal.coe_pos.mpr (σ.variance_pos i)
    have h := Real.log_le_sub_one_of_pos (div_pos Hn Ho)
    rw [Real.log_div Hn.ne' Ho.ne'] at h
    rw [Real.log_div Ho.ne' Hn.ne', add_div]
    linarith [div_nonneg (sq_nonneg (σ.mean i-θ.mean i)) Ho.le]
  have hgain := em_gain τ θ
  dsimp only at hgain
  simp only [← show σ = stepTo τ θ from rfl] at hgain
  simp only [mul_add, Real.log_div (σ.weight_pos _).ne' (θ.weight_pos _).ne'] at hgain
  rw [Finset.sum_add_distrib] at hgain
  have hsub : ∑ i, σ.weight i * (Real.log (σ.weight i) - Real.log (θ.weight i)) =
      -(∑ i, σ.weight i * (Real.log (θ.weight i) - Real.log (σ.weight i))) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsub] at hgain
  have hvar := Finset.sum_nonneg (s := Finset.univ) (fun i _ ↦
    mul_nonneg (σ.weight_pos i).le (div_nonneg (hv i) (by norm_num : (0 : ℝ) ≤ 2)))
  linarith only [hgain, hw, hvar]

end GaussianMixtureEM.GaussianFit
