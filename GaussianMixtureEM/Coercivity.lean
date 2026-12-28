module

public import GaussianMixtureEM.Likelihood

/-! # The KL decrease controls changes in all three fitted parameters -/

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace GaussianMixtureEM.GaussianFit

private theorem root_log_gap {x : ℝ} (hx : 0 < x) :
    (Real.sqrt x - 1)^2 ≤ x-1-Real.log x := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos_of_pos hx)
  rw [Real.log_sqrt hx.le] at h
  nlinarith [Real.sq_sqrt hx.le]

private theorem root_ratio {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    y * (Real.sqrt (x/y)-1)^2 = (Real.sqrt x - Real.sqrt y)^2 := by
  rw [Real.sqrt_div hx.le, ← Real.sq_sqrt hy.le]
  rw [Real.sqrt_sq (Real.sqrt_nonneg _)]
  field_simp [(Real.sqrt_pos_of_pos hy).ne']

private theorem weight_gap {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (Real.sqrt a - Real.sqrt b)^2 ≤ a-b + b*Real.log (b/a) := by
  have h := mul_le_mul_of_nonneg_left (root_log_gap (div_pos ha hb)) hb.le
  rw [root_ratio ha hb, Real.log_div ha.ne' hb.ne'] at h
  rw [Real.log_div hb.ne' ha.ne']
  field_simp [hb.ne'] at h
  nlinarith only [h]

private theorem gaussian_gap {v w : ℝ} (hv : 0 < v) (hw : 0 < w) (u : ℝ) :
    ((Real.sqrt w - Real.sqrt v)^2+u^2)/v ≤ Real.log (v/w) + (w+u^2)/v-1 := by
  have h := root_log_gap (div_pos hw hv)
  rw [← root_ratio hw hv, add_div, mul_div_cancel_left₀ _ hv.ne', Real.log_div hv.ne' hw.ne']
  rw [Real.log_div hw.ne' hv.ne'] at h
  rw [add_div w (u^2)]
  linarith only [h]

private noncomputable def motion {ι : Type*} [Fintype ι] (θ σ : GaussianFit ι) (i : ι) : ℝ :=
  (Real.sqrt (θ.weight i) - Real.sqrt (σ.weight i))^2 +
    σ.weight i / (2*(θ.variance i : ℝ)) *
    ((Real.sqrt (σ.variance i : ℝ) - Real.sqrt (θ.variance i : ℝ))^2 + (σ.mean i-θ.mean i)^2)

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]

private theorem sum_motion_le (τ : GaussianFit κ) (θ : GaussianFit ι) :
    ∑ i, motion θ (stepTo τ θ) i ≤ forwardKL τ θ - forwardKL τ (stepTo τ θ) := by
  let σ := stepTo τ θ
  apply le_trans _ (em_gain τ θ)
  have hzero : (∑ i, (θ.weight i-σ.weight i)) = 0 := by
    rw [Finset.sum_sub_distrib, θ.sum_weight, σ.sum_weight, sub_self]
  rw [← zero_add (∑ i, _ * _), ← hzero, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hw := weight_gap (θ.weight_pos i) (σ.weight_pos i)
  have hv := gaussian_gap (NNReal.coe_pos.mpr (θ.variance_pos i)) (NNReal.coe_pos.mpr (σ.variance_pos i))
    (σ.mean i-θ.mean i)
  have h := add_le_add hw (mul_le_mul_of_nonneg_left hv (div_nonneg (σ.weight_pos i).le (by norm_num : (0:ℝ) ≤ 2)))
  change motion θ σ i ≤ θ.weight i - σ.weight i + σ.weight i * _
  unfold motion
  simp only [← show σ = stepTo τ θ from rfl]
  convert h using 1 <;> ring

/-- The changes in a single label's weight, location and variance are jointly
controlled by the actual KL decrease. This estimate holds globally. -/
theorem component_motion_le (τ : GaussianFit κ) (θ : GaussianFit ι) (i : ι) :
    let σ := stepTo τ θ
    (Real.sqrt (θ.weight i) - Real.sqrt (σ.weight i))^2 +
      σ.weight i / (2*(θ.variance i : ℝ)) *
      ((Real.sqrt (σ.variance i : ℝ) - Real.sqrt (θ.variance i : ℝ))^2 + (σ.mean i-θ.mean i)^2) ≤
      forwardKL τ θ - forwardKL τ σ := by
  exact (Finset.single_le_sum (f := motion θ (stepTo τ θ)) (fun j _ ↦ by
    unfold motion
    exact add_nonneg (sq_nonneg _) (mul_nonneg
      (div_nonneg ((stepTo τ θ).weight_pos j).le (by positivity)) (add_nonneg (sq_nonneg _) (sq_nonneg _))))
    (Finset.mem_univ i)).trans (sum_motion_le τ θ)

private theorem unroot_sq {x y M : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxM : x ≤ M) (hyM : y ≤ M) :
    (x-y)^2 ≤ 4*M*(Real.sqrt x-Real.sqrt y)^2 := by
  have H := pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y))
    (add_le_add (Real.sqrt_le_sqrt hxM) (Real.sqrt_le_sqrt hyM)) 2
  have h : (Real.sqrt x+Real.sqrt y)^2 ≤ 4*M := by nlinarith [Real.sq_sqrt (hx.trans hxM)]
  have he : x-y = (Real.sqrt x+Real.sqrt y)*(Real.sqrt x-Real.sqrt y) := by
    rw [← sq_sub_sq, Real.sq_sqrt hx, Real.sq_sqrt hy]
  rw [he, mul_pow]
  exact mul_le_mul_of_nonneg_right h (sq_nonneg _)

/-- On a box with updated weights at least w and both variances at most V,
the ordinary squared changes satisfy explicit bounds for each label. -/
theorem quadratic_step (τ : GaussianFit κ) (θ : GaussianFit ι) (i : ι)
    {w V : ℝ} (hw : 0 < w) (hV : 0 < V) :
    let σ := stepTo τ θ
    let G := forwardKL τ θ - forwardKL τ σ
    w ≤ σ.weight i → (θ.variance i : ℝ) ≤ V → (σ.variance i : ℝ) ≤ V →
    (θ.weight i-σ.weight i)^2 ≤ 4*G ∧ (σ.mean i-θ.mean i)^2 ≤ (2*V/w)*G ∧
      ((σ.variance i : ℝ)-(θ.variance i : ℝ))^2 ≤ (8*V^2/w)*G := by
  intro σ G hw' hOld hNew
  have h := component_motion_le τ θ i
  let H := (Real.sqrt (σ.variance i : ℝ)-Real.sqrt (θ.variance i : ℝ))^2 + (σ.mean i-θ.mean i)^2
  let W := (Real.sqrt (θ.weight i)-Real.sqrt (σ.weight i))^2
  change W + σ.weight i/(2*(θ.variance i : ℝ))*H ≤ G at h
  have hH : 0 ≤ H := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hW : 0 ≤ W := sq_nonneg _
  have hcoef : w/(2*V) ≤ σ.weight i/(2*(θ.variance i : ℝ)) := by
    gcongr
    · exact (σ.weight_pos i).le
    · exact mul_pos (by norm_num) (NNReal.coe_pos.mpr (θ.variance_pos i))
  have hsmall : w/(2*V)*H ≤ G :=
    (mul_le_mul_of_nonneg_right hcoef hH).trans ((le_add_of_nonneg_left hW).trans h)
  have hbound : H ≤ (2*V/w)*G := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hw]
    rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos (by norm_num) hV)] at hsmall
    linarith only [hsmall]
  have hwi (γ : GaussianFit ι) : γ.weight i ≤ 1 := γ.sum_weight ▸
    Finset.single_le_sum (fun j _ ↦ (γ.weight_pos j).le) (Finset.mem_univ i)
  constructor
  · have hW' : W ≤ G := (le_add_of_nonneg_right (mul_nonneg (div_nonneg (σ.weight_pos i).le (by positivity : 0 ≤ 2 * (θ.variance i : ℝ))) hH)).trans h
    have hu := unroot_sq (θ.weight_pos i).le (σ.weight_pos i).le (hwi θ) (hwi σ)
    linarith only [hu, hW']
  constructor
  · exact (le_add_of_nonneg_left (sq_nonneg _)).trans hbound
  · have hu := unroot_sq (NNReal.coe_nonneg (σ.variance i)) (NNReal.coe_nonneg (θ.variance i)) hNew hOld
    calc
      _ ≤ _ := hu
      _ ≤ 4*V*H := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)
      _ ≤ 4*V*((2*V/w)*G) := mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = _ := by ring

end GaussianMixtureEM.GaussianFit
