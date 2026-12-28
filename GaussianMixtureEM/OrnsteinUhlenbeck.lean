module

public import GaussianMixtureEM.Jets
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # The fitted-density derivative along the Ornstein–Uhlenbeck flow -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Polynomial
open scoped NNReal BigOperators Topology

namespace GaussianMixtureEM

private theorem gaussian_parameter_derivative {m v : ℝ → ℝ} {s dm dv : ℝ}
    (hm : HasDerivAt m dm s) (hv : HasDerivAt v dv s) (hpos : 0 < v s) (x : ℝ) :
    HasDerivAt (fun t ↦ gaussianPDFReal (m t) (v t).toNNReal x)
      (gaussianPDFReal (m s) (v s).toNNReal x *
        ((x-m s)*dm/(v s) + ((x-m s)^2 - v s)*dv/(2*(v s)^2))) s := by
  have hconst : 0 < 2 * Real.pi * v s := by positivity
  have hroot := ((hasDerivAt_const s (2 * Real.pi)).mul hv).sqrt hconst.ne'
  have harg := ((((hasDerivAt_const s x).sub hm).pow 2).neg).div
    ((hasDerivAt_const s (2 : ℝ)).mul hv) (show 2 * v s ≠ 0 by positivity)
  have hpre : HasDerivAt (fun t ↦ (Real.sqrt (2 * Real.pi * v t))⁻¹)
      ((Real.sqrt (2 * Real.pi * v s))⁻¹ * (-dv / (2*v s))) s := by
    convert hroot.inv (Real.sqrt_pos_of_pos hconst).ne' using 1
    dsimp
    field_simp [hpos.ne', (Real.sqrt_pos_of_pos hconst).ne']
    linear_combination -dv * Real.sq_sqrt hconst.le
  have h := hpre.mul harg.exp
  refine HasDerivAt.congr_of_eventuallyEq (f := fun t ↦
    (Real.sqrt (2 * Real.pi * v t))⁻¹ * Real.exp (-(x-m t)^2/(2*v t))) ?_ ?_
  · convert h using 1
    dsimp [gaussianPDFReal]
    rw [max_eq_left hpos.le]
    field_simp [hpos.ne', (Real.sqrt_pos_of_pos hconst).ne']
    ring
  · filter_upwards [hv.continuousAt.eventually (Ioi_mem_nhds hpos)] with t ht
    simp [gaussianPDFReal, Real.coe_toNNReal _ (le_of_lt ht)]

private theorem deriv_x_mul {f : ℝ → ℝ} {x d : ℝ} (h : HasDerivAt f d x) :
    deriv (fun y ↦ y * f y) x = f x + x*d := by
  change deriv (id * f) x = _
  simpa using ((hasDerivAt_id x).mul h).deriv

/-- The s-derivative at zero of one fitted Gaussian under OU evolution is its
one-dimensional Fokker–Planck operator in the observation variable. -/
theorem ou_component_derivative (m : ℝ) (v : ℝ≥0) (hv : 0 < v) (x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ gaussianPDFReal (Real.exp (-s)*m)
      (1 + Real.exp (-2*s)*((v:ℝ)-1)).toNNReal x)
      (iteratedDeriv 2 (gaussianPDFReal m v) x + deriv (fun y ↦ y * gaussianPDFReal m v y) x) 0 := by
  have hm : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)*m) (-m) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).neg.exp.mul_const m)
  have hvar : HasDerivAt (fun s : ℝ ↦ 1 + Real.exp (-2*s)*((v:ℝ)-1)) (-2*((v:ℝ)-1)) 0 := by
    simpa using ((((hasDerivAt_id (0 : ℝ)).const_mul (-2)).exp.mul_const ((v:ℝ)-1)).const_add 1)
  have h := gaussian_parameter_derivative hm hvar (by simpa using (NNReal.coe_pos.mpr hv)) x
  convert h using 1
  rw [spatial_gaussian_jet m v hv, deriv_x_mul (gaussian_hasDerivAt m v hv x)]
  simp [gaussianJet, gaussianScore, derivative_mul]
  field_simp [(NNReal.coe_pos.mpr hv).ne']
  ring

/-- The same generator acts on the whole fitted mixture with the weights fixed. -/
theorem ou_mixture_derivative {ι : Type*} [Fintype ι] (θ : GaussianFit ι) (x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ∑ i, θ.weight i * gaussianPDFReal (Real.exp (-s) * θ.mean i)
      (1 + Real.exp (-2*s)*((θ.variance i : ℝ)-1)).toNNReal x)
      (iteratedDeriv 2 (mixture θ.weight θ.component) x +
        deriv (fun y ↦ y * mixture θ.weight θ.component y) x) 0 := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦
    (ou_component_derivative (θ.mean i) (θ.variance i) (θ.variance_pos i) x).const_mul (θ.weight i))
  convert h using 1
  have hq := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦
    (gaussian_hasDerivAt (θ.mean i) (θ.variance i) (θ.variance_pos i) x).const_mul (θ.weight i))
  unfold mixture GaussianFit.component
  rw [iteratedDeriv_fun_sum (fun i _ ↦ by unfold gaussianPDFReal; fun_prop),
    deriv_x_mul hq]
  simp only [iteratedDeriv_const_mul_field]
  simp_rw [fun i ↦ deriv_x_mul (gaussian_hasDerivAt (θ.mean i) (θ.variance i) (θ.variance_pos i) x)]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, mul_add]
  apply Finset.sum_congr rfl
  intro i _
  ring

end GaussianMixtureEM
