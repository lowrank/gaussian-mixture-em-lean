module

public import GaussianMixtureEM.Population
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Tactic.FinCases

/-! # The four moment equations for two distinct shapes

B denotes half of the scaled variance offset, so the generating function is
exp(Az+Bz²). The determinant stays positive when the locations agree and the
variance offsets differ.
-/

@[expose] public section
open Matrix Polynomial
open scoped Polynomial BigOperators

namespace GaussianMixtureEM

/-- The coefficients of degrees one through four of exp(Az + Bz²). -/
noncomputable def firstFourMoments {R : Type*} [Field R] (a b : R) : Fin 4 → R :=
  ![a, a^2/2+b, a^3/((6 : ℕ) : R)+a*b, a^4/((24 : ℕ) : R)+a^2*b/2+b^2/2]

/-- The Jacobian columns of one weighted atom with respect to A and B. -/
noncomputable def momentJacobian (p q a b c d : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![p, 0, q, 0;
    p*a, p, q*c, q;
    p*(a^2/2+b), p*a, q*(c^2/2+d), q*c;
    p*(a^3/((6 : ℕ) : ℝ)+a*b), p*(a^2/2+b), q*(c^3/((6 : ℕ) : ℝ)+c*d), q*(c^2/2+d)]

private theorem one_shape_derivative (a b u v : ℝ) (j : Fin 4) :
    HasDerivAt (fun t : ℝ ↦ firstFourMoments (a+t*u) (b+t*v) j)
      (![1, a, a^2/2+b, a^3/6+a*b] j * u + ![0, 1, a, a^2/2+b] j * v) 0 := by
  let A : ℝ[X] := C a + X * C u
  let B : ℝ[X] := C b + X * C v
  let P : Fin 4 → ℝ[X] := ![A, A^2 * C (1/2) + B, A^3 * C (1/6) + A*B,
    A^4 * C (1/24) + A^2 * B * C (1/2) + B^2 * C (1/2)]
  have h := (P j).hasDerivAt 0
  convert h using 1
  · funext t
    fin_cases j <;> simp [firstFourMoments, P, A, B] <;> ring
  · fin_cases j <;> simp [P, A, B, derivative_mul, derivative_pow] <;> ring

/-- Each row of the displayed matrix differentiates the corresponding moment
along every parameter direction. -/
theorem momentJacobian_derivative (p q a b c d : ℝ) (u : Fin 4 → ℝ) (j : Fin 4) :
    HasDerivAt (fun t : ℝ ↦ p * firstFourMoments (a+t*u 0) (b+t*u 1) j +
      q * firstFourMoments (c+t*u 2) (d+t*u 3) j)
      ((momentJacobian p q a b c d *ᵥ u) j) 0 := by
  have h := ((one_shape_derivative a b (u 0) (u 1) j).const_mul p).add
    ((one_shape_derivative c d (u 2) (u 3) j).const_mul q)
  convert h using 1
  fin_cases j <;> simp [momentJacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

theorem momentJacobian_det (p q a b c d : ℝ) :
    (momentJacobian p q a b c d).det = p^2*q^2*((a-c)^4/12+(b-d)^2) := by
  rw [Matrix.det_succ_row_zero]
  simp [momentJacobian, Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply,
    Fin.succAbove]
  ring

/-- The two-shape moment map has full rank at every pair of distinct shapes. -/
theorem momentJacobian_det_pos {p q a b c d : ℝ} (hp : 0 < p) (hq : 0 < q)
    (h : (a,b) ≠ (c,d)) : 0 < (momentJacobian p q a b c d).det := by
  rw [momentJacobian_det]
  apply mul_pos (by positivity)
  by_cases hac : a = c
  · have hbd : b-d ≠ 0 := fun e ↦ h (Prod.ext hac (sub_eq_zero.mp e))
    exact add_pos_of_nonneg_of_pos (by positivity) (sq_pos_of_ne_zero hbd)
  · exact add_pos_of_pos_of_nonneg (div_pos (Even.pow_pos (by decide : Even 4) (sub_ne_zero.mpr hac))
      (by norm_num)) (sq_nonneg _)

end GaussianMixtureEM
