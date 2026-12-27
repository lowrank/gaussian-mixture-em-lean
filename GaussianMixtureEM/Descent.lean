module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # From a one-step loss decrease to an iteration bound

The scalar argument in Section 5 applies to nonnegative losses, including sequences
that reach zero in finitely many steps.
-/

open Real
open scoped BigOperators

@[expose] public section

namespace GaussianMixtureEM

/-- The tangent inequality for a negative power, normalized at one. -/
theorem tangent_neg_rpow {y γ : ℝ} (hy : 0 < y) (hγ : 0 ≤ γ) :
    1 + γ * (1 - y) ≤ y ^ (-γ) := by
  rw [Real.rpow_def_of_pos hy]
  calc
    _ ≤ Real.log y * (-γ) + 1 := by
      nlinarith [mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos hy) hγ]
    _ ≤ _ := Real.add_one_le_exp _

/-- One positive loss step increases the reciprocal power by at least `c * γ`. -/
theorem reciprocal_gain {a b c γ : ℝ} (ha : 0 < a) (hb : 0 < b) (hγ : 0 ≤ γ)
    (hstep : c * a ^ (1 + γ) ≤ a - b) :
    a ^ (-γ) + c * γ ≤ b ^ (-γ) := by
  have hpow : 0 < a ^ γ := Real.rpow_pos_of_pos ha _
  have hstep' : c * a ^ γ ≤ 1 - b / a := by
    rw [Real.rpow_add ha, Real.rpow_one] at hstep
    calc
      _ ≤ (a - b) / a := (le_div_iff₀ ha).2 (by linarith only [hstep])
      _ = _ := by field_simp
  have h := calc
    1 + γ * (c * a ^ γ) ≤ 1 + γ * (1 - b / a) := by gcongr
    _ ≤ (b / a) ^ (-γ) := tangent_neg_rpow (div_pos hb ha) hγ
  rw [Real.div_rpow hb.le ha.le] at h
  have h' := (le_div_iff₀ (Real.rpow_pos_of_pos ha (-γ))).1 h
  rw [Real.rpow_neg ha.le] at h' ⊢
  calc
    _ = (1 + γ * (c * a ^ γ)) * (a ^ γ)⁻¹ := by field_simp
    _ ≤ _ := h'

/-- A power decrease at every step yields an explicit last-iterate loss bound. -/
theorem loss_bound (L : ℕ → ℝ) {c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ)
    (hL : ∀ t, 0 ≤ L t) (hstep : ∀ t, c * (L t) ^ (1 + γ) ≤ L t - L (t + 1))
    {t : ℕ} (ht : 0 < t) :
    L t ≤ (c * γ * t) ^ (-(γ⁻¹)) := by
  have hmono (n : ℕ) : L (n + 1) ≤ L n := by
    linarith [hstep n, mul_nonneg hc.le (Real.rpow_nonneg (hL n) (1 + γ))]
  have hgain (n : ℕ) : 0 < L n → c * γ * n ≤ (L n) ^ (-γ) := by
    induction n with
    | zero => simpa using fun (_ : 0 < L 0) ↦ Real.rpow_nonneg (hL 0) (-γ)
    | succ n ih =>
      intro hn
      have hprev := hn.trans_le (hmono n)
      have hrec := reciprocal_gain hprev hn hγ.le (hstep n)
      push_cast
      linarith [ih hprev]
  rcases (hL t).eq_or_lt with htzero | htpos
  · rw [← htzero]
    positivity
  have hbase : 0 < c * γ * (t : ℝ) := by positivity
  have hle := Real.rpow_le_rpow_of_nonpos hbase (hgain t htpos)
    (neg_nonpos.mpr (inv_nonneg.mpr hγ.le))
  rwa [← Real.rpow_mul (hL t), neg_mul_neg, mul_inv_cancel₀ hγ.ne', Real.rpow_one] at hle

/-- Summing a bound on each parameter step by a difference of potentials. -/
theorem sum_step_le (step potential : ℕ → ℝ) (h : ∀ t, step t ≤ potential t - potential (t + 1))
    (n : ℕ) : ∑ t ∈ Finset.range n, step t ≤ potential 0 - potential n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    linarith [h n]

end GaussianMixtureEM
