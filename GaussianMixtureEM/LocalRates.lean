module

public import GaussianMixtureEM.Descent
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Data.Nat.Find
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # The upper and lower rate arguments

Write n = 4r - 2. For the upper bound the scale is the (n+2)-th root of
the KL divergence. For the lower bound it is the root-mean-square location
of the selected split group. The latter scale need not be monotone.
-/

@[expose] public section
open scoped BigOperators

namespace GaussianMixtureEM

private theorem power_difference {x y : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) (k : ℕ) :
    x ^ (k + 1) - y ^ (k + 1) ≤ (k + 1 : ℝ) * x ^ k * (x - y) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hx := hy.trans hxy
    calc
      _ = x * (x ^ (k+1) - y ^ (k+1)) + y ^ (k+1) * (x-y) := by ring
      _ ≤ x * ((k+1 : ℝ) * x ^ k * (x-y)) + x ^ (k+1) * (x-y) :=
        add_le_add (mul_le_mul_of_nonneg_left ih hx)
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy hxy _) (sub_nonneg.mpr hxy))
      _ = _ := by push_cast; ring

private theorem local_length_step (n : ℕ) {a b d A B : ℝ}
    (hA : 0 < A) (hB : 0 < B) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hdec : d^2 ≤ A * (a^(n+2) - b^(n+2))) (hslope : a^(n+1) ≤ B*d) :
    d ≤ A * (n+2 : ℕ) * B * (a-b) := by
  have hmono : b ≤ a := by
    by_contra! h
    have hpow := pow_lt_pow_left₀ h ha (by omega : n+2 ≠ 0)
    nlinarith [mul_neg_of_pos_of_neg hA (sub_neg.mpr hpow), sq_nonneg d]
  have hdiff := power_difference hb hmono (n+1)
  have hsq : d^2 ≤ A * (n+2 : ℕ) * (B*d) * (a-b) := by
    calc
      _ ≤ A * (a^(n+2) - b^(n+2)) := hdec
      _ ≤ A * (((n+1 : ℕ) + 1 : ℝ) * a^(n+1) * (a-b)) := mul_le_mul_of_nonneg_left hdiff hA.le
      _ ≤ A * (((n+1 : ℕ) + 1 : ℝ) * (B*d) * (a-b)) := by
        gcongr
      _ = _ := by push_cast; ring
  rcases hd.eq_or_lt with h | h
  · rw [← h]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hmono)
  apply (mul_le_mul_iff_right₀ h).mp
  linarith only [hsq]

/-- The local slope and squared-step descent inequalities imply finite cumulative
length and upper bounds for the scale and the loss, with explicit constants. -/
theorem local_upper_rates (n : ℕ) (hn : 0 < n) (a d : ℕ → ℝ) {A B : ℝ}
    (hA : 0 < A) (hB : 0 < B) (ha : ∀ t, 0 ≤ a t) (hd : ∀ t, 0 ≤ d t)
    (hdec : ∀ t, d t ^ 2 ≤ A * (a t ^ (n+2) - a (t+1) ^ (n+2)))
    (hslope : ∀ t, a t ^ (n+1) ≤ B * d t) :
    let γ := (n : ℝ) / (n+2 : ℕ)
    let c := (A * B^2)⁻¹
    (∀ t, ∑ i ∈ Finset.range t, d i ≤ A * (n+2 : ℕ) * B * (a 0 - a t)) ∧
    ∀ t : ℕ, 0 < t → a t ≤ (c * γ * t) ^ (-(n : ℝ)⁻¹) ∧
      a t ^ (n+2) ≤ (c * γ * t) ^ (-((n+2 : ℕ) : ℝ) / n) := by
  let γ := (n : ℝ) / (n+2 : ℕ)
  let c := (A * B^2)⁻¹
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hN : (0 : ℝ) < (n+2 : ℕ) := by positivity
  have hγ : 0 < γ := div_pos hn' hN
  have hc : 0 < c := by dsimp [c]; positivity
  have hlength (t : ℕ) := local_length_step n hA hB (ha t) (ha (t+1)) (hd t) (hdec t) (hslope t)
  constructor
  · intro t
    have h := sum_step_le d (fun t ↦ A * (n+2 : ℕ) * B * a t)
      (fun i ↦ by simpa only [mul_sub] using hlength i) t
    simpa only [mul_sub] using h
  · intro t ht
    have recurrence (i : ℕ) :
        c * (a i ^ (n+2)) ^ (1+γ) ≤ a i ^ (n+2) - a (i+1) ^ (n+2) := by
      have hpower : (a i ^ (n+2)) ^ (1+γ) = (a i ^ (n+1)) ^ 2 := by
        rw [← Real.rpow_natCast_mul (ha i), ← pow_mul, ← Real.rpow_natCast (a i) ((n+1)*2)]
        congr 1
        dsimp [γ]
        push_cast
        field_simp
        ring
      rw [hpower]
      have hsq := pow_le_pow_left₀ (pow_nonneg (ha i) (n+1)) (hslope i) 2
      calc
        _ ≤ c * (B * d i)^2 := mul_le_mul_of_nonneg_left hsq hc.le
        _ = d i^2 / A := by dsimp [c]; field_simp
        _ ≤ _ := (div_le_iff₀ hA).mpr (by linarith only [hdec i])
    have hD := loss_bound (fun i ↦ a i ^ (n+2)) hc hγ (fun i ↦ pow_nonneg (ha i) _) recurrence ht
    have hbase : 0 < c * γ * t := by positivity
    have he : -γ⁻¹ = -((n+2 : ℕ) : ℝ) / n := by rw [show γ = (n : ℝ) / (n+2 : ℕ) from rfl, inv_div, neg_div]
    rw [he] at hD
    refine ⟨?_, hD⟩
    have hroot := Real.rpow_le_rpow (pow_nonneg (ha t) _) hD (inv_nonneg.mpr hN.le)
    rw [Real.pow_rpow_inv_natCast (ha t) (by omega), ← Real.rpow_mul hbase.le] at hroot
    convert hroot using 2
    field_simp

/-- Only estimates at points inside the ball are needed. A small initial scale
keeps the trajectory in that ball. Its parameter steps are summable and it converges. -/
theorem local_convergence {E : Type*} [MetricSpace E] [CompleteSpace E] (x : ℕ → E)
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
  let C := A*(n+2 : ℕ)*B
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hstay (t : ℕ) : dist (x t) center + C*a t < R := by
    induction t with
    | zero => exact hstart
    | succ t ih =>
      obtain ⟨hd,hs⟩ := hlocal t (by linarith [mul_nonneg hC (ha t)])
      have h := local_length_step n hA hB (ha t) (ha (t+1)) dist_nonneg hd hs
      change dist (x t) (x (t+1)) ≤ C*(a t-a (t+1)) at h
      rw [mul_sub, dist_comm (x t)] at h
      linarith [dist_triangle (x (t+1)) (x t) center]
  have hin (t : ℕ) : dist (x t) center < R := by linarith [hstay t, mul_nonneg hC (ha t)]
  have H := local_upper_rates n hn a _ hA hB ha (fun _ ↦ dist_nonneg)
    (fun t ↦ (hlocal t (hin t)).1) (fun t ↦ (hlocal t (hin t)).2)
  have hs : Summable (fun t ↦ dist (x t) (x (t+1))) :=
    summable_of_sum_range_le (c := C*a 0) (fun _ ↦ dist_nonneg) fun t ↦
      (H.1 t).trans (mul_le_mul_of_nonneg_left (sub_le_self _ (ha t)) hC)
  exact ⟨hin, hs, cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hs), H.2⟩

private theorem interval_energy (e L : ℕ → ℝ) {A : ℝ}
    (h : ∀ i, (e i - e (i+1))^2 ≤ A * (L i - L (i+1))) (s l : ℕ) :
    (e s - e (s+l))^2 ≤ l * (A * (L s - L (s+l))) := by
  have tel (f : ℕ → ℝ) (k : ℕ) :
      ∑ i ∈ Finset.range k, (f (s+i) - f (s+i+1)) = f s - f (s+k) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih, ← Nat.add_assoc]; ring
  have hsq := sq_sum_le_card_mul_sum_sq (s := Finset.range l) (f := fun i ↦ e (s+i) - e (s+i+1))
  rw [tel, Finset.card_range] at hsq
  apply hsq.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg l)
  calc
    _ ≤ ∑ i ∈ Finset.range l, A * (L (s+i) - L (s+i+1)) := Finset.sum_le_sum fun i _ ↦ h (s+i)
    _ = _ := by rw [← Finset.mul_sum, tel]

/-- A last crossing of twice the current scale gives the matching lower bound.
The scale may increase between crossings. The loss is bounded on the invariant
region, and the scale increment is paid for by the one-step loss decrease. -/
theorem crossing_lower_rate (n : ℕ) (hn : 0 < n) (e L : ℕ → ℝ) {A B : ℝ}
    (hA : 0 < A) (hB : 0 < B) (he : ∀ i, 0 < e i) (hL : ∀ i, 0 ≤ L i)
    (hjump : ∀ i, e i ≤ 2 * e (i+1))
    (hdec : ∀ i, (e i - e (i+1))^2 ≤ A * (L i - L (i+1)))
    (htube : ∀ i, L i ≤ B * e i ^ (n+2))
    {t : ℕ} (ht : 2 * e t ≤ e 0) :
    ((A * B * 4^(n+2) * t)⁻¹ : ℝ) ^ (n : ℝ)⁻¹ ≤ e t := by
  classical
  let s := Nat.findGreatest (fun i ↦ 2 * e t ≤ e i) t
  have hs : 2 * e t ≤ e s := Nat.findGreatest_spec (P := fun i ↦ 2 * e t ≤ e i) (Nat.zero_le t) ht
  have hst : s < t := by
    have hle : s ≤ t := Nat.findGreatest_le _
    exact lt_of_le_of_ne hle (fun h ↦ by rw [h] at hs; linarith [he t])
  have hnext : ¬ 2 * e t ≤ e (s+1) :=
    Nat.findGreatest_is_greatest (P := fun i ↦ 2 * e t ≤ e i) (Nat.lt_succ_self s) hst
  have hfour : e s ≤ 4 * e t := by linarith [hjump s]
  have hz := interval_energy e L hdec s (t-s)
  rw [Nat.add_sub_of_le hst.le] at hz
  have hpow := pow_le_pow_left₀ (he s).le hfour (n+2)
  have ht' : (0 : ℝ) < t := by exact_mod_cast (Nat.zero_le s).trans_lt hst
  have hab : 0 < A * B * 4^(n+2) * (t : ℝ) := by positivity
  have hscale : e t ^ 2 ≤ (A * B * 4^(n+2) * t) * e t ^ (n+2) := by
    calc
      _ ≤ (e s - e t)^2 := pow_le_pow_left₀ (he t).le (by linarith) _
      _ ≤ _ := hz
      _ ≤ (t-s : ℕ) * (A * L s) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_left (sub_le_self _ (hL t)) hA.le
      _ ≤ (t : ℝ) * (A * L s) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le t s) (mul_nonneg hA.le (hL s))
      _ ≤ t * (A * (B * (4 * e t)^(n+2))) := by
        gcongr
        exact (htube s).trans (mul_le_mul_of_nonneg_left hpow hB.le)
      _ = _ := by rw [mul_pow]; ring
  rw [pow_add (e t) n 2] at hscale
  have hunit : 1 ≤ A * B * 4^(n+2) * t * e t^n :=
    (mul_le_mul_iff_left₀ (sq_pos_of_pos (he t))).mp (by linarith only [hscale])
  apply (Real.rpow_inv_le_iff_of_pos (inv_nonneg.mpr hab.le) (he t).le (by exact_mod_cast hn)).mpr
  rw [Real.rpow_natCast, inv_eq_one_div]
  exact (div_le_iff₀ hab).mpr (by linarith only [hunit])

end GaussianMixtureEM
