import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.ExploreB50WeylIndicatorBernoulliVarianceIdentity : (letI := Classical.propDecidable;
∀ (N : ℕ) (I : ℕ → ℝ) (alpha : ℝ),
  1 ≤ N → (∀ n ∈ Finset.Icc 1 N, I n = 0 ∨ I n = 1) →
  let K : ℝ := Finset.sum (Finset.Icc 1 N) (fun n => I n);
  let p : ℝ := K / (N : ℝ);
  ((1 : ℝ) / (N : ℝ) * Finset.sum (Finset.Icc 1 N) (fun n => (I n - alpha) ^ 2) =
    alpha * (1 - alpha) + (1 - 2 * alpha) * (p - alpha)) ∧
  ((1 : ℝ) / (N : ℝ) * Finset.sum (Finset.Icc 1 N) (fun n => (I n - p) ^ 2) = p * (1 - p)) ∧
  (p * (1 - p) ≤ (1 : ℝ) / 4)) := by
  intro N I alpha hN hI K p
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
  have hcard : (Finset.Icc 1 N).card = N := by
    rw [Nat.card_Icc]
    exact Nat.add_sub_cancel N 1
  have hsum_sq : ∀ c : ℝ,
      Finset.sum (Finset.Icc 1 N) (fun n => (I n - c) ^ 2) =
      K - 2 * c * K + (N : ℝ) * c ^ 2 := by
    intro c
    have hcongr :
        Finset.sum (Finset.Icc 1 N) (fun n => (I n - c) ^ 2) =
        Finset.sum (Finset.Icc 1 N) (fun n => (I n - 2 * c * I n) + c ^ 2) := by
      refine Finset.sum_congr rfl ?_
      intro n hn
      rcases hI n hn with h0 | h1
      · rw [h0]
        ring
      · rw [h1]
        ring
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, hcard, nsmul_eq_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [hsum_sq alpha]
    change (1 : ℝ) / (N : ℝ) * (K - 2 * alpha * K + (N : ℝ) * alpha ^ 2) =
      alpha * (1 - alpha) + (1 - 2 * alpha) * (K / (N : ℝ) - alpha)
    field_simp
    ring
  · rw [hsum_sq p]
    change (1 : ℝ) / (N : ℝ) * (K - 2 * (K / (N : ℝ)) * K + (N : ℝ) * (K / (N : ℝ)) ^ 2) =
      (K / (N : ℝ)) * (1 - K / (N : ℝ))
    field_simp
    ring
  · nlinarith [sq_nonneg (p - (1 : ℝ) / 2)]
