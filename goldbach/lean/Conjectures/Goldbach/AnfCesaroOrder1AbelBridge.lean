import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.AnfCesaroOrder1AbelBridge : (by
  classical
  exact
    ∀ (f : ℕ → ℝ) (X : ℕ), 1 ≤ X →
      (Finset.Icc 1 X).sum (fun n => f n * ((X : ℝ) - (n : ℝ))) =
      (Finset.Icc 1 (X - 1)).sum (fun m => (Finset.Icc 1 m).sum f)) := by
  intro f X hX
  induction X, hX using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub]
    have h_lhs :
        (Finset.Icc 1 (k + 1)).sum (fun n => f n * (((k + 1 : ℕ) : ℝ) - (n : ℝ))) =
        (Finset.Icc 1 k).sum (fun n => f n * ((k : ℝ) - (n : ℝ))) +
        (Finset.Icc 1 k).sum f := by
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
      have htop : f (k + 1) * (((k + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ)) = 0 := by ring
      rw [htop, add_zero]
      have hcongr :
          (Finset.Icc 1 k).sum (fun n => f n * (((k + 1 : ℕ) : ℝ) - (n : ℝ))) =
          (Finset.Icc 1 k).sum (fun n => f n * ((k : ℝ) - (n : ℝ)) + f n) := by
        refine Finset.sum_congr rfl ?_
        intro n _
        push_cast
        ring
      rw [hcongr, Finset.sum_add_distrib]
    have h_rhs :
        (Finset.Icc 1 k).sum (fun m => (Finset.Icc 1 m).sum f) =
        (Finset.Icc 1 (k - 1)).sum (fun m => (Finset.Icc 1 m).sum f) +
        (Finset.Icc 1 k).sum f := by
      have hk1 : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk1]
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ (k - 1) + 1), ← hk1]
    rw [h_lhs, h_rhs, ih]
