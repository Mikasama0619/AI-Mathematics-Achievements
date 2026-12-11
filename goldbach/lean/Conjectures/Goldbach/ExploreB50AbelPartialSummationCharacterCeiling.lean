import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.ExploreB50AbelPartialSummationCharacterCeiling : (letI := Classical.propDecidable;
∀ (N : ℕ) (S w : ℕ → ℝ) (B : ℝ),
  1 ≤ N → 0 ≤ B → S 0 = 0 →
  (∀ n ∈ Finset.Icc 1 N, |S n| ≤ B) →
  (0 ≤ w N) →
  (∀ n ∈ Finset.Icc 1 (N - 1), w (n + 1) ≤ w n) →
  |Finset.sum (Finset.Icc 1 N) (fun n => w n * (S n - S (n - 1)))| ≤ B * w 1) := by
  intro N S w B hN hB hS0 hSB hwN hwdec
  have habel : ∀ M : ℕ, 1 ≤ M →
      Finset.sum (Finset.Icc 1 M) (fun n => w n * (S n - S (n - 1))) =
      w M * S M + Finset.sum (Finset.Icc 1 (M - 1)) (fun n => (w n - w (n + 1)) * S n) := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base =>
      simp [hS0]
    | succ k hk ih =>
      rw [Finset.sum_Icc_succ_top (Nat.le_succ_of_le hk), ih, Nat.add_sub_cancel]
      have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
      have hrhs :
          Finset.sum (Finset.Icc 1 k) (fun n => (w n - w (n + 1)) * S n) =
          Finset.sum (Finset.Icc 1 (k - 1)) (fun n => (w n - w (n + 1)) * S n) +
          (w k - w (k + 1)) * S k := by
        conv_lhs => rw [hk1]
        rw [Finset.sum_Icc_succ_top (by rw [← hk1]; exact hk), ← hk1]
      rw [hrhs]
      ring
  have htele : ∀ M : ℕ, 1 ≤ M →
      w M + Finset.sum (Finset.Icc 1 (M - 1)) (fun n => w n - w (n + 1)) = w 1 := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base =>
      simp
    | succ k hk ih =>
      rw [Nat.add_sub_cancel]
      have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
      have hrhs :
          Finset.sum (Finset.Icc 1 k) (fun n => w n - w (n + 1)) =
          Finset.sum (Finset.Icc 1 (k - 1)) (fun n => w n - w (n + 1)) +
          (w k - w (k + 1)) := by
        conv_lhs => rw [hk1]
        rw [Finset.sum_Icc_succ_top (by rw [← hk1]; exact hk), ← hk1]
      rw [hrhs]
      linarith
  rw [habel N hN]
  have hSN : |S N| ≤ B := hSB N (Finset.mem_Icc.mpr ⟨hN, le_rfl⟩)
  have htermN : |w N * S N| ≤ w N * B := by
    rw [abs_mul, abs_of_nonneg hwN]
    exact mul_le_mul_of_nonneg_left hSN hwN
  have hsum_le :
      |Finset.sum (Finset.Icc 1 (N - 1)) (fun n => (w n - w (n + 1)) * S n)| ≤
      Finset.sum (Finset.Icc 1 (N - 1)) (fun n => (w n - w (n + 1)) * B) := by
    calc |Finset.sum (Finset.Icc 1 (N - 1)) (fun n => (w n - w (n + 1)) * S n)|
        ≤ Finset.sum (Finset.Icc 1 (N - 1)) (fun n => |(w n - w (n + 1)) * S n|) :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ Finset.sum (Finset.Icc 1 (N - 1)) (fun n => (w n - w (n + 1)) * B) := by
          refine Finset.sum_le_sum ?_
          intro n hn
          have hdiff : 0 ≤ w n - w (n + 1) := sub_nonneg.mpr (hwdec n hn)
          have hnN : n ∈ Finset.Icc 1 N := by
            rw [Finset.mem_Icc] at hn ⊢
            exact ⟨hn.1, le_trans hn.2 (Nat.sub_le N 1)⟩
          rw [abs_mul, abs_of_nonneg hdiff]
          exact mul_le_mul_of_nonneg_left (hSB n hnN) hdiff
  have hfactor :
      w N * B + Finset.sum (Finset.Icc 1 (N - 1)) (fun n => (w n - w (n + 1)) * B) =
      B * (w N + Finset.sum (Finset.Icc 1 (N - 1)) (fun n => w n - w (n + 1))) := by
    rw [← Finset.sum_mul]
    ring
  calc |w N * S N + Finset.sum (Finset.Icc 1 (N - 1)) (fun n => (w n - w (n + 1)) * S n)|
      ≤ |w N * S N| + |Finset.sum (Finset.Icc 1 (N - 1)) (fun n => (w n - w (n + 1)) * S n)| :=
        abs_add_le _ _
    _ ≤ w N * B + Finset.sum (Finset.Icc 1 (N - 1)) (fun n => (w n - w (n + 1)) * B) :=
        add_le_add htermN hsum_le
    _ = B * (w N + Finset.sum (Finset.Icc 1 (N - 1)) (fun n => w n - w (n + 1))) := hfactor
    _ = B * w 1 := by rw [htele N hN]
