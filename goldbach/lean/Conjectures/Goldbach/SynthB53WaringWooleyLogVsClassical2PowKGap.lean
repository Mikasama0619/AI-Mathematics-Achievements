import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.SynthB53WaringWooleyLogVsClassical2PowKGap : (letI := Classical.propDecidable;
∀ (k : ℕ), 5 ≤ k →
  (k : ℝ) * (Real.log (k : ℝ) + 2) < (k : ℝ) * ((k : ℝ) + 1) ∧
  (k : ℝ) * ((k : ℝ) + 1) < (2 : ℝ) ^ k ∧
  (2 : ℝ) ^ k < (2 : ℝ) ^ k + 1) := by
  intro k hk
  have hk5 : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have h1 : (k : ℝ) * (Real.log (k : ℝ) + 2) < (k : ℝ) * ((k : ℝ) + 1) := by
    have hlog_split : Real.log (k : ℝ) = Real.log ((k : ℝ) / 2) + Real.log 2 := by
      rw [← Real.log_mul (by linarith) (by norm_num)]
      congr 1
      ring
    have hlog_half : Real.log ((k : ℝ) / 2) ≤ (k : ℝ) / 2 - 1 :=
      Real.log_le_sub_one_of_pos (by linarith)
    have hlog_two : Real.log 2 ≤ 2 - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    have hlog_le : Real.log (k : ℝ) ≤ (k : ℝ) / 2 := by linarith
    nlinarith
  have h2 : (k : ℝ) * ((k : ℝ) + 1) < (2 : ℝ) ^ k := by
    clear hk5 hk_pos h1
    induction k, hk using Nat.le_induction with
    | base =>
      norm_num
    | succ n hn ih =>
      have hn5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      push_cast
      have hpow : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by
        rw [pow_succ]
        ring
      rw [hpow]
      nlinarith
  exact ⟨h1, h2, by linarith⟩
