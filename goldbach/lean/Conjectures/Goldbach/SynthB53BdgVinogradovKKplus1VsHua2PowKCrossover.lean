import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.SynthB53BdgVinogradovKKplus1VsHua2PowKCrossover : (letI := Classical.propDecidable;
∀ (k : ℕ),
  (1 ≤ k → k ≤ 4 → 2 ^ k ≤ k * (k + 1)) ∧
  (5 * (5 + 1) < 2 ^ 5) ∧
  (5 ≤ k → k * (k + 1) < 2 ^ k)) := by
  intro k
  refine ⟨?_, by norm_num, ?_⟩
  · intro hk1 hk4
    interval_cases k <;> norm_num
  · intro hk5
    induction k, hk5 using Nat.le_induction with
    | base =>
      norm_num
    | succ n hn ih =>
      have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by
        rw [pow_succ]
        ring
      rw [hpow]
      nlinarith
