import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

theorem Conjectures.Goldbach.SynthNaguraToRamanujanPrimeDyadicShellTransfer : (letI := Classical.propDecidable;
(((6 : ℝ) / 5) ^ 3 < 2 ∧ 2 < ((6 : ℝ) / 5) ^ 4) ∧ (∀ (pi_fn : ℝ → ℝ) (δ x₀ x : ℝ) (k : ℕ), 0 < δ → 0 < x₀ → 1 ≤ k → (1 + δ) ^ k ≤ 2 → 2 * x₀ ≤ x → Monotone pi_fn → (∀ y : ℝ, x₀ ≤ y → 1 ≤ pi_fn ((1 + δ) * y) - pi_fn y) → (k : ℝ) ≤ pi_fn x - pi_fn (x / 2))) := by
  letI := Classical.propDecidable
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  intro pi_fn δ x₀ x k hδ hx₀ hk hpow hx hmono hstep
  have hpow_ge1 : ∀ j : ℕ, (1 : ℝ) ≤ (1 + δ) ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      nlinarith
  have htel : ∀ j : ℕ, (j : ℝ) ≤ pi_fn ((x / 2) * (1 + δ) ^ j) - pi_fn (x / 2) := by
    intro j
    induction j with
    | zero => simp
    | succ n ih =>
      have hy : x₀ ≤ (x / 2) * (1 + δ) ^ n := by
        have h1 := hpow_ge1 n
        nlinarith
      have hst := hstep ((x / 2) * (1 + δ) ^ n) hy
      have hmul : (1 + δ) * ((x / 2) * (1 + δ) ^ n) = (x / 2) * (1 + δ) ^ (n + 1) := by
        rw [pow_succ]; ring
      rw [hmul] at hst
      push_cast
      linarith
  have htk := htel k
  have hle_x : (x / 2) * (1 + δ) ^ k ≤ x := by nlinarith
  have hpi_le : pi_fn ((x / 2) * (1 + δ) ^ k) ≤ pi_fn x := hmono hle_x
  linarith
