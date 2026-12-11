import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat

private lemma anf_minp_first_jump_nineteen_aux :
    (∀ m ∈ Finset.Icc 2 48, ∃ p ∈ Finset.Icc 2 13, p.Prime ∧ (2 * m - p).Prime) ∧
    (∀ p ∈ Finset.Icc 2 18, p.Prime → ¬ (98 - p).Prime) ∧
    Nat.Prime 19 ∧ Nat.Prime 79 ∧ 98 = 19 + 79 := by
  decide

theorem Conjectures.Goldbach.AnfMinpFirstJumpNineteenBenchmark : (by
  classical
  exact
    (∀ m ∈ Finset.Icc 2 48, ∃ p ∈ Finset.Icc 2 13, p.Prime ∧ (2 * m - p).Prime) ∧
    (∀ p ∈ Finset.Icc 2 18, p.Prime → ¬ (98 - p).Prime) ∧
    Nat.Prime 19 ∧ Nat.Prime 79 ∧ 98 = 19 + 79) := by
  exact anf_minp_first_jump_nineteen_aux
