import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.SynthSumProductExponentHierarchyElekesSolymosiRudnev : (letI := Classical.propDecidable;
∀ M : ℝ, 2 ≤ M → M ^ ((5 : ℝ) / 4) < M ^ ((4 : ℝ) / 3) ∧ M ^ ((4 : ℝ) / 3) < M ^ ((1558 : ℝ) / 1167) ∧ M ^ ((1558 : ℝ) / 1167) < M ^ (2 : ℝ) ∧ ((4 : ℝ) / 3 - 5 / 4 = 1 / 12 ∧ (1558 : ℝ) / 1167 - 4 / 3 = 2 / 1167 ∧ (2 : ℝ) - 1558 / 1167 = 776 / 1167)) := by
  intro M hM
  have h1 : (1 : ℝ) < M := by linarith
  refine ⟨Real.rpow_lt_rpow_of_exponent_lt h1 (by norm_num),
    Real.rpow_lt_rpow_of_exponent_lt h1 (by norm_num),
    Real.rpow_lt_rpow_of_exponent_lt h1 (by norm_num), ?_⟩
  norm_num
