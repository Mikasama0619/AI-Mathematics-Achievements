import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.SynthBurgessVsPolyaVinogradovShortSumCrossover : (letI := Classical.propDecidable;
∀ (r : ℕ) (α : ℝ), 2 ≤ r → let B := α * (1 - 1 / (r : ℝ)) + ((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2); (B < α ↔ 1 / 4 + 1 / (4 * (r : ℝ)) < α) ∧ (B < 1 / 2 ↔ α < 1 / 2 + 1 / (4 * (r : ℝ))) ∧ (1 / 2 + 1 / (4 * (r : ℝ))) - (1 / 4 + 1 / (4 * (r : ℝ))) = 1 / 4) := by
  intro r α hr
  dsimp only
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hrpos : (0 : ℝ) < (r : ℝ) := by linarith
  have hrne : (r : ℝ) ≠ 0 := ne_of_gt hrpos
  have h1 : α - (α * (1 - 1 / (r : ℝ)) + ((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2)) =
      (1 / (r : ℝ)) * (α - (1 / 4 + 1 / (4 * (r : ℝ)))) := by
    field_simp
    ring
  have h2 : 1 / 2 - (α * (1 - 1 / (r : ℝ)) + ((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2)) =
      (((r : ℝ) - 1) / (r : ℝ)) * (1 / 2 + 1 / (4 * (r : ℝ)) - α) := by
    field_simp
    ring
  have hpos1 : (0 : ℝ) < 1 / (r : ℝ) := div_pos zero_lt_one hrpos
  have hpos2 : (0 : ℝ) < ((r : ℝ) - 1) / (r : ℝ) := div_pos (by linarith) hrpos
  refine ⟨?_, ?_, by ring⟩
  · constructor
    · intro h
      have hsub : 0 < (1 / (r : ℝ)) * (α - (1 / 4 + 1 / (4 * (r : ℝ)))) := by linarith
      have hdiff : 0 < α - (1 / 4 + 1 / (4 * (r : ℝ))) := pos_of_mul_pos_right hsub (le_of_lt hpos1)
      linarith
    · intro h
      have hsub : 0 < (1 / (r : ℝ)) * (α - (1 / 4 + 1 / (4 * (r : ℝ)))) := mul_pos hpos1 (by linarith)
      linarith
  · constructor
    · intro h
      have hsub : 0 < (((r : ℝ) - 1) / (r : ℝ)) * (1 / 2 + 1 / (4 * (r : ℝ)) - α) := by linarith
      have hdiff : 0 < 1 / 2 + 1 / (4 * (r : ℝ)) - α := pos_of_mul_pos_right hsub (le_of_lt hpos2)
      linarith
    · intro h
      have hsub : 0 < (((r : ℝ) - 1) / (r : ℝ)) * (1 / 2 + 1 / (4 * (r : ℝ)) - α) := mul_pos hpos2 (by linarith)
      linarith
