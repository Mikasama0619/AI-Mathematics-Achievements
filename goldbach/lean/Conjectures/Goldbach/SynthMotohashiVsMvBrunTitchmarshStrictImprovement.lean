import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

theorem Conjectures.Goldbach.SynthMotohashiVsMvBrunTitchmarshStrictImprovement : (letI := Classical.propDecidable;
∀ θ : ℝ, 0 < θ → θ < 1 → 2 / (1 - θ) - 16 / (8 - 3 * θ) = 10 * θ / ((1 - θ) * (8 - 3 * θ)) ∧ 16 / (8 - 3 * θ) < 2 / (1 - θ) ∧ (16 / (8 - 3 * θ)) / (2 / (1 - θ)) = 1 - 5 * θ / (8 - 3 * θ)) := by
  intro θ h0 h1
  have h1m : 0 < 1 - θ := by linarith
  have h8m : 0 < 8 - 3 * θ := by linarith
  have h1ne : 1 - θ ≠ 0 := ne_of_gt h1m
  have h8ne : 8 - 3 * θ ≠ 0 := ne_of_gt h8m
  have h8ne' : 8 - θ * 3 ≠ 0 := by linarith
  have hdiff : 2 / (1 - θ) - 16 / (8 - 3 * θ) = 10 * θ / ((1 - θ) * (8 - 3 * θ)) := by
    rw [div_sub_div _ _ h1ne h8ne]
    ring
  have hpos : 0 < 10 * θ / ((1 - θ) * (8 - 3 * θ)) := by positivity
  refine ⟨hdiff, by linarith, ?_⟩
  field_simp [h1ne, h8ne, h8ne']
  ring
