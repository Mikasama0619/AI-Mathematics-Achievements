import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

theorem Conjectures.Goldbach.SynthLichtmanPascadiGlnDensityExceptionalBudget : (letI := Classical.propDecidable;
∀ (Q A X θ θ_max : ℝ), 1 ≤ Q → 0 < A → 0 < X → 0 ≤ θ → θ ≤ θ_max → Q ^ (A * (1 - 2 * θ)) * X ^ (2 * θ) = Q ^ A * (X / Q ^ A) ^ (2 * θ) ∧ (X ≤ Q ^ A → Q ^ (A * (1 - 2 * θ)) * X ^ (2 * θ) ≤ Q ^ A) ∧ (Q ^ A ≤ X → Q ^ (A * (1 - 2 * θ)) * X ^ (2 * θ) ≤ Q ^ (A * (1 - 2 * θ_max)) * X ^ (2 * θ_max))) := by
  intro Q A X θ θ_max hQ hA hX hθ hθmax
  have hQ_pos : 0 < Q := by linarith
  have hQA_pos : 0 < Q ^ A := Real.rpow_pos_of_pos hQ_pos A
  have hid : ∀ t : ℝ, Q ^ (A * (1 - 2 * t)) * X ^ (2 * t) = Q ^ A * (X / Q ^ A) ^ (2 * t) := by
    intro t
    have h1 : A * (1 - 2 * t) = A - A * (2 * t) := by ring
    rw [h1, Real.rpow_sub hQ_pos, Real.rpow_mul (le_of_lt hQ_pos),
      Real.div_rpow (le_of_lt hX) (le_of_lt hQA_pos)]
    ring
  refine ⟨hid θ, ?_, ?_⟩
  · intro hle
    rw [hid θ]
    have hdiv_le : X / Q ^ A ≤ 1 := (div_le_one hQA_pos).mpr hle
    have hdiv_nn : 0 ≤ X / Q ^ A := by positivity
    have hpow_le : (X / Q ^ A) ^ (2 * θ) ≤ 1 := Real.rpow_le_one hdiv_nn hdiv_le (by linarith)
    nlinarith
  · intro hge
    rw [hid θ, hid θ_max]
    have hdiv_ge : 1 ≤ X / Q ^ A := (one_le_div hQA_pos).mpr hge
    have hpow_le : (X / Q ^ A) ^ (2 * θ) ≤ (X / Q ^ A) ^ (2 * θ_max) :=
      Real.rpow_le_rpow_of_exponent_le hdiv_ge (by linarith)
    exact mul_le_mul_of_nonneg_left hpow_le (le_of_lt hQA_pos)
