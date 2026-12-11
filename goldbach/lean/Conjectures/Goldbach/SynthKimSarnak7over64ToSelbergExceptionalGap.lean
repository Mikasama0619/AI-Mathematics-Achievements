import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

theorem Conjectures.Goldbach.SynthKimSarnak7over64ToSelbergExceptionalGap : (letI := Classical.propDecidable;
∀ (θ X σ : ℝ), 0 ≤ θ → θ ≤ (7 : ℝ) / 64 → 2 ≤ X → (7 : ℝ) / 32 < σ → ((975 : ℝ) / 4096 ≤ 1 / 4 - θ ^ 2 ∧ (9 : ℝ) / 40 < (975 : ℝ) / 4096) ∧ (X ^ (2 * θ - σ) ≤ X ^ ((7 : ℝ) / 32 - σ) ∧ X ^ ((7 : ℝ) / 32 - σ) < 1)) := by
  intro θ X σ hθ0 hθ hX hσ
  have hX1 : (1 : ℝ) < X := by linarith
  refine ⟨⟨?_, by norm_num⟩, ?_, ?_⟩
  · nlinarith
  · exact Real.rpow_le_rpow_of_exponent_le (le_of_lt hX1) (by linarith)
  · calc X ^ ((7 : ℝ) / 32 - σ)
        < X ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hX1 (by linarith)
      _ = 1 := Real.rpow_zero X
