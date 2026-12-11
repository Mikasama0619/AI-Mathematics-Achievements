import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

theorem Conjectures.Goldbach.SynthDaboussiCauchyBilinearCancellationBudget : (letI := Classical.propDecidable;
∀ (K : ℕ) (X δ S : ℝ), 1 ≤ K → 0 < X → 0 < δ → S ^ 2 ≤ (X ^ 2 / (K : ℝ) ^ 2) * ((K : ℝ) + (K : ℝ) * ((K : ℝ) - 1) * δ) → (S / X) ^ 2 ≤ 1 / (K : ℝ) + δ ∧ (1 / δ ≤ (K : ℝ) → |S| / X ≤ Real.sqrt (2 * δ))) := by
  intro K X δ S hK hX hδ hS
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hK_ne : (K : ℝ) ≠ 0 := ne_of_gt hK_pos
  have hX_ne : X ≠ 0 := ne_of_gt hX
  have h1 : (S / X) ^ 2 ≤ 1 / (K : ℝ) + δ := by
    have hdiv : S ^ 2 / X ^ 2 ≤ ((X ^ 2 / (K : ℝ) ^ 2) * ((K : ℝ) + (K : ℝ) * ((K : ℝ) - 1) * δ)) / X ^ 2 :=
      div_le_div_of_nonneg_right hS (by positivity)
    have hsimp1 : (S / X) ^ 2 = S ^ 2 / X ^ 2 := div_pow S X 2
    have hsimp2 : ((X ^ 2 / (K : ℝ) ^ 2) * ((K : ℝ) + (K : ℝ) * ((K : ℝ) - 1) * δ)) / X ^ 2 =
        1 / (K : ℝ) + δ - δ / (K : ℝ) := by
      field_simp
      ring
    have hpos : 0 ≤ δ / (K : ℝ) := by positivity
    linarith
  refine ⟨h1, ?_⟩
  intro hKδ
  have hinv : 1 / (K : ℝ) ≤ δ := by
    have hmul : 1 ≤ δ * (K : ℝ) := by
      have := (div_le_iff₀ hδ).mp hKδ
      linarith
    exact (div_le_iff₀ hK_pos).mpr (by linarith)
  have h2 : (|S| / X) ^ 2 ≤ 2 * δ := by
    have hsq_abs : (|S| / X) ^ 2 = (S / X) ^ 2 := by
      rw [div_pow, div_pow, sq_abs]
    linarith
  calc |S| / X
      = Real.sqrt ((|S| / X) ^ 2) := (Real.sqrt_sq (by positivity)).symm
    _ ≤ Real.sqrt (2 * δ) := Real.sqrt_le_sqrt h2
