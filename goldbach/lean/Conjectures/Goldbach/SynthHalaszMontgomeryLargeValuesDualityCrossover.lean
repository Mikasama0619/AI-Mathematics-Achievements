import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

theorem Conjectures.Goldbach.SynthHalaszMontgomeryLargeValuesDualityCrossover : (letI := Classical.propDecidable;
∀ (N T G V R : ℝ), 0 < N → 0 < T → 0 < G → 0 < V → 0 ≤ R → R ≤ (N + R * Real.sqrt T) * G / V ^ 2 → 2 * G * Real.sqrt T ≤ V ^ 2 → R ≤ 2 * N * G / V ^ 2 ∧ (N < T → 2 * N * G / V ^ 2 < (N + T) * G / V ^ 2)) := by
  intro N T G V R hN hT hG hV hR hHM habs
  have hV2_pos : 0 < V ^ 2 := by positivity
  refine ⟨?_, ?_⟩
  · have hmul : R * V ^ 2 ≤ (N + R * Real.sqrt T) * G := (le_div_iff₀ hV2_pos).mp hHM
    have hhalf : R * (2 * G * Real.sqrt T) ≤ R * V ^ 2 := mul_le_mul_of_nonneg_left habs hR
    have hkey : R * V ^ 2 ≤ 2 * N * G := by linarith
    exact (le_div_iff₀ hV2_pos).mpr hkey
  · intro hNT
    have hnum : 2 * N * G < (N + T) * G := by nlinarith
    exact div_lt_div_of_pos_right hnum hV2_pos
