import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.SynthB50RothL2ToStarDiscrepancyQuadratureBarrier : (letI := Classical.propDecidable;
∀ (N c_R L2_disc D_star V_g : ℝ),
  3 ≤ N → 0 < c_R → 0 ≤ L2_disc → 0 ≤ D_star → 0 < V_g →
  (c_R * Real.sqrt (Real.log N) ≤ L2_disc) →
  (L2_disc ≤ N * D_star) →
  (c_R * Real.sqrt (Real.log N) / N ≤ D_star) ∧
  (c_R * V_g * Real.sqrt (Real.log N) / N ≤ V_g * D_star)) := by
  intro N c_R L2_disc D_star V_g hN _ _ _ hVg hlow hup
  have hN_pos : (0 : ℝ) < N := by linarith
  have h1 : c_R * Real.sqrt (Real.log N) / N ≤ D_star := by
    rw [div_le_iff₀ hN_pos]
    linarith
  refine ⟨h1, ?_⟩
  have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hVg)
  have heq : V_g * (c_R * Real.sqrt (Real.log N) / N) =
      c_R * V_g * Real.sqrt (Real.log N) / N := by ring
  linarith
