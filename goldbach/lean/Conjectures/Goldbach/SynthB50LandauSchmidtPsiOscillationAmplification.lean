import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.SynthB50LandauSchmidtPsiOscillationAmplification : (letI := Classical.propDecidable;
∀ (x psi_x beta eps c0 M : ℝ),
  1 ≤ x → (1 : ℝ) / 2 < beta → 0 < eps → eps < beta - (1 : ℝ) / 2 → 0 < c0 → 0 < M →
  (c0 * x ^ (beta - eps) ≤ |psi_x - x|) →
  (c0 * x ^ (beta - (1 : ℝ) / 2 - eps) ≤ |psi_x - x| / Real.sqrt x) ∧
  (((M / c0) ^ (1 / (beta - (1 : ℝ) / 2 - eps)) < x) → M * Real.sqrt x < |psi_x - x|)) := by
  intro x psi_x beta eps c0 M hx hbeta heps heps_lt hc0 hM hbound
  have hx_pos : (0 : ℝ) < x := by linarith
  have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hγ_pos : 0 < beta - (1 : ℝ) / 2 - eps := by linarith
  have hpart1 : c0 * x ^ (beta - (1 : ℝ) / 2 - eps) ≤ |psi_x - x| / Real.sqrt x := by
    rw [le_div_iff₀ hsq_pos, Real.sqrt_eq_rpow]
    have hmul : c0 * x ^ (beta - (1 : ℝ) / 2 - eps) * x ^ ((1 : ℝ) / 2) =
        c0 * x ^ (beta - eps) := by
      rw [mul_assoc, ← Real.rpow_add hx_pos]
      congr 2
      ring
    linarith
  refine ⟨hpart1, ?_⟩
  intro hlt
  have hpow := Real.rpow_lt_rpow (by positivity) hlt hγ_pos
  have hlhs : ((M / c0) ^ (1 / (beta - (1 : ℝ) / 2 - eps))) ^ (beta - (1 : ℝ) / 2 - eps) =
      M / c0 := by
    rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ M / c0),
      one_div_mul_cancel (ne_of_gt hγ_pos), Real.rpow_one]
  rw [hlhs] at hpow
  have hM_lt : M < c0 * x ^ (beta - (1 : ℝ) / 2 - eps) := by
    rw [div_lt_iff₀ hc0] at hpow
    linarith
  have hdiv_lt : M < |psi_x - x| / Real.sqrt x := lt_of_lt_of_le hM_lt hpart1
  exact (lt_div_iff₀ hsq_pos).mp hdiv_lt
