import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

theorem Conjectures.Goldbach.SynthB50Schmidt1dVsRoth2dDiscrepancyCrossover : (letI := Classical.propDecidable;
∀ (N c_S c_R : ℝ),
  3 ≤ N → 0 < c_S → 0 < c_R →
  ((Real.log N / N) / (Real.sqrt (Real.log N) / N) = Real.sqrt (Real.log N)) ∧
  (1 < Real.sqrt (Real.log N)) ∧
  ((Real.exp ((c_R / c_S) ^ 2) < N) → c_R * Real.sqrt (Real.log N) / N < c_S * Real.log N / N)) := by
  intro N c_S c_R hN hcS hcR
  have hN_pos : (0 : ℝ) < N := by linarith
  have he_lt_N : Real.exp 1 < N := lt_of_lt_of_le (by linarith [Real.exp_one_lt_d9]) hN
  have h1_lt_log : (1 : ℝ) < Real.log N := by
    have h := Real.log_lt_log (Real.exp_pos 1) he_lt_N
    rwa [Real.log_exp] at h
  have hlog_pos : 0 < Real.log N := by linarith
  have hsq_pos : 0 < Real.sqrt (Real.log N) := Real.sqrt_pos.mpr hlog_pos
  refine ⟨?_, ?_, ?_⟩
  · have hN_ne : N ≠ 0 := ne_of_gt hN_pos
    have hsq_ne : Real.sqrt (Real.log N) ≠ 0 := ne_of_gt hsq_pos
    field_simp
    exact (Real.sq_sqrt (le_of_lt hlog_pos)).symm
  · calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (Real.log N) := Real.sqrt_lt_sqrt zero_le_one h1_lt_log
  · intro hexp
    have hsq_lt : (c_R / c_S) ^ 2 < Real.log N := by
      have h := Real.log_lt_log (Real.exp_pos _) hexp
      rwa [Real.log_exp] at h
    have hdiv_lt : c_R / c_S < Real.sqrt (Real.log N) := by
      have h := Real.sqrt_lt_sqrt (sq_nonneg (c_R / c_S)) hsq_lt
      rwa [Real.sqrt_sq (by positivity)] at h
    have hmul_lt : c_R < c_S * Real.sqrt (Real.log N) := by
      rw [div_lt_iff₀ hcS] at hdiv_lt
      linarith
    have hstep := mul_lt_mul_of_pos_right hmul_lt (div_pos hsq_pos hN_pos)
    have hlhs : c_R * (Real.sqrt (Real.log N) / N) = c_R * Real.sqrt (Real.log N) / N := by
      ring
    have hrhs : c_S * Real.sqrt (Real.log N) * (Real.sqrt (Real.log N) / N) =
        c_S * Real.log N / N := by
      have hsq : Real.sqrt (Real.log N) * Real.sqrt (Real.log N) = Real.log N :=
        Real.mul_self_sqrt (le_of_lt hlog_pos)
      calc c_S * Real.sqrt (Real.log N) * (Real.sqrt (Real.log N) / N)
          = c_S * (Real.sqrt (Real.log N) * Real.sqrt (Real.log N)) / N := by ring
        _ = c_S * Real.log N / N := by rw [hsq]
    linarith
