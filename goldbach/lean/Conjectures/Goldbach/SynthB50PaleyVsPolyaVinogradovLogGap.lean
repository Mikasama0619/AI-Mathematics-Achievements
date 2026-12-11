import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

theorem Conjectures.Goldbach.SynthB50PaleyVsPolyaVinogradovLogGap : (letI := Classical.propDecidable;
∀ (q c_P C_PV C_GRH M : ℝ),
  Real.exp (Real.exp 1) ≤ q → 0 < c_P → c_P ≤ C_PV → c_P ≤ C_GRH →
  (c_P * Real.sqrt q * Real.log (Real.log q) < C_PV * Real.sqrt q * Real.log q) ∧
  ((C_PV * Real.sqrt q * Real.log q) / (c_P * Real.sqrt q * Real.log (Real.log q)) =
    (C_PV / c_P) * (Real.log q / Real.log (Real.log q))) ∧
  ((c_P * Real.sqrt q * Real.log (Real.log q) ≤ M ∧ M ≤ C_GRH * Real.sqrt q * Real.log (Real.log q)) →
    M / (c_P * Real.sqrt q * Real.log (Real.log q)) ≤ C_GRH / c_P)) := by
  intro q c_P C_PV C_GRH M hq hcP hPV hGRH
  have hq_pos : 0 < q := lt_of_lt_of_le (Real.exp_pos _) hq
  have hsq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
  have he1_le_logq : Real.exp 1 ≤ Real.log q := by
    have h := Real.log_le_log (Real.exp_pos _) hq
    rwa [Real.log_exp] at h
  have hlogq_pos : 0 < Real.log q := lt_of_lt_of_le (Real.exp_pos 1) he1_le_logq
  have h1_le_ll : (1 : ℝ) ≤ Real.log (Real.log q) := by
    have h := Real.log_le_log (Real.exp_pos 1) he1_le_logq
    rwa [Real.log_exp] at h
  have hll_pos : 0 < Real.log (Real.log q) := by linarith
  have hll_lt : Real.log (Real.log q) < Real.log q := by
    have h := Real.log_le_sub_one_of_pos hlogq_pos
    linarith
  have hCPV_pos : 0 < C_PV := by linarith
  refine ⟨?_, ?_, ?_⟩
  · calc c_P * Real.sqrt q * Real.log (Real.log q)
        ≤ C_PV * Real.sqrt q * Real.log (Real.log q) := by
          gcongr
      _ < C_PV * Real.sqrt q * Real.log q := by
          exact mul_lt_mul_of_pos_left hll_lt (by positivity)
  · have hsq_ne : Real.sqrt q ≠ 0 := ne_of_gt hsq_pos
    have hcP_ne : c_P ≠ 0 := ne_of_gt hcP
    have hll_ne : Real.log (Real.log q) ≠ 0 := ne_of_gt hll_pos
    field_simp
  · rintro ⟨_, hM_le⟩
    rw [div_le_div_iff₀ (by positivity) hcP]
    have hmul : M * c_P ≤ (C_GRH * Real.sqrt q * Real.log (Real.log q)) * c_P :=
      mul_le_mul_of_nonneg_right hM_le (le_of_lt hcP)
    linarith
