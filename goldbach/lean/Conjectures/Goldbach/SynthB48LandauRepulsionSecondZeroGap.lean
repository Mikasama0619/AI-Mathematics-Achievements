import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

theorem Conjectures.Goldbach.SynthB48LandauRepulsionSecondZeroGap : (letI := Classical.propDecidable;
∀ (q1 q2 Q : ℕ) (beta1 beta2 c_L : ℝ),
  3 ≤ q1 → 3 ≤ q2 → q1 ≤ Q → q2 ≤ Q →
  (1 : ℝ) / 2 < beta1 → beta1 < 1 → (1 : ℝ) / 2 < beta2 → beta2 < 1 → 0 < c_L →
  (c_L / Real.log ((q1 : ℝ) * (q2 : ℝ)) ≤ max (1 - beta1) (1 - beta2)) →
  (1 - beta1 < c_L / (2 * Real.log ((q1 : ℝ) * (q2 : ℝ)))) →
  (c_L / Real.log ((q1 : ℝ) * (q2 : ℝ)) ≤ 1 - beta2) ∧
  (c_L / (2 * Real.log ((q1 : ℝ) * (q2 : ℝ))) < beta1 - beta2) ∧
  (c_L / (2 * Real.log (Q : ℝ)) ≤ 1 - beta2)) := by
  intro q1 q2 Q beta1 beta2 c_L hq1 hq2 hq1Q hq2Q hb1l hb1u hb2l hb2u hcL hmax hb1
  have hq1R : (3 : ℝ) ≤ (q1 : ℝ) := by exact_mod_cast hq1
  have hq2R : (3 : ℝ) ≤ (q2 : ℝ) := by exact_mod_cast hq2
  have hq1QR : (q1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hq1Q
  have hq2QR : (q2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hq2Q
  have hprod_gt1 : (1 : ℝ) < (q1 : ℝ) * (q2 : ℝ) := by nlinarith
  have hlog_pos : 0 < Real.log ((q1 : ℝ) * (q2 : ℝ)) := Real.log_pos hprod_gt1
  have hhalf_lt : c_L / (2 * Real.log ((q1 : ℝ) * (q2 : ℝ))) < c_L / Real.log ((q1 : ℝ) * (q2 : ℝ)) := by
    have h1 : Real.log ((q1 : ℝ) * (q2 : ℝ)) < 2 * Real.log ((q1 : ℝ) * (q2 : ℝ)) := by linarith
    exact div_lt_div_of_pos_left hcL hlog_pos h1
  have hb2 : c_L / Real.log ((q1 : ℝ) * (q2 : ℝ)) ≤ 1 - beta2 := by
    rcases le_max_iff.mp hmax with h1 | h2
    · linarith
    · exact h2
  have hgap : c_L / (2 * Real.log ((q1 : ℝ) * (q2 : ℝ))) < beta1 - beta2 := by
    have hsplit : c_L / Real.log ((q1 : ℝ) * (q2 : ℝ)) =
        c_L / (2 * Real.log ((q1 : ℝ) * (q2 : ℝ))) + c_L / (2 * Real.log ((q1 : ℝ) * (q2 : ℝ))) := by
      field_simp
      ring
    linarith
  have hQ_gt1 : (1 : ℝ) < (Q : ℝ) := by linarith
  have hlogQ_pos : 0 < Real.log (Q : ℝ) := Real.log_pos hQ_gt1
  have hlog_le : Real.log ((q1 : ℝ) * (q2 : ℝ)) ≤ 2 * Real.log (Q : ℝ) := by
    have hprod_le : (q1 : ℝ) * (q2 : ℝ) ≤ (Q : ℝ) ^ 2 := by nlinarith
    calc Real.log ((q1 : ℝ) * (q2 : ℝ))
        ≤ Real.log ((Q : ℝ) ^ 2) := Real.log_le_log (by linarith) hprod_le
      _ = 2 * Real.log (Q : ℝ) := by rw [Real.log_pow]; norm_num
  have hunif : c_L / (2 * Real.log (Q : ℝ)) ≤ 1 - beta2 := by
    have hdiv : c_L / (2 * Real.log (Q : ℝ)) ≤ c_L / Real.log ((q1 : ℝ) * (q2 : ℝ)) :=
      div_le_div_of_nonneg_left (le_of_lt hcL) hlog_pos hlog_le
    exact le_trans hdiv hb2
  exact ⟨hb2, hgap, hunif⟩
