import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.ExplorePageSiegelZeroRepulsionExclusionInterval : (letI := Classical.propDecidable;
∀ (x Q c A β : ℝ), Real.exp 1 < x → 1 < Q → 0 < c → 0 < A → β ≤ 1 - c / Real.log Q → x ^ β ≤ x * Real.exp (-c * Real.log x / Real.log Q) ∧ ((A / c) * Real.log Q * Real.log (Real.log x) ≤ Real.log x → x ^ β ≤ x / (Real.log x) ^ A)) := by
  intro x Q c A β hx hQ hc hA hβ
  have hxpos : 0 < x := lt_trans (Real.exp_pos 1) hx
  have hlogx1 : 1 < Real.log x := by
    have h := Real.log_lt_log (Real.exp_pos 1) hx
    rwa [Real.log_exp] at h
  have hlogxpos : 0 < Real.log x := by linarith
  have hlogQpos : 0 < Real.log Q := Real.log_pos hQ
  have h1 : x ^ β ≤ x * Real.exp (-c * Real.log x / Real.log Q) := by
    rw [Real.rpow_def_of_pos hxpos]
    have hexp_le : Real.log x * β ≤ Real.log x + (-c * Real.log x / Real.log Q) := by
      have hm := mul_le_mul_of_nonneg_left hβ (le_of_lt hlogxpos)
      have heq : Real.log x * (1 - c / Real.log Q) = Real.log x + (-c * Real.log x / Real.log Q) := by
        field_simp
        ring
      linarith
    calc
      Real.exp (Real.log x * β) ≤ Real.exp (Real.log x + (-c * Real.log x / Real.log Q)) :=
        Real.exp_le_exp.mpr hexp_le
      _ = Real.exp (Real.log x) * Real.exp (-c * Real.log x / Real.log Q) := Real.exp_add _ _
      _ = x * Real.exp (-c * Real.log x / Real.log Q) := by rw [Real.exp_log hxpos]
  refine ⟨h1, ?_⟩
  intro hthresh
  have hmul : A * Real.log (Real.log x) ≤ c * Real.log x / Real.log Q := by
    have hstep1 : A * Real.log Q * Real.log (Real.log x) ≤ c * Real.log x := by
      have hm := mul_le_mul_of_nonneg_left hthresh (le_of_lt hc)
      have heq : c * ((A / c) * Real.log Q * Real.log (Real.log x)) = A * Real.log Q * Real.log (Real.log x) := by
        field_simp
      linarith
    rw [le_div_iff₀ hlogQpos]
    linarith
  have hexp2 : Real.exp (-c * Real.log x / Real.log Q) ≤ ((Real.log x) ^ A)⁻¹ := by
    rw [Real.rpow_def_of_pos hlogxpos, ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    have heq : -c * Real.log x / Real.log Q = -(c * Real.log x / Real.log Q) := by ring
    linarith
  calc
    x ^ β ≤ x * Real.exp (-c * Real.log x / Real.log Q) := h1
    _ ≤ x * ((Real.log x) ^ A)⁻¹ := mul_le_mul_of_nonneg_left hexp2 (le_of_lt hxpos)
    _ = x / (Real.log x) ^ A := by rw [div_eq_mul_inv]
