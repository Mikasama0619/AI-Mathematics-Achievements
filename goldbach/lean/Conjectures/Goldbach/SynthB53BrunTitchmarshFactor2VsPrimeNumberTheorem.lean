import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.SynthB53BrunTitchmarshFactor2VsPrimeNumberTheorem : (letI := Classical.propDecidable;
∀ (x alpha phi_q : ℝ),
  1 < x → 0 < alpha → alpha < 1 → 0 < phi_q →
  let q : ℝ := x ^ alpha
  let BT : ℝ := 2 * x / (phi_q * Real.log (x / q))
  let M : ℝ := x / (phi_q * Real.log x)
  (BT / M = 2 / (1 - alpha)) ∧
  (2 < BT / M) ∧
  (alpha = 1 / 2 → BT / M = 4)) := by
  intro x alpha phi_q hx halpha_pos halpha_lt hphi q BT M
  have hx_pos : (0 : ℝ) < x := by linarith
  have hq_pos : (0 : ℝ) < q := Real.rpow_pos_of_pos hx_pos alpha
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx
  have h1ma_pos : 0 < 1 - alpha := by linarith
  have hlog_div : Real.log (x / q) = (1 - alpha) * Real.log x := by
    rw [Real.log_div (ne_of_gt hx_pos) (ne_of_gt hq_pos), Real.log_rpow hx_pos]
    ring
  have hratio : BT / M = 2 / (1 - alpha) := by
    change (2 * x / (phi_q * Real.log (x / q))) / (x / (phi_q * Real.log x)) = 2 / (1 - alpha)
    rw [hlog_div]
    have hx_ne : x ≠ 0 := ne_of_gt hx_pos
    have hphi_ne : phi_q ≠ 0 := ne_of_gt hphi
    have hlogx_ne : Real.log x ≠ 0 := ne_of_gt hlogx_pos
    have h1ma_ne : 1 - alpha ≠ 0 := ne_of_gt h1ma_pos
    field_simp
  refine ⟨hratio, ?_, ?_⟩
  · rw [hratio, lt_div_iff₀ h1ma_pos]
    linarith
  · intro ha
    rw [hratio, ha]
    norm_num
