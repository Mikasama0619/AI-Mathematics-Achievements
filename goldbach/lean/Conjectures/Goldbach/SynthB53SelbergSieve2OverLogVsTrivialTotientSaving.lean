import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.SynthB53SelbergSieve2OverLogVsTrivialTotientSaving : (letI := Classical.propDecidable;
∀ (x alpha phi_q c0 : ℝ),
  1 < x → 0 < alpha → alpha < 1 → 0 < c0 → c0 ≤ 1 →
  let q : ℝ := x ^ alpha
  c0 * q ≤ phi_q →
  let BT : ℝ := 2 * x / (phi_q * Real.log (x / q))
  let T : ℝ := x / q
  (BT < T ↔ 2 * q / phi_q < (1 - alpha) * Real.log x) ∧
  (2 / (c0 * (1 - alpha)) < Real.log x → BT / T < 1)) := by
  intro x alpha phi_q c0 hx halpha0 halpha1 hc0 hc01 q hphi BT T
  have hx_pos : (0 : ℝ) < x := by linarith
  have hq_pos : (0 : ℝ) < q := Real.rpow_pos_of_pos hx_pos alpha
  have hphi_pos : (0 : ℝ) < phi_q := by nlinarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx
  have h1ma_pos : 0 < 1 - alpha := by linarith
  have hlog_div : Real.log (x / q) = (1 - alpha) * Real.log x := by
    rw [Real.log_div (ne_of_gt hx_pos) (ne_of_gt hq_pos), Real.log_rpow hx_pos]
    ring
  have hiff : BT < T ↔ 2 * q / phi_q < (1 - alpha) * Real.log x := by
    change 2 * x / (phi_q * Real.log (x / q)) < x / q ↔ 2 * q / phi_q < (1 - alpha) * Real.log x
    rw [hlog_div, div_lt_div_iff₀ (by positivity) hq_pos, div_lt_iff₀ hphi_pos]
    constructor <;> intro h <;> nlinarith
  refine ⟨hiff, ?_⟩
  intro hlog_gt
  have hT_pos : 0 < T := div_pos hx_pos hq_pos
  rw [div_lt_one hT_pos, hiff, div_lt_iff₀ hphi_pos]
  have h2 : 2 < c0 * (1 - alpha) * Real.log x := by
    rw [div_lt_iff₀ (by positivity)] at hlog_gt
    linarith
  have h2q : 2 * q < c0 * q * ((1 - alpha) * Real.log x) := by nlinarith
  nlinarith
