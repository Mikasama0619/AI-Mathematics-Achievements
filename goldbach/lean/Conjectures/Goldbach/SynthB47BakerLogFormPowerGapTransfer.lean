import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

theorem Conjectures.Goldbach.SynthB47BakerLogFormPowerGapTransfer : (letI := Classical.propDecidable;
∀ (a b p q : ℕ) (C_B : ℝ),
  2 ≤ a → 2 ≤ b → 1 ≤ p → 1 ≤ q → 1 ≤ C_B →
  (((q : ℝ) + 2) ^ (-C_B) ≤ |(q : ℝ) * Real.log (a : ℝ) - (p : ℝ) * Real.log (b : ℝ)|) →
  ((1 : ℝ) / ((q : ℝ) * ((q : ℝ) + 2) ^ C_B * Real.log (b : ℝ)) ≤ |Real.log (a : ℝ) / Real.log (b : ℝ) - (p : ℝ) / (q : ℝ)|) ∧
  (min (((a : ℝ) ^ q)) (((b : ℝ) ^ p)) / ((q : ℝ) + 2) ^ C_B ≤ |((a : ℝ) ^ q) - ((b : ℝ) ^ p)|)) := by
  intro a b p q C_B ha hb hp hq hCB hbaker
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hb_gt1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos hb_gt1
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq2_pos : (0 : ℝ) < (q : ℝ) + 2 := by linarith
  have hpow_neg : ((q : ℝ) + 2) ^ (-C_B) = 1 / ((q : ℝ) + 2) ^ C_B := by
    rw [Real.rpow_neg (le_of_lt hq2_pos), one_div]
  rw [hpow_neg] at hbaker
  have hpow_pos : 0 < ((q : ℝ) + 2) ^ C_B := Real.rpow_pos_of_pos hq2_pos C_B
  refine ⟨?_, ?_⟩
  · have heq : Real.log (a : ℝ) / Real.log (b : ℝ) - (p : ℝ) / (q : ℝ) =
        ((q : ℝ) * Real.log (a : ℝ) - (p : ℝ) * Real.log (b : ℝ)) / ((q : ℝ) * Real.log (b : ℝ)) := by
      field_simp
    rw [heq, abs_div, abs_of_pos (mul_pos hq_pos hlogb_pos)]
    have h1 := div_le_div_of_nonneg_right hbaker (le_of_lt (mul_pos hq_pos hlogb_pos))
    have h2 : 1 / ((q : ℝ) + 2) ^ C_B / ((q : ℝ) * Real.log (b : ℝ)) =
        (1 : ℝ) / ((q : ℝ) * ((q : ℝ) + 2) ^ C_B * Real.log (b : ℝ)) := by
      field_simp
    rw [h2] at h1
    exact h1
  · let x : ℝ := (a : ℝ) ^ q
    let y : ℝ := (b : ℝ) ^ p
    have hx_pos : 0 < x := by positivity
    have hy_pos : 0 < y := by positivity
    have hlog_xy : (q : ℝ) * Real.log (a : ℝ) - (p : ℝ) * Real.log (b : ℝ) =
        Real.log x - Real.log y := by
      simp only [x, y, Real.log_pow]
    have hgap : min x y * |Real.log x - Real.log y| ≤ |x - y| := by
      by_cases hxy : y ≤ x
      · have hlog_ge : 0 ≤ Real.log x - Real.log y := by
          have := Real.log_le_log hy_pos hxy
          linarith
        have hxy_ge : 0 ≤ x - y := by linarith
        rw [min_eq_right hxy, abs_of_nonneg hlog_ge, abs_of_nonneg hxy_ge,
          ← Real.log_div (ne_of_gt hx_pos) (ne_of_gt hy_pos)]
        have hle := Real.log_le_sub_one_of_pos (div_pos hx_pos hy_pos)
        have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hy_pos)
        have hrhs : y * (x / y - 1) = x - y := by field_simp
        rw [hrhs] at hmul
        exact hmul
      · have hle_xy : x ≤ y := le_of_not_ge hxy
        have hlog_le : Real.log x - Real.log y ≤ 0 := by
          have := Real.log_le_log hx_pos hle_xy
          linarith
        have hxy_le : x - y ≤ 0 := by linarith
        rw [min_eq_left hle_xy, abs_of_nonpos hlog_le, abs_of_nonpos hxy_le]
        have hneg : -(Real.log x - Real.log y) = Real.log (y / x) := by
          rw [Real.log_div (ne_of_gt hy_pos) (ne_of_gt hx_pos)]
          ring
        rw [hneg]
        have hle := Real.log_le_sub_one_of_pos (div_pos hy_pos hx_pos)
        have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hx_pos)
        have hrhs : x * (y / x - 1) = -(x - y) := by field_simp; ring
        rw [hrhs] at hmul
        exact hmul
    rw [hlog_xy] at hbaker
    have hmin_nn : 0 ≤ min x y := le_min (le_of_lt hx_pos) (le_of_lt hy_pos)
    have h1 : min x y * (1 / ((q : ℝ) + 2) ^ C_B) ≤ min x y * |Real.log x - Real.log y| :=
      mul_le_mul_of_nonneg_left hbaker hmin_nn
    have h2 : min x y / ((q : ℝ) + 2) ^ C_B = min x y * (1 / ((q : ℝ) + 2) ^ C_B) := by ring
    change min x y / ((q : ℝ) + 2) ^ C_B ≤ |x - y|
    linarith
