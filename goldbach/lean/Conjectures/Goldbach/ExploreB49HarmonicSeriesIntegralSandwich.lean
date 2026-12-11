import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.ExploreB49HarmonicSeriesIntegralSandwich : (letI := Classical.propDecidable;
∀ (H : ℕ), 1 ≤ H →
  Real.log ((H : ℝ) + 1) ≤ Finset.sum (Finset.Icc 1 H) (fun h => (1 : ℝ) / (h : ℝ)) ∧
  Finset.sum (Finset.Icc 1 H) (fun h => (1 : ℝ) / (h : ℝ)) ≤ 1 + Real.log (H : ℝ)) := by
  intro H hH
  induction H, hH using Nat.le_induction with
  | base =>
    simp only [Nat.cast_one, Finset.Icc_self, Finset.sum_singleton, div_one, Real.log_one, add_zero]
    constructor
    · have h2 : Real.log ((1 : ℝ) + 1) ≤ ((1 : ℝ) + 1) - 1 :=
        Real.log_le_sub_one_of_pos (by norm_num)
      linarith
    · exact le_rfl
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < (k : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
    have hkp1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    have hkp2_pos : (0 : ℝ) < (k : ℝ) + 2 := by linarith
    rw [Finset.sum_Icc_succ_top (Nat.le_succ_of_le hk)]
    push_cast
    constructor
    · have hstep : Real.log (((k : ℝ) + 1) + 1) - Real.log ((k : ℝ) + 1) ≤
          (1 : ℝ) / ((k : ℝ) + 1) := by
        rw [← Real.log_div (by linarith) (by linarith)]
        have hlog := Real.log_le_sub_one_of_pos (div_pos (by linarith : (0 : ℝ) < ((k : ℝ) + 1) + 1) hkp1_pos)
        have hident : (((k : ℝ) + 1) + 1) / ((k : ℝ) + 1) - 1 = (1 : ℝ) / ((k : ℝ) + 1) := by
          field_simp
          ring
        linarith
      linarith [ih.1]
    · have hstep : (1 : ℝ) / ((k : ℝ) + 1) ≤
          Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) := by
        have hlog := Real.log_le_sub_one_of_pos (div_pos hk_pos hkp1_pos)
        rw [Real.log_div (ne_of_gt hk_pos) (ne_of_gt hkp1_pos)] at hlog
        have hident : (k : ℝ) / ((k : ℝ) + 1) - 1 = -((1 : ℝ) / ((k : ℝ) + 1)) := by
          field_simp
          ring
        linarith
      linarith [ih.2]
