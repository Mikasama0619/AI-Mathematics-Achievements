import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.SynthB50TuranDegreeForcingAndMantelThreshold : (letI := Classical.propDecidable;
∀ (V : Finset ℕ) (deg : ℕ → ℝ) (r : ℕ) (e : ℝ),
  V.Nonempty → 2 ≤ r →
  (2 * e = Finset.sum V (fun v => deg v)) →
  ((1 : ℝ) / 2 - (1 - (1 : ℝ) / (r : ℝ)) / 2 = 1 / (2 * (r : ℝ))) ∧
  ((∀ v ∈ V, (1 - (1 : ℝ) / (r : ℝ)) * (V.card : ℝ) < deg v) →
    (1 - (1 : ℝ) / (r : ℝ)) * (V.card : ℝ) ^ 2 / 2 < e) ∧
  ((∀ v ∈ V, (V.card : ℝ) / 2 < deg v) → (V.card : ℝ) ^ 2 / 4 < e)) := by
  intro V deg r e hV hr he
  have hr_pos : (0 : ℝ) < (r : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hr)
  have hr_ne : (r : ℝ) ≠ 0 := ne_of_gt hr_pos
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    ring
  · intro hdeg
    have hlt := Finset.sum_lt_sum_of_nonempty hV hdeg
    rw [Finset.sum_const, nsmul_eq_mul, ← he] at hlt
    linarith
  · intro hdeg
    have hlt := Finset.sum_lt_sum_of_nonempty hV hdeg
    rw [Finset.sum_const, nsmul_eq_mul, ← he] at hlt
    linarith
