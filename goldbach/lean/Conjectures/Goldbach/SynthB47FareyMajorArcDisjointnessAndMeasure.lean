import Mathlib.Data.Nat.Totient
import Mathlib.Data.Finset.Interval
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

theorem Conjectures.Goldbach.SynthB47FareyMajorArcDisjointnessAndMeasure : (letI := Classical.propDecidable;
∀ (Q : ℕ) (delta : ℝ),
  1 ≤ Q → 0 < delta →
  (∀ (a1 a2 : ℤ) (q1 q2 : ℕ), 1 ≤ q1 → q1 ≤ Q → 1 ≤ q2 → q2 ≤ Q →
    ((a1 : ℝ) / (q1 : ℝ) ≠ (a2 : ℝ) / (q2 : ℝ)) →
    (1 : ℝ) / ((Q : ℝ) ^ 2) ≤ |(a1 : ℝ) / (q1 : ℝ) - (a2 : ℝ) / (q2 : ℝ)|) ∧
  (2 * delta * (Q : ℝ) ^ 2 < 1 →
    ∀ (a1 a2 : ℤ) (q1 q2 : ℕ) (alpha : ℝ), 1 ≤ q1 → q1 ≤ Q → 1 ≤ q2 → q2 ≤ Q →
      ((a1 : ℝ) / (q1 : ℝ) ≠ (a2 : ℝ) / (q2 : ℝ)) →
      ¬ (|alpha - (a1 : ℝ) / (q1 : ℝ)| < delta ∧ |alpha - (a2 : ℝ) / (q2 : ℝ)| < delta)) ∧
  (Finset.sum (Finset.Icc 1 Q) (fun q => (Nat.totient q : ℝ) * (2 * delta)) ≤ 2 * delta * (Q : ℝ) ^ 2)) := by
  intro Q delta hQ hdelta
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hsep : ∀ (a1 a2 : ℤ) (q1 q2 : ℕ), 1 ≤ q1 → q1 ≤ Q → 1 ≤ q2 → q2 ≤ Q →
      ((a1 : ℝ) / (q1 : ℝ) ≠ (a2 : ℝ) / (q2 : ℝ)) →
      (1 : ℝ) / ((Q : ℝ) ^ 2) ≤ |(a1 : ℝ) / (q1 : ℝ) - (a2 : ℝ) / (q2 : ℝ)| := by
    intro a1 a2 q1 q2 hq1 hq1Q hq2 hq2Q hne
    have hq1_pos : (0 : ℝ) < (q1 : ℝ) := by exact_mod_cast (by omega : 0 < q1)
    have hq2_pos : (0 : ℝ) < (q2 : ℝ) := by exact_mod_cast (by omega : 0 < q2)
    have hq1_le : (q1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hq1Q
    have hq2_le : (q2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hq2Q
    have hdiff_eq : (a1 : ℝ) / (q1 : ℝ) - (a2 : ℝ) / (q2 : ℝ) =
        (((a1 * (q2 : ℤ) - a2 * (q1 : ℤ) : ℤ) : ℝ)) / ((q1 : ℝ) * (q2 : ℝ)) := by
      push_cast
      field_simp
    have hnum_ne : a1 * (q2 : ℤ) - a2 * (q1 : ℤ) ≠ 0 := by
      intro h0
      apply hne
      have h0R : (((a1 * (q2 : ℤ) - a2 * (q1 : ℤ) : ℤ) : ℝ)) = 0 := by exact_mod_cast h0
      rw [h0R, zero_div] at hdiff_eq
      linarith
    have hnum_ge1 : (1 : ℝ) ≤ |(((a1 * (q2 : ℤ) - a2 * (q1 : ℤ) : ℤ) : ℝ))| := by
      have hi : (1 : ℤ) ≤ |a1 * (q2 : ℤ) - a2 * (q1 : ℤ)| := Int.one_le_abs hnum_ne
      exact_mod_cast hi
    rw [hdiff_eq, abs_div, abs_of_pos (mul_pos hq1_pos hq2_pos)]
    have hden_le : (q1 : ℝ) * (q2 : ℝ) ≤ (Q : ℝ) ^ 2 := by nlinarith
    calc (1 : ℝ) / ((Q : ℝ) ^ 2)
        ≤ (1 : ℝ) / ((q1 : ℝ) * (q2 : ℝ)) := div_le_div_of_nonneg_left (by norm_num) (mul_pos hq1_pos hq2_pos) hden_le
      _ ≤ |(((a1 * (q2 : ℤ) - a2 * (q1 : ℤ) : ℤ) : ℝ))| / ((q1 : ℝ) * (q2 : ℝ)) :=
          div_le_div_of_nonneg_right hnum_ge1 (le_of_lt (mul_pos hq1_pos hq2_pos))
  refine ⟨hsep, ?_, ?_⟩
  · intro hsmall a1 a2 q1 q2 alpha hq1 hq1Q hq2 hq2Q hne ⟨h1, h2⟩
    have hdist := hsep a1 a2 q1 q2 hq1 hq1Q hq2 hq2Q hne
    have htri : |(a1 : ℝ) / (q1 : ℝ) - (a2 : ℝ) / (q2 : ℝ)| ≤
        |alpha - (a1 : ℝ) / (q1 : ℝ)| + |alpha - (a2 : ℝ) / (q2 : ℝ)| := by
      have heq : (a1 : ℝ) / (q1 : ℝ) - (a2 : ℝ) / (q2 : ℝ) =
          -(alpha - (a1 : ℝ) / (q1 : ℝ)) + (alpha - (a2 : ℝ) / (q2 : ℝ)) := by ring
      rw [heq]
      calc |-(alpha - (a1 : ℝ) / (q1 : ℝ)) + (alpha - (a2 : ℝ) / (q2 : ℝ))|
          ≤ |-(alpha - (a1 : ℝ) / (q1 : ℝ))| + |alpha - (a2 : ℝ) / (q2 : ℝ)| := abs_add_le _ _
        _ = |alpha - (a1 : ℝ) / (q1 : ℝ)| + |alpha - (a2 : ℝ) / (q2 : ℝ)| := by rw [abs_neg]
    have h2d : (1 : ℝ) / ((Q : ℝ) ^ 2) < 2 * delta := by
      linarith
    have hQ2_pos : 0 < (Q : ℝ) ^ 2 := by positivity
    have : 1 < 2 * delta * (Q : ℝ) ^ 2 := (div_lt_iff₀ hQ2_pos).mp h2d
    linarith
  · calc Finset.sum (Finset.Icc 1 Q) (fun q => (Nat.totient q : ℝ) * (2 * delta))
        ≤ Finset.sum (Finset.Icc 1 Q) (fun _ => (Q : ℝ) * (2 * delta)) := by
          refine Finset.sum_le_sum fun q hq => ?_
          have hqQ : q ≤ Q := (Finset.mem_Icc.mp hq).2
          have htot : Nat.totient q ≤ Q := le_trans (Nat.totient_le q) hqQ
          have htotR : (Nat.totient q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast htot
          exact mul_le_mul_of_nonneg_right htotR (by linarith)
      _ = ((Finset.Icc 1 Q).card : ℝ) * ((Q : ℝ) * (2 * delta)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = 2 * delta * (Q : ℝ) ^ 2 := by
          have hcard : (Finset.Icc 1 Q).card = Q := by simp
          rw [hcard]
          ring
