import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

theorem Conjectures.Goldbach.SynthB47SierpinskiGaussCircleAnnulusThreshold : (letI := Classical.propDecidable;
∀ (R2 : ℝ → ℝ) (C_S X H : ℝ),
  0 < C_S → 1 ≤ X → 0 < H → H ≤ X →
  (∀ x : ℝ, 1 ≤ x → |R2 x - Real.pi * x| ≤ C_S * x ^ ((1 : ℝ) / 3)) →
  (|(R2 (X + H) - R2 X) - Real.pi * H| ≤ 3 * C_S * X ^ ((1 : ℝ) / 3)) ∧
  ((3 * C_S / Real.pi) * X ^ ((1 : ℝ) / 3) < H → 0 < R2 (X + H) - R2 X)) := by
  intro R2 C_S X H hCS hX hH hHX hrem
  have h1 := hrem (X + H) (by linarith)
  have h2 := hrem X hX
  have hX_pos : 0 < X := by linarith
  have hpow_le : (X + H) ^ ((1 : ℝ) / 3) ≤ 2 * X ^ ((1 : ℝ) / 3) := by
    have h2X : X + H ≤ 2 * X := by linarith
    have hmono : (X + H) ^ ((1 : ℝ) / 3) ≤ (2 * X) ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow (by linarith) h2X (by norm_num)
    rw [Real.mul_rpow (by norm_num) (le_of_lt hX_pos)] at hmono
    have h2pow : (2 : ℝ) ^ ((1 : ℝ) / 3) ≤ (2 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    rw [Real.rpow_one] at h2pow
    have hXpow_nn : 0 ≤ X ^ ((1 : ℝ) / 3) := by positivity
    nlinarith
  have herr : |(R2 (X + H) - R2 X) - Real.pi * H| ≤ 3 * C_S * X ^ ((1 : ℝ) / 3) := by
    have heq : (R2 (X + H) - R2 X) - Real.pi * H =
        (R2 (X + H) - Real.pi * (X + H)) + (-(R2 X - Real.pi * X)) := by ring
    rw [heq]
    have htri : |(R2 (X + H) - Real.pi * (X + H)) + (-(R2 X - Real.pi * X))| ≤
        |R2 (X + H) - Real.pi * (X + H)| + |R2 X - Real.pi * X| := by
      calc |(R2 (X + H) - Real.pi * (X + H)) + (-(R2 X - Real.pi * X))|
          ≤ |R2 (X + H) - Real.pi * (X + H)| + |-(R2 X - Real.pi * X)| := abs_add_le _ _
        _ = |R2 (X + H) - Real.pi * (X + H)| + |R2 X - Real.pi * X| := by rw [abs_neg]
    nlinarith
  refine ⟨herr, ?_⟩
  intro hHbig
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpiH : 3 * C_S * X ^ ((1 : ℝ) / 3) < Real.pi * H := by
    have hmul := mul_lt_mul_of_pos_left hHbig hpi_pos
    have hlhs : Real.pi * ((3 * C_S / Real.pi) * X ^ ((1 : ℝ) / 3)) = 3 * C_S * X ^ ((1 : ℝ) / 3) := by
      field_simp
    linarith
  have habs := (abs_le.mp herr).1
  linarith
