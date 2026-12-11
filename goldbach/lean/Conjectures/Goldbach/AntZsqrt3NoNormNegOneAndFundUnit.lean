import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.AntZsqrt3NoNormNegOneAndFundUnit : (by
  classical
  exact (∀ z : Zsqrtd 3, z.norm ≠ -1) ∧
    IsUnit (⟨2, 1⟩ : Zsqrtd 3) ∧
    (⟨2, 1⟩ : Zsqrtd 3).norm = 1 ∧
    0 < (⟨2, 1⟩ : Zsqrtd 3).re) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z h
    have hn : z.norm = z.re * z.re - 3 * (z.im * z.im) := by
      simp [Zsqrtd.norm_def]
      ring
    set q := z.re / 3
    set r := z.re - 3 * q
    have hr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    have hre : z.re = 3 * q + r := by omega
    rw [hre] at hn
    rcases hr with hr | hr | hr
    · rw [hr] at hn
      have hmod : -1 = 3 * (3 * q * q - z.im * z.im) := by linarith
      omega
    · rw [hr] at hn
      have hmod : -1 = 3 * (3 * q * q + 2 * q - z.im * z.im) + 1 := by linarith
      omega
    · rw [hr] at hn
      have hmod : -1 = 3 * (3 * q * q + 4 * q + 1 - z.im * z.im) + 1 := by linarith
      omega
  · exact isUnit_iff_exists_inv.mpr ⟨⟨2, -1⟩, by ext <;> decide⟩
  · simp [Zsqrtd.norm_def]
  · decide
