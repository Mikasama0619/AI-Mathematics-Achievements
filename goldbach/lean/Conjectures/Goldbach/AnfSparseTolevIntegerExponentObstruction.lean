import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.AnfSparseTolevIntegerExponentObstruction : (by
  classical
  exact
    ∀ d : ℕ, 1 ≤ d →
      ∀ η₀ : ℝ, ∃ η : ℝ, η₀ ≤ η ∧
        ∀ p₁ p₂ p₃ : ℕ, p₁.Prime → p₂.Prime → p₃.Prime →
          (1 : ℝ) / 2 ≤ |(p₁ : ℝ) ^ (d : ℝ) + (p₂ : ℝ) ^ (d : ℝ) + (p₃ : ℝ) ^ (d : ℝ) - η|) := by
  intro d _ η₀
  let k : ℤ := Int.ceil η₀
  refine ⟨(k : ℝ) + (1 : ℝ) / 2, ?_, ?_⟩
  · have hle : η₀ ≤ (k : ℝ) := Int.le_ceil η₀
    linarith
  · intro p₁ p₂ p₃ _ _ _
    rw [Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast]
    let m : ℤ := ((p₁ ^ d + p₂ ^ d + p₃ ^ d : ℕ) : ℤ)
    have hm : (p₁ : ℝ) ^ d + (p₂ : ℝ) ^ d + (p₃ : ℝ) ^ d = (m : ℝ) := by
      simp [m]
    rw [hm]
    rcases le_or_gt m k with hmk | hkm
    · have hle : (m : ℝ) ≤ (k : ℝ) := Int.cast_le.mpr hmk
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have hge : k + 1 ≤ m := hkm
      have hger : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hge
      rw [abs_of_nonneg (by linarith)]
      linarith
