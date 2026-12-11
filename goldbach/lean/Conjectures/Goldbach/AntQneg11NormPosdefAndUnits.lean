import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.AntQneg11NormPosdefAndUnits : (by
  classical
  exact (∀ x y : ℤ,
      4 * QuadraticAlgebra.norm (⟨x, y⟩ : QuadraticAlgebra ℤ (-3) 1) =
        (2 * x + y) ^ 2 + 11 * y ^ 2) ∧
    (∀ z : QuadraticAlgebra ℤ (-3) 1,
      IsUnit z ↔ (z = ⟨1, 0⟩ ∨ z = ⟨-1, 0⟩))) := by
  have hformula : ∀ z : QuadraticAlgebra ℤ (-3) 1,
      4 * QuadraticAlgebra.norm z = (2 * z.re + z.im) ^ 2 + 11 * z.im ^ 2 := by
    intro z
    simp [QuadraticAlgebra.norm]
    ring
  refine ⟨fun x y => hformula ⟨x, y⟩, ?_⟩
  intro z
  constructor
  · intro hu
    obtain ⟨u, rfl⟩ := hu
    have hmul : QuadraticAlgebra.norm (u : QuadraticAlgebra ℤ (-3) 1) *
        QuadraticAlgebra.norm ((u⁻¹ : (QuadraticAlgebra ℤ (-3) 1)ˣ) : QuadraticAlgebra ℤ (-3) 1) = 1 := by
      rw [← map_mul QuadraticAlgebra.norm]
      simp
    have h1 := hformula (u : QuadraticAlgebra ℤ (-3) 1)
    have h2 := hformula ((u⁻¹ : (QuadraticAlgebra ℤ (-3) 1)ˣ) : QuadraticAlgebra ℤ (-3) 1)
    have hnn1 : 0 ≤ QuadraticAlgebra.norm (u : QuadraticAlgebra ℤ (-3) 1) := by nlinarith
    have hnn2 : 0 ≤ QuadraticAlgebra.norm ((u⁻¹ : (QuadraticAlgebra ℤ (-3) 1)ˣ) : QuadraticAlgebra ℤ (-3) 1) := by nlinarith
    have hpos2 : 1 ≤ QuadraticAlgebra.norm ((u⁻¹ : (QuadraticAlgebra ℤ (-3) 1)ˣ) : QuadraticAlgebra ℤ (-3) 1) := by
      by_contra hlt
      have hzero : QuadraticAlgebra.norm ((u⁻¹ : (QuadraticAlgebra ℤ (-3) 1)ˣ) : QuadraticAlgebra ℤ (-3) 1) = 0 := by omega
      rw [hzero, mul_zero] at hmul
      omega
    have hn1 : QuadraticAlgebra.norm (u : QuadraticAlgebra ℤ (-3) 1) = 1 := by nlinarith
    have him0 : (u : QuadraticAlgebra ℤ (-3) 1).im = 0 := by
      by_contra hne
      have : (u : QuadraticAlgebra ℤ (-3) 1).im ≤ -1 ∨ 1 ≤ (u : QuadraticAlgebra ℤ (-3) 1).im := by omega
      rcases this with h | h <;> nlinarith
    have hre : (u : QuadraticAlgebra ℤ (-3) 1).re = 1 ∨ (u : QuadraticAlgebra ℤ (-3) 1).re = -1 := by
      have hcase : (u : QuadraticAlgebra ℤ (-3) 1).re ≤ -2 ∨ (u : QuadraticAlgebra ℤ (-3) 1).re = -1 ∨
          (u : QuadraticAlgebra ℤ (-3) 1).re = 0 ∨ (u : QuadraticAlgebra ℤ (-3) 1).re = 1 ∨
          2 ≤ (u : QuadraticAlgebra ℤ (-3) 1).re := by omega
      rcases hcase with h | h | h | h | h
      · nlinarith
      · right; exact h
      · nlinarith
      · left; exact h
      · nlinarith
    rcases hre with hre | hre
    · left; ext <;> simp [hre, him0]
    · right; ext <;> simp [hre, him0]
  · rintro (rfl | rfl)
    · exact isUnit_iff_exists_inv.mpr ⟨⟨1, 0⟩, by ext <;> decide⟩
    · exact isUnit_iff_exists_inv.mpr ⟨⟨-1, 0⟩, by ext <;> decide⟩
