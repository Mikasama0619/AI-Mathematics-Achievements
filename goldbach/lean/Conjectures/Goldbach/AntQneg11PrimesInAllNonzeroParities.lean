import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.AntQneg11PrimesInAllNonzeroParities : (by
  classical
  exact Prime (⟨1, 4⟩ : QuadraticAlgebra ℤ (-3) 1) ∧
    Prime (⟨2, 3⟩ : QuadraticAlgebra ℤ (-3) 1) ∧
    Prime (⟨1, 1⟩ : QuadraticAlgebra ℤ (-3) 1)) := by
  have hformula : ∀ z : QuadraticAlgebra ℤ (-3) 1,
      4 * QuadraticAlgebra.norm z = (2 * z.re + z.im) ^ 2 + 11 * z.im ^ 2 := by
    intro z; simp [QuadraticAlgebra.norm]; ring
  have hnn : ∀ z : QuadraticAlgebra ℤ (-3) 1, 0 ≤ QuadraticAlgebra.norm z :=
    fun z => by have := hformula z; nlinarith
  have hunit_norm : ∀ z : QuadraticAlgebra ℤ (-3) 1, IsUnit z → QuadraticAlgebra.norm z = 1 := by
    intro z hu
    obtain ⟨u, rfl⟩ := hu
    have hmul : QuadraticAlgebra.norm (u : QuadraticAlgebra ℤ (-3) 1) *
        QuadraticAlgebra.norm ((u⁻¹ : (QuadraticAlgebra ℤ (-3) 1)ˣ) : QuadraticAlgebra ℤ (-3) 1) = 1 := by
      rw [← map_mul QuadraticAlgebra.norm]; simp
    have h1 := hnn (u : QuadraticAlgebra ℤ (-3) 1)
    have h2 := hnn ((u⁻¹ : (QuadraticAlgebra ℤ (-3) 1)ˣ) : QuadraticAlgebra ℤ (-3) 1)
    have hp2 : 1 ≤ QuadraticAlgebra.norm ((u⁻¹ : (QuadraticAlgebra ℤ (-3) 1)ˣ) : QuadraticAlgebra ℤ (-3) 1) := by
      by_contra hlt
      have hz : QuadraticAlgebra.norm ((u⁻¹ : (QuadraticAlgebra ℤ (-3) 1)ˣ) : QuadraticAlgebra ℤ (-3) 1) = 0 := by omega
      rw [hz, mul_zero] at hmul; omega
    nlinarith
  have hdvd_prime : ∀ (p : ℕ), p.Prime → ∀ x y : ℤ,
      (p : ℤ) ∣ x * y → (p : ℤ) ∣ x ∨ (p : ℤ) ∣ y := by
    intro p hp x y hxy
    have hnat : p ∣ x.natAbs * y.natAbs := by
      rw [← Int.natAbs_mul]
      exact Int.natCast_dvd.mp hxy
    rcases hp.dvd_mul.mp hnat with hx | hy
    · left; exact Int.natCast_dvd.mpr hx
    · right; exact Int.natCast_dvd.mpr hy
  refine ⟨?_, ?_, ?_⟩
  · have hne : (⟨1, 4⟩ : QuadraticAlgebra ℤ (-3) 1) ≠ 0 := by intro h; cases h
    have hnu : ¬ IsUnit (⟨1, 4⟩ : QuadraticAlgebra ℤ (-3) 1) := by
      intro hu; have := hunit_norm _ hu; simp [QuadraticAlgebra.norm] at this
    refine ⟨hne, hnu, ?_⟩
    intro a b hab
    rcases hab with ⟨c, hc⟩
    have hdvd_mul : ((53 : ℕ) : ℤ) ∣ (a.re + 13 * a.im) * (b.re + 13 * b.im) := by
      refine ⟨c.re + c.im + 3 * a.im * b.im, ?_⟩
      have hre := congrArg QuadraticAlgebra.re hc
      have him := congrArg QuadraticAlgebra.im hc
      simp at hre him
      change (a.re + 13 * a.im) * (b.re + 13 * b.im) = 53 * (c.re + c.im + 3 * a.im * b.im)
      calc
        (a.re + 13 * a.im) * (b.re + 13 * b.im) =
            (a.re * b.re + -(3 * a.im * b.im)) + 13 * (a.re * b.im + a.im * b.re + a.im * b.im) +
              159 * a.im * b.im := by ring
        _ = (c.re + -(12 * c.im)) + 13 * (c.im + 4 * c.re + 4 * c.im) + 159 * a.im * b.im := by
          rw [hre, him]
        _ = 53 * (c.re + c.im + 3 * a.im * b.im) := by ring
    rcases hdvd_prime 53 (by decide) _ _ hdvd_mul with ⟨m, hm⟩ | ⟨m, hm⟩
    · left; change a.re + 13 * a.im = 53 * m at hm
      refine ⟨⟨5 * m - a.im, a.im - 4 * m⟩, ?_⟩; ext <;> simp <;> linarith
    · right; change b.re + 13 * b.im = 53 * m at hm
      refine ⟨⟨5 * m - b.im, b.im - 4 * m⟩, ?_⟩; ext <;> simp <;> linarith
  · have hne : (⟨2, 3⟩ : QuadraticAlgebra ℤ (-3) 1) ≠ 0 := by intro h; cases h
    have hnu : ¬ IsUnit (⟨2, 3⟩ : QuadraticAlgebra ℤ (-3) 1) := by
      intro hu; have := hunit_norm _ hu; simp [QuadraticAlgebra.norm] at this
    refine ⟨hne, hnu, ?_⟩
    intro a b hab
    rcases hab with ⟨c, hc⟩
    have hdvd_mul : ((37 : ℕ) : ℤ) ∣ (a.re + 24 * a.im) * (b.re + 24 * b.im) := by
      refine ⟨2 * c.re + 3 * c.im + 15 * a.im * b.im, ?_⟩
      have hre := congrArg QuadraticAlgebra.re hc
      have him := congrArg QuadraticAlgebra.im hc
      simp at hre him
      change (a.re + 24 * a.im) * (b.re + 24 * b.im) = 37 * (2 * c.re + 3 * c.im + 15 * a.im * b.im)
      calc
        (a.re + 24 * a.im) * (b.re + 24 * b.im) =
            (a.re * b.re + -(3 * a.im * b.im)) + 24 * (a.re * b.im + a.im * b.re + a.im * b.im) +
              555 * a.im * b.im := by ring
        _ = (2 * c.re + -(9 * c.im)) + 24 * (2 * c.im + 3 * c.re + 3 * c.im) + 555 * a.im * b.im := by
          rw [hre, him]
        _ = 37 * (2 * c.re + 3 * c.im + 15 * a.im * b.im) := by ring
    rcases hdvd_prime 37 (by decide) _ _ hdvd_mul with ⟨m, hm⟩ | ⟨m, hm⟩
    · left; change a.re + 24 * a.im = 37 * m at hm
      refine ⟨⟨5 * m - 3 * a.im, 2 * a.im - 3 * m⟩, ?_⟩; ext <;> simp <;> linarith
    · right; change b.re + 24 * b.im = 37 * m at hm
      refine ⟨⟨5 * m - 3 * b.im, 2 * b.im - 3 * m⟩, ?_⟩; ext <;> simp <;> linarith
  · have hne : (⟨1, 1⟩ : QuadraticAlgebra ℤ (-3) 1) ≠ 0 := by intro h; cases h
    have hnu : ¬ IsUnit (⟨1, 1⟩ : QuadraticAlgebra ℤ (-3) 1) := by
      intro hu; have := hunit_norm _ hu; simp [QuadraticAlgebra.norm] at this
    refine ⟨hne, hnu, ?_⟩
    intro a b hab
    rcases hab with ⟨c, hc⟩
    have hdvd_mul : ((5 : ℕ) : ℤ) ∣ (a.re + 4 * a.im) * (b.re + 4 * b.im) := by
      refine ⟨c.re + c.im + 3 * a.im * b.im, ?_⟩
      have hre := congrArg QuadraticAlgebra.re hc
      have him := congrArg QuadraticAlgebra.im hc
      simp at hre him
      change (a.re + 4 * a.im) * (b.re + 4 * b.im) = 5 * (c.re + c.im + 3 * a.im * b.im)
      calc
        (a.re + 4 * a.im) * (b.re + 4 * b.im) =
            (a.re * b.re + -(3 * a.im * b.im)) + 4 * (a.re * b.im + a.im * b.re + a.im * b.im) +
              15 * a.im * b.im := by ring
        _ = (c.re + -(3 * c.im)) + 4 * (c.im + c.re + c.im) + 15 * a.im * b.im := by
          rw [hre, him]
        _ = 5 * (c.re + c.im + 3 * a.im * b.im) := by ring
    rcases hdvd_prime 5 (by decide) _ _ hdvd_mul with ⟨m, hm⟩ | ⟨m, hm⟩
    · left; change a.re + 4 * a.im = 5 * m at hm
      refine ⟨⟨2 * m - a.im, a.im - m⟩, ?_⟩; ext <;> simp <;> linarith
    · right; change b.re + 4 * b.im = 5 * m at hm
      refine ⟨⟨2 * m - b.im, b.im - m⟩, ?_⟩; ext <;> simp <;> linarith
