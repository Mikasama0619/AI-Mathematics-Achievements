import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.AntOkUnitScalingBinaryPrimeSum : (by
  classical
  exact ∀ (K : Type) [Field K] [NumberField K]
    (u z : NumberField.RingOfIntegers K),
    IsUnit u →
    ((∃ p q : NumberField.RingOfIntegers K, Prime p ∧ Prime q ∧ p + q = z) ↔
     (∃ p q : NumberField.RingOfIntegers K, Prime p ∧ Prime q ∧ p + q = u * z))) := by
  intro K _ _ u z hu
  obtain ⟨u', rfl⟩ := hu
  have hmul_prime : ∀ (v : (NumberField.RingOfIntegers K)ˣ) (p : NumberField.RingOfIntegers K),
      Prime p → Prime ((v : NumberField.RingOfIntegers K) * p) := by
    intro v p hp
    have hassoc : Associated p ((v : NumberField.RingOfIntegers K) * p) := ⟨v, by ring⟩
    exact hassoc.prime hp
  constructor
  · rintro ⟨p, q, hp, hq, hpq⟩
    refine ⟨(u' : NumberField.RingOfIntegers K) * p, (u' : NumberField.RingOfIntegers K) * q,
      hmul_prime u' p hp, hmul_prime u' q hq, ?_⟩
    rw [← mul_add, hpq]
  · rintro ⟨p, q, hp, hq, hpq⟩
    refine ⟨((u'⁻¹ : (NumberField.RingOfIntegers K)ˣ) : NumberField.RingOfIntegers K) * p,
      ((u'⁻¹ : (NumberField.RingOfIntegers K)ˣ) : NumberField.RingOfIntegers K) * q,
      hmul_prime u'⁻¹ p hp, hmul_prime u'⁻¹ q hq, ?_⟩
    rw [← mul_add, hpq, ← mul_assoc]
    simp
