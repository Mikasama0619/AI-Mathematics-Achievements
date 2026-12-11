import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.AnfHlpowerPrimePlusPrimeSqEvenSqLock : (by
  classical
  exact
    ∀ j : ℕ,
      ((30 * j + 18) ^ 2) % 6 = 0 ∧
      ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (30 * j + 18) ^ 2 = p + q ^ 2) := by
  intro j
  refine ⟨?_, ?_⟩
  · have h6 : (30 * j + 18) ^ 2 = 6 * (150 * j ^ 2 + 180 * j + 54) := by ring
    rw [h6]; omega
  · rintro ⟨p, q, hp, hq, heq⟩
    let K : ℕ := 30 * j + 18
    have hK_ge : 18 ≤ K := by omega
    have hq_lt : q < K := by
      by_contra hge
      have : K ≤ q := by omega
      have hsq : K ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left this 2
      have hp2 : 2 ≤ p := hp.two_le
      dsimp only [K] at hsq
      omega
    have hfac : p = (K - q) * (K + q) := by
      have h1 : (p : ℤ) = ((K : ℤ) - (q : ℤ)) * ((K : ℤ) + (q : ℤ)) := by
        have heqZ : ((K : ℤ)) ^ 2 = (p : ℤ) + (q : ℤ) ^ 2 := by exact_mod_cast heq
        linarith
      have h2 : (((K - q) * (K + q) : ℕ) : ℤ) = ((K : ℤ) - (q : ℤ)) * ((K : ℤ) + (q : ℤ)) := by
        push_cast [Nat.cast_sub (le_of_lt hq_lt)]
        rfl
      exact_mod_cast (h1.trans h2.symm)
    have hsum_gt1 : 1 < K + q := by omega
    have hdvd : K + q ∣ p := ⟨K - q, by rw [hfac, mul_comm]⟩
    rcases (Nat.dvd_prime hp).mp hdvd with h1 | h2
    · omega
    · have hsub1 : K - q = 1 := by
        have hp_pos : 0 < p := hp.pos
        nlinarith
      have hq_eq : q = K - 1 := by omega
      have hp_eq : p = 5 * (12 * j + 7) := by
        have h1 : p = 2 * K - 1 := by omega
        dsimp only [K] at h1
        omega
      have h5dvd : 5 ∣ p := ⟨12 * j + 7, hp_eq⟩
      rcases (Nat.dvd_prime hp).mp h5dvd with h51 | h5p
      · omega
      · omega
