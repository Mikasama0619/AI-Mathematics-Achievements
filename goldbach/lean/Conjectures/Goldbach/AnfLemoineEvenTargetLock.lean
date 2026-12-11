import Mathlib.Data.Nat.Prime.Basic

theorem Conjectures.Goldbach.AnfLemoineEvenTargetLock : (by
  classical
  exact
    ∀ n : ℕ, 1 ≤ n →
      ((∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * n = p + 2 * q) ↔ (n - 1).Prime)) := by
  intro n hn
  constructor
  · rintro ⟨p, q, hp, hq, heq⟩
    have h2dvd : 2 ∣ p := ⟨n - q, by omega⟩
    rcases (Nat.dvd_prime hp).mp h2dvd with h1 | h2
    · omega
    · have hq_eq : q = n - 1 := by omega
      rwa [← hq_eq]
  · intro hprime
    exact ⟨2, n - 1, Nat.prime_two, hprime, by omega⟩
