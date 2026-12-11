import Mathlib.Data.Nat.Prime.Basic

theorem Conjectures.Goldbach.AnfLinearPPlus3qMod6Lock : (by
  classical
  exact
    ∀ k : ℕ, 1 ≤ k →
      ((∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * k = p + 3 * q) ↔ (2 * k - 1).Prime)) := by
  intro k hk
  constructor
  · rintro ⟨p, q, hp, hq, heq⟩
    have h3dvd : 3 ∣ p := ⟨2 * k - q, by omega⟩
    rcases (Nat.dvd_prime hp).mp h3dvd with h1 | h2
    · omega
    · have hq_eq : q = 2 * k - 1 := by omega
      rwa [← hq_eq]
  · intro hprime
    exact ⟨3, 2 * k - 1, Nat.prime_three, hprime, by omega⟩
