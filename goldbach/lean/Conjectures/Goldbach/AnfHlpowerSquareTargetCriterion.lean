import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.AnfHlpowerSquareTargetCriterion : (by
  classical
  exact
    ∀ k : ℕ, 2 ≤ k →
      ((∃ p m : ℕ, p.Prime ∧ k ^ 2 = p + m ^ 2) ↔ (2 * k - 1).Prime)) := by
  intro k hk
  constructor
  · rintro ⟨p, m, hp, heq⟩
    have hm_lt : m < k := by
      by_contra hge
      have : k ≤ m := by omega
      have hsq : k ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left this 2
      have hp2 : 2 ≤ p := hp.two_le
      omega
    have hfac : p = (k - m) * (k + m) := by
      have h1 : (p : ℤ) = ((k : ℤ) - (m : ℤ)) * ((k : ℤ) + (m : ℤ)) := by
        have heqZ : ((k : ℤ)) ^ 2 = (p : ℤ) + (m : ℤ) ^ 2 := by exact_mod_cast heq
        linarith
      have h2 : (((k - m) * (k + m) : ℕ) : ℤ) = ((k : ℤ) - (m : ℤ)) * ((k : ℤ) + (m : ℤ)) := by
        push_cast [Nat.cast_sub (le_of_lt hm_lt)]
        rfl
      exact_mod_cast (h1.trans h2.symm)
    have hsum_gt1 : 1 < k + m := by omega
    have hdvd : k + m ∣ p := ⟨k - m, by rw [hfac, mul_comm]⟩
    rcases (Nat.dvd_prime hp).mp hdvd with h1 | h2
    · omega
    · have hsub1 : k - m = 1 := by
        have hp_pos : 0 < p := hp.pos
        nlinarith
      have hp_eq : p = 2 * k - 1 := by omega
      rwa [← hp_eq]
  · intro hprime
    refine ⟨2 * k - 1, k - 1, hprime, ?_⟩
    have h1 : ((k ^ 2 : ℕ) : ℤ) = (((2 * k - 1) + (k - 1) ^ 2 : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * k), Nat.cast_sub (by omega : 1 ≤ k)]
      ring
    exact_mod_cast h1
