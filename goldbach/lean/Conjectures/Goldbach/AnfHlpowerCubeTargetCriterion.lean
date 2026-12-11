import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.AnfHlpowerCubeTargetCriterion : (by
  classical
  exact
    ∀ k : ℕ, 2 ≤ k →
      ((∃ p m : ℕ, p.Prime ∧ k ^ 3 = p + m ^ 3) ↔
        (3 * k ^ 2 - 3 * k + 1).Prime)) := by
  intro k hk
  constructor
  · rintro ⟨p, m, hp, heq⟩
    have hm_lt : m < k := by
      by_contra hge
      have : k ≤ m := by omega
      have hcube : k ^ 3 ≤ m ^ 3 := Nat.pow_le_pow_left this 3
      have hp2 : 2 ≤ p := hp.two_le
      omega
    have hfac : p = (k - m) * (k ^ 2 + k * m + m ^ 2) := by
      have h1 : (p : ℤ) = ((k : ℤ) - (m : ℤ)) * ((k : ℤ) ^ 2 + (k : ℤ) * (m : ℤ) + (m : ℤ) ^ 2) := by
        have heqZ : ((k : ℤ)) ^ 3 = (p : ℤ) + (m : ℤ) ^ 3 := by exact_mod_cast heq
        linarith
      have h2 : (((k - m) * (k ^ 2 + k * m + m ^ 2) : ℕ) : ℤ) =
          ((k : ℤ) - (m : ℤ)) * ((k : ℤ) ^ 2 + (k : ℤ) * (m : ℤ) + (m : ℤ) ^ 2) := by
        push_cast [Nat.cast_sub (le_of_lt hm_lt)]
        rfl
      exact_mod_cast (h1.trans h2.symm)
    have hq_gt1 : 1 < k ^ 2 + k * m + m ^ 2 := by nlinarith
    have hdvd : k ^ 2 + k * m + m ^ 2 ∣ p := ⟨k - m, by rw [hfac, mul_comm]⟩
    rcases (Nat.dvd_prime hp).mp hdvd with h1 | h2
    · omega
    · have hsub1 : k - m = 1 := by
        have hp_pos : 0 < p := hp.pos
        nlinarith
      have hm_eq : m = k - 1 := by omega
      have hp_eq : p = 3 * k ^ 2 - 3 * k + 1 := by
        have h3le : 3 * k ≤ 3 * k ^ 2 := by nlinarith
        have h1 : (p : ℤ) = 3 * (k : ℤ) ^ 2 - 3 * (k : ℤ) + 1 := by
          have heqZ : ((k : ℤ)) ^ 3 = (p : ℤ) + (m : ℤ) ^ 3 := by exact_mod_cast heq
          have hmZ : (m : ℤ) = (k : ℤ) - 1 := by
            rw [hm_eq]; push_cast [Nat.cast_sub (by omega : 1 ≤ k)]; rfl
          rw [hmZ] at heqZ
          linarith
        have h2 : ((3 * k ^ 2 - 3 * k + 1 : ℕ) : ℤ) = 3 * (k : ℤ) ^ 2 - 3 * (k : ℤ) + 1 := by
          push_cast [Nat.cast_sub h3le]
          rfl
        exact_mod_cast (h1.trans h2.symm)
      rwa [← hp_eq]
  · intro hprime
    refine ⟨3 * k ^ 2 - 3 * k + 1, k - 1, hprime, ?_⟩
    have h3le : 3 * k ≤ 3 * k ^ 2 := by nlinarith
    have h1 : ((k ^ 3 : ℕ) : ℤ) = (((3 * k ^ 2 - 3 * k + 1) + (k - 1) ^ 3 : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub h3le, Nat.cast_sub (by omega : 1 ≤ k)]
      ring
    exact_mod_cast h1
