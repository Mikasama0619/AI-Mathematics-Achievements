import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.AnfHlpowerPrimePlusPrimeSqMod3Collapse : (by
  classical
  exact
    ∀ k : ℕ, 1 ≤ k →
      ((∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * k + 4 = p + q ^ 2) ↔
        ((6 * k - 5).Prime ∨ ∃ q : ℕ, q.Prime ∧ 6 * k + 1 = q ^ 2))) := by
  intro k hk
  constructor
  · rintro ⟨p, q, hp, hq, heq⟩
    by_cases hq3 : q = 3
    · left
      have hp_eq : p = 6 * k - 5 := by
        subst hq3
        omega
      rwa [← hp_eq]
    · right
      have hndvd : ¬ (3 ∣ q) := by
        intro hdvd
        rcases (Nat.dvd_prime hq).mp hdvd with h1 | h2
        · omega
        · exact hq3 h2.symm
      rw [Nat.dvd_iff_mod_eq_zero] at hndvd
      set t := q / 3 with ht_def
      have hq_decomp : q = 3 * t + Nat.mod q 3 := (Nat.div_add_mod q 3).symm
      have hq_mod : Nat.mod q 3 = 1 ∨ Nat.mod q 3 = 2 := by
        change Nat.mod q 3 ≠ 0 at hndvd
        have hlt : Nat.mod q 3 < 3 := Nat.mod_lt q (by omega)
        omega
      have h3p : 3 ∣ p := by
        rw [Nat.dvd_iff_mod_eq_zero]
        rcases hq_mod with hm1 | hm2
        · have hsq : q ^ 2 = 3 * (3 * t ^ 2 + 2 * t) + 1 := by
            have hq1 : q = 3 * t + 1 := by omega
            rw [hq1]
            ring
          omega
        · have hsq : q ^ 2 = 3 * (3 * t ^ 2 + 4 * t + 1) + 1 := by
            have hq2 : q = 3 * t + 2 := by omega
            rw [hq2]
            ring
          omega
      rcases (Nat.dvd_prime hp).mp h3p with h1 | h2
      · omega
      · refine ⟨q, hq, ?_⟩
        omega
  · rintro (hprime | ⟨q, hq, hqeq⟩)
    · exact ⟨6 * k - 5, 3, hprime, Nat.prime_three, by omega⟩
    · exact ⟨3, q, Nat.prime_three, hq, by omega⟩
