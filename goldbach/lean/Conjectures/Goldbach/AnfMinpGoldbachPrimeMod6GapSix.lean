import Mathlib.Data.Nat.Prime.Basic

theorem Conjectures.Goldbach.AnfMinpGoldbachPrimeMod6GapSix : (by
  classical
  exact
    ∀ n p p' : ℕ, 4 ≤ n → (2 * n) % 3 ≠ 0 →
      p.Prime → p'.Prime → (2 * n - p).Prime → (2 * n - p').Prime →
      3 < p → p < p' → p' < 2 * n - 3 →
        6 ∣ (p' - p) ∧ 6 ≤ p' - p) := by
  intro n p p' hn h2n3 hp hp' hqp hqp' h3p hpp' hp'lt
  have not_dvd_of_lt : ∀ r q : ℕ, 1 < r → r < q → q.Prime → ¬ (r ∣ q) := by
    intro r q hr1 hrq hq hdvd
    rcases (Nat.dvd_prime hq).mp hdvd with h1 | h2
    · omega
    · omega
  have odd_of_ndvd2 : ∀ x : ℕ, ¬ (2 ∣ x) → ∃ k : ℕ, x = 2 * k + 1 := by
    intro x hx
    refine ⟨x / 2, ?_⟩
    rw [Nat.dvd_iff_mod_eq_zero] at hx
    omega
  have mod3_cases : ∀ x : ℕ, ¬ (3 ∣ x) → ∃ k : ℕ, x = 3 * k + 1 ∨ x = 3 * k + 2 := by
    intro x hx
    refine ⟨x / 3, ?_⟩
    rw [Nat.dvd_iff_mod_eq_zero] at hx
    omega
  have h2n_ndvd : ¬ (3 ∣ 2 * n) := by
    rw [Nat.dvd_iff_mod_eq_zero]
    exact h2n3
  rcases odd_of_ndvd2 p (not_dvd_of_lt 2 p (by omega) (by omega) hp) with ⟨kp2, hkp2⟩
  rcases odd_of_ndvd2 p' (not_dvd_of_lt 2 p' (by omega) (by omega) hp') with ⟨kp'2, hkp'2⟩
  rcases mod3_cases (2 * n) h2n_ndvd with ⟨kn3, hkn3⟩
  rcases mod3_cases p (not_dvd_of_lt 3 p (by omega) (by omega) hp) with ⟨kp3, hkp3⟩
  rcases mod3_cases p' (not_dvd_of_lt 3 p' (by omega) (by omega) hp') with ⟨kp'3, hkp'3⟩
  rcases mod3_cases (2 * n - p) (not_dvd_of_lt 3 (2 * n - p) (by omega) (by omega) hqp) with ⟨kqp3, hkqp3⟩
  rcases mod3_cases (2 * n - p') (not_dvd_of_lt 3 (2 * n - p') (by omega) (by omega) hqp') with ⟨kqp'3, hkqp'3⟩
  have h6 : ∃ d : ℕ, p' - p = 6 * d ∧ 1 ≤ d := by
    refine ⟨(p' - p) / 6, ?_, ?_⟩
    · rcases hkn3 with h1 | h2 <;>
        rcases hkp3 with ha | hb <;>
        rcases hkp'3 with hc | hd <;>
        rcases hkqp3 with he | hf <;>
        rcases hkqp'3 with hg | hh <;>
        omega
    · rcases hkn3 with h1 | h2 <;>
        rcases hkp3 with ha | hb <;>
        rcases hkp'3 with hc | hd <;>
        rcases hkqp3 with he | hf <;>
        rcases hkqp'3 with hg | hh <;>
        omega
  rcases h6 with ⟨d, hd, hd1⟩
  exact ⟨⟨d, hd⟩, by omega⟩
