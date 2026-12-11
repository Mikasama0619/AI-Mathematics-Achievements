import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.AnfSparseMissingDigit1CarryObstruction : (by
  classical
  let omitsDigit1 : ℕ → Prop := fun m =>
    ∀ j : ℕ, 10 ^ j ≤ m → (m / (10 ^ j)) % 10 ≠ 1
  exact
    ∀ k : ℕ, 1 ≤ k →
      ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
        omitsDigit1 p ∧ omitsDigit1 q ∧ 2 * (10 ^ k) = p + q) := by
  intro omitsDigit1 k hk
  rintro ⟨p, q, hp, hq, hop, hoq, heq⟩
  have hpow_ge : 10 ≤ 10 ^ k := by
    calc 10 = 10 ^ 1 := by norm_num
      _ ≤ 10 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hpow_not_prime : ¬ (10 ^ k).Prime := by
    intro hprime
    have h2dvd : 2 ∣ 10 ^ k := by
      have h10 : 10 ∣ 10 ^ k := dvd_pow_self 10 (by omega)
      exact dvd_trans (by norm_num : 2 ∣ 10) h10
    rcases (Nat.dvd_prime hprime).mp h2dvd with h1 | h2
    · omega
    · omega
  have hp_ne : p ≠ 10 ^ k := by
    intro h
    rw [h] at hp
    exact hpow_not_prime hp
  have hq_pos : 0 < q := hq.pos
  have hp_pos : 0 < p := hp.pos
  rcases lt_or_gt_of_ne hp_ne with hlt | hgt
  · have hq_gt : 10 ^ k ≤ q := by omega
    have hq_lt : q < 2 * 10 ^ k := by omega
    have hdiv : q / 10 ^ k = 1 :=
      Nat.div_eq_of_lt_le (by omega) (by omega)
    have hbad := hoq k hq_gt
    rw [hdiv] at hbad
    exact hbad rfl
  · have hp_ge : 10 ^ k ≤ p := le_of_lt hgt
    have hp_lt : p < 2 * 10 ^ k := by omega
    have hdiv : p / 10 ^ k = 1 :=
      Nat.div_eq_of_lt_le (by omega) (by omega)
    have hbad := hop k hp_ge
    rw [hdiv] at hbad
    exact hbad rfl
