import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.SynthB51SatoTateCatalanMomentRecurrenceAndRatio : (letI := Classical.propDecidable;
∀ (k : ℕ),
  let m : ℕ → ℝ := fun n => ((Nat.choose (2 * n) n : ℝ) / (((n + 1 : ℕ) : ℝ) * (4 : ℝ) ^ n))
  let u : ℕ → ℝ := fun n => (1 : ℝ) / ((2 * n + 1 : ℕ) : ℝ)
  m (k + 1) = (((2 * k + 1 : ℕ) : ℝ) / (2 * ((k + 2 : ℕ) : ℝ))) * m k ∧
  0 < m (k + 1) ∧ m (k + 1) < m k ∧
  (1 ≤ k → m k < u k)) := by
  intro k m u
  have hrec_nat : ∀ n : ℕ,
      (n + 1) * Nat.choose (2 * (n + 1)) (n + 1) = 2 * (2 * n + 1) * Nat.choose (2 * n) n := by
    intro n
    have h1 : Nat.choose (2 * (n + 1)) (n + 1) * (n + 1).factorial * (n + 1).factorial =
        (2 * (n + 1)).factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial (show n + 1 ≤ 2 * (n + 1) by linarith)
      have hsub : 2 * (n + 1) - (n + 1) = n + 1 := by
        rw [Nat.two_mul, Nat.add_sub_cancel]
      rwa [hsub] at h
    have h2 : Nat.choose (2 * n) n * n.factorial * n.factorial = (2 * n).factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by linarith)
      have hsub : 2 * n - n = n := by
        rw [Nat.two_mul, Nat.add_sub_cancel]
      rwa [hsub] at h
    have hfac2 : (2 * (n + 1)).factorial = 2 * (n + 1) * (2 * n + 1) * (2 * n).factorial := by
      have heq : 2 * (n + 1) = (2 * n + 1) + 1 := by ring
      rw [heq, Nat.factorial_succ, Nat.factorial_succ]
      ring
    have hfac1 : (n + 1).factorial = (n + 1) * n.factorial := Nat.factorial_succ n
    have hpos : 0 < (n + 1) * n.factorial * n.factorial := by positivity
    have hmul :
        ((n + 1) * Nat.choose (2 * (n + 1)) (n + 1)) * ((n + 1) * n.factorial * n.factorial) =
        (2 * (2 * n + 1) * Nat.choose (2 * n) n) * ((n + 1) * n.factorial * n.factorial) := by
      calc ((n + 1) * Nat.choose (2 * (n + 1)) (n + 1)) * ((n + 1) * n.factorial * n.factorial)
          = Nat.choose (2 * (n + 1)) (n + 1) * ((n + 1) * n.factorial) * ((n + 1) * n.factorial) := by
            ring
        _ = Nat.choose (2 * (n + 1)) (n + 1) * (n + 1).factorial * (n + 1).factorial := by
            rw [← hfac1]
        _ = (2 * (n + 1)).factorial := h1
        _ = 2 * (n + 1) * (2 * n + 1) * (2 * n).factorial := hfac2
        _ = 2 * (n + 1) * (2 * n + 1) * (Nat.choose (2 * n) n * n.factorial * n.factorial) := by
            rw [← h2]
        _ = (2 * (2 * n + 1) * Nat.choose (2 * n) n) * ((n + 1) * n.factorial * n.factorial) := by
            ring
    exact Nat.eq_of_mul_eq_mul_right hpos hmul
  have hrec : ∀ n : ℕ, m (n + 1) = (((2 * n + 1 : ℕ) : ℝ) / (2 * ((n + 2 : ℕ) : ℝ))) * m n := by
    intro n
    have hnatR : (((n + 1 : ℕ) : ℝ)) * (Nat.choose (2 * (n + 1)) (n + 1) : ℝ) =
        2 * (((2 * n + 1 : ℕ) : ℝ)) * (Nat.choose (2 * n) n : ℝ) := by
      exact_mod_cast hrec_nat n
    change (Nat.choose (2 * (n + 1)) (n + 1) : ℝ) / ((((n + 1) + 1 : ℕ) : ℝ) * (4 : ℝ) ^ (n + 1)) =
      (((2 * n + 1 : ℕ) : ℝ) / (2 * ((n + 2 : ℕ) : ℝ))) *
      ((Nat.choose (2 * n) n : ℝ) / (((n + 1 : ℕ) : ℝ) * (4 : ℝ) ^ n))
    have h4 : (4 : ℝ) ^ (n + 1) = 4 * (4 : ℝ) ^ n := by
      rw [pow_succ]
      ring
    rw [h4]
    have hnp1 : (((n + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    have hnp2 : (((n + 2 : ℕ) : ℝ)) ≠ 0 := by positivity
    have h4n : (4 : ℝ) ^ n ≠ 0 := by positivity
    field_simp
    push_cast at hnatR ⊢
    linarith
  have hm_pos : ∀ n : ℕ, 0 < m n := by
    intro n
    change 0 < (Nat.choose (2 * n) n : ℝ) / (((n + 1 : ℕ) : ℝ) * (4 : ℝ) ^ n)
    have hch : 0 < Nat.choose (2 * n) n := Nat.choose_pos (by linarith)
    positivity
  have hm_lt : ∀ n : ℕ, m (n + 1) < m n := by
    intro n
    rw [hrec n]
    have hratio : (((2 * n + 1 : ℕ) : ℝ) / (2 * ((n + 2 : ℕ) : ℝ))) < 1 := by
      rw [div_lt_one (by positivity)]
      push_cast
      linarith
    have hmn := hm_pos n
    nlinarith
  have hm_lt_u : ∀ n : ℕ, 1 ≤ n → m n < u n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      change (Nat.choose 2 1 : ℝ) / (((1 + 1 : ℕ) : ℝ) * (4 : ℝ) ^ 1) <
        (1 : ℝ) / ((2 * 1 + 1 : ℕ) : ℝ)
      norm_num [Nat.choose]
    | succ r hr ih =>
      rw [hrec r]
      have h1 : (((2 * r + 1 : ℕ) : ℝ) / (2 * ((r + 2 : ℕ) : ℝ))) * m r <
          (((2 * r + 1 : ℕ) : ℝ) / (2 * ((r + 2 : ℕ) : ℝ))) * u r :=
        mul_lt_mul_of_pos_left ih (by positivity)
      have h2 : (((2 * r + 1 : ℕ) : ℝ) / (2 * ((r + 2 : ℕ) : ℝ))) * u r =
          (1 : ℝ) / (2 * ((r + 2 : ℕ) : ℝ)) := by
        change (((2 * r + 1 : ℕ) : ℝ) / (2 * ((r + 2 : ℕ) : ℝ))) *
          ((1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ)) = (1 : ℝ) / (2 * ((r + 2 : ℕ) : ℝ))
        have h2r1 : (((2 * r + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
        have hr2 : (((r + 2 : ℕ) : ℝ)) ≠ 0 := by positivity
        field_simp
      have h3 : (1 : ℝ) / (2 * ((r + 2 : ℕ) : ℝ)) < u (r + 1) := by
        change (1 : ℝ) / (2 * ((r + 2 : ℕ) : ℝ)) < (1 : ℝ) / ((2 * (r + 1) + 1 : ℕ) : ℝ)
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        push_cast
        linarith
      linarith
  exact ⟨hrec k, hm_pos (k + 1), hm_lt k, hm_lt_u k⟩
