import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorial.Basic

theorem Conjectures.Goldbach.AnfMinpUnboundedFactorialTheorem : (by
  classical
  exact
    ∀ B : ℕ, ∃ n : ℕ, 2 ≤ n ∧
      ∀ p : ℕ, p.Prime → p < B → p ≤ 2 * n → ¬ (2 * n - p).Prime) := by
  intro B
  let K : ℕ := max B 4
  have hK4 : 4 ≤ K := le_max_right B 4
  have hKB : B ≤ K := le_max_left B 4
  refine ⟨K.factorial, ?_, ?_⟩
  · have h4 : (4 : ℕ).factorial ≤ K.factorial := Nat.factorial_le hK4
    have h4val : (4 : ℕ).factorial = 24 := by decide
    omega
  · intro p hp hpB hple hq
    have hpK : p ≤ K := by omega
    have hpdvd : p ∣ K.factorial := Nat.dvd_factorial hp.pos hpK
    have hp2n : p ∣ 2 * K.factorial := dvd_mul_of_dvd_right hpdvd 2
    have hpsub : p ∣ 2 * K.factorial - p := Nat.dvd_sub hp2n (dvd_refl p)
    rcases (Nat.dvd_prime hq).mp hpsub with h1 | h2
    · exact hp.ne_one h1
    · have hKfact : K ≤ K.factorial := Nat.self_le_factorial K
      omega
