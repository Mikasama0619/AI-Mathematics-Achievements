import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.Red2RoughSelectorPigeonhole : (by
  classical
  exact
    ∀ P : ℕ, Squarefree P →
      P.divisors.card = 2 ^ P.primeFactors.card ∧
      ∀ (U : ℕ → ℝ) (E : ℝ),
        (2 : ℝ) ^ P.primeFactors.card * E <
            |∑ d ∈ P.divisors, (ArithmeticFunction.moebius d : ℝ) * U d| →
          ∃ d ∈ P.divisors, Squarefree d ∧ E < |U d|) := by
  intro P hP
  have hdvd_prod : ∀ (q : ℕ) (T : Finset ℕ), q.Prime → q ∣ ∏ p ∈ T, p → ∃ p ∈ T, q ∣ p := by
    intro q T hq hdvd
    induction T using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty] at hdvd
      exact absurd hdvd hq.not_dvd_one
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha] at hdvd
      rcases hq.dvd_mul.mp hdvd with hqa | hqs
      · exact ⟨a, Finset.mem_insert_self a s, hqa⟩
      · rcases ih hqs with ⟨p, hps, hqp⟩
        exact ⟨p, Finset.mem_insert_of_mem hps, hqp⟩
  have hcard : P.divisors.card = 2 ^ P.primeFactors.card := by
    rw [← Finset.card_powerset]
    refine Finset.card_bij (fun d _ => d.primeFactors) ?_ ?_ ?_
    · intro d hd
      rw [Finset.mem_powerset]
      exact Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) hP.ne_zero
    · intro d₁ hd₁ d₂ hd₂ heq
      have hsq₁ : Squarefree d₁ := fun x hx => hP x (dvd_trans hx (Nat.dvd_of_mem_divisors hd₁))
      have hsq₂ : Squarefree d₂ := fun x hx => hP x (dvd_trans hx (Nat.dvd_of_mem_divisors hd₂))
      rw [← Nat.prod_primeFactors_of_squarefree hsq₁, ← Nat.prod_primeFactors_of_squarefree hsq₂, heq]
    · intro S hS
      rw [Finset.mem_powerset] at hS
      refine ⟨∏ p ∈ S, p, ?_, ?_⟩
      · rw [Nat.mem_divisors]
        refine ⟨?_, hP.ne_zero⟩
        calc ∏ p ∈ S, p ∣ ∏ p ∈ P.primeFactors, p :=
              Finset.prod_dvd_prod_of_subset _ _ _ hS
          _ = P := Nat.prod_primeFactors_of_squarefree hP
      · have hprod_ne : ∏ p ∈ S, p ≠ 0 := by
          rw [Finset.prod_ne_zero_iff]
          intro p hp
          exact (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero
        ext q
        rw [Nat.mem_primeFactors_of_ne_zero hprod_ne]
        constructor
        · rintro ⟨hq, hdvd⟩
          rcases hdvd_prod q S hq hdvd with ⟨p, hpS, hqp⟩
          have hp := Nat.prime_of_mem_primeFactors (hS hpS)
          rw [(Nat.prime_dvd_prime_iff_eq hq hp).mp hqp]
          exact hpS
        · intro hqS
          have hq := Nat.prime_of_mem_primeFactors (hS hqS)
          exact ⟨hq, Finset.dvd_prod_of_mem _ hqS⟩
  refine ⟨hcard, ?_⟩
  intro U E hlt
  by_contra hnone
  push Not at hnone
  have hsum_le :
      |∑ d ∈ P.divisors, (ArithmeticFunction.moebius d : ℝ) * U d| ≤
      (2 : ℝ) ^ P.primeFactors.card * E := by
    calc |∑ d ∈ P.divisors, (ArithmeticFunction.moebius d : ℝ) * U d|
        ≤ ∑ d ∈ P.divisors, |(ArithmeticFunction.moebius d : ℝ) * U d| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ P.divisors, E := by
          refine Finset.sum_le_sum ?_
          intro d hd
          have hsqd : Squarefree d := fun x hx => hP x (dvd_trans hx (Nat.dvd_of_mem_divisors hd))
          have hU : |U d| ≤ E := hnone d hd hsqd
          have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
            exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
          rw [abs_mul]
          calc |(ArithmeticFunction.moebius d : ℝ)| * |U d|
              ≤ 1 * E := mul_le_mul hmu hU (abs_nonneg _) zero_le_one
            _ = E := one_mul E
      _ = (P.divisors.card : ℝ) * E := by simp
      _ = (2 : ℝ) ^ P.primeFactors.card * E := by
          rw [hcard]
          push_cast
          rfl
  linarith
