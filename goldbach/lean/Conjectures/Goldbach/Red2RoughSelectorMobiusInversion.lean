import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Basic.Real.Basic

theorem Conjectures.Goldbach.Red2RoughSelectorMobiusInversion : (by
  classical
  exact
    ∀ (N P : ℕ) (f : ℕ → ℝ), 0 < P →
      ∑ d ∈ P.divisors, (ArithmeticFunction.moebius d : ℝ) *
          ∑ p ∈ (Finset.range N).filter (fun p => p.Prime ∧ d ∣ N - p), f (N - p)
        = ∑ p ∈ (Finset.range N).filter (fun p => p.Prime ∧ Nat.Coprime (N - p) P), f (N - p)) := by
  intro N P f hP
  have hsum_mu : ∀ g : ℕ,
      (∑ d ∈ g.divisors, (ArithmeticFunction.moebius d : ℝ)) =
      if g = 1 then 1 else 0 := by
    intro g
    have hZ : (∑ d ∈ g.divisors, ArithmeticFunction.moebius d) = if g = 1 then 1 else 0 := by
      have h1 : ((ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) g) =
          (1 : ArithmeticFunction ℤ) g := by
        rw [ArithmeticFunction.moebius_mul_coe_zeta]
      rw [ArithmeticFunction.coe_mul_zeta_apply] at h1
      simpa [ArithmeticFunction.one_apply] using h1
    have hR : (∑ d ∈ g.divisors, (ArithmeticFunction.moebius d : ℝ)) =
        ((∑ d ∈ g.divisors, ArithmeticFunction.moebius d : ℤ) : ℝ) := by
      push_cast
      rfl
    rw [hR, hZ]
    split_ifs <;> simp
  have h1 :
      ∑ d ∈ P.divisors, (ArithmeticFunction.moebius d : ℝ) *
        ∑ p ∈ (Finset.range N).filter (fun p => p.Prime ∧ d ∣ N - p), f (N - p) =
      ∑ d ∈ P.divisors, ∑ p ∈ Finset.range N,
        if p.Prime ∧ d ∣ N - p then (ArithmeticFunction.moebius d : ℝ) * f (N - p) else 0 := by
    refine Finset.sum_congr rfl ?_
    intro d _
    rw [Finset.mul_sum, Finset.sum_filter]
  rw [h1, Finset.sum_comm]
  have h2 :
      ∑ p ∈ Finset.range N, ∑ d ∈ P.divisors,
        (if p.Prime ∧ d ∣ N - p then (ArithmeticFunction.moebius d : ℝ) * f (N - p) else 0) =
      ∑ p ∈ Finset.range N,
        if p.Prime ∧ Nat.Coprime (N - p) P then f (N - p) else 0 := by
    refine Finset.sum_congr rfl ?_
    intro p _
    by_cases hp : p.Prime
    · have hinner :
          ∑ d ∈ P.divisors,
            (if p.Prime ∧ d ∣ N - p then (ArithmeticFunction.moebius d : ℝ) * f (N - p) else 0) =
          (∑ d ∈ (Nat.gcd (N - p) P).divisors, (ArithmeticFunction.moebius d : ℝ)) * f (N - p) := by
        have hgcd_pos : 0 < Nat.gcd (N - p) P := Nat.gcd_pos_of_pos_right (N - p) hP
        have hsub : (Nat.gcd (N - p) P).divisors ⊆ P.divisors := by
          intro d hd
          rw [Nat.mem_divisors] at hd ⊢
          exact ⟨dvd_trans hd.1 (Nat.gcd_dvd_right _ _), hP.ne'⟩
        rw [Finset.sum_mul, ← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl ?_
          intro d hd
          rw [Nat.mem_divisors] at hd
          have hdvd : d ∣ N - p := dvd_trans hd.1 (Nat.gcd_dvd_left _ _)
          simp [hp, hdvd]
        · intro d hd hd_not
          rw [Nat.mem_divisors] at hd
          have hnot_dvd : ¬ (d ∣ N - p) := by
            intro hdn
            apply hd_not
            rw [Nat.mem_divisors]
            exact ⟨Nat.dvd_gcd hdn hd.1, hgcd_pos.ne'⟩
          simp [hnot_dvd]
      rw [hinner, hsum_mu]
      by_cases hcop : Nat.Coprime (N - p) P
      · have hgcd1 : Nat.gcd (N - p) P = 1 := hcop
        simp [hgcd1, hp, hcop]
      · have hgcd_ne : Nat.gcd (N - p) P ≠ 1 := hcop
        simp [hgcd_ne, hcop]
    · have hzero :
          ∑ d ∈ P.divisors,
            (if p.Prime ∧ d ∣ N - p then (ArithmeticFunction.moebius d : ℝ) * f (N - p) else 0) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro d _
        simp [hp]
      simp [hzero, hp]
  rw [h2]
  symm
  rw [Finset.sum_filter]
