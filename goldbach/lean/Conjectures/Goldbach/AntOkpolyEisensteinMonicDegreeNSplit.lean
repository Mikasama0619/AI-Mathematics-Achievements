import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.AntOkpolyEisensteinMonicDegreeNSplit : (by
  classical
  exact ∀ (K : Type) [Field K] [NumberField K]
    (π : NumberField.RingOfIntegers K) (n : ℕ),
    Prime π → 2 ≤ n →
    ∃ g h : Polynomial (NumberField.RingOfIntegers K),
      g.Monic ∧ h.Monic ∧ Irreducible g ∧ Irreducible h ∧
      g.natDegree = n ∧ h.natDegree = 1 ∧
      Polynomial.X ^ n + Polynomial.X + Polynomial.C (2 * π) = g + h) := by
  intro K _ _ π n hπ hn
  let P : Ideal (NumberField.RingOfIntegers K) := Ideal.span {π}
  have hPprime : P.IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).mpr hπ
  have hπ_not_sq : π ∉ P ^ 2 := by
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    rintro ⟨c, hc⟩
    have h1 : π * 1 = π * (π * c) := by
      calc
        π * 1 = π := mul_one π
        _ = π ^ 2 * c := hc
        _ = π * (π * c) := by ring
    have hunit : IsUnit π := isUnit_iff_exists_inv.mpr ⟨c, (mul_left_cancel₀ hπ.ne_zero h1).symm⟩
    exact hπ.not_isUnit hunit
  have hbuild : ∀ m : ℕ, 1 ≤ m →
      let f : Polynomial (NumberField.RingOfIntegers K) := Polynomial.X ^ m + Polynomial.C π
      f.Monic ∧ Irreducible f ∧ f.natDegree = m := by
    intro m hm
    dsimp only
    have hm0 : m ≠ 0 := by omega
    have hmonic : (Polynomial.X ^ m + Polynomial.C π).Monic :=
      Polynomial.monic_X_pow_add_C π hm0
    have hdeg : (Polynomial.X ^ m + Polynomial.C π).natDegree = m := by
      rw [Polynomial.natDegree_X_pow_add_C]
    have heis : (Polynomial.X ^ m + Polynomial.C π).IsEisensteinAt P := by
      refine hmonic.isEisensteinAt_of_mem_of_notMem hPprime.ne_top ?_ ?_
      · intro k hk
        rw [hdeg] at hk
        rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, if_neg (ne_of_lt hk), zero_add,
          Polynomial.coeff_C]
        split_ifs
        · exact Ideal.subset_span (Set.mem_singleton π)
        · exact Ideal.zero_mem P
      · rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, if_neg hm0.symm, zero_add,
          Polynomial.coeff_C_zero]
        exact hπ_not_sq
    refine ⟨hmonic, heis.irreducible hPprime hmonic.isPrimitive (by omega), hdeg⟩
  obtain ⟨hg_monic, hg_irr, hg_deg⟩ := hbuild n (by omega)
  obtain ⟨hh_monic, hh_irr, hh_deg⟩ := hbuild 1 (by omega)
  refine ⟨Polynomial.X ^ n + Polynomial.C π, Polynomial.X + Polynomial.C π,
    hg_monic, ?_, hg_irr, ?_, hg_deg, ?_, ?_⟩
  · simpa using hh_monic
  · simpa using hh_irr
  · simpa using hh_deg
  · rw [show (2 * π : NumberField.RingOfIntegers K) = π + π by ring, map_add]
    ring
