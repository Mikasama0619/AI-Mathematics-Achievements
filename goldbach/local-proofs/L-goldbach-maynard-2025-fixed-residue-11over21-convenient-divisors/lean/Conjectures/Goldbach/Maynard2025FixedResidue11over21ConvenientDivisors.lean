import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PrimeInterval
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.CubicBirch

theorem Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors :
    (letI := Classical.propDecidable;
(∀ (a : ℤ), a ≠ 0 →
  ∀ (δ η A : ℝ),
    0 < δ → δ < (1 : ℝ) / 42 →
    0 < η → 2 * δ + η / 2 < min ((1 : ℝ) / 10 - 7 * δ / 5 - η) ((1 : ℝ) / 2 - 19 * δ - η) →
    0 < A →
    ∃ C_may : ℝ, 0 < C_may ∧
      ∀ (x : ℝ), 3 ≤ x →
        (let D₁ : ℝ := x ^ (2 * δ + η / 2);
         let D₂ : ℝ := min (x ^ ((1 : ℝ) / 10 - 7 * δ / 5 - η))
                           (x ^ ((1 : ℝ) / 2 - 19 * δ - η));
         ∑ q ∈ (Finset.Icc 1 ⌊x ^ (((1 : ℝ) / 2) + δ)⌋₊).filter
           (fun q : ℕ =>
             Nat.Coprime q (Int.natAbs a) ∧
             ∃ d ∈ q.divisors, D₁ ≤ (d : ℝ) ∧ (d : ℝ) ≤ D₂),
           |(∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))),
               ArithmeticFunction.vonMangoldt n) -
            (1 / (Nat.totient q : ℝ)) *
              (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Nat.Coprime n q),
                ArithmeticFunction.vonMangoldt n)| ≤
         C_may * x / ((Real.log x) ^ A))) ∧
(∀ (a : ℤ), a ≠ 0 →
  ∀ (δ A : ℝ), 0 < δ → δ < (1 : ℝ) / 55 → 0 < A →
    ∃ x₀ : ℝ, 3 ≤ x₀ ∧
      ∀ (x Q : ℝ), x₀ ≤ x → 1 ≤ Q → Q ≤ (x ^ (((1 : ℝ) / 2) + δ)) →
        ∃ B : Finset ℕ,
          B ⊆ Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊ ∧
          (B.card : ℝ) ≤ 18 * δ * Q ∧
          ∀ q ∈ Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊,
            q ∉ B → Nat.Coprime q (Int.natAbs a) →
            |(((Finset.Icc 1 ⌊x⌋₊).filter
                (fun p : ℕ => p.Prime ∧ ((q : ℤ) ∣ ((p : ℤ) - a)))).card : ℝ) -
             (((Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ => p.Prime)).card : ℝ) /
               (Nat.totient q : ℝ)| ≤
            x / ((Nat.totient q : ℝ) * ((Real.log x) ^ A)))) := by
  refine Eq.mpr ?_ (MaynardReduction.IntervalBoxes.private_endpoints
    (MaynardReduction.Deco.thm11_prime_interval_of_engines
      MaynardReduction.TripleDispersion.propFouvry
      MaynardReduction.TripleDispersion.propSmallDivisor
      MaynardReduction.TripleDispersion.prop_triple_strict))
  simp only [MaynardReduction.firstPart,
    MaynardReduction.secondPart, MaynardReduction.lower, MaynardReduction.upper,
    MaynardReduction.region, MaynardReduction.psiError, MaynardReduction.GoodWindow,
    MaynardReduction.window, MaynardReduction.error, MaynardReduction.count, MaynardReduction.total]
  congr!
  funext s
  exact Finset.filter_congr_decidable s _ _
