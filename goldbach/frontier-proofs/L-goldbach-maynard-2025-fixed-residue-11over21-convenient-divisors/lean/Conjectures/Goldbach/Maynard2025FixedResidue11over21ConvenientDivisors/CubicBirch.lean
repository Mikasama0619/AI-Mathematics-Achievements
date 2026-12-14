import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.CubicSift
import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.BirchBound
import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.PrimeCubic

/- Section 20. Supply both prime estimates from the baseline trace theorems. -/
namespace MaynardReduction.FactorRow
open Finset
noncomputable section

theorem cubic_prime_point : cubicPrimePoint := by
  intro p hp z hz
  exact Dwork.Tau.point_prime z hz

theorem cubic_prime_twist : cubicPrimeTwist := by
  intro p hp k x y
  rw [Dwork.Tau.corr_eq_B k x y]
  exact Dwork.Birch.norm_B_bound p _ _

theorem cubic_raw_bound
    {e : ℝ} (he : 0 < e) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Q₀ Q R₀ R M H₁ H₂ H : ℕ},
      0 < Q₀ → Q₀ ≤ Q → 0 < R₀ → R₀ ≤ R → 0 < M →
      ∀ {a : ℤ} {f : ℕ} {A I B K : Finset ℕ} {P : Finset (ℕ × ℕ)}
        {c : ℕ → ℕ → ℂ} {α : ℕ → ℂ} {V : ℕ → ℕ × ℕ → ℂ},
        A ⊆ Icc Q₀ Q → I ⊆ Icc R₀ R → B ⊆ Icc 1 M → K ⊆ Icc 1 H →
        P ⊆ Icc 1 H₁ ×ˢ Icc 1 H₂ → (∀ q ∈ A, ∀ p ∈ P, ‖V q p‖ ≤ 1) →
        (∀ q ∈ A, ∀ r ∈ I, ‖c q r‖ ≤ 1) → (∀ b ∈ B, ‖α b‖ ≤ 1) →
        ‖cubicRawForm a f Q R A I B K P c α V‖^2 ≤
          C*(cubicSize Q R M H₁ H₂ H:ℝ)^e*cubicBudget Q₀ Q R₀ R M H₁ H₂ H :=
  cubic_raw_bound_of_prime cubic_prime_point cubic_prime_twist he

theorem cubic_dyadic : CubicDyadicBound :=
  cubic_dyadic_of_prime cubic_prime_point cubic_prime_twist

theorem cubic_rough : CubicRoughBound :=
  cubic_rough_of_sift (cubic_sift_of_dyadic cubic_dyadic)

end
end MaynardReduction.FactorRow

namespace MaynardReduction.TripleDispersion

theorem prop_triple_divisor : PropTripleDivisorHyp :=
  cubic_triple_divisor_of_rough FactorRow.cubic_rough

theorem prop_triple_strict : PropTripleBy true :=
  cubic_triple_any_edge true FactorRow.cubic_rough

end MaynardReduction.TripleDispersion
