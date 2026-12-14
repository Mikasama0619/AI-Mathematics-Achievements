import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.ZeroCharacter

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

open ArithmeticFunction

noncomputable def unitFlag (m j : ℕ) : ℂ := if j.Coprime m then 1 else 0

theorem unit_prefix {m : ℕ} [NeZero m] (n : ℕ) :
    ∑ j ∈ range n, unitFlag m (j+1) =
      ∑ d ∈ m.divisors, (moebius d:ℂ)*((n/d:ℕ):ℂ) := by
  unfold unitFlag
  simp_rw [unit_expansion (m := m)]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.card_multiples,mul_comm]

theorem unit_period (m : ℕ) :
    ∑ j ∈ range m, unitFlag m (j+1) = (m.totient:ℂ) := by
  have he : unitFlag m m = unitFlag m 0 := by
    simp only [unitFlag,Nat.coprime_self,Nat.coprime_zero_left]
  have h := sum_range_sub (unitFlag m) m
  rw [sum_sub_distrib,he,sub_self] at h
  rw [sub_eq_zero.mp h,Nat.totient_eq_card_coprime]
  simp only [unitFlag,Nat.coprime_comm,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

end FactorRow
end MaynardReduction
