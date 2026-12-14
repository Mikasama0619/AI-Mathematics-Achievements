import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.UnitPrefix

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

open ArithmeticFunction

theorem divisor_rounding {m d : ℕ} [NeZero m] (hd : d ∈ m.divisors) (n : ℕ) :
    ‖((n/d:ℕ):ℂ) - (n:ℂ)/m*((m/d:ℕ):ℂ)‖ ≤ 1 := by
  have hp := Nat.pos_of_mem_divisors hd
  have hm := NeZero.pos m
  have hd' : (d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hm' : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have h₁ : (d:ℂ)*((m/d:ℕ):ℂ) = m := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
  have h₂ : (d:ℂ)*((n/d:ℕ):ℂ) + (Nat.mod n d:ℂ) = n := by
    exact_mod_cast Nat.div_add_mod n d
  have h₃ : (n:ℂ)/m*((m/d:ℕ):ℂ) = (n:ℂ)/d := by
    field_simp
    linear_combination (n:ℂ)*h₁
  rw [h₃,show ((n/d:ℕ):ℂ) - (n:ℂ)/d = -(Nat.mod n d:ℂ)/d by
    field_simp
    linear_combination h₂,norm_div,norm_neg,Complex.norm_natCast,Complex.norm_natCast]
  exact div_le_one_of_le₀ (Nat.cast_le.mpr (Nat.mod_lt n hp).le) (by positivity)

noncomputable def centeredUnit (m j : ℕ) := unitFlag m (j+1) - (m.totient:ℂ)/m

theorem unit_discrepancy {m : ℕ} [NeZero m] (n : ℕ) :
    ‖∑ j ∈ range n, centeredUnit m j‖ ≤ (m.divisors.card:ℝ) := by
  unfold centeredUnit
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,← unit_period,unit_prefix,unit_prefix,
    ← mul_div_assoc,mul_div_right_comm,mul_sum,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  rw [← mul_one (m.divisors.card:ℝ),← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro d hd
  rw [mul_left_comm ((n:ℂ)/m),← mul_sub,norm_mul]
  have h : ‖(moebius d:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast,← Int.cast_abs]
    exact_mod_cast (abs_moebius_le_one (n := d))
  exact (mul_le_of_le_one_left (norm_nonneg _) h).trans (divisor_rounding hd n)

end FactorRow
end MaynardReduction
