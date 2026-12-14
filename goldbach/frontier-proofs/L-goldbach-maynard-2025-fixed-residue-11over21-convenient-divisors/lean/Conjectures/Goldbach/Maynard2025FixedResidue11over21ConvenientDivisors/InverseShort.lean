import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.ShortWeil

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

variable {m : ℕ} [NeZero m]

theorem ramanujan_integer (l : ℤ) {s : ZMod m} (hs : IsUnit s) :
    ‖completeSum 0 ((l:ZMod m)*s⁻¹)‖ ≤ (m.divisors.card:ℝ)*(l.natAbs.gcd m:ℝ) := by
  let u : ZMod m := l
  have he : ((u.val:ℤ) : ZMod m) = (l:ZMod m) := by
    rw [Int.cast_natCast,ZMod.natCast_zmod_val]
  have h := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he
  have hd : ((u.val.gcd m:ℕ):ℤ) ∣ l :=
    (dvd_sub_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _))).mp
      ((Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)).trans h)
  have hg : u.val.gcd m ≤ l.natAbs.gcd m :=
    Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (NeZero.pos m))
      (Nat.dvd_gcd (by simpa using Int.natAbs_dvd_natAbs.mpr hd) (Nat.gcd_dvd_right _ _))
  have h₁ := ramanujan_bound u.val hs
  rw [ZMod.natCast_zmod_val] at h₁
  exact h₁.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hg) (by positivity))

theorem inverse_short {R H : ℝ} (hr : 2 ≤ R) (hh : 0 ≤ H) (c l : ℤ)
    {s : ZMod m} (hs : IsUnit s) :
    ‖(m:ℂ)⁻¹*∑ k ∈ lowModes R H m, dualTerm R c ((l:ZMod m)*s⁻¹) k‖ ≤
      2*(m.divisors.card:ℝ)*(R*(l.natAbs.gcd m:ℝ)/m) +
        2*√(m:ℝ)*(m.divisors.card:ℝ)^2*H := by
  classical
  have hz : (0:ZMod m) ∈ lowModes R H m := by
    rw [low_mem]
    simp
    positivity
  rw [← add_sum_erase _ _ hz,mul_add]
  apply (norm_add_le _ _).trans
  apply add_le_add _ (short_weil hr hh c _)
  rw [dualTerm,neg_zero,norm_mul,norm_inv,Complex.norm_natCast,norm_mul]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul (weight_any hr c 0)
    (ramanujan_integer l hs) (norm_nonneg _) (by linarith)) (by positivity)).trans
  exact le_of_eq (by rw [div_eq_mul_inv]; ring)

end FactorRow
end MaynardReduction
