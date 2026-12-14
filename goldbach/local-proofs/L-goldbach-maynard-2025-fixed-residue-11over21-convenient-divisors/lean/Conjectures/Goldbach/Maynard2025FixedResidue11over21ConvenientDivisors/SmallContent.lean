import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.SmallOff
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PhaseDivisors

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

namespace SmallRow

def commonFactor (p : SmallRow) := Int.gcd (num p) (den p)

theorem difference_coprime {x y : ℤ} (h : IsCoprime x y) : IsCoprime (x-y) (x*y) := by
  obtain ⟨a,b,he⟩ := h
  apply IsCoprime.mul_right
  · exact ⟨-b,a+b,by linear_combination he⟩
  · exact ⟨a,a+b,by linear_combination he⟩

theorem common_le {N R H : ℝ} {p : SmallRow} (hp : Valid p N R H) :
    (commonFactor p:ℝ) ≤ (Int.gcd (r p) (n p-u p):ℝ)*(Int.gcd (h p) (den p):ℝ) := by
  have hd : 0 < den p := mul_pos (mul_pos hp.np hp.rp) hp.up
  have hsub := Int.gcd_dvd_left (n p-u p) (den p)
  have he := (difference_coprime hp.cop).of_isCoprime_of_dvd_left hsub
  have hr := he.dvd_of_dvd_mul_left (z := r p) (by
    rw [show n p*u p*r p = den p by unfold den base; ring]
    exact Int.gcd_dvd_right _ _)
  have hg := Int.dvd_coe_gcd hr hsub
  have h₁ := gcd_split (h := h p) (v := n p-u p)
    (Int.gcd_dvd_left (num p) (den p)) (Int.gcd_dvd_right (num p) (den p))
  have h₂ := h₁.trans (mul_dvd_mul (dvd_refl _) hg)
  have h₃ : commonFactor p ∣ Int.gcd (r p) (n p-u p)*Int.gcd (h p) (den p) := by
    rw [mul_comm]
    apply Int.natCast_dvd_natCast.mp
    rw [Nat.cast_mul]
    exact h₂
  have h₄ := Nat.le_of_dvd (Nat.mul_pos (Int.gcd_pos_of_ne_zero_right _ (sub_ne_zero.mpr hp.diff))
    (Int.gcd_pos_of_ne_zero_right _ hd.ne')) h₃
  exact_mod_cast h₄

end SmallRow

end FactorRow
end MaynardReduction
