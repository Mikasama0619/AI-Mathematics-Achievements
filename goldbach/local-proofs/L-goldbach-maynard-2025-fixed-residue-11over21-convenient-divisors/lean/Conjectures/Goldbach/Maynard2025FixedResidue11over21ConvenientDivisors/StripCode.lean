import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.LongAlternative

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

def stripDigit (z p : Node) : ℤ := (content z : ℤ)*p.2 / |z.2|
def stripCode (z p : Node) : ℤ := 3*det z p + stripDigit z p

theorem digit_bound {z p : Node} (hz : z.2 ≠ 0) (hp : |p.2| ≤ |z.2|) :
    |stripDigit z p| ≤ (content z : ℤ) := by
  have h := abs_pos.mpr hz
  have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp hp).1 (Int.natCast_nonneg (content z))
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp hp).2 (Int.natCast_nonneg (content z))
  rw [mul_neg,← neg_mul] at h₁
  unfold stripDigit
  exact abs_le.mpr ⟨(Int.le_ediv_iff_mul_le h).mpr h₁,
    Int.le_of_lt_add_one ((Int.ediv_lt_iff_lt_mul h).mpr (by rw [add_mul,one_mul]; omega))⟩

theorem strip_det {z p q : Node} (hz : z.2 ≠ 0)
    (hp : |p.2| ≤ |z.2|) (hq : |q.2| ≤ |z.2|) (he : stripCode z p = stripCode z q) :
    det z p = det z q := by
  have hd (w : Node) : (content z:ℤ) ∣ det z w :=
    dvd_sub (dvd_mul_of_dvd_left (Int.gcd_dvd_left _ _) _)
      (dvd_mul_of_dvd_left (Int.gcd_dvd_right _ _) _)
  by_contra h
  have h₀ : (content z:ℤ) ≤ |det z p - det z q| := Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr h))
    (by have hd' := dvd_sub (hd p) (hd q)
        rcases abs_choice (det z p - det z q) with he'|he'
        · exact he'.symm ▸ hd'
        · rw [he']; exact dvd_neg.mpr hd')
  have h₁ := abs_le.mp (digit_bound hz hp)
  have h₂ := abs_le.mp (digit_bound hz hq)
  unfold stripCode at he
  rcases abs_choice (det z p - det z q) with h'|h' <;> omega

end FactorRow
end MaynardReduction
