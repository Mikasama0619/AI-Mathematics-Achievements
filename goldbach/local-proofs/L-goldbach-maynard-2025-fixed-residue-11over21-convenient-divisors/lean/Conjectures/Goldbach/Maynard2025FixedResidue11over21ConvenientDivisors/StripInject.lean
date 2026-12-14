import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.StripCode

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

theorem strip_injective {z p q : Node} (hz : z.2 ≠ 0)
    (hp : |p.2| ≤ |z.2|) (hq : |q.2| ≤ |z.2|) (he : stripCode z p = stripCode z q) :
    p = q := by
  have hd := strip_det hz hp hq he
  have h₀ : stripDigit z p = stripDigit z q := by
    unfold stripCode at he
    rw [hd] at he
    exact add_left_cancel he
  have hv : z.2 ∣ (content z:ℤ)*p.2 - (content z:ℤ)*q.2 := by
    refine ⟨Int.gcdA z.1 z.2*(p.1-q.1)+Int.gcdB z.1 z.2*(p.2-q.2),?_⟩
    rw [content,Int.gcd_eq_gcd_ab]
    unfold det at hd
    linear_combination Int.gcdA z.1 z.2 * hd
  have hv' : |z.2| ∣ (content z:ℤ)*p.2 - (content z:ℤ)*q.2 := by
    rcases abs_choice z.2 with h|h
    · rwa [h]
    rw [h]
    exact neg_dvd.mpr hv
  have hpos := abs_pos.mpr hz
  obtain ⟨k,hk⟩ := hv'
  unfold stripDigit at h₀
  rw [sub_eq_iff_eq_add'.mp hk,Int.add_mul_ediv_left _ _ hpos.ne'] at h₀
  have hk' : k = 0 := by omega
  rw [hk',mul_zero] at hk
  have hg : 0 < content z := Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr hz)
  have h₂ := mul_left_cancel₀ (by omega : (content z:ℤ) ≠ 0) (sub_eq_zero.mp hk)
  unfold det at hd
  rw [h₂] at hd
  exact Prod.ext (mul_left_cancel₀ hz (by linarith only [hd])) h₂

theorem strip_size (z p : Node) (hz : z.2 ≠ 0) (hp : |p.2| ≤ |z.2|) :
    |stripCode z p| ≤ 3*|det z p|+(content z:ℤ) := by
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos (by decide : (0:ℤ) < 3)]
  exact add_le_add le_rfl (digit_bound hz hp)

end FactorRow
end MaynardReduction
