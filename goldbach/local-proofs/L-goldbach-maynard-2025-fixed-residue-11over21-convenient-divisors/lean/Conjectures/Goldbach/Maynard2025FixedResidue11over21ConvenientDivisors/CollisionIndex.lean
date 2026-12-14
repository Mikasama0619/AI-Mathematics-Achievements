import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.ContentMean

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

namespace SmallRow

variable {p z : SmallRow} {N R H : ℝ}

def multipleIndex (p z : SmallRow) : ℤ := (commonFactor p:ℤ)*den z / den p

theorem index_eq (he : cross p z = 0) :
    den p*multipleIndex p z = (commonFactor p:ℤ)*den z := by
  apply Int.mul_ediv_cancel'
  unfold commonFactor
  rw [Int.gcd_eq_gcd_ab,add_mul]
  apply dvd_add
  · rw [mul_right_comm,sub_eq_zero.mp (show num p*den z-num z*den p = 0 from he)]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

theorem index_mem (hp : Valid p N R H) (hz : Valid z N R H)
    (hl : N^2*R ≤ (den p:ℝ)) (he : cross p z = 0) :
    multipleIndex p z ∈ positives (8*commonFactor p) := by
  have hp' : 0 < den p := mul_pos (mul_pos hp.np hp.rp) hp.up
  have hz' : 0 < den z := mul_pos (mul_pos hz.np hz.rp) hz.up
  have hg : 0 < commonFactor p := Int.gcd_pos_of_ne_zero_right _ hp'.ne'
  have hi : 0 < multipleIndex p z := by
    apply pos_of_mul_pos_right _ hp'.le
    rw [index_eq he]
    positivity
  apply pos_mem hi
  rw [← Int.cast_natCast,Int.natAbs_of_nonneg hi.le]
  have hu := (heights hz).2.1
  rw [← Int.cast_natCast,Int.natAbs_of_nonneg hz'.le] at hu
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hp' : (0:ℝ) < den p)
  rw [← Int.cast_mul,index_eq he,Int.cast_mul,Int.cast_natCast]
  linarith only [mul_le_mul_of_nonneg_left (hu.trans
    (show 8*N^2*R ≤ 8*(den p:ℝ) by linarith only [hl]))
      (Nat.cast_nonneg (α := ℝ) (commonFactor p))]

end SmallRow

end FactorRow
end MaynardReduction
