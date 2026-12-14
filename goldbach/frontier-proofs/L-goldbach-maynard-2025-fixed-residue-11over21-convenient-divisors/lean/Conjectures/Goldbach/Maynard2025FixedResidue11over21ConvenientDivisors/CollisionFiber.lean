import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.CollisionIndex

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

namespace SmallRow

variable {p z w : SmallRow} {N R H D : ℝ}

theorem equal_den (hp : Valid p N R H) (hz : cross p z = 0) (hw : cross p w = 0)
    (hi : multipleIndex p z = multipleIndex p w) : den z = den w := by
  have hpos : 0 < den p := mul_pos (mul_pos hp.np hp.rp) hp.up
  have hg : 0 < commonFactor p := Int.gcd_pos_of_ne_zero_right _ hpos.ne'
  apply mul_left_cancel₀ (by positivity : (commonFactor p:ℤ) ≠ 0)
  rw [← index_eq hz,← index_eq hw,hi]

theorem index_fiber {P : Finset SmallRow} {j : ℤ} (hp : Valid p N R H)
    (hv : ∀ z ∈ P, Valid z N R H)
    (he : ∀ z ∈ P, cross p z = 0) (hi : ∀ z ∈ P, multipleIndex p z = j)
    (hd : 0 ≤ D) (ht : ∀ z ∈ P, ((den z).natAbs.divisors.card:ℝ) ≤ D) :
    (P.card:ℝ) ≤ D^2 := by
  rcases P.eq_empty_or_nonempty with h₀ | ⟨y,hy⟩
  · rw [h₀,card_empty,Nat.cast_zero]; positivity
  have hden : ∀ z ∈ P, den z = den y :=
    fun z hz => equal_den hp (he z hz) (he y hy) ((hi z hz).trans (hi y hy).symm)
  let A := (den y).natAbs.divisors
  have hc : P.card ≤ (A ×ˢ A).card := by
    apply card_le_card_of_injOn fun z => ((n z).natAbs,(u z).natAbs)
    · intro z hz
      have v := hv z hz
      have hpos : 0 < den z := mul_pos (mul_pos v.np v.rp) v.up
      unfold A
      rw [← hden z hz]
      exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr
        (dvd_mul_of_dvd_left (dvd_mul_right _ _) _),Int.natAbs_ne_zero.mpr hpos.ne'⟩,
        Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr (dvd_mul_left _ _),
          Int.natAbs_ne_zero.mpr hpos.ne'⟩⟩
    intro z hz w hw hcode
    obtain ⟨hn,hu⟩ := Prod.mk.inj hcode
    have eq (a b : ℤ) (ha : 0 < a) (hb : 0 < b) (h : a.natAbs = b.natAbs) : a = b := by omega
    have hn' := eq _ _ (hv z hz).np (hv w hw).np hn
    have hu' := eq _ _ (hv z hz).up (hv w hw).up hu
    have hD := (hden z hz).trans (hden w hw).symm
    have hr : r z = r w := by
      unfold den base at hD
      rw [hn',hu'] at hD
      exact mul_left_cancel₀ (hv w hw).np.ne' (mul_right_cancel₀ (hv w hw).up.ne' hD)
    have hh : h z = h w := by
      have h₁ := he z hz
      have h₂ := he w hw
      unfold cross at h₁ h₂
      rw [hD] at h₁
      have hpos : 0 < den p := mul_pos (mul_pos hp.np hp.rp) hp.up
      have h₃ := mul_right_cancel₀ hpos.ne'
        ((sub_eq_zero.mp h₁).symm.trans (sub_eq_zero.mp h₂))
      unfold num at h₃
      rw [hn',hu'] at h₃
      exact mul_right_cancel₀ (sub_ne_zero.mpr (hv w hw).diff) h₃
    exact Prod.ext hn' (Prod.ext hu' (Prod.ext hr hh))
  apply (Nat.cast_le.mpr hc).trans
  rw [card_product,Nat.cast_mul,← sq]
  exact pow_le_pow_left₀ (by positivity) (ht y hy) _

end SmallRow

end FactorRow
end MaynardReduction
