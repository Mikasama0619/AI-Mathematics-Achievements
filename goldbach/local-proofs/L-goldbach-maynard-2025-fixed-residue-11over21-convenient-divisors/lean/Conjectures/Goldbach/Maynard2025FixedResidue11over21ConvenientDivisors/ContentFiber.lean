import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.SmallContent

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

namespace SmallRow

theorem frequency_fiber {P : Finset SmallRow} {N R H : ℝ} {x y b : ℤ}
    (hp : ∀ p ∈ P, Valid p N R H) (hf : ∀ p ∈ P, n p = x ∧ u p = y ∧ r p = b)
    {D : ℝ} (hd : 0 ≤ D) (ht : ∀ p ∈ P, ((den p).natAbs.divisors.card:ℝ) ≤ D) :
    ∑ p ∈ P, (commonFactor p:ℝ) ≤ (Int.gcd b (x-y):ℝ)*(D*(signed H).card) := by
  rcases P.eq_empty_or_nonempty with he | ⟨z,hz⟩
  · rw [he,sum_empty]; positivity
  have hm (p : SmallRow) (h₀ : p ∈ P) : den p = x*b*y := by
    simp only [den,base,(hf p h₀).1,(hf p h₀).2.1,(hf p h₀).2.2]
  have hpos : 0 < x*b*y := by
    rw [← hm z hz]
    exact mul_pos (mul_pos (hp z hz).np (hp z hz).rp) (hp z hz).up
  have hi : Set.InjOn h (P : Set SmallRow) := by
    rintro ⟨a,c,d,i⟩ ha ⟨a',c',d',i'⟩ ha' hh
    have h₁ := hf _ ha
    have h₂ := hf _ ha'
    simp only [n,u,r,h,Prod.mk.injEq] at h₁ h₂ hh ⊢
    grind
  have hs : P.image h ⊆ signed H := by
    intro i hh
    obtain ⟨p,hp',rfl⟩ := mem_image.mp hh
    exact signed_mem (hp p hp').hp (hp p hp').bh
  have hh := signed_gcd_sum hpos hs
  rw [sum_image hi] at hh
  have ht' := ht z hz
  rw [hm z hz] at ht'
  apply le_trans (b := ∑ p ∈ P, (Int.gcd b (x-y):ℝ)*(Int.gcd (h p) (x*b*y):ℝ))
  · apply sum_le_sum
    intro p h₀
    have ha := common_le (hp p h₀)
    rw [hm p h₀,(hf p h₀).1,(hf p h₀).2.1,(hf p h₀).2.2] at ha
    exact ha
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_right ht' (by positivity)))
    (by positivity)

theorem difference_sum {x y : ℤ} (hxy : x ≠ y) (R : ℝ) :
    ∑ b ∈ positives (2*R), (Int.gcd b (x-y):ℝ) ≤ ((x-y).natAbs.divisors.card:ℝ)*⌊2*R⌋₊ := by
  have hm : 0 < ((x-y).natAbs:ℤ) := by exact_mod_cast Int.natAbs_pos.mpr (sub_ne_zero.mpr hxy)
  simpa only [Int.gcd,Int.natAbs_natCast] using positive_gcd_sum (U := 2*R) hm

end SmallRow

end FactorRow
end MaynardReduction
