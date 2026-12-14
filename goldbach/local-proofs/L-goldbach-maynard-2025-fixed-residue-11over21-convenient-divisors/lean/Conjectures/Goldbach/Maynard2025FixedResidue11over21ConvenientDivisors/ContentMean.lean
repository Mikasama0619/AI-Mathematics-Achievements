import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.ContentFiber

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

namespace SmallRow

variable {P : Finset SmallRow} {N R H D : ℝ}

theorem pair_fiber {x y : ℤ} (hp : ∀ p ∈ P, Valid p N R H)
    (hf : ∀ p ∈ P, n p = x ∧ u p = y) (hd : 0 ≤ D)
    (ht : ∀ p ∈ P, ((den p).natAbs.divisors.card:ℝ) ≤ D)
    (hu : ∀ p ∈ P, ((n p-u p).natAbs.divisors.card:ℝ) ≤ D) :
    ∑ p ∈ P, (commonFactor p:ℝ) ≤ D*⌊2*R⌋₊*(D*(signed H).card) := by
  rcases P.eq_empty_or_nonempty with he | ⟨z,hz⟩
  · rw [he,sum_empty]; positivity
  have hxy := (hp z hz).diff
  have hz' := hu z hz
  rw [(hf z hz).1,(hf z hz).2] at hxy hz'
  have hm : ∀ p ∈ P, r p ∈ positives (2*R) := fun p h₀ => pos_mem (hp p h₀).rp (hp p h₀).br
  rw [← sum_fiberwise_of_maps_to hm]
  apply le_trans (b := ∑ b ∈ positives (2*R), (Int.gcd b (x-y):ℝ)*(D*(signed H).card))
  · apply sum_le_sum
    intro b _
    exact frequency_fiber (fun p h₀ => hp p (mem_filter.mp h₀).1)
      (fun p h₀ => ⟨(hf p (mem_filter.mp h₀).1).1,(hf p (mem_filter.mp h₀).1).2,
        (mem_filter.mp h₀).2⟩) hd (fun p h₀ => ht p (mem_filter.mp h₀).1)
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right ((difference_sum hxy R).trans
    (mul_le_mul_of_nonneg_right hz' (by positivity))) (by positivity)

theorem content_mean (hn : 0 ≤ N) (hr : 0 ≤ R) (hh : 0 ≤ H)
    (hp : ∀ p ∈ P, Valid p N R H) (hd : 0 ≤ D)
    (ht : ∀ p ∈ P, ((den p).natAbs.divisors.card:ℝ) ≤ D)
    (hu : ∀ p ∈ P, ((n p-u p).natAbs.divisors.card:ℝ) ≤ D) :
    ∑ p ∈ P, (commonFactor p:ℝ) ≤ 16*D^2*N^2*R*H := by
  let A := positives (2*N)
  have hm : ∀ p ∈ P, (n p,u p) ∈ A ×ˢ A :=
    fun p h₀ => mem_product.mpr ⟨pos_mem (hp p h₀).np (hp p h₀).bn,
      pos_mem (hp p h₀).up (hp p h₀).bu⟩
  rw [← sum_fiberwise_of_maps_to (g := fun p => (n p,u p)) hm]
  apply le_trans (b := ∑ _z ∈ A ×ˢ A, D*⌊2*R⌋₊*(D*(signed H).card))
  · apply sum_le_sum
    rintro ⟨x,y⟩ _
    exact pair_fiber (x := x) (y := y) (fun p h₀ => hp p (mem_filter.mp h₀).1)
      (fun p h₀ => Prod.mk.inj (mem_filter.mp h₀).2) hd
      (fun p h₀ => ht p (mem_filter.mp h₀).1) (fun p h₀ => hu p (mem_filter.mp h₀).1)
  unfold A
  rw [sum_const,nsmul_eq_mul,card_product,pos_card,signed_card,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_ofNat]
  apply le_trans (b := (2*N*(2*N))*(D*(2*R)*(D*(2*H))))
  · gcongr <;> apply Nat.floor_le <;> positivity
  exact le_of_eq (by ring)

end SmallRow

end FactorRow
end MaynardReduction
