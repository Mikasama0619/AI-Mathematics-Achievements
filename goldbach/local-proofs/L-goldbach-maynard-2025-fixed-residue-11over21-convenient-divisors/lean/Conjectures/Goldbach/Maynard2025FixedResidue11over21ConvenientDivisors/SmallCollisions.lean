import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.CollisionFiber

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

namespace SmallRow

variable {P : Finset SmallRow} {N R H D : ℝ}

theorem collision_row {p : SmallRow} (hp : Valid p N R H)
    (hl : N^2*R ≤ (den p:ℝ)) (hv : ∀ z ∈ P, Valid z N R H)
    (he : ∀ z ∈ P, cross p z = 0)
    (hd : 0 ≤ D) (ht : ∀ z ∈ P, ((den z).natAbs.divisors.card:ℝ) ≤ D) :
    (P.card:ℝ) ≤ 8*(commonFactor p:ℝ)*D^2 := by
  let J := positives (8*commonFactor p)
  have hmap : Set.MapsTo (multipleIndex p) (P : Set SmallRow) (J : Set ℤ) :=
    fun z hz => index_mem hp (hv z hz) hl (he z hz)
  rw [card_eq_sum_card_fiberwise hmap,Nat.cast_sum]
  apply le_trans (b := ∑ _j ∈ J, D^2)
  · apply sum_le_sum
    intro j _
    exact index_fiber (j := j) hp (fun z hz => hv z (mem_filter.mp hz).1)
      (fun z hz => he z (mem_filter.mp hz).1) (fun z hz => (mem_filter.mp hz).2)
      hd (fun z hz => ht z (mem_filter.mp hz).1)
  unfold J
  rw [sum_const,nsmul_eq_mul,pos_card]
  exact mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (sq_nonneg _)

theorem collision_count {U : Finset (SmallRow × SmallRow)}
    (hn : 0 ≤ N) (hr : 0 ≤ R) (hh : 0 ≤ H) (hp : ∀ p ∈ P, Valid p N R H)
    (hl : ∀ p ∈ P, N^2*R ≤ (den p:ℝ)) (hd : 0 ≤ D)
    (ht : ∀ p ∈ P, ((den p).natAbs.divisors.card:ℝ) ≤ D)
    (hu : ∀ p ∈ P, ((n p-u p).natAbs.divisors.card:ℝ) ≤ D)
    (hs : U ⊆ P ×ˢ P) (he : ∀ w ∈ U, cross w.1 w.2 = 0) :
    (U.card:ℝ) ≤ 128*D^4*N^2*R*H := by
  let F := fun p => P.filter fun z => cross p z = 0
  have hc : U.card ≤ (P.sigma F).card := by
    apply card_le_card_of_injOn fun w => ⟨w.1,w.2⟩
    · intro w hw
      obtain ⟨h₁,h₂⟩ := mem_product.mp (hs hw)
      exact mem_sigma.mpr ⟨h₁,mem_filter.mpr ⟨h₂,he w hw⟩⟩
    intro w _ y _ h
    exact congrArg (fun z : Σ _ : SmallRow, SmallRow => (z.1,z.2)) h
  apply (Nat.cast_le.mpr hc).trans
  rw [card_sigma,Nat.cast_sum]
  apply le_trans (b := ∑ p ∈ P, 8*(commonFactor p:ℝ)*D^2)
  · apply sum_le_sum
    intro p h
    exact collision_row (hp p h) (hl p h) (fun z hz => hp z (mem_filter.mp hz).1)
      (fun z hz => (mem_filter.mp hz).2) hd (fun z hz => ht z (mem_filter.mp hz).1)
  rw [← sum_mul,← mul_sum]
  linarith only [mul_le_mul_of_nonneg_right (content_mean hn hr hh hp hd ht hu) (sq_nonneg D)]

end SmallRow

end FactorRow
end MaynardReduction
