import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.StripInject

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

theorem real_fibre {α β : Type*} [DecidableEq β] {S : Finset α} {f : α → β}
    {I : Finset β} {B : ℝ} (hb : 0 ≤ B) (hf : ∀ p ∈ S, f p ∈ I)
    (h : ∀ p ∈ S, ((S.filter fun z => f z = f p).card:ℝ) ≤ B) :
    (S.card:ℝ) ≤ I.card*B := by
  have hc : S.card ≤ (S.image f).card * ⌊B⌋₊ :=
    fibre_bound (fun p hp => Nat.le_floor (h p hp))
  apply (Nat.cast_le.mpr hc).trans
  rw [Nat.cast_mul]
  exact mul_le_mul (Nat.cast_le.mpr (card_le_card (image_subset_iff.mpr hf)))
    (Nat.floor_le hb) (by positivity) (by positivity)

theorem product_packing {α : Type*} {P : Finset α} {K : Finset ℤ} {D : ℕ} {Y : ℝ}
    (k u : α → ℤ) (hy : 0 ≤ Y) (hk : ∀ p ∈ P, k p ∈ K)
    (hi : ∀ p ∈ P, ∀ z ∈ P, k p = k z → u p = u z → p = z)
    (hn : ∀ p ∈ P, k p ≠ 0)
    (hu : ∀ p ∈ P, ((k p*u p).natAbs:ℝ) ≤ Y)
    (hd : ∀ d : ℕ, (d:ℝ) ≤ Y → d.divisors.card ≤ D) :
    (P.card:ℝ) ≤ K.card+4*Y*D := by
  classical
  let A := P.filter fun p => u p = 0
  let B := P.filter fun p => ¬ u p = 0
  let f := fun p => k p*u p
  have ha : A.card ≤ K.card := by
    apply card_le_card_of_injOn k (fun p hp => hk p (mem_filter.mp hp).1)
    intro p hp z hz he
    exact hi p (mem_filter.mp hp).1 z (mem_filter.mp hz).1 he
      ((mem_filter.mp hp).2.trans (mem_filter.mp hz).2.symm)
  have hf (p) (hp : p ∈ B) : f p ≠ 0 :=
    mul_ne_zero (hn p (mem_filter.mp hp).1) (mem_filter.mp hp).2
  have hm : ((B.image f).card:ℝ) ≤ 2*Y := by
    apply signed_upper hy
    · intro hz
      obtain ⟨p,hp,he⟩ := mem_image.mp hz
      exact hf p hp he
    intro w hw
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hw
    exact hu p (mem_filter.mp hp).1
  have hc : B.card ≤ (B.image f).card*(D*2) := by
    apply fibre_bound
    intro p hp
    let I := (f p).natAbs.divisors ×ˢ (univ : Finset Bool)
    have hI : I.card ≤ D*2 := by
      unfold I
      rw [card_product,card_univ,Fintype.card_bool]
      exact Nat.mul_le_mul_right _ (hd _ (hu p (mem_filter.mp hp).1))
    apply le_trans _ hI
    apply card_le_card_of_injOn fun z => ((k z).natAbs,decide (0 ≤ k z))
    · intro z hz
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hz
      unfold I
      rw [← h₂]
      exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr
        (dvd_mul_right _ _),Int.natAbs_ne_zero.mpr (hf z h₁)⟩,mem_univ _⟩
    intro z hz w hw he
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hz
    obtain ⟨h₃,h₄⟩ := mem_filter.mp hw
    simp only [Prod.mk.injEq,decide_eq_decide] at he
    have he' : k z = k w := by omega
    have he'' := h₂.trans h₄.symm
    unfold f at he''
    rw [he'] at he''
    exact hi z (mem_filter.mp h₁).1 w (mem_filter.mp h₃).1 he'
      (mul_left_cancel₀ (hn w (mem_filter.mp h₃).1) he'')
  have he : A.card+B.card = P.card := card_filter_add_card_filter_not (fun p => u p = 0)
  rw [← he,Nat.cast_add]
  apply add_le_add (Nat.cast_le.mpr ha)
  apply (Nat.cast_le.mpr hc).trans
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hm (by positivity : (0:ℝ) ≤ D)]

end FactorRow
end MaynardReduction
