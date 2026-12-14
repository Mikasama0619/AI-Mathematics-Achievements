import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PhaseException

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

variable {a : ℤ} {D : ℕ} {P : Finset Point} {L H U K V : Finset ℤ}

theorem phase_population (ha : a ≠ 0) (hg : ∀ p ∈ P, p.1.Good)
    (hh : ∀ p ∈ P, p.2.1 ≠ 0 ∧ p.2.2 ≠ 0)
    (hb : ∀ p ∈ P, label a p ∈ L ∧ p.2.1 ∈ H ∧ p.1.Ranges U K V)
    (hd : ∀ p ∈ P, (defect a p).natAbs.divisors.card ≤ D)
    (ht : ∀ p ∈ P, (residueTail a p).natAbs.divisors.card ≤ D) :
    P.card ≤ (L.card*V.card*H.card*K.card^2 +
      L.card*V.card*H.card*K.card*U.card*(D*2))*D := by
  let F := fun p => defect a p = 0
  let A := P.filter F
  let B := P.filter fun p => ¬ F p
  have hs : B ⊆ P := filter_subset _ _
  have hi : B.image (fun p => (label a p,outerKey p)) ⊆ L ×ˢ V ×ˢ H ×ˢ K ×ˢ U := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    obtain ⟨hl,h₁,hr⟩ := hb p (hs hp)
    exact mem_product.mpr ⟨hl,mem_product.mpr ⟨hr.q,mem_product.mpr ⟨h₁,
      mem_product.mpr ⟨hr.k,hr.m⟩⟩⟩⟩
  have he : (L ×ˢ V ×ˢ H ×ˢ K ×ˢ U).card = L.card*V.card*H.card*K.card*U.card := by
    simp only [card_product]; ring
  have hu : A ∪ B = P := filter_union_filter_not_eq _ _
  apply (tail_count ha hg (fun p h => (hh p h).2) ht).trans
  apply Nat.mul_le_mul_right
  rw [← hu,image_union]
  apply (card_union_le _ _).trans
  apply Nat.add_le_add
  · have hA : A ⊆ P := filter_subset _ _
    exact exceptional_count ha (fun p h => hg p (hA h)) (fun p h => (hh p (hA h)).1)
      (fun p h => hb p (hA h)) (fun _ h => (mem_filter.mp h).2)
  apply (regular_count (a := a) (P := B) (fun _ h => (mem_filter.mp h).2)
    (fun p h => hd p (hs h))).trans
  exact Nat.mul_le_mul_right _ ((card_le_card hi).trans_eq he)

theorem phase_height {X : ℕ} {p : Point} (hx : 2 ≤ X) (ha : a.natAbs ≤ X)
    (hp : Height X p.1) (hh : p.2.1.natAbs ≤ X) (hl : (label a p).natAbs ≤ X^6) :
    (defect a p).natAbs ≤ (X^2)^4 ∧ (residueTail a p).natAbs ≤ (X^2)^4 := by
  have h₁ : (initialProd p).natAbs ≤ X^3 := by
    simp only [initialProd,Int.natAbs_mul]
    rw [show X^3 = X*X*X by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul hh hp.k) hp.m
  have h₂ (m : ℤ) (hm : m.natAbs ≤ X) :
      (a*initialProd p*m-label a p).natAbs ≤ (X^2)^4 := by
    apply (Int.natAbs_sub_le _ _).trans
    rw [Int.natAbs_mul,Int.natAbs_mul]
    apply (Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul ha h₁) hm) hl).trans
    have h₃ : X^5 ≤ X^6 := Nat.pow_le_pow_right (by omega) (by decide)
    have h₄ : X^7 ≤ X^8 := Nat.pow_le_pow_right (by omega) (by decide)
    linarith only [h₃,h₄,Nat.mul_le_mul_right (X^6) hx]
  exact ⟨h₂ _ hp.m,h₂ _ hp.v⟩

end FactorRow
end MaynardReduction
