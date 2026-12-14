import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PhaseFibers

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

variable {a : ℤ} {P : Finset Point} {L H U K V : Finset ℤ}

theorem defect_square {p : Point} (he : defect a p = 0) :
    a*p.2.1*p.1.k*p.1.m^2 = label a p := by
  rw [← sub_eq_zero.mp (show a*initialProd p*p.1.m-label a p = 0 from he)]
  unfold initialProd
  ring

theorem exceptional_count (ha : a ≠ 0) (hg : ∀ p ∈ P, p.1.Good)
    (hh : ∀ p ∈ P, p.2.1 ≠ 0)
    (hb : ∀ p ∈ P, label a p ∈ L ∧ p.2.1 ∈ H ∧ p.1.Ranges U K V)
    (he : ∀ p ∈ P, defect a p = 0) :
    (P.image (phaseIndex a)).card ≤ L.card*V.card*H.card*K.card^2 := by
  let A := L ×ˢ V ×ˢ H ×ˢ K ×ˢ K
  have hA : A.card = L.card*V.card*H.card*K.card^2 := by
    simp only [A,card_product]
    ring
  rw [← hA]
  apply card_le_card_of_injOn fun z => (z.1.1,z.1.2.1,z.1.2.2.1,z.1.2.2.2.1,z.2)
  · intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    obtain ⟨hl,h₁,hr⟩ := hb p hp
    exact mem_product.mpr ⟨hl,mem_product.mpr ⟨hr.q,mem_product.mpr ⟨h₁,
      mem_product.mpr ⟨hr.k,hr.j⟩⟩⟩⟩
  intro x hx y hy h
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  simp only [phaseIndex,outerKey,Prod.mk.injEq] at h ⊢
  obtain ⟨hl,hq,h₁,hk,hj⟩ := h
  have hs := defect_square (he p hp)
  rw [hl,← defect_square (he z hz),h₁,hk] at hs
  have hm := mul_left_cancel₀ (mul_ne_zero (mul_ne_zero ha (hh z hz)) (hg z hz).k) hs
  have h₀ : p.1.m = z.1.m := by
    nlinarith only [hm,(hg p hp).m,(hg z hz).m]
  exact ⟨⟨hl,hq,h₁,hk,h₀⟩,hj⟩

end FactorRow
end MaynardReduction
