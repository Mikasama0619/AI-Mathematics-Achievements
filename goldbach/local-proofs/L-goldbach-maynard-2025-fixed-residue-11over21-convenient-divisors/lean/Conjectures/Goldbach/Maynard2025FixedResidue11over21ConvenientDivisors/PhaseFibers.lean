import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PhaseIndex

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

variable {a : ℤ} {P : Finset Point} {D : ℕ}

theorem tail_count (ha : a ≠ 0) (hg : ∀ p ∈ P, p.1.Good)
    (hh : ∀ p ∈ P, p.2.2 ≠ 0)
    (hd : ∀ p ∈ P, (residueTail a p).natAbs.divisors.card ≤ D) :
    P.card ≤ (P.image (phaseIndex a)).card*D := by
  apply fibre_bound
  intro z hz
  apply le_trans _ (hd z hz)
  apply card_le_card_of_injOn fun p => p.1.n.natAbs
  · intro p hp
    obtain ⟨h₀,he⟩ := mem_filter.mp hp
    unfold phaseIndex at he
    obtain ⟨h₁,hj⟩ := Prod.mk.inj he
    obtain ⟨hl,ho⟩ := Prod.mk.inj h₁
    have hi : innerKey p = innerKey z := Prod.ext ho hj
    have hu : residueTail a p = residueTail a z := by
      rw [residueTail,residueTail,initialProd_eq ho,v_eq hi,hl]
    rw [← hu,tail_identity]
    have hv := hg p h₀
    exact Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _),
      Int.natAbs_ne_zero.mpr (mul_ne_zero ha (mul_ne_zero
        (mul_ne_zero (mul_ne_zero (hh p h₀) hv.j) hv.n.ne') hv.u.ne'))⟩
  intro p hp y hy he
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
  obtain ⟨h₃,h₄⟩ := mem_filter.mp hy
  exact phase_recover ha (hg p h₁) (hg y h₃) (h₂.trans h₄.symm) he

theorem regular_count (hne : ∀ p ∈ P, defect a p ≠ 0)
    (hd : ∀ p ∈ P, (defect a p).natAbs.divisors.card ≤ D) :
    (P.image (phaseIndex a)).card ≤
      (P.image fun p => (label a p,outerKey p)).card*(D*2) := by
  have hi : (P.image (phaseIndex a)).image Prod.fst =
      P.image fun p => (label a p,outerKey p) := by rw [image_image]; rfl
  rw [← hi]
  apply fibre_bound
  intro key hk
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hk
  let T := (defect a z).natAbs.divisors ×ˢ (univ : Finset Bool)
  have ht : T.card ≤ D*2 := by
    simp only [T,card_product,card_univ,Fintype.card_bool]
    exact Nat.mul_le_mul_right _ (hd z hz)
  apply le_trans _ ht
  apply card_le_card_of_injOn fun p => (p.2.natAbs,decide (0 ≤ p.2))
  · intro w hw
    obtain ⟨hs,he⟩ := mem_filter.mp hw
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hs
    change (label a p,outerKey p) = (label a z,outerKey z) at he
    obtain ⟨hl,ho⟩ := Prod.mk.inj he
    have hm := (show p.1.m = z.1.m from congrArg (fun k => k.2.2.2) ho)
    have hv : defect a p = defect a z := by
      rw [defect,defect,initialProd_eq ho,hl,hm]
    have hj := defect_dvd a p
    rw [hv] at hj
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr hj,
      Int.natAbs_ne_zero.mpr (hne z hz)⟩,mem_univ _⟩
  intro x hx y hy hn
  apply Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  simp only [Prod.mk.injEq,decide_eq_decide] at hn
  omega

end FactorRow
end MaynardReduction
