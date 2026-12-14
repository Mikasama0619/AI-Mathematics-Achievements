import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.SmallSquare

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

namespace SmallRow

noncomputable def d3 (a d : ℤ) (P : Finset SmallRow) (I : Finset ℤ) (Y : ℤ → Finset ℤ)
    (w : ℤ → SmallRow → ℂ) :=
  ∑ q ∈ I, ∑ y ∈ Y q, ‖∑ p ∈ P, w q p*rowTerm a d q y p‖^2

theorem d3_transfer {a d : ℤ} {S Q N R H : ℝ} {P : Finset SmallRow}
    {I : Finset ℤ} {Y : ℤ → Finset ℤ} {w : ℤ → SmallRow → ℂ}
    (hq : 0 < Q) (hs : 0 < S) (hp : ∀ p ∈ P, Valid p N R H)
    (hi : I ⊆ smoothBox Q) (hy : ∀ q ∈ I, ∀ y ∈ Y q, central S y)
    (hw : ∀ q ∈ I, ∀ p ∈ P, ‖w q p‖ ≤ 1)
    (hc : ∀ q ∈ I, ∀ p ∈ P, ∀ z ∈ P, w q p ≠ 0 → w q z ≠ 0 → IsCoprime (u p) (base z)) :
    d3 a d P I Y w ≤ ∑ v ∈ P ×ˢ P, pairMass S a d I v.1 v.2 := by
  unfold d3 pairMass
  rw [sum_comm (s := P ×ˢ P)]
  apply sum_le_sum
  intro q h
  apply le_trans (b := energyAt S a d q P (w q))
  · have hsub : Y q ⊆ smoothBox S := fun y h₀ => central_mem hs (hy q h y h₀)
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub
      (fun y _ _ => mul_nonneg (bump_bounds _).1 (sq_nonneg _)))
    apply sum_le_sum
    intro y h₀
    obtain ⟨h₁,h₂⟩ := hy q h y h₀
    rw [bump_unit ((one_le_div hs).mpr h₁) ((div_le_iff₀ hs).mpr h₂),one_mul]
  rw [energy_expand]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  rintro ⟨p,z⟩ h₀
  obtain ⟨h₁,h₂⟩ := mem_product.mp h₀
  exact correlation_le (hp p h₁) (hp z h₂) (box_pos hq (hi h)) (hw q h p h₁)
    (hw q h z h₂) (fun ha hb => ⟨hc q h p h₁ z h₂ ha hb,hc q h z h₂ p h₁ hb ha⟩) S a d

theorem d3_budget {e : ℝ} (he : 0 < e) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a d : ℤ} {S Q N R H X : ℝ} {P : Finset SmallRow}
      {I : Finset ℤ} {Y : ℤ → Finset ℤ} {w : ℤ → SmallRow → ℂ},
      1 ≤ Q → 1 ≤ N → 1 ≤ R → 0 ≤ H → 1 ≤ S → S ≤ 4*Q*R → a ≠ 0 →
      64*(a.natAbs:ℝ)*H*N^3*R ≤ X → (6*N*R*√Q)^2 ≤ X →
      (∀ p ∈ P, Valid p N R H) → (∀ p ∈ P, N^2*R ≤ (den p:ℝ)) →
      I ⊆ smoothBox Q → (∀ q ∈ I, ∀ y ∈ Y q, central S y) →
      (∀ q ∈ I, ∀ p ∈ P, ‖w q p‖ ≤ 1) →
      (∀ q ∈ I, ∀ p ∈ P, ∀ z ∈ P, w q p ≠ 0 → w q z ≠ 0 → IsCoprime (u p) (base z)) →
      ∀ {E x : ℝ}, 0 < E → 0 < x →
      X^e*H*x ≤ Q^2*R^2*N*E → X^e*H^2*x^2 ≤ Q^4*R^4*N^2*E →
      Q^2*R*E^6 ≤ x*N → N^6*Q^7*R^8*E^12 ≤ x^4 →
      d3 a d P I Y w ≤ C*(N^4*Q^2*R^3/E^5) := by
  obtain ⟨C,hC,h⟩ := d4_budget he
  refine ⟨C,hC,?_⟩
  intro a d S Q N R H X P I Y w hq hn hr hh hs hu ha hx hz hp hl hi hy hw hc E x hE hX
    h₁ h₂ h₃ h₄
  apply (d3_transfer (by linarith : 0 < Q) (by linarith : 0 < S) hp hi hy hw hc).trans
  exact h (I := fun _ _ => I) hq hn hr hh hs hu ha hx hz hp hl (Subset.refl _) (fun _ _ => hi)
    hE hX h₁ h₂ h₃ h₄

end SmallRow

end FactorRow
end MaynardReduction
