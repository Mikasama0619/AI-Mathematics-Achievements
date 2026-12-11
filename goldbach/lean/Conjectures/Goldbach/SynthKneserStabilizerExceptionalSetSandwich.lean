import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.SynthKneserStabilizerExceptionalSetSandwich : (letI := Classical.propDecidable;
∀ {G : Type} [AddCommGroup G] [Fintype G] (A B : Finset G) (H : AddSubgroup G), let S : Finset G := A.biUnion (fun a => B.image (fun b => a + b)); (∀ h ∈ H, ∀ s ∈ S, h + s ∈ S) → A.card + B.card ≤ S.card + Fintype.card H → S = Finset.univ ∨ (Fintype.card H ≤ (Finset.univ \ S).card ∧ (Finset.univ \ S).card + (A.card + B.card) ≤ Fintype.card G + Fintype.card H ∧ A.card + B.card ≤ Fintype.card G)) := by
  classical
  intro G _ _ A B H S hstab hkneser
  by_cases hS : S = Finset.univ
  · exact Or.inl hS
  · right
    have hex : ∃ x : G, x ∉ S := by
      by_contra hall
      apply hS
      ext x
      simp only [Finset.mem_univ, iff_true]
      by_contra hx
      exact hall ⟨x, hx⟩
    rcases hex with ⟨x, hx⟩
    let f : H → G := fun h => x - h.1
    have hfinj : Function.Injective f := by
      intro h1 h2 heq
      apply Subtype.ext
      exact sub_right_inj.mp heq
    have hsub : (Finset.univ : Finset H).image f ⊆ Finset.univ \ S := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨h, _, rfl⟩
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ _, ?_⟩
      intro hmem
      have hxs : h.1 + (x - h.1) ∈ S := hstab h.1 h.2 (x - h.1) hmem
      have heq : h.1 + (x - h.1) = x := by rw [add_sub_cancel]
      rw [heq] at hxs
      exact hx hxs
    have hcardH : Fintype.card H ≤ (Finset.univ \ S).card := by
      calc Fintype.card H = (Finset.univ : Finset H).card := rfl
        _ = ((Finset.univ : Finset H).image f).card := (Finset.card_image_of_injective _ hfinj).symm
        _ ≤ (Finset.univ \ S).card := Finset.card_le_card hsub
    have hcomp : (Finset.univ \ S).card + S.card = Fintype.card G := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
      simpa [Finset.card_univ] using h1
    refine ⟨hcardH, by linarith, by linarith⟩
