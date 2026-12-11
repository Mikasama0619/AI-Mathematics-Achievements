import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Prime.Basic

theorem Conjectures.Goldbach.SynthB49ErdosHeilbronnDistinctSumsetFloor : (letI := Classical.propDecidable;
∀ (p : ℕ) [Fact (Nat.Prime p)] (A : Finset (ZMod p)),
  5 ≤ p → 2 ≤ A.card →
  let S_all : Finset (ZMod p) := A.biUnion (fun a => A.image (fun b => a + b));
  let S_neq : Finset (ZMod p) := ((A.product A).filter (fun x => x.1 ≠ x.2)).image (fun x => x.1 + x.2);
  (S_all.card ≤ S_neq.card + A.card) ∧
  ((min p (2 * A.card - 3) ≤ S_neq.card ∧ p + 3 ≤ 2 * A.card) → S_neq.card = p)) := by
  intro p hp A hp5 hA2 S_all S_neq
  constructor
  · let D : Finset (ZMod p) := A.image (fun a => a + a)
    have hsub : S_all ⊆ S_neq ∪ D := by
      intro z hz
      simp only [S_all, Finset.mem_biUnion, Finset.mem_image] at hz
      rcases hz with ⟨a, ha, b, hb, rfl⟩
      simp only [Finset.mem_union, S_neq, D, Finset.mem_image, Finset.mem_filter,
        Finset.product_eq_sprod, Finset.mem_product]
      by_cases hab : a = b
      · right
        exact ⟨a, ha, by rw [hab]⟩
      · left
        exact ⟨(a, b), ⟨⟨ha, hb⟩, hab⟩, rfl⟩
    calc S_all.card ≤ (S_neq ∪ D).card := Finset.card_le_card hsub
      _ ≤ S_neq.card + D.card := Finset.card_union_le S_neq D
      _ ≤ S_neq.card + A.card := Nat.add_le_add_left Finset.card_image_le S_neq.card
  · rintro ⟨hmin, hge⟩
    have hp_le_sub : p ≤ 2 * A.card - 3 := Nat.le_sub_of_add_le hge
    have hmin_eq : min p (2 * A.card - 3) = p := min_eq_left hp_le_sub
    rw [hmin_eq] at hmin
    have hnz : NeZero p := ⟨hp.out.ne_zero⟩
    have hle : S_neq.card ≤ p := by
      calc S_neq.card ≤ Fintype.card (ZMod p) := Finset.card_le_univ S_neq
        _ = p := ZMod.card p
    exact le_antisymm hle hmin
