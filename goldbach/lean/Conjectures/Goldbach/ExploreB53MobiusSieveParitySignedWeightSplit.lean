import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.ExploreB53MobiusSieveParitySignedWeightSplit : (letI := Classical.propDecidable;
∀ {α : Type} (A : Finset α) (w : α → ℝ) (P : α → Prop) (delta : ℝ),
  (∀ x ∈ A, 0 ≤ w x) → 0 < delta → delta ≤ 1 →
  let Wpos : ℝ := (A.filter P).sum w
  let Wneg : ℝ := (A.filter (fun x => ¬ P x)).sum w
  let W : ℝ := Wpos + Wneg
  let D : ℝ := Wpos - Wneg
  (W = A.sum w) ∧
  (Wpos = (W + D) / 2 ∧ Wneg = (W - D) / 2) ∧
  (0 < Wpos ↔ -W < D) ∧
  (delta * W ≤ Wpos ↔ (2 * delta - 1) * W ≤ D)) := by
  intro α A w P delta _ _ _ Wpos Wneg W D
  have hW : W = A.sum w := by
    classical
    dsimp only [W, Wpos, Wneg]
    convert Finset.sum_filter_add_sum_filter_not A P w using 2
    exact Finset.sum_congr (by ext x; simp) (fun _ _ => rfl)
  refine ⟨hW, ?_, ?_, ?_⟩
  · constructor <;> dsimp only [W, D] <;> linarith
  · constructor <;> intro h <;> dsimp only [W, D] at * <;> linarith
  · constructor <;> intro h <;> dsimp only [W, D] at * <;> linarith
