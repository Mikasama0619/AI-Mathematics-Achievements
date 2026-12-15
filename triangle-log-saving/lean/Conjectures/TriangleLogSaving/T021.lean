import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

open MeasureTheory Set

theorem Conjectures.TriangleLogSaving.T021 : (∀ (X h : ℝ), 0 < X → 0 < h →
  (∀ u v : ℝ,
    ∫ y in Set.Icc X (2 * X),
      (if y < u ∧ u ≤ y + h then (1 : ℝ) else 0) *
      (if y < v ∧ v ≤ y + h then (1 : ℝ) else 0)
    = max 0 (min (2 * X) (min u v) - max X (max (u - h) (v - h)))) ∧
  (∀ (n : ℕ) (u c : Fin n → ℝ),
    ∫ y in Set.Icc X (2 * X),
      (∑ i : Fin n, if y < u i ∧ u i ≤ y + h then c i else 0) ^ 2
    = ∑ i : Fin n, ∑ j : Fin n,
        c i * c j * max 0 (min (2 * X) (min (u i) (u j)) - max X (max (u i - h) (u j - h))))) := by
  intro X h _ _
  let g : ℝ → ℝ → ℝ → ℝ := fun u a y => if y < u ∧ u ≤ y + h then a else 0
  have hg (u v a b y : ℝ) :
      g u a y * g v b y =
        (Ico (max (u - h) (v - h)) (min u v)).indicator (fun _ => a * b) y := by
    have hm :
        y ∈ Ico (max (u - h) (v - h)) (min u v) ↔
          (y < u ∧ u ≤ y + h) ∧ (y < v ∧ v ≤ y + h) := by
      simp only [mem_Ico, max_le_iff, lt_min_iff, sub_le_iff_le_add]
      grind
    simp only [g, indicator_apply, hm]
    split_ifs <;> simp_all
  have eval (u v a b : ℝ) :
      (∫ y in Icc X (2 * X), g u a y * g v b y) =
        a * b * max 0 (min (2 * X) (min u v) - max X (max (u - h) (v - h))) := by
    rw [setIntegral_congr_set (Ico_ae_eq_Icc (μ := volume)).symm]
    simp_rw [hg]
    rw [setIntegral_indicator measurableSet_Ico, Ico_inter_Ico, setIntegral_const,
      Real.volume_real_Ico]
    simp only [smul_eq_mul]
    rw [max_comm _ 0, mul_comm]
  refine ⟨fun u v => ?_, ?_⟩
  · simpa only [g, one_mul] using eval u v 1 1
  · intro n u c
    change (∫ y in Icc X (2 * X), (∑ i : Fin n, g (u i) (c i) y) ^ 2) = _
    have hi (i j : Fin n) :
        Integrable (fun y => g (u i) (c i) y * g (u j) (c j) y)
          (volume.restrict (Icc X (2 * X))) := by
      simp_rw [hg]
      exact (integrable_const _).indicator measurableSet_Ico
    simp_rw [pow_two, Fintype.sum_mul_sum]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ (fun j _ => hi i j)]
    exact Finset.sum_congr rfl (fun j _ => eval (u i) (u j) (c i) (c j))

