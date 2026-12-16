import Mathlib

theorem Conjectures.EhMomentFrontier.EhShellMaxMoment : (by
  classical
  exact ∀ {ι κ : Type*} (qs : Finset ι) (classes : ι → Finset κ)
  (hclasses : ∀ q, (classes q).Nonempty) (d : ι → κ → ℝ) (p : ℝ), 1 ≤ p →
  (∑ q ∈ qs, (classes q).sup' (hclasses q) (fun a => |d q a|))^p ≤
    (qs.card:ℝ)^(p-1) * ∑ q ∈ qs, ∑ a ∈ classes q, |d q a|^p) := by
  classical
  intro ι κ qs classes hclasses d p hp
  let m (q : ι) := (classes q).sup' (hclasses q) (fun a => |d q a|)
  have hmax (q : ι) : ∃ a ∈ classes q, m q = |d q a| :=
    Finset.exists_mem_eq_sup' (hclasses q) (fun a => |d q a|)
  have hn (q : ι) : 0 ≤ m q := by
    obtain ⟨a, _, ha⟩ := hmax q
    rw [ha]
    exact abs_nonneg _
  have hr (q : ι) : m q ^ p ≤ ∑ a ∈ classes q, |d q a| ^ p := by
    obtain ⟨a, ha, hma⟩ := hmax q
    rw [hma]
    exact Finset.single_le_sum (fun b _ => Real.rpow_nonneg (abs_nonneg (d q b)) p) ha
  change (∑ q ∈ qs, m q)^p ≤ (qs.card:ℝ)^(p-1) * ∑ q ∈ qs, ∑ a ∈ classes q, |d q a|^p
  refine (Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg qs hp (fun q _ => hn q)).trans ?_
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun q _ => hr q))
    (Real.rpow_nonneg (Nat.cast_nonneg qs.card) _)
