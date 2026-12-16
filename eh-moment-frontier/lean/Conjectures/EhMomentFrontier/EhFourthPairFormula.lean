import Mathlib

theorem Conjectures.EhMomentFrontier.EhFourthPairFormula : (by
  classical
  exact ∀ (s : Finset ℕ) (f : ℕ → ℝ), 0 < s.card →
    let A := (s.card:ℝ)
    (∑ i ∈ s, f i ^ 4) = (∑ i ∈ s, f i^2)^2 / A +
      (∑ i ∈ s, ∑ j ∈ s, (f i^2-f j^2)^2) / (2*A)) := by
  intro s f hs
  let A : ℝ := s.card
  let a : ℕ → ℝ := fun i => f i ^ 2
  let u : ℝ := ∑ i ∈ s, a i
  let v : ℝ := ∑ i ∈ s, a i ^ 2
  change (∑ i ∈ s, f i ^ 4) = u ^ 2 / A +
    (∑ i ∈ s, ∑ j ∈ s, (a i - a j) ^ 2) / (2 * A)
  have hA : A ≠ 0 := by
    change (s.card : ℝ) ≠ 0
    exact_mod_cast (ne_of_gt hs)
  have hexpand (x y : ℝ) :
      (x - y) ^ 2 = x ^ 2 - (2 * y) * x + y ^ 2 := by ring
  have hrow (y : ℝ) :
      (∑ i ∈ s, (a i - y) ^ 2) = v - (2 * y) * u + A * y ^ 2 := by
    simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [← Finset.mul_sum s a (2 * y)] <;>
      simp only [Finset.sum_const, nsmul_eq_mul, A, u, v]
  have hinner (i : ℕ) :
      (∑ j ∈ s, (a i - a j) ^ 2) = v - (2 * u) * a i + A * a i ^ 2 := by
    calc
      _ = ∑ j ∈ s, (a j - a i) ^ 2 := by
        refine Finset.sum_congr rfl ?_
        intro j _
        ring
      _ = v - (2 * a i) * u + A * a i ^ 2 := hrow (a i)
      _ = _ := by ring
  have hpairs :
      (∑ i ∈ s, ∑ j ∈ s, (a i - a j) ^ 2) =
        A * v - (2 * u) * u + A * v := by
    simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [← Finset.mul_sum s a (2 * u),
      ← Finset.mul_sum s (fun i => a i ^ 2) A] <;>
      simp only [Finset.sum_const, nsmul_eq_mul, A, u, v]
  have hv : (∑ i ∈ s, f i ^ 4) = v := by
    change (∑ i ∈ s, f i ^ 4) = ∑ i ∈ s, (f i ^ 2) ^ 2
    refine Finset.sum_congr rfl ?_
    intro i _
    ring
  rw [hv, hpairs]
  field_simp [hA] <;> ring
