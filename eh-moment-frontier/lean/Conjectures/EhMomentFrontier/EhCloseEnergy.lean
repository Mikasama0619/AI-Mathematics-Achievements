import Mathlib

theorem Conjectures.EhMomentFrontier.EhCloseEnergy : (by
  classical
  exact ∀ (S : Finset ℕ) (H : ℕ) (z : ℕ → ℝ),
      let close := fun (H i j : ℕ) => i ≤ j+H ∧ j ≤ i+H
      let distant := fun (S : Finset ℕ) (H : ℕ) (z : ℕ → ℝ) =>
        ∑ i ∈ S, ∑ j ∈ S, if close H i j then 0 else z i*z j
      (∑ i ∈ S, z i)^2 ≤ distant S H z +
        (2*(H:ℝ)+1)*∑ i ∈ S, z i^2) := by
  intro S H z
  let nearSq := fun i j : ℕ => if i ≤ j+H ∧ j ≤ i+H then (z i)^2 else 0
  let farTerm := fun i j : ℕ => if i ≤ j+H ∧ j ≤ i+H then 0 else z i*z j
  have hcount (i : ℕ) :
      (S.filter (fun j => i ≤ j+H ∧ j ≤ i+H)).card ≤ 2*H+1 := by
    have hsub : S.filter (fun j => i ≤ j+H ∧ j ≤ i+H) ⊆
        Finset.Icc (i-H) (i+H) := by
      intro j hj
      obtain ⟨_, hij, hji⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_Icc.mpr ⟨by omega, hji⟩
    refine (Finset.card_le_card hsub).trans ?_
    rw [Nat.card_Icc]
    omega
  have hnear : (∑ i ∈ S, ∑ j ∈ S, nearSq i j) ≤
      (2*(H:ℝ)+1) * ∑ i ∈ S, (z i)^2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro i hi
    change (∑ j ∈ S, if i ≤ j+H ∧ j ≤ i+H then (z i)^2 else 0) ≤
      (2*(H:ℝ)+1) * (z i)^2
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg (z i))
    exact_mod_cast hcount i
  have hswap : (∑ i ∈ S, ∑ j ∈ S, nearSq j i) =
      ∑ i ∈ S, ∑ j ∈ S, nearSq i j :=
    Finset.sum_comm (s := S) (t := S) (f := fun i j => nearSq j i)
  have htotal : 2 * (∑ i ∈ S, z i)^2 ≤
      2 * (∑ i ∈ S, ∑ j ∈ S, farTerm i j) +
      (∑ i ∈ S, ∑ j ∈ S, nearSq i j) + (∑ i ∈ S, ∑ j ∈ S, nearSq j i) := by
    rw [sq, Finset.sum_mul_sum]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum ?_
    intro i hi
    refine Finset.sum_le_sum ?_
    intro j hj
    by_cases h : i ≤ j+H ∧ j ≤ i+H
    · have h' : j ≤ i+H ∧ i ≤ j+H := ⟨h.2, h.1⟩
      simp only [nearSq, farTerm, if_pos h, if_pos h']
      nlinarith only [sq_nonneg (z i - z j)]
    · have h' : ¬ (j ≤ i+H ∧ i ≤ j+H) := fun e => h ⟨e.2, e.1⟩
      simp only [nearSq, farTerm, if_neg h, if_neg h', add_zero, le_refl]
  rw [hswap] at htotal
  change (∑ i ∈ S, z i)^2 ≤ (∑ i ∈ S, ∑ j ∈ S, farTerm i j) +
    (2*(H:ℝ)+1) * ∑ i ∈ S, (z i)^2
  linarith only [hnear, htotal]
