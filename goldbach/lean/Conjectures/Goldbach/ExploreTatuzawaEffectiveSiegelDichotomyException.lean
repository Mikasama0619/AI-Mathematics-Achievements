import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

theorem Conjectures.Goldbach.ExploreTatuzawaEffectiveSiegelDichotomyException : (letI := Classical.propDecidable;
∀ (Q_set : Finset ℕ) (q_star : ℕ) (L : ℕ → ℝ) (c_eps ε : ℝ), (∀ q ∈ Q_set, q ≠ q_star → c_eps * (q : ℝ) ^ (-ε) ≤ L q) → let Q_reg := Q_set.erase q_star; let Q_exc := Q_set.filter (fun q => q = q_star); Q_exc.card ≤ 1 ∧ Q_set.card = Q_reg.card + Q_exc.card ∧ c_eps * Finset.sum Q_reg (fun q => (q : ℝ) ^ (-ε)) ≤ Finset.sum Q_reg L) := by
  letI := Classical.propDecidable
  intro Q_set q_star L c_eps ε hL Q_reg Q_exc
  have hsum :
      c_eps * Finset.sum Q_reg (fun q => (q : ℝ) ^ (-ε)) ≤ Finset.sum Q_reg L := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro q hq
    rcases Finset.mem_erase.mp hq with ⟨hne, hmem⟩
    exact hL q hmem hne
  by_cases hmem : q_star ∈ Q_set
  · have hexc : Q_exc = {q_star} := by
      ext x
      simp only [Q_exc, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · exact fun h => h.2
      · intro hx
        subst hx
        exact ⟨hmem, rfl⟩
    have hcard_exc : Q_exc.card = 1 := by
      rw [hexc]
      simp
    refine ⟨?_, ?_, hsum⟩
    · rw [hcard_exc]
    · rw [hcard_exc]
      exact (Finset.card_erase_add_one hmem).symm
  · have hexc : Q_exc = ∅ := by
      ext x
      simp only [Q_exc, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hx heq
      subst heq
      exact hmem hx
    have hcard_exc : Q_exc.card = 0 := by
      rw [hexc]
      simp
    have herase : Q_reg = Q_set := Finset.erase_eq_of_notMem hmem
    refine ⟨?_, ?_, hsum⟩
    · rw [hcard_exc]
      exact Nat.zero_le 1
    · rw [hcard_exc, herase, Nat.add_zero]
