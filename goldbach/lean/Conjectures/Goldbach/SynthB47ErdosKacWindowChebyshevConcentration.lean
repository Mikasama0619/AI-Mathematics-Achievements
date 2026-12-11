import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

theorem Conjectures.Goldbach.SynthB47ErdosKacWindowChebyshevConcentration : (letI := Classical.propDecidable;
∀ (N : ℕ) (L C_TK lam : ℝ),
  1 ≤ N → 0 < L → 0 < C_TK → 0 < lam →
  (Finset.sum (Finset.Icc 1 N) (fun n => ((n.primeFactors.card : ℝ) - L) ^ 2) ≤ C_TK * (N : ℝ) * L) →
  let tail : Finset ℕ := (Finset.Icc 1 N).filter (fun n => lam * Real.sqrt L ≤ |(n.primeFactors.card : ℝ) - L|);
  let central : Finset ℕ := (Finset.Icc 1 N).filter (fun n => |(n.primeFactors.card : ℝ) - L| < Real.sqrt (2 * C_TK) * Real.sqrt L);
  ((tail.card : ℝ) ≤ (C_TK / lam ^ 2) * (N : ℝ)) ∧
  ((N : ℝ) / 2 ≤ (central.card : ℝ))) := by
  classical
  intro N L C_TK lam hN hL hCTK hlam hvar tail central
  have hmarkov : ∀ t : ℝ, 0 < t →
      (((Finset.Icc 1 N).filter (fun n => t * Real.sqrt L ≤ |(n.primeFactors.card : ℝ) - L|)).card : ℝ) ≤
        (C_TK / t ^ 2) * (N : ℝ) := by
    intro t ht
    let S := (Finset.Icc 1 N).filter (fun n => t * Real.sqrt L ≤ |(n.primeFactors.card : ℝ) - L|)
    have hsum_ge : (S.card : ℝ) * (t ^ 2 * L) ≤
        Finset.sum S (fun n => ((n.primeFactors.card : ℝ) - L) ^ 2) := by
      calc (S.card : ℝ) * (t ^ 2 * L)
          = Finset.sum S (fun _ => t ^ 2 * L) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ Finset.sum S (fun n => ((n.primeFactors.card : ℝ) - L) ^ 2) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hmem : t * Real.sqrt L ≤ |(n.primeFactors.card : ℝ) - L| := (Finset.mem_filter.mp hn).2
            have hsq := pow_le_pow_left₀ (by positivity) hmem 2
            rw [mul_pow, Real.sq_sqrt (le_of_lt hL), sq_abs] at hsq
            exact hsq
    have hsub_le : Finset.sum S (fun n => ((n.primeFactors.card : ℝ) - L) ^ 2) ≤
        Finset.sum (Finset.Icc 1 N) (fun n => ((n.primeFactors.card : ℝ) - L) ^ 2) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    have hprod : (S.card : ℝ) * (t ^ 2 * L) ≤ C_TK * (N : ℝ) * L :=
      le_trans hsum_ge (le_trans hsub_le hvar)
    have ht2L_pos : 0 < t ^ 2 * L := by positivity
    have hdiv := (le_div_iff₀ ht2L_pos).mpr hprod
    have heq : C_TK * (N : ℝ) * L / (t ^ 2 * L) = (C_TK / t ^ 2) * (N : ℝ) := by
      field_simp
    rw [heq] at hdiv
    exact hdiv
  refine ⟨?_, ?_⟩
  · have htail_eq : tail = (Finset.Icc 1 N).filter (fun n => lam * Real.sqrt L ≤ |(n.primeFactors.card : ℝ) - L|) := by
      ext n
      simp [tail]
    rw [htail_eq]
    exact hmarkov lam hlam
  · let bad := (Finset.Icc 1 N).filter (fun n => Real.sqrt (2 * C_TK) * Real.sqrt L ≤ |(n.primeFactors.card : ℝ) - L|)
    have hbad_le : (bad.card : ℝ) ≤ (N : ℝ) / 2 := by
      have h1 := hmarkov (Real.sqrt (2 * C_TK)) (by positivity)
      have hsq2 : (Real.sqrt (2 * C_TK)) ^ 2 = 2 * C_TK := Real.sq_sqrt (by linarith)
      rw [hsq2] at h1
      have heq : (C_TK / (2 * C_TK)) * (N : ℝ) = (N : ℝ) / 2 := by
        field_simp
      rw [heq] at h1
      exact h1
    have hdisj : Disjoint central bad := by
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      have h1 : |(n.primeFactors.card : ℝ) - L| < Real.sqrt (2 * C_TK) * Real.sqrt L :=
        (Finset.mem_filter.mp hn1).2
      have h2 : Real.sqrt (2 * C_TK) * Real.sqrt L ≤ |(n.primeFactors.card : ℝ) - L| :=
        (Finset.mem_filter.mp hn2).2
      linarith
    have hunion : central ∪ bad = Finset.Icc 1 N := by
      ext n
      simp only [Finset.mem_union, central, bad, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases hlt : |(n.primeFactors.card : ℝ) - L| < Real.sqrt (2 * C_TK) * Real.sqrt L
        · exact Or.inl ⟨h, hlt⟩
        · exact Or.inr ⟨h, not_lt.mp hlt⟩
    have hcard_sum : central.card + bad.card = N := by
      have h1 := Finset.card_union_of_disjoint hdisj
      rw [hunion] at h1
      have h2 : (Finset.Icc 1 N).card = N := by simp
      linarith
    have hcard_sumR : (central.card : ℝ) + (bad.card : ℝ) = (N : ℝ) := by exact_mod_cast hcard_sum
    linarith
