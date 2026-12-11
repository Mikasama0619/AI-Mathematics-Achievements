import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.SynthB53HardyLittlewoodSingularSeriesFactorAmplification : (letI := Classical.propDecidable;
∀ (S : Finset ℕ), (∀ p ∈ S, 3 ≤ p) →
  let A : ℝ := S.prod (fun p => ((p : ℝ) - 1) / ((p : ℝ) - 2))
  (1 ≤ A) ∧
  (S.Nonempty → 1 < A) ∧
  (1 + S.sum (fun p => 1 / ((p : ℝ) - 2)) ≤ A) ∧
  (A ≤ (2 : ℝ) ^ S.card)) := by
  intro S hS A
  have hterm_eq : ∀ p : ℕ, 3 ≤ p → ((p : ℝ) - 1) / ((p : ℝ) - 2) = 1 + 1 / ((p : ℝ) - 2) := by
    intro p hp
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hden : (p : ℝ) - 2 ≠ 0 := by linarith
    field_simp
    ring
  have hterm_pos : ∀ p : ℕ, 3 ≤ p → 0 < 1 / ((p : ℝ) - 2) := by
    intro p hp
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hden : 0 < (p : ℝ) - 2 := by linarith
    positivity
  have hterm_le2 : ∀ p : ℕ, 3 ≤ p → ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤ 2 := by
    intro p hp
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hden : 0 < (p : ℝ) - 2 := by linarith
    rw [div_le_iff₀ hden]
    linarith
  have hsum_nn : ∀ T : Finset ℕ, (∀ p ∈ T, 3 ≤ p) →
      0 ≤ T.sum (fun p => 1 / ((p : ℝ) - 2)) := by
    intro T hT
    exact Finset.sum_nonneg (fun p hp => le_of_lt (hterm_pos p (hT p hp)))
  have hadd_le : ∀ T : Finset ℕ, (∀ p ∈ T, 3 ≤ p) →
      1 + T.sum (fun p => 1 / ((p : ℝ) - 2)) ≤
        T.prod (fun p => ((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      simp
    | @insert a s ha ih =>
      intro hT
      have ha3 : 3 ≤ a := hT a (Finset.mem_insert_self a s)
      have hs3 : ∀ p ∈ s, 3 ≤ p := fun p hp => hT p (Finset.mem_insert_of_mem hp)
      have hih := ih hs3
      have hs_nn := hsum_nn s hs3
      have hxa : 0 < 1 / ((a : ℝ) - 2) := hterm_pos a ha3
      rw [Finset.sum_insert ha, Finset.prod_insert ha, hterm_eq a ha3]
      nlinarith
  have h3 : 1 + S.sum (fun p => 1 / ((p : ℝ) - 2)) ≤ A := hadd_le S hS
  have h1 : 1 ≤ A := by
    have hnn := hsum_nn S hS
    linarith
  have h2 : S.Nonempty → 1 < A := by
    rintro ⟨p, hp⟩
    have hp_pos : 0 < 1 / ((p : ℝ) - 2) := hterm_pos p (hS p hp)
    have hsingle : 1 / ((p : ℝ) - 2) ≤ S.sum (fun q => 1 / ((q : ℝ) - 2)) :=
      Finset.single_le_sum (fun q hq => le_of_lt (hterm_pos q (hS q hq))) hp
    linarith
  have h4 : A ≤ (2 : ℝ) ^ S.card := by
    have hpow : ∀ T : Finset ℕ, (∀ p ∈ T, 3 ≤ p) →
        T.prod (fun p => ((p : ℝ) - 1) / ((p : ℝ) - 2)) ≤ (2 : ℝ) ^ T.card := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        intro _
        simp
      | @insert a s ha ih =>
        intro hT
        have ha3 : 3 ≤ a := hT a (Finset.mem_insert_self a s)
        have hs3 : ∀ p ∈ s, 3 ≤ p := fun p hp => hT p (Finset.mem_insert_of_mem hp)
        have hih := ih hs3
        have hprod_nn : 0 ≤ s.prod (fun p => ((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
          have h1s := hadd_le s hs3
          have h2s := hsum_nn s hs3
          linarith
        have ha_le2 : ((a : ℝ) - 1) / ((a : ℝ) - 2) ≤ 2 := hterm_le2 a ha3
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
        nlinarith
    exact hpow S hS
  exact ⟨h1, h2, h3, h4⟩
