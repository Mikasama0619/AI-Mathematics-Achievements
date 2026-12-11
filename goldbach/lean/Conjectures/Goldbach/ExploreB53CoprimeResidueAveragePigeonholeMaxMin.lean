import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

theorem Conjectures.Goldbach.ExploreB53CoprimeResidueAveragePigeonholeMaxMin : (letI := Classical.propDecidable;
∀ {α : Type} (R : Finset α) (pi : α → ℝ) (U gamma : ℝ),
  R.Nonempty → 0 ≤ gamma → gamma < 1 →
  let pi_bar : ℝ := R.sum pi / (R.card : ℝ)
  0 < pi_bar → pi_bar < U → (∀ a ∈ R, pi a ≤ U) →
  let R_rich : Finset α := R.filter (fun a => gamma * pi_bar ≤ pi a)
  ((1 - gamma) / (U / pi_bar - gamma)) * (R.card : ℝ) ≤ (R_rich.card : ℝ)) := by
  intro α R pi U gamma hR hgamma0 hgamma1 pi_bar hbar hU hpi_le R_rich
  classical
  set P : α → Prop := fun a => gamma * pi_bar ≤ pi a
  set R_poor : Finset α := R.filter (fun a => ¬ P a)
  have hsplit : ∀ f : α → ℝ, R_rich.sum f + R_poor.sum f = R.sum f := by
    intro f
    convert Finset.sum_filter_add_sum_filter_not R P f using 2
  have hcard_split : (R_rich.card : ℝ) + (R_poor.card : ℝ) = (R.card : ℝ) := by
    have h := hsplit (fun _ => (1 : ℝ))
    simpa using h
  have hsum_rich : R_rich.sum pi ≤ (R_rich.card : ℝ) * U := by
    calc R_rich.sum pi ≤ R_rich.sum (fun _ => U) := by
          refine Finset.sum_le_sum ?_
          intro a ha
          simp only [R_rich, Finset.mem_filter] at ha
          exact hpi_le a ha.1
      _ = (R_rich.card : ℝ) * U := by simp
  have hsum_poor : R_poor.sum pi ≤ (R_poor.card : ℝ) * (gamma * pi_bar) := by
    calc R_poor.sum pi ≤ R_poor.sum (fun _ => gamma * pi_bar) := by
          refine Finset.sum_le_sum ?_
          intro a ha
          simp only [R_poor, P, Finset.mem_filter] at ha
          linarith
      _ = (R_poor.card : ℝ) * (gamma * pi_bar) := by simp
  have hRcard_pos : (0 : ℝ) < (R.card : ℝ) := by
    exact_mod_cast hR.card_pos
  have hsum_R : R.sum pi = (R.card : ℝ) * pi_bar := by
    change R.sum pi = (R.card : ℝ) * (R.sum pi / (R.card : ℝ))
    have hne : (R.card : ℝ) ≠ 0 := ne_of_gt hRcard_pos
    field_simp
  have htotal := hsplit pi
  have hpoor_eq : (R_poor.card : ℝ) = (R.card : ℝ) - (R_rich.card : ℝ) := by linarith
  rw [hpoor_eq] at hsum_poor
  have hmain : (1 - gamma) * pi_bar * (R.card : ℝ) ≤ (U - gamma * pi_bar) * (R_rich.card : ℝ) := by
    linarith
  have hden_pos : 0 < U / pi_bar - gamma := by
    have h1 : 1 < U / pi_bar := (one_lt_div hbar).mpr hU
    linarith
  have hden_eq : (U / pi_bar - gamma) * pi_bar = U - gamma * pi_bar := by
    have hne : pi_bar ≠ 0 := ne_of_gt hbar
    field_simp
  rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
  nlinarith
