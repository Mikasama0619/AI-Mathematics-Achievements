import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.SynthB53BrunTitchmarshBvEhRichClassGate : (letI := Classical.propDecidable;
∀ {α : Type} (x phi_q c0 : ℝ) (R : Finset α) (pi : α → ℝ),
  1 < x → 0 < c0 → c0 ≤ 1 →
  let q : ℝ := x ^ ((1 : ℝ) / 2)
  c0 * q ≤ phi_q → 4 / c0 < Real.log x →
  R.Nonempty →
  let pi_bar : ℝ := R.sum pi / (R.card : ℝ)
  0 < pi_bar → (∀ a ∈ R, pi a ≤ 4 * pi_bar) →
  let BT : ℝ := 2 * x / (phi_q * Real.log (x / q))
  let M : ℝ := x / (phi_q * Real.log x)
  let R_rich : Finset α := R.filter (fun a => (1 / 2 : ℝ) * pi_bar ≤ pi a)
  (BT / M = 4) ∧
  (BT < x / q) ∧
  (((1 : ℝ) / 7) * (R.card : ℝ) ≤ (R_rich.card : ℝ))) := by
  intro α x phi_q c0 R pi hx hc0 hc01 q hphi hlog4 hR pi_bar hbar hpi_le BT M R_rich
  have hx_pos : (0 : ℝ) < x := by linarith
  have hq_pos : (0 : ℝ) < q := Real.rpow_pos_of_pos hx_pos ((1 : ℝ) / 2)
  have hphi_pos : (0 : ℝ) < phi_q := by nlinarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx
  have hlog_div : Real.log (x / q) = ((1 : ℝ) / 2) * Real.log x := by
    rw [Real.log_div (ne_of_gt hx_pos) (ne_of_gt hq_pos), Real.log_rpow hx_pos]
    ring
  have h1 : BT / M = 4 := by
    change (2 * x / (phi_q * Real.log (x / q))) / (x / (phi_q * Real.log x)) = 4
    rw [hlog_div]
    have hx_ne : x ≠ 0 := ne_of_gt hx_pos
    have hphi_ne : phi_q ≠ 0 := ne_of_gt hphi_pos
    have hlogx_ne : Real.log x ≠ 0 := ne_of_gt hlogx_pos
    field_simp
    ring
  have h2 : BT < x / q := by
    change 2 * x / (phi_q * Real.log (x / q)) < x / q
    rw [hlog_div, div_lt_div_iff₀ (by positivity) hq_pos]
    have h4 : 4 < c0 * Real.log x := by
      rw [div_lt_iff₀ hc0] at hlog4
      linarith
    have h4q : 4 * q < c0 * q * Real.log x := by nlinarith
    have h4q' : 4 * q < phi_q * Real.log x := by nlinarith
    nlinarith
  have h3 : ((1 : ℝ) / 7) * (R.card : ℝ) ≤ (R_rich.card : ℝ) := by
    classical
    set P : α → Prop := fun a => (1 / 2 : ℝ) * pi_bar ≤ pi a
    set R_poor : Finset α := R.filter (fun a => ¬ P a)
    have hsplit : ∀ f : α → ℝ, R_rich.sum f + R_poor.sum f = R.sum f := by
      intro f
      convert Finset.sum_filter_add_sum_filter_not R P f using 2
    have hcard_split : (R_rich.card : ℝ) + (R_poor.card : ℝ) = (R.card : ℝ) := by
      have h := hsplit (fun _ => (1 : ℝ))
      simpa using h
    have hsum_rich : R_rich.sum pi ≤ (R_rich.card : ℝ) * (4 * pi_bar) := by
      calc R_rich.sum pi ≤ R_rich.sum (fun _ => 4 * pi_bar) := by
            refine Finset.sum_le_sum ?_
            intro a ha
            simp only [R_rich, Finset.mem_filter] at ha
            exact hpi_le a ha.1
        _ = (R_rich.card : ℝ) * (4 * pi_bar) := by simp
    have hsum_poor : R_poor.sum pi ≤ (R_poor.card : ℝ) * ((1 / 2 : ℝ) * pi_bar) := by
      calc R_poor.sum pi ≤ R_poor.sum (fun _ => (1 / 2 : ℝ) * pi_bar) := by
            refine Finset.sum_le_sum ?_
            intro a ha
            simp only [R_poor, P, Finset.mem_filter] at ha
            linarith
        _ = (R_poor.card : ℝ) * ((1 / 2 : ℝ) * pi_bar) := by simp
    have hRcard_pos : (0 : ℝ) < (R.card : ℝ) := by
      exact_mod_cast hR.card_pos
    have hsum_R : R.sum pi = (R.card : ℝ) * pi_bar := by
      change R.sum pi = (R.card : ℝ) * (R.sum pi / (R.card : ℝ))
      have hne : (R.card : ℝ) ≠ 0 := ne_of_gt hRcard_pos
      field_simp
    have htotal := hsplit pi
    nlinarith
  exact ⟨h1, h2, h3⟩
