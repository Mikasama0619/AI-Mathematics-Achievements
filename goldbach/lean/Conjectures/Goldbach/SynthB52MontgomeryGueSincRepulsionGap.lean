import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.SynthB52MontgomeryGueSincRepulsionGap : (letI := Classical.propDecidable;
∀ (u : ℝ), 0 < u →
  let t : ℝ := Real.pi * u
  let R2 : ℝ := 1 - (Real.sin t / t) ^ (2 : ℕ)
  (0 ≤ R2 ∧ R2 ≤ 1) ∧
  (u < Real.sqrt 3 / Real.pi →
    R2 ≤ t ^ (2 : ℕ) / 3 ∧ 0 < 1 - t ^ (2 : ℕ) / 3 ∧ 1 - t ^ (2 : ℕ) / 3 ≤ 1 - R2)) := by
  intro u hu t R2
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have ht_pos : 0 < t := mul_pos hpi_pos hu
  have nonneg_of_deriv : ∀ (B B' : ℝ → ℝ),
      (∀ x, HasDerivAt B (B' x) x) → B 0 = 0 → (∀ x, 0 ≤ x → 0 ≤ B' x) →
      ∀ x, 0 ≤ x → 0 ≤ B x := by
    intro B B' hderiv h0 hnonneg x hx
    have hBcont : ContinuousOn B (Set.Icc 0 x) :=
      (continuous_iff_continuousAt.mpr (fun y => (hderiv y).continuousAt)).continuousOn
    exact image_le_of_deriv_right_le_deriv_boundary
      (f := fun _ => (0 : ℝ)) (f' := fun _ => (0 : ℝ)) (a := 0) (b := x)
      continuousOn_const (fun y _ => hasDerivWithinAt_const y _ (0 : ℝ))
      (by linarith) hBcont (fun y _ => (hderiv y).hasDerivWithinAt)
      (fun y hy => hnonneg y hy.1) ⟨hx, le_rfl⟩
  have hsin_le : ∀ x : ℝ, 0 ≤ x → Real.sin x ≤ x := by
    intro x hx
    have h := nonneg_of_deriv (fun y => y - Real.sin y) (fun y => 1 - Real.cos y)
      (fun y => (hasDerivAt_id' y).sub (Real.hasDerivAt_sin y))
      (by simp) (fun y _ => by linarith [Real.cos_le_one y]) x hx
    linarith
  have hneg_le_sin : ∀ x : ℝ, 0 ≤ x → -x ≤ Real.sin x := by
    intro x hx
    have h := nonneg_of_deriv (fun y => y + Real.sin y) (fun y => 1 + Real.cos y)
      (fun y => (hasDerivAt_id' y).add (Real.hasDerivAt_sin y))
      (by simp) (fun y _ => by linarith [Real.neg_one_le_cos y]) x hx
    linarith
  have hcos_ge : ∀ x : ℝ, 0 ≤ x → 1 - x ^ 2 / 2 ≤ Real.cos x := by
    intro x hx
    have hderiv : ∀ y : ℝ, HasDerivAt (fun z => Real.cos z - 1 + z ^ 2 / 2) (y - Real.sin y) y := by
      intro y
      have h1 := ((Real.hasDerivAt_cos y).sub (hasDerivAt_const y (1 : ℝ))).add
        ((hasDerivAt_pow 2 y).div_const 2)
      have hval : -Real.sin y - 0 + ((2 : ℕ) : ℝ) * y ^ (2 - 1) / 2 = y - Real.sin y := by
        norm_num
        ring
      rw [hval] at h1
      exact h1
    have h := nonneg_of_deriv (fun z => Real.cos z - 1 + z ^ 2 / 2) (fun y => y - Real.sin y)
      hderiv (by simp) (fun y hy => by linarith [hsin_le y hy]) x hx
    linarith
  have hsin_ge : ∀ x : ℝ, 0 ≤ x → x - x ^ 3 / 6 ≤ Real.sin x := by
    intro x hx
    have hderiv : ∀ y : ℝ,
        HasDerivAt (fun z => Real.sin z - z + z ^ 3 / 6) (Real.cos y - 1 + y ^ 2 / 2) y := by
      intro y
      have h1 := ((Real.hasDerivAt_sin y).sub (hasDerivAt_id' y)).add
        ((hasDerivAt_pow 3 y).div_const 6)
      have hval : Real.cos y - 1 + ((3 : ℕ) : ℝ) * y ^ (3 - 1) / 6 = Real.cos y - 1 + y ^ 2 / 2 := by
        norm_num
        ring
      rw [hval] at h1
      exact h1
    have h := nonneg_of_deriv (fun z => Real.sin z - z + z ^ 3 / 6)
      (fun y => Real.cos y - 1 + y ^ 2 / 2)
      hderiv (by simp) (fun y hy => by linarith [hcos_ge y hy]) x hx
    linarith
  constructor
  · have habs : |Real.sin t| ≤ t :=
      abs_le.mpr ⟨hneg_le_sin t (le_of_lt ht_pos), hsin_le t (le_of_lt ht_pos)⟩
    have hdiv_le : |Real.sin t / t| ≤ 1 := by
      rw [abs_div, abs_of_pos ht_pos, div_le_one ht_pos]
      exact habs
    have hsq_le : (Real.sin t / t) ^ (2 : ℕ) ≤ 1 := by
      have h := mul_le_mul hdiv_le hdiv_le (abs_nonneg _) zero_le_one
      rw [← sq, sq_abs] at h
      linarith
    have hsq_nn : 0 ≤ (Real.sin t / t) ^ (2 : ℕ) := sq_nonneg _
    change 0 ≤ 1 - (Real.sin t / t) ^ (2 : ℕ) ∧ 1 - (Real.sin t / t) ^ (2 : ℕ) ≤ 1
    exact ⟨by linarith, by linarith⟩
  · intro hu_lt
    have ht_lt : t < Real.sqrt 3 := by
      have h := (lt_div_iff₀ hpi_pos).mp hu_lt
      change Real.pi * u < Real.sqrt 3
      linarith
    have ht2_lt : t ^ (2 : ℕ) < 3 := by
      have h := mul_lt_mul_of_pos_left ht_lt ht_pos
      have h2 := mul_lt_mul_of_pos_right ht_lt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))
      have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      have hsqt : t ^ (2 : ℕ) = t * t := sq t
      linarith
    have hsinc_ge : 1 - t ^ (2 : ℕ) / 6 ≤ Real.sin t / t := by
      rw [le_div_iff₀ ht_pos]
      have h := hsin_ge t (le_of_lt ht_pos)
      have hmul : (1 - t ^ (2 : ℕ) / 6) * t = t - t ^ 3 / 6 := by ring
      linarith
    have h1_ge0 : 0 ≤ 1 - t ^ (2 : ℕ) / 6 := by linarith
    have hsq_ge : 1 - t ^ (2 : ℕ) / 3 ≤ (Real.sin t / t) ^ (2 : ℕ) := by
      have hmul := mul_le_mul hsinc_ge hsinc_ge h1_ge0 (le_trans h1_ge0 hsinc_ge)
      have hsq1 : (1 - t ^ (2 : ℕ) / 6) * (1 - t ^ (2 : ℕ) / 6) =
          1 - t ^ (2 : ℕ) / 3 + (t ^ (2 : ℕ)) ^ 2 / 36 := by ring
      have hsq2 : (Real.sin t / t) * (Real.sin t / t) = (Real.sin t / t) ^ (2 : ℕ) := (sq _).symm
      have hnn : 0 ≤ (t ^ (2 : ℕ)) ^ 2 / 36 := by positivity
      linarith
    change 1 - (Real.sin t / t) ^ (2 : ℕ) ≤ t ^ (2 : ℕ) / 3 ∧
      0 < 1 - t ^ (2 : ℕ) / 3 ∧
      1 - t ^ (2 : ℕ) / 3 ≤ 1 - (1 - (Real.sin t / t) ^ (2 : ℕ))
    exact ⟨by linarith, by linarith, by linarith⟩
