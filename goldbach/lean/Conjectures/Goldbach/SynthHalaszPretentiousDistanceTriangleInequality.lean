import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

theorem Conjectures.Goldbach.SynthHalaszPretentiousDistanceTriangleInequality : (letI := Classical.propDecidable;
∀ (P : Finset ℕ) (f g h : ℕ → ℂ), (∀ p ∈ P, 0 < p) → (∀ p ∈ P, ‖f p‖ = 1 ∧ ‖g p‖ = 1 ∧ ‖h p‖ = 1) → let D2 : (ℕ → ℂ) → (ℕ → ℂ) → ℝ := fun u v => Finset.sum P (fun p => (1 - (u p * starRingEnd ℂ (v p)).re) / (p : ℝ)); D2 f g = (1 / 2) * Finset.sum P (fun p => ‖f p - g p‖ ^ 2 / (p : ℝ)) ∧ 0 ≤ D2 f g ∧ Real.sqrt (D2 f h) ≤ Real.sqrt (D2 f g) + Real.sqrt (D2 g h)) := by
  intro P f g h hP hnorm D2
  have hsq_id : ∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ = 1 →
      ‖z - w‖ ^ 2 = 2 * (1 - (z * starRingEnd ℂ w).re) := by
    intro z w hz hw
    have hz2 : z.re * z.re + z.im * z.im = 1 := by
      have := Complex.normSq_eq_norm_sq z
      rw [hz, one_pow, Complex.normSq_apply] at this
      exact this
    have hw2 : w.re * w.re + w.im * w.im = 1 := by
      have := Complex.normSq_eq_norm_sq w
      rw [hw, one_pow, Complex.normSq_apply] at this
      exact this
    have hzw : ‖z - w‖ ^ 2 = (z.re - w.re) * (z.re - w.re) + (z.im - w.im) * (z.im - w.im) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp
    have hre : (z * starRingEnd ℂ w).re = z.re * w.re + z.im * w.im := by
      simp [Complex.mul_re]
    rw [hzw, hre]
    linarith
  have hD2_eq : ∀ u v : ℕ → ℂ, (∀ p ∈ P, ‖u p‖ = 1) → (∀ p ∈ P, ‖v p‖ = 1) →
      D2 u v = (1 / 2) * Finset.sum P (fun p => ‖u p - v p‖ ^ 2 / (p : ℝ)) := by
    intro u v hu hv
    simp only [D2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [hsq_id (u p) (v p) (hu p hp) (hv p hp)]
    ring
  have hD2_fg := hD2_eq f g (fun p hp => (hnorm p hp).1) (fun p hp => (hnorm p hp).2.1)
  have hD2_gh := hD2_eq g h (fun p hp => (hnorm p hp).2.1) (fun p hp => (hnorm p hp).2.2)
  have hD2_fh := hD2_eq f h (fun p hp => (hnorm p hp).1) (fun p hp => (hnorm p hp).2.2)
  have hD2_fg_nn : 0 ≤ D2 f g := by
    rw [hD2_fg]
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun p hp => ?_)
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hP p hp
    positivity
  have hD2_gh_nn : 0 ≤ D2 g h := by
    rw [hD2_gh]
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun p hp => ?_)
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hP p hp
    positivity
  refine ⟨hD2_fg, hD2_fg_nn, ?_⟩
  let a : ℕ → ℝ := fun p => ‖f p - g p‖ / Real.sqrt (2 * (p : ℝ))
  let b : ℕ → ℝ := fun p => ‖g p - h p‖ / Real.sqrt (2 * (p : ℝ))
  have ha_sq : Finset.sum P (fun p => a p ^ 2) = D2 f g := by
    rw [hD2_fg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_nn : (0 : ℝ) ≤ 2 * (p : ℝ) := by positivity
    simp only [a, div_pow, Real.sq_sqrt hp_nn]
    ring
  have hb_sq : Finset.sum P (fun p => b p ^ 2) = D2 g h := by
    rw [hD2_gh, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_nn : (0 : ℝ) ≤ 2 * (p : ℝ) := by positivity
    simp only [b, div_pow, Real.sq_sqrt hp_nn]
    ring
  have hfh_le : D2 f h ≤ D2 f g + D2 g h + 2 * Finset.sum P (fun p => a p * b p) := by
    have htri : D2 f h ≤ Finset.sum P (fun p => (a p + b p) ^ 2) := by
      rw [hD2_fh, Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hP p hp
      have h2p_nn : (0 : ℝ) ≤ 2 * (p : ℝ) := by linarith
      have hsq_pos : 0 < Real.sqrt (2 * (p : ℝ)) := Real.sqrt_pos.mpr (by linarith)
      have hnorm_tri : ‖f p - h p‖ ≤ ‖f p - g p‖ + ‖g p - h p‖ := by
        have : f p - h p = (f p - g p) + (g p - h p) := by ring
        rw [this]
        exact norm_add_le _ _
      have hdiv_le : ‖f p - h p‖ / Real.sqrt (2 * (p : ℝ)) ≤ a p + b p := by
        simp only [a, b, ← add_div]
        exact div_le_div_of_nonneg_right hnorm_tri (le_of_lt hsq_pos)
      have hnn1 : 0 ≤ ‖f p - h p‖ / Real.sqrt (2 * (p : ℝ)) := by positivity
      have hsq_le := pow_le_pow_left₀ hnn1 hdiv_le 2
      rw [div_pow, Real.sq_sqrt h2p_nn] at hsq_le
      have heq : 1 / 2 * (‖f p - h p‖ ^ 2 / (p : ℝ)) = ‖f p - h p‖ ^ 2 / (2 * (p : ℝ)) := by ring
      rw [heq]
      exact hsq_le
    have hexp : Finset.sum P (fun p => (a p + b p) ^ 2) =
        Finset.sum P (fun p => a p ^ 2) + Finset.sum P (fun p => b p ^ 2) +
        2 * Finset.sum P (fun p => a p * b p) := by
      have h1 : ∀ p : ℕ, (a p + b p) ^ 2 = a p ^ 2 + b p ^ 2 + 2 * (a p * b p) := fun p => by ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hexp, ha_sq, hb_sq] at htri
    exact htri
  have hcs : (Finset.sum P (fun p => a p * b p)) ^ 2 ≤ D2 f g * D2 g h := by
    rw [← ha_sq, ← hb_sq]
    have hnn : 0 ≤ Finset.sum P (fun i => Finset.sum P (fun j => (a i * b j - a j * b i) ^ 2)) :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    have hexp : Finset.sum P (fun i => Finset.sum P (fun j => (a i * b j - a j * b i) ^ 2)) =
        2 * (Finset.sum P (fun i => a i ^ 2)) * (Finset.sum P (fun j => b j ^ 2)) -
        2 * (Finset.sum P (fun i => a i * b i)) ^ 2 := by
      have h1 : ∀ i : ℕ, Finset.sum P (fun j => (a i * b j - a j * b i) ^ 2) =
          a i ^ 2 * Finset.sum P (fun j => b j ^ 2) -
          (2 * a i * b i) * Finset.sum P (fun j => a j * b j) +
          b i ^ 2 * Finset.sum P (fun j => a j ^ 2) := by
        intro i
        have hsq : ∀ j : ℕ, (a i * b j - a j * b i) ^ 2 =
            a i ^ 2 * b j ^ 2 - (2 * a i * b i) * (a j * b j) + b i ^ 2 * a j ^ 2 := fun j => by ring
        simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
      have h2 : Finset.sum P (fun i => 2 * a i * b i) = 2 * Finset.sum P (fun i => a i * b i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [h2]
      ring
    linarith
  have hab_le : Finset.sum P (fun p => a p * b p) ≤ Real.sqrt (D2 f g) * Real.sqrt (D2 g h) := by
    have hsq_rhs : (Real.sqrt (D2 f g) * Real.sqrt (D2 g h)) ^ 2 = D2 f g * D2 g h := by
      rw [mul_pow, Real.sq_sqrt hD2_fg_nn, Real.sq_sqrt hD2_gh_nn]
    have hrhs_nn : 0 ≤ Real.sqrt (D2 f g) * Real.sqrt (D2 g h) := by positivity
    nlinarith
  have hsq_final : D2 f h ≤ (Real.sqrt (D2 f g) + Real.sqrt (D2 g h)) ^ 2 := by
    have hexp : (Real.sqrt (D2 f g) + Real.sqrt (D2 g h)) ^ 2 =
        D2 f g + D2 g h + 2 * (Real.sqrt (D2 f g) * Real.sqrt (D2 g h)) := by
      have : (Real.sqrt (D2 f g) + Real.sqrt (D2 g h)) ^ 2 =
          (Real.sqrt (D2 f g)) ^ 2 + (Real.sqrt (D2 g h)) ^ 2 +
          2 * (Real.sqrt (D2 f g) * Real.sqrt (D2 g h)) := by ring
      rw [this, Real.sq_sqrt hD2_fg_nn, Real.sq_sqrt hD2_gh_nn]
    linarith
  calc Real.sqrt (D2 f h)
      ≤ Real.sqrt ((Real.sqrt (D2 f g) + Real.sqrt (D2 g h)) ^ 2) := Real.sqrt_le_sqrt hsq_final
    _ = Real.sqrt (D2 f g) + Real.sqrt (D2 g h) := Real.sqrt_sq (by positivity)
