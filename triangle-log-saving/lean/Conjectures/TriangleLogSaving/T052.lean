import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

theorem Conjectures.TriangleLogSaving.T052 :
∀ (κ : ℝ), 0 < |κ| → |κ| ≤ 1 →
  let H : ℕ := ⌊Real.sqrt (Real.pi / (3 * |κ|))⌋₊
  1 ≤ H ∧
  (1 / 2 : ℝ) * (1 / Real.sqrt |κ|) ≤ (H : ℝ) ∧
  (H : ℝ) ≤ 2 * (1 / Real.sqrt |κ|) ∧
  (∀ j : Fin H, |κ * ((j.1 : ℝ) ^ 2)| ≤ Real.pi / 3) ∧
  (1 / 2 : ℝ) * (H : ℝ) ≤
    ‖∑ j : Fin H, Complex.exp (Complex.I * ((κ * ((j.1 : ℝ) ^ 2) : ℝ) : ℂ))‖ := by
  intro κ hκ hκ1 H
  let r : ℝ := |κ|
  let s : ℝ := Real.sqrt r
  let z : ℝ := Real.sqrt (Real.pi / (3 * r))
  have hr : 0 < r := hκ
  have hr1 : r ≤ 1 := hκ1
  have hs : 0 < s := Real.sqrt_pos.2 hr
  have hz0 : 0 ≤ z := Real.sqrt_nonneg _
  have hden : 0 < 3 * r := by positivity
  have hrad0 : 0 ≤ Real.pi / (3 * r) := div_nonneg Real.pi_pos.le hden.le
  have hzsq : z ^ 2 = Real.pi / (3 * r) := Real.sq_sqrt hrad0
  have hrad1 : 1 ≤ Real.pi / (3 * r) :=
    (le_div_iff₀ hden).2 (by linarith only [hr1, Real.pi_gt_three])
  have hz1 : 1 ≤ z := Real.one_le_sqrt.2 hrad1
  have hHdef : H = ⌊z⌋₊ := rfl
  have hH1 : 1 ≤ H := by rw [hHdef]; exact (Nat.one_le_floor_iff z).2 hz1
  have hHle : (H : ℝ) ≤ z := by rw [hHdef]; exact Nat.floor_le hz0
  have hzlt : z < (H : ℝ) + 1 := by rw [hHdef]; exact Nat.lt_floor_add_one z
  have hH1real : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH1
  have hsz : z * s = Real.sqrt (Real.pi / 3) := by
    have hp : 0 ≤ Real.pi / 3 := by positivity
    have heq : z = Real.sqrt (Real.pi / 3) / s := by
      change Real.sqrt (Real.pi / (3 * r)) = _
      rw [← div_div, Real.sqrt_div hp]
    rw [heq, div_mul_cancel₀ _ hs.ne']
  have hslow : 1 ≤ z * s := by
    rw [hsz, Real.one_le_sqrt]
    linarith only [Real.pi_gt_three]
  have hshigh : z * s ≤ 2 := by
    rw [hsz, Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 2)]
    linarith only [Real.pi_lt_four]
  have hlow : (1 : ℝ) / s ≤ z := (div_le_iff₀ hs).2 hslow
  have hhigh : z ≤ 2 / s := (le_div_iff₀ hs).2 hshigh
  have hphase (j : Fin H) : |κ * ((j.1 : ℝ) ^ 2)| ≤ Real.pi / 3 := by
    have hj1 : (j.1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast j.isLt.le
    have hj0 : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg _
    rw [abs_mul, abs_of_nonneg (sq_nonneg (j.1 : ℝ))]
    change r * ((j.1 : ℝ) ^ 2) ≤ Real.pi / 3
    calc
      _ ≤ r * z ^ 2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hj0 (hj1.trans hHle) 2) hr.le
      _ = _ := by rw [hzsq]; field_simp
  refine ⟨hH1, ?_, ?_, hphase, ?_⟩
  · change (1 / 2 : ℝ) * (1 / s) ≤ (H : ℝ)
    linarith only [hlow, hzlt, hH1real]
  · change (H : ℝ) ≤ 2 * (1 / s)
    simpa only [div_eq_mul_inv, one_mul] using hHle.trans hhigh
  · let f : Fin H → ℂ := fun j => Complex.exp (Complex.I * ((κ * ((j.1 : ℝ) ^ 2) : ℝ) : ℂ))
    have hreal (j : Fin H) : (1 / 2 : ℝ) ≤ (f j).re := by
      change (1 / 2 : ℝ) ≤ (Complex.exp (Complex.I * ((κ * ((j.1 : ℝ) ^ 2) : ℝ) : ℂ))).re
      rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re, ← Real.cos_abs, ← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
        (by linarith only [Real.pi_pos]) (hphase j)
    change (1 / 2 : ℝ) * (H : ℝ) ≤ ‖∑ j : Fin H, f j‖
    calc
      _ = ∑ _j : Fin H, (1 / 2 : ℝ) := by simp [mul_comm]
      _ ≤ ∑ j : Fin H, (f j).re := Finset.sum_le_sum (fun j _ => hreal j)
      _ = (∑ j : Fin H, f j).re := (map_sum Complex.reAddGroupHom f Finset.univ).symm
      _ ≤ _ := Complex.re_le_norm _
