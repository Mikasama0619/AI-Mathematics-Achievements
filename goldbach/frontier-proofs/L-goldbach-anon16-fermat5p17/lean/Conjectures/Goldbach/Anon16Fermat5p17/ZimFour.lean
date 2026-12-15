import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Measurability
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.SimpRw
import Mathlib.Tactic.Choose
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne

/- Adapted with changed modules for 5p17 from mt0-svg/furio-lombardo-quartic
at revision 3de560554b6c666e290e57d13402f3fac6395e1f, Apache-2.0.
AINTLIB: Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
RectangleIntegral: Copyright (c) 2026 The FLT Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FLT Project. Adapted from PNT+ by Alex Kontorovich and Terence Tao,
ResidueCalcOnRectangles at be5e07e04cde20c5ceabf63759bd097a9c88173f.
-/

section

namespace FurioLombardo.Vendor.AINTLIB.DedekindResidue

section

open Complex MeasureTheory
open scoped Real

theorem norm_Gamma_half_add_mul_I_sq (t : ℝ) :
    ‖Complex.Gamma (1/2 + t * Complex.I)‖^2 = π / Real.cosh (π * t) := by
  have key := Complex.Gamma_mul_Gamma_one_sub (1/2 + t * Complex.I)
  have hconj : (1 : ℂ) - (1/2 + t * Complex.I)
      = (starRingEnd ℂ) (1/2 + t * Complex.I) := by
    apply Complex.ext <;> simp
    norm_num
  rw [hconj, Complex.Gamma_conj, Complex.mul_conj] at key
  have hsin : Complex.sin (π * (1/2 + t * Complex.I))
      = ((Real.cosh (π * t) : ℝ) : ℂ) := by
    rw [show (π : ℂ) * (1/2 + t * Complex.I)
        = π/2 + ((π * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
    rw [Complex.sin_add, Complex.sin_pi_div_two, Complex.cos_pi_div_two,
      Complex.cos_mul_I]
    push_cast [Complex.ofReal_cosh]
    ring
  rw [hsin] at key

  have hcosh : Real.cosh (π * t) ≠ 0 := (Real.cosh_pos _).ne'
  have : ((Complex.normSq (Complex.Gamma (1/2 + t * Complex.I)) : ℝ) : ℂ)
      = ((π / Real.cosh (π * t) : ℝ) : ℂ) := by
    rw [key]
    push_cast
    ring
  have hreal := Complex.ofReal_injective this
  rw [← hreal, Complex.normSq_eq_norm_sq]

theorem norm_Gamma_one_add_mul_I_sq {t : ℝ} (ht : t ≠ 0) :
    ‖Complex.Gamma (1 + t * Complex.I)‖^2 = π * t / Real.sinh (π * t) := by
  have htI : (t : ℂ) * Complex.I ≠ 0 := by
    simp [Complex.ext_iff, ht]
  have key := Complex.Gamma_mul_Gamma_one_sub ((t : ℂ) * Complex.I)

  have hrec : Complex.Gamma (1 + t * Complex.I)
      = (t : ℂ) * Complex.I * Complex.Gamma ((t : ℂ) * Complex.I) := by
    rw [add_comm, Complex.Gamma_add_one _ htI]
  have hconj : (1 : ℂ) - (t : ℂ) * Complex.I
      = (starRingEnd ℂ) (1 + t * Complex.I) := by
    apply Complex.ext <;> simp
  have hsin : Complex.sin (π * ((t : ℂ) * Complex.I))
      = ((Real.sinh (π * t) : ℝ) : ℂ) * Complex.I := by
    rw [show (π : ℂ) * ((t : ℂ) * Complex.I) = ((π * t : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    rw [Complex.sin_mul_I]
    push_cast [Complex.ofReal_sinh]
    ring
  rw [hconj, Complex.Gamma_conj, hsin] at key

  have hsinh : Real.sinh (π * t) ≠ 0 := by
    rw [ne_eq, Real.sinh_eq_zero]
    exact mul_ne_zero Real.pi_ne_zero ht
  have key2 : ((Complex.normSq (Complex.Gamma (1 + t * Complex.I)) : ℝ) : ℂ)
      = ((π * t / Real.sinh (π * t) : ℝ) : ℂ) := by
    calc ((Complex.normSq (Complex.Gamma (1 + t * Complex.I)) : ℝ) : ℂ)
        = Complex.Gamma (1 + t * Complex.I)
          * (starRingEnd ℂ) (Complex.Gamma (1 + t * Complex.I)) :=
          (Complex.mul_conj _).symm
      _ = ((t : ℂ) * Complex.I) * (Complex.Gamma ((t : ℂ) * Complex.I)
          * (starRingEnd ℂ) (Complex.Gamma (1 + t * Complex.I))) := by
          rw [hrec]; ring
      _ = ((t : ℂ) * Complex.I)
          * ((π : ℂ) / (((Real.sinh (π * t) : ℝ) : ℂ) * Complex.I)) := by rw [key]
      _ = ((π * t / Real.sinh (π * t) : ℝ) : ℂ) := by
          have hsc : ((Real.sinh (π * t) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsinh
          push_cast
          field_simp
  have hreal := Complex.ofReal_injective key2
  rw [← hreal, Complex.normSq_eq_norm_sq]

theorem norm_Gamma_le_Gamma_re {z : ℂ} (hz : 0 < z.re) :
    ‖Complex.Gamma z‖ ≤ Real.Gamma z.re := by
  rw [Complex.Gamma_eq_integral hz, Real.Gamma_eq_integral hz, Complex.GammaIntegral]
  refine le_trans (norm_integral_le_integral_norm _) (le_of_eq ?_)
  refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp [Complex.sub_re]

theorem norm_sin_add_mul_I_sq (x y : ℝ) :
    ‖Complex.sin (x + y * Complex.I)‖^2 = Real.sin x ^ 2 + Real.sinh y ^ 2 := by
  rw [Complex.sin_add, Complex.cos_mul_I, Complex.sin_mul_I]
  rw [show Complex.sin x * Complex.cosh y + Complex.cos x * (Complex.sinh y * Complex.I)
      = ((Real.sin x * Real.cosh y : ℝ) : ℂ)
        + ((Real.cos x * Real.sinh y : ℝ) : ℂ) * Complex.I by
    push_cast [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh,
      ← Complex.ofReal_cosh]
    ring]
  rw [Complex.norm_add_mul_I]
  rw [Real.sq_sqrt (by positivity)]
  have h1 := Real.sin_sq_add_cos_sq x
  have h2 := Real.cosh_sq y
  nlinarith [Real.sinh_sq y]

theorem norm_sin_pi_mul_le (z : ℂ) :
    ‖Complex.sin ((π : ℂ) * z)‖ ≤ Real.exp (π * |z.im|) := by
  have hdecomp : (π : ℂ) * z
      = ((π * z.re : ℝ) : ℂ) + ((π * z.im : ℝ) : ℂ) * Complex.I := by
    conv_lhs => rw [← Complex.re_add_im z]
    push_cast
    ring
  have hsq := norm_sin_add_mul_I_sq (π * z.re) (π * z.im)
  rw [← hdecomp] at hsq
  have hcosh : ‖Complex.sin ((π : ℂ) * z)‖ ≤ Real.cosh (π * z.im) := by
    have h1 : ‖Complex.sin ((π : ℂ) * z)‖^2 ≤ Real.cosh (π * z.im)^2 := by
      rw [hsq, Real.cosh_sq]
      nlinarith [Real.sin_sq_add_cos_sq (π * z.re), sq_nonneg (Real.sin (π * z.re))]
    nlinarith [norm_nonneg (Complex.sin ((π : ℂ) * z)), Real.cosh_pos (π * z.im)]
  refine hcosh.trans ?_
  rw [show π * |z.im| = |π * z.im| by rw [abs_mul, abs_of_pos Real.pi_pos]]
  rw [Real.cosh_eq]
  have e1 : Real.exp (π * z.im) ≤ Real.exp |π * z.im| :=
    Real.exp_le_exp.mpr (le_abs_self _)
  have e2 : Real.exp (-(π * z.im)) ≤ Real.exp |π * z.im| :=
    Real.exp_le_exp.mpr (neg_le_abs _)
  linarith

theorem Gamma_le_max_of_mem_Icc {σ : ℝ} (hσ : σ ∈ Set.Icc (1/2 : ℝ) (3/2)) :
    Real.Gamma σ ≤ max (Real.Gamma (1/2)) (Real.Gamma (3/2)) := by
  have hseg : σ ∈ segment ℝ (1/2 : ℝ) (3/2) := by
    rw [segment_eq_Icc (by norm_num : (1/2 : ℝ) ≤ 3/2)]
    exact hσ
  exact Real.convexOn_Gamma.le_max_of_mem_segment (by norm_num) (by norm_num) hseg

private theorem norm_sin_pi_mul_eq_cosh_of_sin_sq_re {w : ℂ}
    (hw : Real.sin (π * w.re) ^ 2 = 1) :
    ‖Complex.sin (π * w)‖ = Real.cosh (π * w.im) := by
  have hdecomp : (π : ℂ) * w
      = ((π * w.re : ℝ) : ℂ) + ((π * w.im : ℝ) : ℂ) * Complex.I := by
    conv_lhs => rw [← Complex.re_add_im w]
    push_cast
    ring
  have hsq := norm_sin_add_mul_I_sq (π * w.re) (π * w.im)
  rw [← hdecomp, hw] at hsq
  rw [← Real.sqrt_sq (norm_nonneg _), hsq,
    show 1 + Real.sinh (π * w.im) ^ 2 = Real.cosh (π * w.im) ^ 2 by
      rw [Real.cosh_sq]; ring,
    Real.sqrt_sq (Real.cosh_pos _).le]

private theorem norm_Gamma_sq_mul_sin_div_le_of_re_half {w : ℂ} (hw : w.re = 1/2) :
    ‖Complex.Gamma w ^ 2 * Complex.sin (π * w) / w ^ 2‖ ≤ 4 * π := by
  have hweq : w = (1/2 : ℂ) + (w.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hw]
  have hΓ : ‖Complex.Gamma w‖^2 = π / Real.cosh (π * w.im) := by
    conv_lhs => rw [hweq]
    exact norm_Gamma_half_add_mul_I_sq w.im
  have hsin : ‖Complex.sin (π * w)‖ = Real.cosh (π * w.im) := by
    refine norm_sin_pi_mul_eq_cosh_of_sin_sq_re ?_
    rw [hw, show π * (1/2 : ℝ) = π/2 by ring, Real.sin_pi_div_two]
    norm_num
  have hwn : (1/2 : ℝ) ≤ ‖w‖ := by
    calc (1/2 : ℝ) = |w.re| := by rw [hw]; norm_num
      _ ≤ ‖w‖ := Complex.abs_re_le_norm w
  have hcosh0 : Real.cosh (π * w.im) ≠ 0 := (Real.cosh_pos _).ne'
  have hw2 : (1/4 : ℝ) ≤ ‖w‖^2 := by nlinarith
  have hw2pos : (0:ℝ) < ‖w‖^2 := lt_of_lt_of_le (by norm_num) hw2
  rw [norm_div, norm_mul, norm_pow, norm_pow, hΓ, hsin,
    div_mul_cancel₀ _ hcosh0, div_le_iff₀ hw2pos]
  nlinarith [Real.pi_pos]

private theorem norm_Gamma_sq_mul_sin_div_le_of_re_three_halves {w : ℂ}
    (hw : w.re = 3/2) :
    ‖Complex.Gamma w ^ 2 * Complex.sin (π * w) / w ^ 2‖ ≤ 4 * π := by
  have hwm : w - 1 = (1/2 : ℂ) + (w.im : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [hw]
      norm_num
    · simp
  have hne1 : w - 1 ≠ 0 := by
    intro h0
    rw [h0] at hwm
    have := congrArg Complex.re hwm.symm
    simp at this
  have hrec : Complex.Gamma w = (w - 1) * Complex.Gamma (w - 1) := by
    have := Complex.Gamma_add_one (w - 1) hne1
    rw [sub_add_cancel] at this
    rw [this]
  have hΓ : ‖Complex.Gamma w‖^2
      = ‖w - 1‖^2 * (π / Real.cosh (π * w.im)) := by
    rw [hrec, norm_mul, mul_pow]
    congr 1
    rw [show w - 1 = (1/2 : ℂ) + (w.im : ℂ) * Complex.I from hwm]
    have : ((1/2 : ℂ) + (w.im : ℂ) * Complex.I).im = w.im := by simp
    rw [show ((1/2 : ℂ) + (w.im : ℂ) * Complex.I) =
      (1/2 : ℂ) + ((w.im : ℝ) : ℂ) * Complex.I from rfl]
    exact norm_Gamma_half_add_mul_I_sq w.im
  have hsin : ‖Complex.sin (π * w)‖ = Real.cosh (π * w.im) := by
    refine norm_sin_pi_mul_eq_cosh_of_sin_sq_re ?_
    rw [hw]
    rw [show π * (3/2 : ℝ) = π + π/2 by ring, Real.sin_add]
    simp
  have hcosh0 : Real.cosh (π * w.im) ≠ 0 := (Real.cosh_pos _).ne'
  have hle : ‖w - 1‖^2 ≤ ‖w‖^2 := by
    have h1 : ‖w - 1‖^2 = (1/2)^2 + w.im^2 := by
      rw [hwm]
      rw [show ((1/2 : ℂ) + (w.im : ℂ) * Complex.I) =
        ((1/2 : ℝ) : ℂ) + ((w.im : ℝ) : ℂ) * Complex.I by push_cast; ring]
      rw [Complex.norm_add_mul_I, Real.sq_sqrt (by positivity)]
    have h2 : ‖w‖^2 = (3/2)^2 + w.im^2 := by
      have hwe : w = ((3/2 : ℝ) : ℂ) + ((w.im : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [hw]
      conv_lhs => rw [hwe]
      rw [Complex.norm_add_mul_I, Real.sq_sqrt (by positivity)]
    rw [h1, h2]
    nlinarith
  have hwn : (3/2 : ℝ) ≤ ‖w‖ := by
    calc (3/2 : ℝ) = |w.re| := by rw [hw]; norm_num
      _ ≤ ‖w‖ := Complex.abs_re_le_norm w
  have hw2pos : (0:ℝ) < ‖w‖^2 := by nlinarith
  rw [norm_div, norm_mul, norm_pow, norm_pow, hΓ, hsin]
  rw [mul_assoc, div_mul_cancel₀ _ hcosh0, div_le_iff₀ hw2pos]
  nlinarith [Real.pi_pos, sq_nonneg ‖w - 1‖]

theorem norm_Gamma_sq_mul_sin_div_le {z : ℂ} (h1 : 1/2 ≤ z.re) (h2 : z.re ≤ 3/2) :
    ‖Complex.Gamma z ^ 2 * Complex.sin (π * z) / z ^ 2‖ ≤ 4 * π := by
  set f : ℂ → ℂ := fun w => Complex.Gamma w ^ 2 * Complex.sin (π * w) / w ^ 2 with hf

  have hdiff : ∀ w : ℂ, 1/2 ≤ w.re → DifferentiableAt ℂ f w := by
    intro w hw
    have hwne : w ≠ 0 := by intro h0; rw [h0] at hw; norm_num at hw
    have hG : DifferentiableAt ℂ Complex.Gamma w := by
      refine Complex.differentiableAt_Gamma w (fun m => ?_)
      intro h0
      have : w.re = -(m : ℝ) := by rw [h0]; simp
      rw [this] at hw
      have : (0:ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    exact ((hG.pow 2).mul ((Complex.differentiable_sin.comp
      ((differentiable_const _).mul differentiable_id)).differentiableAt)).div
      (differentiableAt_pow 2) (pow_ne_zero 2 hwne)

  have hM : ∀ w : ℂ, 1/2 ≤ w.re → w.re ≤ 3/2 →
      ‖Complex.Gamma w‖ ≤ max (Real.Gamma (1/2)) (Real.Gamma (3/2)) :=
    fun w hw1 hw2 => le_trans (norm_Gamma_le_Gamma_re (by linarith))
      (Gamma_le_max_of_mem_Icc ⟨hw1, hw2⟩)

  have hbdry_a : ∀ w : ℂ, w.re = 1/2 → ‖f w‖ ≤ 4 * π := by
    intro w hw; simp only [hf]; exact norm_Gamma_sq_mul_sin_div_le_of_re_half hw
  have hbdry_b : ∀ w : ℂ, w.re = 3/2 → ‖f w‖ ≤ 4 * π := by
    intro w hw; simp only [hf]
    exact norm_Gamma_sq_mul_sin_div_le_of_re_three_halves hw

  have hcl : closure (Complex.re ⁻¹' Set.Ioo (1/2 : ℝ) (3/2))
      ⊆ Complex.re ⁻¹' Set.Icc (1/2 : ℝ) (3/2) :=
    closure_minimal (fun w hw => ⟨le_of_lt hw.1, le_of_lt hw.2⟩)
      (IsClosed.preimage Complex.continuous_re isClosed_Icc)
  have hfd : DiffContOnCl ℂ f (Complex.re ⁻¹' Set.Ioo (1/2 : ℝ) (3/2)) := by
    refine DifferentiableOn.diffContOnCl ?_
    intro w hw
    exact (hdiff w (hcl hw).1).differentiableWithinAt

  have hgrow : ∃ c < π / ((3/2 : ℝ) - 1/2), ∃ B,
      f =O[Filter.comap ((fun t : ℝ => |t|) ∘ Complex.im) Filter.atTop
          ⊓ Filter.principal (Complex.re ⁻¹' Set.Ioo (1/2 : ℝ) (3/2))]
        fun z => Real.exp (B * Real.exp (c * |z.im|)) := by
    refine ⟨1, ?_, π, ?_⟩
    · rw [show (3/2 : ℝ) - 1/2 = 1 by norm_num, div_one]
      linarith [Real.pi_gt_three]
    refine Asymptotics.IsBigO.of_bound
      (4 * (max (Real.Gamma (1/2)) (Real.Gamma (3/2)))^2) ?_
    rw [Filter.eventually_inf_principal]
    refine Filter.Eventually.of_forall (fun w hw => ?_)
    have hw1 : 1/2 ≤ w.re := le_of_lt hw.1
    have hw2' : w.re ≤ 3/2 := le_of_lt hw.2
    have hΓb := hM w hw1 hw2'
    have hsinb := norm_sin_pi_mul_le w
    have hwn : (1/2 : ℝ) ≤ ‖w‖ :=
      le_trans (le_trans hw1 (le_abs_self _)) (Complex.abs_re_le_norm w)
    have hw2sq : (1/4 : ℝ) ≤ ‖w‖^2 := by nlinarith
    have hnorm : ‖f w‖ = ‖Complex.Gamma w‖^2 * ‖Complex.sin (π * w)‖ / ‖w‖^2 := by
      rw [hf, norm_div, norm_mul, norm_pow, norm_pow]
    have hexp1 : Real.exp (π * |w.im|) ≤ Real.exp (π * Real.exp |w.im|) := by
      rw [Real.exp_le_exp]
      have : |w.im| ≤ Real.exp |w.im| := by
        linarith [Real.add_one_le_exp |w.im|]
      nlinarith [Real.pi_pos]
    calc ‖f w‖ = ‖Complex.Gamma w‖^2 * ‖Complex.sin (π * w)‖ / ‖w‖^2 := hnorm
      _ ≤ ‖Complex.Gamma w‖^2 * ‖Complex.sin (π * w)‖ / (1/4) := by
          gcongr
      _ = 4 * (‖Complex.Gamma w‖^2 * ‖Complex.sin (π * w)‖) := by ring
      _ ≤ 4 * ((max (Real.Gamma (1/2)) (Real.Gamma (3/2)))^2
            * Real.exp (π * |w.im|)) := by
          gcongr
      _ = 4 * (max (Real.Gamma (1/2)) (Real.Gamma (3/2)))^2
            * Real.exp (π * |w.im|) := by ring
      _ ≤ 4 * (max (Real.Gamma (1/2)) (Real.Gamma (3/2)))^2
            * Real.exp (π * Real.exp (1 * |w.im|)) := by
          rw [one_mul]
          have h4M : (0:ℝ) ≤ 4 * (max (Real.Gamma (1/2)) (Real.Gamma (3/2)))^2 := by
            positivity
          nlinarith [hexp1, Real.exp_pos (π * |w.im|)]
      _ = 4 * (max (Real.Gamma (1/2)) (Real.Gamma (3/2)))^2
            * ‖Real.exp (π * Real.exp (1 * |w.im|))‖ := by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

  show ‖f z‖ ≤ 4 * π
  exact PhragmenLindelof.vertical_strip hfd hgrow hbdry_a hbdry_b h1 h2

theorem norm_Gamma_le_mul_exp {σ t : ℝ} (h1 : 1/2 ≤ σ) (h2 : σ ≤ 3/2) (ht : 1 ≤ |t|) :
    ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ Real.sqrt (12 * π) * ‖(σ : ℂ) + (t : ℂ) * Complex.I‖
        * Real.exp (-(π * |t|) / 2) := by
  set z : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I with hz
  have hzre : z.re = σ := by simp [hz]
  have hzim : z.im = t := by simp [hz]
  have hcomp := norm_Gamma_sq_mul_sin_div_le (z := z) (by rw [hzre]; exact h1)
    (by rw [hzre]; exact h2)
  have hzne : z ≠ 0 := by
    intro h0
    rw [h0] at hzim
    simp at hzim
    rw [← hzim] at ht
    norm_num at ht

  have hsinh_lower : Real.sinh (π * |t|) ≤ ‖Complex.sin (π * z)‖ := by
    have hdecomp : (π : ℂ) * z
        = ((π * σ : ℝ) : ℂ) + ((π * t : ℝ) : ℂ) * Complex.I := by
      rw [hz]; push_cast; ring
    have hsq := norm_sin_add_mul_I_sq (π * σ) (π * t)
    rw [← hdecomp] at hsq
    have h1' : Real.sinh (π * |t|) = |Real.sinh (π * t)| := by
      rw [show π * |t| = |π * t| by rw [abs_mul, abs_of_pos Real.pi_pos], ← Real.abs_sinh]
    rw [h1']
    have : |Real.sinh (π * t)|^2 ≤ ‖Complex.sin (π * z)‖^2 := by
      rw [hsq, sq_abs]
      nlinarith [sq_nonneg (Real.sin (π * σ))]
    nlinarith [abs_nonneg (Real.sinh (π * t)), norm_nonneg (Complex.sin (π * z))]

  have hsinh_exp : Real.exp (π * |t|) / 3 ≤ Real.sinh (π * |t|) := by
    rw [Real.sinh_eq]
    have hx : (3 : ℝ) ≤ Real.exp (π * |t|) := by
      have h4 : (4 : ℝ) ≤ 1 + π * |t| := by nlinarith [Real.pi_gt_three]
      have := Real.add_one_le_exp (π * |t|)
      linarith
    have hpos : 0 < Real.exp (π * |t|) := Real.exp_pos _
    have hinv : Real.exp (-(π * |t|)) = (Real.exp (π * |t|))⁻¹ := by
      rw [Real.exp_neg]
    rw [hinv]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 3)] at *
    have hinvle : (Real.exp (π * |t|))⁻¹ ≤ 1 := by
      rw [inv_le_one_iff₀]
      right
      linarith
    nlinarith [inv_pos.mpr hpos]

  have hsin_pos : (0:ℝ) < ‖Complex.sin (π * z)‖ := by
    have h3 : (0:ℝ) < Real.sinh (π * |t|) := by
      apply Real.sinh_pos_iff.mpr
      have htpos : (0:ℝ) < |t| := lt_of_lt_of_le one_pos ht
      positivity
    linarith
  have hkey : ‖Complex.Gamma z‖^2
      ≤ 12 * π * ‖z‖^2 * Real.exp (-(π * |t|)) := by
    have hexp : ‖Complex.Gamma z‖^2 * ‖Complex.sin (π * z)‖ / ‖z‖^2 ≤ 4 * π := by
      have hnorm : ‖Complex.Gamma z ^ 2 * Complex.sin (π * z) / z ^ 2‖
          = ‖Complex.Gamma z‖^2 * ‖Complex.sin (π * z)‖ / ‖z‖^2 := by
        rw [norm_div, norm_mul, norm_pow, norm_pow]
      rw [← hnorm]
      exact hcomp
    have hz2 : (0:ℝ) < ‖z‖^2 := by positivity
    rw [div_le_iff₀ hz2] at hexp

    have hchain : Real.exp (π * |t|) / 3 ≤ ‖Complex.sin (π * z)‖ :=
      le_trans hsinh_exp hsinh_lower
    have hΓ2 : (0:ℝ) ≤ ‖Complex.Gamma z‖^2 := by positivity
    have hstep : ‖Complex.Gamma z‖^2 * (Real.exp (π * |t|) / 3) ≤ 4 * π * ‖z‖^2 :=
      le_trans (by nlinarith) hexp
    have hepos : (0:ℝ) < Real.exp (π * |t|) := Real.exp_pos _
    calc ‖Complex.Gamma z‖^2
        = (‖Complex.Gamma z‖^2 * (Real.exp (π * |t|) / 3)) * (3 / Real.exp (π * |t|)) := by
          field_simp
      _ ≤ (4 * π * ‖z‖^2) * (3 / Real.exp (π * |t|)) := by
          have h3e : (0:ℝ) ≤ 3 / Real.exp (π * |t|) := by positivity
          exact mul_le_mul_of_nonneg_right hstep h3e
      _ = 12 * π * ‖z‖^2 * Real.exp (-(π * |t|)) := by
          rw [Real.exp_neg]
          field_simp
          ring

  have hRHS : (Real.sqrt (12 * π) * ‖z‖ * Real.exp (-(π * |t|) / 2))^2
      = 12 * π * ‖z‖^2 * Real.exp (-(π * |t|)) := by
    have hsq : Real.sqrt (12 * π)^2 = 12 * π := Real.sq_sqrt (by positivity)
    have hexp2 : Real.exp (-(π * |t|) / 2)^2 = Real.exp (-(π * |t|)) := by
      rw [sq, ← Real.exp_add]
      ring_nf
    rw [mul_pow, mul_pow, hsq, hexp2]
  calc ‖Complex.Gamma z‖ = Real.sqrt (‖Complex.Gamma z‖^2) := by
        rw [Real.sqrt_sq (norm_nonneg _)]
    _ ≤ Real.sqrt ((Real.sqrt (12 * π) * ‖z‖ * Real.exp (-(π * |t|) / 2))^2) := by
        apply Real.sqrt_le_sqrt
        rw [hRHS]
        exact hkey
    _ = Real.sqrt (12 * π) * ‖z‖ * Real.exp (-(π * |t|) / 2) := by
        rw [Real.sqrt_sq (by positivity)]

theorem norm_Gamma_le_mul_exp_left {σ t : ℝ} (h1 : -(1/2) ≤ σ) (h2 : σ ≤ 1/2)
    (ht : 1 ≤ |t|) :
    ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ Real.sqrt (12 * π) * ‖((σ + 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I‖
        * Real.exp (-(π * |t|) / 2) := by
  have hzim : (((σ : ℂ) + (t : ℂ) * Complex.I)).im = t := by simp
  have hzne : ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
    intro h0
    have := congrArg Complex.im h0
    rw [hzim] at this
    simp at this
    rw [this] at ht
    norm_num at ht
  have hrec : Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)
      = Complex.Gamma (((σ + 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I)
        / ((σ : ℂ) + (t : ℂ) * Complex.I) := by
    have := Complex.Gamma_add_one ((σ : ℂ) + (t : ℂ) * Complex.I) hzne
    rw [show ((σ : ℂ) + (t : ℂ) * Complex.I) + 1
        = ((σ + 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I by push_cast; ring] at this
    rw [this]
    field_simp
  have hbase := norm_Gamma_le_mul_exp (σ := σ + 1) (t := t)
    (by linarith) (by linarith) ht
  have hzn : (1 : ℝ) ≤ ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ := by
    calc (1:ℝ) ≤ |t| := ht
      _ = |(((σ : ℂ) + (t : ℂ) * Complex.I)).im| := by rw [hzim]
      _ ≤ ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ := Complex.abs_im_le_norm _
  rw [hrec, norm_div]
  calc ‖Complex.Gamma (((σ + 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖
        / ‖(σ : ℂ) + (t : ℂ) * Complex.I‖
      ≤ ‖Complex.Gamma (((σ + 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ / 1 := by
        gcongr
    _ = ‖Complex.Gamma (((σ + 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ := by
        rw [div_one]
    _ ≤ Real.sqrt (12 * π) * ‖((σ + 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I‖
        * Real.exp (-(π * |t|) / 2) := hbase

theorem le_norm_Gamma_base {σ t : ℝ} (h1 : 1/2 ≤ σ) (h2 : σ ≤ 3/2) (ht : 1 ≤ |t|) :
    π / (Real.sqrt (12 * π) * ‖((2 - σ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I‖)
      * Real.exp (-(π * |t|) / 2)
      ≤ ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := by
  set z : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I with hz
  have hzim : z.im = t := by simp [hz]
  have htne : t ≠ 0 := by
    intro h0
    rw [h0] at ht
    norm_num at ht
  have hznotneg : ∀ m : ℕ, z ≠ -m := by
    intro m h0
    have := congrArg Complex.im h0
    rw [hzim] at this
    simp at this
    exact htne this
  have h1znotneg : ∀ m : ℕ, (1 : ℂ) - z ≠ -m := by
    intro m h0
    have := congrArg Complex.im h0
    simp [hz] at this
    exact htne this
  have hΓne : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero hznotneg
  have hΓ1ne : Complex.Gamma (1 - z) ≠ 0 := Complex.Gamma_ne_zero h1znotneg
  have hrefl := Complex.Gamma_mul_Gamma_one_sub z
  have hsin_ne : Complex.sin ((π : ℂ) * z) ≠ 0 := by
    intro h0
    rw [h0] at hrefl
    rw [div_zero] at hrefl
    exact mul_ne_zero hΓne hΓ1ne hrefl
  have hprod : Complex.Gamma z * Complex.Gamma (1 - z) * Complex.sin ((π : ℂ) * z)
      = (π : ℂ) := by
    rw [hrefl]
    field_simp
  have hnorm : ‖Complex.Gamma z‖ * ‖Complex.Gamma (1 - z)‖
      * ‖Complex.sin ((π : ℂ) * z)‖ = π := by
    have := congrArg norm hprod
    rw [norm_mul, norm_mul] at this
    rw [this]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]

  have h1z : (1 : ℂ) - z = ((1 - σ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I := by
    rw [hz]
    push_cast
    ring
  have hΓ1up : ‖Complex.Gamma (1 - z)‖
      ≤ Real.sqrt (12 * π) * ‖((2 - σ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I‖
        * Real.exp (-(π * |t|) / 2) := by
    rw [h1z]
    have := norm_Gamma_le_mul_exp_left (σ := 1 - σ) (t := -t)
      (by linarith) (by linarith) (by rwa [abs_neg])
    rw [show (1 - σ + 1 : ℝ) = 2 - σ by ring, abs_neg] at this
    exact this
  have hsinup : ‖Complex.sin ((π : ℂ) * z)‖ ≤ Real.exp (π * |t|) := by
    have := norm_sin_pi_mul_le z
    rwa [hzim] at this

  have hΓpos : 0 < ‖Complex.Gamma z‖ := norm_pos_iff.mpr hΓne
  have hΓ1pos : 0 < ‖Complex.Gamma (1 - z)‖ := norm_pos_iff.mpr hΓ1ne
  have hsinpos : 0 < ‖Complex.sin ((π : ℂ) * z)‖ := norm_pos_iff.mpr hsin_ne
  have hnup : 0 < ‖((2 - σ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I‖ := by
    have : ((2 - σ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I ≠ 0 := by
      intro h0
      have := congrArg Complex.im h0
      simp at this
      exact htne this
    exact norm_pos_iff.mpr this
  have hexp_id : Real.exp (-(π * |t|) / 2) * Real.exp (π * |t|)
      = Real.exp (π * |t| / 2) := by
    rw [← Real.exp_add]
    ring_nf
  have hbound : ‖Complex.Gamma (1 - z)‖ * ‖Complex.sin ((π : ℂ) * z)‖
      ≤ Real.sqrt (12 * π) * ‖((2 - σ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I‖
        * Real.exp (π * |t| / 2) := by
    calc ‖Complex.Gamma (1 - z)‖ * ‖Complex.sin ((π : ℂ) * z)‖
        ≤ (Real.sqrt (12 * π) * ‖((2 - σ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I‖
            * Real.exp (-(π * |t|) / 2)) * Real.exp (π * |t|) := by
          exact mul_le_mul hΓ1up hsinup (norm_nonneg _) (by positivity)
      _ = Real.sqrt (12 * π) * ‖((2 - σ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I‖
            * Real.exp (π * |t| / 2) := by
          rw [mul_assoc, hexp_id]

  have hY : 0 < Real.sqrt (12 * π) * ‖((2 - σ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I‖
      * Real.exp (π * |t| / 2) := by positivity
  have hgz : ‖Complex.Gamma z‖
      = π / (‖Complex.Gamma (1 - z)‖ * ‖Complex.sin ((π : ℂ) * z)‖) := by
    rw [eq_div_iff (by positivity)]
    rw [← mul_assoc]
    exact hnorm
  have hexp1 : Real.exp (-(π * |t|) / 2) * Real.exp (π * |t| / 2) = 1 := by
    rw [← Real.exp_add, show -(π * |t|) / 2 + π * |t| / 2 = 0 by ring, Real.exp_zero]
  rw [hgz, div_mul_eq_mul_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  calc π * Real.exp (-(π * |t|) / 2)
      * (‖Complex.Gamma (1 - z)‖ * ‖Complex.sin ((π : ℂ) * z)‖)
      ≤ π * Real.exp (-(π * |t|) / 2)
        * (Real.sqrt (12 * π) * ‖((2 - σ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I‖
          * Real.exp (π * |t| / 2)) := by
        have hc : (0:ℝ) ≤ π * Real.exp (-(π * |t|) / 2) := by positivity
        exact mul_le_mul_of_nonneg_left hbound hc
    _ = π * (Real.sqrt (12 * π) * ‖((2 - σ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I‖) := by
        rw [show π * Real.exp (-(π * |t|) / 2)
            * (Real.sqrt (12 * π) * ‖((2 - σ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I‖
              * Real.exp (π * |t| / 2))
          = π * (Real.sqrt (12 * π) * ‖((2 - σ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I‖)
            * (Real.exp (-(π * |t|) / 2) * Real.exp (π * |t| / 2)) by ring,
          hexp1, mul_one]

theorem le_norm_Gamma_base_add_nat {σ t : ℝ} (h1 : 1/2 ≤ σ) (h2 : σ ≤ 3/2)
    (ht : 1 ≤ |t|) (n : ℕ) :
    π / (Real.sqrt (12 * π) * ‖((2 - σ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I‖)
      * Real.exp (-(π * |t|) / 2)
      ≤ ‖Complex.Gamma (((σ + n : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ := by
  induction n with
  | zero =>
      have h0 : ((σ + (0:ℕ) : ℝ) : ℂ) = (σ : ℂ) := by push_cast; ring
      rw [h0]
      exact le_norm_Gamma_base h1 h2 ht
  | succ n ih =>
      have hzim : ((((σ + n : ℝ) : ℂ) + (t : ℂ) * Complex.I)).im = t := by simp
      have hzne : (((σ + n : ℝ) : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
        intro h0
        have := congrArg Complex.im h0
        rw [hzim] at this
        simp at this
        rw [this] at ht
        norm_num at ht
      have hstep : ((σ + (n+1:ℕ) : ℝ) : ℂ) + (t : ℂ) * Complex.I
          = ((((σ + n : ℝ) : ℂ) + (t : ℂ) * Complex.I)) + 1 := by
        push_cast
        ring
      rw [hstep, Complex.Gamma_add_one _ hzne, norm_mul]
      have hfac : (1:ℝ) ≤ ‖(((σ + n : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ := by
        calc (1:ℝ) ≤ |t| := ht
          _ = |((((σ + n : ℝ) : ℂ) + (t : ℂ) * Complex.I)).im| := by rw [hzim]
          _ ≤ ‖(((σ + n : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ := Complex.abs_im_le_norm _
      calc π / (Real.sqrt (12 * π) * ‖((2 - σ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I‖)
            * Real.exp (-(π * |t|) / 2)
          ≤ ‖Complex.Gamma (((σ + n : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ := ih
        _ ≤ ‖(((σ + n : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖
              * ‖Complex.Gamma (((σ + n : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ := by
            nlinarith [norm_nonneg (Complex.Gamma (((σ + n : ℝ) : ℂ) + (t : ℂ) * Complex.I))]

end

end FurioLombardo.Vendor.AINTLIB.DedekindResidue

end

section

section

noncomputable section

open Complex intervalIntegral MeasureTheory Real Set
open scoped Interval

namespace NumberField.Odlyzko

noncomputable def horizontalIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) (x₁ x₂ y : ℝ) : E :=
  ∫ x in x₁..x₂, f (x + y * I)

noncomputable def verticalSegmentIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) (x y₁ y₂ : ℝ) : E :=
  I • ∫ y in y₁..y₂, f (x + y * I)

noncomputable def rectangleIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) (z w : ℂ) : E :=
  horizontalIntegral f z.re w.re z.im -
    horizontalIntegral f z.re w.re w.im +
    verticalSegmentIntegral f w.re z.im w.im -
    verticalSegmentIntegral f z.re z.im w.im

theorem rectangleIntegral_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : ℂ → E} {z w : ℂ}
    (hbottom : ∀ x ∈ uIcc z.re w.re,
      f (x + z.im * I) = g (x + z.im * I))
    (htop : ∀ x ∈ uIcc z.re w.re,
      f (x + w.im * I) = g (x + w.im * I))
    (hright : ∀ y ∈ uIcc z.im w.im,
      f (w.re + y * I) = g (w.re + y * I))
    (hleft : ∀ y ∈ uIcc z.im w.im,
      f (z.re + y * I) = g (z.re + y * I)) :
    rectangleIntegral f z w = rectangleIntegral g z w := by
  unfold rectangleIntegral horizontalIntegral verticalSegmentIntegral
  rw [intervalIntegral.integral_congr hbottom,
    intervalIntegral.integral_congr htop,
    intervalIntegral.integral_congr hright,
    intervalIntegral.integral_congr hleft]

noncomputable def normalizedRectangleIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) (z w : ℂ) : E :=
  (1 / (2 * Real.pi * I)) • rectangleIntegral f z w

def RectangleBorderIntegrable {E : Type*} [NormedAddCommGroup E]
    (f : ℂ → E) (z w : ℂ) : Prop :=
  IntervalIntegrable (fun x ↦ f (x + z.im * I)) volume z.re w.re ∧
  IntervalIntegrable (fun x ↦ f (x + w.im * I)) volume z.re w.re ∧
  IntervalIntegrable (fun y ↦ f (w.re + y * I)) volume z.im w.im ∧
  IntervalIntegrable (fun y ↦ f (z.re + y * I)) volume z.im w.im

theorem RectangleBorderIntegrable.add_integrable {E : Type*} [NormedAddCommGroup E]
    {f g : ℂ → E} {z w : ℂ}
    (hf : RectangleBorderIntegrable f z w)
    (hg : RectangleBorderIntegrable g z w) :
    RectangleBorderIntegrable (fun s ↦ f s + g s) z w :=
  ⟨hf.1.add hg.1, hf.2.1.add hg.2.1,
    hf.2.2.1.add hg.2.2.1, hf.2.2.2.add hg.2.2.2⟩

theorem rectangleBorderIntegrable_fun_sum {E : Type*} [NormedAddCommGroup E]
    {ι : Type*} {T : Finset ι} {f : ι → ℂ → E} {z w : ℂ}
    (hf : ∀ i ∈ T, RectangleBorderIntegrable (f i) z w) :
    RectangleBorderIntegrable (fun s ↦ ∑ i ∈ T, f i s) z w := by
  classical
  induction T using Finset.induction with
  | empty =>
      simp [RectangleBorderIntegrable]
  | @insert i T hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i T)).add_integrable
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

theorem RectangleBorderIntegrable.add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : ℂ → E} {z w : ℂ}
    (hf : RectangleBorderIntegrable f z w)
    (hg : RectangleBorderIntegrable g z w) :
    rectangleIntegral (fun s ↦ f s + g s) z w =
      rectangleIntegral f z w + rectangleIntegral g z w := by
  simp only [rectangleIntegral, horizontalIntegral, verticalSegmentIntegral]
  rw [intervalIntegral.integral_add hf.1 hg.1,
    intervalIntegral.integral_add hf.2.1 hg.2.1,
    intervalIntegral.integral_add hf.2.2.1 hg.2.2.1,
    intervalIntegral.integral_add hf.2.2.2 hg.2.2.2]
  simp only [smul_add]
  grind

theorem RectangleBorderIntegrable.sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : ℂ → E} {z w : ℂ}
    (hf : RectangleBorderIntegrable f z w)
    (hg : RectangleBorderIntegrable g z w) :
    rectangleIntegral (fun s ↦ f s - g s) z w =
      rectangleIntegral f z w - rectangleIntegral g z w := by
  simp only [rectangleIntegral, horizontalIntegral, verticalSegmentIntegral]
  rw [intervalIntegral.integral_sub hf.1 hg.1,
    intervalIntegral.integral_sub hf.2.1 hg.2.1,
    intervalIntegral.integral_sub hf.2.2.1 hg.2.2.1,
    intervalIntegral.integral_sub hf.2.2.2 hg.2.2.2]
  simp only [smul_sub]
  grind

theorem rectangleIntegral_fun_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type*} {T : Finset ι} {f : ι → ℂ → E} {z w : ℂ}
    (hf : ∀ i ∈ T, RectangleBorderIntegrable (f i) z w) :
    rectangleIntegral (fun s ↦ ∑ i ∈ T, f i s) z w =
      ∑ i ∈ T, rectangleIntegral (f i) z w := by
  classical
  induction T using Finset.induction with
  | empty =>
      simp [rectangleIntegral, horizontalIntegral, verticalSegmentIntegral]
  | @insert i T hi ih =>
      simp only [Finset.sum_insert hi]
      change rectangleIntegral
        (fun s ↦ f i s + ∑ j ∈ T, f j s) z w =
          rectangleIntegral (f i) z w +
            ∑ j ∈ T, rectangleIntegral (f j) z w
      rw [(hf i (Finset.mem_insert_self i T)).add]
      · simp_all
      · exact rectangleBorderIntegrable_fun_sum fun j hj ↦
          hf j (Finset.mem_insert_of_mem hj)

theorem rectangleIntegral_translate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) (z w p : ℂ) :
    rectangleIntegral (fun s ↦ f (s - p)) z w =
      rectangleIntegral f (z - p) (w - p) := by
  simp_rw [rectangleIntegral, horizontalIntegral, verticalSegmentIntegral,
    sub_re, sub_im, ← intervalIntegral.integral_comp_sub_right]
  congr <;> ext <;> congr 1 <;> simp [Complex.ext_iff]

theorem normalizedRectangleIntegral_translate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) (z w p : ℂ) :
    normalizedRectangleIntegral (fun s ↦ f (s - p)) z w =
      normalizedRectangleIntegral f (z - p) (w - p) := by
  simp [normalizedRectangleIntegral, rectangleIntegral_translate]

private lemma sq_add_sq_ne_zero {x y : ℝ} (hy : y ≠ 0) :
    x ^ 2 + y ^ 2 ≠ 0 := by
  nlinarith [sq_nonneg x, sq_pos_of_ne_zero hy]

private lemma continuous_self_div_sq_add_sq {y : ℝ} (hy : y ≠ 0) :
    Continuous fun x : ℝ ↦ x / (x ^ 2 + y ^ 2) :=
  continuous_id.div (continuous_id.pow 2 |>.add continuous_const)
    fun _ ↦ sq_add_sq_ne_zero hy

private lemma integral_self_div_sq_add_sq {x₁ x₂ y : ℝ} (hy : y ≠ 0) :
    ∫ x in x₁..x₂, x / (x ^ 2 + y ^ 2) =
      Real.log (x₂ ^ 2 + y ^ 2) / 2 -
        Real.log (x₁ ^ 2 + y ^ 2) / 2 := by
  let F (x : ℝ) : ℝ := Real.log (x ^ 2 + y ^ 2) / 2
  have hderiv {x : ℝ} :
      HasDerivAt F (x / (x ^ 2 + y ^ 2)) x := by
    have hpow :=
      HasDerivAt.add_const (y ^ 2)
        (by simpa using hasDerivAt_pow 2 x)
    convert! (hpow.log (sq_add_sq_ne_zero hy)).div_const 2 using 1
    grind
  have hderiv_eq :
      deriv F = fun x ↦ x / (x ^ 2 + y ^ 2) :=
    funext fun _ ↦ hderiv.deriv
  simp_rw [← hderiv.deriv]
  exact integral_deriv_eq_sub
    (fun _ _ ↦ hderiv.differentiableAt)
    (by simpa only [hderiv_eq] using
      (continuous_self_div_sq_add_sq hy).intervalIntegrable x₁ x₂)

private lemma integral_const_div_sq_add_sq {x₁ x₂ y : ℝ} (hy : y ≠ 0) :
    ∫ x in x₁..x₂, y / (x ^ 2 + y ^ 2) =
      Real.arctan (x₂ / y) - Real.arctan (x₁ / y) := by
  nth_rewrite 1 [← div_mul_cancel₀ x₁ hy, ← div_mul_cancel₀ x₂ hy]
  simp_rw [← mul_integral_comp_mul_right, ← intervalIntegral.integral_const_mul,
    ← integral_one_div_one_add_sq]
  grind

set_option maxHeartbeats 650000 in
private lemma integral_const_div_re_add_im
    {x₁ x₂ y : ℝ} {A : ℂ} (hy : y ≠ 0) :
    ∫ x : ℝ in x₁..x₂, A / (x + y * I) =
      A * (Real.log (x₂ ^ 2 + y ^ 2) / 2 -
        Real.log (x₁ ^ 2 + y ^ 2) / 2) -
      A * I * (Real.arctan (x₂ / y) - Real.arctan (x₁ / y)) := by
  have hpoint {x : ℝ} :
      A / (x + y * I) =
        A * x / (x ^ 2 + y ^ 2) -
          A * I * y / (x ^ 2 + y ^ 2) := by
    have hinv :
        ((x : ℂ) + y * I)⁻¹ =
          (x - I * y) / (x ^ 2 + y ^ 2) := by
      rw [Complex.inv_def, div_eq_mul_inv]
      congr <;> simp [Complex.conj_ofReal, Complex.normSq] <;> ring
    ring_nf
    rw [hinv]
    ring
  have h₁ :
      IntervalIntegrable (fun x : ℝ ↦ A * x / (x ^ 2 + y ^ 2))
        volume x₁ x₂ := by
    apply Continuous.intervalIntegrable
    simp_rw [mul_div_assoc]
    norm_cast
    exact continuous_const.mul
      (continuous_ofReal.comp (continuous_self_div_sq_add_sq hy))
  have h₂ :
      IntervalIntegrable (fun x : ℝ ↦ A * I * y / (x ^ 2 + y ^ 2))
        volume x₁ x₂ := by
    apply Continuous.intervalIntegrable
    simp_rw [mul_div_assoc]
    norm_cast
    exact continuous_const.mul (continuous_ofReal.comp
      (continuous_const.div ((continuous_id.pow 2).add continuous_const)
        fun x => sq_add_sq_ne_zero hy))
  rw [show (fun x : ℝ ↦ A / (x + y * I)) =
      (fun x : ℝ ↦ A * x / (x ^ 2 + y ^ 2) - A * I * y / (x ^ 2 + y ^ 2)) by
        funext x
        exact hpoint,
    intervalIntegral.integral_sub h₁ h₂]
  simp_rw [mul_div_assoc]
  norm_cast
  simp_rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal,
    integral_self_div_sq_add_sq hy,
    integral_const_div_sq_add_sq hy]

private lemma integral_const_div_re_add_self
    {y₁ y₂ x : ℝ} {A : ℂ} (hx : x ≠ 0) :
    ∫ y : ℝ in y₁..y₂, A / (x + y * I) =
      A / I * (Real.log (y₂ ^ 2 + (-x) ^ 2) / 2 -
        Real.log (y₁ ^ 2 + (-x) ^ 2) / 2) -
      A / I * I *
        (Real.arctan (y₂ / -x) - Real.arctan (y₁ / -x)) := by
  have hpoint {y : ℝ} :
      A / (x + y * I) = A / I / (y + (-x : ℂ) * I) := by
    have h₁ : (x : ℂ) + y * I ≠ 0 := by
      intro he
      exact hx (by simpa using congrArg re he)
    have h₂ : (y : ℂ) + (-x : ℂ) * I ≠ 0 := by
      intro he
      exact hx (by simpa using congrArg im he)
    have hden : -(I * (x : ℂ)) + (y : ℂ) ≠ 0 := by grind
    ring_nf
    field_simp [h₁, h₂, hden]
    rw [show (x : ℂ) + y * I =
        I * (-(x * I) + y) by
      have hIx : I * ((x : ℂ) * I) = -x := by
        calc
          I * ((x : ℂ) * I) = x * (I * I) := by ring
          _ = -x := by simp
      grind]
    grind
  have hneg : -x ≠ 0 := neg_ne_zero.mpr hx
  rw [show (fun y : ℝ ↦ A / (x + y * I)) =
      (fun y : ℝ ↦ A / I / (y + (-x : ℂ) * I)) by
        simp_all]
  simpa only [ofReal_neg] using
    (integral_const_div_re_add_im
      (x₁ := y₁) (x₂ := y₂) (A := A / I) hneg)

theorem rectangleIntegral_const_div_id
    {z w c : ℂ}
    (hzre : z.re < 0) (hzim : z.im < 0)
    (hwre : 0 < w.re) (hwim : 0 < w.im) :
    rectangleIntegral (fun s ↦ c / s) z w =
      2 * I * Real.pi * c := by
  simp only [rectangleIntegral, horizontalIntegral, verticalSegmentIntegral,
    smul_eq_mul]
  rw [integral_const_div_re_add_self hzre.ne,
    integral_const_div_re_add_self hwre.ne.symm,
    integral_const_div_re_add_im hzim.ne,
    integral_const_div_re_add_im hwim.ne.symm]
  have h₁ : z.im * w.re⁻¹ = (w.re * z.im⁻¹)⁻¹ := by group
  have h₂ := Real.arctan_inv_of_neg
    (mul_neg_of_pos_of_neg hwre (inv_lt_zero.mpr hzim))
  have h₃ : w.im * z.re⁻¹ = (z.re * w.im⁻¹)⁻¹ := by group
  have h₄ := Real.arctan_inv_of_neg
    (mul_neg_of_neg_of_pos hzre (inv_pos.mpr hwim))
  have h₅ : z.im * z.re⁻¹ = (z.re * z.im⁻¹)⁻¹ := by group
  have h₆ := Real.arctan_inv_of_pos
    (mul_pos_of_neg_of_neg hzre (inv_lt_zero.mpr hzim))
  have h₇ : w.im * w.re⁻¹ = (w.re * w.im⁻¹)⁻¹ := by group
  have h₈ := Real.arctan_inv_of_pos
    (mul_pos hwre (inv_pos.mpr hwim))
  ring_nf
  simp only [one_div, inv_I, mul_neg, neg_mul, I_sq, neg_neg,
    Real.arctan_neg, ofReal_neg, sub_neg_eq_add]
  rw [h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈]
  ring_nf
  simp only [I_sq, ofReal_sub, ofReal_mul, ofReal_ofNat, ofReal_div,
    ofReal_neg, ofReal_one]
  grind

theorem normalizedRectangleIntegral_principal
    {z w p c : ℂ}
    (hzpre : z.re < p.re) (hprew : p.re < w.re)
    (hzpim : z.im < p.im) (hpimw : p.im < w.im) :
    normalizedRectangleIntegral (fun s ↦ c / (s - p)) z w = c := by
  rw [normalizedRectangleIntegral_translate,
    normalizedRectangleIntegral,
    rectangleIntegral_const_div_id]
  · simp only [smul_eq_mul]
    field_simp
  all_goals simp [*]

theorem rectangleIntegral_principal
    {z w p c : ℂ}
    (hzpre : z.re < p.re) (hprew : p.re < w.re)
    (hzpim : z.im < p.im) (hpimw : p.im < w.im) :
    rectangleIntegral (fun s ↦ c / (s - p)) z w =
      2 * Real.pi * I * c := by
  have h :=
    normalizedRectangleIntegral_principal
      (z := z) (w := w) (p := p) (c := c)
      hzpre hprew hzpim hpimw
  rw [normalizedRectangleIntegral] at h
  simp only [smul_eq_mul] at h
  have hconst : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp
  grind

end NumberField.Odlyzko

end
end

end

section

namespace FurioLombardo.M2

open Real

noncomputable def logDerivGamma (x : ℝ) : ℝ := deriv Real.Gamma x / Real.Gamma x

noncomputable def zimmertS2 (r₁ r₂ : ℕ) (γ α : ℝ) : ℝ :=
  r₁ * (-logDerivGamma ((1 + γ) / 2) - Real.log (Real.Gamma (1 / 2 + γ))
        + Real.log (Real.Gamma (1 + γ)) + Real.log π / 2)
  + r₂ * (-2 * logDerivGamma (1 + γ) + 2 * Real.log 2 + Real.log (1 / 2 + γ) + Real.log π)
  - 2 / (γ - α)
  - Real.log ((1 + α⁻¹) * ((1 + γ⁻¹) ^ 2)⁻¹ * (1 + (2 * γ - α)⁻¹)⁻¹)

end FurioLombardo.M2

end

section

namespace FurioLombardo.M2.Zimmert

open Complex

noncomputable def Rz (α β : ℝ) (s : ℂ) : ℂ :=
  (s + α) / ((s + β) * (s + 1 - β) * (s + 1 - α))

noncomputable def rz (α β : ℝ) (s : ℂ) : ℂ :=
  (s + α) / ((s + 1 - β) * (s + 1 - α))

noncomputable def Gz (a b : ℕ) (s : ℂ) : ℂ :=
  Gamma (s / 2) ^ a * Gamma ((s + 1) / 2) ^ b

noncomputable def iG1 (a b : ℕ) (s : ℂ) : ℂ :=
  (Gamma (s / 2 + 1))⁻¹ ^ a * (Gamma ((s + 3) / 2))⁻¹ ^ b

noncomputable def dser {ι : Type*} (μ : ι → ℝ) (s : ℂ) : ℂ :=
  ∑' j, ((μ j : ℝ) : ℂ) ^ (-s)

noncomputable def dserR {ι : Type*} (μ : ι → ℝ) (σ : ℝ) : ℝ :=
  ∑' j, μ j ^ (-σ)

structure ZData (a b : ℕ) (ιf ιg : Type*) where
  A : ℝ
  hA : 0 < A
  ν : ιf → ℝ
  μ : ιg → ℝ
  hν : ∀ i, 1 ≤ ν i
  hμ : ∀ j, 1 ≤ μ j
  hνs : ∀ σ : ℝ, 1 < σ → Summable fun i => ν i ^ (-σ)
  hμs : ∀ σ : ℝ, 1 < σ → Summable fun j => μ j ^ (-σ)
  Lf : ℂ → ℂ
  Lg : ℂ → ℂ
  κ : ℂ
  hLf : Differentiable ℂ Lf
  hfe : ∀ s, Lf s = Lg (1 - s)
  hstrip : ∀ σ₁ σ₂ : ℝ, ∃ M : ℝ, ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ → ‖Lf s‖ ≤ M
  hdf : ∀ s : ℂ, 1 < s.re → Lf s - κ / s + κ / (s - 1) = (A : ℂ) ^ s * Gz a b s * dser ν s
  hdg : ∀ s : ℂ, 1 < s.re → Lg s - κ / s + κ / (s - 1) = (A : ℂ) ^ s * Gz a b s * dser μ s

namespace ZData

variable {a b : ℕ} {ιf ιg : Type*} (D : ZData a b ιf ιg)

noncomputable def Λf (s : ℂ) : ℂ := D.Lf s - D.κ / s + D.κ / (s - 1)

noncomputable def Λg (s : ℂ) : ℂ := D.Lg s - D.κ / s + D.κ / (s - 1)

end ZData

noncomputable def xz (a b : ℕ) (A α β : ℝ) : ℝ :=
  A * (α * (1 + β) * (2 - β) * (2 - α)) / (β * (1 - β) * (1 - α) * (1 + α))
    * (Real.Gamma (3 / 2) ^ a / Real.Gamma (3 / 2) ^ b)

noncomputable def Tz (a b : ℕ) (β : ℝ) : ℝ :=
  Real.Gamma ((1 + β) / 2) ^ a * Real.Gamma (1 + β / 2) ^ b
    / (Real.Gamma (1 - β / 2) ^ a * Real.Gamma ((3 - β) / 2) ^ b)

end FurioLombardo.M2.Zimmert

end

section

namespace FurioLombardo.M2

open Real

lemma logDerivGamma_eq_re_digamma {x : ℝ} (hx : 0 < x) :
    logDerivGamma x = (Complex.digamma (x : ℂ)).re := by
  have hne : ∀ m : ℕ, (x : ℂ) ≠ -(m : ℂ) := by
    intro m h
    have h' := congrArg Complex.re h
    simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at h'
    have : (0 : ℝ) ≤ m := m.cast_nonneg
    linarith
  have hd : HasDerivAt Complex.Gamma (deriv Complex.Gamma x) x :=
    (Complex.differentiableAt_Gamma _ hne).hasDerivAt
  have hr : HasDerivAt (fun y : ℝ => (Complex.Gamma y).re) (deriv Complex.Gamma x).re x :=
    hd.real_of_complex
  have hfun : (fun y : ℝ => (Complex.Gamma y).re) = Real.Gamma := by
    funext y
    rw [Complex.Gamma_ofReal, Complex.ofReal_re]
  rw [hfun] at hr
  unfold logDerivGamma
  rw [hr.deriv, Complex.digamma_def, logDeriv_apply, Complex.Gamma_ofReal, Complex.div_ofReal_re]

lemma complex_log_two : Complex.log 2 = ((Real.log 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_log (by norm_num)]
  norm_num

lemma digamma_three_halves :
    Complex.digamma (3 / 2) = 2 - 2 * ((Real.log 2 : ℝ) : ℂ) - (eulerMascheroniConstant : ℂ) := by
  have hs : ∀ m : ℕ, (1 / 2 : ℂ) ≠ -(m : ℂ) := by
    intro m h
    have h' := congrArg Complex.re h
    norm_num at h'
    have : (0 : ℝ) ≤ m := m.cast_nonneg
    linarith
  have h := Complex.digamma_apply_add_one (1 / 2) hs
  rw [show (1 / 2 : ℂ) + 1 = 3 / 2 by norm_num, Complex.digamma_one_half, complex_log_two] at h
  rw [h]
  ring

lemma cot_pi_quarter : Complex.cot ((π : ℂ) * (1 / 4)) = 1 := by
  rw [show (π : ℂ) * (1 / 4) = ((π / 4 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cot,
    Real.cot_eq_cos_div_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have : (√2 / 2 : ℝ) ≠ 0 := by positivity
  rw [div_self this, Complex.ofReal_one]

lemma digamma_three_quarters :
    Complex.digamma (3 / 4) = (π : ℂ) / 2 - 3 * ((Real.log 2 : ℝ) : ℂ)
      - (eulerMascheroniConstant : ℂ) := by
  have hz : ∀ n : ℤ, (1 / 4 : ℂ) ≠ n := by
    intro n h
    have h' := congrArg Complex.re h
    norm_num at h'
    have h1 : (0 : ℝ) < n := by linarith
    have h2 : (n : ℝ) < 1 := by linarith
    have h1' : (0 : ℤ) < n := by exact_mod_cast h1
    have h2' : n < (1 : ℤ) := by exact_mod_cast h2
    omega
  have hm : ∀ m : ℕ, 2 * (1 / 4 : ℂ) ≠ -(m : ℂ) := by
    intro m h
    have h' := congrArg Complex.re h
    norm_num at h'
    have : (0 : ℝ) ≤ m := m.cast_nonneg
    linarith
  have e1 := Complex.digamma_one_sub hz
  rw [show (1 : ℂ) - 1 / 4 = 3 / 4 by norm_num, cot_pi_quarter, mul_one] at e1
  have e2 := Complex.digamma_two_mul hm
  rw [show 2 * (1 / 4 : ℂ) = 1 / 2 by norm_num, show (1 / 4 : ℂ) + 1 / 2 = 3 / 4 by norm_num,
    Complex.digamma_one_half, complex_log_two] at e2
  linear_combination (1 / 2 : ℂ) * e1 - e2

lemma logDerivGamma_three_halves :
    logDerivGamma (3 / 2) = 2 - 2 * Real.log 2 - eulerMascheroniConstant := by
  rw [logDerivGamma_eq_re_digamma (by norm_num)]
  rw [show (((3 / 2 : ℝ)) : ℂ) = 3 / 2 by push_cast; ring, digamma_three_halves]
  simp [Complex.log_re]

lemma logDerivGamma_three_quarters :
    logDerivGamma (3 / 4) = π / 2 - 3 * Real.log 2 - eulerMascheroniConstant := by
  rw [logDerivGamma_eq_re_digamma (by norm_num)]
  rw [show (((3 / 4 : ℝ)) : ℂ) = 3 / 4 by push_cast; ring, digamma_three_quarters]
  simp [Complex.log_re]

lemma Gamma_three_halves : Real.Gamma (3 / 2) = √π / 2 := by
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]
  ring

lemma log_Gamma_three_halves : Real.log (Real.Gamma (3 / 2)) = Real.log π / 2 - Real.log 2 := by
  rw [Gamma_three_halves, Real.log_div (by positivity) (by norm_num), Real.log_sqrt pi_pos.le]

lemma log_one_sub_le_series {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (n : ℕ) :
    Real.log (1 - x)
      ≤ -(∑ i ∈ Finset.range n, x ^ (i + 1) / (i + 1)) + x ^ (n + 1) / (1 - x) := by
  have h := Real.abs_log_sub_add_sum_range_le (show |x| < 1 by rw [abs_of_nonneg h0]; exact h1) n
  rw [abs_of_nonneg h0] at h
  have := (abs_le.mp h).2
  linarith

lemma series_le_log_one_sub {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (n : ℕ) :
    -(∑ i ∈ Finset.range n, x ^ (i + 1) / (i + 1)) - x ^ (n + 1) / (1 - x)
      ≤ Real.log (1 - x) := by
  have h := Real.abs_log_sub_add_sum_range_le (show |x| < 1 by rw [abs_of_nonneg h0]; exact h1) n
  rw [abs_of_nonneg h0] at h
  have := (abs_le.mp h).1
  linarith

lemma log_succ_sub_log_le {n : ℝ} (hn : 0 < n) :
    Real.log (n + 1) - Real.log n ≤ (1 / n + 1 / (n + 1)) / 2 := by
  set y : ℝ := 1 / (2 * n + 1) with hy
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y < 1 := by rw [hy, div_lt_one (by linarith)]; linarith
  have hy2 : y ^ 2 < 1 := by nlinarith
  have hS := Real.hasSum_log_one_add_inv hn
  have hG : HasSum (fun k : ℕ => 2 * y * (y ^ 2) ^ k) (2 * y * (1 - y ^ 2)⁻¹) :=
    (hasSum_geometric_of_lt_one (by positivity) hy2).mul_left (2 * y)
  have hle : Real.log (1 + n⁻¹) ≤ 2 * y * (1 - y ^ 2)⁻¹ := by
    refine hasSum_le (fun k => ?_) hS hG
    have hk : (1 : ℝ) / (2 * k + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (0 : ℝ) ≤ k := k.cast_nonneg
      linarith
    have hp : 0 ≤ y ^ (2 * k + 1) := pow_nonneg hy0 _
    calc 2 * (1 / (2 * (k : ℝ) + 1)) * (1 / (2 * n + 1)) ^ (2 * k + 1)
        = 2 * (1 / (2 * (k : ℝ) + 1)) * y ^ (2 * k + 1) := by rw [hy]
      _ ≤ 2 * 1 * y ^ (2 * k + 1) := by gcongr
      _ = 2 * y * (y ^ 2) ^ k := by rw [← pow_mul, pow_succ]; ring
  have hlog : Real.log (1 + n⁻¹) = Real.log (n + 1) - Real.log n := by
    rw [← Real.log_div (by linarith) hn.ne', show 1 + n⁻¹ = (n + 1) / n by field_simp]
  have h2n : (2 * n + 1) ≠ 0 := by positivity
  have h1y : 1 - y ^ 2 = 4 * n * (n + 1) / (2 * n + 1) ^ 2 := by
    rw [hy]
    field_simp
    ring
  have heq : 2 * y * (1 - y ^ 2)⁻¹ = (1 / n + 1 / (n + 1)) / 2 := by
    rw [h1y, hy]
    field_simp
    ring
  linarith

noncomputable def emLower (n : ℕ) : ℝ := harmonic n - Real.log n - 1 / (2 * n)

lemma emLower_le_succ {n : ℕ} (hn : 1 ≤ n) : emLower n ≤ emLower (n + 1) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := log_succ_sub_log_le hn'
  unfold emLower
  rw [harmonic_succ]
  push_cast
  have e1 : (1 : ℝ) / (2 * n) = (1 / n) / 2 := by ring
  have e2 : (1 : ℝ) / (2 * (n + 1)) = (1 / (n + 1)) / 2 := by
    field_simp
  rw [inv_eq_one_div, e1, e2]
  linarith

lemma emLower_mono {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) : emLower n ≤ emLower m := by
  induction m, hnm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact ih.trans (emLower_le_succ (hn.trans hm))

lemma tendsto_emLower :
    Filter.Tendsto emLower Filter.atTop (nhds eulerMascheroniConstant) := by
  have h1 := Real.tendsto_harmonic_sub_log
  have h2 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (2 * n)) Filter.atTop (nhds 0) := by
    have := tendsto_one_div_atTop_nhds_zero_nat.const_mul (1 / 2 : ℝ)
    rw [mul_zero] at this
    refine this.congr (fun n => ?_)
    ring
  have h3 := h1.sub h2
  rw [sub_zero] at h3
  exact h3

lemma emLower_le_eulerMascheroniConstant {n : ℕ} (hn : 1 ≤ n) :
    emLower n ≤ eulerMascheroniConstant :=
  ge_of_tendsto tendsto_emLower
    (Filter.eventually_atTop.2 ⟨n, fun _ hm => emLower_mono hn hm⟩)

lemma harmonic_sixteen : harmonic 16 = 2436559 / 720720 := by
  simp [harmonic, Finset.sum_range_succ]
  norm_num

lemma eulerMascheroniConstant_ge :
    2436559 / 720720 - 4 * Real.log 2 - 1 / 32 ≤ eulerMascheroniConstant := by
  have h := emLower_le_eulerMascheroniConstant (n := 16) (by norm_num)
  have hH : ((harmonic 16 : ℚ) : ℝ) = 2436559 / 720720 := by
    rw [harmonic_sixteen]
    push_cast
    ring
  have hl : Real.log ((16 : ℕ) : ℝ) = 4 * Real.log 2 := by
    rw [show ((16 : ℕ) : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    push_cast
    ring
  unfold emLower at h
  rw [hH, hl] at h
  have e : (1 : ℝ) / (2 * ((16 : ℕ) : ℝ)) = 1 / 32 := by norm_num
  rw [e] at h
  exact h

lemma log_seven_le : Real.log 7 ≤ 3 * Real.log 2 - 13353 / 100000 := by
  have h := log_one_sub_le_series (x := 1 / 8) (by norm_num) (by norm_num) 6
  have hs : -(∑ i ∈ Finset.range 6, (1 / 8 : ℝ) ^ (i + 1) / (i + 1))
      + (1 / 8 : ℝ) ^ (6 + 1) / (1 - 1 / 8) ≤ -13353 / 100000 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have h7 : Real.log 7 = 3 * Real.log 2 + Real.log (1 - 1 / 8) := by
    rw [show (1 : ℝ) - 1 / 8 = 7 / 8 by norm_num, Real.log_div (by norm_num) (by norm_num),
      show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    push_cast
    ring
  linarith

lemma log_pi_ge : 2 * Real.log 2 - 24172 / 100000 ≤ Real.log π := by
  have h := series_le_log_one_sub (x := 2147 / 10000) (by norm_num) (by norm_num) 6
  have hs : -24172 / 100000 ≤ -(∑ i ∈ Finset.range 6, (2147 / 10000 : ℝ) ^ (i + 1) / (i + 1))
      - (2147 / 10000 : ℝ) ^ (6 + 1) / (1 - 2147 / 10000) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have hq : Real.log (1 - 2147 / 10000) ≤ Real.log (π / 4) :=
    Real.log_le_log (by norm_num) (by linarith [Real.pi_gt_d6])
  have hπ : Real.log π = 2 * Real.log 2 + Real.log (π / 4) := by
    rw [Real.log_div pi_ne_zero (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring
  linarith

lemma log_ratio_ge : 3698 / 10000 ≤ Real.log (207 / 143) := by
  have h := log_one_sub_le_series (x := 64 / 207) (by norm_num) (by norm_num) 8
  have hs : -(∑ i ∈ Finset.range 8, (64 / 207 : ℝ) ^ (i + 1) / (i + 1))
      + (64 / 207 : ℝ) ^ (8 + 1) / (1 - 64 / 207) ≤ -3698 / 10000 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have he : Real.log (207 / 143) = -Real.log (1 - 64 / 207) := by
    rw [show (1 : ℝ) - 64 / 207 = (207 / 143)⁻¹ by norm_num, Real.log_inv, neg_neg]
  linarith

end FurioLombardo.M2

end
