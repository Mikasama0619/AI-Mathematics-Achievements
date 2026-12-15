import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Set
open scoped Interval

/-- Integrate the prescribed square-root majorant before estimating the patch energy. -/
theorem Conjectures.TriangleLogSaving.K091 : (∀ (C0 B0 C1 : ℝ), 0 ≤ C0 → 0 ≤ B0 → 0 ≤ C1 →
  ∃ C : ℝ, 0 < C ∧
    ∀ (N x0 : ℝ) (g0 : ℝ → ℝ),
      16 ≤ N → 2 ≤ x0 → 2 * x0 ≤ N → x0 ≤ C0 * Real.sqrt N * Real.log N →
      (∀ u ∈ Set.Icc (1 : ℝ) x0, |g0 u| ≤ B0 + C1 * Real.sqrt (Real.log N / u)) →
      IntervalIntegrable g0 MeasureTheory.volume 1 x0 →
      (∀ y ∈ Set.Icc (1 : ℝ) x0,
        |∫ u in (1 : ℝ)..y, g0 u| ≤ B0 * (y - 1) + 2 * C1 * Real.sqrt (y * Real.log N)) ∧
      (∫ u in (1 : ℝ)..x0, |g0 u|) ^ 2 ≤ C * (Real.sqrt N * (Real.log N) ^ 2 + x0 ^ 2)) := by
  intro C0 B0 C1 hC0 hB0 hC1
  let C : ℝ := 1 + 2 * B0 ^ 2 + 8 * C1 ^ 2 * C0
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro N x0 g0 hN hx0 _ hx hdom hint
  let L : ℝ := Real.log N
  have hL : 0 ≤ L := Real.log_nonneg (by linarith)
  have hx1 : 1 ≤ x0 := by linarith
  let D : ℝ → ℝ := fun u => B0 + C1 * Real.sqrt (L / u)
  let F : ℝ → ℝ := fun u => B0 * u + 2 * C1 * Real.sqrt L * Real.sqrt u
  have hDcont : ContinuousOn D (Ici 1) := by
    exact continuousOn_const.add (continuousOn_const.mul
      (Real.continuous_sqrt.comp_continuousOn
        (continuousOn_const.div continuous_id.continuousOn
          (fun _ hu => ne_of_gt (zero_lt_one.trans_le hu)))))
  have hF (u : ℝ) (hu : 1 ≤ u) : HasDerivAt F (D u) u := by
    have hu0 : 0 < u := zero_lt_one.trans_le hu
    have hh : HasDerivAt F
        (B0 + (2 * C1 * Real.sqrt L) * (1 / (2 * Real.sqrt u))) u := by
      have hlin : HasDerivAt (fun v : ℝ => B0 * v) B0 u :=
        hasDerivAt_const_mul B0
      have hroot : HasDerivAt (fun v : ℝ => 2 * C1 * Real.sqrt L * Real.sqrt v)
          (2 * C1 * Real.sqrt L * (1 / (2 * Real.sqrt u))) u :=
        (Real.hasDerivAt_sqrt hu0.ne').const_mul _
      exact hlin.fun_add hroot
    convert hh using 1
    dsimp only [D]
    rw [Real.sqrt_div hL]
    field_simp [(Real.sqrt_pos.2 hu0).ne']
  have hAbs (y : ℝ) (hy : y ∈ Icc (1 : ℝ) x0) :
      (∫ u in (1 : ℝ)..y, |g0 u|) ≤ B0 * (y - 1) + 2 * C1 * Real.sqrt (y * L) := by
    have hI : IntervalIntegrable g0 MeasureTheory.volume 1 y := by
      apply hint.mono_set
      rw [uIcc_of_le hy.1, uIcc_of_le hx1]
      exact Icc_subset_Icc_right hy.2
    have hID : IntervalIntegrable D MeasureTheory.volume 1 y :=
      (hDcont.mono (fun _ hu => (hu : _ ∈ Icc (1 : ℝ) y).1)).intervalIntegrable_of_Icc hy.1
    have hCalc : (∫ u in (1 : ℝ)..y, D u) = F y - F 1 := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hID
      intro u hu
      rw [uIcc_of_le hy.1] at hu
      exact hF u hu.1
    calc
      (∫ u in (1 : ℝ)..y, |g0 u|) ≤ (∫ u in (1 : ℝ)..y, D u) :=
        intervalIntegral.integral_mono_on hy.1 hI.abs hID (fun u hu => hdom u ⟨hu.1, hu.2.trans hy.2⟩)
      _ = F y - F 1 := hCalc
      _ ≤ B0 * (y - 1) + 2 * C1 * Real.sqrt (y * L) := by
        dsimp only [F]
        rw [Real.sqrt_one, mul_comm y L, Real.sqrt_mul hL]
        have hp : 0 ≤ 2 * C1 * Real.sqrt L := by positivity
        nlinarith only [hp]
  constructor
  · intro y hy
    exact (intervalIntegral.abs_integral_le_integral_abs hy.1).trans (hAbs y hy)
  let J := ∫ u in (1 : ℝ)..x0, |g0 u|
  let a := B0 * x0
  let b := 2 * C1 * Real.sqrt (x0 * L)
  have hJ0 : 0 ≤ J := intervalIntegral.integral_nonneg_of_forall hx1 (fun u => abs_nonneg (g0 u))
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hJ : J ≤ a + b :=
    (hAbs x0 ⟨hx1, le_rfl⟩).trans (by dsimp [a, b]; nlinarith only [hB0])
  have hxL : x0 * L ≤ C0 * Real.sqrt N * L ^ 2 := by
    calc
      x0 * L ≤ (C0 * Real.sqrt N * L) * L := mul_le_mul_of_nonneg_right hx hL
      _ = _ := by ring
  have hCleft : 2 * B0 ^ 2 ≤ C := by
    dsimp only [C]
    have hp : 0 ≤ 8 * C1 ^ 2 * C0 := by positivity
    linarith only [hp]
  have hCright : 8 * C1 ^ 2 * C0 ≤ C := by
    dsimp only [C]
    nlinarith only [sq_nonneg B0]
  change J ^ 2 ≤ C * (Real.sqrt N * L ^ 2 + x0 ^ 2)
  calc
    J ^ 2 ≤ (a + b) ^ 2 := (sq_le_sq₀ hJ0 (add_nonneg ha hb)).mpr hJ
    _ ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith only [sq_nonneg (a - b)]
    _ = 2 * B0 ^ 2 * x0 ^ 2 + 8 * C1 ^ 2 * (x0 * L) := by
      unfold a b
      rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg (by linarith) hL)]
      ring
    _ ≤ 2 * B0 ^ 2 * x0 ^ 2 + 8 * C1 ^ 2 * (C0 * Real.sqrt N * L ^ 2) := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hxL (show 0 ≤ 8 * C1 ^ 2 by positivity))
    _ ≤ C * (Real.sqrt N * L ^ 2 + x0 ^ 2) := by
      have h₁ := mul_le_mul_of_nonneg_right hCleft (sq_nonneg x0)
      have h₂ := mul_le_mul_of_nonneg_right hCright
        (show 0 ≤ Real.sqrt N * L ^ 2 by positivity)
      rw [mul_add]
      nlinarith only [h₁, h₂]
