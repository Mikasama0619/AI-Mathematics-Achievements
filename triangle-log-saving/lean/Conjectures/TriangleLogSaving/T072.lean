import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

private theorem t072_upper
    (l r B : ℝ) (Z Z' Z'' : ℝ → ℝ)
    (hlr : l < r) (hB : 0 ≤ B)
    (hd : ∀ x ∈ Set.Icc l r, HasDerivAt Z (Z' x) x ∧ HasDerivAt Z' (Z'' x) x)
    (hZ'' : ∀ x ∈ Set.Icc l r, -B ≤ Z'' x)
    (hZl : Z l = 0) (hZr : Z r = 0) :
    ∀ x ∈ Set.Icc l r, Z x ≤ (B / 8) * (r - l) ^ 2 := by
  let Q : ℝ → ℝ := fun x => (B / 2) * ((x - l) * (r - x))
  let Q' : ℝ → ℝ := fun x => (B / 2) * (r + l - 2 * x)
  have hQ (x : ℝ) : HasDerivAt Q (Q' x) x := by
    have hdL := (hasDerivAt_id' x).sub_const l
    have hdR := (hasDerivAt_id' x).const_sub r
    convert (hdL.mul hdR).const_mul (B / 2) using 1
    dsimp only [Q']
    ring
  have hQ' (x : ℝ) : HasDerivAt Q' (-B) x := by
    have hd2 : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
      simpa only [mul_one] using (hasDerivAt_id' x).const_mul (2 : ℝ)
    convert (hd2.const_sub (r + l)).const_mul (B / 2) using 1
    ring
  let F : ℝ → ℝ := fun x => Z x - Q x
  let F' : ℝ → ℝ := fun x => Z' x - Q' x
  have hF (x : ℝ) (hx : x ∈ Set.Icc l r) : HasDerivAt F (F' x) x :=
    (hd x hx).1.sub (hQ x)
  have hF' (x : ℝ) (hx : x ∈ Set.Icc l r) :
      HasDerivAt F' (Z'' x + B) x := by
    have hsub : HasDerivAt F' (Z'' x - (-B)) x := (hd x hx).2.sub (hQ' x)
    simpa only [sub_neg_eq_add] using hsub
  have hconv : ConvexOn ℝ (Set.Icc l r) F := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc l r)
      (f' := F') (f'' := fun x => Z'' x + B)
      (fun x hx => (hF x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hF x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => (hF' x (interior_subset hx)).hasDerivWithinAt) ?_
    intro x hx
    linarith only [hZ'' x (interior_subset hx)]
  intro x hx
  have hzeroL : F l = 0 := by simp [F, Q, hZl]
  have hzeroR : F r = 0 := by simp [F, Q, hZr]
  have hFx := hconv.le_max_of_mem_Icc
    (Set.left_mem_Icc.mpr hlr.le) (Set.right_mem_Icc.mpr hlr.le) hx
  rw [hzeroL, hzeroR, max_self] at hFx
  have hprod : (x - l) * (r - x) ≤ (r - l) ^ 2 / 4 := by
    nlinarith only [sq_nonneg (2 * x - l - r)]
  calc
    Z x ≤ Q x := sub_nonpos.mp hFx
    _ ≤ (B / 2) * ((r - l) ^ 2 / 4) :=
      mul_le_mul_of_nonneg_left hprod (div_nonneg hB (by norm_num))
    _ = (B / 8) * (r - l) ^ 2 := by ring

theorem Conjectures.TriangleLogSaving.T072 :
∀ (x1 x2 B2 : ℝ) (Z Z' Z'' : ℝ → ℝ),
  x1 < x2 → 0 ≤ B2 →
  (∀ x ∈ Set.Icc x1 x2, HasDerivAt Z (Z' x) x ∧ HasDerivAt Z' (Z'' x) x) →
  (∀ x ∈ Set.Icc x1 x2, |Z'' x| ≤ B2) →
  Z x1 = 0 → Z x2 = 0 →
  (∀ x ∈ Set.Icc x1 x2, |Z x| ≤ (B2 / 8) * (x2 - x1) ^ 2) ∧
  (B2 = 0 → ∀ x ∈ Set.Icc x1 x2, Z x = 0) ∧
  (0 < B2 → ∀ (A x0 : ℝ), 0 ≤ A → x0 ∈ Set.Icc x1 x2 → 0 < |Z x0| →
    max 0 (Real.log (1 / |Z x0|)) ≤ A →
    Real.sqrt (8 / B2) * Real.exp (-A / 2) ≤ x2 - x1) := by
  intro x1 x2 B2 Z Z' Z'' hx12 hB hd hbound hZ1 hZ2
  have hpos := t072_upper x1 x2 B2 Z Z' Z'' hx12 hB hd
    (fun x hx => (abs_le.mp (hbound x hx)).1) hZ1 hZ2
  have hneg := t072_upper x1 x2 B2 (-Z) (-Z') (-Z'') hx12 hB
    (fun x hx => ⟨(hd x hx).1.neg, (hd x hx).2.neg⟩)
    (fun x hx => neg_le_neg (abs_le.mp (hbound x hx)).2)
    (by change -Z x1 = 0; rw [hZ1, neg_zero])
    (by change -Z x2 = 0; rw [hZ2, neg_zero])
  have hval (x : ℝ) (hx : x ∈ Set.Icc x1 x2) : |Z x| ≤ (B2 / 8) * (x2 - x1) ^ 2 :=
    abs_le.mpr ⟨neg_le.mp (hneg x hx), hpos x hx⟩
  refine ⟨hval, ?_, ?_⟩
  · intro h0 x hx
    have hh := hval x hx
    rw [h0, zero_div, zero_mul] at hh
    exact abs_eq_zero.mp (le_antisymm hh (abs_nonneg _))
  · intro hBp A x0 _ hx0 hzp hBudget
    have hlog : -A ≤ Real.log |Z x0| := by
      have h := (le_max_right 0 (Real.log (1 / |Z x0|))).trans hBudget
      rw [one_div, Real.log_inv] at h
      linarith only [h]
    have he := (Real.le_log_iff_exp_le hzp).mp hlog
    have hLower := he.trans (hval x0 hx0)
    have hcoef : 0 ≤ 8 / B2 := div_nonneg (by norm_num) hBp.le
    have hsq :
        (Real.sqrt (8 / B2) * Real.exp (-A / 2)) ^ 2 = (8 / B2) * Real.exp (-A) := by
      rw [mul_pow, Real.sq_sqrt hcoef, pow_two, ← Real.exp_add]
      rw [show -A / 2 + -A / 2 = -A by ring]
    have hScale : (8 / B2) * Real.exp (-A) ≤ (x2 - x1) ^ 2 := by
      calc
        _ ≤ (8 / B2) * ((B2 / 8) * (x2 - x1) ^ 2) := mul_le_mul_of_nonneg_left hLower hcoef
        _ = _ := by field_simp
    exact le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (sub_nonneg.mpr hx12.le)
      (hsq.trans_le hScale)
