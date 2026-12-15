import Mathlib.Analysis.Complex.LocallyUniformLimit
import Conjectures.Goldbach.Anon16Fermat5p17.ZimThree
import Conjectures.Goldbach.Anon16Fermat5p17.ZimFive

/- Adapted with changed modules for 5p17 from mt0-svg/furio-lombardo-quartic
at revision 3de560554b6c666e290e57d13402f3fac6395e1f, Apache-2.0.
-/

section

namespace FurioLombardo.M2.Zimmert

open scoped Topology Filter

theorem Tz_half (a b : ℕ) : Tz a b (1 / 2) = 1 := by
  unfold Tz
  have hpos34 : Real.Gamma (3/4 : ℝ) > 0 := Real.Gamma_pos_of_pos (by norm_num)
  have hpos54 : Real.Gamma (5/4 : ℝ) > 0 := Real.Gamma_pos_of_pos (by norm_num)
  have h34ne : Real.Gamma (3/4 : ℝ) ^ a ≠ 0 := pow_ne_zero _ (by linarith)
  have h54ne : Real.Gamma (5/4 : ℝ) ^ b ≠ 0 := pow_ne_zero _ (by linarith)
  have hdenom : Real.Gamma (3/4 : ℝ) ^ a * Real.Gamma (5/4 : ℝ) ^ b ≠ 0 := mul_ne_zero h34ne h54ne
  field_simp [hdenom]
  norm_num

set_option maxHeartbeats 550000 in
theorem hasDerivAt_log_Tz (a b : ℕ) :
    HasDerivAt (fun β : ℝ => Real.log (Tz a b β))
      (a * logDerivGamma (3 / 4) + b * logDerivGamma (5 / 4)) (1 / 2) := by

  have hpos34 : 0 < (3/4 : ℝ) := by norm_num
  have hpos54 : 0 < (5/4 : ℝ) := by norm_num

  have hne34 : ∀ m : ℕ, (3/4 : ℝ) ≠ -(m : ℝ) := by
    intro m
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    linarith
  have hne54 : ∀ m : ℕ, (5/4 : ℝ) ≠ -(m : ℝ) := by
    intro m
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    linarith

  have hpos_eventually : ∀ᶠ (β : ℝ) in 𝓝 (1/2 : ℝ),
    0 < (1 + β) / 2 ∧ 0 < 1 + β / 2 ∧ 0 < 1 - β / 2 ∧ 0 < (3 - β) / 2 := by
    have h1 : ContinuousAt (fun (β : ℝ) => (1 + β) / 2) (1/2) :=
      ((continuousAt_const.add continuousAt_id).div_const 2)
    have h2 : ContinuousAt (fun (β : ℝ) => 1 + β / 2) (1/2) :=
      (continuousAt_const.add ((continuousAt_id).div_const 2))
    have h3 : ContinuousAt (fun (β : ℝ) => 1 - β / 2) (1/2) :=
      (continuousAt_const.sub ((continuousAt_id).div_const 2))
    have h4 : ContinuousAt (fun (β : ℝ) => (3 - β) / 2) (1/2) :=
      ((continuousAt_const (x := (1/2 : ℝ)) (y := (3 : ℝ))).sub continuousAt_id).div_const 2
    have hp1 : 0 < ((1 + (1/2 : ℝ)) / 2) := by norm_num
    have hp2 : 0 < (1 + (1/2 : ℝ) / 2) := by norm_num
    have hp3 : 0 < (1 - (1/2 : ℝ) / 2) := by norm_num
    have hp4 : 0 < ((3 - (1/2 : ℝ)) / 2) := by norm_num
    have hpos1 : ∀ᶠ β in 𝓝 (1/2 : ℝ), 0 < (1 + β) / 2 :=
      h1.eventually (lt_mem_nhds hp1)
    have hpos2 : ∀ᶠ β in 𝓝 (1/2 : ℝ), 0 < 1 + β / 2 :=
      h2.eventually (lt_mem_nhds hp2)
    have hpos3 : ∀ᶠ β in 𝓝 (1/2 : ℝ), 0 < 1 - β / 2 :=
      h3.eventually (lt_mem_nhds hp3)
    have hpos4 : ∀ᶠ β in 𝓝 (1/2 : ℝ), 0 < (3 - β) / 2 :=
      h4.eventually (lt_mem_nhds hp4)
    filter_upwards [hpos1, hpos2, hpos3, hpos4] with β h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩

  have h_eq : ∀ᶠ (β : ℝ) in 𝓝 (1/2 : ℝ),
    Real.log (Tz a b β) = (a : ℝ) * Real.log (Real.Gamma ((1 + β) / 2)) + (b : ℝ) * Real.log (Real.Gamma (1 + β / 2)) -
    (a : ℝ) * Real.log (Real.Gamma (1 - β / 2)) - (b : ℝ) * Real.log (Real.Gamma ((3 - β) / 2)) := by
    filter_upwards [hpos_eventually] with β ⟨h1, h2, h3, h4⟩
    unfold Tz
    have hG1 : Real.Gamma ((1 + β) / 2) ≠ 0 := (Real.Gamma_pos_of_pos h1).ne'
    have hG2 : Real.Gamma (1 + β / 2) ≠ 0 := (Real.Gamma_pos_of_pos h2).ne'
    have hG3 : Real.Gamma (1 - β / 2) ≠ 0 := (Real.Gamma_pos_of_pos h3).ne'
    have hG4 : Real.Gamma ((3 - β) / 2) ≠ 0 := (Real.Gamma_pos_of_pos h4).ne'
    calc
      Real.log (Real.Gamma ((1 + β) / 2) ^ a * Real.Gamma (1 + β / 2) ^ b /
        (Real.Gamma (1 - β / 2) ^ a * Real.Gamma ((3 - β) / 2) ^ b))
      = Real.log (Real.Gamma ((1 + β) / 2) ^ a * Real.Gamma (1 + β / 2) ^ b) -
        Real.log (Real.Gamma (1 - β / 2) ^ a * Real.Gamma ((3 - β) / 2) ^ b) := by
        rw [Real.log_div (mul_ne_zero (pow_ne_zero a hG1) (pow_ne_zero b hG2))
          (mul_ne_zero (pow_ne_zero a hG3) (pow_ne_zero b hG4))]
      _ = (Real.log (Real.Gamma ((1 + β) / 2) ^ a) + Real.log (Real.Gamma (1 + β / 2) ^ b)) -
        (Real.log (Real.Gamma (1 - β / 2) ^ a) + Real.log (Real.Gamma ((3 - β) / 2) ^ b)) := by
        rw [Real.log_mul (pow_ne_zero a hG1) (pow_ne_zero b hG2),
          Real.log_mul (pow_ne_zero a hG3) (pow_ne_zero b hG4)]
      _ = ((a : ℝ) * Real.log (Real.Gamma ((1 + β) / 2)) + (b : ℝ) * Real.log (Real.Gamma (1 + β / 2))) -
        ((a : ℝ) * Real.log (Real.Gamma (1 - β / 2)) + (b : ℝ) * Real.log (Real.Gamma ((3 - β) / 2))) := by
        simp [Real.log_pow]
      _ = (a : ℝ) * Real.log (Real.Gamma ((1 + β) / 2)) + (b : ℝ) * Real.log (Real.Gamma (1 + β / 2)) -
        (a : ℝ) * Real.log (Real.Gamma (1 - β / 2)) - (b : ℝ) * Real.log (Real.Gamma ((3 - β) / 2)) := by ring

  have h_deriv : HasDerivAt (fun (β : ℝ) =>
    (a : ℝ) * Real.log (Real.Gamma ((1 + β) / 2)) + (b : ℝ) * Real.log (Real.Gamma (1 + β / 2)) -
    (a : ℝ) * Real.log (Real.Gamma (1 - β / 2)) - (b : ℝ) * Real.log (Real.Gamma ((3 - β) / 2)))
    ((a : ℝ) * logDerivGamma (3 / 4) + (b : ℝ) * logDerivGamma (5 / 4)) (1/2) := by

    have hg1 : HasDerivAt (fun (β : ℝ) => (1 + β) / 2) (1/2) (1/2) := by
      have h : HasDerivAt (fun (β : ℝ) => 1 + β) 1 (1/2) :=
        (hasDerivAt_id (1/2)).const_add (1 : ℝ)
      simpa [div_eq_mul_inv] using h.mul_const (1/2 : ℝ)
    have hg2 : HasDerivAt (fun (β : ℝ) => 1 + β / 2) (1/2) (1/2) := by
      have h : HasDerivAt (fun (β : ℝ) => β / 2) (1/2) (1/2) := by
        have := (hasDerivAt_id (1/2)).mul_const (2⁻¹ : ℝ)
        simpa [div_eq_mul_inv] using this
      simpa using h.const_add (1 : ℝ)
    have hg3 : HasDerivAt (fun (β : ℝ) => 1 - β / 2) (-(1/2)) (1/2) := by
      have hβ : HasDerivAt (fun (β : ℝ) => β / 2) (1/2) (1/2) := by
        have := (hasDerivAt_id (1/2)).mul_const (2⁻¹ : ℝ)
        simpa [div_eq_mul_inv] using this
      exact hβ.const_sub 1
    have hg4 : HasDerivAt (fun (β : ℝ) => (3 - β) / 2) (-(1/2)) (1/2) := by
      have h_sub : HasDerivAt (fun (β : ℝ) => (3 - β)) (-1) (1/2) :=
        (hasDerivAt_id' (1/2)).const_sub 3
      simpa [div_eq_mul_inv] using h_sub.mul_const (2⁻¹ : ℝ)

    have hGam34 : HasDerivAt Real.Gamma (deriv Real.Gamma (3/4)) (3/4) :=
      (Real.differentiableAt_Gamma hne34).hasDerivAt
    have hGam54 : HasDerivAt Real.Gamma (deriv Real.Gamma (5/4)) (5/4) :=
      (Real.differentiableAt_Gamma hne54).hasDerivAt

    have hGpos34 : Real.Gamma (3/4) ≠ 0 := (Real.Gamma_pos_of_pos hpos34).ne'
    have hGpos54 : Real.Gamma (5/4) ≠ 0 := (Real.Gamma_pos_of_pos hpos54).ne'

    have hlogGam34 : HasDerivAt (fun (x : ℝ) => Real.log (Real.Gamma x))
      (logDerivGamma (3/4)) (3/4) := by
      have := hGam34.log hGpos34
      simpa [logDerivGamma] using this
    have hlogGam54 : HasDerivAt (fun (x : ℝ) => Real.log (Real.Gamma x))
      (logDerivGamma (5/4)) (5/4) := by
      have := hGam54.log hGpos54
      simpa [logDerivGamma] using this

    have h1 := HasDerivAt.comp_of_eq (1 / 2 : ℝ) hlogGam34 hg1 (by norm_num)
    have h2 := HasDerivAt.comp_of_eq (1 / 2 : ℝ) hlogGam54 hg2 (by norm_num)
    have h3 := HasDerivAt.comp_of_eq (1 / 2 : ℝ) hlogGam34 hg3 (by norm_num)
    have h4 := HasDerivAt.comp_of_eq (1 / 2 : ℝ) hlogGam54 hg4 (by norm_num)
    have htotal := (((h1.const_mul (a : ℝ)).add
      (h2.const_mul (b : ℝ))).sub (h3.const_mul (a : ℝ))).sub (h4.const_mul (b : ℝ))
    exact htotal.congr_deriv (by ring)

  exact h_deriv.congr_of_eventuallyEq h_eq

theorem nonneg_of_le_zero_left {f : ℝ → ℝ} {c d α : ℝ} (hα : α < c)
    (hf : HasDerivWithinAt f d (Set.Iio c) c) (hc : f c = 0)
    (hle : ∀ β, α < β → β < c → f β ≤ 0) : 0 ≤ d := by
  have ht := hasDerivWithinAt_iff_tendsto_slope.mp hf
  rw [Set.sdiff_singleton_eq_self (by simp : c ∉ Set.Iio c)] at ht
  have hev : ∀ᶠ β in 𝓝[<] c, 0 ≤ slope f c β := by
    filter_upwards [Ioo_mem_nhdsLT hα] with β hβ
    rw [slope_def_field, hc, sub_zero]
    exact div_nonneg_of_nonpos (hle β hβ.1 hβ.2) (by linarith [hβ.2])
  exact ge_of_tendsto ht hev

set_option maxHeartbeats 550000 in
theorem logDerivGamma_dup :
    logDerivGamma (3 / 4) + logDerivGamma (5 / 4) = 2 * logDerivGamma (3 / 2) - 2 * Real.log 2 := by
  rw [logDerivGamma_eq_re_digamma (by norm_num), logDerivGamma_eq_re_digamma (by norm_num),
    logDerivGamma_eq_re_digamma (by norm_num)]
  have hm : ∀ m : ℕ, 2 * (3 / 4 : ℂ) ≠ -(m : ℂ) := by
    intro m h
    have := congrArg Complex.re h
    simp at this
    norm_num at this
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have e := Complex.digamma_two_mul hm
  have hlog2 : Complex.log 2 = ((Real.log 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_log (by norm_num)]; norm_num
  rw [show 2 * (3 / 4 : ℂ) = 3 / 2 by norm_num, show (3 / 4 : ℂ) + 1 / 2 = 5 / 4 by norm_num,
    hlog2] at e
  have e' := congrArg Complex.re e
  simp only [Complex.add_re, Complex.ofReal_re] at e'
  rw [show (((3 / 4 : ℝ)) : ℂ) = 3 / 4 by push_cast; ring,
    show (((5 / 4 : ℝ)) : ℂ) = 5 / 4 by push_cast; ring,
    show (((3 / 2 : ℝ)) : ℂ) = 3 / 2 by push_cast; ring]
  have hre : ((1 / 2 : ℂ) * (Complex.digamma (3 / 4) + Complex.digamma (5 / 4))).re
      = (1 / 2) * ((Complex.digamma (3 / 4)).re + (Complex.digamma (5 / 4)).re) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul,
      Complex.add_re]
  rw [hre] at e'
  linarith

set_option maxHeartbeats 550000 in
theorem satz2_of_bound (r₁ r₂ : ℕ) {α dd m : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2) (hd : 0 < dd)
    (hm : 0 < m)
    (h : (((r₁ + r₂ : ℕ) : ℝ) - (r₂ : ℝ)) * Real.log (Real.Gamma (3 / 2))
        + Real.log (9 * α * (2 - α) / ((1 - α) * (1 + α)))
        - ((r₁ + r₂ : ℕ) : ℝ) * logDerivGamma (3 / 4) - (r₂ : ℝ) * logDerivGamma (5 / 4)
        - 2 / (1 / 2 - α)
      ≤ Real.log (Real.sqrt dd * Real.pi ^ (-((r₁ + 2 * r₂ : ℕ) : ℝ) / 2) / m)) :
    zimmertS2 r₁ r₂ (1 / 2) α ≤ Real.log (Real.sqrt dd / m) := by
  have h1a : 1 - α ≠ 0 := by linarith
  have h2a : 2 - α ≠ 0 := by linarith
  have hpa : 1 + α ≠ 0 := by linarith
  have ha0 : α ≠ 0 := hα.ne'
  have harg : (1 + α⁻¹) * ((1 + (1 / 2 : ℝ)⁻¹) ^ 2)⁻¹ * (1 + (2 * (1 / 2) - α)⁻¹)⁻¹
      = (9 * α * (2 - α) / ((1 - α) * (1 + α)))⁻¹ := by
    have e1 : (1 + (1 / 2 : ℝ)⁻¹) ^ 2 = 9 := by norm_num
    have e2 : (1 : ℝ) + (2 * (1 / 2) - α)⁻¹ = (2 - α) / (1 - α) := by
      rw [show (2 : ℝ) * (1 / 2) - α = 1 - α by ring]
      field_simp
      ring
    have e3 : (1 : ℝ) + α⁻¹ = (1 + α) / α := by
      field_simp; ring
    rw [e1, e2, e3, inv_div, inv_div]
    field_simp
  have hS : zimmertS2 r₁ r₂ (1 / 2) α
      = r₁ * (-logDerivGamma (3 / 4) + Real.log (Real.Gamma (3 / 2)) + Real.log Real.pi / 2)
        + r₂ * (-2 * logDerivGamma (3 / 2) + 2 * Real.log 2 + Real.log Real.pi)
        - 2 / (1 / 2 - α) + Real.log (9 * α * (2 - α) / ((1 - α) * (1 + α))) := by
    unfold zimmertS2
    rw [show ((1 : ℝ) + 1 / 2) / 2 = 3 / 4 by norm_num, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
      show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num, Real.Gamma_one, Real.log_one, harg, Real.log_inv]
    ring
  have hlog : Real.log (Real.sqrt dd * Real.pi ^ (-((r₁ + 2 * r₂ : ℕ) : ℝ) / 2) / m)
      = Real.log (Real.sqrt dd / m) - (((r₁ + 2 * r₂ : ℕ) : ℝ) / 2) * Real.log Real.pi := by
    have hs : 0 < Real.sqrt dd / m := div_pos (Real.sqrt_pos.mpr hd) hm
    have hp : 0 < Real.pi ^ (-((r₁ + 2 * r₂ : ℕ) : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
    rw [show Real.sqrt dd * Real.pi ^ (-((r₁ + 2 * r₂ : ℕ) : ℝ) / 2) / m
        = Real.sqrt dd / m * Real.pi ^ (-((r₁ + 2 * r₂ : ℕ) : ℝ) / 2) by ring,
      Real.log_mul hs.ne' hp.ne', Real.log_rpow Real.pi_pos]
    ring
  have hdup := logDerivGamma_dup
  have key : zimmertS2 r₁ r₂ (1 / 2) α
      = ((((r₁ + r₂ : ℕ) : ℝ) - (r₂ : ℝ)) * Real.log (Real.Gamma (3 / 2))
        + Real.log (9 * α * (2 - α) / ((1 - α) * (1 + α)))
        - ((r₁ + r₂ : ℕ) : ℝ) * logDerivGamma (3 / 4) - (r₂ : ℝ) * logDerivGamma (5 / 4)
        - 2 / (1 / 2 - α)) + (((r₁ + 2 * r₂ : ℕ) : ℝ) / 2) * Real.log Real.pi := by
    rw [hS]
    push_cast
    linear_combination (r₂ : ℝ) * hdup
  rw [key]
  linarith

noncomputable def Dfun (a b : ℕ) (A α m β : ℝ) : ℝ :=
  (1 / 2 - β) * Real.log (xz a b A α β) + (2 * β - 1) * Real.log A + Real.log (β - α)
    - Real.log (1 - α - β) + Real.log (Tz a b β) + (1 / 2 - β) * Real.log m

theorem Dfun_half (a b : ℕ) (A α m : ℝ) : Dfun a b A α m (1 / 2) = 0 := by
  unfold Dfun
  rw [Tz_half, Real.log_one, show (1 : ℝ) - α - 1 / 2 = 1 / 2 - α by ring]
  ring

namespace ZData

variable {a b : ℕ} {ιf ιg : Type*} (D : ZData a b ιf ιg)

set_option maxHeartbeats 550000 in
theorem Dfun_nonpos [Nonempty ιg] (ha : 1 ≤ a) {α m β : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hβ : β < 1 / 2) (hm : 0 < m) (hmμ : ∀ j, m ≤ D.μ j) : Dfun a b D.A α m β ≤ 0 := by
  have h1 := D.satz1_beta ha hα hαβ hβ
  have hβ0 : 0 < β := lt_trans hα hαβ
  have hx : 0 < xz a b D.A α β := xz_pos a b D.hA hα hβ0 (by linarith) (by linarith)
  set x := xz a b D.A α β with hxdef
  have hD32 : 0 < dserR D.μ (3 / 2) := dserR_pos D.μ D.hμ (D.hμs _ (by norm_num))
  have hge : m ^ (1 / 2 - β) * dserR D.μ (3 / 2) ≤ dserR D.μ (1 + β) :=
    dserR_ge D.μ hm hmμ hβ (D.hμs _ (by norm_num)) (D.hμs _ (by linarith))
  have hT : 0 < Tz a b β := Tz_pos a b hβ0.le (by linarith)
  have p1 : 0 < x ^ (-β) := Real.rpow_pos_of_pos hx _
  have p2 : 0 < D.A ^ (1 + 2 * β) := Real.rpow_pos_of_pos D.hA _
  have p3 : 0 < β - α := by linarith
  have p4 : 0 < m ^ (1 / 2 - β) := Real.rpow_pos_of_pos hm _
  have p5 : 0 < 1 - α - β := by linarith
  have p6 : 0 < x ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos hx _
  have p7 : 0 < D.A ^ (2 : ℝ) := Real.rpow_pos_of_pos D.hA _
  have hcoef : 0 ≤ x ^ (-β) * D.A ^ (1 + 2 * β) * (β - α) * Tz a b β / (1 - α - β) := by
    positivity
  have hL : x ^ (-β) * D.A ^ (1 + 2 * β) * (β - α) * Tz a b β * m ^ (1 / 2 - β) / (1 - α - β)
      * dserR D.μ (3 / 2) ≤ x ^ (-(1 / 2) : ℝ) * D.A ^ (2 : ℝ) * dserR D.μ (3 / 2) := by
    calc x ^ (-β) * D.A ^ (1 + 2 * β) * (β - α) * Tz a b β * m ^ (1 / 2 - β) / (1 - α - β)
          * dserR D.μ (3 / 2)
        = x ^ (-β) * D.A ^ (1 + 2 * β) * (β - α) * Tz a b β / (1 - α - β)
          * (m ^ (1 / 2 - β) * dserR D.μ (3 / 2)) := by ring
      _ ≤ x ^ (-β) * D.A ^ (1 + 2 * β) * (β - α) * Tz a b β / (1 - α - β)
          * dserR D.μ (1 + β) := mul_le_mul_of_nonneg_left hge hcoef
      _ = x ^ (-β) * D.A ^ (1 + 2 * β) * (β - α) * Tz a b β * dserR D.μ (1 + β)
          / (1 - α - β) := by ring
      _ ≤ _ := h1
  have hL2 := le_of_mul_le_mul_right hL hD32
  have hLpos : 0 < x ^ (-β) * D.A ^ (1 + 2 * β) * (β - α) * Tz a b β * m ^ (1 / 2 - β)
      / (1 - α - β) := by positivity
  have hlog := Real.log_le_log hLpos hL2
  have q2 : 0 < x ^ (-β) * D.A ^ (1 + 2 * β) := mul_pos p1 p2
  have q3 : 0 < x ^ (-β) * D.A ^ (1 + 2 * β) * (β - α) := mul_pos q2 p3
  have q4 : 0 < x ^ (-β) * D.A ^ (1 + 2 * β) * (β - α) * Tz a b β := mul_pos q3 hT
  have q5 : 0 < x ^ (-β) * D.A ^ (1 + 2 * β) * (β - α) * Tz a b β * m ^ (1 / 2 - β) :=
    mul_pos q4 p4
  rw [Real.log_div q5.ne' p5.ne', Real.log_mul q4.ne' p4.ne', Real.log_mul q3.ne' hT.ne',
    Real.log_mul q2.ne' p3.ne', Real.log_mul p1.ne' p2.ne', Real.log_rpow hx, Real.log_rpow D.hA,
    Real.log_rpow hm, Real.log_mul p6.ne' p7.ne', Real.log_rpow hx, Real.log_rpow D.hA] at hlog
  unfold Dfun
  nlinarith [hlog]

set_option maxHeartbeats 550000 in
theorem satz1_half [Nonempty ιg] (ha : 1 ≤ a) {α m : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2)
    (hm : 0 < m) (hmμ : ∀ j, m ≤ D.μ j) :
    ((a : ℝ) - (b : ℝ)) * Real.log (Real.Gamma (3 / 2))
        + Real.log (9 * α * (2 - α) / ((1 - α) * (1 + α)))
        - (a : ℝ) * logDerivGamma (3 / 4) - (b : ℝ) * logDerivGamma (5 / 4) - 2 / (1 / 2 - α)
      ≤ Real.log (D.A / m) := by
  have h1a : 0 < 1 - α := by linarith
  have hpa : 0 < 1 + α := by linarith
  have hden : (1 / 2 : ℝ) * (1 - 1 / 2) * (1 - α) * (1 + α) ≠ 0 := by positivity
  have hxd : DifferentiableAt ℝ (fun β => xz a b D.A α β) (1 / 2) := by
    unfold xz
    fun_prop (disch := exact hden)
  have hG : 0 < Real.Gamma (3 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have hF : α * (1 + 1 / 2) * (2 - 1 / 2) * (2 - α) / ((1 / 2) * (1 - 1 / 2) * (1 - α) * (1 + α))
      = 9 * α * (2 - α) / ((1 - α) * (1 + α)) := by
    field_simp
    ring
  have hFpos : 0 < 9 * α * (2 - α) / ((1 - α) * (1 + α)) := by
    have : 0 < 2 - α := by linarith
    positivity
  have hx12 : xz a b D.A α (1 / 2) = D.A * (9 * α * (2 - α) / ((1 - α) * (1 + α)))
      * (Real.Gamma (3 / 2) ^ a / Real.Gamma (3 / 2) ^ b) := by
    unfold xz
    rw [mul_div_assoc, hF]
  have hGr : 0 < Real.Gamma (3 / 2) ^ a / Real.Gamma (3 / 2) ^ b := div_pos (pow_pos hG a) (pow_pos hG b)
  have hx12pos : 0 < xz a b D.A α (1 / 2) := by
    rw [hx12]
    exact mul_pos (mul_pos D.hA hFpos) hGr
  have hlogx : Real.log (xz a b D.A α (1 / 2)) = Real.log D.A
      + Real.log (9 * α * (2 - α) / ((1 - α) * (1 + α)))
      + ((a : ℝ) * Real.log (Real.Gamma (3 / 2)) - (b : ℝ) * Real.log (Real.Gamma (3 / 2))) := by
    rw [hx12, Real.log_mul (mul_pos D.hA hFpos).ne' hGr.ne',
      Real.log_mul D.hA.ne' hFpos.ne',
      Real.log_div (x := Real.Gamma (3 / 2) ^ a) (pow_pos hG a).ne' (pow_pos hG b).ne',
      Real.log_pow, Real.log_pow]

  have t1 := ((hasDerivAt_id' (1 / 2 : ℝ)).const_sub (1 / 2)).mul
    (hxd.hasDerivAt.log hx12pos.ne')
  have t2 := (((hasDerivAt_id' (1 / 2 : ℝ)).const_mul 2).sub_const 1).mul_const (Real.log D.A)
  have t3 := ((hasDerivAt_id' (1 / 2 : ℝ)).sub_const α).log (by linarith : (1 / 2 : ℝ) - α ≠ 0)
  have t4 := ((hasDerivAt_id' (1 / 2 : ℝ)).const_sub (1 - α)).log
    (by linarith : (1 - α) - (1 / 2 : ℝ) ≠ 0)
  have t5 := hasDerivAt_log_Tz a b
  have t6 := ((hasDerivAt_id' (1 / 2 : ℝ)).const_sub (1 / 2)).mul_const (Real.log m)
  have hD : HasDerivAt (Dfun a b D.A α m) _ (1 / 2) := ((((t1.add t2).add t3).sub t4).add t5).add t6
  have h0 := nonneg_of_le_zero_left hα2 hD.hasDerivWithinAt (Dfun_half a b D.A α m)
    (fun β h1 h2 => D.Dfun_nonpos ha hα h1 h2 hm hmμ)
  rw [hlogx] at h0
  rw [Real.log_div D.hA.ne' hm.ne']
  have e : (1 - α - 1 / 2 : ℝ) = 1 / 2 - α := by ring
  simp only [sub_self, zero_mul, add_zero, e] at h0
  have e2 : (2 : ℝ) / (1 / 2 - α) = 1 / (1 / 2 - α) + 1 / (1 / 2 - α) := by ring
  rw [e2]
  rw [neg_div] at h0
  linarith [h0]

end ZData

end FurioLombardo.M2.Zimmert

end

section

universe u

namespace FurioLombardo.M2.Zimmert

open NumberField

open scoped nonZeroDivisors

def classIdeals (K : Type*) [Field K] [NumberField K] (C : ClassGroup (𝓞 K)) : Type _ :=
  {J : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 J = C}

section ClassZeta

open FurioLombardo.Vendor.AINTLIB.DedekindResidue NumberField.InfinitePlace NumberField.Units MeasureTheory
open Filter Asymptotics Topology
open scoped Real ENNReal NNReal

theorem fePair_norm_Λ₀_le (Q : WeakFEPair ℂ) (s : ℂ) :
    ‖Q.Λ₀ s‖ ≤ ∫ x in Set.Ioi (0:ℝ), x ^ (s.re - 1) * ‖Q.f_modif x‖ := by
  rw [WeakFEPair.Λ₀, mellin]
  refine le_trans (norm_integral_le_integral_norm _) (le_of_eq ?_)
  refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
  rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp [Complex.sub_re]

theorem fePair_integrable_Λ₀_norm (Q : WeakFEPair ℂ) (a : ℝ) :
    IntegrableOn (fun x : ℝ => x ^ (a - 1) * ‖Q.f_modif x‖) (Set.Ioi 0) := by
  have hconv : MellinConvergent (Q.f_modif) (a : ℂ) :=
    (Q.isStrongFEPair_toStrongFEPair.hasMellin (a : ℂ)).1
  have hnn : IntegrableOn
      (fun x : ℝ => ‖((x:ℂ) ^ ((a:ℂ) - 1) • Q.f_modif x)‖) (Set.Ioi 0) := hconv.norm
  refine hnn.congr_fun (fun x hx => ?_) measurableSet_Ioi
  show ‖((x:ℂ) ^ ((a:ℂ) - 1) • Q.f_modif x)‖ = x ^ (a - 1) * ‖Q.f_modif x‖
  rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp [Complex.sub_re]

set_option maxHeartbeats 550000 in
theorem fePair_exists_Λ₀_strip_bound (Q : WeakFEPair ℂ) (a b : ℝ) :
    ∃ B : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖Q.Λ₀ s‖ ≤ B := by
  refine ⟨(∫ x in Set.Ioi (0:ℝ), x ^ (a - 1) * ‖Q.f_modif x‖)
    + ∫ x in Set.Ioi (0:ℝ), x ^ (b - 1) * ‖Q.f_modif x‖, ?_⟩
  intro s ha hb
  refine le_trans (fePair_norm_Λ₀_le Q s) ?_
  have hmono : ∀ x ∈ Set.Ioi (0:ℝ),
      x ^ (s.re - 1) * ‖Q.f_modif x‖
        ≤ x ^ (a - 1) * ‖Q.f_modif x‖ + x ^ (b - 1) * ‖Q.f_modif x‖ := by
    intro x hx
    have hx0 : (0:ℝ) < x := hx
    rcases le_or_gt x 1 with hx1 | hx1
    · have h1 : x ^ (s.re - 1) ≤ x ^ (a - 1) :=
        Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (by linarith)
      have h2 : (0:ℝ) ≤ x ^ (b - 1) * ‖Q.f_modif x‖ := by positivity
      nlinarith [norm_nonneg (Q.f_modif x), Real.rpow_nonneg hx0.le (s.re - 1)]
    · have h1 : x ^ (s.re - 1) ≤ x ^ (b - 1) :=
        Real.rpow_le_rpow_of_exponent_le (le_of_lt hx1) (by linarith)
      have h2 : (0:ℝ) ≤ x ^ (a - 1) * ‖Q.f_modif x‖ := by positivity
      nlinarith [norm_nonneg (Q.f_modif x), Real.rpow_nonneg hx0.le (s.re - 1)]
  calc (∫ x in Set.Ioi (0:ℝ), x ^ (s.re - 1) * ‖Q.f_modif x‖)
      ≤ ∫ x in Set.Ioi (0:ℝ),
          (x ^ (a - 1) * ‖Q.f_modif x‖ + x ^ (b - 1) * ‖Q.f_modif x‖) :=
        setIntegral_mono_on (fePair_integrable_Λ₀_norm Q s.re)
          ((fePair_integrable_Λ₀_norm Q a).add (fePair_integrable_Λ₀_norm Q b))
          measurableSet_Ioi hmono
    _ = (∫ x in Set.Ioi (0:ℝ), x ^ (a - 1) * ‖Q.f_modif x‖)
          + ∫ x in Set.Ioi (0:ℝ), x ^ (b - 1) * ‖Q.f_modif x‖ :=
        integral_add (fePair_integrable_Λ₀_norm Q a) (fePair_integrable_Λ₀_norm Q b)

theorem fePair_Λ₀_half_sub_polar (Q : WeakFEPair ℂ) {c K₀ : ℂ} (hK₀ : K₀ ≠ 0)
    (hf₀ : Q.f₀ = c) (hg₀ : Q.g₀ = c) (hε : Q.ε = 1) (hk : Q.k = 1 / 2) {s : ℂ}
    (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    K₀⁻¹ * Q.Λ₀ (s / 2) - (2 * c / K₀) / s + (2 * c / K₀) / (s - 1)
      = K₀⁻¹ * Q.Λ (s / 2) := by
  have hΛ : Q.Λ (s / 2) = Q.Λ₀ (s / 2) - (1 / (s / 2)) • Q.f₀
      - ((Q.ε / (((Q.k : ℝ) : ℂ) - s / 2)) • Q.g₀) := rfl
  rw [hΛ, hf₀, hg₀, hε, hk, smul_eq_mul, smul_eq_mul]
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hks : (((1 / 2 : ℝ)) : ℂ) - s / 2 ≠ 0 := by
    intro h
    apply hs1
    push_cast at h
    linear_combination (-2 : ℂ) * h
  have hks' : (((1 / 2 : ℝ)) : ℂ) - s / 2 = (1 - s) / 2 := by push_cast; ring
  rw [hks']
  have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  field_simp
  ring

theorem fePair_symm_Λ₀_half (Q : WeakFEPair ℂ) (hε : Q.ε = 1) (hk : Q.k = 1 / 2) (s : ℂ) :
    Q.symm.Λ₀ (s / 2) = Q.Λ₀ ((1 - s) / 2) := by
  have h := Q.functional_equation₀ (s / 2)
  rw [hε, one_smul, hk] at h
  rw [← h]
  congr 1
  push_cast
  ring

variable (K : Type*) [Field K] [NumberField K]

noncomputable def classConst : ℝ := (torsionOrder K : ℝ)⁻¹ * unitBoxVol K

open scoped Classical in

theorem heckeGClass_sub_const_isBigO (C : ClassGroup (𝓞 K)) (r : ℝ) :
    (fun x : ℝ => heckeGClass K C x - classConst K) =O[atTop] fun x : ℝ => x ^ r := by
  obtain ⟨Cb, c', x₀, hCb, hc', hx₀, hdev⟩ := exists_heckeGClass_dev_bound K C
  have hn : (0:ℝ) < (1 : ℝ) / (Module.finrank ℚ K) := div_pos one_pos (finrank_pos_real K)
  refine IsBigO.trans ?_ (isBigO_exp_neg_rpow hc' hn r)
  rw [isBigO_iff]
  refine ⟨Cb, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop x₀] with x hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact hdev hx

theorem complex_heckeGClass_sub_const_isBigO (C : ClassGroup (𝓞 K)) (r : ℝ) :
    (fun x : ℝ => (heckeGClass K C x : ℂ) - (classConst K : ℂ)) =O[atTop]
      fun x : ℝ => x ^ r := by
  have hbase := heckeGClass_sub_const_isBigO K C r
  rw [isBigO_iff] at hbase ⊢
  obtain ⟨C', hC⟩ := hbase
  refine ⟨C', ?_⟩
  filter_upwards [hC] with x hx
  calc ‖(heckeGClass K C x : ℂ) - (classConst K : ℂ)‖
      = ‖((heckeGClass K C x - classConst K : ℝ) : ℂ)‖ := by push_cast; ring_nf
    _ = ‖heckeGClass K C x - classConst K‖ := Complex.norm_real _
    _ ≤ C' * ‖x ^ r‖ := hx

open scoped Classical in

noncomputable def classFEPair (C : ClassGroup (𝓞 K)) : WeakFEPair ℂ where
  f := fun x => (heckeGClass K C x : ℂ)
  g := fun x => (heckeGClass K (dualClass K C) x : ℂ)
  k := 1 / 2
  ε := 1
  f₀ := (classConst K : ℂ)
  g₀ := (classConst K : ℂ)
  hf_int := (Complex.continuous_ofReal.comp_continuousOn
    (continuousOn_heckeGClass K C)).locallyIntegrableOn measurableSet_Ioi
  hg_int := (Complex.continuous_ofReal.comp_continuousOn
    (continuousOn_heckeGClass K (dualClass K C))).locallyIntegrableOn measurableSet_Ioi
  hk := by norm_num
  hε := one_ne_zero
  h_feq := fun x hx => by
    have h := heckeGClass_inversion K C (Set.mem_Ioi.mp hx)
    rw [Real.sqrt_eq_rpow] at h
    change ((heckeGClass K C (1 / x) : ℝ) : ℂ) = _
    rw [h, one_mul, smul_eq_mul]
    push_cast
    ring
  hf_top := complex_heckeGClass_sub_const_isBigO K C
  hg_top := complex_heckeGClass_sub_const_isBigO K (dualClass K C)

theorem summable_subtype_ideal_norm_rpow (p : (Ideal (𝓞 K))⁰ → Prop) {s : ℝ} (hs : 1 < s) :
    Summable (fun b : Subtype p =>
      ((Ideal.absNorm ((b : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) : ℝ)) ^ (-s)) := by
  classical
  exact (summable_ideal_norm_rpow K hs).subtype p

open scoped Classical in

theorem classClosedForm_nonneg (E : ClassGroup (𝓞 K)) {σ : ℝ} (hσ0 : 0 < σ) :
    (0:ℝ) ≤ (heckeBeta K) ^ (-σ)
      * ((((heckeJacobian K : ℝ≥0)) : ℝ)
        * ∏ w : InfinitePlace K,
          π ^ (-((mult w : ℝ) * σ)) * Real.Gamma ((mult w : ℝ) * σ))
      * ∑' b : {b : (Ideal (𝓞 K))⁰ //
          ClassGroup.mk0 b = (ClassGroup.mk0 ((ClassGroup.mk0_surjective E).choose))⁻¹},
          ((Ideal.absNorm ((b : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) : ℝ)) ^ (-(2 * σ)) := by
  have hβ := heckeBeta_pos K
  have hΓ := prod_pi_rpow_mul_Gamma_nonneg K hσ0
  have hz : 0 ≤ ∑' b : {b : (Ideal (𝓞 K))⁰ //
          ClassGroup.mk0 b = (ClassGroup.mk0 ((ClassGroup.mk0_surjective E).choose))⁻¹},
      ((Ideal.absNorm ((b : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) : ℝ)) ^ (-(2 * σ)) :=
    tsum_nonneg (fun b => Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hJ : (0:ℝ) ≤ (((heckeJacobian K : ℝ≥0)) : ℝ) := (heckeJacobian K).2
  positivity

open scoped Classical in

set_option maxHeartbeats 550000 in
theorem ennreal_ofReal_integral_heckeGClass_dev_eq (E : ClassGroup (𝓞 K)) {σ : ℝ}
    (hσ0 : 0 < σ) (h2σ : 1 < 2 * σ)
    (hri : IntegrableOn (fun t : ℝ => t ^ (σ - 1) * (heckeGClass K E t - classConst K))
      (Set.Ioi (0:ℝ)) volume)
    (hnnae : 0 ≤ᵐ[volume.restrict (Set.Ioi (0:ℝ))]
      (fun t : ℝ => t ^ (σ - 1) * (heckeGClass K E t - classConst K))) :
    ENNReal.ofReal (∫ t in Set.Ioi (0:ℝ), t ^ (σ - 1) * (heckeGClass K E t - classConst K))
      = ENNReal.ofReal ((heckeBeta K) ^ (-σ)
        * ((((heckeJacobian K : ℝ≥0)) : ℝ)
          * ∏ w : InfinitePlace K,
            π ^ (-((mult w : ℝ) * σ)) * Real.Gamma ((mult w : ℝ) * σ))
        * ∑' b : {b : (Ideal (𝓞 K))⁰ //
            ClassGroup.mk0 b = (ClassGroup.mk0 ((ClassGroup.mk0_surjective E).choose))⁻¹},
            ((Ideal.absNorm ((b : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) : ℝ)) ^ (-(2 * σ))) := by
  rw [ofReal_integral_eq_lintegral_ofReal hri hnnae]
  have hsplit : ∀ t ∈ Set.Ioi (0:ℝ),
      ENNReal.ofReal (t ^ (σ - 1) * (heckeGClass K E t - classConst K))
      = ENNReal.ofReal (t ^ (σ - 1))
        * ENNReal.ofReal (heckeGClass K E t - (torsionOrder K : ℝ)⁻¹ * unitBoxVol K) :=
    fun t ht => ENNReal.ofReal_mul (Real.rpow_nonneg (le_of_lt ht) _)
  rw [setLIntegral_congr_fun measurableSet_Ioi hsplit,
    lintegral_mellin_heckeGClass_dev K E hσ0]
  have hzsum : (∑' b : {b : (Ideal (𝓞 K))⁰ //
      ClassGroup.mk0 b = (ClassGroup.mk0 ((ClassGroup.mk0_surjective E).choose))⁻¹},
      ENNReal.ofReal ((((Ideal.absNorm ((b : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) : ℝ)) ^ 2)
        ^ (-σ)))
      = ENNReal.ofReal (∑' b : {b : (Ideal (𝓞 K))⁰ //
          ClassGroup.mk0 b = (ClassGroup.mk0 ((ClassGroup.mk0_surjective E).choose))⁻¹},
          ((Ideal.absNorm ((b : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) : ℝ)) ^ (-(2 * σ))) := by
    have hb : ∀ b : {b : (Ideal (𝓞 K))⁰ //
        ClassGroup.mk0 b = (ClassGroup.mk0 ((ClassGroup.mk0_surjective E).choose))⁻¹},
        (((Ideal.absNorm ((b : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) : ℝ)) ^ 2) ^ (-σ)
          = ((Ideal.absNorm ((b : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) : ℝ)) ^ (-(2 * σ)) := by
      intro b
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg _)]
      norm_num
    simp_rw [hb]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (summable_subtype_ideal_norm_rpow K _ h2σ)).symm
  rw [hzsum]
  rw [show ((heckeJacobian K : ℝ≥0) : ℝ≥0∞)
    = ENNReal.ofReal (((heckeJacobian K : ℝ≥0)) : ℝ) from
    (ENNReal.ofReal_coe_nnreal).symm]
  have hβ := heckeBeta_pos K
  have hJnn : (0:ℝ) ≤ ((heckeJacobian K : ℝ≥0) : ℝ) := (heckeJacobian K).2
  have hΓnn' := prod_pi_rpow_mul_Gamma_nonneg K hσ0
  rw [← ENNReal.ofReal_mul hJnn, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]

open scoped Classical in

set_option maxHeartbeats 550000 in
theorem fePair_Λ_real_of_class (Q : WeakFEPair ℂ) (E : ClassGroup (𝓞 K))
    (hf : ∀ x, Q.f x = (heckeGClass K E x : ℂ)) (hf₀ : Q.f₀ = (classConst K : ℂ))
    (hk : Q.k = 1 / 2) {σ : ℝ} (hσ : 1 / 2 < σ) :
    Q.Λ (σ : ℂ)
      = (((heckeBeta K) ^ (-σ)
          * ((((heckeJacobian K : ℝ≥0)) : ℝ)
            * ∏ w : InfinitePlace K,
              π ^ (-((mult w : ℝ) * σ)) * Real.Gamma ((mult w : ℝ) * σ))
          * ∑' b : {b : (Ideal (𝓞 K))⁰ //
              ClassGroup.mk0 b = (ClassGroup.mk0 ((ClassGroup.mk0_surjective E).choose))⁻¹},
              ((Ideal.absNorm ((b : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) : ℝ))
                ^ (-(2 * σ)) : ℝ) : ℂ) := by
  have hσ' : Q.k < (σ : ℂ).re := by
    rw [hk]
    simpa using hσ
  have hM := Q.hasMellin hσ'
  rw [← hM.2]
  have hfshape : ∀ t : ℝ, Q.f t - Q.f₀ = (((heckeGClass K E t - classConst K : ℝ)) : ℂ) := by
    intro t
    rw [hf, hf₀]
    push_cast
    ring
  have hptwise : ∀ t ∈ Set.Ioi (0:ℝ),
      (t : ℂ) ^ ((σ : ℂ) - 1) • (Q.f t - Q.f₀)
      = (((t ^ (σ - 1) * (heckeGClass K E t - classConst K) : ℝ)) : ℂ) := by
    intro t ht
    rw [hfshape, smul_eq_mul]
    rw [show ((σ : ℂ) - 1) = (((σ - 1 : ℝ)) : ℂ) by push_cast; ring]
    rw [← Complex.ofReal_cpow (le_of_lt ht), ← Complex.ofReal_mul]
  rw [mellin, setIntegral_congr_fun measurableSet_Ioi hptwise, integral_complex_ofReal]
  congr 1
  have hri : IntegrableOn (fun t : ℝ => t ^ (σ - 1) * (heckeGClass K E t - classConst K))
      (Set.Ioi (0:ℝ)) volume := by
    have h1 := hM.1.re
    refine MeasureTheory.IntegrableOn.congr_fun h1 (fun t ht => ?_) measurableSet_Ioi
    show RCLike.re ((t : ℂ) ^ ((σ : ℂ) - 1) • (Q.f t - Q.f₀))
      = t ^ (σ - 1) * (heckeGClass K E t - classConst K)
    rw [hptwise t ht]
    exact Complex.ofReal_re _
  have hnnae : 0 ≤ᵐ[volume.restrict (Set.Ioi (0:ℝ))]
      (fun t : ℝ => t ^ (σ - 1) * (heckeGClass K E t - classConst K)) := by
    refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).mpr
      (Filter.Eventually.of_forall (fun t ht => ?_))
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (heckeGClass_dev_nonneg K E ht)
  have hσ0 : (0:ℝ) < σ := lt_trans (by norm_num) hσ
  have h2σ : (1:ℝ) < 2 * σ := by linarith
  have hENN := ennreal_ofReal_integral_heckeGClass_dev_eq K E hσ0 h2σ hri hnnae
  have hlhs_nn : 0 ≤ ∫ t in Set.Ioi (0:ℝ), t ^ (σ - 1) * (heckeGClass K E t - classConst K) :=
    integral_nonneg_of_ae hnnae
  exact (ENNReal.ofReal_eq_ofReal_iff hlhs_nn (classClosedForm_nonneg K E hσ0)).mp hENN

open scoped Classical in

noncomputable def classK0 : ℝ :=
  ((heckeJacobian K : ℝ≥0) : ℝ) * ((2 * Real.sqrt π)⁻¹) ^ nrComplexPlaces K

theorem classK0_pos : 0 < classK0 K := by
  classical
  have hJ : (0:ℝ) < ((heckeJacobian K : ℝ≥0) : ℝ) := by exact_mod_cast heckeJacobian_pos K
  have hπ : 0 < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
  unfold classK0
  positivity

noncomputable def classA : ℝ :=
  Real.sqrt |(discr K : ℝ)| * Real.pi ^ (-(Module.finrank ℚ K : ℝ) / 2)

theorem classA_pos : 0 < classA K := by
  have hd : (0:ℝ) < |(discr K : ℝ)| := by
    have := discr_ne_zero K
    positivity
  unfold classA
  have := Real.sqrt_pos.mpr hd
  positivity

noncomputable def classNorm (F : ClassGroup (𝓞 K)) (J : classIdeals K F) : ℝ :=
  (Ideal.absNorm (J.1 : Ideal (𝓞 K)) : ℝ)

theorem one_le_classNorm (F : ClassGroup (𝓞 K)) (J : classIdeals K F) : 1 ≤ classNorm K F J := by
  unfold classNorm
  have hJ : (J.1 : Ideal (𝓞 K)) ≠ ⊥ := by
    intro h
    exact nonZeroDivisors.coe_ne_zero J.1 h
  have h0 : Ideal.absNorm (J.1 : Ideal (𝓞 K)) ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact hJ
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0

theorem summable_classNorm (F : ClassGroup (𝓞 K)) {σ : ℝ} (hσ : 1 < σ) :
    Summable fun J : classIdeals K F => classNorm K F J ^ (-σ) :=
  summable_subtype_ideal_norm_rpow K (fun J => ClassGroup.mk0 J = F) hσ

theorem tsum_repInv_eq (E F : ClassGroup (𝓞 K)) (hF : E⁻¹ = F) (g : (Ideal (𝓞 K))⁰ → ℝ) :
    ∑' b : {b : (Ideal (𝓞 K))⁰ //
        ClassGroup.mk0 b = (ClassGroup.mk0 ((ClassGroup.mk0_surjective E).choose))⁻¹}, g b
      = ∑' J : classIdeals K F, g J.1 := by
  have hE : ClassGroup.mk0 (ClassGroup.mk0_surjective E).choose = E :=
    (ClassGroup.mk0_surjective E).choose_spec
  let e : {b : (Ideal (𝓞 K))⁰ //
      ClassGroup.mk0 b = (ClassGroup.mk0 ((ClassGroup.mk0_surjective E).choose))⁻¹}
      ≃ classIdeals K F :=
    Equiv.subtypeEquivRight (fun b => by rw [hE, hF])
  exact Equiv.tsum_eq e (fun J : classIdeals K F => g J.1)

open scoped Classical in

set_option maxHeartbeats 550000 in
theorem classClosedForm_eq (E F : ClassGroup (𝓞 K)) (hF : E⁻¹ = F) {s : ℝ} (hs : 1 < s) :
    (heckeBeta K) ^ (-(s / 2))
      * ((((heckeJacobian K : ℝ≥0)) : ℝ)
        * ∏ w : InfinitePlace K,
          π ^ (-((mult w : ℝ) * (s / 2))) * Real.Gamma ((mult w : ℝ) * (s / 2)))
      * ∑' b : {b : (Ideal (𝓞 K))⁰ //
          ClassGroup.mk0 b = (ClassGroup.mk0 ((ClassGroup.mk0_surjective E).choose))⁻¹},
          ((Ideal.absNorm ((b : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) : ℝ)) ^ (-(2 * (s / 2)))
      = classK0 K * classA K ^ s
        * (Real.Gamma (s / 2) ^ (nrRealPlaces K + nrComplexPlaces K)
          * Real.Gamma ((s + 1) / 2) ^ nrComplexPlaces K)
        * ∑' J : classIdeals K F, classNorm K F J ^ (-s) := by
  have hs0 : 0 < s := lt_trans one_pos hs
  have h2s : 2 * (s / 2) = s := by ring
  rw [h2s, tsum_repInv_eq K E F hF
    (fun b => ((Ideal.absNorm ((b : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) : ℝ)) ^ (-s)),
    prod_place_gamma K (s / 2), h2s]
  have hDpos := natAbs_discr_pos K

  have hβsplit : (heckeBeta K) ^ (-(s/2))
      = ((2:ℝ) ^ (-s)) ^ (nrComplexPlaces K)
        * (((discr K).natAbs : ℕ) : ℝ) ^ ((s:ℝ)/2) := by
    rw [heckeBeta, Real.div_rpow (by positivity) hDpos.le]
    rw [div_eq_mul_inv, ← Real.rpow_neg hDpos.le]
    congr 1
    · rw [← Real.rpow_natCast (4:ℝ) (nrComplexPlaces K), ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast ((2:ℝ) ^ (-s)) (nrComplexPlaces K),
        ← Real.rpow_mul (by norm_num)]
      rw [show (4:ℝ) = (2:ℝ) ^ ((2:ℕ):ℝ) by
        rw [Real.rpow_natCast]
        norm_num]
      rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
      congr 1
      push_cast
      ring
    · ring_nf

  have hDD : |((discr K : ℤ) : ℝ)| = (((discr K).natAbs : ℕ) : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hAs : classA K ^ s = (((discr K).natAbs : ℕ) : ℝ) ^ ((s:ℝ)/2)
      * (π ^ (-(s / 2))) ^ (nrRealPlaces K + 2 * nrComplexPlaces K) := by
    rw [classA, Real.mul_rpow (Real.sqrt_nonneg _) (Real.rpow_nonneg Real.pi_pos.le _), hDD,
      Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_mul Real.pi_pos.le,
      card_add_two_mul_card_eq_rank, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
    congr 2
    · ring
    · ring

  have hπ2 : π ^ (-s) = (π ^ (-(s / 2))) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
    congr 1
    push_cast
    ring

  have hleg : (2:ℝ) ^ (-s) * Real.Gamma s
      = Real.Gamma (s / 2) * Real.Gamma ((s + 1) / 2) * (2 * Real.sqrt π)⁻¹ := by
    have h := Real.Gamma_mul_Gamma_add_half (s / 2)
    rw [h2s, show s / 2 + 1 / 2 = (s + 1) / 2 by ring] at h
    rw [h, show (1 : ℝ) - s = 1 + -s by ring, Real.rpow_add (by norm_num), Real.rpow_one]
    have hπ : 0 < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
    field_simp
  rw [hβsplit, hAs, hπ2, classK0]
  calc ((2:ℝ) ^ (-s)) ^ nrComplexPlaces K * (((discr K).natAbs : ℕ) : ℝ) ^ (s / 2)
        * (((heckeJacobian K : ℝ≥0) : ℝ)
          * ((π ^ (-(s / 2)) * Real.Gamma (s / 2)) ^ nrRealPlaces K
            * ((π ^ (-(s / 2))) ^ 2 * Real.Gamma s) ^ nrComplexPlaces K))
        * ∑' J : classIdeals K F, classNorm K F J ^ (-s)
      = (((discr K).natAbs : ℕ) : ℝ) ^ (s / 2) * ((heckeJacobian K : ℝ≥0) : ℝ)
        * (π ^ (-(s / 2)) * Real.Gamma (s / 2)) ^ nrRealPlaces K
        * ((π ^ (-(s / 2))) ^ 2 * ((2:ℝ) ^ (-s) * Real.Gamma s)) ^ nrComplexPlaces K
        * ∑' J : classIdeals K F, classNorm K F J ^ (-s) := by ring
    _ = _ := by
        rw [hleg]
        ring

noncomputable def classRHS (F : ClassGroup (𝓞 K)) (s : ℂ) : ℂ :=
  (classK0 K : ℂ) * (classA K : ℂ) ^ s
    * Gz (nrRealPlaces K + nrComplexPlaces K) (nrComplexPlaces K) s * dser (classNorm K F) s

theorem differentiableAt_dser_classNorm (F : ClassGroup (𝓞 K)) {s : ℂ} (hs : 1 < s.re) :
    DifferentiableAt ℂ (dser (classNorm K F)) s := by
  obtain ⟨σ₀, h1, h2⟩ := exists_between hs
  have hU : IsOpen {z : ℂ | σ₀ < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hd : DifferentiableOn ℂ (dser (classNorm K F)) {z : ℂ | σ₀ < z.re} := by
    show DifferentiableOn ℂ (fun w : ℂ => ∑' J, ((classNorm K F J : ℝ) : ℂ) ^ (-w)) _
    refine Complex.differentiableOn_tsum_of_summable_norm (u := fun J => classNorm K F J ^ (-σ₀))
      (summable_classNorm K F h1) (fun J => ?_) hU (fun J z hz => ?_)
    · have hN : ((classNorm K F J : ℝ) : ℂ) ≠ 0 := by
        have := one_le_classNorm K F J
        exact_mod_cast (show classNorm K F J ≠ 0 by linarith)
      exact fun z _ => (differentiableAt_id.neg.const_cpow (Or.inl hN)).differentiableWithinAt
    · have hN1 := one_le_classNorm K F J
      have hNpos : 0 < classNorm K F J := by linarith
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hNpos, Complex.neg_re]
      have hz' : σ₀ < z.re := hz
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  exact hd.differentiableAt (hU.mem_nhds h2)

theorem differentiableAt_Gamma_half {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (z / 2)) s := by
  refine DifferentiableAt.comp (𝕜 := ℂ) (g := Complex.Gamma) (f := fun w : ℂ => w / 2) s ?_
    (by fun_prop)
  refine Complex.differentiableAt_Gamma _ (fun m h => ?_)
  have hz2 : s = (-(2 * (m : ℂ))) := by linear_combination (2:ℂ) * h
  rw [hz2] at hs
  rw [show (-(2 * (m : ℂ))).re = -(2 * (m : ℝ)) by simp] at hs
  nlinarith [Nat.cast_nonneg (α := ℝ) m]

theorem differentiableAt_Gz {a b : ℕ} {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (Gz a b) s := by
  have h1 := differentiableAt_Gamma_half hs
  have h2 : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma ((z + 1) / 2)) s := by
    have hs1 : 0 < (s + 1).re := by
      rw [Complex.add_re, Complex.one_re]
      linarith
    have := differentiableAt_Gamma_half hs1
    exact this.comp (𝕜 := ℂ) (g := fun z : ℂ => Complex.Gamma (z / 2))
      (f := fun z : ℂ => z + 1) s (by fun_prop)
  exact (h1.pow a).mul (h2.pow b)

private theorem analyticOnNhd_weighted_series (c a : ℂ) (ha : a ≠ 0)
    (r t : ℕ) (d : ℂ → ℂ) (hd : ∀ z : ℂ, 1 < z.re → DifferentiableAt ℂ d z) :
    AnalyticOnNhd ℂ (fun z => c * a ^ z * Gz r t z * d z) {z : ℂ | 1 < z.re} := by
  have hUopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  refine DifferentiableOn.analyticOnNhd ?_ hUopen
  intro z hz
  have hz' : 1 < z.re := hz
  have hpow : DifferentiableAt ℂ (fun w : ℂ => a ^ w) z :=
    differentiableAt_id.const_cpow (Or.inl ha)
  have hg := differentiableAt_Gz (a := r) (b := t) (s := z) (by linarith)
  exact ((((differentiableAt_const c).mul hpow).mul hg).mul (hd z hz')).differentiableWithinAt

theorem analyticOnNhd_classRHS (F : ClassGroup (𝓞 K)) :
    AnalyticOnNhd ℂ (classRHS K F) {z : ℂ | 1 < z.re} := by
  have hA0 : (classA K : ℂ) ≠ 0 := by exact_mod_cast (classA_pos K).ne'
  exact analyticOnNhd_weighted_series (classK0 K) (classA K) hA0
    (nrRealPlaces K + nrComplexPlaces K) (nrComplexPlaces K) (dser (classNorm K F))
    (fun _ hz => differentiableAt_dser_classNorm K F hz)

theorem analyticOnNhd_fePair_Λ_half (Q : WeakFEPair ℂ) (hk : Q.k = 1 / 2) :
    AnalyticOnNhd ℂ (fun s : ℂ => Q.Λ (s / 2)) {z : ℂ | 1 < z.re} := by
  have hUopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  refine DifferentiableOn.analyticOnNhd ?_ hUopen
  intro z hz
  refine DifferentiableAt.differentiableWithinAt ?_
  have hz' : 1 < z.re := hz
  have hz2 : z / 2 ≠ 0 := by
    intro h
    have : z = 0 := by linear_combination (2:ℂ) * h
    rw [this, Complex.zero_re] at hz'
    linarith
  have hzk : z / 2 ≠ ((Q.k : ℝ) : ℂ) := by
    intro h
    rw [hk] at h
    have : z = 1 := by
      push_cast at h
      linear_combination (2:ℂ) * h
    rw [this, Complex.one_re] at hz'
    linarith
  have hd := Q.differentiableAt_Λ (Or.inl hz2) (Or.inl hzk)
  exact DifferentiableAt.comp (𝕜 := ℂ) (g := Q.Λ) (f := fun w : ℂ => w / 2) z hd (by fun_prop)

set_option maxHeartbeats 550000 in
theorem classRHS_ofReal (F : ClassGroup (𝓞 K)) (x : ℝ) :
    classRHS K F (x : ℂ)
      = ((classK0 K * classA K ^ x
          * (Real.Gamma (x / 2) ^ (nrRealPlaces K + nrComplexPlaces K)
            * Real.Gamma ((x + 1) / 2) ^ nrComplexPlaces K)
          * ∑' J : classIdeals K F, classNorm K F J ^ (-x) : ℝ) : ℂ) := by
  have h1 : (classA K : ℂ) ^ (x : ℂ) = ((classA K ^ x : ℝ) : ℂ) :=
    (Complex.ofReal_cpow (classA_pos K).le x).symm
  have h2 : Complex.Gamma ((x : ℂ) / 2) = (Real.Gamma (x / 2) : ℂ) := by
    rw [show (x : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal]
  have h3 : Complex.Gamma (((x : ℂ) + 1) / 2) = (Real.Gamma ((x + 1) / 2) : ℂ) := by
    rw [show ((x : ℂ) + 1) / 2 = (((x + 1) / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.Gamma_ofReal]
  have h4 : dser (classNorm K F) (x : ℂ)
      = ((∑' J : classIdeals K F, classNorm K F J ^ (-x) : ℝ) : ℂ) := by
    unfold dser
    rw [Complex.ofReal_tsum]
    refine tsum_congr (fun J => ?_)
    rw [Complex.ofReal_cpow (le_trans zero_le_one (one_le_classNorm K F J))]
    push_cast
    rfl
  unfold classRHS Gz
  rw [h1, h2, h3, h4]
  push_cast
  ring

set_option maxHeartbeats 550000 in
theorem frequently_eq_of_real {f g : ℂ → ℂ} (h : ∀ x : ℝ, 1 < x → f x = g x) :
    ∃ᶠ z in nhdsWithin (2:ℂ) {(2:ℂ)}ᶜ, f z = g z := by
  have htend : Filter.Tendsto (fun n : ℕ => (((2 + (1:ℝ)/(n+1) : ℝ)) : ℂ))
      Filter.atTop (nhdsWithin (2:ℂ) {(2:ℂ)}ᶜ) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hre : Filter.Tendsto (fun n : ℕ => (2 + (1:ℝ)/(n+1) : ℝ))
          Filter.atTop (𝓝 (2:ℝ)) := by
        have h0 : Filter.Tendsto (fun n : ℕ => (1:ℝ)/(n+1)) Filter.atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have := Filter.Tendsto.const_add (2:ℝ) h0
        simpa using this
      have hcomp := (Complex.continuous_ofReal.tendsto (2:ℝ)).comp hre
      refine hcomp.congr (fun n => rfl) |>.mono_right ?_
      rw [show ((2:ℝ) : ℂ) = (2:ℂ) by norm_cast]
    · refine Filter.Eventually.of_forall (fun n => ?_)
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro h
      have hreal : (2 + (1:ℝ)/(n+1) : ℝ) = 2 := by exact_mod_cast h
      have hpos : (0:ℝ) < (1:ℝ)/(n+1) := by positivity
      linarith
  refine htend.frequently (Filter.Frequently.of_forall (fun n => ?_))
  have hgt : (1:ℝ) < 2 + (1:ℝ)/(n+1) := by
    have hpos : (0:ℝ) < (1:ℝ)/(n+1) := by positivity
    linarith
  exact h _ hgt

open scoped Classical in

theorem fePair_Λ_half_eq_classRHS (Q : WeakFEPair ℂ) (E F : ClassGroup (𝓞 K)) (hF : E⁻¹ = F)
    (hf : ∀ x, Q.f x = (heckeGClass K E x : ℂ)) (hf₀ : Q.f₀ = (classConst K : ℂ))
    (hk : Q.k = 1 / 2) {s : ℂ} (hs : 1 < s.re) :
    Q.Λ (s / 2) = classRHS K F s := by
  have hUconn : IsPreconnected {z : ℂ | 1 < z.re} :=
    (convex_halfSpace_re_gt 1).isPreconnected
  have h2mem : (2:ℂ) ∈ {z : ℂ | 1 < z.re} := by
    show (1:ℝ) < (2:ℂ).re
    norm_num
  have hfreq : ∃ᶠ z in nhdsWithin (2:ℂ) {(2:ℂ)}ᶜ,
      (fun s : ℂ => Q.Λ (s / 2)) z = classRHS K F z := by
    refine frequently_eq_of_real (fun x hx => ?_)
    show Q.Λ ((x : ℂ) / 2) = classRHS K F x
    have hσ : (1:ℝ) / 2 < x / 2 := by linarith
    rw [show (x : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) by push_cast; ring,
      fePair_Λ_real_of_class K Q E hf hf₀ hk hσ, classClosedForm_eq K E F hF hx,
      classRHS_ofReal]
  have hEq := (analyticOnNhd_fePair_Λ_half Q hk).eqOn_of_preconnected_of_frequently_eq
    (analyticOnNhd_classRHS K F) hUconn h2mem hfreq
  exact hEq hs

end ClassZeta

set_option maxHeartbeats 550000 in
theorem exists_zdata {K : Type u} [Field K] [NumberField K] (C : ClassGroup (𝓞 K)) :
    ∃ (ιf : Type u) (D : ZData (InfinitePlace.nrRealPlaces K + InfinitePlace.nrComplexPlaces K)
        (InfinitePlace.nrComplexPlaces K) ιf (classIdeals K C)),
      D.A = Real.sqrt |(discr K : ℝ)| * Real.pi ^ (-(Module.finrank ℚ K : ℝ) / 2) ∧
      ∀ J : classIdeals K C, D.μ J = (Ideal.absNorm (J.1 : Ideal (𝓞 K)) : ℝ) := by
  classical
  set P : WeakFEPair ℂ := classFEPair K C⁻¹ with hP
  have hK₀ : (classK0 K : ℂ) ≠ 0 := by exact_mod_cast (classK0_pos K).ne'
  have hPk : P.k = 1 / 2 := rfl
  have hPε : P.ε = 1 := rfl
  have hPf₀ : P.f₀ = (classConst K : ℂ) := rfl
  have hPg₀ : P.g₀ = (classConst K : ℂ) := rfl
  have hSk : P.symm.k = 1 / 2 := rfl
  have hSε : P.symm.ε = 1 := by
    show P.ε⁻¹ = 1
    rw [hPε, inv_one]
  have hSf₀ : P.symm.f₀ = (classConst K : ℂ) := rfl
  have hSg₀ : P.symm.g₀ = (classConst K : ℂ) := rfl
  have hne : ∀ s : ℂ, 1 < s.re → s ≠ 0 ∧ s ≠ 1 := by
    intro s hs
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [h, Complex.zero_re] at hs
      linarith
    · rw [h, Complex.one_re] at hs
      exact lt_irrefl _ hs
  have hcancel : ∀ X : ℂ, (classK0 K : ℂ)⁻¹ * ((classK0 K : ℂ) * X) = X := fun X =>
    inv_mul_cancel_left₀ hK₀ X
  refine ⟨classIdeals K (FurioLombardo.Vendor.AINTLIB.DedekindResidue.dualClass K C⁻¹)⁻¹,
    { A := classA K
      hA := classA_pos K
      ν := classNorm K (FurioLombardo.Vendor.AINTLIB.DedekindResidue.dualClass K C⁻¹)⁻¹
      μ := classNorm K C
      hν := one_le_classNorm K _
      hμ := one_le_classNorm K C
      hνs := fun σ hσ => summable_classNorm K _ hσ
      hμs := fun σ hσ => summable_classNorm K C hσ
      Lf := fun s => (classK0 K : ℂ)⁻¹ * P.symm.Λ₀ (s / 2)
      Lg := fun s => (classK0 K : ℂ)⁻¹ * P.Λ₀ (s / 2)
      κ := 2 * (classConst K : ℂ) / (classK0 K : ℂ)
      hLf := ?_
      hfe := ?_
      hstrip := ?_
      hdf := ?_
      hdg := ?_ }, rfl, fun J => rfl⟩
  · exact (P.symm.differentiable_Λ₀.comp (by fun_prop : Differentiable ℂ fun s : ℂ => s / 2)
      ).const_mul _
  · intro s
    show (classK0 K : ℂ)⁻¹ * P.symm.Λ₀ (s / 2) = (classK0 K : ℂ)⁻¹ * P.Λ₀ ((1 - s) / 2)
    rw [fePair_symm_Λ₀_half P hPε hPk s]
  · intro σ₁ σ₂
    obtain ⟨B, hB⟩ := fePair_exists_Λ₀_strip_bound P.symm (σ₁ / 2) (σ₂ / 2)
    refine ⟨‖(classK0 K : ℂ)⁻¹‖ * B, fun s h1 h2 => ?_⟩
    have hre : (s / 2).re = s.re / 2 := by simp
    show ‖(classK0 K : ℂ)⁻¹ * P.symm.Λ₀ (s / 2)‖ ≤ ‖(classK0 K : ℂ)⁻¹‖ * B
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hB (s / 2) (by rw [hre]; linarith) (by rw [hre]; linarith))
      (norm_nonneg _)
  · intro s hs
    obtain ⟨hs0, hs1⟩ := hne s hs
    show (classK0 K : ℂ)⁻¹ * P.symm.Λ₀ (s / 2) - 2 * (classConst K : ℂ) / (classK0 K : ℂ) / s
        + 2 * (classConst K : ℂ) / (classK0 K : ℂ) / (s - 1) = _
    rw [fePair_Λ₀_half_sub_polar P.symm hK₀ hSf₀ hSg₀ hSε hSk hs0 hs1,
      fePair_Λ_half_eq_classRHS K P.symm (FurioLombardo.Vendor.AINTLIB.DedekindResidue.dualClass K C⁻¹) _ rfl (fun x => rfl)
        hSf₀ hSk hs,
      classRHS, mul_assoc, mul_assoc, hcancel, ← mul_assoc]
  · intro s hs
    obtain ⟨hs0, hs1⟩ := hne s hs
    show (classK0 K : ℂ)⁻¹ * P.Λ₀ (s / 2) - 2 * (classConst K : ℂ) / (classK0 K : ℂ) / s
        + 2 * (classConst K : ℂ) / (classK0 K : ℂ) / (s - 1) = _
    rw [fePair_Λ₀_half_sub_polar P hK₀ hPf₀ hPg₀ hPε hPk hs0 hs1,
      fePair_Λ_half_eq_classRHS K P C⁻¹ C (inv_inv C) (fun x => rfl) hPf₀ hPk hs,
      classRHS, mul_assoc, mul_assoc, hcancel, ← mul_assoc]

end FurioLombardo.M2.Zimmert

end

section

namespace FurioLombardo.M2.Zimmert

open NumberField NumberField.InfinitePlace

open scoped nonZeroDivisors

universe u

set_option maxHeartbeats 550000 in
theorem zimmert_satz2_half {K : Type u} [Field K] [NumberField K] (C : ClassGroup (𝓞 K))
    {α : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2) :
    ∃ I : (Ideal (𝓞 K))⁰, ClassGroup.mk0 I = C ∧
      zimmertS2 (nrRealPlaces K) (nrComplexPlaces K) (1 / 2) α
        ≤ Real.log (Real.sqrt |(discr K : ℝ)| / (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ)) := by
  classical
  obtain ⟨ιf, D, hA, hμ⟩ := exists_zdata C
  obtain ⟨J, hJ⟩ := ClassGroup.mk0_surjective C
  have : Nonempty (classIdeals K C) := ⟨⟨J, hJ⟩⟩
  have hex : ∃ n : ℕ, ∃ J : classIdeals K C, Ideal.absNorm (J.1 : Ideal (𝓞 K)) = n :=
    ⟨_, ⟨J, hJ⟩, rfl⟩
  obtain ⟨J₀, hJ₀⟩ := Nat.find_spec hex
  have hmμ : ∀ j, ((Nat.find hex : ℕ) : ℝ) ≤ D.μ j := by
    intro j
    rw [hμ j]
    exact_mod_cast Nat.find_min' hex ⟨j, rfl⟩
  have hm : 0 < ((Nat.find hex : ℕ) : ℝ) := by
    have h1 := D.hμ J₀
    rw [hμ J₀, hJ₀] at h1
    linarith
  have ha : 1 ≤ nrRealPlaces K + nrComplexPlaces K := by
    have h := card_add_two_mul_card_eq_rank K
    have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
    omega
  have hs := D.satz1_half ha hα hα2 hm hmμ
  have hrank : ((Module.finrank ℚ K : ℕ) : ℝ)
      = ((nrRealPlaces K + 2 * nrComplexPlaces K : ℕ) : ℝ) := by
    rw [card_add_two_mul_card_eq_rank]
  have hd : 0 < |(discr K : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero K)
  refine ⟨J₀.1, J₀.2, ?_⟩
  rw [hJ₀]
  refine satz2_of_bound _ _ hα hα2 hd hm ?_
  rw [hA, hrank] at hs
  exact hs

end FurioLombardo.M2.Zimmert

end
