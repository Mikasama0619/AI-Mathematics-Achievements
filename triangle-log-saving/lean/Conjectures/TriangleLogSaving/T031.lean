import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory

/-- Shift to the center of the Gaussian and use the Fourier integral for the centered Gaussian. -/
theorem Conjectures.TriangleLogSaving.T031 : (∀ (s c L : ℝ), 0 < s →
  let g : ℂ → ℂ := fun z =>
    Complex.exp (-(z - (c : ℂ)) ^ 2 / (2 * ((s : ℂ) ^ 2))) *
    Complex.exp (Complex.I * (L : ℂ) * z)
  let ghat : ℝ → ℂ := fun ξ =>
    ((Real.sqrt (2 * Real.pi) * s : ℝ) : ℂ) *
    Complex.exp (Complex.I * (c : ℂ) * ((L - ξ : ℝ) : ℂ)) *
    Complex.exp (-(((s ^ 2 * (ξ - L) ^ 2 / 2 : ℝ) : ℂ)))
  (∀ ξ : ℝ,
    (∫ r : ℝ, g (r : ℂ) * Complex.exp (-Complex.I * (ξ : ℂ) * (r : ℂ))) = ghat ξ) ∧
  (∀ (Zsum Psum Gterm : ℂ) (Lam : ℕ → ℝ),
    Zsum = g (Complex.I / 2) + g (-Complex.I / 2) + Gterm -
      (1 / (2 * (Real.pi : ℂ))) * Psum →
    (Psum = ∑' n : ℕ, (if 2 ≤ n then
      ((Lam n / Real.sqrt (n : ℝ) : ℝ) : ℂ) * (ghat (Real.log (n : ℝ)) + ghat (-Real.log (n : ℝ)))
      else (0 : ℂ))) →
    Zsum = g (Complex.I / 2) + g (-Complex.I / 2) + Gterm -
      ((s / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
        (∑' n : ℕ, (if 2 ≤ n then
          ((Lam n / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
            (Complex.exp (Complex.I * (c : ℂ) * ((L - Real.log (n : ℝ) : ℝ) : ℂ)) *
              Complex.exp (-(((s ^ 2 * (Real.log (n : ℝ) - L) ^ 2 / 2 : ℝ) : ℂ))) +
             Complex.exp (Complex.I * (c : ℂ) * ((L + Real.log (n : ℝ) : ℝ) : ℂ)) *
              Complex.exp (-(((s ^ 2 * (Real.log (n : ℝ) + L) ^ 2 / 2 : ℝ) : ℂ))))
        else (0 : ℂ))))) := by
  intro s c L hs g ghat
  let R : ℝ := Real.sqrt (2 * Real.pi)
  let A : ℂ := ((R * s : ℝ) : ℂ)
  have hπ : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hR : 0 < R := Real.sqrt_pos.2 hπ
  have hRsq : R ^ 2 = 2 * Real.pi := Real.sq_sqrt hπ.le
  constructor
  · intro ξ
    let b : ℝ := 1 / (2 * s ^ 2)
    let t : ℝ := L - ξ
    let F : ℝ → ℂ := fun r =>
      Complex.exp (Complex.I * (t : ℂ) * (r : ℂ)) *
        Complex.exp (-(b : ℂ) * (r : ℂ) ^ 2)
    let P : ℂ := Complex.exp (Complex.I * (c : ℂ) * (t : ℂ))
    have hb : 0 < b := by dsimp [b]; positivity
    have hbre : 0 < (b : ℂ).re := by simpa only [Complex.ofReal_re] using hb
    have hfun (r : ℝ) :
        g (r : ℂ) * Complex.exp (-Complex.I * (ξ : ℂ) * (r : ℂ)) = F (r - c) * P := by
      dsimp only [g, F, P]
      simp only [← Complex.exp_add]
      congr 1
      dsimp only [b, t]
      push_cast
      ring
    have hshift : (∫ r : ℝ, F (r - c)) = ∫ r : ℝ, F r := by
      simpa only [sub_eq_add_neg] using integral_add_right_eq_self F (-c)
    have hFourier : (∫ r : ℝ, F r) =
        ((Real.pi : ℂ) / (b : ℂ)) ^ (1 / 2 : ℂ) *
          Complex.exp (-(t : ℂ) ^ 2 / (4 * (b : ℂ))) :=
      fourierIntegral_gaussian hbre (t : ℂ)
    have hbase : Real.pi / b = 2 * Real.pi * s ^ 2 := by
      dsimp only [b]
      field_simp [hs.ne']
    have hroot : ((Real.pi : ℂ) / (b : ℂ)) ^ (1 / 2 : ℂ) = A := by
      calc
        ((Real.pi : ℂ) / (b : ℂ)) ^ (1 / 2 : ℂ) =
            (Real.sqrt (Real.pi / b) : ℂ) := by
          rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (div_nonneg Real.pi_pos.le hb.le)]
          norm_num only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
        _ = A := by
          rw [hbase, Real.sqrt_mul hπ.le, Real.sqrt_sq_eq_abs, abs_of_pos hs]
    have hDR : -t ^ 2 / (4 * b) = -(s ^ 2 * (ξ - L) ^ 2 / 2) := by
      dsimp only [t, b]
      field_simp [hs.ne']
      ring
    have hD : -(t : ℂ) ^ 2 / (4 * (b : ℂ)) =
        -((s ^ 2 * (ξ - L) ^ 2 / 2 : ℝ) : ℂ) := by
      exact_mod_cast hDR
    calc
      (∫ r : ℝ, g (r : ℂ) * Complex.exp (-Complex.I * (ξ : ℂ) * (r : ℂ))) =
          (∫ r : ℝ, F (r - c)) * P := by simp only [hfun, integral_mul_const]
      _ = (∫ r : ℝ, F r) * P := by rw [hshift]
      _ = ghat ξ := by
        rw [hFourier, hroot, hD]
        dsimp only [ghat, A, P, R, t]
        ring
  · intro Zsum Psum Gterm Lam hZ hP
    let Q : ℝ → ℂ := fun ξ =>
      Complex.exp (Complex.I * (c : ℂ) * ((L - ξ : ℝ) : ℂ)) *
      Complex.exp (-((s ^ 2 * (ξ - L) ^ 2 / 2 : ℝ) : ℂ))
    have hQ (ξ : ℝ) : ghat ξ = A * Q ξ := by
      dsimp only [ghat, A, Q, R]
      ring
    let P : ℕ → ℂ := fun n => if 2 ≤ n then
      ((Lam n / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
        (Q (Real.log (n : ℝ)) + Q (-Real.log (n : ℝ)))
      else 0
    have hP' : Psum = A * ∑' n : ℕ, P n := by
      rw [hP, ← tsum_mul_left]
      apply tsum_congr
      intro n
      by_cases hn : 2 ≤ n
      · simp only [P, ite_eq_left hn, hQ]
        ring
      · simp [P, hn]
    have hcR : 1 / (2 * Real.pi) * (R * s) = s / R := by
      rw [← hRsq]
      field_simp [hR.ne']
    have hc : 1 / (2 * (Real.pi : ℂ)) * A = ((s / R : ℝ) : ℂ) := by
      dsimp only [A]
      exact_mod_cast hcR
    have hsquare (x : ℝ) : (-x - L) ^ 2 = (x + L) ^ 2 := by ring
    rw [hZ, hP', ← mul_assoc, hc]
    simp only [P, Q, R, sub_neg_eq_add, hsquare]
