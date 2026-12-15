import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

open scoped Interval

private noncomputable def phase (x : ℝ) : ℂ := Complex.exp (Complex.I * (x : ℂ))

private theorem phase_add (s t : ℝ) : phase (s + t) = phase s * phase t := by
  unfold phase
  rw [Complex.ofReal_add, mul_add, Complex.exp_add]

private theorem phase_derivative (a b x : ℝ) :
    HasDerivAt (fun t : ℝ => phase (a*t+b))
      (phase (a*x+b) * (Complex.I * (a : ℂ))) x := by
  have hl : HasDerivAt (fun t : ℝ => a*t+b) a x := by
    convert ((hasDerivAt_id' x).const_mul a).add_const b using 1
    ring
  have hc : HasDerivAt (fun t : ℝ => ((a*t+b:ℝ):ℂ)) (a:ℂ) x := by
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hl
  exact (hc.const_mul Complex.I).cexp

private theorem phase_deriv_right (a x : ℝ) :
    HasDerivAt (fun t : ℝ => phase (a+t)) (phase (a+x)*Complex.I) x := by
  simpa only [one_mul, add_comm x a, add_comm _ a, Complex.ofReal_one, mul_one] using
    phase_derivative 1 a x

private theorem phase_integral (a b : ℝ) (ha : a ≠ 0) :
    (∫ t in (0:ℝ)..(Real.pi/2), phase (a*t+b)*Complex.I) =
      (phase (a*(Real.pi/2)+b) - phase b) / (a:ℂ) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => phase_derivative a b x)
    (show IntervalIntegrable (fun t : ℝ => phase (a*t+b) * (Complex.I * (a:ℂ)))
      MeasureTheory.volume (0:ℝ) (Real.pi/2) from
      (show Continuous (fun t : ℝ => phase (a*t+b) * (Complex.I * (a:ℂ))) by
        unfold phase
        fun_prop).intervalIntegrable _ _)
  have h' : (∫ t in (0:ℝ)..(Real.pi/2), phase (a*t+b)*Complex.I)* (a:ℂ) =
      phase (a*(Real.pi/2)+b)-phase b := by
    rw [← intervalIntegral.integral_mul_const]
    simpa only [mul_assoc, mul_zero, zero_add] using h
  exact (eq_div_iff (by exact_mod_cast ha)).2 h'

private theorem phase_norm (x : ℝ) : ‖phase x‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal x


theorem Conjectures.TriangleLogSaving.M05b1 : (∃ (T h0 : ℝ) (f1 f2 : ℝ → ℝ → ℝ → ℂ),
  0 < T ∧
  (∀ t h u : ℝ,
    f1 t h u = Complex.exp (Complex.I * ((t + h + u : ℝ) : ℂ)) ∧
    f2 t h u = Complex.exp (Complex.I * ((2 * t + u : ℝ) : ℂ))) ∧
  let I1 : ℝ → ℂ := fun u => ∫ t in (0 : ℝ)..T, deriv (fun v : ℝ => f1 t h0 v) u
  let I2 : ℝ → ℂ := fun u => ∫ t in (0 : ℝ)..T, deriv (fun v : ℝ => f2 t h0 v) u
  let Itot : ℝ → ℂ := fun u => ∫ t in (0 : ℝ)..T, deriv (fun v : ℝ => f1 t h0 v + f2 t h0 v) u
  ((1 / (2 * Real.pi)) * ∫ u in (0 : ℝ)..(2 * Real.pi), ‖Itot u‖ ^ 2) ≠
    ((1 / (2 * Real.pi)) * ∫ u in (0 : ℝ)..(2 * Real.pi), (‖I1 u‖ ^ 2 + ‖I2 u‖ ^ 2))) := by
  refine ⟨Real.pi/2, 0, fun t h u => phase (t+h+u), fun t _ u => phase (2*t+u),
    half_pos Real.pi_pos, fun _ _ _ => ⟨rfl, rfl⟩, ?_⟩
  have h1 (u : ℝ) :
      (∫ t in (0:ℝ)..(Real.pi/2), deriv (fun v : ℝ => phase (t+0+v)) u) =
        (Complex.I-1)*phase u := by
    simp_rw [add_zero, fun t : ℝ => (phase_deriv_right t u).deriv]
    have hi := phase_integral 1 u one_ne_zero
    have he : phase (Real.pi/2) = Complex.I := by
      unfold phase
      push_cast
      rw [mul_comm, Complex.exp_pi_div_two_mul_I]
    simpa only [one_mul, Complex.ofReal_one, div_one, phase_add (Real.pi/2) u, he,
      sub_mul, one_mul] using hi
  have h2 (u : ℝ) :
      (∫ t in (0:ℝ)..(Real.pi/2), deriv (fun v : ℝ => phase (2*t+v)) u) =
        -phase u := by
    simp_rw [fun t : ℝ => (phase_deriv_right (2*t) u).deriv]
    rw [phase_integral 2 u (by norm_num)]
    have hp : 2 * (Real.pi/2) = Real.pi := by ring
    have he : phase Real.pi = -1 := by
      unfold phase
      rw [mul_comm, Complex.exp_pi_mul_I]
    rw [hp, phase_add, he]
    push_cast
    ring
  have ht (u : ℝ) :
      (∫ t in (0:ℝ)..(Real.pi/2),
        deriv (fun v : ℝ => phase (t+0+v) + phase (2*t+v)) u) =
        (Complex.I-2)*phase u := by
    have hda (t : ℝ) := phase_deriv_right (t+0) u
    have hdb (t : ℝ) := phase_deriv_right (2*t) u
    have hd (t : ℝ) :
        deriv (fun v : ℝ => phase (t+0+v) + phase (2*t+v)) u =
          phase (t+0+u)*Complex.I + phase (2*t+u)*Complex.I :=
      ((hda t).add (hdb t)).deriv
    simp_rw [hd]
    have hint (a b : ℝ) : IntervalIntegrable (fun t : ℝ => phase (a*t+b)*Complex.I)
        MeasureTheory.volume (0:ℝ) (Real.pi/2) :=
      (show Continuous (fun t : ℝ => phase (a*t+b)*Complex.I) by
        unfold phase
        fun_prop).intervalIntegrable _ _
    simp only [add_zero]
    rw [intervalIntegral.integral_add
      (by simpa only [one_mul] using hint 1 u) (hint 2 u)]
    have h1' := h1 u
    have h2' := h2 u
    simp_rw [add_zero, fun t : ℝ => (phase_deriv_right t u).deriv] at h1'
    simp_rw [fun t : ℝ => (phase_deriv_right (2*t) u).deriv] at h2'
    rw [h1',h2']
    ring
  dsimp only
  simp_rw [ht,h1,h2,norm_mul,norm_neg,phase_norm,mul_one,one_pow]
  have hsq1 : ‖Complex.I - 1‖ ^ 2 = (2:ℝ) := by
    rw [Complex.sq_norm]
    norm_num [Complex.normSq_apply]
  have hsq2 : ‖Complex.I - 2‖ ^ 2 = (5:ℝ) := by
    rw [Complex.sq_norm]
    norm_num [Complex.normSq_apply]
  rw [hsq1,hsq2]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  intro hh
  have hp : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp at hh
  nlinarith [Real.pi_pos]

