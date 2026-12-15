import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open MeasureTheory Set

private noncomputable def siE (x : ℝ) : ℂ := Complex.exp (Complex.I * (x : ℂ))

private theorem siE_add (x y : ℝ) : siE (x + y) = siE x * siE y := by
  simp [siE, mul_add, Complex.exp_add]

private theorem siE_norm (x : ℝ) : ‖siE x‖ = 1 := by
  simp [siE, Complex.norm_exp, Complex.mul_re]

private theorem siE_cont (w : ℝ) : Continuous (fun u : ℝ => siE (w * u)) := by
  unfold siE
  fun_prop

private noncomputable def siWindow (c h u : ℝ) : ℝ :=
  Real.cos (Real.pi * (u-c) / (2*h)) ^ 2

private noncomputable def siPlain (c h w : ℝ) : ℂ := ∫ u in (c-h)..(c+h), siE (w*u)

private noncomputable def siAmp (c h w : ℝ) : ℂ :=
  ∫ u in (c-h)..(c+h), (siWindow c h u : ℂ) * siE (w*u)

private theorem siPlain_formula (c h w : ℝ) (hw : w ≠ 0) :
    siPlain c h w =
      (siE (w*(c+h)) - siE (w*(c-h))) / (Complex.I * (w : ℂ)) := by
  have hf : (fun u : ℝ => siE (w*u)) =
      (fun u : ℝ => Complex.exp ((Complex.I * (w : ℂ)) * (u : ℂ))) := by
    funext u
    simp [siE, mul_assoc]
  unfold siPlain
  rw [hf, integral_exp_mul_complex (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hw))]
  simp [siE, mul_assoc]

private theorem siPlain_bound (c h w : ℝ) (hw : w ≠ 0) :
    ‖siPlain c h w‖ ≤ 2 / |w| := by
  rw [siPlain_formula c h w hw, norm_div, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs]
  exact div_le_div_of_nonneg_right
    (by simpa only [siE_norm, one_add_one_eq_two] using norm_sub_le (siE (w*(c+h))) (siE (w*(c-h)))) (abs_nonneg _)

private theorem siE_trig (t : ℝ) :
    siE t = (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I := by
  simp [siE, mul_comm Complex.I, Complex.exp_mul_I]

private theorem siCosExp (t : ℝ) :
    ((Real.cos (t / 2) ^ 2 : ℝ) : ℂ) = (1 / 2 : ℂ) + (siE t + siE (-t)) / 4 := by
  rw [Real.cos_sq, show 2 * (t / 2) = t by ring]
  simp [siE_trig]
  ring

-- Resolve the cosine square into three shifted bare exponential integrals.
private theorem siAmp_expand (c h w : ℝ) :
    siAmp c h w = (1 / 2 : ℂ) * siPlain c h w +
      ((1 / 4 : ℂ) * siE (-(Real.pi/h)*c)) * siPlain c h (w+Real.pi/h) +
      ((1 / 4 : ℂ) * siE ((Real.pi/h)*c)) * siPlain c h (w-Real.pi/h) := by
  let d := Real.pi / h
  have he (u : ℝ) :
      (siWindow c h u : ℂ) * siE (w*u) =
      (1 / 2 : ℂ) * siE (w*u) +
        ((1 / 4 : ℂ) * siE (-d*c)) * siE ((w+d)*u) +
        ((1 / 4 : ℂ) * siE (d*c)) * siE ((w-d)*u) := by
    unfold siWindow
    rw [show Real.pi*(u-c)/(2*h) = d*(u-c)/2 by dsimp [d]; ring,
      siCosExp, show d*(u-c) = (-d*c) + d*u by ring,
      show -((-d*c) + d*u) = d*c + (-(d*u)) by ring,
      siE_add, siE_add,
      show (w+d)*u = d*u + w*u by ring,
      show (w-d)*u = -(d*u) + w*u by ring,
      siE_add, siE_add]
    ring
  have hf1 : Continuous (fun u : ℝ => (1 / 2 : ℂ) * siE (w*u)) :=
    continuous_const.mul (siE_cont _)
  have hf2 : Continuous (fun u : ℝ => ((1 / 4 : ℂ) * siE (-d*c)) * siE ((w+d)*u)) :=
    continuous_const.mul (siE_cont _)
  have hf3 : Continuous (fun u : ℝ => ((1 / 4 : ℂ) * siE (d*c)) * siE ((w-d)*u)) :=
    continuous_const.mul (siE_cont _)
  simp_rw [siAmp, he]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add]
  · simp only [intervalIntegral.integral_const_mul, siPlain, d]
  · exact hf1.intervalIntegrable _ _
  · exact hf2.intervalIntegrable _ _
  · exact (hf1.add hf2).intervalIntegrable _ _
  · exact hf3.intervalIntegrable _ _

private theorem siPlain_at_pi (c h w : ℝ) (hw : w ≠ 0)
    (hwh : w*h = Real.pi ∨ w*h = -Real.pi) : siPlain c h w = 0 := by
  have hpi : siE Real.pi = siE (-Real.pi) := by
    simp [siE_trig]
  rw [siPlain_formula c h w hw, mul_add, mul_sub, siE_add,
    show w*c - w*h = w*c + -(w*h) by ring, siE_add]
  rcases hwh with hwh | hwh
  · rw [hwh, hpi, sub_self, zero_div]
  · rw [hwh, neg_neg, hpi, sub_self, zero_div]

private theorem siAmp_zero (c h : ℝ) (hh : 0 < h) :
    siAmp c h 0 = (h : ℂ) := by
  have hq := div_pos Real.pi_pos hh
  have he : (Real.pi / h) * h = Real.pi := div_mul_cancel₀ _ hh.ne'
  have hp := siPlain_at_pi c h (Real.pi / h) hq.ne' (Or.inl he)
  have hm := siPlain_at_pi c h (-(Real.pi / h)) (neg_ne_zero.mpr hq.ne') (Or.inr (by rw [neg_mul, he]))
  rw [siAmp_expand, zero_add, zero_sub, hp, hm]
  simp [siPlain, siE, intervalIntegral.integral_const, Complex.real_smul]
  ring

private theorem siWindow_integral (c h : ℝ) (hh : 0 < h) :
    ∫ u in (c-h)..(c+h), siWindow c h u = h := by
  apply Complex.ofReal_injective
  simpa [siAmp, siE, intervalIntegral.integral_ofReal] using siAmp_zero c h hh

private theorem siAmp_bound (c h w : ℝ) (hh : 0 < h) : ‖siAmp c h w‖ ≤ h := by
  unfold siAmp
  refine (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans_eq ?_
  have hgn (u : ℝ) : 0 ≤ siWindow c h u := sq_nonneg _
  simp_rw [norm_mul, siE_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hgn _)]
  exact siWindow_integral c h hh

private theorem siAmp_small (B c h w : ℝ) (hB : 0 < B) (hh : 0 < h)
    (hBh : 1000 ≤ B*h) (hw : B/5 ≤ |w|) : ‖siAmp c h w‖ ≤ h/50 := by
  let d := Real.pi / h
  have hd0 : 0 ≤ d := (div_pos Real.pi_pos hh).le
  have hd : d ≤ B/10 := (div_le_iff₀ hh).mpr (by linarith [Real.pi_le_four])
  have hk (v : ℝ) (hv : B/10 ≤ |v|) : ‖siPlain c h v‖ ≤ h/50 := by
    have hv' : 0 < |v| := (by linarith : (0:ℝ) < B/10).trans_le hv
    refine (siPlain_bound c h v (abs_pos.mp hv')).trans ((div_le_iff₀ hv').mpr ?_)
    nlinarith [mul_le_mul_of_nonneg_right hv hh.le]
  have hp : B/10 ≤ |w+d| := by
    have ht := abs_add_le (w+d) (-d)
    rw [show (w+d)+(-d)=w by ring, abs_neg, abs_of_nonneg hd0] at ht
    linarith
  have hm : B/10 ≤ |w-d| := by
    have ht := abs_add_le (w-d) d
    rw [sub_add_cancel, abs_of_nonneg hd0] at ht
    linarith
  rw [siAmp_expand]
  let z1 := (1 / 2 : ℂ) * siPlain c h w
  let z2 := ((1 / 4 : ℂ) * siE (-d*c)) * siPlain c h (w+d)
  let z3 := ((1 / 4 : ℂ) * siE (d*c)) * siPlain c h (w-d)
  change ‖z1 + z2 + z3‖ ≤ h/50
  have ht : ‖z1 + z2 + z3‖ ≤ ‖z1‖ + ‖z2‖ + ‖z3‖ :=
    (norm_add_le (z1 + z2) z3).trans (by linarith only [norm_add_le z1 z2])
  refine ht.trans ?_
  have h1 := hk w (by linarith)
  have h2 := hk (w+d) hp
  have h3 := hk (w-d) hm
  simp only [z1, z2, z3, norm_mul, norm_div, norm_one, Complex.norm_ofNat, siE_norm, mul_one]
  linarith

theorem Conjectures.TriangleLogSaving.SI4 : (∀ (a B c h : ℝ) (m : ℕ), 0 < B → 0 < h → 1000 ≤ B*h → 1 ≤ m →
  let E : ℝ → ℂ := fun u => Complex.exp (Complex.I * (u : ℂ))
  let F : ℝ → ℂ := fun u => E (-a*u) * (E (B*u) + Complex.I/2)
  let g : ℝ → ℂ := fun u => E ((a-2*B/(m:ℝ))*u) * F u
  let G : ℝ → ℝ := fun u => (Real.cos (Real.pi*(u-c)/(2*h)))^2
  let J := Set.Icc (c-h) (c+h)
  let M : ℝ := ∫ u in J, G u * ‖g u‖^2
  0 < M ∧ ‖∫ u in J, (G u : ℂ) * (g u)^2‖ ≤ (9/10 : ℝ) * M) := by
  intro a B c h m hB hh hBh hm E F g G J M
  let r : ℝ := 4 * B / (m : ℝ)
  have hG : G = siWindow c h := rfl
  have hg (u : ℝ) :
      g u = siE (-(2 * B / (m : ℝ)) * u) * (siE (B*u) + Complex.I/2) := by
    change siE ((a-2*B/(m:ℝ))*u) * (siE (-a*u) * (siE (B*u) + Complex.I/2)) = _
    rw [← mul_assoc, ← siE_add, show (a-2*B/(m:ℝ))*u + (-a*u) = -(2*B/(m:ℝ))*u by ring]
  have hnorm (u : ℝ) : ‖g u‖ ^ 2 = 5/4 + (siE (B*u)).im := by
    rw [hg, norm_mul, siE_norm, one_mul, Complex.sq_norm]
    have hn : Complex.normSq (siE (B*u)) = 1 := by
      rw [Complex.normSq_eq_norm_sq, siE_norm, one_pow]
    have hre : (Complex.I / 2 : ℂ).re = 0 := by norm_num [Complex.div_re]
    have him : (Complex.I / 2 : ℂ).im = 1/2 := by norm_num [Complex.div_im]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, hre, him, add_zero] at hn ⊢
    linarith
  have hset {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : ℝ → V) :
      (∫ u in J, f u) = ∫ u in (c-h)..(c+h), f u := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_congr_set (Ioc_ae_eq_Icc (μ := volume)).symm
  have hGcont : Continuous G := by
    rw [hG]
    unfold siWindow
    fun_prop
  have hAcont (w : ℝ) : Continuous (fun u : ℝ => (G u : ℂ) * siE (w*u)) :=
    (Complex.continuous_ofReal.comp hGcont).mul (siE_cont _)
  have hAset (w : ℝ) : (∫ u in J, (G u : ℂ) * siE (w*u)) = siAmp c h w := by
    exact hset (fun u : ℝ => (G u : ℂ) * siE (w*u))
  have hGset : (∫ u in J, G u) = h := (hset G).trans (siWindow_integral c h hh)
  have hIm : (siAmp c h B).im = ∫ u in J, G u * (siE (B*u)).im := by
    rw [← hAset B]
    have hi : Integrable (fun u : ℝ => (G u : ℂ) * siE (B*u)) (volume.restrict J) :=
      (hAcont B).integrableOn_Icc
    change RCLike.im (∫ u in J, (G u : ℂ) * siE (B*u)) = _
    rw [← integral_im hi]
    apply integral_congr_ae
    filter_upwards with u
    change ((G u : ℂ) * siE (B*u)).im = _
    simp [Complex.mul_im]
  have hMass : M = (5/4 : ℝ) * h + (siAmp c h B).im := by
    simp only [M, hnorm, mul_add]
    simp_rw [mul_comm (G _) (5/4 : ℝ)]
    rw [integral_add, integral_const_mul, hGset, ← hIm]
    · exact (continuous_const.mul hGcont).integrableOn_Icc
    · exact (hGcont.mul (Complex.continuous_im.comp (siE_cont B))).integrableOn_Icc
  have small (w : ℝ) (hw : B/5 ≤ |w|) : ‖siAmp c h w‖ ≤ h/50 :=
    siAmp_small B c h w hB hh hBh hw
  have hErr : |(siAmp c h B).im| ≤ h/50 :=
    (Complex.abs_im_le_norm _).trans (small B (by rw [abs_of_pos hB]; linarith))
  have hLower : (123/100 : ℝ)*h ≤ M := by
    rw [hMass]
    linarith [neg_abs_le (siAmp c h B).im]
  have hsq (u : ℝ) : (g u)^2 =
      siE ((2*B-r)*u) + Complex.I * siE ((B-r)*u) - (1/4 : ℂ) * siE (-r*u) := by
    rw [hg]
    let v := -(2*B/(m:ℝ))*u
    change (siE v * (siE (B*u) + Complex.I/2))^2 = _
    have ev : 2*v = -r*u := by dsimp [v,r]; ring
    have ex1 : (2*B-r)*u = (v+v) + (B*u+B*u) := by dsimp [v,r]; ring
    have ex2 : (B-r)*u = (v+v) + B*u := by dsimp [v,r]; ring
    have ex3 : -r*u = v+v := by linarith
    rw [ex1, ex2, ex3]
    simp only [siE_add]
    calc
      _ = (siE v)^2 * ((siE (B*u))^2 + Complex.I * siE (B*u) + Complex.I^2/4) := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  have hTransform :
      (∫ u in J, (G u : ℂ) * (g u)^2) =
        siAmp c h (2*B-r) + Complex.I * siAmp c h (B-r) -
          (1/4 : ℂ) * siAmp c h (-r) := by
    have hp (u : ℝ) : (G u : ℂ) * (g u)^2 =
        (G u : ℂ) * siE ((2*B-r)*u) +
          Complex.I * ((G u : ℂ) * siE ((B-r)*u)) -
          (1/4 : ℂ) * ((G u : ℂ) * siE (-r*u)) := by
      rw [hsq]
      ring
    simp_rw [hp]
    rw [integral_sub, integral_add, integral_const_mul, integral_const_mul,
      hAset, hAset, hAset]
    · exact (hAcont _).integrableOn_Icc
    · exact (continuous_const.mul (hAcont _)).integrableOn_Icc
    · exact ((hAcont _).add (continuous_const.mul (hAcont _))).integrableOn_Icc
    · exact (continuous_const.mul (hAcont _)).integrableOn_Icc
  -- At most one leading mode can be small; for m at least five its coefficient is one quarter.
  have hUpper : ‖∫ u in J, (G u : ℂ) * (g u)^2‖ ≤ (21/20 : ℝ)*h := by
    rw [hTransform]
    let z₁ := siAmp c h (2*B-r)
    let z₂ := siAmp c h (B-r)
    let z₃ := siAmp c h (-r)
    change ‖z₁ + Complex.I*z₂ - (1/4 : ℂ)*z₃‖ ≤ _
    have tri : ‖z₁ + Complex.I*z₂ - (1/4 : ℂ)*z₃‖ ≤ ‖z₁‖ + ‖z₂‖ + (1/4)*‖z₃‖ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
      have ht := norm_add_le z₁ (Complex.I*z₂)
      simp only [norm_mul, Complex.norm_I, one_mul] at ht
      linarith only [ht]
    refine tri.trans ?_
    have b₁ : ‖z₁‖ ≤ h := siAmp_bound c h _ hh
    have b₂ : ‖z₂‖ ≤ h := siAmp_bound c h _ hh
    have b₃ : ‖z₃‖ ≤ h := siAmp_bound c h _ hh
    have mcases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ 5 ≤ m := by omega
    rcases mcases with h₁ | h₂ | h₃ | h₄ | h₅
    · have s₁ : ‖z₁‖ ≤ h/50 := small _ ((by norm_num [r,h₁]; linarith : B/5 ≤ -(2*B-r)).trans (neg_le_abs _))
      have s₂ : ‖z₂‖ ≤ h/50 := small _ ((by norm_num [r,h₁]; linarith : B/5 ≤ -(B-r)).trans (neg_le_abs _))
      linarith
    · have s₂ : ‖z₂‖ ≤ h/50 := small _ ((by norm_num [r,h₂]; linarith : B/5 ≤ -(B-r)).trans (neg_le_abs _))
      have s₃ : ‖z₃‖ ≤ h/50 := small _ ((by norm_num [r,h₂]; linarith : B/5 ≤ -(-r)).trans (neg_le_abs _))
      linarith
    · have s₁ : ‖z₁‖ ≤ h/50 := small _ ((by norm_num [r,h₃]; linarith : B/5 ≤ 2*B-r).trans (le_abs_self _))
      have s₂ : ‖z₂‖ ≤ h/50 := small _ ((by norm_num [r,h₃]; linarith : B/5 ≤ -(B-r)).trans (neg_le_abs _))
      linarith
    · have s₁ : ‖z₁‖ ≤ h/50 := small _ ((by norm_num [r,h₄]; linarith : B/5 ≤ 2*B-r).trans (le_abs_self _))
      have s₃ : ‖z₃‖ ≤ h/50 := small _ ((by norm_num [r,h₄]; linarith : B/5 ≤ -(-r)).trans (neg_le_abs _))
      linarith
    · have hm5 : (5 : ℝ) ≤ m := by exact_mod_cast h₅
      have hmp : (0 : ℝ) < m := by linarith
      have hr : r ≤ (4/5 : ℝ)*B := (div_le_iff₀ hmp).mpr (by nlinarith)
      have s₁ : ‖z₁‖ ≤ h/50 := small _ ((by linarith : B/5 ≤ 2*B-r).trans (le_abs_self _))
      have s₂ : ‖z₂‖ ≤ h/50 := small _ ((by linarith : B/5 ≤ B-r).trans (le_abs_self _))
      linarith
  exact ⟨by linarith, hUpper.trans (by linarith)⟩

