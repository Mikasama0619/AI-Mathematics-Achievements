import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open MeasureTheory Set

private noncomputable def smE (r : ℝ) : ℂ := Complex.exp (Complex.I * (r : ℂ))

private theorem smE_add (a b : ℝ) : smE (a+b) = smE a * smE b := by
  simp [smE, mul_add, Complex.exp_add]

private theorem smE_continuous : Continuous smE := by
  unfold smE
  fun_prop

private theorem smE_norm (r : ℝ) : ‖smE r‖ = 1 := by
  simp [smE, Complex.norm_exp, Complex.mul_re]

private theorem smE_re (r : ℝ) : (smE r).re = Real.cos r := by
  simp [smE, mul_comm Complex.I]

private noncomputable def smPhase (t : ℝ) : ℂ := smE (2*Real.pi*t)

private theorem smPhase_continuous : Continuous smPhase := by
  unfold smPhase
  exact smE_continuous.comp (by fun_prop)

private theorem smPhase_unit (t : ℝ) : smPhase t * star (smPhase t) = 1 := by
  rw [show star (smPhase t) = (starRingEnd ℂ) (smPhase t) by rfl, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]
  simp [smPhase, smE_norm]

private theorem smInterval (f : ℝ → ℂ) :
    (∫ t in Icc (0:ℝ) 1, f t) = ∫ t in (0:ℝ)..1, f t := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  exact setIntegral_congr_set (Ioc_ae_eq_Icc (μ := volume)).symm

private theorem smPhase_zero : (∫ t in Icc (0:ℝ) 1, smPhase t) = 0 := by
  let w : ℂ := (2 * Real.pi : ℝ) * Complex.I
  have hw : w ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) Complex.I_ne_zero
  have hf (t : ℝ) : smPhase t = Complex.exp (w * (t : ℂ)) := by
    unfold smPhase smE
    push_cast
    congr 1
    dsimp [w]
    push_cast
    ring
  have hwe : Complex.exp w = 1 := by
    dsimp [w]
    push_cast
    exact Complex.exp_two_pi_mul_I
  rw [smInterval]
  simp_rw [hf]
  rw [integral_exp_mul_complex hw]
  simp [hwe]

private noncomputable def smJ (r : ℝ) : ℂ :=
  ∫ t in Icc (0:ℝ) 1, smE (r*Real.cos (2*Real.pi*t))

private theorem smArgIntegral (z : ℂ) :
    (∫ t in Icc (0:ℝ) 1, smE ((z * smPhase t).re)) = smJ ‖z‖ := by
  let b := Complex.arg z / (2*Real.pi)
  let f : ℝ → ℂ := fun t => smE (‖z‖ * Real.cos (2*Real.pi*t))
  have hp : Function.Periodic f 1 := by
    intro t
    change smE (‖z‖*Real.cos (2*Real.pi*(t+1))) = smE (‖z‖*Real.cos (2*Real.pi*t))
    rw [show 2*Real.pi*(t+1) = 2*Real.pi*t+2*Real.pi by ring, Real.cos_add_two_pi]
  have hz : ((‖z‖ : ℝ) : ℂ) * smE (Complex.arg z) = z := by
    simp [smE, mul_comm Complex.I]
  have hangle : (2*Real.pi) * b = Complex.arg z :=
    mul_div_cancel₀ _ (by positivity)
  have he (t : ℝ) : smE ((z * smPhase t).re) = f (t+b) := by
    change smE ((z*smE (2*Real.pi*t)).re) = smE (‖z‖*Real.cos (2*Real.pi*(t+b)))
    conv_lhs => rw [← hz]
    rw [mul_assoc, ← smE_add, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, smE_re, mul_add, hangle, add_comm (Complex.arg z)]
  unfold smJ
  rw [smInterval, smInterval]
  simp_rw [he]
  rw [intervalIntegral.integral_comp_add_right]
  simpa [f, add_comm] using hp.intervalIntegral_add_eq b 0

private def smBox (m : ℕ) : Set (Fin m → ℝ) := Icc 0 1

private theorem smUnit_const (a : ℂ) : (∫ _ : ℝ in Icc 0 1, a) = a := by
  simp [measureReal_def, Real.volume_Icc]

private theorem smBox_const (m : ℕ) (a : ℂ) : (∫ _ in smBox m, a) = a := by
  simp [smBox, measureReal_def, Real.volume_Icc_pi]

private theorem smBox_prod (m : ℕ) (f : Fin m → ℝ → ℂ) :
    (∫ x in smBox m, ∏ p : Fin m, f p (x p)) = ∏ p : Fin m, ∫ t in Icc (0:ℝ) 1, f p t := by
  unfold smBox
  rw [← Set.pi_univ_Icc, volume_pi, Measure.restrict_pi_pi]
  exact integral_fintype_prod_eq_prod f

private theorem smProd_single {m : ℕ} (p : Fin m) (f : ℝ → ℂ) (x : Fin m → ℝ) :
    (∏ i : Fin m, if i = p then f (x i) else 1) = f (x p) := by
  rw [Finset.prod_eq_single_of_mem p (Finset.mem_univ p)]
  · simp
  · intro j _ hj
    simp [hj]

private theorem smBox_single {m : ℕ} (p : Fin m) (f : ℝ → ℂ) :
    (∫ x in smBox m, f (x p)) = ∫ t in Icc (0:ℝ) 1, f t := by
  simp_rw [← smProd_single p f]
  rw [smBox_prod m (fun i t => if i = p then f t else 1)]
  rw [Finset.prod_eq_single_of_mem p (Finset.mem_univ p)]
  · simp
  · intro j _ hj
    simp [hj]

private theorem smBox_pair {m : ℕ} (p q : Fin m) :
    (∫ x in smBox m, smPhase (x p) * star (smPhase (x q))) = if p = q then 1 else 0 := by
  by_cases hpq : p = q
  · subst q
    simp only [smPhase_unit, smBox_const, ite_true]
  · have hprod (x : Fin m → ℝ) :
        smPhase (x p) * star (smPhase (x q)) =
        ∏ i : Fin m, (if i = p then smPhase (x i) else 1) *
                     (if i = q then star (smPhase (x i)) else 1) := by
      rw [Finset.prod_mul_distrib, smProd_single p smPhase, smProd_single q (fun t => star (smPhase t))]
    simp_rw [hprod]
    rw [smBox_prod m (fun i t => (if i = p then smPhase t else 1) *
                     (if i = q then star (smPhase t) else 1))]
    rw [ite_eq_right hpq]
    apply Finset.prod_eq_zero (Finset.mem_univ p)
    simp [hpq, smPhase_zero]

private theorem smE_sum {m : ℕ} (a : Fin m → ℝ) :
    smE (∑ i, a i) = ∏ i, smE (a i) := by
  simp [smE, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]

private theorem smSum_integral {m : ℕ} {ι : Type*} [Fintype ι]
    (f : ι → (Fin m → ℝ) → ℂ) (hc : ∀ i, Continuous (f i)) :
    (∫ x in smBox m, ∑ i, f i x) = ∑ i, ∫ x in smBox m, f i x :=
  integral_finsetSum _ fun i _ => (hc i).integrableOn_Icc

private theorem smPhase_coord {m : ℕ} (p : Fin m) : Continuous (fun x : Fin m → ℝ => smPhase (x p)) :=
  smPhase_continuous.comp (continuous_apply p)

theorem Conjectures.TriangleLogSaving.SM1 : (∀ (m d : ℕ) (H u : Fin d → ℂ) (A : Fin d → Fin m → ℂ),
  let E : ℝ → ℂ := fun r => Complex.exp (Complex.I * (r : ℂ))
  let J : ℝ → ℂ := fun r => ∫ t in Set.Icc (0:ℝ) 1, E (r * Real.cos (2*Real.pi*t))
  let box := Set.Icc (0 : Fin m → ℝ) 1
  let Y : (Fin m → ℝ) → Fin d → ℂ := fun x j =>
    H j + ∑ p : Fin m, A j p * E (2*Real.pi*x p)
  let dot : (Fin d → ℂ) → ℂ := fun b => ∑ j : Fin d, star (u j) * b j
  (∫ x in box, E (dot (Y x)).re) =
    E (dot H).re * ∏ p : Fin m, J ‖dot (fun j => A j p)‖ ∧
  (∀ j, (∫ x in box, Y x j) = H j) ∧
  (∀ j k, (∫ x in box, (Y x j-H j)*star (Y x k-H k)) =
    ∑ p : Fin m, A j p * star (A k p))) := by
  classical
  intro m d H u A E J box Y dot
  let col : Fin m → ℂ := fun p => dot (fun j => A j p)
  have hY (x : Fin m → ℝ) (j : Fin d) : Y x j = H j + ∑ p : Fin m, A j p * smPhase (x p) := rfl
  have hBox : box = smBox m := rfl
  have hE : E = smE := rfl
  have hJ : J = smJ := rfl
  have hDot (x : Fin m → ℝ) :
      dot (Y x) = dot H + ∑ p : Fin m, col p * smPhase (x p) := by
    simp only [dot, hY, mul_add, Finset.mul_sum, Finset.sum_add_distrib, ← mul_assoc]
    rw [Finset.sum_comm]
    simp [col, dot, Finset.sum_mul]
  have hLin (j : Fin d) : Continuous (fun x : Fin m → ℝ => ∑ p : Fin m, A j p * smPhase (x p)) :=
    continuous_finsetSum _ (fun p _ => continuous_const.mul (smPhase_coord p))
  rw [hBox,hE,hJ]
  refine ⟨?_, ?_, ?_⟩
  · have hPt (x : Fin m → ℝ) :
        smE ((dot (Y x)).re) = smE ((dot H).re) *
          ∏ p : Fin m, smE ((col p * smPhase (x p)).re) := by
      rw [hDot, Complex.add_re, smE_add]
      congr 1
      change smE (Complex.reCLM (∑ p : Fin m, col p * smPhase (x p))) = _
      rw [map_sum, smE_sum]
      rfl
    simp_rw [hPt]
    rw [integral_const_mul, smBox_prod m (fun p t => smE ((col p * smPhase t).re))]
    simp_rw [smArgIntegral]
    rfl
  · intro j
    simp only [hY]
    have hc : Integrable (fun _ : Fin m → ℝ => H j) (volume.restrict (smBox m)) :=
      continuous_const.integrableOn_Icc
    have hs : Integrable (fun x : Fin m → ℝ => ∑ p : Fin m, A j p * smPhase (x p))
        (volume.restrict (smBox m)) := (hLin j).integrableOn_Icc
    rw [integral_add hc hs, smBox_const]
    rw [smSum_integral (fun p x => A j p * smPhase (x p))
        (fun p => continuous_const.mul (smPhase_coord p))]
    simp_rw [integral_const_mul, smBox_single, smPhase_zero, mul_zero]
    simp
  · intro j k
    let f : Fin m → Fin m → (Fin m → ℝ) → ℂ := fun p q x =>
      (A j p * star (A k q)) * (smPhase (x p) * star (smPhase (x q)))
    have hf (p q : Fin m) : Continuous (f p q) :=
      continuous_const.mul ((smPhase_coord p).mul (smPhase_coord q).star)
    have hPt (x : Fin m → ℝ) :
        (Y x j - H j) * star (Y x k - H k) = ∑ p : Fin m, ∑ q : Fin m, f p q x := by
      simp only [hY, add_sub_cancel_left, star_sum, star_mul, Fintype.sum_mul_sum]
      refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => ?_))
      unfold f
      ring
    have eval (p q : Fin m) :
        (∫ x in smBox m, f p q x) = if p = q then A j p * star (A k p) else 0 := by
      unfold f
      rw [integral_const_mul, smBox_pair]
      split_ifs with hpq
      · subst q; simp
      · simp
    simp_rw [hPt]
    rw [smSum_integral (fun p x => ∑ q : Fin m, f p q x)
      (fun p => continuous_finsetSum _ (fun q _ => hf p q))]
    apply Finset.sum_congr rfl
    intro p _
    rw [smSum_integral (f p) (hf p)]
    simp [eval]

