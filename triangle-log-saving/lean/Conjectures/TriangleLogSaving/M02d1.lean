import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set
open scoped Interval

/-- The real-root-pair reduction from ShueiTsuki's centered triangle notes v1:
https://github.com/ShueiTsuki/centered.triangle.log.saving/releases/tag/v1
apply the fundamental theorem of calculus to the parametrization of the segment. -/
theorem Conjectures.TriangleLogSaving.M02d1 : (∀ (ρ1 ρ2 : ℝ) (f dZ Q : ℝ → ℝ),
  ρ1 ≠ ρ2 →
  ContDiff ℝ 2 f →
  ContDiff ℝ 1 dZ →
  ContDiff ℝ 1 Q →
  (∀ x ∈ Set.Icc (min ρ1 ρ2) (max ρ1 ρ2), Q x ≠ 0) →
  let g : ℝ → ℝ := fun x => deriv f x * dZ x / Q x
  deriv f ρ1 * (-dZ ρ1 / ((ρ1 - ρ2) * Q ρ1)) +
    deriv f ρ2 * (-dZ ρ2 / ((ρ2 - ρ1) * Q ρ2)) =
    -(∫ s in (0 : ℝ)..1, deriv g (ρ2 + s * (ρ1 - ρ2)))) := by
  intro ρ1 ρ2 f dZ Q hne hf hdZ hQ hQnz g
  let δ : ℝ := ρ1 - ρ2
  let A : ℝ → ℝ := fun s => ρ2 + s * δ
  let U : Set ℝ := {x | Q x ≠ 0}
  have hδ : δ ≠ 0 := sub_ne_zero.mpr hne
  have hU : IsOpen U := isOpen_ne_fun hQ.continuous continuous_const
  have hg : ContDiffOn ℝ 1 g U := by
    have hDf : ContDiff ℝ 1 (deriv f) := hf.deriv'
    exact (hDf.mul hdZ).contDiffOn.div hQ.contDiffOn (fun _ hx => hx)
  have hA (s : ℝ) : HasDerivAt A δ s := by
    simpa only [A, one_mul] using ((hasDerivAt_id' s).mul_const δ).const_add ρ2
  have hA0 : A 0 = ρ2 := by simp [A]
  have hA1 : A 1 = ρ1 := by simp [A, δ]
  have hMap : MapsTo A (uIcc (0 : ℝ) 1) U := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    apply hQnz
    rcases le_total ρ1 ρ2 with h | h
    · rw [min_eq_left h, max_eq_right h]
      have hp := mul_nonneg hs.1 (sub_nonneg.mpr h)
      have hp' := mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr h)
      constructor <;> dsimp [A, δ] <;> nlinarith only [hp, hp']
    · rw [min_eq_right h, max_eq_left h]
      have hp := mul_nonneg hs.1 (sub_nonneg.mpr h)
      have hp' := mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr h)
      constructor <;> dsimp [A, δ] <;> nlinarith only [hp, hp']
  have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (g ∘ A) (δ * deriv g (A s)) s := by
    intro s hs
    have hga := (hg.differentiableOn_one (A s) (hMap hs)).differentiableAt (hU.mem_nhds (hMap hs))
    simpa only [mul_comm] using hga.hasDerivAt.comp s (hA s)
  have hc : ContinuousOn (fun s => δ * deriv g (A s)) (uIcc (0 : ℝ) 1) := by
    have hAc : Continuous A := continuous_iff_continuousAt.mpr (fun s => (hA s).continuousAt)
    exact continuousOn_const.mul
      ((hg.continuousOn_deriv_of_isOpen hU le_rfl).comp hAc.continuousOn hMap)
  have hFTC : δ * (∫ s in (0 : ℝ)..1, deriv g (A s)) = g ρ1 - g ρ2 := by
    simpa only [intervalIntegral.integral_const_mul, Function.comp_apply, hA0, hA1] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
  have hInt : (∫ s in (0 : ℝ)..1, deriv g (A s)) = (g ρ1 - g ρ2) / δ :=
    (eq_div_iff hδ).2 (by simpa only [mul_comm] using hFTC)
  change deriv f ρ1 * (-dZ ρ1 / ((ρ1 - ρ2) * Q ρ1)) +
    deriv f ρ2 * (-dZ ρ2 / ((ρ2 - ρ1) * Q ρ2)) =
    -(∫ s in (0 : ℝ)..1, deriv g (A s))
  rw [hInt]
  have hQ1 := hQnz ρ1 ⟨min_le_left _ _, le_max_left _ _⟩
  have hQ2 := hQnz ρ2 ⟨min_le_right _ _, le_max_right _ _⟩
  have hd12 : ρ1 - ρ2 ≠ 0 := sub_ne_zero.mpr hne
  have hd21 : ρ2 - ρ1 ≠ 0 := sub_ne_zero.mpr hne.symm
  dsimp only [g, δ]
  field_simp [hQ1, hQ2, hd12, hd21]
  ring
