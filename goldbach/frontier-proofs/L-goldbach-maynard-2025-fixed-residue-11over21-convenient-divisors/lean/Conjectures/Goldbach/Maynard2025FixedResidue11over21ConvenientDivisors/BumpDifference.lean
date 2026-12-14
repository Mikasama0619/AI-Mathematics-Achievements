import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.FourierMass
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Support

namespace MaynardReduction
namespace FactorRow
open Finset Real
open scoped ContDiff

noncomputable def diffStep (h : ℝ) (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => f
  | n+1 => fun x => diffStep h f n (x+h) - diffStep h f n x

theorem step_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (h : ℝ) (n : ℕ) :
    ContDiff ℝ ∞ (diffStep h f n) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [diffStep]
    exact (ih.comp (contDiff_id.add contDiff_const)).sub ih

theorem step_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (h : ℝ) (n : ℕ) :
    deriv (diffStep h f n) = diffStep h (deriv f) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hd := (step_smooth hf h n).differentiable (by simp)
    funext x
    rw [diffStep,diffStep,deriv_fun_sub (f := fun y => diffStep h f n (y+h)) (by fun_prop) (hd x),deriv_comp_add_const,ih]

theorem step_bound (n : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ B : ℝ, 0 < B ∧ ∀ h : ℝ, 0 < h → ∀ x : ℝ, |diffStep h f n x| ≤ B*h^n := by
  induction n generalizing f with
  | zero =>
    obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hf.continuous
    refine ⟨max 1 C,by positivity,?_⟩
    intro h hh x
    rw [diffStep,pow_zero,mul_one,← Real.norm_eq_abs]
    exact (hC x).trans (le_max_right _ _)
  | succ n ih =>
    have hh : ContDiff ℝ ∞ (deriv f) := ContDiff.deriv' (by simpa using hf)
    obtain ⟨B,hB,h⟩ := ih hh hc.deriv
    refine ⟨B,hB,?_⟩
    intro a ha x
    have hd := (step_smooth hf a n).differentiable (by simp)
    obtain ⟨y,_,he⟩ := exists_deriv_eq_slope _ (show x < x+a by linarith)
      hd.continuous.continuousOn hd.differentiableOn
    rw [step_deriv hf,add_sub_cancel_left] at he
    simp only [diffStep]
    rw [← (eq_div_iff ha.ne').mp he,abs_mul,abs_of_pos ha,pow_succ,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h a ha y) ha.le

theorem bump_compact : HasCompactSupport bump := by
  apply HasCompactSupport.intro (isCompact_Icc (a := (3:ℝ)/4) (b := 9/4))
  intro x hx
  by_contra hn
  exact hx ⟨(bump_support hn).1.le,(bump_support hn).2.le⟩

theorem diff_support {R : ℝ} (hr : 0 < R) {d : ℤ} {n : ℕ}
    (h : diffStep (1/R) bump n (d/R) ≠ 0) :
    ⌈3*R/4⌉ - (n:ℤ) ≤ d ∧ d ≤ ⌊9*R/4⌋ := by
  induction n generalizing d with
  | zero =>
    obtain ⟨ha,hb⟩ := bump_support (show bump (d/R) ≠ 0 from h)
    simp only [Nat.cast_zero,sub_zero,Int.ceil_le,Int.le_floor]
    constructor <;> linarith [(lt_div_iff₀ hr).mp ha,(div_lt_iff₀ hr).mp hb]
  | succ n ih =>
    simp only [diffStep] at h
    rw [← add_div,show (d:ℝ)+1 = ((d+1:ℤ):ℝ) by push_cast; rfl] at h
    by_cases h₀ : diffStep (1/R) bump n (d/R) = 0
    · rw [h₀,sub_zero] at h
      have := ih h
      omega
    have := ih h₀
    omega

end FactorRow
end MaynardReduction
