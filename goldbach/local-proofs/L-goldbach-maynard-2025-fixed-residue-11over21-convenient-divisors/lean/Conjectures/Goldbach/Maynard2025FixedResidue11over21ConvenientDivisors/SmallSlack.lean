import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.SmallD2

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

namespace SmallRow

theorem small_slack {Q R N H U x : ℝ}
    (hn : 0 ≤ N) (hh : 0 ≤ H) (hx : 0 < x) (hu : 1 ≤ U)
    (hb : H*x ≤ Q^2*R^2*N*U^2) :
    U^4 ≤ U^8 ∧ U^4*H*x ≤ Q^2*R^2*N*U^8 ∧ U^4*H^2*x^2 ≤ Q^4*R^4*N^2*U^8 := by
  refine ⟨pow_le_pow_right₀ hu (by decide),?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ U^4),
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu (show 6 ≤ 8 by decide))
        (by positivity : 0 ≤ Q^2*R^2*N)]
  · linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hh hx.le) hb 2)
      (by positivity : 0 ≤ U^4)]

theorem small_height {x Q R N S H V : ℝ} {a : ℤ} (hx : 64 ≤ x)
    (ha : (a.natAbs:ℝ) ≤ x) (hq : 1 ≤ Q) (hn : 1 ≤ N) (hr : 1 ≤ R)
    (hq' : Q ≤ x) (hn' : N ≤ x) (hr' : R ≤ x) (hs : S ≤ 4*Q*R)
    (hh : 0 ≤ H) (hv : 0 ≤ V) (hv' : V ≤ x) (hb : H*x ≤ Q^2*R^2*N*V) :
    64*(a.natAbs:ℝ)*H*N^3*R ≤ x^12 ∧ (6*N*R*√Q)^2 ≤ x^12 ∧ 2*S ≤ x^12 := by
  have hx' : 0 < x := by linarith
  have hx₁ : 1 ≤ x := by linarith
  have h₁ : 0 < Q := by linarith
  have h₂ : 0 < R := by linarith
  have h₃ : 0 < N := by linarith
  have hH : H ≤ x^5 := by
    apply le_of_mul_le_mul_right _ hx'
    apply hb.trans
    apply le_trans (b := x^2*x^2*x*x)
    · gcongr
    exact le_of_eq (by ring)
  refine ⟨?_,?_,?_⟩
  · apply le_trans (b := x*x*x^5*x^3*x)
    · gcongr
    apply le_trans _ (pow_le_pow_right₀ hx₁ (show 11 ≤ 12 by decide))
    exact le_of_eq (by ring)
  · rw [mul_pow,Real.sq_sqrt h₁.le]
    apply le_trans (b := (x*x*x)^2*x)
    · gcongr; linarith
    apply le_trans _ (pow_le_pow_right₀ hx₁ (show 7 ≤ 12 by decide))
    exact le_of_eq (by ring)
  · apply (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2)).trans
    apply le_trans (b := x*(x*x*x))
    · gcongr <;> linarith
    apply le_trans _ (pow_le_pow_right₀ hx₁ (show 4 ≤ 12 by decide))
    exact le_of_eq (by ring)

end SmallRow

end FactorRow
end MaynardReduction
