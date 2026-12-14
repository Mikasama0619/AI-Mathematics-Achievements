import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.SmallSlack

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

namespace SmallRow

theorem cutoff_absorb {t : ℝ} (ht : 0 < t) :
    ∀ᶠ x : ℝ in atTop, ∀ {D Q R N H : ℝ}, 0 ≤ D → D ≤ x^(t/8) → 0 ≤ N →
      H*x ≤ D*Q^2*R^2*N*(Real.log x)^5 → H*x ≤ Q^2*R^2*N*(x^(t/8))^2 := by
  have h := (isLittleO_log_rpow_rpow_atTop (5:ℝ) (by positivity : 0 < t/8)).bound
    (by norm_num : (0:ℝ) < 1)
  filter_upwards [h,eventually_gt_atTop (1:ℝ)] with x he hx
  intro D Q R N H hd hd' hn hh
  have hx' : 0 < x := by linarith
  have hp := Real.log_pos hx
  simp only [Real.norm_eq_abs,abs_of_pos (rpow_pos_of_pos hp _),
    abs_of_pos (rpow_pos_of_pos hx' _),one_mul] at he
  rw [show (5:ℝ) = ((5:ℕ):ℝ) by norm_num,Real.rpow_natCast] at he
  apply hh.trans
  apply le_trans (b := x^(t/8)*Q^2*R^2*N*x^(t/8))
  · gcongr
  exact le_of_eq (by ring)

theorem d2_physical {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) {a : ℤ} (ha : a ≠ 0) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ x : ℝ in atTop,
      ∀ {d : ℤ} {S Q N R H D : ℝ} {P : Finset SmallRow}
      {I : Finset ℤ} {L : Factors} {v : ℤ → ℤ × ℤ → ℂ} {w : ℤ → SmallRow → ℂ},
      1 ≤ Q → 1 ≤ N → 1 ≤ R → 0 ≤ H → 1 ≤ S → S ≤ 4*Q*R → Q ≤ x → N ≤ x → R ≤ x →
      0 ≤ D → D ≤ x^(t/8) → H*x ≤ D*Q^2*R^2*N*(Real.log x)^5 →
      (∀ p ∈ P, Valid p N R H) → (∀ p ∈ P, N^2*R ≤ (den p:ℝ)) →
      I ⊆ smoothBox Q → (∀ q ∈ I, ∀ z ∈ L q, 0 < z.1 ∧ 0 < z.2 ∧ central S (z.1*z.2)) →
      (∀ q ∈ I, ∀ z ∈ L q, ‖v q z‖ ≤ 1) →
      (∀ q ∈ I, ∀ p ∈ P, ‖w q p‖ ≤ 1) →
      (∀ q ∈ I, ∀ p ∈ P, ∀ z ∈ P, w q p ≠ 0 → w q z ≠ 0 → IsCoprime (u p) (base z)) →
      Q^2*R ≤ x^(1-6*t)*N → N^6*Q^7*R^8 ≤ x^(4-12*t) →
      ‖factoredForm a d P I L w v / (((Q*R)^2:ℝ):ℂ)‖ ≤ A*N^2/x^(2*t) := by
  obtain ⟨A,hA,h⟩ := d2_budget (by positivity : 0 < t/24)
  refine ⟨A,hA,?_⟩
  filter_upwards [cutoff_absorb ht,eventually_ge_atTop (64:ℝ),
    eventually_ge_atTop (a.natAbs:ℝ)] with x hcut hx hax
  intro d S Q N R H D P I L v w hq hn hr hh hs hu hq' hn' hr' hd hd' hH hp hl hi hL hv hw hc
    h₁ h₂
  have hx' : 0 < x := by linarith
  have hx₁ : 1 ≤ x := by linarith
  have hn₀ : 0 ≤ N := by linarith
  have hb := hcut hd hd' hn₀ hH
  have hu' := Real.one_le_rpow hx₁ (by positivity : 0 ≤ t/8)
  have hV : (x^(t/8))^2 ≤ x := by
    rw [← Real.rpow_mul_natCast hx'.le]
    apply le_trans _ (Real.rpow_one x).le
    apply Real.rpow_le_rpow_of_exponent_le hx₁
    push_cast
    linarith
  obtain ⟨h₃,h₄,h₅⟩ := small_height hx hax hq hn hr hq' hn' hr' hu hh (sq_nonneg _) hV hb
  have h₆ := small_slack hn₀ hh hx' hu' hb
  have he : (x^(t/8))^8 = x^t := by
    rw [← Real.rpow_mul_natCast hx'.le]
    push_cast
    ring_nf
  have he' : (x^(t/8))^4 = (x^12)^(t/24) := by
    rw [← Real.rpow_mul_natCast hx'.le,← Real.rpow_natCast x 12,← Real.rpow_mul hx'.le]
    push_cast
    ring_nf
  rw [he,he'] at h₆
  rw [show x^(2*t) = (x^t)^2 by rw [← Real.rpow_mul_natCast hx'.le]; push_cast; ring_nf]
  apply h hq hn hr hh hs hu ha h₃ h₄ hp hl hi hL hv hw hc (by positivity : 0 < x^t) hx'
    h₅ h₆.1 h₆.2.1 h₆.2.2
  · apply (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ (x^t)^6)).trans
    rw [mul_right_comm,← Real.rpow_mul_natCast hx'.le,← Real.rpow_add hx']
    push_cast
    rw [show 1-6*t+t*6 = 1 by ring,Real.rpow_one]
  · apply (mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ (x^t)^12)).trans
    rw [← Real.rpow_mul_natCast hx'.le,← Real.rpow_add hx']
    push_cast
    rw [show 4-12*t+t*12 = 4 by ring,show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast]

end SmallRow

end FactorRow
end MaynardReduction
