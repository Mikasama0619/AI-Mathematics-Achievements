import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.BlockBudget
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace MaynardReduction
namespace FactorRow
open Finset

theorem shift_cop {n k q : ℤ} (h : IsCoprime (n+k*q) n) : IsCoprime n k := by
  have he : IsCoprime (k*q+n*1) n := by rw [mul_one,add_comm]; exact h
  exact he.of_add_mul_left_left.of_mul_left_left.symm

theorem st_cop {b : FactorRow} (h : IsCoprime b.st.1 b.st.2) :
    IsCoprime b.n b.k ∧ IsCoprime b.m b.j := by
  change IsCoprime (b.u*b.v) (b.n*b.m) at h
  exact ⟨shift_cop (q := b.q) h.of_mul_left_left.of_mul_right_left,
    shift_cop (q := b.q) h.of_mul_left_right.of_mul_right_right⟩

noncomputable def exponential (l d : ℤ) (m : ℕ) : ℂ :=
  Complex.exp (((2 * Real.pi * (l : ℝ) * ((d : ZMod m)⁻¹.val : ℝ) / (m : ℝ) : ℝ) : ℂ)
    * Complex.I)

theorem exponential_norm (l d : ℤ) (m : ℕ) : ‖exponential l d m‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

noncomputable def kloosterman (C D : Finset ℤ) (G : ℤ → ℤ → ℂ) : Kernel := by
  classical
  exact fun l p => ∑ c ∈ C, ∑ d ∈ D,
    if IsCoprime (p.1*d) (p.2*c) then
      G c d * exponential l (p.1*d) (p.2*c).natAbs else 0

theorem kloosterman_le {C D : Finset ℤ} {G : ℤ → ℤ → ℂ}
    (hg : ∀ c ∈ C, ∀ d ∈ D, ‖G c d‖ ≤ 1) (l : ℤ) (p : ℤ × ℤ) :
    ‖kloosterman C D G l p‖ ≤ (C.card : ℝ) * D.card := by
  classical
  unfold kloosterman
  apply (norm_sum_le _ _).trans
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro c hc
  apply (norm_sum_le _ _).trans
  conv_rhs => rw [← mul_one (D.card : ℝ),← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro d hd
  split
  · rw [norm_mul,exponential_norm,mul_one]
    exact hg c hc d hd
  · simp


theorem kloosterman_zero {C D : Finset ℤ} {G : ℤ → ℤ → ℂ} {R : ℝ}
    (hg : ∀ c ∈ C, ∀ d ∈ D, ‖G c d‖ ≤ 1)
    (hc : (C.card : ℝ) ≤ 2*R) (hd : (D.card : ℝ) ≤ 2*R) (b : FactorRow) :
    ‖kloosterman C D G 0 b.st‖ ≤ 4*R^2 := by
  apply (kloosterman_le hg 0 b.st).trans
  have h := mul_le_mul hc hd (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hc)
  exact h.trans (le_of_eq (by ring))

theorem pairing_sq (L : Finset ℤ) (S : Finset FactorRow) (b g : Kernel) :
    ‖pairing L S b g‖^2 ≤ mass L S g * mass L S b := by
  let T := L ×ˢ S.image st
  let u := fun p : ℤ × ℤ × ℤ => ‖g p.1 p.2‖
  let v := fun p : ℤ × ℤ × ℤ => ‖b p.1 p.2‖
  have h : ‖pairing L S b g‖ ≤ ∑ p ∈ T, u p * v p := by
    have he : pairing L S b g = ∑ p ∈ T, b p.1 p.2 * g p.1 p.2 := by
      rw [pairing,show T = L ×ˢ S.image st from rfl,sum_product]
    rw [he]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro p _
    rw [norm_mul,mul_comm]
  apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
  simpa only [u,v,T,sum_product,mass] using sum_mul_sq_le_sq_mul_sq T u v

theorem block_iff_mass (L : Finset ℤ) (S : Finset FactorRow) (g : Kernel) (J : ℝ)
    (hj : 0 ≤ J) : BlockBound L S g J ↔ mass L S g ≤ J := by
  constructor
  · intro h
    let b : Kernel := fun l p => star (g l p)
    have he : pairing L S b g = (mass L S g : ℂ) := by
      simp only [pairing,b,mass,Complex.star_def,Complex.conj_mul',
        Complex.ofReal_sum,Complex.ofReal_pow]
    have hm : mass L S b = mass L S g := by simp [mass,b]
    have ht : 0 ≤ mass L S g := by unfold mass; positivity
    have hh := h.unrestricted b
    rw [he,hm,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht] at hh
    nlinarith
  intro h b _
  exact (pairing_sq L S b g).trans (mul_le_mul_of_nonneg_right h (by unfold mass; positivity))

end FactorRow

end MaynardReduction
