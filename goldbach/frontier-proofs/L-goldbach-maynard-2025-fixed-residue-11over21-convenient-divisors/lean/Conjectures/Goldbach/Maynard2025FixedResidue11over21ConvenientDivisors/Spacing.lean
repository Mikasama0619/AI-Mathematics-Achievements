import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.CrossModuli

namespace MaynardReduction
namespace FactorRow
open Real Finset

noncomputable def numerator (s t : ℤ) (p : ℤ × ℤ) : ℕ :=
  ((↑(s*p.2) : ZMod (t*p.1).natAbs)⁻¹).val

noncomputable def point (s t : ℤ) (p : ℤ × ℤ) : ℝ :=
  (numerator s t p : ℝ) / (t*p.1 : ℝ)

theorem root_point {s t : ℤ} {p : ℤ × ℤ} (ht : 0 < t) (hp : 0 < p.1) :
    root s t p = circle (point s t p) := by
  have he : ((t*p.1).natAbs : ℝ) = (t : ℝ)*p.1 := by
    rw [← Int.cast_natCast,Int.natAbs_of_nonneg (mul_pos ht hp).le,Int.cast_mul]
  unfold root circle point numerator exponential
  rw [he]
  push_cast
  ring_nf

theorem fraction_gap {u v : ℕ} {a b t : ℤ} (ht : 0 < t) (ha : 0 < a) (hb : 0 < b)
    (j : ℤ) (hne : (u : ℝ)/(t*a) ≠ (v : ℝ)/(t*b)+j) :
    1/((t : ℝ)*a*b) ≤ |(u : ℝ)/(t*a) - (v : ℝ)/(t*b) - j| := by
  let z : ℤ := u*b-v*a-j*t*a*b
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have he : (u : ℝ)/(t*a) - (v : ℝ)/(t*b) - j = (z : ℝ)/(t*a*b) := by
    unfold z
    push_cast
    field_simp
  have hn : z ≠ 0 := by
    intro h
    rw [h,Int.cast_zero,zero_div] at he
    exact hne (by linarith)
  have hl : (1:ℝ) ≤ |(z : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast (show (1:ℤ) ≤ |z| by have := abs_pos.mpr hn; omega)
  rw [he,abs_div,abs_of_pos (by positivity : (0:ℝ) < t*a*b)]
  exact div_le_div_of_nonneg_right hl (by positivity)

theorem separated_points {R : ℝ} {s t : ℤ} (hr : 0 < R) (ht : 3 ≤ t)
    {p q : ℤ × ℤ} (hp : p ∈ atoms R s t) (hq : q ∈ atoms R s t) (hne : p ≠ q)
    (j : ℤ) :
    1 / ((t : ℝ)*(9*R/4)^2) ≤ |point s t p - point s t q - j| := by
  have h₁ := (mem_product.mp (mem_filter.mp hp).1).1
  have h₂ := (mem_product.mp (mem_filter.mp hq).1).1
  have h₃ := box_pos hr h₁
  have h₄ := box_pos hr h₂
  have ht' : 0 < t := by omega
  have he : point s t p ≠ point s t q + j := by
    intro eq
    apply hne
    apply root_injective hr ht hp hq
    rw [root_point ht' h₃,root_point ht' h₄,eq,circle_period]
  apply le_trans _ (fraction_gap (u := numerator s t p) (v := numerator s t q)
    ht' h₃ h₄ j he)
  have ha : (0 : ℝ) < p.1 := by exact_mod_cast h₃
  have hb : (0 : ℝ) < q.1 := by exact_mod_cast h₄
  have ht₀ : (0 : ℝ) < t := by exact_mod_cast ht'
  apply one_div_le_one_div_of_le (by positivity)
  rw [sq,← mul_assoc]
  have h₅ := (box_mem.mp h₁).2
  have h₆ := (box_mem.mp h₂).2
  gcongr

end FactorRow
end MaynardReduction
