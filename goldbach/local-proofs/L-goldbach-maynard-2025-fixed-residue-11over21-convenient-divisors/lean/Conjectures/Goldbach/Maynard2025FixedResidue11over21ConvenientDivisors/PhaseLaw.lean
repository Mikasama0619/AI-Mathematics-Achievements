import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.Kernel

namespace MaynardReduction
namespace FactorRow
open Real

noncomputable def circle (x : ℝ) := Complex.exp (((2*Real.pi*x : ℝ) : ℂ)*Complex.I)

theorem circle_period (x : ℝ) (z : ℤ) : circle (x+z) = circle x := by
  unfold circle
  push_cast
  rw [mul_add,add_mul,Complex.exp_add]
  have h := Complex.exp_int_mul_two_pi_mul_I z
  rw [show 2*(Real.pi : ℂ)*z*Complex.I = z*(2*Real.pi*Complex.I) by ring,h,mul_one]

theorem circle_sub (x y : ℝ) : circle x / circle y = circle (x-y) := by
  unfold circle
  rw [← Complex.exp_sub]
  push_cast
  ring_nf

theorem exponential_repr {d m w z : ℤ} (hm : 0 < m) (hw : w*d+z*m = 1) (l : ℤ) :
    exponential l d m.natAbs = circle (l*w/(m : ℝ)) := by
  have hm' : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg hm.le
  have hm'' : (m.natAbs : ℝ) = m := by rw [← Int.cast_natCast,hm']
  let _ : NeZero m.natAbs := ⟨Int.natAbs_ne_zero.mpr hm.ne'⟩
  have h0 : (m : ZMod m.natAbs) = 0 := by
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by rw [hm'])
  have hinv : (d : ZMod m.natAbs)⁻¹ = (w : ZMod m.natAbs) := by
    apply ZMod.inv_eq_of_mul_eq_one
    have ht := congrArg (fun x : ℤ => (x : ZMod m.natAbs)) hw
    simp only [Int.cast_add,Int.cast_mul,h0,mul_zero,add_zero,Int.cast_one] at ht
    rw [mul_comm]
    exact ht
  let i := (d : ZMod m.natAbs)⁻¹.val
  have hi : ((i : ℤ) : ZMod m.natAbs) = (w : ZMod m.natAbs) := by
    rw [Int.cast_natCast]
    exact (ZMod.natCast_zmod_val _).trans hinv
  obtain ⟨k,hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hi
  rw [hm'] at hk
  have hk' : (w : ℝ) - (i : ℝ) = (m : ℝ) * k := by exact_mod_cast hk
  have hn : (0 : ℝ) < m := by exact_mod_cast hm
  have he : (l : ℝ)*w/m = (l : ℝ)*i/m + ((l*k : ℤ) : ℝ) := by
    push_cast
    field_simp
    linear_combination (l : ℝ) * hk'
  rw [he,circle_period]
  unfold exponential circle
  rw [hm'']
  dsimp only [i]
  ring_nf


theorem quotient_phase {n m c u v d : ℤ} (hn : 0 < n) (hm : 0 < m) (hc : 0 < c)
    (hcop : IsCoprime (u*v*d) (n*m*c)) (x y : ℤ) :
    exponential x (u*d) (n*c).natAbs / exponential y (v*d) (m*c).natAbs =
      exponential (x*m*v-y*n*u) (u*v*d) (n*m*c).natAbs := by
  obtain ⟨w,z,hw⟩ := hcop
  have h₁ : w*v*(u*d)+z*m*(n*c) = 1 := by linear_combination hw
  have h₂ : w*u*(v*d)+z*n*(m*c) = 1 := by linear_combination hw
  rw [exponential_repr (mul_pos hn hc) h₁,exponential_repr (mul_pos hm hc) h₂,
      exponential_repr (mul_pos (mul_pos hn hm) hc) hw,circle_sub]
  congr 1
  push_cast
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  field_simp

theorem phase_identity {b : FactorRow} {c d : ℤ} (hb : b.Good) (hc : 0 < c)
    (hcop : IsCoprime (b.st.1*d) (b.st.2*c)) (a : ℤ) (h : ℤ × ℤ) :
    exponential (a*h.1*b.k) (b.u*d) (b.n*c).natAbs /
      exponential (a*h.2*b.j) (b.v*d) (b.m*c).natAbs =
      exponential (phase a b h) (b.st.1*d) (b.st.2*c).natAbs := by
  rw [quotient_phase hb.n hb.m hc (u := b.u) (v := b.v) hcop]
  unfold phase st
  dsimp only
  ring_nf

end FactorRow

end MaynardReduction
