import Conjectures.Goldbach.Anon16Fermat5p17.BClass
import Conjectures.Goldbach.Anon16Fermat5p17.BLucas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement

/- Adapted from Goldbach Anon16Fermat5p13 BFive at f3ac09af5d4b. -/
noncomputable section
namespace F517Real
open Polynomial NumberField
open scoped nonZeroDivisors

private theorem five_size {P : Ideal R} (hf : (5:R) ∈ P) :
    Ideal.absNorm P ∣ 5^8 := by
  have h5 : Ideal.absNorm (Ideal.span {(5:R)}) = 5^8 := by
    simpa only [Nat.cast_ofNat,RingOfIntegers.rank,degree] using
      Ideal.absNorm_span_natCast (S:=R) 5
  rw [←h5]
  exact Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hf)

set_option maxHeartbeats 1000000 in
private theorem five_field {F : Type*} [Field F] [Fintype F] (hc : Fintype.card F ∣ 5^8)
    (h5 : (5:F)=0) {x y : F} (h : IsCoprime x y) (he : H (x*y) ((x-y)^2)=0) : False := by
  have hh : x^17=y^17 := sub_eq_zero.mp (by rw [←H_diff,he,mul_zero])
  have hy : y ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by decide : 17 ≠ 0)] at hh
    have hx : x = 0 := eq_zero_of_pow_eq_zero hh
    rw [hx,hz,isCoprime_zero_left] at h
    exact h.ne_zero rfl
  have hp : (x/y)^17=1 := by rw [div_pow,hh,div_self (pow_ne_zero _ hy)]
  have hz : x/y ≠ 0 := by
    intro h0
    rw [h0,zero_pow (by decide : 17 ≠ 0)] at hp
    exact zero_ne_one hp
  have hcop : Nat.Coprime 17 (Fintype.card F-1) := by
    obtain ⟨k,hk,hc'⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 5) (m:=8)).mp hc
    have hl := Fintype.one_lt_card (α:=F)
    rw [hc'] at hl ⊢
    have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by intro h0; rw [h0,pow_zero] at hl; omega)
    interval_cases k <;> decide
  have ho : orderOf (x/y) ∣ 1 := by
    rw [←hcop.gcd_eq_one]
    exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hp)
      (orderOf_dvd_of_pow_eq_one (FiniteField.pow_card_sub_one_eq_one _ hz))
  have hxy : x=y := (div_eq_one_iff_eq hy).mp (orderOf_eq_one_iff.mp (Nat.dvd_one.mp ho))
  subst x
  have h17 : (17:F) ≠ 0 := by
    intro h17
    apply one_ne_zero (α:=F)
    linear_combination 7*h5-2*h17
  simp only [H,sub_self,mul_zero,zero_pow (by decide : 2 ≠ 0),
    zero_pow (by decide : 3 ≠ 0),zero_pow (by decide : 4 ≠ 0),zero_pow (by decide : 5 ≠ 0),
    zero_pow (by decide : 6 ≠ 0),zero_pow (by decide : 7 ≠ 0),zero_pow (by decide : 8 ≠ 0),add_zero] at he
  exact mul_ne_zero h17 (pow_ne_zero _ (mul_ne_zero hy hy)) he

theorem five_coprime {x y : R} (hc : IsCoprime x y) : IsCoprime (5:R) (H (x*y) ((x-y)^2)) := by
  rw [← Ideal.isCoprime_span_singleton_iff, Ideal.isCoprime_iff_sup_eq]
  by_contra hn
  obtain ⟨P,hp,hs⟩ := Ideal.exists_le_maximal _ hn
  obtain ⟨h5,hH⟩ := sup_le_iff.mp hs
  have hf := (Ideal.span_singleton_le_iff_mem _).mp h5
  have hcard : Nat.card (R ⧸ P) ∣ 5^8 := by rw [←Ideal.absNorm_eq_natCard]; exact five_size hf
  let _ := Ideal.Quotient.field P
  let _ : Finite (R ⧸ P) := Nat.finite_of_card_ne_zero (ne_zero_of_dvd_ne_zero (by decide) hcard)
  let _ := Fintype.ofFinite (R ⧸ P)
  apply five_field (by rw [←Nat.card_eq_fintype_card];exact hcard) _ (hc.map (Ideal.Quotient.mk P))
  · have he := Ideal.Quotient.eq_zero_iff_mem.mpr ((Ideal.span_singleton_le_iff_mem _).mp hH)
    simpa only [H,map_mul,map_add,map_pow,map_sub,map_ofNat] using he
  · exact (map_ofNat (Ideal.Quotient.mk P) 5).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hf)

end F517Real
