import Conjectures.Goldbach.Anon16Fermat5p17.BTwist
import Conjectures.Goldbach.Anon16Fermat5p17.BRam

/- Adapted from Goldbach Anon16Fermat5p13 BLucas at f3ac09af5d4b. -/
/- The difference-of-powers step follows Anon16Fermat5p11, Parts 017 and
067. For exponent 17 the residue at 5 forces the new ramification. -/
namespace F517Real

def H {S : Type*} [CommSemiring S] (b d : S) : S :=
  17*b^8+204*b^7*d+714*b^6*d^2+1122*b^5*d^3+935*b^4*d^4+442*b^3*d^5+119*b^2*d^6+17*b*d^7+d^8

set_option maxHeartbeats 1000000 in
theorem H_diff {S : Type*} [CommRing S] (x y : S) :
    (x-y) * H (x*y) ((x-y)^2) = x^17-y^17 := by unfold H; ring

end F517Real

namespace F517Twist
open Fermat517 F517Real

variable {u b v w : ℤ} {β : Golden}

theorem sqrt5 : (2*phi-1)^2 = 5 := by
  have h : phi^2 = 1 + phi := by
    unfold phi
    rw [QuadraticAlgebra.omega_pow_two_eq_add, one_smul, one_smul]
  linear_combination 4*h

theorem conjugate (t : Golden) : t - star t = (t.im : Golden) * (2*phi-1) := by
  have h := twice t
  rw [QuadraticAlgebra.algebraMap_trace_eq_add_star, algebraMap_int_eq, Int.coe_castRingHom] at h
  linear_combination h

theorem norm_root (hd : DWitness u b v w) (he : alpha u v = β^17) :
    β * star β = (b:Golden) := by
  have h : β.norm = b := by
    apply Odd.pow_injective (by decide : Odd 17)
    dsimp only
    rw [← map_pow, ← he, alpha_norm hd]
  rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, h, algebraMap_int_eq, Int.coe_castRingHom]

theorem to_lucas (hd : DWitness u b v w) :
    ∃ q : ℤ, q * H b (5*q^2) = 5^31*u^34 := by
  obtain ⟨t,he⟩ := untwist hd
  have e := H_diff t (star t)
  rw [norm_root hd he, ← star_pow, ← he, conjugate, conjugate,
    show (alpha u v).im = 5^31*u^34 from rfl, mul_pow, sqrt5] at e
  have h0 : 2*phi-1 ≠ 0 := by
    intro h
    have hf := sqrt5
    rw [h] at hf
    norm_num at hf
  refine ⟨t.im,Int.cast_injective (α:=Golden) (mul_right_cancel₀ h0 ?_)⟩
  rw [mul_comm ((t.im : Golden)^2),mul_assoc,mul_comm (2*phi-1),←mul_assoc] at e
  simpa only [H,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] using e

theorem Umod {q : ℤ} (hd : DWitness u b v w) : (5:ℤ) ∣ H b (5*q^2) - 2 := by
  obtain ⟨d,hd'⟩ := hd.b5
  have hb : b=5*d+1 := by omega
  have h : (H b (5*q^2) - 2 : ZMod 5) = 0 := by
    rw [hb]
    unfold H
    push_cast
    rw [show (5:ZMod 5)=0 by decide]
    norm_num
    decide
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
  simpa only [H,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] using h

set_option maxHeartbeats 1000000 in
theorem q17 {q : ℤ} (hd : DWitness u b v w)
    (he : q * H b (5*q^2) = 5^31*u^34) :
    IsCoprime q b ∧ (5:ℤ) ∣ q ∧ (17:ℤ)^2 ∣ q := by
  let h := H b (5*q^2)
  have h5 := Umod (q:=q) hd
  have hh5 : IsCoprime 5 h :=
    F517Arithmetic.prime_five.coprime_iff_not_dvd.mpr (by unfold h; omega)
  have h5b : IsCoprime 5 b :=
    F517Arithmetic.prime_five.coprime_iff_not_dvd.mpr (by have := hd.b5; omega)
  have hqb : IsCoprime q b := (h5b.pow_left.mul_left hd.coprime.pow_left).of_isCoprime_of_dvd_left
    (show q ∣ 5^31*u^34 by rw [←he]; exact dvd_mul_right _ _)
  have hq5 : (5:ℤ) ∣ q := hh5.dvd_of_dvd_mul_right (by
    rw [show q*h=5^31*u^34 from he]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 31 ≠ 0)) _)
  refine ⟨hqb,hq5,?_⟩
  have hq17 : (17:ℤ) ∣ q := by
    by_contra hn
    let t := 5*q^2
    let r := 204*b^7+714*b^6*t+1122*b^5*t^2+935*b^4*t^3+442*b^3*t^4+119*b^2*t^5+17*b*t^6+t^7
    have heq : h=17*b^8+q*(5*q*r) := by unfold h H r t; ring
    have hqh : IsCoprime q h := by
      rw [heq,mul_comm q]
      exact ((p17.coprime_iff_not_dvd.mpr hn).symm.mul_right hqb.pow_right).add_mul_right_right _
    have hco : IsCoprime (5^3*q) h := hh5.pow_left.mul_left hqh
    have hg : IsUnit (gcd (5^3*q : ℤ).natAbs h.natAbs) := by
      change IsUnit (Nat.gcd _ _)
      rw [(Int.isCoprime_iff_nat_coprime.mp hco).gcd_eq_one]
      exact isUnit_one
    have hp : (5^3*q : ℤ).natAbs*h.natAbs = (5*u).natAbs^34 := by
      rw [←Int.natAbs_mul,←Int.natAbs_pow]
      exact congrArg Int.natAbs (by unfold h; rw [mul_assoc,he]; ring)
    obtain ⟨a,ha⟩ := exists_eq_pow_of_mul_eq_pow (by rwa [gcd_comm]) ((mul_comm _ _).trans hp)
    have hpos : 0 < h := by have := hd.bpos; unfold h H; positivity
    have hae : h = (a:ℤ)^34 := by
      have he' := congrArg (fun x : ℕ => (x:ℤ)) ha
      simpa only [Int.natAbs_of_nonneg hpos.le,Nat.cast_pow] using he'
    change (5:ℤ) ∣ h - 2 at h5
    rw [hae] at h5
    have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr h5
    rw [Int.cast_sub,Int.cast_pow,Int.cast_ofNat] at hh
    exact (show ∀ x : ZMod 5, x^34-2 ≠ 0 by decide +kernel) _ hh
  have hu17 : (17:ℤ) ∣ u := by
    apply p17.dvd_of_dvd_pow (n:=34)
    exact (p17.dvd_or_dvd (show (17:ℤ) ∣ 5^31*u^34 by
      rw [←he]; exact dvd_mul_of_dvd_left hq17 _)).resolve_left (by decide)
  obtain ⟨k,hk⟩ := hq17
  let t := 5*q^2
  let r := 12*b^7+42*b^6*t+66*b^5*t^2+55*b^4*t^3+26*b^3*t^4+7*b^2*t^5+b*t^6+5^7*q^13*k
  have hh : h=17*(b^8+t*r) := by unfold h H r t; rw [hk]; ring
  have hb17 : IsCoprime 17 b := hqb.of_isCoprime_of_dvd_left ⟨k,hk⟩
  have hco : IsCoprime 17 (b^8+t*r) := by
    rw [show t*r=(5*q*k*r)*17 by unfold t; rw [hk]; ring]
    exact hb17.pow_right.add_mul_right_right _
  apply hco.pow_left.dvd_of_dvd_mul_right
  obtain ⟨m,hm⟩ := hu17
  change q*h=5^31*u^34 at he
  rw [hh,hm] at he
  refine ⟨5^31*17^31*m^34,mul_left_cancel₀ p17.ne_zero ?_⟩
  linear_combination he

end F517Twist
