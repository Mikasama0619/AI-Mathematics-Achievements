import Conjectures.Goldbach.Anon16Fermat5p17.BArithmetic
import Conjectures.Goldbach.Anon16Fermat5p17.BGolden
import Conjectures.Goldbach.Anon16Fermat5p17.BTests

/- Adapted from Goldbach Anon16Fermat5p13 BTwist at f3ac09af5d4b. -/
/- Adapted for exponent 17 from Anon16Fermat5p11, Parts 051 and 059. -/
namespace F517Twist

open Fermat517
variable {q : ℕ} {a : Fin 17} {u b v w : ℤ} {n : ℕ}

def LocalPower (p : ZMod q) (a : Fin 17) (u v : ℤ) : Prop :=
  ∃ t : ZMod q, 2*t^17 = ((v : ZMod q)+(2*p-1)*5^31*(u:ZMod q)^34) * p^a.val

structure AllLocal (a : Fin 17) (u v : ℤ) : Prop where
  at239L : LocalPower (16 : ZMod 239) a u v
  at239R : LocalPower (224 : ZMod 239) a u v
  at1429L : LocalPower (547 : ZMod 1429) a u v
  at1429R : LocalPower (883 : ZMod 1429) a u v
  at1531L : LocalPower (88 : ZMod 1531) a u v
  at1531R : LocalPower (1444 : ZMod 1531) a u v

private theorem inverse (h : IsCoprime (q : ℤ) u) :
    ∃ j : ZMod q, (u:ZMod q)*j = 1 := by
  obtain ⟨s,t,ht⟩ := h
  refine ⟨t, ?_⟩
  rw [mul_comm]
  simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
    mul_zero, zero_add, Int.cast_one] using congrArg (fun i : ℤ => (i: ZMod q)) ht

private theorem axis_nonzero [Fact q.Prime] (h4 : (4:ZMod q) ≠ 0)
    (hd : DWitness u b v w) (hu : (u : ZMod q) = 0) : (v : ZMod q) ≠ 0 := by
  have hb : (b:ZMod q) ≠ 0 := by
    intro hb
    obtain ⟨s,t,ht⟩ := hd.coprime
    have h := congrArg (fun i : ℤ => (i : ZMod q)) ht
    simp [hu,hb] at h
  intro hv
  apply mul_ne_zero h4 (pow_ne_zero 17 hb)
  simpa [hu,hv] using congrArg (fun i : ℤ => (i : ZMod q)) hd.curve.symm

private theorem axis_test {p : ZMod q} (hu : (u : ZMod q) = 0)
    (hp : LocalPower p a u v) (pass : ∀ t : ZMod q, test n (4*t^17)) :
    test n (axis (v:ZMod q) p a) := by
  obtain ⟨t,ht⟩ := hp
  simp only [hu, zero_pow (by decide : 34 ≠ 0), mul_zero, add_zero] at ht
  have h : axis (v:ZMod q) p a = 4*t^17 := by
    unfold axis
    linear_combination -2*ht
  rw [h]
  exact pass t

private theorem coord_test {p j : ZMod q} (hd : DWitness u b v w)
    (hj : (u : ZMod q)*j = 1) (hp : LocalPower p a u v)
    (pass : ∀ t : ZMod q, test n (4*t^17)) :
    test n (coord ((w:ZMod q)*j^17) p a) := by
  obtain ⟨t,ht⟩ := hp
  have he : (w:ZMod q)^2 = 2*(v:ZMod q) - 5^32*(u:ZMod q)^34 := by
    simpa only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
      using congrArg (fun i : ℤ => (i:ZMod q)) hd.square
  have h : coord ((w:ZMod q)*j^17) p a = 4*(t*j^2)^17 := by
    calc
      _ = ((w:ZMod q)^2*j^34 + (5^32+2*(2*p-1)*5^31)*((u:ZMod q)*j)^34) * p^a.val := by
        unfold coord
        rw [hj]
        ring
      _ = 2*j^34 * (((v:ZMod q)+(2*p-1)*5^31*(u:ZMod q)^34) * p^a.val) := by
        rw [he]
        ring
      _ = _ := by rw [← ht]; ring
  rw [h]
  exact pass _

private theorem nz239 : (4 : ZMod 239) ≠ 0 := by decide
theorem sieve239 (hd : DWitness u b v w) (ht : AllLocal a u v) : a=0 ∨ a=6 ∨ a=9 ∨ a=15 := by
  have : Fact (Nat.Prime 239) := ⟨by norm_num⟩
  by_cases h : (239:ℤ) ∣ u
  · have hu : (u:ZMod 239) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd u 239).mpr h
    exact Or.inl (check239zero a _ (axis_nonzero nz239 hd hu)
      (axis_test hu ht.at239L pass239) (axis_test hu ht.at239R pass239))
  · have cp : IsCoprime ((239:ℕ):ℤ) u :=
      (Nat.prime_iff_prime_int.mp (by norm_num : Nat.Prime 239)).coprime_iff_not_dvd.mpr h
    obtain ⟨j,hj⟩ := inverse cp
    exact check239 a _ (coord_test hd hj ht.at239L pass239) (coord_test hd hj ht.at239R pass239)

private theorem nz1429 : (4 : ZMod 1429) ≠ 0 := by decide
theorem sieve1429 (hd : DWitness u b v w) (ht : AllLocal a u v) (ha : a=6 ∨ a=9 ∨ a=15) : a=9 := by
  have : Fact (Nat.Prime 1429) := ⟨by norm_num⟩
  by_cases h : (1429:ℤ) ∣ u
  · have hu : (u:ZMod 1429) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd u 1429).mpr h
    exfalso; exact (check1429zero a ha _ (axis_nonzero nz1429 hd hu)
      (axis_test hu ht.at1429L pass1429) (axis_test hu ht.at1429R pass1429))
  · have cp : IsCoprime ((1429:ℕ):ℤ) u :=
      (Nat.prime_iff_prime_int.mp (by norm_num : Nat.Prime 1429)).coprime_iff_not_dvd.mpr h
    obtain ⟨j,hj⟩ := inverse cp
    exact check1429 a ha _ (coord_test hd hj ht.at1429L pass1429) (coord_test hd hj ht.at1429R pass1429)

private theorem nz1531 : (4 : ZMod 1531) ≠ 0 := by decide
theorem sieve1531 (hd : DWitness u b v w) (ht : AllLocal a u v) (ha : a=9) : False := by
  have : Fact (Nat.Prime 1531) := ⟨by norm_num⟩
  by_cases h : (1531:ℤ) ∣ u
  · have hu : (u:ZMod 1531) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd u 1531).mpr h
    exfalso; exact (check1531zero a ha _ (axis_nonzero nz1531 hd hu)
      (axis_test hu ht.at1531L pass1531) (axis_test hu ht.at1531R pass1531))
  · have cp : IsCoprime ((1531:ℕ):ℤ) u :=
      (Nat.prime_iff_prime_int.mp (by norm_num : Nat.Prime 1531)).coprime_iff_not_dvd.mpr h
    obtain ⟨j,hj⟩ := inverse cp
    exact check1531 a ha _ (coord_test hd hj ht.at1531L pass1531) (coord_test hd hj ht.at1531R pass1531)

theorem local_sieve (hd : DWitness u b v w) (ht : AllLocal a u v) : a = 0 :=
  (sieve239 hd ht).resolve_right (fun h => sieve1531 hd ht (sieve1429 hd ht h))

end F517Twist

namespace F517Twist

open Fermat517
abbrev Golden := QuadraticAlgebra ℤ 1 1
abbrev phi : Golden := QuadraticAlgebra.omega
def alpha (u v : ℤ) : Golden := ⟨(v - 5^31*u^34)/2, 5^31*u^34⟩

variable {q : ℕ} {a : Fin 17} {u b v w : ℤ} {β : Golden}

theorem parity (hd : DWitness u b v w) : (2:ℤ) ∣ v - 5^31*u^34 := by
  have hc : (v:ZMod 2)^2 = 4*(b:ZMod 2)^17 + 5^63*(u:ZMod 2)^68 := by
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
      using congrArg (fun i : ℤ => (i:ZMod 2)) hd.curve
  have hf : ∀ i j k : ZMod 2, i^2 = 4*j^17 + 5^63*k^68 → i - 5^31*k^34 = 0 := by decide +kernel
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  simpa only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using hf _ _ _ hc

theorem alpha_trace (hd : DWitness u b v w) : (alpha u v).trace = v := by
  rw [QuadraticAlgebra.trace_def]
  change 2*((v-5^31*u^34)/2)+1*(5^31*u^34) = v
  rw [Int.mul_ediv_cancel' (parity hd)]
  ring

theorem alpha_norm (hd : DWitness u b v w) : (alpha u v).norm = b^17 := by
  have h : (alpha u v).trace^2 = 4*(alpha u v).norm + 5*(alpha u v).im^2 := by
    rw [QuadraticAlgebra.trace_def, QuadraticAlgebra.norm_def]
    ring
  rw [alpha_trace hd, show (alpha u v).im = 5^31*u^34 from rfl] at h
  apply mul_left_cancel₀ (by decide : (4:ℤ) ≠ 0)
  linear_combination hd.curve - h

theorem twice (t : Golden) :
    2*t = algebraMap ℤ Golden t.trace + (2*phi-1)*algebraMap ℤ Golden t.im := by
  have h := QuadraticAlgebra.re_smul_add_im_smul t
  rw [Algebra.smul_def,Algebra.smul_def,mul_one] at h
  rw [QuadraticAlgebra.trace_def,map_add,map_mul,map_mul,map_one,map_ofNat]
  unfold phi
  linear_combination -2*h

theorem alpha_twice (hd : DWitness u b v w) :
    2*alpha u v = (v:Golden) + (2*phi-1)*5^31*(u:Golden)^34 := by
  rw [twice, alpha_trace hd, show (alpha u v).im = 5^31*u^34 from rfl]
  simp only [map_pow, map_mul, map_ofNat, algebraMap_int_eq, Int.coe_castRingHom, mul_assoc]

theorem coprime_bv (hd : DWitness u b v w) : IsCoprime (b^17) v := by
  have h5 : ¬ (5:ℤ) ∣ b := by
    intro h
    have h' := dvd_sub h hd.b5
    rw [sub_sub_cancel] at h'
    exact F517Arithmetic.prime_five.not_isUnit (isUnit_of_dvd_one h')
  have hcp : IsCoprime (b^17) (5^63*u^68) := by
    exact ((F517Arithmetic.prime_five.coprime_iff_not_dvd.mpr h5).symm.pow_right.mul_right
      hd.coprime.symm.pow_right).pow_left
  have hc : IsCoprime (b^17) (v^2) := by
    rw [hd.curve, add_comm]
    exact hcp.add_mul_right_right _
  exact hc.of_isCoprime_of_dvd_right (dvd_pow_self v (by decide : 2 ≠ 0))

theorem alpha_coprime (hd : DWitness u b v w) : IsCoprime (alpha u v) (star (alpha u v)) := by
  have h := (coprime_bv hd).map (algebraMap ℤ Golden)
  rw [← alpha_trace hd, ← alpha_norm hd, QuadraticAlgebra.algebraMap_norm_eq_mul_star,
    QuadraticAlgebra.algebraMap_trace_eq_add_star] at h
  obtain ⟨s,t,ht⟩ := h
  refine ⟨s*star (alpha u v)+t,t,?_⟩
  linear_combination ht

theorem specialize (hd : DWitness u b v w) (he : alpha u v * phi^a.val = β^17)
    (p : ZMod q) (hp : p*p = 1+p) : LocalPower p a u v := by
  let f : Golden →ₐ[ℤ] ZMod q := QuadraticAlgebra.lift ⟨p, by simpa using hp⟩
  have hf : f phi = p := by simp [f, phi, QuadraticAlgebra.lift_apply_apply]
  have e : 2*β^17 = ((v:Golden)+(2*phi-1)*5^31*(u:Golden)^34)*phi^a.val := by
    rw [← alpha_twice hd, mul_assoc, he]
  refine ⟨f β, ?_⟩
  simpa only [map_mul, map_add, map_sub, map_ofNat, map_pow, map_intCast, map_one, hf] using
    congrArg f e

theorem global_sieve (hd : DWitness u b v w) (he : alpha u v * phi^a.val = β^17) :
    a = 0 := by
  apply local_sieve hd
  constructor <;> exact specialize hd he _ (by decide)

theorem untwist (hd : DWitness u b v w) : ∃ t : Golden, alpha u v = t^17 := by
  obtain ⟨i,t,ht⟩ := F517Golden.twist _ (alpha_coprime hd) b (alpha_norm hd)
  obtain rfl := global_sieve hd ht
  exact ⟨t,by simpa using ht⟩

end F517Twist
