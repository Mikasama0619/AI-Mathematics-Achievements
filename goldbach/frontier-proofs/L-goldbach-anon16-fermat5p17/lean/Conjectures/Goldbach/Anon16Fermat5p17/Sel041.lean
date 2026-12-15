import Conjectures.Goldbach.Anon16Fermat5p17.Sel026
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Algebra
import Mathlib.Data.Nat.Factorization.Basic

/- Source: adapted from Conjectures.Goldbach.Anon16Fermat5p13.A041 and Stoll section 8. -/

/- Adapted from Anon16Fermat5p11.Part041 by bangbangcow. -/
namespace F517Half.LocalTwo
open Polynomial
open GoodTwo

noncomputable section
def primeTwo := RingHom.ker (Int.castRingHom K)
instance : primeTwo.IsPrime := RingHom.ker_isPrime _
abbrev M := primeTwo.primeCompl
abbrev B := Localization.AtPrime primeTwo

theorem oddUnit (m : M) : IsUnit (Int.castRingHom K m) :=
  isUnit_iff_ne_zero.mpr m.prop

theorem oddUnitQ (m : M) : IsUnit (Int.castRingHom ℚ m) := by
  apply isUnit_iff_ne_zero.mpr
  intro h
  have e : m.val = 0 := Int.cast_eq_zero.mp h
  exact m.prop (by rw [e];exact primeTwo.zero_mem)

def down : B →+* K := IsLocalization.lift oddUnit
def up : B →+* ℚ := IsLocalization.lift oddUnitQ

theorem downSurj : Function.Surjective down := by
  intro x
  obtain ⟨a,rfl⟩ := ZMod.intCast_surjective x
  exact ⟨a,map_intCast _ a⟩

theorem downKer {b : B} : down b=0 ↔ 2 ∣ b := by
  constructor
  · intro h
    obtain ⟨a,s,rfl⟩ := IsLocalization.exists_mk'_eq M b
    have hs := (IsLocalization.lift_mk'_spec (S:=B) oddUnit a 0 s).mp h
    rw [mul_zero] at hs
    have h2 : (2:ℤ) ∣ a := (ZMod.intCast_zmod_eq_zero_iff_dvd a 2).mp hs
    have hh := map_dvd (algebraMap ℤ B) h2
    rw [map_ofNat,← IsLocalization.mk'_spec B a s] at hh
    exact (IsLocalization.map_units B s).dvd_mul_right.mp hh
  · rintro ⟨c,rfl⟩
    rw [map_mul,map_ofNat,show (2:K)=0 by decide,zero_mul]

theorem upInj : Function.Injective up := by
  apply (IsLocalization.lift_injective_iff (S:=B) oddUnitQ).mpr
  intro a b
  constructor
  · intro h
    have hh := congrArg up h
    unfold up at hh
    rwa [IsLocalization.lift_eq,IsLocalization.lift_eq] at hh
  · intro h
    exact congrArg _ (Int.cast_injective (α:=ℚ) h)

theorem clearQ (x : ℚ) : ∃ (n : ℕ) (b : B), x*2^n=up b := by
  obtain ⟨n,m,hm,hd⟩ := Nat.exists_eq_pow_mul_and_not_dvd x.den_ne_zero 2 (by decide)
  have hm' : (m : ℤ) ∈ M := by
    change (m:ℤ) ∉ RingHom.ker (Int.castRingHom K)
    rw [RingHom.mem_ker]
    change ¬ ((m:ℤ):ZMod 2)=0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast hm
  let s : M := ⟨m,hm'⟩
  refine ⟨n,IsLocalization.mk' B x.num s,?_⟩
  symm
  apply (IsLocalization.lift_mk'_spec (S:=B) oddUnitQ _ _ _).mpr
  change (x.num:ℚ)=((m:ℤ):ℚ)*(x*2^n)
  have hx := Rat.num_div_den x
  rw [div_eq_iff (by exact_mod_cast x.den_ne_zero : (x.den:ℚ) ≠ 0), hd] at hx
  push_cast at hx ⊢
  rw [hx];ring

def upP : B[X] →+* ℚ[X] := Polynomial.mapRingHom up
def downP : B[X] →+* K[X] := Polynomial.mapRingHom down
theorem upPInj : Function.Injective upP := Polynomial.map_injective up upInj
theorem downPSurj : Function.Surjective downP := Polynomial.map_surjective down downSurj

theorem downPKer {p : B[X]} : downP p=0 ↔ 2 ∣ p := by
  rw [← map_ofNat (C : B →+* B[X]) 2, C_dvd_iff_dvd_coeff]
  change p.map down=0 ↔ _
  simp only [← downKer]
  constructor
  · intro h i
    rw [← coeff_map,h,coeff_zero]
  · intro h
    ext i
    rw [coeff_map,h,coeff_zero]

theorem clearP (p : ℚ[X]) : ∃ (n : ℕ) (b : B[X]), p*2^n=upP b := by
  let _ : Algebra B ℚ := up.toAlgebra
  have _ : IsLocalization.Away (2:B) ℚ := by
    apply IsLocalization.Away.mk
    · change IsUnit (up 2)
      rw [map_ofNat]
      exact isUnit_iff_ne_zero.mpr (by norm_num)
    · intro x
      change ∃ n : ℕ, ∃ b : B, x*up 2^n=up b
      rw [map_ofNat]
      exact clearQ x
    · intro a b h
      exact ⟨0,by rw [upInj (show up a=up b from h)]⟩
  let _ := Polynomial.algebra B ℚ
  have hp := Polynomial.isLocalization (Submonoid.powers (2:B)) ℚ
  rw [Submonoid.map_powers,map_ofNat] at hp
  have _ : IsLocalization.Away (2:B[X]) ℚ[X] := hp
  have he := IsLocalization.Away.surj (2:B[X]) p
  rw [map_ofNat] at he
  exact he

end
end F517Half.LocalTwo
