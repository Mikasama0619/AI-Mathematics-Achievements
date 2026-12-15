import Conjectures.Goldbach.Anon16Fermat5p17.BField
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Fintype
import Mathlib.Algebra.CharZero.Infinite

/- Adapted from Goldbach Anon16Fermat5p13 BRam at f3ac09af5d4b. -/
noncomputable section
namespace F517Real
open NumberField Module
open scoped NumberField

theorem lam_ramified : Associated (lam^8) (17:R) := by
  let u := lam^7-7*lam^6+26*lam^5-55*lam^4+66*lam^3-42*lam^2+12*lam-1
  have e : lam^8=17*u := by unfold u; linear_combination lam_eq
  have hu : IsCoprime lam u := by
    refine ⟨lam^6-7*lam^5+26*lam^4-55*lam^3+66*lam^2-42*lam+12,-1,?_⟩
    unfold u
    ring
  have hud : u ∣ lam^8 := ⟨17,by rw [e,mul_comm]⟩
  have h : IsUnit u := hu.pow_left.isUnit_of_dvd' hud (dvd_refl u)
  exact (show Associated (17:R) (lam^8) from ⟨h.unit,e.symm⟩).symm

theorem lam_norm : Ideal.absNorm (Ideal.span {lam}) = 17 := by
  apply Nat.pow_left_injective (by decide : (8:ℕ) ≠ 0)
  dsimp only
  rw [← map_pow, Ideal.span_singleton_pow,
    Ideal.span_singleton_eq_span_singleton.mpr lam_ramified]
  simpa only [Nat.cast_ofNat,RingOfIntegers.rank,degree] using
    Ideal.absNorm_span_natCast (S:=R) 17

theorem lam_prime : Prime lam := by
  apply Ideal.prime_of_irreducible_absNorm_span
  rw [lam_norm]
  exact (Nat.prime_iff.mp (by decide : Nat.Prime 17)).irreducible

theorem lam_dvd_iff (n : ℤ) : lam ∣ (n:R) ↔ (17:ℤ) ∣ n := by
  have h := lam_norm
  rw [Ideal.absNorm_span_singleton] at h
  have hp : Prime (Algebra.norm ℤ lam) := Int.prime_iff_natAbs_prime.mpr (h ▸ by decide)
  rw [← Ideal.norm_dvd_iff hp, ← Int.natAbs_dvd, h]
  norm_num

theorem lam_residue (x:R) : ∃ n:ℤ, lam ∣ x-n := by
  let I := Ideal.span {lam}
  have h : Nat.card (R ⧸ I) = 17 := (Ideal.absNorm_eq_natCard I).symm.trans lam_norm
  let : Finite (R ⧸ I) := Nat.finite_of_card_ne_zero (by rw [h]; decide)
  let := Fintype.ofFinite (R ⧸ I)
  let e := ZMod.ringEquivOfPrime (R ⧸ I) (by decide : Nat.Prime 17)
    (by rw [← Nat.card_eq_fintype_card,h])
  obtain ⟨y,hy⟩ := e.surjective (Ideal.Quotient.mk I x)
  obtain ⟨m,rfl⟩ := ZMod.natCast_zmod_surjective y
  refine ⟨m,Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp ?_)⟩
  rw [map_natCast] at hy
  rw [map_sub, Int.cast_natCast, map_natCast, ←hy,sub_self]

end F517Real
