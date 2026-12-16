import Conjectures.Goldbach.FctCube7.SepticField
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/- Small-prime ideal argument for the pure septic field used for the
second diagonal curve of Poonen, Schaefer and Stoll, Corollary 10.1.
The proof works in the actual residue field, with no index hypothesis. -/

namespace FctCubeSeven.Septic631

open Polynomial NumberField Module
open scoped nonZeroDivisors

set_option maxHeartbeats 2000000 in
private theorem small_index (p n : ℕ) (hp : p.Prime) (hne : p ≠ 2) (hn : 0 < n)
    (hb : p ^ n ≤ 91) (h7 : 7 ∣ p ^ n - 1)
    (hm : 2 ^ ((p ^ n - 1) / 7) ≡ 1 [MOD p]) : False := by
  have hl : 3 ≤ p := by have := hp.two_le; omega
  by_cases e : n = 1
  · subst n
    rw [pow_one] at hb h7 hm
    have ho := hp.odd_of_ne_two hne
    obtain ⟨k, hk⟩ := ho
    have h : p = 15 ∨ p = 29 ∨ p = 43 ∨ p = 57 ∨ p = 71 ∨ p = 85 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by decide : ¬ Nat.Prime 15) hp
    · exact (by decide : ¬ 2 ^ ((29 - 1) / 7) ≡ 1 [MOD 29]) hm
    · exact (by decide : ¬ 2 ^ ((43 - 1) / 7) ≡ 1 [MOD 43]) hm
    · exact (by decide : ¬ Nat.Prime 57) hp
    · exact (by decide : ¬ 2 ^ ((71 - 1) / 7) ≡ 1 [MOD 71]) hm
    · exact (by decide : ¬ Nat.Prime 85) hp
  have h2 : 2 ≤ n := by omega
  have h4 : n ≤ 4 := by
    by_contra! e5
    have h := (Nat.pow_le_pow_left hl 5).trans ((Nat.pow_le_pow_right hp.pos e5).trans hb)
    exact (by decide : ¬ (3 : ℕ) ^ 5 ≤ 91) h
  have h9 : p ≤ 9 := by
    by_contra! e10
    have h := (Nat.pow_le_pow_left e10 2).trans ((Nat.pow_le_pow_right hp.pos h2).trans hb)
    exact (by decide : ¬ (10 : ℕ) ^ 2 ≤ 91) h
  interval_cases p <;> interval_cases n <;> first
    | exact absurd h7 (by decide)
    | exact absurd hp (by decide)

private theorem inverse_mod {m : ℕ} (h : ¬ 7 ∣ m) : ∃ k : ℕ, 7 * k ≡ 1 [MOD m] := by
  have hn : NeZero m := ⟨fun e => h (e ▸ dvd_zero _)⟩
  have hc : Nat.Coprime 7 m := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 7)).mpr h
  let u := ZMod.unitOfCoprime 7 hc
  refine ⟨(u⁻¹ : ZMod m).val, (ZMod.natCast_eq_natCast_iff ..).mp ?_⟩
  rw [Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_one]
  exact u.val_inv

set_option maxHeartbeats 1400000 in
theorem small_field_root {F : Type} [Field F] [Fintype F] (x : F) (hx : x ^ 7 = 2)
    (hb : Fintype.card F ≤ 91) :
    ∃ p r : ℕ, CharP F p ∧ p.Prime ∧ p ≤ 91 ∧ r < p ∧ r ^ 7 ≡ 2 [MOD p] ∧ x = r := by
  obtain ⟨p, hc, n, hp, hq⟩ := FiniteField.card' F
  have hp' : p ≤ 91 := (Nat.le_self_pow n.pos.ne' p).trans (hq ▸ hb)
  suffices h : ∃ r : ℕ, r < p ∧ x = r by
    obtain ⟨r, hr, e⟩ := h
    refine ⟨p, r, hc, hp, hp', hr, (CharP.natCast_eq_natCast F p).mp ?_, e⟩
    rw [Nat.cast_pow, ← e, Nat.cast_ofNat, hx]
  by_cases he : x = 0
  · exact ⟨0, hp.pos, by rw [Nat.cast_zero, he]⟩
  have hn : p ≠ 2 := by
    intro e
    have ht : (2 : F) = 0 := by
      simpa only [e, Nat.cast_ofNat] using CharP.cast_eq_zero F p
    exact pow_ne_zero 7 he (hx.trans ht)
  have hpow := FiniteField.pow_card_sub_one_eq_one x he
  have hn7 : ¬ 7 ∣ Fintype.card F - 1 := by
    intro h7
    have hm : 2 ^ ((Fintype.card F - 1) / 7) ≡ 1 [MOD p] := by
      apply (CharP.natCast_eq_natCast F p).mp
      rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, ← hx, ← pow_mul,
        Nat.mul_div_cancel' h7, hpow]
    rw [hq] at hb h7 hm
    exact small_index p n hp hn n.pos hb h7 hm
  obtain ⟨k, hk⟩ := inverse_mod hn7
  refine ⟨2 ^ k % p, Nat.mod_lt _ hp.pos, ?_⟩
  rw [← CharP.natCast_eq_natCast_mod F p, Nat.cast_pow, Nat.cast_ofNat, ← hx, ← pow_mul,
    pow_eq_pow_of_modEq hk hpow, pow_one]

variable {K : Type} [Field K] [NumberField K]

def SmallNormTable (θ : 𝓞 K) : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ 91 → ∀ r : ℕ, r < p → r ^ 7 ≡ 2 [MOD p] →
    ∃ f : ℤ[X], (p : ℤ) ∣ f.eval (r : ℤ) ∧ (Algebra.norm ℤ (aeval θ f)).natAbs = p

set_option maxHeartbeats 1800000 in
theorem small_principal (θ : 𝓞 K) (hθ : θ ^ 7 = 2) (cert : SmallNormTable θ)
    (J : Ideal (𝓞 K)) (hne : J ≠ ⊥) (hJ : J.IsPrime)
    (hb : Ideal.absNorm J ≤ 91) : Submodule.IsPrincipal J := by
  classical
  have hmax : J.IsMaximal := hJ.isMaximal hne
  let _ := Ideal.Quotient.field J
  have hfin := Ring.HasFiniteQuotients.finiteQuotient hne
  let _ := Fintype.ofFinite (𝓞 K ⧸ J)
  let g := Ideal.Quotient.mkₐ ℤ J
  have ht : (g θ) ^ 7 = 2 := by rw [← map_pow, hθ, map_ofNat]
  rw [Ideal.absNorm_eq_natCard, Nat.card_eq_fintype_card] at hb
  obtain ⟨p, r, hc, hp, hp', hr, hm, he⟩ := small_field_root (g θ) ht hb
  obtain ⟨f, hf, hn⟩ := cert p hp hp' r hr hm
  have hmem : aeval θ f ∈ J := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change g (aeval θ f) = 0
    rw [← aeval_algHom_apply, he]
    have eq : (r : 𝓞 K ⧸ J) = algebraMap ℤ (𝓞 K ⧸ J) (r : ℤ) := by simp
    rw [eq, aeval_algebraMap_apply_eq_algebraMap_eval, eq_intCast]
    exact (CharP.intCast_eq_zero_iff _ p _).mpr hf
  have hmax' : (Ideal.span ({aeval θ f} : Set (𝓞 K))).IsMaximal := by
    have hpr := Ideal.prime_of_irreducible_absNorm_span (a := aeval θ f)
      (by rw [Ideal.absNorm_span_singleton, hn]; exact (Nat.irreducible_iff_nat_prime _).mpr hp)
    exact hpr.isMaximal_span_singleton
  have heq := hmax'.eq_of_le hJ.ne_top ((Ideal.span_singleton_le_iff_mem J).mpr hmem)
  rw [← heq]
  exact ⟨aeval θ f, rfl⟩

theorem septic_pid (θ : 𝓞 K) (hθ : θ ^ 7 = 2) (P : PowerBasis ℚ K)
    (hP : P.gen = (θ : K)) (hd : P.dim = 7) (cert : SmallNormTable θ) :
    IsPrincipalIdealRing (𝓞 K) := by
  apply NumberField.RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le_of_isPrime
  intro I hJ hb
  have h92 : Ideal.absNorm (I : Ideal (𝓞 K)) < 92 := by
    exact_mod_cast lt_of_le_of_lt hb (minkowski_lt θ hθ P hP hd)
  exact small_principal θ hθ cert _ (nonZeroDivisors.coe_ne_zero I) hJ (by omega)

end FctCubeSeven.Septic631
