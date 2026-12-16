import Conjectures.Goldbach.FctCube7.Pack0002
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FinCases

section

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

end

section

/-!
A two-curve refinement of the diagonal septic covers of the first three
twists in Poonen, Schaefer and Stoll, Section 10.1. The argument here
uses the extra factor 1728 imposed by the primitive j condition.
-/
namespace FctCubeSeven

def SepticSolutions : Prop :=
  ∃ r s t : ℤ, r*s*t ≠ 0 ∧ IsCoprime r s ∧ IsCoprime r t ∧ IsCoprime s t ∧
    (r^7 + s^7 + 162*t^7 = 0 ∨ r^7 + 2*s^7 + 81*t^7 = 0)

private theorem split81 {a b c w : ℤ} (hab : IsCoprime a b)
    (hac : IsCoprime a c) (hbc : IsCoprime b c)
    (ha : 3 ∣ a) (h : a*b*c = 81*w^7) :
    ∃ r s t : ℤ, a = 81*r^7 ∧ b = s^7 ∧ c = t^7 := by
  have h3 : IsCoprime (3 : ℤ) (b*c) :=
    (hab.mul_right hac).of_isCoprime_of_dvd_left ha
  have h81 : IsCoprime (81 : ℤ) (b*c) := by
    rw [show (81 : ℤ) = 3^4 by norm_num]
    exact h3.pow_left
  obtain ⟨u, hu⟩ := h81.dvd_of_dvd_mul_right (y := a)
    (show (81 : ℤ) ∣ a*(b*c) by rw [← mul_assoc, h]; exact dvd_mul_right _ _)
  have hw : u*(b*c) = w^7 := by
    rw [hu] at h
    apply mul_left_cancel₀ (show (81 : ℤ) ≠ 0 by norm_num)
    linear_combination h
  have hu' : IsCoprime u (b*c) := (hab.mul_right hac).of_isCoprime_of_dvd_left
    (by rw [hu]; exact dvd_mul_left _ _)
  obtain ⟨⟨r, hr⟩, ⟨v, hv⟩⟩ := Int.eq_pow_of_mul_eq_pow_odd hu' ⟨3, rfl⟩ hw
  obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := Int.eq_pow_of_mul_eq_pow_odd hbc ⟨3, rfl⟩ hv
  exact ⟨r,s,t,by rw [hu, hr]; rfl,hs,ht⟩

private theorem septic_result {a b c r s t k l : ℤ} (hab : IsCoprime a b)
    (hac : IsCoprime a c) (hbc : IsCoprime b c)
    (hs : a+b+c = 0) (hn : a*b*c ≠ 0)
    (ha : a = r^7) (hb : b = k*s^7) (hc : c = l*t^7)
    (hkl : (k = 1 ∧ l = 162) ∨ (k = 2 ∧ l = 81)) : SepticSolutions := by
  have hd : r ∣ a := by rw [ha]; exact dvd_pow_self _ (by decide)
  have he : s ∣ b := by rw [hb]; exact (dvd_pow_self _ (by decide : 7 ≠ 0)).mul_left _
  have hf : t ∣ c := by rw [hc]; exact (dvd_pow_self _ (by decide : 7 ≠ 0)).mul_left _
  refine ⟨r, s, t, ?_, IsCoprime.mono hd he hab, IsCoprime.mono hd hf hac,
    IsCoprime.mono he hf hbc, ?_⟩
  · intro h
    apply hn
    rw [ha, hb, hc, show r^7*(k*s^7)*(l*t^7) = k*l*(r*s*t)^7 by ring, h]
    norm_num
  · rw [ha, hb, hc] at hs
    rcases hkl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (by simpa only [one_mul] using hs)
    · exact Or.inr hs

private theorem split_even {a b c w : ℤ} (hab : IsCoprime a b)
    (hac : IsCoprime a c) (hbc : IsCoprime b c)
    (hs : a+b+c = 0) (hn : a*b*c ≠ 0)
    (ha : 2 ∣ a) (h : a*b*c = 162*w^7) : SepticSolutions := by
  obtain ⟨u,hu⟩ := ha
  have hw : u*b*c = 81*w^7 := by
    rw [hu] at h
    linarith only [h]
  have hu' : u ∣ a := by rw [hu]; exact dvd_mul_left _ _
  have hub := hab.of_isCoprime_of_dvd_left hu'
  have huc := hac.of_isCoprime_of_dvd_left hu'
  have h3 : Prime (3 : ℤ) := by norm_num; decide
  have h3' : (3 : ℤ) ∣ u*b*c := by rw [hw]; exact (by decide : (3 : ℤ) ∣ 81).mul_right _
  rcases h3.dvd_or_dvd h3' with h3ub | h3c
  · rcases h3.dvd_or_dvd h3ub with h3u | h3b
    · obtain ⟨t, r, s, ht, hr, hss⟩ := split81 hub huc hbc h3u hw
      exact septic_result (k := 1) (l := 162) (r := r) (s := s) (t := t)
        hbc hab.symm hac.symm (by linear_combination hs)
        (by rw [mul_comm (b*c) a, ← mul_assoc]; exact hn)
        hr (by rw [hss, one_mul]) (by rw [hu, ht]; ring) (Or.inl ⟨rfl,rfl⟩)
    · obtain ⟨t, s, r, ht, hss, hr⟩ := split81 (w := w) hub.symm hbc huc h3b
        (by rw [mul_comm b u, hw])
      exact septic_result (k := 2) (l := 81) (r := r) (s := s) (t := t)
        hac.symm hbc.symm hab (by linear_combination hs)
        (by rw [mul_assoc, mul_comm c (a*b)]; exact hn)
        hr (by rw [hu, hss]) ht (Or.inr ⟨rfl,rfl⟩)
  · obtain ⟨t, s, r, ht, hss, hr⟩ := split81 (w := w) huc.symm hbc.symm hub h3c
      (by rw [mul_assoc, mul_comm c (u*b), hw])
    exact septic_result (k := 2) (l := 81) (r := r) (s := s) (t := t)
      hab.symm hbc hac (by linear_combination hs)
      (by rw [mul_comm b a]; exact hn) hr (by rw [hu, hss]) ht (Or.inr ⟨rfl,rfl⟩)

theorem diagonal_septics {u v w : ℤ} (huv : IsCoprime u v)
    (hn : u*v*(u-v) ≠ 0) (h : u*v*(u-v) = 162*w^7) : SepticSolutions := by
  have hu : IsCoprime u (v-u) := by
    rw [show v-u = v+u*(-1) by ring]
    exact IsCoprime.add_mul_left_right_iff.mpr huv
  have hv : IsCoprime (-v) (v-u) := by
    rw [show v-u = v*1-u by ring]
    exact (IsCoprime.mul_sub_left_right_iff.mpr huv.symm).neg_left
  have e : u*(-v)*(v-u) = u*v*(u-v) := by ring
  have h2 : Prime (2 : ℤ) := by norm_num; decide
  have hd : (2 : ℤ) ∣ u*(-v)*(v-u) := by
    rw [e,h]
    exact (by decide : (2 : ℤ) ∣ 162).mul_right _
  rcases h2.dvd_or_dvd hd with huv' | hd'
  · rcases h2.dvd_or_dvd huv' with hu' | hv'
    · exact split_even huv.neg_right hu hv (by ring) (by rw [e]; exact hn) hu' (e.trans h)
    · exact split_even (w := w) huv.neg_right.symm hv hu (by ring)
        (by rw [mul_comm (-v) u,e]; exact hn) hv' (by rw [mul_comm (-v) u,e,h])
  · exact split_even (w := w) hu.symm hv.symm huv.neg_right (by ring)
      (by rw [mul_assoc, mul_comm (v-u), e]; exact hn) hd'
      (by rw [mul_assoc, mul_comm (v-u), e,h])

theorem diagonal_septics_scaled {u v w : ℤ} (huv : IsCoprime u v)
    (hn : u*v*(u-v) ≠ 0) (h : 1728*(u*v*(u-v)) = w^7) : SepticSolutions := by
  have h2 : Prime (2 : ℤ) := by norm_num; decide
  have h3 : Prime (3 : ℤ) := by norm_num; decide
  have ha : 2 ∣ w := h2.dvd_of_dvd_pow (n := 7)
    (by rw [← h]; exact (by decide : (2 : ℤ) ∣ 1728).mul_right _)
  have hb : 3 ∣ w := h3.dvd_of_dvd_pow (n := 7)
    (by rw [← h]; exact (by decide : (3 : ℤ) ∣ 1728).mul_right _)
  have h23 : IsCoprime (2 : ℤ) 3 := ⟨-1, 1, by norm_num⟩
  obtain ⟨m, hm⟩ := h23.mul_dvd ha hb
  rw [hm] at h
  apply diagonal_septics (w := m) huv hn
  linarith only [h]

end FctCubeSeven

end

section

/- Source: Klein quartic and covariants of Poonen, Schaefer and Stoll,
sections 4 and 7. The parameter is obtained by taking the ratio of
the first two monomials in the Klein quartic. The factorization below
compares the two degree eight maps before any Galois descent. -/

namespace FctCubeSeven.Octic

open Polynomial

variable {k : Type} [Field k]

def klein (x y z : k) := x^3*y + y^3*z + z^3*x

def phi6 (x y z : k) := x^5*z + y^5*x + z^5*y - 5*x^2*y^2*z^2

def phi14 (x y z : k) :=
  x^14 - 34*x^11*y^2*z - 250*x^9*y*z^4 + 375*x^8*y^4*z^2 +
  18*x^7*y^7 + 18*x^7*z^7 - 126*x^6*y^3*z^5 - 126*x^5*y^6*z^3 -
  250*x^4*y^9*z + 375*x^4*y^2*z^8 - 126*x^3*y^5*z^6 +
  375*x^2*y^8*z^4 - 34*x^2*y*z^11 - 34*x*y^11*z^2 -
  250*x*y^4*z^9 + y^14 + 18*y^7*z^7 + z^14

private def aux (x y z : k) := (x^3*y)^2 + x^3*y*(y^3*z) + (y^3*z)^2

set_option maxHeartbeats 2400000 in
private theorem first_identity (x y z : k) (hf : klein x y z = 0) :
    (phi6 x y z ^ 2 + 13 * phi6 x y z * (x*y*z)^2 + 49 * ((x*y*z)^2)^2) *
      ((x*y*z)^2)^2 = aux x y z ^ 3 := by
  unfold klein at hf
  unfold phi6 aux
  linear_combination (-x^15*y^5 + x^13*y^4*z^3 - 2*x^12*y^7*z + x^10*y^6*z^4 -
    4*x^9*y^9*z^2 + 2*x^8*y^5*z^7 + 5*x^7*y^8*z^5 - 3*x^6*y^11*z^3 +
    2*x^5*y^7*z^8 + x^4*y^10*z^6 - 2*x^3*y^13*z^4 + x^3*y^6*z^11 -
    x^2*y^9*z^9 + x*y^12*z^7 - y^15*z^5) * hf

set_option maxHeartbeats 2400000 in
private theorem second_identity (x y z : k) (hf : klein x y z = 0) :
    phi14 x y z * (x*y*z)^2 = aux x y z *
      (phi6 x y z ^ 2 + 245 * phi6 x y z * (x*y*z)^2 + 2401 * ((x*y*z)^2)^2) := by
  unfold klein at hf
  unfold phi6 phi14 aux
  linear_combination (-270*x^10*y^3*z^3 - 2*x^9*y^6*z + 18*x^8*y^2*z^6 -
    790*x^7*y^5*z^4 - 217*x^6*y^8*z^2 - x^5*y^11 + 409*x^5*y^4*z^7 -
    557*x^4*y^7*z^5 - 269*x^3*y^10*z^3 - 35*x^3*y^3*z^10 -
    215*x^2*y^6*z^8 - 2*x*y^9*z^6 + x*y^2*z^13 - y^5*z^11) * hf

theorem covariant_identity (x y z : k) (hf : klein x y z = 0) (hn : x*y*z ≠ 0) :
    (phi14 x y z)^3 * (x*y*z)^2 =
      (phi6 x y z ^ 2 + 13 * phi6 x y z * (x*y*z)^2 + 49 * ((x*y*z)^2)^2) *
      (phi6 x y z ^ 2 + 245 * phi6 x y z * (x*y*z)^2 + 2401 * ((x*y*z)^2)^2)^3 := by
  apply mul_right_cancel₀ (pow_ne_zero 2 (pow_ne_zero 2 hn))
  rw [mul_assoc,← pow_succ',← mul_pow,second_identity x y z hf,mul_pow,
    ← first_identity x y z hf,mul_right_comm]

variable [CharZero k]

theorem recover_j (t j h b u : k) (hb : b ≠ 0)
    (he : (t^2+13*t+49)*(t^2+5*t+1)^3 = j*t) (ht : t*h = 49*b)
    (hu : u^3*b = (h^2+13*h*b+49*b^2)*(h^2+245*h*b+2401*b^2)^3) :
    u^3=j*h^7 := by
  have e₁ : (t^2+13*t+49)*h^2 = 49*(h^2+13*h*b+49*b^2) := by
    linear_combination (t*h+49*b+13*h)*ht
  have e₂ : (t^2+5*t+1)*h^2 = h^2+245*h*b+2401*b^2 := by
    linear_combination (t*h+49*b+5*h)*ht
  apply mul_left_cancel₀ (show 49*b ≠ 0 by exact mul_ne_zero (by norm_num) hb)
  calc
    _ = 49*(u^3*b) := by ring
    _ = ((t^2+13*t+49)*h^2)*((t^2+5*t+1)*h^2)^3 := by
      rw [hu,e₁,e₂,← mul_assoc (49:k)]
    _ = ((t^2+13*t+49)*(t^2+5*t+1)^3)*h^8 := by ring
    _ = _ := by rw [he,← ht]; ring

private theorem ratio_exists [IsAlgClosed k] (t : k) (ht : t ≠ 0) :
    ∃ r : k, r ≠ 0 ∧ r+1 ≠ 0 ∧ t*(r^3-5*r^2-8*r-1) = 49*r*(r+1) := by
  let p : k[X] := X^3 - C (5+49/t)*X^2 - C (8+49/t)*X - 1
  have hp : p.natDegree = 3 := by unfold p; compute_degree!
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_root p (degree_ne_of_natDegree_ne (by rw [hp]; decide))
  simp only [IsRoot,p,eval_sub,eval_pow,eval_mul,eval_X,eval_C,eval_one] at hr
  field_simp at hr
  have he : t*(r^3-5*r^2-8*r-1) = 49*r*(r+1) := by linear_combination hr
  refine ⟨r,?_,?_,he⟩
  · intro h
    rw [h] at he
    exact ht (by linear_combination -he)
  · intro h
    rw [show r = -1 by linear_combination h] at he
    exact ht (by linear_combination he)

omit [CharZero k] in
private theorem ratio_identity (t r x y z : k)
    (he : t*(r^3-5*r^2-8*r-1) = 49*r*(r+1)) (hA : x^3*y = r*(y^3*z))
    (hf : klein x y z = 0) (hn : x*y*z ≠ 0) :
    t*phi6 x y z = 49*(x*y*z)^2 := by
  let A := x^3*y
  let B := y^3*z
  let D := z^3*x
  have hD : D = -(r+1)*B := by
    unfold klein at hf
    unfold D B
    linear_combination hf-hA
  have hi : phi6 x y z * (x*y*z)^2 = A^2*D+B^2*A+D^2*B-5*(A*B*D) := by
    unfold phi6 A B D
    ring
  have hq : (x*y*z)^2 * (x*y*z)^2 = A*B*D := by unfold A B D; ring
  change A = r*B at hA
  apply mul_right_cancel₀ (pow_ne_zero 2 hn)
  rw [mul_assoc t,mul_assoc (49:k),hi,hq,hA,hD]
  linear_combination -B^3*he

theorem parameter_lifts [IsAlgClosed k] (t j : k) (ht : t ≠ 0)
    (he : (t^2+13*t+49)*(t^2+5*t+1)^3 = j*t) :
    ∃ x y z : k, x*y*z ≠ 0 ∧ klein x y z = 0 ∧ phi6 x y z ≠ 0 ∧
      t * phi6 x y z = 49 * (x*y*z)^2 ∧ (phi14 x y z)^3 = j * (phi6 x y z)^7 := by
  obtain ⟨r,hr,hs,hi⟩ := ratio_exists t ht
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (-(r^2*(r+1))) (by decide : 0 < 7)
  have hu' : u ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by decide : (7:ℕ) ≠ 0)] at hu
    exact (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hr) hs)) hu.symm
  have hf : klein (r*u) r (u^3) = 0 := by
    unfold klein
    linear_combination r*u^3*hu
  have hn : (r*u)*r*u^3 ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hr hu') hr)
    (pow_ne_zero 3 hu')
  have h := ratio_identity t r (r*u) r (u^3) hi (by ring) hf hn
  refine ⟨r*u,r,u^3,hn,hf,?_,h,?_⟩
  · intro h₀
    rw [h₀,mul_zero] at h
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hn) h.symm
  · exact recover_j _ _ _ _ _ (pow_ne_zero _ hn) he h (covariant_identity _ _ _ hf hn)

end FctCubeSeven.Octic

end

section

/-!
Explicit flex triangle transport on the Klein quartic. The projective
involution has entries in the real cubic of conductor seven. The
Hessian and its bordered determinant are handled by transporting
the gradient and the adjugate separately, following the covariant
description in Poonen, Schaefer and Stoll, section 7. The resulting
seven companions of the coordinate triangle use only a rational cubic
and the seventh roots of unity.
-/

namespace FctCubeSeven.Octic.Flex
open Polynomial

variable {k : Type} [Field k]

def d (t : k) := 2+t-t^2
def row (t x y z : k) := x+t*y+(1-t^2)*z

def cubic (x y z : k) :=
  -x^3-y^3-z^3+x^2*y+y^2*z+z^2*x+2*(x*y^2+y*z^2+z*x^2)+x*y*z

private def grad (x y z : k) := 5*x^4*z+y^5-10*x*y^2*z^2

private def adj (x y z p q r : k) :=
  (y^4-4*x*y*z^2)*p+(2*x^3*z-y^2*z^2)*q+(2*z^3*y-x^2*y^2)*r

private def dot (x y z p q r : k) := x*p+y*q+z*r

private def ag (x y z : k) := adj x y z (grad x y z) (grad y z x) (grad z x y)

private theorem euler (x y z : k) :
    6*phi6 x y z = dot x y z (grad x y z) (grad y z x) (grad z x y) := by
  unfold dot grad phi6
  ring

set_option maxHeartbeats 1000000 in
private theorem border (x y z : k) :
    phi14 x y z =
    dot (grad x y z) (grad y z x) (grad z x y) (ag x y z) (ag y z x) (ag z x y) := by
  unfold dot ag adj grad phi14
  ring

private theorem scale (a b x y z p q r : k) :
    dot (a*x) (a*y) (a*z) (b*p) (b*q) (b*r) = a*b*dot x y z p q r := by
  unfold dot
  ring

private theorem dot_row (t : k) (ht : t^3+t^2-2*t-1 = 0) (x y z p q r : k) :
    dot (row t x y z) (row t z x y) (row t y z x)
      (row t p q r) (row t r p q) (row t q r p) = d t^2 * dot x y z p q r := by
  unfold dot row d
  linear_combination (2*p*x - p*y - p*z - q*x + 2*q*y - q*z - r*x - r*y + 2*r*z)*ht

set_option maxHeartbeats 1700000 in
theorem triple (t : k) (ht : t^3+t^2-2*t-1 = 0) (x y z : k) :
    7*(row t x y z * row t z x y * row t y z x) = d t^3 * cubic x y z := by
  unfold row d cubic
  linear_combination (t^3*(-x^3 + x^2*y + 2*x^2*z + 2*x*y^2 - 6*x*y*z + x*z^2 - y^3 + y^2*z + 2*y*z^2 - z^3) +
    t^2*(4*x^3 - 4*x^2*y - x^2*z - x*y^2 + 3*x*y*z - 4*x*z^2 + 4*y^3 - 4*y^2*z - y*z^2 +
    4*z^3) + t*(-3*x^3 + 3*x^2*y - x^2*z - x*y^2 + 3*x*y*z + 3*x*z^2 - 3*y^3 + 3*y^2*z -
    y*z^2 - 3*z^3) - 8*x^3 + x^2*y + 9*x^2*z + 9*x*y^2 - 6*x*y*z + x*z^2 - 8*y^3 + y^2*z +
    9*y*z^2 - 8*z^3)*ht

set_option maxHeartbeats 2500000 in
theorem klein_row (t : k) (ht : t^3+t^2-2*t-1 = 0) (x y z : k) :
    klein (row t x y z) (row t z x y) (row t y z x) = d t^4 * klein x y z := by
  unfold row d klein
  linear_combination (t^5*(-x^3*y + x^3*z + x*y^3 - x*z^3 - y^3*z + y*z^3) + t^4*(4*x^3*y - x^3*z - 3*x^2*y^2
    - 3*x^2*z^2 - x*y^3 + 4*x*z^3 + 4*y^3*z - 3*y^2*z^2 - y*z^3) + t^3*(-x^4 - x^3*y - x^3*z
    + 3*x^2*y^2 + 3*x^2*z^2 - x*y^3 - x*z^3 - y^4 - y^3*z + 3*y^2*z^2 - y*z^3 - z^4) +
    t^2*(-9*x^3*y + 3*x^3*z + 3*x^2*y^2 + 3*x^2*y*z + 3*x^2*z^2 + 3*x*y^3 + 3*x*y^2*z +
    3*x*y*z^2 - 9*x*z^3 - 9*y^3*z + 3*y^2*z^2 + 3*y*z^3) + t*(x^4 + 7*x^3*y - 2*x^3*z -
    3*x^2*y^2 - 3*x^2*y*z - 3*x^2*z^2 - 2*x*y^3 - 3*x*y^2*z - 3*x*y*z^2 + 7*x*z^3 + y^4 +
    7*y^3*z - 3*y^2*z^2 - 2*y*z^3 + z^4) - x^4 + 12*x^3*y - 2*x^3*z - 3*x^2*y^2 - 6*x^2*y*z
    - 3*x^2*z^2 - 2*x*y^3 - 6*x*y^2*z - 6*x*y*z^2 + 12*x*z^3 - y^4 + 12*y^3*z - 3*y^2*z^2 -
    2*y*z^3 - z^4)*ht

set_option maxHeartbeats 5000000 in
private theorem grad_row (t : k) (ht : t^3+t^2-2*t-1 = 0) (x y z : k) :
    grad (row t x y z) (row t z x y) (row t y z x) =
      d t^4 * row t (grad x y z) (grad y z x) (grad z x y) := by
  unfold grad row d
  linear_combination (t^7*(x^5 - 5*x*z^4 - y^5 + 5*y*z^4) + t^6*(-5*x^5 - 20*x^3*y*z - 10*x^2*y^3 +
    40*x^2*y^2*z + 10*x^2*y*z^2 - 20*x*y^2*z^2 + 20*x*y*z^3 + 5*x*z^4 + y^5 - 25*y*z^4 +
    4*z^5) + t^5*(4*x^5 + 5*x^4*z + 10*x^3*y^2 + 20*x^3*y*z - 60*x^2*y^2*z - 30*x^2*y*z^2 +
    20*x^2*z^3 + 20*x*y^4 - 20*x*y*z^3 + 10*x*z^4 + y^5 + 5*y^4*z + 10*y^2*z^3 + 5*y*z^4) +
    t^4*(11*x^5 + 10*x^4*y + 15*x^4*z + 20*x^3*y*z + 20*x^2*y^3 - 60*x^2*y^2*z -
    30*x^2*y*z^2 - 20*x^2*z^3 - 10*x*y^4 - 25*x*z^4 + 4*y^5 - 5*y^4*z + 10*y^3*z^2 +
    70*y*z^4 - 10*z^5) + t^3*(-15*x^5 - 15*x^4*y - 25*x^4*z - 40*x^3*y*z - 30*x^3*z^2 -
    20*x^2*y^3 + 140*x^2*y^2*z + 140*x^2*y*z^2 - 40*x^2*z^3 - 55*x*y^4 + 20*x*y^3*z +
    20*x*y^2*z^2 + 20*x*y*z^3 - 9*y^5 - 15*y^4*z - 10*y^3*z^2 - 10*y^2*z^3 - 50*y*z^4 -
    6*z^5) + t^2*(-18*x^5 - 5*x^4*y - 40*x^4*z - 30*x^3*y^2 + 20*x^3*y*z + 10*x^3*z^2 -
    20*x^2*y^3 + 120*x^2*y^2*z - 60*x^2*y*z^2 + 50*x^2*z^3 + 20*x*y^4 - 40*x*y^3*z +
    90*x*y^2*z^2 + 20*x*z^4 - 12*y^5 - 5*y^4*z - 10*y^3*z^2 - 105*y*z^4 + 15*z^5) +
    t*(10*x^5 + 10*x^4*y + 55*x^4*z + 40*x^3*z^2 - 10*x^2*y^3 - 60*x^2*y^2*z - 150*x^2*y*z^2
    + 10*x^2*z^3 + 75*x*y^4 - 20*x*y^3*z - 90*x*y^2*z^2 + 20*x*y*z^3 + 5*x*z^4 + 12*y^5 +
    10*y^4*z + 10*y^3*z^2 + 20*y^2*z^3 + 40*y*z^4 + 13*z^5) + 11*x^5 - 5*x^4*y + 60*x^4*z +
    10*x^3*y^2 - 20*x^3*z^2 + 20*x^2*y^3 - 110*x^2*y^2*z + 10*x^2*y*z^2 - 10*x^2*z^3 +
    10*x*y^4 + 40*x*y^3*z - 110*x*y^2*z^2 - 5*x*z^4 + 15*y^5 + 5*y^4*z + 10*y^3*z^2 +
    70*y*z^4 - z^5)*ht

set_option maxHeartbeats 10000000 in
private theorem adj_row (t : k) (ht : t^3+t^2-2*t-1 = 0) (x y z p q r : k) :
    adj (row t x y z) (row t z x y) (row t y z x)
        (row t p q r) (row t r p q) (row t q r p) =
      d t^4 * row t (adj x y z p q r) (adj y z x q r p) (adj z x y r p q) := by
  unfold adj row d
  linear_combination (2*p*x^3*y + 2*p*x^3*z - 13*p*x^2*y^2 + 8*p*x^2*y*z + 5*p*x^2*z^2 - 2*p*x*y^3 +
    8*p*x*y^2*z - 52*p*x*y*z^2 + 2*p*x*z^3 + 13*p*y^4 - 2*p*y^3*z - p*y^2*z^2 + 30*p*y*z^3 -
    2*q*x^4 - 4*q*x^3*y + 24*q*x^3*z - 4*q*x^2*y^2 - 8*q*x^2*y*z - 20*q*x^2*z^2 + 28*q*x*y^3
    - q*y^4 - 14*q*y^2*z^2 + q*z^4 + 14*r*x^4 + 2*r*x^3*y - 2*r*x^3*z - 7*r*x^2*y^2 +
    8*r*x^2*y*z - r*x^2*z^2 + 6*r*x*y^3 - 48*r*x*y^2*z + 4*r*x*y*z^2 - 2*r*x*z^3 + 2*r*y^3*z
    - r*y^2*z^2 + 26*r*y*z^3 - r*z^4 + t^7*(-2*p*x^3*y - p*x^2*y^2 + p*y^2*z^2 + 2*p*y*z^3 +
    q*x^2*y^2 - q*x^2*z^2 + 2*q*x*y^3 - 2*q*x*z^3 + r*x^4 + 4*r*x^2*y*z - 4*r*x*y^2*z -
    r*y^4) + t^6*(2*p*x^4 + 2*p*x^3*y - 2*p*x^3*z + 4*p*x^2*y^2 + 6*p*x^2*y*z - 2*p*x*y*z^2
    + 2*p*x*z^3 - 2*p*y^3*z - 10*p*y*z^3 - 2*q*x^3*y - q*x^2*y^2 + 5*q*x^2*z^2 - 10*q*x*y^3
    - 2*q*x*y^2*z + 6*q*x*y*z^2 + 2*q*x*z^3 + q*y^4 + q*z^4 - 5*r*x^4 + 2*r*x^3*y -
    4*r*x^3*z - 4*r*x^2*y^2 - 4*r*x^2*y*z + r*x^2*z^2 + 2*r*x*y^3 + 20*r*x*y^2*z -
    8*r*x*y*z^2 + r*y^4 - r*y^2*z^2) + t^5*(-2*p*x^4 + 6*p*x^3*y + 6*p*x^3*z + 3*p*x^2*y^2 -
    10*p*x^2*y*z + p*x^2*z^2 + 4*p*x*y^2*z - 6*p*x*y*z^2 - 2*p*x*z^3 + p*y^4 + 2*p*y^3*z -
    7*p*y^2*z^2 + 6*p*y*z^3 - 2*p*z^4 + q*x^4 + 4*q*x^3*y + 2*q*x^3*z + 2*q*x^2*y^2 -
    14*q*x^2*y*z + 2*q*x^2*z^2 + 2*q*x*y^3 - 4*q*x*y^2*z + 2*q*x*y*z^2 + 4*q*x*z^3 - q*y^4 +
    q*y^2*z^2 - 4*q*y*z^3 + 3*q*z^4 + 2*r*x^4 - 2*r*x^3*y + 4*r*x^3*z - 2*r*x^2*y^2 -
    14*r*x^2*y*z - r*x^2*z^2 + 6*r*x*y^3 - 16*r*x*y^2*z + 10*r*x*y*z^2 + 2*r*x*z^3 + 2*r*y^4
    + 6*r*y^3*z + r*y^2*z^2 + 2*r*y*z^3) + t^4*(-3*p*x^4 - 10*p*x^3*y - 2*p*x^3*z -
    12*p*x^2*y^2 - 2*p*x^2*y*z - 7*p*x^2*z^2 - 2*p*x*y^3 - 10*p*x*y^2*z + 2*p*x*y*z^2 +
    3*p*y^4 + 2*p*y^3*z + 9*p*y^2*z^2 + 30*p*y*z^3 + 2*p*z^4 - 3*q*x^4 + 6*q*x^3*z +
    7*q*x^2*y^2 + 4*q*x^2*y*z - 21*q*x^2*z^2 + 30*q*x*y^3 + 8*q*x*y^2*z - 10*q*x*y*z^2 -
    8*q*x*z^3 - q*y^4 - 5*q*y^2*z^2 - 7*q*z^4 + 17*r*x^4 + 4*r*x^3*y + 8*r*x^3*z +
    22*r*x^2*y*z - 6*r*x*y^3 - 56*r*x*y^2*z + 6*r*x*y*z^2 + 2*r*x*z^3 - 2*r*y^4 - 6*r*y^3*z
    + 5*r*y^2*z^2 + 8*r*y*z^3 - 2*r*z^4) + t^3*(p*x^4 - 2*p*x^3*y - 20*p*x^3*z - 5*p*x^2*y^2
    + 22*p*x^2*y*z + 2*p*x^2*z^2 - 6*p*x*y^3 + 8*p*x*y^2*z + 10*p*x*y*z^2 + 8*p*x*z^3 -
    6*p*y^4 - 8*p*y^3*z + 13*p*y^2*z^2 - 18*p*y*z^3 + p*z^4 - 2*q*x^4 - 8*q*x^3*y -
    12*q*x^3*z - 6*q*x^2*y^2 + 32*q*x^2*y*z - 18*q*x*y^3 + 10*q*x*y^2*z + 8*q*x*y*z^2 -
    6*q*x*z^3 + 4*q*y^3*z + 2*q*y^2*z^2 + 2*q*y*z^3 - 6*q*z^4 - 11*r*x^4 + 4*r*x^3*y -
    8*r*x^3*z + 12*r*x^2*y^2 + 12*r*x^2*y*z + 5*r*x^2*z^2 - 18*r*x*y^3 + 58*r*x*y^2*z -
    8*r*x*y*z^2 - 8*r*x*z^3 - 3*r*y^4 - 8*r*y^3*z - 15*r*y^2*z^2 - 10*r*y*z^3 - 2*r*z^4) +
    t^2*(p*x^4 + 4*p*x^3*y + 14*p*x^3*z + 26*p*x^2*y^2 - 18*p*x^2*y*z + 7*p*x^2*z^2 -
    2*p*x*y^3 + 10*p*x*y^2*z + 32*p*x*y*z^2 - 8*p*x*z^3 - 8*p*y^4 + 4*p*y^3*z - 15*p*y^2*z^2
    - 46*p*y*z^3 - p*z^4 + 4*q*x^4 + 8*q*x^3*y - 12*q*x^3*z - 2*q*x^2*y^2 - 20*q*x^2*y*z +
    30*q*x^2*z^2 - 46*q*x*y^3 + 4*q*x*y*z^2 + 10*q*x*z^3 + q*y^4 + 13*q*y^2*z^2 + 10*q*z^4 -
    25*r*x^4 - 8*r*x^3*y - 4*r*x^3*z - 2*r*x^2*y^2 - 20*r*x^2*y*z - 7*r*x^2*z^2 + 14*r*x*y^3
    + 74*r*x*y^2*z - 2*r*x*y*z^2 - r*y^4 + 2*r*y^3*z - 2*r*y^2*z^2 - 22*r*y*z^3 + 3*r*z^4) +
    t*(-2*p*x^3*y + 28*p*x^3*z - 3*p*x^2*y^2 - 2*p*x^2*y*z - 9*p*x^2*z^2 + 10*p*x*y^3 -
    12*p*x*y^2*z - 32*p*x*y*z^2 + 11*p*y^4 + 6*p*y^3*z - 7*p*y^2*z^2 + 12*p*y*z^3 + 2*q*x^4
    + 4*q*x^3*y + 22*q*x^3*z + 8*q*x^2*y^2 - 46*q*x^2*y*z + 4*q*x^2*z^2 + 14*q*x*y^3 -
    4*q*x*y^2*z - 2*q*x*y*z^2 - 2*q*x*z^3 + q*y^4 - 2*q*y^3*z - 10*q*y^2*z^2 + 11*q*z^4 +
    8*r*x^4 - 2*r*x^3*y + 6*r*x^3*z - 17*r*x^2*y^2 - 8*r*x^2*y*z - 11*r*x^2*z^2 + 20*r*x*y^3
    - 36*r*x*y^2*z - 2*r*x*y*z^2 + 6*r*x*z^3 + 2*r*y^4 + 9*r*y^2*z^2 + 24*r*y*z^3 + r*z^4))*ht

private theorem adj_scale (a x y z p q r : k) :
    adj x y z (a*p) (a*q) (a*r) = a*adj x y z p q r := by unfold adj; ring

private theorem ag_row (t : k) (ht : t^3+t^2-2*t-1 = 0) (x y z : k) :
    ag (row t x y z) (row t z x y) (row t y z x) =
      d t^8 * row t (ag x y z) (ag y z x) (ag z x y) := by
  unfold ag
  rw [grad_row t ht x y z,grad_row t ht z x y,grad_row t ht y z x,
      adj_scale,adj_row t ht,←mul_assoc,←pow_add]

theorem phi14_row (t : k) (ht : t^3+t^2-2*t-1 = 0) (x y z : k) :
    phi14 (row t x y z) (row t z x y) (row t y z x) = d t^14 * phi14 x y z := by
  rw [border,border x y z,grad_row t ht x y z,grad_row t ht z x y,grad_row t ht y z x,
    ag_row t ht x y z,ag_row t ht z x y,ag_row t ht y z x,scale,dot_row t ht]
  ring

variable [CharZero k]

theorem phi6_row (t : k) (ht : t^3+t^2-2*t-1 = 0) (x y z : k) :
    phi6 (row t x y z) (row t z x y) (row t y z x) = d t^6 * phi6 x y z := by
  apply mul_left_cancel₀ (show (6:k) ≠ 0 by norm_num)
  rw [euler,mul_left_comm (6:k),euler x y z,
    grad_row t ht x y z,grad_row t ht z x y,grad_row t ht y z x]
  have hs (a X Y Z P Q R : k) : dot X Y Z (a*P) (a*Q) (a*R) = a*dot X Y Z P Q R := by
    unfold dot
    ring
  rw [hs,dot_row t ht,←mul_assoc,←pow_add]

theorem d_ne (t : k) (ht : t^3+t^2-2*t-1 = 0) : d t ≠ 0 := by
  intro he
  unfold d at he
  have hz : (7:k) = 0 := by linear_combination (6+t-2*t^2)*he-(2*t-5)*ht
  norm_num at hz

omit [CharZero k] in
theorem no_zero (x y z : k) (hf : klein x y z = 0) (hh : phi6 x y z ≠ 0) :
    x*y*z ≠ 0 := by
  intro hz
  apply hh
  unfold klein at hf
  unfold phi6
  rcases mul_eq_zero.mp hz with h | h
  · rcases mul_eq_zero.mp h with h | h
    · subst x
      simp at hf
      rcases hf with h | h <;> simp [h]
    · subst y
      simp at hf
      rcases hf with h | h <;> simp [h]
  · subst z
    simp at hf
    rcases hf with h | h <;> simp [h]

def IsParam (j s : k) : Prop := (s^2+13*s+49)*(s^2+5*s+1)^3 = j*s

omit [CharZero k] in
theorem param_of_point (x y z j s : k) (hf : klein x y z = 0) (hh : phi6 x y z ≠ 0)
    (hj : phi14 x y z ^ 3 = j * phi6 x y z ^ 7)
    (hs : s * phi6 x y z = 49 * (x*y*z)^2) : IsParam j s := by
  have hc := covariant_identity x y z hf (no_zero _ _ _ hf hh)
  let h := phi6 x y z
  let b := (x*y*z)^2
  change s*h = 49*b at hs
  have e1 : (s^2+13*s+49)*h^2 = 49*(h^2+13*h*b+49*b^2) := by
    linear_combination (s*h+49*b+13*h)*hs
  have e2 : (s^2+5*s+1)*h^2 = h^2+245*h*b+2401*b^2 := by
    linear_combination (s*h+49*b+5*h)*hs
  unfold IsParam
  apply mul_right_cancel₀ (show h^8 ≠ 0 from pow_ne_zero 8 hh)
  calc
    _ = ((s^2+13*s+49)*h^2)*((s^2+5*s+1)*h^2)^3 := by ring
    _ = 49 * (phi14 x y z ^ 3 * b) := by rw [e1,e2,hc,mul_assoc]
    _ = j*s*h^8 := by
      rw [hj]
      change 49 * (j*h^7*b) = _
      linear_combination -j*h^7*hs

theorem companion (t : k) (ht : t^3+t^2-2*t-1 = 0) (x y z j : k)
    (hf : klein x y z = 0) (hh : phi6 x y z ≠ 0)
    (hj : phi14 x y z ^ 3 = j * phi6 x y z ^ 7) :
    IsParam j ((cubic x y z)^2 / phi6 x y z) := by
  refine param_of_point (row t x y z) (row t z x y) (row t y z x) _ _
    ?_ ?_ ?_ ?_
  · rw [klein_row t ht,hf,mul_zero]
  · rw [phi6_row t ht]
    exact mul_ne_zero (pow_ne_zero _ (d_ne t ht)) hh
  · rw [phi14_row t ht,phi6_row t ht,mul_pow,hj]
    ring
  · rw [phi6_row t ht,mul_left_comm,div_mul_cancel₀ _ hh]
    rw [show (49:k) = 7^2 by norm_num,←mul_pow,triple t ht,mul_pow,←pow_mul]

omit [CharZero k] in
set_option maxHeartbeats 1500000 in
theorem diagonal (t : k) (ht : t^7=1) (x y z : k) :
    klein (t*x) (t^4*y) (t^2*z) = klein x y z ∧
    phi6 (t*x) (t^4*y) (t^2*z) = phi6 x y z ∧
    phi14 (t*x) (t^4*y) (t^2*z) = phi14 x y z := by
  refine ⟨?_,?_,?_⟩
  · unfold klein
    linear_combination (t^7*y^3*z + x^3*y + x*z^3 + y^3*z)*ht
  · unfold phi6
    linear_combination (t^14*x*y^5 + t^7*(-5*x^2*y^2*z^2 + x*y^5 + y*z^5) + x^5*z - 5*x^2*y^2*z^2 + x*y^5 +
      y*z^5)*ht
  · unfold phi14
    linear_combination (t^49*y^14 + t^42*(-34*x*y^11*z^2 + y^14) + t^35*(-250*x^4*y^9*z + 375*x^2*y^8*z^4 -
      34*x*y^11*z^2 + y^14 + 18*y^7*z^7) + t^28*(18*x^7*y^7 - 126*x^5*y^6*z^3 - 250*x^4*y^9*z
      - 126*x^3*y^5*z^6 + 375*x^2*y^8*z^4 - 34*x*y^11*z^2 - 250*x*y^4*z^9 + y^14 + 18*y^7*z^7)
      + t^21*(375*x^8*y^4*z^2 + 18*x^7*y^7 - 126*x^6*y^3*z^5 - 126*x^5*y^6*z^3 - 250*x^4*y^9*z
      + 375*x^4*y^2*z^8 - 126*x^3*y^5*z^6 + 375*x^2*y^8*z^4 - 34*x^2*y*z^11 - 34*x*y^11*z^2 -
      250*x*y^4*z^9 + y^14 + 18*y^7*z^7 + z^14) + t^14*(-34*x^11*y^2*z - 250*x^9*y*z^4 +
      375*x^8*y^4*z^2 + 18*x^7*y^7 + 18*x^7*z^7 - 126*x^6*y^3*z^5 - 126*x^5*y^6*z^3 -
      250*x^4*y^9*z + 375*x^4*y^2*z^8 - 126*x^3*y^5*z^6 + 375*x^2*y^8*z^4 - 34*x^2*y*z^11 -
      34*x*y^11*z^2 - 250*x*y^4*z^9 + y^14 + 18*y^7*z^7 + z^14) + t^7*(x^14 - 34*x^11*y^2*z -
      250*x^9*y*z^4 + 375*x^8*y^4*z^2 + 18*x^7*y^7 + 18*x^7*z^7 - 126*x^6*y^3*z^5 -
      126*x^5*y^6*z^3 - 250*x^4*y^9*z + 375*x^4*y^2*z^8 - 126*x^3*y^5*z^6 + 375*x^2*y^8*z^4 -
      34*x^2*y*z^11 - 34*x*y^11*z^2 - 250*x*y^4*z^9 + y^14 + 18*y^7*z^7 + z^14) + x^14 -
      34*x^11*y^2*z - 250*x^9*y*z^4 + 375*x^8*y^4*z^2 + 18*x^7*y^7 + 18*x^7*z^7 -
      126*x^6*y^3*z^5 - 126*x^5*y^6*z^3 - 250*x^4*y^9*z + 375*x^4*y^2*z^8 - 126*x^3*y^5*z^6 +
      375*x^2*y^8*z^4 - 34*x^2*y*z^11 - 34*x*y^11*z^2 - 250*x*y^4*z^9 + y^14 + 18*y^7*z^7 +
      z^14)*ht

theorem companions [IsAlgClosed k] (x y z j : k) (hf : klein x y z = 0)
    (hh : phi6 x y z ≠ 0) (hj : phi14 x y z ^ 3 = j * phi6 x y z ^ 7)
    (s : k) (hs : s^7 = 1) :
    IsParam j ((cubic (s*x) (s^4*y) (s^2*z))^2 / phi6 x y z) := by
  let P : k[X] := X^3+X^2-2*X-1
  have hp : P.natDegree = 3 := by unfold P; compute_degree!
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_root P (degree_ne_of_natDegree_ne (by rw [hp]; decide))
  simp only [IsRoot,P,eval_sub,eval_pow,eval_add,eval_mul,eval_X,eval_ofNat,eval_one] at ht
  obtain ⟨h1,h2,h3⟩ := diagonal s hs x y z
  rw [←h2]
  exact companion t ht _ _ _ _ (h1.trans hf) (by rwa [h2]) (by rwa [h3,h2])

end FctCubeSeven.Octic.Flex

end

section

/- Source: the degree eight cover of the Klein quartic in
Poonen, Schaefer and Stoll. The involution exchanging the
coordinate triangle and its first companion also sends label
one to label five in the additive indexing modulo seven. -/

namespace FctCubeSeven.Octic.Flex

variable {k : Type} [Field k]

def label (s x y z : k) := cubic (s*x) (s^4*y) (s^2*z)

theorem label_one (x y z : k) : label 1 x y z = cubic x y z := by
  simp [label]

theorem label_mul (s l x y z : k) : label s (l*x) (l^4*y) (l^2*z) = label (s*l) x y z := by
  simp only [label,mul_pow,mul_assoc]

theorem label_scale (s a x y z : k) : label s (a*x) (a*y) (a*z) = a^3*label s x y z := by
  unfold label cubic
  ring

theorem label_cycle (s x y z : k) (hs : s^7=1) : label s y z x = label (s^2) x y z := by
  have h₈ : (s^2)^4 = s := by rw [←pow_mul,show 2*4=7+1 by rfl,pow_succ,hs,one_mul]
  have h₄ : (s^2)^2 = s^4 := by ring
  unfold label
  rw [h₈,h₄]
  unfold cubic
  ring

private def blend (a b c e f g x y z : k) :=
  a*(2*y*z^2)+b*(2*x*y^2)+c*(y^2*z-x^3)+e*(2*z*x^2)+f*(z^2*x-y^3)+g*(x^2*y-z^3)+x*y*z

private theorem blend_eq (s x y z : k) (hs : s^7=1) :
    label s x y z = blend s (s^2) (s^3) (s^4) (s^5) (s^6) x y z := by
  unfold label cubic blend
  linear_combination (-s^5*y^3+s^3*y^2*z+2*(s^2*x*y^2+s*y*z^2)+x*y*z)*hs

private theorem blend_five (s x y z : k) (hs : s^7=1) :
    label (s^5) x y z = blend (s^5) (s^3) s (s^6) (s^4) (s^2) x y z := by
  have h : ∀ n m : ℕ, s^(7*n+m) = s^m := fun n m => by
    rw [pow_add,pow_mul,hs,one_pow,one_mul]
  rw [blend_eq _ _ _ _ (by rw [← pow_mul,Nat.mul_comm,pow_mul,hs,one_pow])]
  simp only [←pow_mul]
  rw [show s^(5*2)=s^3 from h 1 3,show s^(5*3)=s by simpa only [pow_one] using h 2 1,
    show s^(5*4)=s^6 from h 2 6,show s^(5*5)=s^4 from h 3 4,show s^(5*6)=s^2 from h 4 2]

theorem row_parameter (s : k) (hs : s^7=1) (hn : s ≠ 1) :
    (s+s^6)^3+(s+s^6)^2-2*(s+s^6)-1=0 := by
  have h : s*s+s^6*s-s^2-1 = 0 := by linear_combination hs
  apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
  apply mul_left_cancel₀ (pow_ne_zero 3 (show s ≠ 0 by
    intro hz
    rw [hz,zero_pow (by decide : (7:ℕ) ≠ 0)] at hs
    exact zero_ne_one hs))
  generalize ht : s+s^6 = t
  have he : s*t-s^2-1 = 0 := by rw [← ht]; linear_combination h
  linear_combination hs + (s-1)*(s^4+s^3*t+s^3+s^2*t^2+s^2*t+s*t+s+1)*he

set_option maxHeartbeats 5200000 in
private theorem row_blend (s t x y z : k) (ht : t^3+t^2-2*t-1=0) :
    blend (t^2-1-t*s) ((t^2-1)*s-t) s (t-s) ((1-t^2)*(s+1)) (t*s-1)
      (row t x y z) (row t z x y) (row t y z x) =
    -(d t)^3*blend s (t*s-1) ((t^2-1)*s-t) ((1-t^2)*(s+1)) (t^2-1-t*s) (t-s) x y z := by
  unfold blend row d
  linear_combination (-6*s*x^3 + 8*s*x^2*y - 10*s*x^2*z + 4*s*x*y*z + 6*s*x*z^2 + 10*s*y^2*z - 8*s*y*z^2 - 4*s*z^3 +
    t^5*(s*x^3 + 3*s*x^2*z - s*y^3 - 3*s*y^2*z - 2*x^2*y + 3*x^2*z - x*z^2) + t^4*(-3*s*x^3 +
    s*x^2*y - 9*s*x^2*z + s*x*y^2 + 4*s*x*y*z - s*x*z^2 + 2*s*y^3 + 6*s*y^2*z - s*y*z^2 + x^3 -
    9*x^2*z + 3*x*y^2 + 4*x*y*z - 3*y^3 + 3*y^2*z + z^3) + t^3*(-2*s*x^3 - 3*s*x^2*y - 2*s*x^2*z
    + 2*s*x*y^2 - 8*s*x*y*z + s*x*z^2 + 3*s*y^3 + 5*s*y^2*z + 3*s*y*z^2 + s*z^3 + 4*x^2*y + x^2*z
    + 3*x*y^2 - 6*x*y*z + 2*x*z^2 + y^3 - 3*y^2*z - y*z^2 - z^3) + t^2*(9*s*x^3 - 4*s*x^2*y +
    19*s*x^2*z - 5*s*x*y^2 - 6*s*x*y*z - s*x*z^2 - 4*s*y^3 - 13*s*y^2*z + 4*s*y*z^2 + s*z^3 -
    4*x^2*y + 24*x^2*z - 9*x*y^2 - x*y*z - 8*x*z^2 + 7*y^3 - 6*y^2*z - 3*y*z^2) + t*(s*x^3 +
    8*s*x^2*y - s*x^2*z - 6*s*x*y^2 + 10*s*x*y*z + 3*s*x*z^2 - 4*s*y^3 + s*y^2*z - 8*s*y*z^2 -
    4*s*z^3 - 4*x^3 - 2*x^2*y - 2*x^2*z + x*y*z - x*z^2 - 2*y^3 + 6*y^2*z - y*z^2 + 5*z^3) -
    2*x^3 - 3*x^2*y - 15*x^2*z + 15*x*y^2 - 6*x*y*z + 9*x*z^2 - 6*y^3 + 3*y^2*z + 3*y*z^2 + 2*z^3)*ht

theorem row_switch (s t x y z : k) (hs : s^7=1)
    (ht : t^3+t^2-2*t-1=0) (hst : t=s+s^6) :
    label (s^5) (row t x y z) (row t z x y) (row t y z x) =
    -(d t)^3*label s x y z := by
  have e₂ : s^2 = t*s-1 := by rw [hst]; linear_combination -hs
  have e₃ : s^3 = (t^2-1)*s-t := by linear_combination (s+t)*e₂
  have e₄ : s^4 = (1-t^2)*(s+1) := by
    linear_combination s*e₃+(t^2-1)*e₂+s*ht
  have e₅ : s^5 = t^2-1-t*s := by
    linear_combination s*e₄+(1-t^2)*e₂-s*ht
  have e₆ : s^6 = t-s := by linear_combination -hst
  rw [blend_five s _ _ _ hs,blend_eq s _ _ _ hs,e₂,e₃,e₄,e₅,e₆]
  exact row_blend s t x y z ht

end FctCubeSeven.Octic.Flex

end

section

/- Source: direct geometry of the degree eight cover in
Poonen, Schaefer and Stoll, sections 4 and 7. At fixed parameter,
the seven diagonal scalings and the three cyclic permutations
generate all geometric lifts without assuming any Galois theorem. -/

namespace FctCubeSeven.Octic

variable {k : Type} [Field k]

private def numerator (a b c : k) := a^2*c+b^2*a+c^2*b-5*(a*b*c)

private theorem numerator_eq (x y z : k) :
    numerator (x^3*y) (y^3*z) (z^3*x) = phi6 x y z * (x*y*z)^2 := by
  unfold numerator phi6
  ring

private theorem cross_product (a b c d e f : k)
    (h : a+b+c=0) (h' : d+e+f=0)
    (he : numerator a b c * (d*e*f) = numerator d e f * (a*b*c)) :
    a*e=d*b ∨ b*e=d*c ∨ c*e=d*a := by
  have hd : (a*e-d*b)*(b*e-d*c)*(c*e-d*a) = 0 := by
    rw [show c = -(a+b) by linear_combination h,
      show f = -(d+e) by linear_combination h'] at he
    rw [show c = -(a+b) by linear_combination h]
    unfold numerator at he
    linear_combination -he
  simpa only [mul_eq_zero,sub_eq_zero,or_assoc] using hd

private theorem factors_match (x y z u v w : k)
    (hf : klein x y z = 0) (hg : klein u v w = 0)
    (ht : phi6 x y z * (u*v*w)^2 = phi6 u v w * (x*y*z)^2) :
    (x^3*y)*(v^3*w) = (u^3*v)*(y^3*z) ∨
    (y^3*z)*(v^3*w) = (u^3*v)*(z^3*x) ∨
    (z^3*x)*(v^3*w) = (u^3*v)*(x^3*y) := by
  apply cross_product _ _ _ _ _ _ hf hg
  rw [numerator_eq,numerator_eq]
  linear_combination ((x*y*z)^2*(u*v*w)^2)*ht

private theorem multipliers (x y z a b c : k)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hf : klein x y z = 0) (hg : klein (a*x) (b*y) (c*z) = 0)
    (h : (x^3*y)*((b*y)^3*(c*z)) = ((a*x)^3*(b*y))*(y^3*z)) :
    a^3=b^2*c ∧ c^3=a^2*b := by
  unfold klein at hf hg
  have h₁ : a^3=b^2*c := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hb (pow_ne_zero 3 hx))
      (mul_ne_zero (pow_ne_zero 4 hy) hz))
    linear_combination -h
  refine ⟨h₁,?_⟩
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero ha hx) (pow_ne_zero 3 hz))
  linear_combination hg - a^3*b*hf + b*y^3*z*h₁

/-- A projective rescaling composed with a diagonal symmetry. -/
def DiagonalOrbit (x y z u v w : k) : Prop :=
  ∃ l d : k, l^7=1 ∧ d ≠ 0 ∧ u=d*(l*x) ∧ v=d*(l^4*y) ∧ w=d*(l^2*z)

private theorem diagonal_lift (x y z u v w : k)
    (hn : x*y*z ≠ 0) (hn' : u*v*w ≠ 0)
    (hf : klein x y z = 0) (hg : klein u v w = 0)
    (h : (x^3*y)*(v^3*w) = (u^3*v)*(y^3*z)) : DiagonalOrbit x y z u v w := by
  simp only [mul_ne_zero_iff] at hn hn'
  obtain ⟨⟨hx,hy⟩,hz⟩ := hn
  obtain ⟨⟨hu,hv⟩,hw⟩ := hn'
  let a := u/x
  let b := v/y
  let c := w/z
  have ha := div_ne_zero hu hx
  have hb := div_ne_zero hv hy
  have hc := div_ne_zero hw hz
  have hu' : u=a*x := (div_mul_cancel₀ _ hx).symm
  have hv' : v=b*y := (div_mul_cancel₀ _ hy).symm
  have hw' : w=c*z := (div_mul_cancel₀ _ hz).symm
  rw [hu',hv',hw'] at hg h
  obtain ⟨h₁,h₂⟩ := multipliers x y z a b c hx hy hz ha hb hf hg h
  let l := c/a
  have hl : l ≠ 0 := div_ne_zero hc ha
  have hlc : c=l*a := (div_mul_cancel₀ _ ha).symm
  have hlb : b=l^3*a := by
    apply mul_left_cancel₀ (pow_ne_zero 2 ha)
    rw [hlc] at h₂
    linear_combination -h₂
  refine ⟨l,a/l,?_,div_ne_zero ha hl,?_,?_,?_⟩
  · apply mul_left_cancel₀ (pow_ne_zero 3 ha)
    rw [hlb,hlc] at h₁
    linear_combination -h₁
  · rw [hu']
    field_simp
  · rw [hv',hlb]
    field_simp
  · rw [hw',hlc]
    field_simp

theorem same_triangle_orbit (x y z u v w : k)
    (hn : x*y*z ≠ 0) (hn' : u*v*w ≠ 0)
    (hf : klein x y z = 0) (hg : klein u v w = 0)
    (ht : phi6 x y z * (u*v*w)^2 = phi6 u v w * (x*y*z)^2) :
    DiagonalOrbit x y z u v w ∨ DiagonalOrbit y z x u v w ∨ DiagonalOrbit z x y u v w := by
  rcases factors_match x y z u v w hf hg ht with h|h|h
  · exact Or.inl (diagonal_lift x y z u v w hn hn' hf hg h)
  · refine Or.inr (Or.inl (diagonal_lift y z x u v w ?_ hn' ?_ hg h))
    · rwa [show y*z*x=x*y*z by ring]
    · unfold klein at hf ⊢
      linear_combination hf
  · refine Or.inr (Or.inr (diagonal_lift z x y u v w ?_ hn' ?_ hg h))
    · rwa [show z*x*y=x*y*z by ring]
    · unfold klein at hf ⊢
      linear_combination hf

end FctCubeSeven.Octic

end

section

/- Source: geometric level seven descent of Poonen, Schaefer
and Stoll, sections 5 and 7. For an unramified fiber, one
coordinate triangle and two ordered companions rigidify a point.
This argument uses the actual rational covariant expressions. -/

namespace FctCubeSeven.Octic.Flex

variable {k : Type} [Field k]

def companionValue (s x y z : k) := (label s x y z)^2 / phi6 x y z

def triangleValue (x y z : k) := 49*(x*y*z)^2 / phi6 x y z

theorem value_mul (s l x y z : k) (hl : l^7=1) :
    companionValue s (l*x) (l^4*y) (l^2*z) = companionValue (s*l) x y z := by
  unfold companionValue
  rw [label_mul,(diagonal l hl x y z).2.1]

theorem value_cycle (s x y z : k) (hs : s^7=1) :
    companionValue s y z x = companionValue (s^2) x y z := by
  unfold companionValue
  rw [label_cycle s x y z hs]
  congr 1
  unfold phi6
  ring

theorem value_scale (s a x y z : k) (ha : a ≠ 0) :
    companionValue s (a*x) (a*y) (a*z) = companionValue s x y z := by
  have he : phi6 (a*x) (a*y) (a*z) = a^6*phi6 x y z := by unfold phi6; ring
  unfold companionValue
  rw [he,label_scale,mul_pow,←pow_mul]
  exact mul_div_mul_left _ _ (pow_ne_zero 6 ha)

private theorem powers (s : k) (hs : s^7=1) (n : ℕ) : (s^n)^7 = 1 := by
  rw [←pow_mul,Nat.mul_comm,pow_mul,hs,one_pow]

private theorem rigidity (x y z u v w : k)
    (hsep : ∀ a b : k, a^7=1 → b^7=1 →
      companionValue a x y z = companionValue b x y z → a=b)
    (h₁ : companionValue 1 u v w = companionValue 1 x y z)
    (a : k) (ha : a^7 = 1) (ha' : a ≠ 1)
    (h₂ : companionValue a u v w = companionValue a x y z)
    (h : DiagonalOrbit x y z u v w ∨ DiagonalOrbit y z x u v w ∨ DiagonalOrbit z x y u v w) :
    ∃ d : k, d ≠ 0 ∧ u=d*x ∧ v=d*y ∧ w=d*z := by
  have h₀ : a ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by decide : (7:ℕ) ≠ 0)] at ha
    exact zero_ne_one ha
  have hc : a^2 ≠ a := by
    intro he
    exact ha' (mul_left_cancel₀ h₀ (by rw [←pow_two,he,mul_one]))
  have hd : (a^2)^2 ≠ a := by
    intro he
    apply hc
    calc
      a^2 = ((a^2)^2)^2 := by rw [he]
      _ = a^8 := by ring
      _ = a := by rw [show (8:ℕ)=7+1 by rfl,pow_succ,ha,one_mul]
  rcases h with ⟨l,r,hl,hr,rfl,rfl,rfl⟩|⟨l,r,hl,hr,rfl,rfl,rfl⟩|⟨l,r,hl,hr,rfl,rfl,rfl⟩
  · rw [value_scale _ _ _ _ _ hr,value_mul _ _ _ _ _ hl,one_mul] at h₁
    have hl₁ := hsep _ _ hl (one_pow 7) h₁
    subst l
    exact ⟨r,hr,by simp,by simp,by simp⟩
  · rw [value_scale _ _ _ _ _ hr,value_mul _ _ _ _ _ hl,one_mul,value_cycle _ _ _ _ hl] at h₁
    have hl₁ := hsep _ _ (powers _ hl 2) (one_pow 7) h₁
    rw [value_scale _ _ _ _ _ hr,value_mul _ _ _ _ _ hl,
      value_cycle _ _ _ _ (by rw [mul_pow,ha,hl,one_mul]),mul_pow,hl₁,mul_one] at h₂
    exact (hc (hsep _ _ (powers _ ha 2) ha h₂)).elim
  · rw [value_scale _ _ _ _ _ hr,value_mul _ _ _ _ _ hl,one_mul,value_cycle _ _ _ _ hl,
      value_cycle _ _ _ _ (powers _ hl 2)] at h₁
    have hl₁ := hsep _ _ (powers _ (powers _ hl 2) 2) (one_pow 7) h₁
    have hp : (a*l)^7 = 1 := by rw [mul_pow,ha,hl,one_mul]
    rw [value_scale _ _ _ _ _ hr,value_mul _ _ _ _ _ hl,
      value_cycle _ _ _ _ hp,value_cycle _ _ _ _ (powers _ hp 2),mul_pow,mul_pow,hl₁,mul_one] at h₂
    exact (hd (hsep _ _ (powers _ (powers _ ha 2) 2) ha h₂)).elim

variable [CharZero k]

theorem rigid_point (x y z u v w : k)
    (hf : klein x y z = 0) (hg : klein u v w = 0)
    (hh : phi6 x y z ≠ 0) (hi : phi6 u v w ≠ 0)
    (hsep : ∀ a b : k, a^7=1 → b^7=1 →
      companionValue a x y z = companionValue b x y z → a=b)
    (ht : triangleValue u v w = triangleValue x y z)
    (h₁ : companionValue 1 u v w = companionValue 1 x y z)
    (a : k) (ha : a^7 = 1) (ha' : a ≠ 1)
    (h₂ : companionValue a u v w = companionValue a x y z) :
    ∃ d : k, d ≠ 0 ∧ u=d*x ∧ v=d*y ∧ w=d*z := by
  unfold triangleValue at ht
  rw [div_eq_div_iff hi hh] at ht
  apply rigidity _ _ _ _ _ _ hsep h₁ a ha ha' h₂
  apply same_triangle_orbit _ _ _ _ _ _ (no_zero x y z hf hh) (no_zero u v w hg hi) hf hg
  apply mul_left_cancel₀ (show (49:k) ≠ 0 by norm_num)
  linear_combination ht

end FctCubeSeven.Octic.Flex

end

section

/-!
Specialization of the pure septic at each seventh root of two modulo
631. The discriminant kills the index of the power order, and 94 times
that discriminant is one in the residue field. Thus the map on the
power order extends to every algebraic integer without an integral
basis computation.
-/
namespace FctCubeSeven.Septic631

open NumberField Polynomial

variable {K : Type} [Field K] [NumberField K]

set_option maxHeartbeats 1200000 in
noncomputable def septic_eval (θ : 𝓞 K) (hθ : θ^7 = 2) (P : PowerBasis ℚ K)
    (hP : P.gen = (θ : K)) (hd : P.dim = 7) (r : ZMod 631) (hr : r^7 = 2) :
    {f : 𝓞 K →+* ZMod 631 // f θ = r} := by
  have hint : IsIntegral ℤ P.gen := by
    rw [hP]
    exact θ.2
  let A := Algebra.adjoin ℤ ({P.gen} : Set K)
  let B : PowerBasis ℤ A := Algebra.adjoin.powerBasis' hint
  have hB : (B.gen : K) = P.gen := by
    dsimp only [B]
    rw [Algebra.adjoin.powerBasis'_gen]
  have hm : minpoly ℤ B.gen = X^7 - C 2 := by
    have hinj : Function.Injective (algebraMap A K) := Subtype.val_injective
    rw [← minpoly.algebraMap_eq hinj]
    change minpoly ℤ (B.gen : K) = X^7 - C 2
    rw [hB]
    apply Polynomial.map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
    rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint, septic_minpoly θ hθ P hP,
      Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, map_ofNat, map_ofNat, map_ofNat]
  have hroot : aeval r (minpoly ℤ B.gen) = 0 := by
    rw [hm, map_sub, map_pow, aeval_X, aeval_C, hr, map_ofNat, sub_self]
  let φ : A →ₐ[ℤ] ZMod 631 := B.lift r hroot
  have hφ : φ B.gen = r := B.lift_gen r hroot
  let M : A := 94 * (-52706752)
  have hM : φ M = 1 := by
    dsimp only [M]
    rw [map_mul, map_neg, map_ofNat, map_ofNat]
    decide +kernel
  have hmem (x : 𝓞 K) : (M : K) * (x : K) ∈ A := by
    have hh := Algebra.discr_mul_isIntegral_mem_adjoin ℚ hint (show IsIntegral ℤ (x : K) from x.2)
    rw [power_discr θ hθ P hP hd, Algebra.smul_def, map_neg, map_ofNat] at hh
    have hm' : (M : K) = 94 * (-52706752) := by
      change algebraMap A K M = _
      dsimp only [M]
      rw [map_mul, map_neg, map_ofNat, map_ofNat]
    rw [hm', mul_assoc]
    exact A.mul_mem (show (94 : K) ∈ A by simpa only [Nat.cast_ofNat] using A.natCast_mem 94) hh
  let s : 𝓞 K → A := fun x => ⟨(M : K) * (x : K), hmem x⟩
  have hs (x : 𝓞 K) : (s x : K) = (M : K) * (x : K) := rfl
  have hs0 : s 0 = 0 := by
    apply Subtype.ext
    rw [hs]
    simp
  have hs1 : s 1 = M := by
    apply Subtype.ext
    rw [hs]
    simp
  have hsa (x y : 𝓞 K) : s (x+y) = s x + s y := by
    apply Subtype.ext
    change (s (x+y) : K) = (s x : K) + (s y : K)
    rw [hs, hs, hs]
    change (M : K) * ((x : K) + (y : K)) = _
    rw [mul_add]
  have hsm (x y : 𝓞 K) : M * s (x*y) = s x * s y := by
    apply Subtype.ext
    change (M : K) * (s (x*y) : K) = (s x : K) * (s y : K)
    rw [hs, hs, hs]
    change (M : K) * ((M : K) * ((x : K) * (y : K))) = _
    ring
  have hst : s θ = M * B.gen := by
    apply Subtype.ext
    change (s θ : K) = (M : K) * (B.gen : K)
    rw [hs, hB, hP]
  let f : 𝓞 K →+* ZMod 631 :=
    { toFun := fun x => φ (s x)
      map_zero' := by rw [hs0, map_zero]
      map_one' := by rw [hs1,hM]
      map_add' := fun x y => by rw [hsa,map_add]
      map_mul' := fun x y => by
        have h := congrArg φ (hsm x y)
        rwa [map_mul,hM,one_mul,map_mul] at h }
  refine ⟨f, ?_⟩
  change φ (s θ) = r
  rw [hst, map_mul, hM, one_mul, hφ]

end FctCubeSeven.Septic631

end

section

/-!
The three natural orientations of the signature (2, 3, 7).
The four large rows below are taken from Poonen, Schaefer and Stoll,
Twists of X(7) and primitive solutions to x² + y³ = z⁷, Theorem 1.1.
Their completeness is a separate mathematical obligation.
-/
namespace FctCubeSeven

def Input (x y z : ℕ) : Prop :=
  1 < x ∧ 1 < y ∧ 1 < z ∧ Nat.Coprime x y ∧ Nat.Coprime x z ∧ Nat.Coprime y z ∧
    (x^2 + y^3 = z^7 ∨ x^2 + z^7 = y^3 ∨ y^3 + z^7 = x^2)

def Signed (x y z : ℤ) : Prop :=
  1 < x.natAbs ∧ 1 < y.natAbs ∧ 1 < z.natAbs ∧
  Nat.Coprime x.natAbs y.natAbs ∧ Nat.Coprime x.natAbs z.natAbs ∧
  Nat.Coprime y.natAbs z.natAbs ∧ x^2 + y^3 = z^7

def Goal : Prop :=
  ∀ x y z : ℕ, 1 < x → 1 < y → 1 < z → Nat.Coprime x y → Nat.Coprime x z →
    Nat.Coprime y z → (x^2 + y^3 = z^7 ∨ x^2 + z^7 = y^3 ∨ y^3 + z^7 = x^2) →
    max (x^2) (max (y^3) (z^7)) ≤ 902576261010649

theorem signed_lift {x y z : ℕ} (h : Input x y z) :
    ∃ a b : ℤ, a.natAbs = y ∧ b.natAbs = z ∧ Signed x a b := by
  obtain ⟨hx, hy, hz, hxy, hxz, hyz, he⟩ := h
  have lift (a b : ℤ) (ha : a.natAbs = y) (hb : b.natAbs = z)
      (e : (x : ℤ)^2 + a^3 = b^7) : Signed x a b := by
    unfold Signed
    rw [Int.natAbs_natCast, ha, hb]
    exact ⟨hx, hy, hz, hxy, hxz, hyz, e⟩
  rcases he with h | h | h
  · refine ⟨y, z, rfl, rfl, lift _ _ rfl rfl ?_⟩
    exact_mod_cast h
  · have hi : (x : ℤ)^2 + (z : ℤ)^7 = (y : ℤ)^3 := by exact_mod_cast h
    refine ⟨-(y : ℤ), -(z : ℤ), by simp, by simp, lift _ _ (by simp) (by simp) ?_⟩
    linarith only [hi]
  · have hi : (y : ℤ)^3 + (z : ℤ)^7 = (x : ℤ)^2 := by exact_mod_cast h
    refine ⟨-(y : ℤ), z, by simp, rfl, lift _ _ (by simp) rfl ?_⟩
    linarith only [hi]

theorem of_signed_bound
    (h : ∀ x y z : ℤ, Signed x y z →
      max (x.natAbs^2) (max (y.natAbs^3) (z.natAbs^7)) ≤ 443689062789184) : Goal := by
  intro x y z hx hy hz hxy hxz hyz he
  obtain ⟨a,b,ha,hb,hs⟩ := signed_lift
    (x := x) (y := y) (z := z) ⟨hx,hy,hz,hxy,hxz,hyz,he⟩
  have hbound := h _ _ _ hs
  rw [Int.natAbs_natCast, ha, hb] at hbound
  exact hbound.trans (by decide)

def Rows (x y z : ℤ) : Prop :=
  (x.natAbs = 71 ∧ y = -17 ∧ z = 2) ∨
  (x.natAbs = 2213459 ∧ y = 1414 ∧ z = 65) ∨
  (x.natAbs = 15312283 ∧ y = 9262 ∧ z = 113) ∨
  (x.natAbs = 21063928 ∧ y = -76271 ∧ z = 17)

theorem rows_bound {x y z : ℤ} (h : Rows x y z) :
    max (x.natAbs^2) (max (y.natAbs^3) (z.natAbs^7)) ≤ 443689062789184 := by
  rcases h with ⟨hx, rfl, rfl⟩ | ⟨hx, rfl, rfl⟩ | ⟨hx, rfl, rfl⟩ | ⟨hx, rfl, rfl⟩ <;>
    rw [hx] <;> decide +kernel

theorem of_classification (h : ∀ x y z : ℤ, Signed x y z → Rows x y z) : Goal :=
  of_signed_bound fun x y z hs => rows_bound (h x y z hs)

theorem four_examples :
    Input 71 17 2 ∧ Input 2213459 1414 65 ∧ Input 15312283 9262 113 ∧
    Input 21063928 76271 17 := by
  unfold Input
  decide +kernel

theorem sharp_attained :
    ∃ x y z : ℕ, Input x y z ∧ max (x^2) (max (y^3) (z^7)) = 443689062789184 := by
  exact ⟨21063928, 76271, 17, four_examples.2.2.2, by decide +kernel⟩

end FctCubeSeven

end
