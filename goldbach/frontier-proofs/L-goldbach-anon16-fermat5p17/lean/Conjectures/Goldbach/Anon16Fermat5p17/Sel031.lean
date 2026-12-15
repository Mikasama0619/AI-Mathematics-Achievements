import Conjectures.Goldbach.Anon16Fermat5p17.Sel011
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/- Source: adapted for 5p17 from Anon16Fermat5p13.A031 at f3ac09af5d4b. -/
/- Adapted from Anon16Fermat5p11.Part031 by bangbangcow. -/
namespace Fermat517.NormCert

variable {R S : Type*} [CommRing R] [CommRing S]

def valAt (x : R) : List ℤ → R
  | [] => 0
  | a::u => (a:R) + x * valAt x u

theorem valAt_map (h : R →+* S) (x : R) (u : List ℤ) :
    h (valAt x u) = valAt (h x) u := by
  induction u with
  | nil => simp [valAt]
  | cons a u ih => simp only [valAt, map_add, map_mul, map_intCast, ih]

theorem valAt_int (x : ℤ) (u : List ℤ) : valAt x u = atInt u x := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [valAt, atInt, ih]

theorem valAt_plus (x : R) (u v : List ℤ) :
    valAt x (plus u v) = valAt x u + valAt x v := by
  induction u generalizing v with
  | nil => simp [plus,valAt]
  | cons a u ih =>
    cases v with
    | nil => simp [plus,valAt]
    | cons b v =>
      rw [plus, valAt, valAt, valAt, ih, Int.cast_add]
      ring

theorem valAt_scale (x : R) (c : ℤ) (u : List ℤ) :
    valAt x (u.map (c * ·)) = (c:R) * valAt x u := by
  induction u with
  | nil => simp [valAt]
  | cons a u ih =>
    rw [List.map_cons, valAt, valAt, ih, Int.cast_mul]
    ring

theorem valAt_times (x : R) (u v : List ℤ) :
    valAt x (times u v) = valAt x u * valAt x v := by
  induction u with
  | nil => simp [times,valAt]
  | cons a u ih =>
    rw [times, valAt_plus, valAt_scale, valAt, valAt, ih, Int.cast_zero]
    ring

theorem valAt_append (x : R) (u v : List ℤ) :
    valAt x (u ++ v) = valAt x u + x ^ u.length * valAt x v := by
  induction u with
  | nil => simp [valAt]
  | cons a u ih =>
    rw [List.cons_append, valAt, ih, valAt, List.length_cons, pow_succ]
    ring

theorem valAt_reduce {x : R} (hx : x^17 = 2) (v : List ℤ) :
    valAt x (reduceOnce v) = valAt x v := by
  rw [reduceOnce,valAt_plus,valAt_scale]
  have h := valAt_append x (v.take 17) (v.drop 17)
  rw [List.take_append_drop] at h
  by_cases hc : 17 ≤ v.length
  · rw [List.length_take_of_le hc,hx] at h
    simpa using h.symm
  · rw [List.drop_eq_nil_of_le (by omega),valAt,mul_zero,add_zero] at h ⊢
    exact h.symm

theorem one_factor {x : R} [IsDomain R] (hx : x^17 = 2) {ts : List (ℕ × List ℤ)}
    (hz : valAt x (allProd ts) = 0) : ∃ u ∈ ts, valAt x u.2 = 0 := by
  induction ts with
  | nil => simp [valAt,allProd] at hz
  | cons u ts ih =>
    rw [allProd,valAt_reduce hx,valAt_times] at hz
    rcases mul_eq_zero.mp hz with h|h
    · exact ⟨u,List.mem_cons_self,h⟩
    · obtain ⟨v,hv,hh⟩ := ih h
      exact ⟨v,List.mem_cons_of_mem _ hv,hh⟩

variable {F : Type*} [Field F] [Fintype F] {p : ℕ} [CharP F p]

omit [Fintype F] in
theorem vanishing_coeffs (x : F) {a : List ℤ}
    (h : a.all (fun c => c % (p : ℤ) == 0) = true) : valAt x a = 0 := by
  induction a with
  | nil => rfl
  | cons c v ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    have hc := (CharP.intCast_eq_zero_iff F p c).mpr (Int.dvd_of_emod_eq_zero h.1)
    simp only [valAt,ih h.2, hc, mul_zero, add_zero]

omit [Fintype F] in
theorem vanishing_at {x : F} {u : List ℤ} {a : ℤ} (hx : x = (a : F))
    (hz : atInt u a % (p : ℤ) = 0) : valAt x u = 0 := by
  have hm := valAt_map (Int.castRingHom F) a u
  rw [valAt_int] at hm
  rw [hx,←show ((atInt u a : ℤ):F) = valAt (a:F) u from hm]
  exact (CharP.intCast_eq_zero_iff F p _).mpr (Int.dvd_of_emod_eq_zero hz)

theorem covered_root {x : F} (hx : x ^ 17 = 2) {us : List (ℕ × List ℤ)}
    (hc : rootCheck p (Fintype.card F) us = true) :
    ∃ u ∈ us, u.1 ≤ Fintype.card F ∧ valAt x u.2 = 0 := by
  let q := Fintype.card F
  let ts := us.filter (fun u => decide (u.1 ≤ q))
  suffices hs : ∃ u ∈ ts, valAt x u.2 = 0 by
    obtain ⟨u,hu,hz⟩ := hs
    have hh := List.mem_filter.mp hu
    exact ⟨u,hh.1,of_decide_eq_true hh.2,hz⟩
  unfold rootCheck at hc
  dsimp only at hc
  have hp := CharP.char_is_prime F p
  by_cases h2 : p = 2
  · simp only [h2,beq_self_eq_true,ite_true,List.any_eq_true,beq_iff_eq] at hc
    obtain ⟨u,hu,hv⟩ := hc
    have hh : x^17 = 0 := by rw [hx]; simpa [h2] using CharP.cast_eq_zero F p
    have hx0 : x = 0 := eq_zero_of_pow_eq_zero hh
    exact ⟨u,hu,vanishing_at (p:=p) (a:=0) (by simp [hx0]) (by simpa [h2] using hv)⟩
  have hn : x ≠ 0 := by
    intro hz
    have hzero : ((2:ℕ):F) = 0 := by simpa [hz] using hx.symm
    have hv := (CharP.cast_eq_zero_iff F p 2).mp hzero
    exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hv)
  have hpw : x^(q-1) = 1 := FiniteField.pow_card_sub_one_eq_one x hn
  simp only [beq_iff_eq, ite_eq_right h2] at hc
  by_cases hdiv : (q-1) % 17 = 0
  · rw [ite_eq_left (show (Fintype.card F-1) % 17 = 0 from hdiv)] at hc
    have hcast : ((2^((q-1)/17):ℕ):F) = ((1:ℕ):F) := by
      rw [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,←hx,←pow_mul,
        Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hdiv),hpw]
    have hr := (CharP.cast_eq_iff_mod_eq F p).mp hcast
    rw [Nat.mod_eq_of_lt hp.one_lt] at hr
    have hv : (allProd ts).all (fun c => c % (p : ℤ) == 0) = true := by
      rw [Bool.or_eq_true] at hc
      rcases hc with hn1 | hgood
      · change (2 ^ ((q-1)/17) % p != 1) = true at hn1
        simp [hr] at hn1
      · exact hgood
    exact one_factor hx (vanishing_coeffs x hv)
  · rw [ite_eq_right (show ¬(Fintype.card F-1) % 17 = 0 from hdiv)] at hc
    simp only [Bool.and_eq_true,List.any_eq_true,beq_iff_eq] at hc
    let k := ((List.range 17).find? (fun i => (1+i*(q-1)) % 17 == 0)).getD 0
    let e := (1+k*(q-1))/17
    have he : 17*e = 1+k*(q-1) := hc.1
    have hr : x = (((2^e % p:ℕ):ℤ):F) := by
      rw [Int.cast_natCast]
      have hcast : ((2^e % p:ℕ):F) = ((2^e:ℕ):F) :=
        (CharP.cast_eq_iff_mod_eq F p).mpr (Nat.mod_mod _ _)
      rw [hcast,Nat.cast_pow,Nat.cast_ofNat,←hx,←pow_mul,he,pow_add,pow_one,
        mul_comm k,pow_mul,hpw,one_pow,mul_one]
    obtain ⟨u,hu,hv⟩ := hc.2
    exact ⟨u,hu,vanishing_at hr hv⟩

end Fermat517.NormCert
