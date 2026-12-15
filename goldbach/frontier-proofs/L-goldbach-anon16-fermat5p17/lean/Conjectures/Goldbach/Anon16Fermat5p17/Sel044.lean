import Conjectures.Goldbach.Anon16Fermat5p17.Sel043
import Conjectures.Goldbach.Anon16Fermat5p17.SelNRaw

/- Source: adapted from Conjectures.Goldbach.Anon16Fermat5p13.A044 and Stoll section 8. -/

namespace Fermat517.NormCert
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4000 in
theorem raw_spec (u : Nat × List Int) (h : rawCheck u = true) : validNormFast u = true := by
  simp only [rawCheck,Bool.and_eq_true] at h
  have r : List.range 17 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16] := rfl
  unfold validNormFast
  rw [r]
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true]
  exact ⟨⟨h.1,h.2.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1⟩,h.2.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2, h.2.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2, h.2.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2, h.2.1.1.1.1.1.1.1.1.1.1.1.1.1.2, h.2.1.1.1.1.1.1.1.1.1.1.1.1.2, h.2.1.1.1.1.1.1.1.1.1.1.1.2, h.2.1.1.1.1.1.1.1.1.1.1.2, h.2.1.1.1.1.1.1.1.1.1.2, h.2.1.1.1.1.1.1.1.1.2, h.2.1.1.1.1.1.1.1.2, h.2.1.1.1.1.1.1.2, h.2.1.1.1.1.1.2, h.2.1.1.1.1.2, h.2.1.1.1.2, h.2.1.1.2, h.2.1.2, h.2.2, trivial⟩
end Fermat517.NormCert

namespace Fermat517.NormCert

/- Kronecker substitution for traces in ℤ[X]/(X^17-2).
For the range used by the certificates each coefficient is much smaller
than half the radix. Reducing the packed power modulo the packed relation
then taking its low digit recovers the constant term exactly. -/

theorem weight_add (u v : List ℤ) : weight (plus u v) ≤ weight u + weight v := by
  induction u generalizing v with
  | nil => simp [plus,weight]
  | cons a u ih =>
    cases v with
    | nil => simp [plus,weight]
    | cons b v =>
      rw [plus,weight,weight,weight]
      have := ih v
      have := Int.natAbs_add_le a b
      omega

theorem weight_scale (a : ℤ) (u : List ℤ) :
    weight (u.map (a * ·)) = a.natAbs * weight u := by
  induction u with
  | nil => simp [weight]
  | cons b u ih => rw [List.map_cons,weight,weight,Int.natAbs_mul,ih,Nat.mul_add]

theorem weight_times (u v : List ℤ) : weight (times u v) ≤ weight u * weight v := by
  induction u with
  | nil => simp [times,weight]
  | cons a u ih =>
    rw [times,weight,Nat.add_mul]
    refine le_trans (weight_add _ _) ?_
    rw [weight_scale,weight,Int.natAbs_zero,Nat.zero_add]
    exact Nat.add_le_add_left ih _

theorem weight_append (u v : List ℤ) : weight (u ++ v) = weight u + weight v := by
  induction u with
  | nil => simp [weight]
  | cons a u ih => rw [List.cons_append,weight,weight,ih,Nat.add_assoc]

theorem weight_reduce (u : List ℤ) : weight (reduceOnce u) ≤ 2 * weight u := by
  unfold reduceOnce
  refine le_trans (weight_add _ _) ?_
  have h := weight_append (u.take 17) (u.drop 17)
  rw [List.take_append_drop] at h
  rw [weight_scale,show (2 : ℤ).natAbs = 2 by rfl]
  omega

theorem weight_reps {a : List ℤ} (ha : weight a ≤ 32768) (k : ℕ) :
    weight (reps a k) ≤ 65536 ^ k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [reps,pow_succ']
    refine le_trans (weight_reduce _) (le_trans (Nat.mul_le_mul_left _ (weight_times _ _)) ?_)
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul (by omega) ih

theorem atInt_bound (b : ℤ) (hb : 1 ≤ b.natAbs) (a : List ℤ) (n : ℕ)
    (h : a.length ≤ n+1) : (atInt a b).natAbs ≤ weight a * b.natAbs ^ n := by
  induction a generalizing n with
  | nil => simp [atInt,weight]
  | cons c u ih =>
    cases n with
    | zero =>
      have hu : u = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at h; omega)
      simp [hu,atInt,weight]
    | succ n =>
      change (c + b * atInt u b).natAbs ≤ _
      refine le_trans (Int.natAbs_add_le _ _) ?_
      rw [weight,Int.natAbs_mul,Nat.add_mul]
      refine Nat.add_le_add (Nat.le_mul_of_pos_right _ (Nat.pow_pos hb)) ?_
      refine le_trans (Nat.mul_le_mul_left _ (ih n (by simp only [List.length_cons] at h; omega))) ?_
      rw [pow_succ',Nat.mul_left_comm]

theorem centered_small {r b : ℤ} (h : 2 * (r.natAbs : ℤ) < b) : centered r b = r := by
  unfold centered
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem centered_congr {r s b : ℤ} (h : r ≡ s [ZMOD b]) :
    centered r b = centered s b := by
  unfold centered
  exact congrArg (· - b / 2) (show (r+b/2) % b=(s+b/2) % b from h.add_right _)

theorem centered_low (u : List ℤ) (hu : weight u ≤ 65536 ^ 17) :
    centered (atInt u Bpack) Bpack = u.headD 0 := by
  cases u with
  | nil => exact centered_small (by decide +kernel)
  | cons c u =>
    change centered (c+Bpack * atInt u Bpack) Bpack = c
    rw [centered_congr (r := c+Bpack * atInt u Bpack) (s := c) (by
      change (c+Bpack * atInt u Bpack) % Bpack = c % Bpack
      rw [Int.add_mul_emod_self_left])]
    rw [weight] at hu
    apply centered_small
    have : 2 * ((65536:ℤ)^17) < Bpack := by decide +kernel
    omega

theorem pack_power_aux (u : List ℤ) (k m : ℕ) (hm : Bpack ^ 17 - 2 = (m : ℤ)) :
    (atInt u Bpack)^k ≡ atInt (reps u k) Bpack [ZMOD Bpack^17-2] := by
  have hb : (Bpack : ZMod m)^17 = 2 := by
    have hz : ((Bpack^17-2 : ℤ) : ZMod m) = 0 := by rw [hm]; simp
    rw [Int.cast_sub,Int.cast_pow,Int.cast_ofNat] at hz
    exact sub_eq_zero.mp hz
  have hcast (v : List ℤ) : (atInt v Bpack : ZMod m) = valAt (Bpack : ZMod m) v := by
    rw [←valAt_int]
    exact valAt_map (Int.castRingHom (ZMod m)) Bpack v
  rw [hm,←ZMod.intCast_eq_intCast_iff, Int.cast_pow,hcast,hcast,reps_val hb]

theorem pack_power (u : List ℤ) (k : ℕ) :
    (atInt u Bpack)^k ≡ atInt (reps u k) Bpack [ZMOD Bpack^17-2] :=
  pack_power_aux u k ((2 ^ 280)^17 - 2) (by decide +kernel)

theorem centered_power (u : List ℤ) (hu : u.length ≤ 17) (hw : weight u ≤ 32768)
    (k : ℕ) (hk : k ≤ 17) :
    centered (centered (atInt u Bpack ^ k) (Bpack^17 - 2)) Bpack = (reps u k).headD 0 := by
  have h1 : weight (reps u k) ≤ 65536 ^ 17 :=
    le_trans (weight_reps hw k) (Nat.pow_le_pow_right (by decide +kernel) hk)
  have h2 : (atInt (reps u k) Bpack).natAbs ≤ (65536^17) * (Bpack.natAbs ^ 16) :=
    le_trans (atInt_bound _ (by decide +kernel) _ 16 (reps_length hu k)) (Nat.mul_le_mul_right _ h1)
  have h3 : 2 * (((65536^17) * (Bpack.natAbs ^ 16) : ℕ) : ℤ) < Bpack ^ 17 - 2 := by decide +kernel
  rw [centered_congr (pack_power u k),centered_small (b:=Bpack^17-2) (r:=atInt (reps u k) Bpack) (by omega)]
  exact centered_low _ h1

theorem weight_reps_short {a : List ℤ} (ha : weight a ≤ 64) (k : ℕ) :
    weight (reps a k) ≤ 128 ^ k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [reps,pow_succ']
    refine le_trans (weight_reduce _) (le_trans (Nat.mul_le_mul_left _ (weight_times _ _)) ?_)
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul (by omega) ih

theorem centered_low_short (u : List ℤ) (hu : weight u ≤ 128 ^ 17) :
    centered (atInt u Spack) Spack = u.headD 0 := by
  cases u with
  | nil => exact centered_small (by decide +kernel)
  | cons c u =>
    change centered (c+Spack * atInt u Spack) Spack = c
    rw [centered_congr (r := c+Spack * atInt u Spack) (s := c) (by
      change (c+Spack * atInt u Spack) % Spack = c % Spack
      rw [Int.add_mul_emod_self_left])]
    rw [weight] at hu
    apply centered_small
    have : 2 * ((128:ℤ)^17) < Spack := by decide +kernel
    omega

theorem short_power_aux (u : List ℤ) (k m : ℕ) (hm : Spack ^ 17 - 2 = (m : ℤ)) :
    (atInt u Spack)^k ≡ atInt (reps u k) Spack [ZMOD Spack^17-2] := by
  have hb : (Spack : ZMod m)^17 = 2 := by
    have hz : ((Spack^17-2 : ℤ) : ZMod m) = 0 := by rw [hm]; simp
    rw [Int.cast_sub,Int.cast_pow,Int.cast_ofNat] at hz
    exact sub_eq_zero.mp hz
  have hcast (v : List ℤ) : (atInt v Spack : ZMod m) = valAt (Spack : ZMod m) v := by
    rw [←valAt_int]
    exact valAt_map (Int.castRingHom (ZMod m)) Spack v
  rw [hm,←ZMod.intCast_eq_intCast_iff, Int.cast_pow,hcast,hcast,reps_val hb]

theorem short_power (u : List ℤ) (k : ℕ) :
    (atInt u Spack)^k ≡ atInt (reps u k) Spack [ZMOD Spack^17-2] :=
  short_power_aux u k ((2 ^ 128)^17 - 2) (by decide +kernel)

theorem centered_short_power (u : List ℤ) (hu : u.length ≤ 17) (hw : weight u ≤ 64)
    (k : ℕ) (hk : k ≤ 17) :
    centered (centered (atInt u Spack ^ k) (Spack^17 - 2)) Spack = (reps u k).headD 0 := by
  have h1 : weight (reps u k) ≤ 128 ^ 17 :=
    le_trans (weight_reps_short hw k) (Nat.pow_le_pow_right (by decide +kernel) hk)
  have h2 : (atInt (reps u k) Spack).natAbs ≤ (128^17) * (Spack.natAbs ^ 16) :=
    le_trans (atInt_bound _ (by decide +kernel) _ 16 (reps_length hu k)) (Nat.mul_le_mul_right _ h1)
  have h3 : 2 * (((128^17) * (Spack.natAbs ^ 16) : ℕ) : ℤ) < Spack ^ 17 - 2 := by decide +kernel
  rw [centered_congr (short_power u k),centered_small (b:=Spack^17-2) (r:=atInt (reps u k) Spack) (by omega)]
  exact centered_low_short _ h1

theorem fastTrace_eq : fastTrace = directTrace := by
  funext u k
  unfold fastTrace
  split
  · rename_i h
    rw [centered_short_power u h.2.1 h.2.2 k h.1]
    rfl
  split
  · rename_i h
    rw [centered_power u h.2.1 h.2.2 k h.1]
    rfl
  · rfl

theorem validNormFast_eq : validNormFast = validNorm := by
  unfold validNormFast newtonOkFast coeffFast newtonListFast
  rw [fastTrace_eq]
  rfl

theorem raw_sound (u : ℕ × List ℤ) (h : rawCheck u = true) : validNorm u = true :=
  validNormFast_eq ▸ raw_spec u h

end Fermat517.NormCert

/- Adapted from Conjectures.Goldbach.Anon16Fermat5p11.Part044.
The proof of interval coverage uses the checked packed trace evaluation. -/
namespace Fermat517.NormCert

theorem run_prime {k p : ℕ} {ds : List ℕ} (ok : compositeRun k ds = true)
    (hp : p.Prime) (h : k ≤ p) : k + ds.length ≤ p := by
  induction ds generalizing k with
  | nil => simpa
  | cons d ds ih =>
    simp only [compositeRun, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
    have hn : k ≠ p := by
      intro hkp
      subst k
      rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero ok.1.2) with he|he <;> omega
    have hv := ih ok.2 (by omega)
    simp only [List.length_cons]
    omega

theorem powers_sound {p q n : ℕ} {us : List (ℕ × List ℤ)} (hp : p.Prime)
    (ok : checkPowers p q us n = true) (f : ℕ) (hb : q*p^f ≤ 393216) :
    rootCheck p (q*p^f) us = true := by
  induction n generalizing q f with
  | zero =>
    have hh := Nat.le_mul_of_pos_right q (Nat.pow_pos (n:=f) hp.pos)
    simp only [checkPowers, decide_eq_true_eq] at ok
    omega
  | succ n ih =>
    have hh := Nat.le_mul_of_pos_right q (Nat.pow_pos (n:=f) hp.pos)
    simp only [checkPowers, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ok
    rcases ok with hh'|⟨hr,ht⟩
    · omega
    cases f with
    | zero => simpa using hr
    | succ f =>
      rw [pow_succ', ← mul_assoc] at hb ⊢
      exact ih ht f hb

def Covered (lo hi : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → lo ≤ p → p < hi → ∀ f : ℕ, p^(f+1) ≤ 393216 →
    ∃ us : List (ℕ × List ℤ), us.length ≤ 17 ∧
      (∀ u ∈ us, validNorm u = true) ∧ rootCheck p (p^(f+1)) us = true

theorem rows_sound {a b : ℕ} {rs : List (ℕ × List ℕ × List (ℕ × List ℤ))}
    (ok : rowsRaw a b rs = true) : Covered a b := by
  intro p hp hl hu f hf
  induction rs generalizing a with
  | nil =>
    simp only [rowsRaw, beq_iff_eq] at ok
    omega
  | cons r rs ih =>
    obtain ⟨r,ds,us⟩ := r
    simp only [rowsRaw, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
    obtain ⟨⟨⟨⟨⟨rfl, hds⟩,hlen⟩,hvs⟩,hpow⟩,htail⟩ := ok
    by_cases he : r = p
    · subst r
      refine ⟨us, hlen, fun u hu => raw_sound u (List.all_eq_true.mp hvs u hu), ?_⟩
      rw [pow_succ'] at hf ⊢
      exact powers_sound hp hpow f hf
    · exact ih htail (run_prime hds hp (by omega))

theorem Covered.join {a b c : ℕ} (u : Covered a b) (v : Covered b c) : Covered a c := by
  intro p hp hl hu
  by_cases h : p < b
  · exact u p hp hl h
  · exact v p hp (by omega) hu

end Fermat517.NormCert
