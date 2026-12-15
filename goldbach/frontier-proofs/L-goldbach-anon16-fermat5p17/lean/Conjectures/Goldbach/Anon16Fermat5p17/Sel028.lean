import Conjectures.Goldbach.Anon16Fermat5p17.Sel008
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/- Arithmetic port of Anon16Fermat5p13 A028 at f3ac09af5d4b to exponent seventeen. -/

/- Adapted from Anon16Fermat5p11.Part028 by bangbangcow. -/
/- Reworked from the verified (5,5,7) Part100. -/
noncomputable section
namespace F517SinglePrime
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField
variable {K : Type*} [Field K] [NumberField K]

structure Witness (K : Type*) [Field K] [NumberField K] (p : ℕ) where
  prime : Nat.Prime p
  t : 𝓞 K
  norm : (Algebra.norm ℤ t).natAbs = p
  support : ∀ P : Ideal (𝓞 K), P.IsMaximal → (p : 𝓞 K) ∈ P → t ∈ P


variable {p : ℕ} (W : Witness K p)

theorem Witness.isPrime : Prime W.t := by
  apply Ideal.prime_of_irreducible_absNorm_span
  rw [Ideal.absNorm_span_singleton, W.norm]
  exact (Nat.prime_iff.mp W.prime).irreducible

theorem Witness.unique {P : Ideal (𝓞 K)} (hm : P.IsMaximal) (hp : (p : 𝓞 K) ∈ P) :
    Ideal.span {W.t} = P := by
  have h := (Ideal.span_singleton_prime W.isPrime.ne_zero).mpr W.isPrime
  exact (h.isMaximal (by simpa using W.isPrime.ne_zero)).eq_of_le hm.ne_top
    ((Ideal.span_singleton_le_iff_mem _).mpr (W.support _ hm hp))

theorem Witness.norm_detects (x : 𝓞 K) (hn : (p : ℤ) ∣ Algebra.norm ℤ x) :
    W.t ∣ x := by
  have hd : p ∣ Ideal.absNorm (Ideal.span {x}) := by
    rw [Ideal.absNorm_span_singleton]
    exact Int.natCast_dvd.mp hn
  obtain ⟨P, hm, he, hdiv⟩ :=
    Ideal.exists_isMaximal_dvd_of_dvd_absNorm' W.prime _ hd
  have hmem : (p : 𝓞 K) ∈ P := by
    have hi : (p : ℤ) ∈ P.under ℤ := he ▸ Ideal.subset_span (Set.mem_singleton _)
    simpa using (Ideal.mem_under ℤ P).mp hi
  rw [← W.unique hm hmem] at hdiv
  exact Ideal.mem_span_singleton.mp ((Ideal.span_singleton_le_iff_mem _).mp
    (Ideal.dvd_iff_le.mp hdiv))


theorem Witness.tnorm :
    padicValRat p (Algebra.norm ℚ (W.t : K)) = 1 := by
  rw [← Algebra.coe_norm_int]
  rcases Int.natAbs_eq_iff.mp W.norm with h|h
  · rw [h, Int.cast_natCast, padicValRat.self W.prime.one_lt]
  · rw [h, Int.cast_neg, Int.cast_natCast, padicValRat.neg, padicValRat.self W.prime.one_lt]

omit [NumberField K] in
theorem int_ne {a : 𝓞 K} (h : a ≠ 0) : (a : K) ≠ 0 :=
  fun ha => h (Subtype.ext ha)

theorem norm_ne {a : 𝓞 K} (h : a ≠ 0) : Algebra.norm ℚ (a : K) ≠ 0 :=
  mt Algebra.norm_eq_zero_iff.mp (int_ne h)

variable (w : HeightOneSpectrum (𝓞 K))

theorem Witness.int_value (hp : (p : 𝓞 K) ∈ w.asIdeal) (a : 𝓞 K) (ha : a ≠ 0) :
    w.valuation K (a:K) =
    (w.valuation K (W.t:K)) ^ padicValRat p (Algebra.norm ℚ (a:K)) := by
  let _ : Fact p.Prime := ⟨W.prime⟩
  obtain ⟨b,hb,harr⟩ := (FiniteMultiplicity.of_prime_left W.isPrime ha).exists_eq_pow_mul_and_not_dvd
  have hb0 : b ≠ 0 := by rintro rfl; exact harr (dvd_zero _)
  have hv : w.valuation K (b:K) = 1 := by
    apply (w.valuation_eq_one_iff_notMem (K:=K) (r:=b)).mpr
    rw [← W.unique (w.isPrime.isMaximal w.ne_bot) hp, Ideal.mem_span_singleton]
    exact harr
  have hbN : padicValRat p (Algebra.norm ℚ (b:K)) = 0 := by
    rw [← Algebra.coe_norm_int, padicValRat.of_int, padicValInt.eq_zero_of_not_dvd
      (fun h => harr (W.norm_detects b h)), Nat.cast_zero]
  have hfrac : (a:K) = (W.t:K) ^ multiplicity W.t a * (b:K) := by
    simpa using congrArg (algebraMap (𝓞 K) K) hb
  rw [hfrac, Valuation.map_mul, Valuation.map_pow, hv, mul_one, map_mul, map_pow,
    padicValRat.mul (pow_ne_zero _ (norm_ne W.isPrime.ne_zero)) (norm_ne hb0),
    padicValRat.pow, W.tnorm, hbN, mul_one, add_zero, zpow_natCast]

theorem Witness.field_value (hp : (p : 𝓞 K) ∈ w.asIdeal) (x : K) (hx : x ≠ 0) :
    w.valuation K x = (w.valuation K (W.t:K)) ^ padicValRat p (Algebra.norm ℚ x) := by
  let _ : Fact p.Prime := ⟨W.prime⟩
  obtain ⟨a,b,hb,hab⟩ := IsFractionRing.div_surjective (𝓞 K) x
  change (a : K) / (b : K) = x at hab
  have hb0 : b ≠ 0 := nonZeroDivisors.coe_ne_zero ⟨b,hb⟩
  have ha0 : a ≠ 0 := by
    intro he
    apply hx
    rw [← hab, he]
    simp
  have hn := (w.valuation K).ne_zero_iff.mpr (int_ne W.isPrime.ne_zero)
  have norm_div : Algebra.norm ℚ ((a:K)/(b:K)) =
      Algebra.norm ℚ (a:K) / Algebra.norm ℚ (b:K) := by
    apply (eq_div_iff (norm_ne hb0)).mpr
    rw [← map_mul, div_mul_cancel₀ _ (int_ne hb0)]
  rw [← hab, Valuation.map_div, W.int_value w hp a ha0, W.int_value w hp b hb0,
    norm_div, padicValRat.div (norm_ne ha0) (norm_ne hb0), zpow_sub₀ hn]

include W in
theorem Witness.parity (hp : (p : 𝓞 K) ∈ w.asIdeal) (x : K)
    (h : IsSquare (Algebra.norm ℚ x)) :
    ∃ z : K, w.valuation K x = w.valuation K z ^ 2 := by
  let _ : Fact p.Prime := ⟨W.prime⟩
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  obtain ⟨y,he⟩ := h
  refine ⟨(W.t : K) ^ padicValRat p y, ?_⟩
  rw [W.field_value w hp x hx, he, ← pow_two, padicValRat.pow, mul_comm,
    zpow_mul, zpow_natCast, map_zpow₀]


end F517SinglePrime
