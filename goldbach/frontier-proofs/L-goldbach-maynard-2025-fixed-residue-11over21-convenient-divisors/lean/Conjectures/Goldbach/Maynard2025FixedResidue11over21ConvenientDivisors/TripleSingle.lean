import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleLifts
import Conjectures.TwinPrimes.SwitchThroughSquareRoot.IncompleteKloosterman

/-
Section 18. Single-row BFI estimate by reciprocity, Abel variation and
incomplete progression Kloosterman sums. Adapted from TripleRoughBFISimple
and the totient identity of TripleRoughBDHPart1 in Goldbach commit
10ed3398bc0117481174ea2782e043bb1e15d31a (Meredith2328), using the private
FactorRow.bump instead of the public weight. The elementary harmonic estimate
is specialized from SwitchThroughSquareRoot.Range1 on the pinned baseline.
-/

namespace MaynardReduction.TripleDispersion

open Finset Filter Complex
open scoped BigOperators Topology Classical ComplexConjugate

noncomputable section

lemma sum_inv_totient_Icc_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (Nat.totient m : ℝ) ≤
      (2 * Real.log (N : ℝ) + 1) * (Real.log (N : ℝ) + 1) := by
  calc ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (Nat.totient m : ℝ)
      ≤ ∑ m ∈ Finset.Icc 1 N, (2 * Real.log (N : ℝ) + 1) * ((1 : ℝ) / (m : ℝ)) := by
        apply Finset.sum_le_sum
        intro m hm
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hmN : m ≤ N := (Finset.mem_Icc.mp hm).2
        have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
        have htot := SwitchSqrt.div_totient_le_two_log_add_one m hm1
        have hlog : Real.log (m : ℝ) ≤ Real.log (N : ℝ) :=
          Real.log_le_log hmpos (by exact_mod_cast hmN)
        have h1 : (m : ℝ) / (Nat.totient m : ℝ) ≤ 2 * Real.log (N : ℝ) + 1 := by linarith
        calc (1 : ℝ) / (Nat.totient m : ℝ)
            = ((m : ℝ) / (Nat.totient m : ℝ)) * ((1 : ℝ) / (m : ℝ)) := by field_simp [hmpos.ne']
          _ ≤ (2 * Real.log (N : ℝ) + 1) * ((1 : ℝ) / (m : ℝ)) := by gcongr
    _ = (2 * Real.log (N : ℝ) + 1) * ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ) := by
        rw [← Finset.mul_sum]
    _ ≤ (2 * Real.log (N : ℝ) + 1) * (Real.log (N : ℝ) + 1) := by
        have hpos : 0 ≤ 2 * Real.log (N : ℝ) + 1 := by
          have : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
          linarith
        exact mul_le_mul_of_nonneg_left (SwitchSqrt.sum_inv_Icc_le_log_add_one N hN) hpos

lemma inv_totient_log {N : ℕ} (hn : 1 ≤ N) :
    (∑ d ∈ Finset.Icc 1 N, ((d.divisors.card : ℝ) ^ (0 : ℝ)) / (d.totient : ℝ)) ≤
      2 * (1 + Real.log (N : ℝ)) ^ (2 ^ ⌈(0 : ℝ)⌉₊ + 1) := by
  simp only [Real.rpow_zero, Nat.ceil_zero, pow_zero, show (1 : ℕ) + 1 = 2 from rfl]
  refine (sum_inv_totient_Icc_le N hn).trans ?_
  have h := Real.log_nonneg (by exact_mod_cast hn : 1 ≤ (N : ℝ))
  nlinarith

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 8192 in
lemma totient_inv_mul_expand {q e : ℕ} (hq : 1 ≤ q) (he : 1 ≤ e) :
    (((q * e : ℕ) : ℝ) / ((q * e).totient : ℝ)) =
      ((e : ℝ) / (e.totient : ℝ)) *
        ∑ d ∈ q.divisors.filter (fun d => Squarefree d ∧ Nat.Coprime d e),
          (1 : ℝ) / (d.totient : ℝ) := by
  have hprod_id : ∀ n : ℕ, 1 ≤ n →
      ((n : ℝ) / (n.totient : ℝ)) = ∏ p ∈ n.primeFactors, (1 + (1 : ℝ) / (p.totient : ℝ)) := by
    intro n hn
    have htot := Nat.totient_eq_mul_prod_factors n
    have htotR : (n.totient : ℝ) = (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - (1 : ℝ) / (p : ℝ)) := by
      have hQ : (n.totient : ℚ) = (n : ℚ) * ∏ p ∈ n.primeFactors, (1 - (p : ℚ)⁻¹) := htot
      have hR := congrArg (fun x : ℚ => (x : ℝ)) hQ
      simpa [Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_inv, one_div] using hR
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hphi_pos : (0 : ℝ) < (n.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hn
    have hprod_ne : (∏ p ∈ n.primeFactors, (1 - (1 : ℝ) / (p : ℝ))) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at htotR; linarith
    have hinv : (n : ℝ) / (n.totient : ℝ) = (∏ p ∈ n.primeFactors, (1 - (1 : ℝ) / (p : ℝ)))⁻¹ := by
      rw [htotR]
      field_simp [hn_pos.ne', hprod_ne]
    rw [hinv, ← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl; intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : 2 ≤ p := hpp.two_le
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
      linarith
    rw [Nat.totient_prime hpp, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    field_simp
    ring
  rw [hprod_id (q * e) (Nat.mul_pos hq he), hprod_id e he]
  rw [Nat.primeFactors_mul (by omega) (by omega)]
  have hunion : q.primeFactors ∪ e.primeFactors = e.primeFactors ∪ (q.primeFactors \ e.primeFactors) := by
    ext p; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
  rw [hunion, Finset.prod_union disjoint_sdiff_self_right]
  congr 1
  set S := q.primeFactors \ e.primeFactors
  rw [Finset.prod_one_add]
  have hprod_tot : ∀ t : Finset ℕ, (∀ p ∈ t, p.Prime) →
      (∏ p ∈ t, p).totient = ∏ p ∈ t, p.totient := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simp
    | @insert p s hps ih =>
      intro hpr
      rw [Finset.prod_insert hps, Finset.prod_insert hps]
      have hcop : Nat.Coprime p (∏ r ∈ s, r) := by
        refine Nat.Coprime.prod_right fun r hr => ?_
        have hpp := hpr p (Finset.mem_insert_self p s)
        have hprr := hpr r (Finset.mem_insert_of_mem hr)
        have hne : p ≠ r := fun h => hps (h ▸ hr)
        exact (Nat.coprime_primes hpp hprr).mpr hne
      rw [Nat.totient_mul hcop, ih (fun r hr => hpr r (Finset.mem_insert_of_mem hr))]
  have hprod_sf : ∀ t : Finset ℕ, (∀ p ∈ t, p.Prime) → Squarefree (∏ p ∈ t, p) := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; exact squarefree_one
    | @insert p s hps ih =>
      intro hpr
      rw [Finset.prod_insert hps]
      have hpp := hpr p (Finset.mem_insert_self p s)
      have hcop : Nat.Coprime p (∏ r ∈ s, r) := by
        refine Nat.Coprime.prod_right fun r hr => ?_
        exact (Nat.coprime_primes hpp (hpr r (Finset.mem_insert_of_mem hr))).mpr (fun h => hps (h ▸ hr))
      exact (Nat.squarefree_mul hcop).mpr ⟨hpp.squarefree, ih (fun r hr => hpr r (Finset.mem_insert_of_mem hr))⟩
  have hprod_pf : ∀ t : Finset ℕ, (∀ p ∈ t, p.Prime) → (∏ p ∈ t, p).primeFactors = t := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simp
    | @insert p s hps ih =>
      intro hpr
      rw [Finset.prod_insert hps]
      have hpp := hpr p (Finset.mem_insert_self p s)
      have hsne : (∏ r ∈ s, r) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun r hr => (hpr r (Finset.mem_insert_of_mem hr)).ne_zero
      rw [Nat.primeFactors_mul hpp.ne_zero hsne, hpp.primeFactors,
        ih (fun r hr => hpr r (Finset.mem_insert_of_mem hr))]
      simp
  refine Finset.sum_bij (fun t _ => ∏ p ∈ t, p) ?_ ?_ ?_ ?_
  · intro t ht
    have hsub : t ⊆ S := Finset.mem_powerset.mp ht
    have hpr : ∀ p ∈ t, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp (hsub hp)).1
    have hdvd : (∏ p ∈ t, p) ∣ q := by
      have hsubq : t ⊆ q.primeFactors := fun p hp => (Finset.mem_sdiff.mp (hsub hp)).1
      exact (Finset.prod_dvd_prod_of_subset t q.primeFactors id hsubq).trans (Nat.prod_primeFactors_dvd q)
    have hcope : Nat.Coprime (∏ p ∈ t, p) e := by
      refine Nat.Coprime.prod_left fun p hp => ?_
      have hne_e : p ∉ e.primeFactors := (Finset.mem_sdiff.mp (hsub hp)).2
      exact (hpr p hp).coprime_iff_not_dvd.mpr fun hd =>
        hne_e (Nat.mem_primeFactors.mpr ⟨hpr p hp, hd, by omega⟩)
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, by omega⟩, hprod_sf t hpr, hcope⟩
  · intro t₁ ht₁ t₂ ht₂ heq
    have hpr1 : ∀ p ∈ t₁, p.Prime := fun p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp (Finset.mem_powerset.mp ht₁ hp)).1
    have hpr2 : ∀ p ∈ t₂, p.Prime := fun p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp (Finset.mem_powerset.mp ht₂ hp)).1
    rw [← hprod_pf t₁ hpr1, ← hprod_pf t₂ hpr2, heq]
  · intro d hd
    obtain ⟨hdd, hdsf, hdcop⟩ := Finset.mem_filter.mp hd
    have hdvd : d ∣ q := (Nat.mem_divisors.mp hdd).1
    refine ⟨d.primeFactors, Finset.mem_powerset.mpr ?_, Nat.prod_primeFactors_of_squarefree hdsf⟩
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
    refine Finset.mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpp, hpd.trans hdvd, by omega⟩, ?_⟩
    intro hpe
    have hpe' : p ∣ e := Nat.dvd_of_mem_primeFactors hpe
    have := Nat.dvd_gcd hpd hpe'
    rw [hdcop.gcd_eq_one] at this
    exact hpp.not_dvd_one this
  · intro t ht
    have hpr : ∀ p ∈ t, p.Prime := fun p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp (Finset.mem_powerset.mp ht hp)).1
    rw [hprod_tot t hpr, Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
    simp only [one_div]

lemma abel_range_complex_norm_le (T : ℕ) (W f : ℕ → ℂ) {B : ℝ}
    (hB : ∀ U : ℕ, U ≤ T → ‖∑ t ∈ Finset.range U, f t‖ ≤ B) :
    ‖∑ t ∈ Finset.range T, W t * f t‖ ≤
      ((if T = 0 then 0 else ‖W (T - 1)‖) +
        ∑ t ∈ Finset.range (T - 1), ‖W t - W (t + 1)‖) * B := by
  have hB0 : 0 ≤ B := by simpa using hB 0 (Nat.zero_le T)
  cases T with
  | zero => simp
  | succ N =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    let S (u : ℕ) : ℂ := ∑ t ∈ Finset.range u, f t
    have hsum_id : ∀ n : ℕ, (∑ t ∈ Finset.range (n + 1), W t * f t) =
        W n * S (n + 1) + ∑ t ∈ Finset.range n, (W t - W (t + 1)) * S (t + 1) := by
      intro n
      induction n with
      | zero => simp [S]
      | succ k ih =>
        rw [Finset.sum_range_succ (fun t => W t * f t) (k + 1), ih,
            Finset.sum_range_succ (fun t => (W t - W (t + 1)) * S (t + 1)) k]
        have hSk : S (k + 2) = S (k + 1) + f (k + 1) := Finset.sum_range_succ f (k + 1)
        rw [hSk]; ring
    rw [hsum_id N]
    calc ‖W N * S (N + 1) + ∑ t ∈ Finset.range N, (W t - W (t + 1)) * S (t + 1)‖
        ≤ ‖W N * S (N + 1)‖ + ‖∑ t ∈ Finset.range N, (W t - W (t + 1)) * S (t + 1)‖ := norm_add_le _ _
      _ ≤ ‖W N‖ * B + ∑ t ∈ Finset.range N, ‖W t - W (t + 1)‖ * B := by
          refine add_le_add ?_ ((norm_sum_le _ _).trans (Finset.sum_le_sum fun t ht => ?_))
          · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hB (N + 1) le_rfl) (norm_nonneg _)
          · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hB (t + 1) (by have := Finset.mem_range.mp ht; omega)) (norm_nonneg _)
      _ = (‖W N‖ + ∑ t ∈ Finset.range N, ‖W t - W (t + 1)‖) * B := by rw [← Finset.sum_mul, add_mul]

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 8192 in
private lemma bfi_simple_weight_tv_bound :
    ∃ C_tv : ℝ, 0 < C_tv ∧
      ∀ (Q M : ℝ) (m n₁ : ℕ) (a h : ℤ),
        1 ≤ Q → 0 < M → 1 ≤ m → 1 ≤ n₁ →
        let T := ⌊3 * Q⌋₊ / m
        let W : ℕ → ℂ := fun t =>
          ((bumpFun (((m * (t + 1) : ℕ) : ℝ) / Q) / (((m * (t + 1) : ℕ) : ℝ) ^ 2) : ℝ) : ℂ) *
            bumpHat ((h : ℝ) * M / ((m * (t + 1) : ℕ) : ℝ)) *
            SwitchSqrt.eC (((a : ℝ) * (h : ℝ)) / ((n₁ : ℝ) * ((m * (t + 1) : ℕ) : ℝ)))
        ((if T = 0 then (0 : ℝ) else ‖W (T - 1)‖) +
          ∑ t ∈ Finset.range (T - 1), ‖W t - W (t + 1)‖) ≤
          C_tv * (1 + |(h : ℝ)| * M / Q + |(a : ℝ) * (h : ℝ)| / ((n₁ : ℝ) * Q)) / Q ^ 2 := by
  obtain ⟨M_h, hMh_pos, hcd_h, hbh0, hbh1⟩ := bumpHat_deriv_bounds
  obtain ⟨M_b, hMb_pos, hcd_b, hbb1⟩ := bumpFun_deriv_bounds
  refine ⟨1000 * (M_h + 1) * (M_b + 1) * (2 * Real.pi + 1), by positivity, ?_⟩
  intro Q M m n₁ a h hQ hM hm hn₁ T W
  have hQpos : 0 < Q := by linarith
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hn1pos : (0 : ℝ) < (n₁ : ℝ) := by exact_mod_cast hn₁
  have hW_pt : ∀ t : ℕ, ‖W t‖ ≤ 4 * M_h / Q ^ 2 := by
    intro t
    dsimp [W]
    set u : ℝ := ((m * (t + 1) : ℕ) : ℝ)
    by_cases hlo : u / Q ≤ 1 / 2
    · rw [bumpFun_eq_zero_of_le hlo]; simp; positivity
    · push Not at hlo
      have hu_ge : Q / 2 < u := by
        have h1 : (1 / 2 : ℝ) * Q < u := (lt_div_iff₀ hQpos).mp hlo
        linarith
      rw [norm_mul, norm_mul, SwitchSqrt.norm_eC, mul_one, Complex.norm_real, Real.norm_of_nonneg (by
        exact div_nonneg (bumpFun_nonneg _) (sq_nonneg _))]
      have h1 : bumpFun (u / Q) / u ^ 2 ≤ 4 / Q ^ 2 := by
        have hbf := bumpFun_le_one (u / Q)
        have hsq : (Q / 2) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (by positivity) hu_ge.le 2
        calc bumpFun (u / Q) / u ^ 2
            ≤ 1 / (Q / 2) ^ 2 := div_le_div₀ zero_le_one hbf (by positivity) hsq
          _ = 4 / Q ^ 2 := by ring
      exact (mul_le_mul h1 (hbh0 _) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hW_zero_lo : ∀ t : ℕ, ((m * (t + 1) : ℕ) : ℝ) ≤ Q / 2 → W t = 0 := by
    intro t hle
    dsimp [W]
    have h1 : ((m * (t + 1) : ℕ) : ℝ) / Q ≤ 1 / 2 := by rw [div_le_iff₀ hQpos]; linarith
    rw [bumpFun_eq_zero_of_le h1]; simp
  have hW_zero_hi : ∀ t : ℕ, 5 * Q / 2 ≤ ((m * (t + 1) : ℕ) : ℝ) → W t = 0 := by
    intro t hge
    dsimp [W]
    have h1 : 5 / 2 ≤ ((m * (t + 1) : ℕ) : ℝ) / Q := by rw [le_div_iff₀ hQpos]; linarith
    rw [bumpFun_eq_zero_of_ge h1]; simp
  let f1 : ℝ → ℂ := fun y => (bumpFun (y / Q) : ℂ)
  let f2 : ℝ → ℂ := fun y => (((y ^ 2)⁻¹ : ℝ) : ℂ)
  let f3 : ℝ → ℂ := fun y => bumpHat ((h : ℝ) * M / y)
  let f4 : ℝ → ℂ := fun y => SwitchSqrt.eC (((a : ℝ) * (h : ℝ)) / ((n₁ : ℝ) * y))
  let F : ℝ → ℂ := fun y => ((f1 y * f2 y) * f3 y) * f4 y
  have hWF : ∀ t : ℕ, W t = F (((m * (t + 1) : ℕ) : ℝ)) := by
    intro t; dsimp [W, F, f1, f2, f3, f4]; push_cast; rw [div_eq_mul_inv]
  set D : ℝ := 16 * (M_h + 1) * (M_b + 1) * (2 * Real.pi + 1) *
    (1 + |(h : ℝ)| * M / Q + |(a : ℝ) * (h : ℝ)| / ((n₁ : ℝ) * Q)) / Q ^ 3
  have hF_lip : ∀ u v : ℝ, Q / 2 ≤ u → u ≤ v → ‖F v - F u‖ ≤ D * (v - u) := by
    intro u v hu huv
    have hconv : Convex ℝ (Set.Icc u v) := convex_Icc u v
    have hhas : ∀ x ∈ Set.Icc u v, ∃ dF : ℂ, HasDerivAt F dF x ∧ ‖dF‖ ≤ D := by
      intro x hx
      have hx_ge : Q / 2 ≤ x := hu.trans hx.1
      have hx_pos : 0 < x := by linarith
      have hx_ne : x ≠ 0 := hx_pos.ne'
      have hd_b : HasDerivAt (fun y : ℝ => bumpFun (y / Q))
          (deriv bumpFun (x / Q) * Q⁻¹) x := by
        have h1 : DifferentiableAt ℝ bumpFun (x / Q) :=
          (hcd_b.differentiable (by norm_num)).differentiableAt
        have h2 : HasDerivAt (fun y : ℝ => y / Q) (1 / Q) x := (hasDerivAt_id x).div_const Q
        have h3 := h1.hasDerivAt.comp x h2
        simpa only [Function.comp_def, one_div] using h3
      have hd1 : HasDerivAt f1 ((deriv bumpFun (x / Q) * Q⁻¹ : ℝ) : ℂ) x :=
        hd_b.ofReal_comp
      have hd2 : HasDerivAt f2 (((-2 : ℝ) * (x ^ 3)⁻¹ : ℝ) : ℂ) x := by
        have hr : HasDerivAt (fun y : ℝ => (y ^ 2)⁻¹) ((-2 : ℝ) * (x ^ 3)⁻¹) x := by
          have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
            simpa using hasDerivAt_pow 2 x
          have hinv := hsq.inv (pow_ne_zero 2 hx_ne)
          have hval : -(2 * x) / (x ^ 2) ^ 2 = (-2 : ℝ) * (x ^ 3)⁻¹ := by field_simp
          rwa [hval] at hinv
        exact hr.ofReal_comp
      have hd3 : HasDerivAt f3
          ((((-((h : ℝ) * M) / x ^ 2) : ℝ) : ℂ) * deriv bumpHat ((h : ℝ) * M / x)) x := by
        have h1 : DifferentiableAt ℝ bumpHat ((h : ℝ) * M / x) :=
          (hcd_h.differentiable (by norm_num)).differentiableAt
        have h2 : HasDerivAt (fun y : ℝ => (h : ℝ) * M / y) (-((h : ℝ) * M) / x ^ 2) x := by
          have hinv := hasDerivAt_inv hx_ne
          have hmul := hinv.const_mul ((h : ℝ) * M)
          have hfn : (fun y : ℝ => (h : ℝ) * M * y⁻¹) = (fun y : ℝ => (h : ℝ) * M / y) := by
            ext y; rw [div_eq_mul_inv]
          have hval : (h : ℝ) * M * -(x ^ 2)⁻¹ = -((h : ℝ) * M) / x ^ 2 := by ring
          rwa [hfn, hval] at hmul
        have hcomp := h1.hasDerivAt.scomp x h2
        simpa only [Function.comp_def, Complex.real_smul, f3] using hcomp
      have hd4 : HasDerivAt f4
          (f4 x * (2 * Real.pi * Complex.I * (((-((a : ℝ) * (h : ℝ)) / ((n₁ : ℝ) * x ^ 2)) : ℝ) : ℂ))) x := by
        have harg : HasDerivAt (fun y : ℝ => ((a : ℝ) * (h : ℝ)) / ((n₁ : ℝ) * y))
            (-((a : ℝ) * (h : ℝ)) / ((n₁ : ℝ) * x ^ 2)) x := by
          have hinv := hasDerivAt_inv hx_ne
          have hmul := hinv.const_mul (((a : ℝ) * (h : ℝ)) / (n₁ : ℝ))
          have hfn : (fun y : ℝ => ((a : ℝ) * (h : ℝ)) / (n₁ : ℝ) * y⁻¹) =
              (fun y : ℝ => ((a : ℝ) * (h : ℝ)) / ((n₁ : ℝ) * y)) := by ext y; ring
          have hval : ((a : ℝ) * (h : ℝ)) / (n₁ : ℝ) * -(x ^ 2)⁻¹ =
              -((a : ℝ) * (h : ℝ)) / ((n₁ : ℝ) * x ^ 2) := by field_simp
          rwa [hfn, hval] at hmul
        have hargC : HasDerivAt (fun y : ℝ => (2 * Real.pi * Complex.I) * ((((a : ℝ) * (h : ℝ)) / ((n₁ : ℝ) * y) : ℝ) : ℂ))
            ((2 * Real.pi * Complex.I) * (((-((a : ℝ) * (h : ℝ)) / ((n₁ : ℝ) * x ^ 2)) : ℝ) : ℂ)) x :=
          harg.ofReal_comp.const_mul (2 * Real.pi * Complex.I)
        have hexp := hargC.cexp
        have hfn : (fun y : ℝ => Complex.exp ((2 * Real.pi * Complex.I) * ((((a : ℝ) * (h : ℝ)) / ((n₁ : ℝ) * y) : ℝ) : ℂ))) = f4 := by
          ext y; dsimp [f4, SwitchSqrt.eC]; congr 1; push_cast; ring
        have hval : Complex.exp ((2 * Real.pi * Complex.I) * ((((a : ℝ) * (h : ℝ)) / ((n₁ : ℝ) * x) : ℝ) : ℂ)) = f4 x := by
          dsimp [f4, SwitchSqrt.eC]; congr 1; push_cast; ring
        rwa [hfn, hval] at hexp
      have hdF := ((hd1.mul hd2).mul hd3).mul hd4
      refine ⟨_, hdF, ?_⟩
      have hn1 : ‖f1 x‖ ≤ 1 := by
        dsimp [f1]; rw [Complex.norm_real, Real.norm_of_nonneg (bumpFun_nonneg _)]
        exact bumpFun_le_one _
      have hn2 : ‖f2 x‖ ≤ 4 / Q ^ 2 := by
        dsimp [f2]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), ← one_div]
        have hsq : (Q / 2) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by positivity) hx_ge 2
        calc 1 / x ^ 2 ≤ 1 / (Q / 2) ^ 2 := one_div_le_one_div_of_le (by positivity) hsq
          _ = 4 / Q ^ 2 := by ring
      have hn3 : ‖f3 x‖ ≤ M_h := hbh0 _
      have hn4 : ‖f4 x‖ = 1 := SwitchSqrt.norm_eC _
      have hdn1 : ‖((deriv bumpFun (x / Q) * Q⁻¹ : ℝ) : ℂ)‖ ≤ M_b / Q := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hQpos, ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_right (hbb1 _) hQpos.le
      have hdn2 : ‖(((-2 : ℝ) * (x ^ 3)⁻¹ : ℝ) : ℂ)‖ ≤ 16 / Q ^ 3 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_inv, abs_of_pos (by positivity : 0 < x ^ 3), ← div_eq_mul_inv]
        have hcub : (Q / 2) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by positivity) hx_ge 3
        calc 2 / x ^ 3 ≤ 2 / (Q / 2) ^ 3 := div_le_div_of_nonneg_left (by norm_num) (by positivity) hcub
          _ = 16 / Q ^ 3 := by ring
      have hdn3 : ‖(((-((h : ℝ) * M) / x ^ 2) : ℝ) : ℂ) * deriv bumpHat ((h : ℝ) * M / x)‖ ≤
          4 * M_h * (|(h : ℝ)| * M / Q) / Q := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg, abs_mul,
          abs_of_pos hM, abs_of_pos (by positivity : 0 < x ^ 2)]
        have hsq : (Q / 2) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by positivity) hx_ge 2
        have hinv : |(h : ℝ)| * M / x ^ 2 ≤ 4 * (|(h : ℝ)| * M / Q) / Q := by
          calc |(h : ℝ)| * M / x ^ 2 ≤ |(h : ℝ)| * M / (Q / 2) ^ 2 :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
            _ = 4 * (|(h : ℝ)| * M / Q) / Q := by ring
        exact (mul_le_mul hinv (hbh1 _) (norm_nonneg _) (by positivity)).trans_eq (by ring)
      have hdn4 : ‖f4 x * (2 * Real.pi * Complex.I * (((-((a : ℝ) * (h : ℝ)) / ((n₁ : ℝ) * x ^ 2)) : ℝ) : ℂ))‖ ≤
          8 * Real.pi * (|(a : ℝ) * (h : ℝ)| / ((n₁ : ℝ) * Q)) / Q := by
        rw [norm_mul, hn4, one_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
          Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos (by positivity : 0 < (n₁ : ℝ) * x ^ 2)]
        have hsq : (Q / 2) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by positivity) hx_ge 2
        have hinv : |(a : ℝ) * (h : ℝ)| / ((n₁ : ℝ) * x ^ 2) ≤ 4 * (|(a : ℝ) * (h : ℝ)| / ((n₁ : ℝ) * Q)) / Q := by
          calc |(a : ℝ) * (h : ℝ)| / ((n₁ : ℝ) * x ^ 2)
              ≤ |(a : ℝ) * (h : ℝ)| / ((n₁ : ℝ) * (Q / 2) ^ 2) :=
                div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (mul_le_mul_of_nonneg_left hsq hn1pos.le)
            _ = 4 * (|(a : ℝ) * (h : ℝ)| / ((n₁ : ℝ) * Q)) / Q := by ring
        exact (mul_le_mul_of_nonneg_left hinv (by positivity)).trans_eq (by ring)
      have hterm1 : ‖((deriv bumpFun (x / Q) * Q⁻¹ : ℝ) : ℂ) * f2 x * f3 x * f4 x‖ ≤
          4 * M_b * M_h / Q ^ 3 := by
        rw [norm_mul, norm_mul, norm_mul, hn4, mul_one]
        exact (mul_le_mul (mul_le_mul hdn1 hn2 (norm_nonneg _) (by positivity)) hn3 (norm_nonneg _) (by positivity)).trans_eq (by ring)
      have hterm2 : ‖f1 x * (((-2 : ℝ) * (x ^ 3)⁻¹ : ℝ) : ℂ) * f3 x * f4 x‖ ≤ 16 * M_h / Q ^ 3 := by
        rw [norm_mul, norm_mul, norm_mul, hn4, mul_one]
        exact (mul_le_mul (mul_le_mul hn1 hdn2 (norm_nonneg _) zero_le_one) hn3 (norm_nonneg _) (by positivity)).trans_eq (by ring)
      have hterm3 : ‖(f1 x * f2 x) * ((((-((h : ℝ) * M) / x ^ 2) : ℝ) : ℂ) *
            deriv bumpHat ((h : ℝ) * M / x)) * f4 x‖ ≤
          16 * M_h * (|(h : ℝ)| * M / Q) / Q ^ 3 := by
        rw [norm_mul, norm_mul, norm_mul, hn4, mul_one]
        exact (mul_le_mul (mul_le_mul hn1 hn2 (norm_nonneg _) zero_le_one) hdn3 (norm_nonneg _) (by positivity)).trans_eq (by ring)
      have hterm4 : ‖(f1 x * f2 x) * f3 x *
            (f4 x * (2 * Real.pi * Complex.I * (((-((a : ℝ) * (h : ℝ)) / ((n₁ : ℝ) * x ^ 2)) : ℝ) : ℂ)))‖ ≤
          32 * Real.pi * M_h * (|(a : ℝ) * (h : ℝ)| / ((n₁ : ℝ) * Q)) / Q ^ 3 := by
        rw [norm_mul, norm_mul, norm_mul]
        exact (mul_le_mul (mul_le_mul (mul_le_mul hn1 hn2 (norm_nonneg _) zero_le_one) hn3 (norm_nonneg _) (by positivity))
          hdn4 (norm_nonneg _) (by positivity)).trans_eq (by ring)
      have hrew : ((((deriv bumpFun (x / Q) * Q⁻¹ : ℝ) : ℂ) * f2 x +
            f1 x * (((-2 : ℝ) * (x ^ 3)⁻¹ : ℝ) : ℂ)) * f3 x +
          f1 x * f2 x * ((((-((h : ℝ) * M) / x ^ 2) : ℝ) : ℂ) * deriv bumpHat ((h : ℝ) * M / x))) * f4 x +
          f1 x * f2 x * f3 x *
            (f4 x * (2 * Real.pi * Complex.I * (((-((a : ℝ) * (h : ℝ)) / ((n₁ : ℝ) * x ^ 2)) : ℝ) : ℂ))) =
          ((deriv bumpFun (x / Q) * Q⁻¹ : ℝ) : ℂ) * f2 x * f3 x * f4 x +
          f1 x * (((-2 : ℝ) * (x ^ 3)⁻¹ : ℝ) : ℂ) * f3 x * f4 x +
          (f1 x * f2 x) * ((((-((h : ℝ) * M) / x ^ 2) : ℝ) : ℂ) * deriv bumpHat ((h : ℝ) * M / x)) * f4 x +
          (f1 x * f2 x) * f3 x *
            (f4 x * (2 * Real.pi * Complex.I * (((-((a : ℝ) * (h : ℝ)) / ((n₁ : ℝ) * x ^ 2)) : ℝ) : ℂ))) := by ring
      simp only [Pi.mul_apply]
      rw [hrew]
      have htri := ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hterm1 hterm2)) hterm3))
        hterm4))
      refine htri.trans ?_
      dsimp [D]
      have hsum_div : 4 * M_b * M_h / Q ^ 3 + 16 * M_h / Q ^ 3 + 16 * M_h * (|(h : ℝ)| * M / Q) / Q ^ 3 +
            32 * Real.pi * M_h * (|(a : ℝ) * (h : ℝ)| / ((n₁ : ℝ) * Q)) / Q ^ 3 =
          (4 * M_b * M_h + 16 * M_h + 16 * M_h * (|(h : ℝ)| * M / Q) +
            32 * Real.pi * M_h * (|(a : ℝ) * (h : ℝ)| / ((n₁ : ℝ) * Q))) / Q ^ 3 := by ring
      rw [hsum_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have ha1 : 0 ≤ |(h : ℝ)| * M / Q := by positivity
      have ha2 : 0 ≤ |(a : ℝ) * (h : ℝ)| / ((n₁ : ℝ) * Q) := by positivity
      have hm1 : 4 * M_b * M_h + 16 * M_h ≤ 16 * (M_h + 1) * (M_b + 1) * (2 * Real.pi + 1) := by
        have hp : 1 ≤ 2 * Real.pi + 1 := by linarith [Real.pi_pos]
        have hmb : 4 * M_b * M_h + 16 * M_h ≤ 16 * (M_h + 1) * (M_b + 1) := by
          have : 0 ≤ 12 * M_b * M_h + 16 * M_b + 16 := by positivity
          linarith
        exact hmb.trans (le_mul_of_one_le_right (by positivity) hp)
      have hm2 : 16 * M_h * (|(h : ℝ)| * M / Q) ≤
          16 * (M_h + 1) * (M_b + 1) * (2 * Real.pi + 1) * (|(h : ℝ)| * M / Q) := by
        have h1 : 16 * M_h ≤ 16 * (M_h + 1) := by linarith
        have h2 : 16 * (M_h + 1) ≤ 16 * (M_h + 1) * (M_b + 1) := le_mul_of_one_le_right (by positivity) (by linarith)
        have h3 : 16 * (M_h + 1) * (M_b + 1) ≤ 16 * (M_h + 1) * (M_b + 1) * (2 * Real.pi + 1) :=
          le_mul_of_one_le_right (by positivity) (by linarith [Real.pi_pos])
        exact mul_le_mul_of_nonneg_right (h1.trans (h2.trans h3)) ha1
      have hm3 : 32 * Real.pi * M_h * (|(a : ℝ) * (h : ℝ)| / ((n₁ : ℝ) * Q)) ≤
          16 * (M_h + 1) * (M_b + 1) * (2 * Real.pi + 1) * (|(a : ℝ) * (h : ℝ)| / ((n₁ : ℝ) * Q)) := by
        have h1 : 32 * Real.pi * M_h ≤ 16 * (M_h + 1) * (2 * Real.pi + 1) := by
          rw [show 32 * Real.pi * M_h = (16 * M_h) * (2 * Real.pi) by ring]
          exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
        have h2 : 16 * (M_h + 1) * (2 * Real.pi + 1) ≤ 16 * (M_h + 1) * (M_b + 1) * (2 * Real.pi + 1) := by
          rw [mul_assoc (16 * (M_h + 1)) (M_b + 1), mul_comm (M_b + 1), ← mul_assoc]
          exact le_mul_of_one_le_right (by positivity) (by linarith)
        exact mul_le_mul_of_nonneg_right (h1.trans h2) ha2
      linarith
    have hdiff_pt : ∀ x ∈ Set.Icc u v, DifferentiableAt ℝ F x := fun x hx => (hhas x hx).choose_spec.1.differentiableAt
    have hderiv_le : ∀ x ∈ Set.Icc u v, ‖deriv F x‖ ≤ D := fun x hx => by
      obtain ⟨dF, hdF, hle⟩ := hhas x hx
      rwa [hdF.deriv]
    have hmvt := hconv.norm_image_sub_le_of_norm_deriv_le hdiff_pt hderiv_le
      (Set.left_mem_Icc.mpr huv) (Set.right_mem_Icc.mpr huv)
    rwa [Real.norm_of_nonneg (sub_nonneg.mpr huv)] at hmvt
  have hsum_bd : (∑ t ∈ Finset.range (T - 1), ‖W t - W (t + 1)‖) ≤ 4 * M_h / Q ^ 2 + 3 * Q * D := by
    let S_edge := (Finset.range (T - 1)).filter (fun t => ((m * (t + 1) : ℕ) : ℝ) < Q / 2 ∧ Q / 2 < ((m * (t + 2) : ℕ) : ℝ))
    let S_mid := (Finset.range (T - 1)).filter (fun t => Q / 2 ≤ ((m * (t + 1) : ℕ) : ℝ) ∧ ((m * (t + 1) : ℕ) : ℝ) < 5 * Q / 2)
    have hcard_edge : S_edge.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun t₁ ht₁ t₂ ht₂ => ?_
      have h1 := (Finset.mem_filter.mp ht₁).2
      have h2 := (Finset.mem_filter.mp ht₂).2
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : t₁ + 2 ≤ t₂ + 1 := by omega
        have : ((m * (t₁ + 2) : ℕ) : ℝ) ≤ ((m * (t₂ + 1) : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul_left m hle
        linarith
      · have hle : t₂ + 2 ≤ t₁ + 1 := by omega
        have : ((m * (t₂ + 2) : ℕ) : ℝ) ≤ ((m * (t₁ + 1) : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul_left m hle
        linarith
    have hcard_mid : (S_mid.card : ℝ) * (m : ℝ) ≤ 3 * Q := by
      have hsub : S_mid ⊆ Finset.range (⌊5 * Q / 2⌋₊ / m) := by
        intro t ht
        have hlt := (Finset.mem_filter.mp ht).2.2
        have hnat : m * (t + 1) ≤ ⌊5 * Q / 2⌋₊ := by
          by_contra hgt; push Not at hgt
          have h1 : 5 * Q / 2 < ((m * (t + 1) : ℕ) : ℝ) :=
            lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast hgt)
          linarith
        have hle : t + 1 ≤ ⌊5 * Q / 2⌋₊ / m := (Nat.le_div_iff_mul_le hm).mpr (by rw [mul_comm]; exact hnat)
        exact Finset.mem_range.mpr (by omega)
      calc (S_mid.card : ℝ) * (m : ℝ)
          ≤ ((⌊5 * Q / 2⌋₊ / m : ℕ) : ℝ) * (m : ℝ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.card_le_card hsub).trans (by simp)) hmpos.le
        _ ≤ (⌊5 * Q / 2⌋₊ : ℝ) := by exact_mod_cast Nat.div_mul_le_self _ m
        _ ≤ 5 * Q / 2 := Nat.floor_le (by positivity)
        _ ≤ 3 * Q := by linarith
    have hpt_le : ∀ t ∈ Finset.range (T - 1),
        ‖W t - W (t + 1)‖ ≤
          (if t ∈ S_edge then 4 * M_h / Q ^ 2 else 0) +
          (if t ∈ S_mid then D * (m : ℝ) else 0) := by
      intro t ht
      by_cases h1 : ((m * (t + 1) : ℕ) : ℝ) < Q / 2
      · by_cases h2 : Q / 2 < ((m * (t + 2) : ℕ) : ℝ)
        · have hmem : t ∈ S_edge := Finset.mem_filter.mpr ⟨ht, h1, h2⟩
          simp only [hmem, ↓reduceIte]
          rw [hW_zero_lo t h1.le, zero_sub, norm_neg]
          have hnn : 0 ≤ if t ∈ S_mid then D * (m : ℝ) else 0 := by split_ifs <;> positivity
          linarith [hW_pt (t + 1)]
        · push Not at h2
          rw [hW_zero_lo t h1.le, hW_zero_lo (t + 1) h2, sub_self, norm_zero]
          have hnn1 : 0 ≤ if t ∈ S_edge then 4 * M_h / Q ^ 2 else 0 := by split_ifs <;> positivity
          have hnn2 : 0 ≤ if t ∈ S_mid then D * (m : ℝ) else 0 := by split_ifs <;> positivity
          linarith
      · push Not at h1
        by_cases h3 : ((m * (t + 1) : ℕ) : ℝ) < 5 * Q / 2
        · have hmem : t ∈ S_mid := Finset.mem_filter.mpr ⟨ht, h1, h3⟩
          simp only [hmem, ↓reduceIte]
          have hnn : 0 ≤ if t ∈ S_edge then 4 * M_h / Q ^ 2 else 0 := by split_ifs <;> positivity
          have hdiff_eq : ‖W t - W (t + 1)‖ = ‖F (((m * (t + 2) : ℕ) : ℝ)) - F (((m * (t + 1) : ℕ) : ℝ))‖ := by
            rw [norm_sub_rev, hWF, hWF]
          rw [hdiff_eq]
          have huv : ((m * (t + 1) : ℕ) : ℝ) ≤ ((m * (t + 2) : ℕ) : ℝ) := by
            exact_mod_cast Nat.mul_le_mul_left m (by omega : t + 1 ≤ t + 2)
          have hsub : ((m * (t + 2) : ℕ) : ℝ) - ((m * (t + 1) : ℕ) : ℝ) = (m : ℝ) := by push_cast; ring
          have hlip := hF_lip _ _ h1 huv
          rw [hsub] at hlip
          linarith
        · push Not at h3
          have h4 : 5 * Q / 2 ≤ ((m * (t + 2) : ℕ) : ℝ) := h3.trans (by exact_mod_cast Nat.mul_le_mul_left m (by omega : t + 1 ≤ t + 2))
          rw [hW_zero_hi t h3, hW_zero_hi (t + 1) h4, sub_self, norm_zero]
          have hnn1 : 0 ≤ if t ∈ S_edge then 4 * M_h / Q ^ 2 else 0 := by split_ifs <;> positivity
          have hnn2 : 0 ≤ if t ∈ S_mid then D * (m : ℝ) else 0 := by split_ifs <;> positivity
          linarith
    calc (∑ t ∈ Finset.range (T - 1), ‖W t - W (t + 1)‖)
        ≤ ∑ t ∈ Finset.range (T - 1), ((if t ∈ S_edge then 4 * M_h / Q ^ 2 else 0) +
            (if t ∈ S_mid then D * (m : ℝ) else 0)) := Finset.sum_le_sum hpt_le
      _ = (∑ t ∈ Finset.range (T - 1), if t ∈ S_edge then 4 * M_h / Q ^ 2 else 0) +
          (∑ t ∈ Finset.range (T - 1), if t ∈ S_mid then D * (m : ℝ) else 0) := Finset.sum_add_distrib
      _ = (S_edge.card : ℝ) * (4 * M_h / Q ^ 2) + (S_mid.card : ℝ) * (D * (m : ℝ)) := by
          congr 1
          · rw [← Finset.sum_filter]
            have : (Finset.range (T - 1)).filter (· ∈ S_edge) = S_edge := by
              ext t; simp only [Finset.mem_filter, S_edge]; tauto
            rw [this]; simp
          · rw [← Finset.sum_filter]
            have : (Finset.range (T - 1)).filter (· ∈ S_mid) = S_mid := by
              ext t; simp only [Finset.mem_filter, S_mid]; tauto
            rw [this]; simp
      _ ≤ 1 * (4 * M_h / Q ^ 2) + (3 * Q) * D := by
          refine add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_edge) (by positivity)) ?_
          rw [mul_comm D (m : ℝ), ← mul_assoc]
          exact mul_le_mul_of_nonneg_right hcard_mid (by positivity)
      _ = _ := by ring
  have hlast : (if T = 0 then (0 : ℝ) else ‖W (T - 1)‖) ≤ 4 * M_h / Q ^ 2 := by
    split_ifs <;> [positivity; exact hW_pt (T - 1)]
  have hcomb : (if T = 0 then (0 : ℝ) else ‖W (T - 1)‖) + ∑ t ∈ Finset.range (T - 1), ‖W t - W (t + 1)‖ ≤
      8 * M_h / Q ^ 2 + 3 * Q * D := by
    have h4 : 4 * M_h / Q ^ 2 + 4 * M_h / Q ^ 2 = 8 * M_h / Q ^ 2 := by ring
    linarith
  refine hcomb.trans ?_
  dsimp [D]
  have h1 : 3 * Q * (16 * (M_h + 1) * (M_b + 1) * (2 * Real.pi + 1) *
      (1 + |(h : ℝ)| * M / Q + |(a : ℝ) * (h : ℝ)| / ((n₁ : ℝ) * Q)) / Q ^ 3) =
      48 * (M_h + 1) * (M_b + 1) * (2 * Real.pi + 1) *
      (1 + |(h : ℝ)| * M / Q + |(a : ℝ) * (h : ℝ)| / ((n₁ : ℝ) * Q)) / Q ^ 2 := by field_simp; ring
  rw [h1, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have ha1 : 0 ≤ |(h : ℝ)| * M / Q := by positivity
  have ha2 : 0 ≤ |(a : ℝ) * (h : ℝ)| / ((n₁ : ℝ) * Q) := by positivity
  have hp1 : 1 ≤ (M_b + 1) * (2 * Real.pi + 1) := by nlinarith [Real.pi_pos]
  have hp2 : 1 ≤ (M_b + 1) * (2 * Real.pi + 1) *
      (1 + |(h : ℝ)| * M / Q + |(a : ℝ) * (h : ℝ)| / ((n₁ : ℝ) * Q)) := by nlinarith
  nlinarith

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 8192 in
private lemma bfi_simple_inner_q
    {C_tv Q M : ℝ} {a h : ℤ} {e n₁ n₂ H₁ : ℕ}
    (hCtv : 0 < C_tv)
    (htv : ∀ (Q M : ℝ) (m n₁ : ℕ) (a h : ℤ),
      1 ≤ Q → 0 < M → 1 ≤ m → 1 ≤ n₁ →
      let T := ⌊3 * Q⌋₊ / m
      let W : ℕ → ℂ := fun t =>
        ((bumpFun (((m * (t + 1) : ℕ) : ℝ) / Q) / (((m * (t + 1) : ℕ) : ℝ) ^ 2) : ℝ) : ℂ) *
          bumpHat ((h : ℝ) * M / ((m * (t + 1) : ℕ) : ℝ)) *
          SwitchSqrt.eC (((a : ℝ) * (h : ℝ)) / ((n₁ : ℝ) * ((m * (t + 1) : ℕ) : ℝ)))
      ((if T = 0 then (0 : ℝ) else ‖W (T - 1)‖) +
        ∑ t ∈ Finset.range (T - 1), ‖W t - W (t + 1)‖) ≤
        C_tv * (1 + |(h : ℝ)| * M / Q + |(a : ℝ) * (h : ℝ)| / ((n₁ : ℝ) * Q)) / Q ^ 2)
    (ha : a ≠ 0) (hQ1 : 1 ≤ Q) (hMpos : 0 < M) (he1 : 1 ≤ e) (hn1_1 : 1 ≤ n₁) (hn2_1 : 1 ≤ n₂)
    (hh : h ∈ (Finset.Icc (-(H₁ : ℤ)) (H₁ : ℤ)).erase 0) :
    ‖∑ q ∈ (Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q (a.natAbs * n₁ * n₂)),
        ((bumpFun ((q : ℝ) / Q) / ((q : ℝ) * ((q * e).totient : ℝ)) : ℝ) : ℂ) *
          bumpHat ((h : ℝ) * M / (q : ℝ)) *
          SwitchSqrt.eC (((a : ℝ) * (h : ℝ) * ((((n₁ : ZMod q)⁻¹).val : ℕ) : ℝ)) / (q : ℝ))‖ ≤
      ((1 / (e.totient : ℝ)) *
        (C_tv * (1 + (H₁ : ℝ) * M / Q + max 1 (a.natAbs : ℝ) * (H₁ : ℝ) / ((n₁ : ℝ) * Q)) / Q ^ 2)) *
        (2 * (1 + Real.log (⌊3 * Q⌋₊ : ℝ)) ^ 2) * ((a.natAbs * n₂).divisors.card : ℝ) *
        (((n₁.divisors.card : ℝ) * (Nat.gcd (a * h).natAbs n₁ : ℝ)) * (3 * Q / (n₁ : ℝ)) +
          (n₁.divisors.card : ℝ) * Real.sqrt ((Nat.gcd (a * h).natAbs n₁ : ℝ) * (n₁ : ℝ)) *
            (3 * Q / (n₁ : ℝ) + 2 * (Real.log (n₁ : ℝ) + 2))) := by
  have hQpos : 0 < Q := by linarith
  have ha_pos : 1 ≤ a.natAbs := Int.natAbs_pos.mpr ha
  have h3Q1 : 1 ≤ ⌊3 * Q⌋₊ := Nat.le_floor (by norm_cast; linarith)
  let A_abs : ℝ := max 1 (a.natAbs : ℝ)
  let : NeZero n₁ := ⟨by omega⟩
  set Dset : Finset ℕ := (Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun d => Squarefree d ∧ Nat.Coprime d e ∧ Nat.Coprime d n₁)
  set Gset : Finset ℕ := (a.natAbs * n₂).divisors.filter (fun g => Nat.Coprime g n₁)
  have hmu_div : ∀ k : ℕ, 1 ≤ k →
      (∑ g ∈ k.divisors, ArithmeticFunction.moebius g) = if k = 1 then 1 else 0 := by
    intro k hk
    have hconv := congrArg (fun g : ArithmeticFunction ℤ => g k) ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (f := fun d e =>
      ArithmeticFunction.moebius d * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) e)] at hconv
    have hsimp : (∑ d ∈ k.divisors,
        ArithmeticFunction.moebius d * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) (k / d)) =
        ∑ d ∈ k.divisors, ArithmeticFunction.moebius d := by
      apply Finset.sum_congr rfl; intro d hd
      have hne : k / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd))
        (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero (by omega) (Nat.dvd_of_mem_divisors hd)))).ne'
      simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hne]
    rw [hsimp, ArithmeticFunction.one_apply] at hconv; exact hconv
  have hswap_dg :
      (∑ q ∈ (Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q (a.natAbs * n₁ * n₂)),
          ((bumpFun ((q : ℝ) / Q) / ((q : ℝ) * ((q * e).totient : ℝ)) : ℝ) : ℂ) *
            bumpHat ((h : ℝ) * M / (q : ℝ)) *
            SwitchSqrt.eC (((a : ℝ) * (h : ℝ) * ((((n₁ : ZMod q)⁻¹).val : ℕ) : ℝ)) / (q : ℝ))) =
      ((1 / (e.totient : ℝ) : ℝ) : ℂ) *
        ∑ d ∈ Dset, ((1 / (d.totient : ℝ) : ℝ) : ℂ) *
          ∑ g ∈ Gset, (ArithmeticFunction.moebius g : ℂ) *
            ∑ q ∈ (Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q n₁ ∧ Nat.lcm d g ∣ q),
              ((bumpFun ((q : ℝ) / Q) / ((q : ℝ) ^ 2) : ℝ) : ℂ) *
                bumpHat ((h : ℝ) * M / (q : ℝ)) *
                SwitchSqrt.eC (((a : ℝ) * (h : ℝ)) / ((n₁ : ℝ) * (q : ℝ))) *
                SwitchSqrt.eC ((((-(a * h) : ℤ) : ℝ) * ((((q : ZMod n₁)⁻¹).val : ℕ) : ℝ)) / (n₁ : ℝ)) := by
    have hcop_iff : ∀ q : ℕ, Nat.Coprime q (a.natAbs * n₁ * n₂) ↔
        Nat.Coprime q n₁ ∧ Nat.Coprime q (a.natAbs * n₂) := by
      intro q; rw [show a.natAbs * n₁ * n₂ = n₁ * (a.natAbs * n₂) by ring, Nat.coprime_mul_iff_right]
    have hterm_q : ∀ q ∈ (Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q n₁),
        (if Nat.Coprime q (a.natAbs * n₂) then
          ((bumpFun ((q : ℝ) / Q) / ((q : ℝ) * ((q * e).totient : ℝ)) : ℝ) : ℂ) *
            bumpHat ((h : ℝ) * M / (q : ℝ)) *
            SwitchSqrt.eC (((a : ℝ) * (h : ℝ) * ((((n₁ : ZMod q)⁻¹).val : ℕ) : ℝ)) / (q : ℝ))
         else 0) =
        ((1 / (e.totient : ℝ) : ℝ) : ℂ) *
          ∑ d ∈ Dset, ((1 / (d.totient : ℝ) : ℝ) : ℂ) *
            ∑ g ∈ Gset, (ArithmeticFunction.moebius g : ℂ) *
              if Nat.lcm d g ∣ q then
                ((bumpFun ((q : ℝ) / Q) / ((q : ℝ) ^ 2) : ℝ) : ℂ) *
                  bumpHat ((h : ℝ) * M / (q : ℝ)) *
                  SwitchSqrt.eC (((a : ℝ) * (h : ℝ)) / ((n₁ : ℝ) * (q : ℝ))) *
                  SwitchSqrt.eC ((((-(a * h) : ℤ) : ℝ) * ((((q : ZMod n₁)⁻¹).val : ℕ) : ℝ)) / (n₁ : ℝ))
              else 0 := by
      intro q hq
      have hqI := (Finset.mem_filter.mp hq).1
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hqI).1
      have hq3Q : q ≤ ⌊3 * Q⌋₊ := (Finset.mem_Icc.mp hqI).2
      have hqcop : Nat.Coprime q n₁ := (Finset.mem_filter.mp hq).2
      let : NeZero q := ⟨by omega⟩
      have hbez := SwitchSqrt.bezout_reciprocity_eC hn1_1 hq1 hqcop.symm (a * h)
      have hbez' : SwitchSqrt.eC (((a : ℝ) * (h : ℝ) * ((((n₁ : ZMod q)⁻¹).val : ℕ) : ℝ)) / (q : ℝ)) =
          SwitchSqrt.eC ((((-(a * h) : ℤ) : ℝ) * ((((q : ZMod n₁)⁻¹).val : ℕ) : ℝ)) / (n₁ : ℝ)) *
            SwitchSqrt.eC (((a : ℝ) * (h : ℝ)) / ((n₁ : ℝ) * (q : ℝ))) := by
        simpa [Int.cast_mul, Int.cast_neg] using hbez
      have htot : (1 : ℝ) / ((q : ℝ) * ((q * e).totient : ℝ)) =
          (1 / (e.totient : ℝ)) * (1 / (q : ℝ) ^ 2) *
            ∑ d ∈ Dset.filter (fun d => d ∣ q), (1 : ℝ) / (d.totient : ℝ) := by
        have hexp := totient_inv_mul_expand hq1 he1
        have hdset_eq : Dset.filter (fun d => d ∣ q) = q.divisors.filter (fun d => Squarefree d ∧ Nat.Coprime d e) := by
          ext d; simp only [Dset, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
          constructor
          · rintro ⟨⟨_, hsf, hce, _⟩, hdq⟩; exact ⟨⟨hdq, by omega⟩, hsf, hce⟩
          · rintro ⟨⟨hdq, _⟩, hsf, hce⟩
            exact ⟨⟨⟨Nat.pos_of_dvd_of_pos hdq (by omega), (Nat.le_of_dvd (by omega) hdq).trans hq3Q⟩,
              hsf, hce, hqcop.coprime_dvd_left hdq⟩, hdq⟩
        rw [hdset_eq]
        have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
        have hepos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he1
        have hphie : (0 : ℝ) < (e.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr he1
        have hphiqe : (0 : ℝ) < ((q * e).totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos hq1 he1)
        have hsum_eq : ∑ d ∈ q.divisors.filter (fun d => Squarefree d ∧ Nat.Coprime d e), (1 : ℝ) / (d.totient : ℝ) =
            (((q * e : ℕ) : ℝ) / ((q * e).totient : ℝ)) / ((e : ℝ) / (e.totient : ℝ)) := by
          rw [hexp, mul_div_cancel_left₀ _ (div_ne_zero hepos.ne' hphie.ne')]
        rw [hsum_eq]; push_cast; field_simp
      have hmob : (∑ g ∈ Gset.filter (fun g => g ∣ q), (ArithmeticFunction.moebius g : ℂ)) =
          if Nat.Coprime q (a.natAbs * n₂) then 1 else 0 := by
        have hgeq : Gset.filter (fun g => g ∣ q) = (Nat.gcd q (a.natAbs * n₂)).divisors := by
          ext g; simp only [Gset, Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
          have han2_ne : a.natAbs * n₂ ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
          exact ⟨fun ⟨⟨⟨hga, _⟩, _⟩, hgq⟩ => ⟨⟨hgq, hga⟩, Nat.gcd_ne_zero_right han2_ne⟩,
            fun ⟨⟨hgq, hga⟩, _⟩ => ⟨⟨⟨hga, han2_ne⟩, hqcop.coprime_dvd_left hgq⟩, hgq⟩⟩
        rw [hgeq]
        have h0 := hmu_div (Nat.gcd q (a.natAbs * n₂)) (Nat.gcd_pos_of_pos_left _ (by omega))
        have hcast : (∑ g ∈ (Nat.gcd q (a.natAbs * n₂)).divisors, (ArithmeticFunction.moebius g : ℂ)) =
            ((∑ g ∈ (Nat.gcd q (a.natAbs * n₂)).divisors, ArithmeticFunction.moebius g : ℤ) : ℂ) := by push_cast; rfl
        rw [hcast, h0]; unfold Nat.Coprime; split_ifs <;> simp
      set val : ℂ := ((bumpFun ((q : ℝ) / Q) / ((q : ℝ) ^ 2) : ℝ) : ℂ) *
        bumpHat ((h : ℝ) * M / (q : ℝ)) *
        SwitchSqrt.eC (((a : ℝ) * (h : ℝ)) / ((n₁ : ℝ) * (q : ℝ))) *
        SwitchSqrt.eC ((((-(a * h) : ℤ) : ℝ) * ((((q : ZMod n₁)⁻¹).val : ℕ) : ℝ)) / (n₁ : ℝ))
      have hrhs : ((1 / (e.totient : ℝ) : ℝ) : ℂ) *
          ∑ d ∈ Dset, ((1 / (d.totient : ℝ) : ℝ) : ℂ) *
            ∑ g ∈ Gset, (ArithmeticFunction.moebius g : ℂ) * (if Nat.lcm d g ∣ q then val else 0) =
          ((1 / (e.totient : ℝ) : ℝ) : ℂ) *
            (∑ d ∈ Dset.filter (fun d => d ∣ q), ((1 / (d.totient : ℝ) : ℝ) : ℂ)) *
            (∑ g ∈ Gset.filter (fun g => g ∣ q), (ArithmeticFunction.moebius g : ℂ)) * val := by
        have h1 : ∀ d ∈ Dset,
            ((1 / (d.totient : ℝ) : ℝ) : ℂ) *
              ∑ g ∈ Gset, (ArithmeticFunction.moebius g : ℂ) * (if Nat.lcm d g ∣ q then val else 0) =
            (if d ∣ q then ((1 / (d.totient : ℝ) : ℝ) : ℂ) else 0) *
              ((∑ g ∈ Gset.filter (fun g => g ∣ q), (ArithmeticFunction.moebius g : ℂ)) * val) := by
          intro d _
          by_cases hdq : d ∣ q
          · simp only [hdq, ↓reduceIte, Finset.sum_filter, Finset.sum_mul, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro g _
            simp only [Nat.lcm_dvd_iff, hdq, true_and]
            split_ifs <;> ring
          · simp only [hdq, ↓reduceIte, zero_mul, Finset.mul_sum]
            apply Finset.sum_eq_zero; intro g _
            simp only [Nat.lcm_dvd_iff, hdq, false_and, ↓reduceIte, mul_zero]
        rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, ← Finset.sum_filter]; ring
      rw [hrhs, hmob]
      by_cases hcop2 : Nat.Coprime q (a.natAbs * n₂)
      · simp only [eq_true hcop2, ↓reduceIte, mul_one]
        have htotR : bumpFun ((q : ℝ) / Q) / ((q : ℝ) * ((q * e).totient : ℝ)) =
            (1 / (e.totient : ℝ)) * (∑ d ∈ Dset.filter (fun d => d ∣ q), (1 : ℝ) / (d.totient : ℝ)) *
              (bumpFun ((q : ℝ) / Q) / ((q : ℝ) ^ 2)) := by
          rw [div_eq_mul_inv, show ((q : ℝ) * ((q * e).totient : ℝ))⁻¹ = 1 / ((q : ℝ) * ((q * e).totient : ℝ)) by rw [one_div],
            htot]; ring
        have htotC : ((bumpFun ((q : ℝ) / Q) / ((q : ℝ) * ((q * e).totient : ℝ)) : ℝ) : ℂ) =
            ((1 / (e.totient : ℝ) : ℝ) : ℂ) *
              (∑ d ∈ Dset.filter (fun d => d ∣ q), ((1 / (d.totient : ℝ) : ℝ) : ℂ)) *
              ((bumpFun ((q : ℝ) / Q) / ((q : ℝ) ^ 2) : ℝ) : ℂ) := by
          have h := congrArg (fun r : ℝ => (r : ℂ)) htotR
          simpa only [Complex.ofReal_mul, Complex.ofReal_sum] using h
        rw [hbez', htotC]; dsimp [val]; ring
      · simp only [eq_false hcop2, ↓reduceIte, mul_zero, zero_mul]
    have hfil_eq : (Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q (a.natAbs * n₁ * n₂)) =
        ((Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q n₁)).filter (fun q => Nat.Coprime q (a.natAbs * n₂)) := by
      ext q; simp only [Finset.mem_filter, hcop_iff]; tauto
    rw [hfil_eq, Finset.sum_filter, Finset.sum_congr rfl hterm_q, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro d _
    rw [← Finset.mul_sum]; congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro g _
    rw [← Finset.mul_sum]; congr 1
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext q; simp only [Finset.mem_filter]; tauto
  rw [hswap_dg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hdg_bound : ∀ d ∈ Dset, ∀ g ∈ Gset,
      ‖∑ q ∈ (Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q n₁ ∧ Nat.lcm d g ∣ q),
          ((bumpFun ((q : ℝ) / Q) / ((q : ℝ) ^ 2) : ℝ) : ℂ) *
            bumpHat ((h : ℝ) * M / (q : ℝ)) *
            SwitchSqrt.eC (((a : ℝ) * (h : ℝ)) / ((n₁ : ℝ) * (q : ℝ))) *
            SwitchSqrt.eC ((((-(a * h) : ℤ) : ℝ) * ((((q : ZMod n₁)⁻¹).val : ℕ) : ℝ)) / (n₁ : ℝ))‖ ≤
        (C_tv * (1 + (H₁ : ℝ) * M / Q + A_abs * (H₁ : ℝ) / ((n₁ : ℝ) * Q)) / Q ^ 2) *
          (((n₁.divisors.card : ℝ) * (Nat.gcd (a * h).natAbs n₁ : ℝ)) * (3 * Q / (n₁ : ℝ)) +
            (n₁.divisors.card : ℝ) * Real.sqrt ((Nat.gcd (a * h).natAbs n₁ : ℝ) * (n₁ : ℝ)) *
              (3 * Q / (n₁ : ℝ) + 2 * (Real.log (n₁ : ℝ) + 2))) := by
    intro d hd g hg
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    have hg1 : 1 ≤ g := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hg).1)
      (Nat.mul_pos ha_pos hn2_1)
    have hdn1 : Nat.Coprime d n₁ := (Finset.mem_filter.mp hd).2.2.2
    have hgn1 : Nat.Coprime g n₁ := (Finset.mem_filter.mp hg).2
    set m : ℕ := Nat.lcm d g
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
    have hmn1 : Nat.Coprime m n₁ :=
      (hdn1.mul_left hgn1).coprime_dvd_left (Nat.lcm_dvd (dvd_mul_right d g) (dvd_mul_left g d))
    set T : ℕ := ⌊3 * Q⌋₊ / m
    let W : ℕ → ℂ := fun t =>
      ((bumpFun (((m * (t + 1) : ℕ) : ℝ) / Q) / (((m * (t + 1) : ℕ) : ℝ) ^ 2) : ℝ) : ℂ) *
        bumpHat ((h : ℝ) * M / ((m * (t + 1) : ℕ) : ℝ)) *
        SwitchSqrt.eC (((a : ℝ) * (h : ℝ)) / ((n₁ : ℝ) * ((m * (t + 1) : ℕ) : ℝ)))
    let f : ℕ → ℂ := fun t =>
      if IsUnit (((m : ℤ) * (t : ℤ) + (m : ℤ) : ℤ) : ZMod n₁) then
        SwitchSqrt.eC ((((-(a * h) : ℤ) : ℝ) * (((((m : ℤ) * (t : ℤ) + (m : ℤ) : ℤ) : ZMod n₁)⁻¹).val : ℝ)) / (n₁ : ℝ))
      else 0
    have hq_bij : (∑ q ∈ (Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q n₁ ∧ m ∣ q),
          ((bumpFun ((q : ℝ) / Q) / ((q : ℝ) ^ 2) : ℝ) : ℂ) *
            bumpHat ((h : ℝ) * M / (q : ℝ)) *
            SwitchSqrt.eC (((a : ℝ) * (h : ℝ)) / ((n₁ : ℝ) * (q : ℝ))) *
            SwitchSqrt.eC ((((-(a * h) : ℤ) : ℝ) * ((((q : ZMod n₁)⁻¹).val : ℕ) : ℝ)) / (n₁ : ℝ))) =
        ∑ t ∈ Finset.range T, W t * f t := by
      rw [show (∑ t ∈ Finset.range T, W t * f t) =
            ∑ t ∈ (Finset.range T).filter (fun t : ℕ => IsUnit (((m : ℤ) * (t : ℤ) + (m : ℤ) : ℤ) : ZMod n₁)),
              W t * SwitchSqrt.eC ((((-(a * h) : ℤ) : ℝ) * (((((m : ℤ) * (t : ℤ) + (m : ℤ) : ℤ) : ZMod n₁)⁻¹).val : ℝ)) / (n₁ : ℝ)) by
          rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro t _; dsimp [f]; split_ifs <;> ring]
      refine Finset.sum_bij (fun q _ => q / m - 1) ?_ ?_ ?_ ?_
      · intro q hq
        obtain ⟨hqI, hqcop, hmq⟩ := Finset.mem_filter.mp hq
        have hq1 := (Finset.mem_Icc.mp hqI).1
        have hq3Q := (Finset.mem_Icc.mp hqI).2
        have hdiv1 : 1 ≤ q / m := Nat.div_pos (Nat.le_of_dvd (by omega) hmq) hm1
        have hdiv_le : q / m ≤ T := Nat.div_le_div_right hq3Q
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
        have hcast : (((m : ℤ) * ((q / m - 1 : ℕ) : ℤ) + (m : ℤ) : ℤ) : ZMod n₁) = (q : ZMod n₁) := by
          have hnat : m * (q / m - 1) + m = q := by
            calc m * (q / m - 1) + m = m * (q / m - 1 + 1) := by ring
              _ = m * (q / m) := by rw [Nat.sub_add_cancel hdiv1]
              _ = q := Nat.mul_div_cancel' hmq
          have hint : (m : ℤ) * ((q / m - 1 : ℕ) : ℤ) + (m : ℤ) = (q : ℤ) := by exact_mod_cast hnat
          rw [hint, Int.cast_natCast]
        rw [hcast]; exact (ZMod.isUnit_iff_coprime q n₁).mpr hqcop
      · intro q₁ hq₁ q₂ hq₂ heq
        have h1 := (Finset.mem_filter.mp hq₁).2.2
        have h2 := (Finset.mem_filter.mp hq₂).2.2
        have hd1' : 1 ≤ q₁ / m := Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp (Finset.mem_filter.mp hq₁).1).1 h1) hm1
        have hd2' : 1 ≤ q₂ / m := Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp (Finset.mem_filter.mp hq₂).1).1 h2) hm1
        have hqeq : q₁ / m = q₂ / m := by omega
        rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, hqeq]
      · intro t ht
        obtain ⟨htR, htu⟩ := Finset.mem_filter.mp ht
        have htlt : t < T := Finset.mem_range.mp htR
        refine ⟨m * (t + 1), Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, ?_⟩, ?_, dvd_mul_right m (t + 1)⟩, ?_⟩
        · exact (Nat.mul_le_mul_left m (by omega : t + 1 ≤ T)).trans (Nat.mul_div_le _ m)
        · have hcast : (((m : ℤ) * (t : ℤ) + (m : ℤ) : ℤ) : ZMod n₁) = ((m * (t + 1) : ℕ) : ZMod n₁) := by
            have hint : (m : ℤ) * (t : ℤ) + (m : ℤ) = ((m * (t + 1) : ℕ) : ℤ) := by push_cast; ring
            rw [hint, Int.cast_natCast]
          rw [hcast] at htu
          exact (ZMod.isUnit_iff_coprime (m * (t + 1)) n₁).mp htu
        · rw [Nat.mul_div_cancel_left (t + 1) hm1]; omega
      · intro q hq
        have hmq := (Finset.mem_filter.mp hq).2.2
        have hdiv1 : 1 ≤ q / m := Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1 hmq) hm1
        have hmul : m * (q / m - 1 + 1) = q := by rw [Nat.sub_add_cancel hdiv1, Nat.mul_div_cancel' hmq]
        have hcast : (((m : ℤ) * ((q / m - 1 : ℕ) : ℤ) + (m : ℤ) : ℤ) : ZMod n₁) = (q : ZMod n₁) := by
          have hint : (m : ℤ) * ((q / m - 1 : ℕ) : ℤ) + (m : ℤ) = (q : ℤ) := by
            have h1 : m * (q / m - 1) + m = m * (q / m - 1 + 1) := by ring
            rw [hmul] at h1; exact_mod_cast h1
          rw [hint, Int.cast_natCast]
        dsimp [W]; rw [hmul, hcast]
    rw [hq_bij]
    set B_klo : ℝ := ((n₁.divisors.card : ℝ) * (Nat.gcd (a * h).natAbs n₁ : ℝ)) * (3 * Q / (n₁ : ℝ)) +
      (n₁.divisors.card : ℝ) * Real.sqrt ((Nat.gcd (a * h).natAbs n₁ : ℝ) * (n₁ : ℝ)) *
        (3 * Q / (n₁ : ℝ) + 2 * (Real.log (n₁ : ℝ) + 2))
    have hprefix : ∀ U : ℕ, U ≤ T → ‖∑ t ∈ Finset.range U, f t‖ ≤ B_klo := by
      intro U hUT
      have hf_eq : (∑ t ∈ Finset.range U, f t) =
          ∑ t ∈ (Finset.range U).filter (fun t : ℕ => IsUnit (((m : ℤ) * (t : ℤ) + (m : ℤ) : ℤ) : ZMod n₁)),
            SwitchSqrt.eC ((0 : ℝ) * (t : ℝ)) *
              SwitchSqrt.eC ((((-(a * h) : ℤ) : ℝ) * (((((m : ℤ) * (t : ℤ) + (m : ℤ) : ℤ) : ZMod n₁)⁻¹).val : ℝ)) / (n₁ : ℝ)) := by
        rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro t _
        dsimp [f]; split_ifs <;> simp [SwitchSqrt.eC]
      rw [hf_eq]
      have hkl := SwitchSqrt.incomplete_kloosterman_ap_bound n₁ U m (m : ℤ) (-(a * h)) 0 hmn1
      rw [Int.natAbs_neg] at hkl
      have hU_le : (U : ℝ) ≤ 3 * Q :=
        (Nat.cast_le.mpr (hUT.trans (Nat.div_le_self _ m))).trans (Nat.floor_le (by positivity))
      have hUn : (U : ℝ) / (n₁ : ℝ) ≤ 3 * Q / (n₁ : ℝ) := div_le_div_of_nonneg_right hU_le (Nat.cast_nonneg _)
      refine hkl.trans ?_
      dsimp [B_klo]
      refine add_le_add ?_ (mul_le_mul_of_nonneg_left (add_le_add hUn le_rfl) (by positivity))
      calc ((U : ℝ) / (n₁ : ℝ)) * (n₁.divisors.card : ℝ) * (Nat.gcd (a * h).natAbs n₁ : ℝ)
          = ((n₁.divisors.card : ℝ) * (Nat.gcd (a * h).natAbs n₁ : ℝ)) * ((U : ℝ) / (n₁ : ℝ)) := by ring
        _ ≤ ((n₁.divisors.card : ℝ) * (Nat.gcd (a * h).natAbs n₁ : ℝ)) * (3 * Q / (n₁ : ℝ)) :=
            mul_le_mul_of_nonneg_left hUn (by positivity)
    have habel := abel_range_complex_norm_le T W f hprefix
    have htv_bd := htv Q M m n₁ a h hQ1 hMpos hm1 hn1_1
    have hh_abs : |(h : ℝ)| ≤ (H₁ : ℝ) := by
      have h1 := Finset.mem_Icc.mp (Finset.mem_erase.mp hh).2
      exact abs_le.mpr ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
    have ha_le : |(a : ℝ)| ≤ A_abs := by
      have : |(a : ℝ)| = (a.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
      rw [this]; exact le_max_right 1 _
    have htv_clean : ((if T = 0 then (0 : ℝ) else ‖W (T - 1)‖) + ∑ t ∈ Finset.range (T - 1), ‖W t - W (t + 1)‖) ≤
        C_tv * (1 + (H₁ : ℝ) * M / Q + A_abs * (H₁ : ℝ) / ((n₁ : ℝ) * Q)) / Q ^ 2 := by
      refine htv_bd.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hCtv.le) (by positivity))
      have h1 : |(h : ℝ)| * M / Q ≤ (H₁ : ℝ) * M / Q :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hh_abs hMpos.le) hQpos.le
      have h2 : |(a : ℝ) * (h : ℝ)| / ((n₁ : ℝ) * Q) ≤ A_abs * (H₁ : ℝ) / ((n₁ : ℝ) * Q) := by
        rw [abs_mul]; exact div_le_div_of_nonneg_right (mul_le_mul ha_le hh_abs (abs_nonneg _) (by positivity)) (by positivity)
      linarith
    exact habel.trans (mul_le_mul_of_nonneg_right htv_clean (by positivity))
  have hD_sum : (∑ d ∈ Dset, (1 : ℝ) / (d.totient : ℝ)) ≤ 2 * (1 + Real.log (⌊3 * Q⌋₊ : ℝ)) ^ 2 := by
    have hsub : Dset ⊆ Finset.Icc 1 ⌊3 * Q⌋₊ := Finset.filter_subset _ _
    calc (∑ d ∈ Dset, (1 : ℝ) / (d.totient : ℝ))
        ≤ ∑ d ∈ Finset.Icc 1 ⌊3 * Q⌋₊, ((d.divisors.card : ℝ) ^ (0 : ℝ)) / (d.totient : ℝ) :=
          (Finset.sum_le_sum fun _ _ => by simp).trans
            (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
      _ ≤ 2 * (1 + Real.log (⌊3 * Q⌋₊ : ℝ)) ^ (2 ^ ⌈(0 : ℝ)⌉₊ + 1) := inv_totient_log h3Q1
      _ = 2 * (1 + Real.log (⌊3 * Q⌋₊ : ℝ)) ^ 2 := by simp
  have hG_sum : (∑ g ∈ Gset, ‖(ArithmeticFunction.moebius g : ℂ)‖) ≤ ((a.natAbs * n₂).divisors.card : ℝ) := by
    calc (∑ g ∈ Gset, ‖(ArithmeticFunction.moebius g : ℂ)‖)
        ≤ ∑ _g ∈ Gset, (1 : ℝ) := by
          apply Finset.sum_le_sum; intro g _
          by_cases hsf : Squarefree g
          · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]; simp
          · simp [ArithmeticFunction.moebius, hsf]
      _ = (Gset.card : ℝ) := by simp
      _ ≤ ((a.natAbs * n₂).divisors.card : ℝ) := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  set B_dg : ℝ := (C_tv * (1 + (H₁ : ℝ) * M / Q + A_abs * (H₁ : ℝ) / ((n₁ : ℝ) * Q)) / Q ^ 2) *
    (((n₁.divisors.card : ℝ) * (Nat.gcd (a * h).natAbs n₁ : ℝ)) * (3 * Q / (n₁ : ℝ)) +
      (n₁.divisors.card : ℝ) * Real.sqrt ((Nat.gcd (a * h).natAbs n₁ : ℝ) * (n₁ : ℝ)) *
        (3 * Q / (n₁ : ℝ) + 2 * (Real.log (n₁ : ℝ) + 2)))
  have hsum_dg : ‖∑ d ∈ Dset, ((1 / (d.totient : ℝ) : ℝ) : ℂ) *
        ∑ g ∈ Gset, (ArithmeticFunction.moebius g : ℂ) *
          ∑ q ∈ (Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q n₁ ∧ Nat.lcm d g ∣ q),
            ((bumpFun ((q : ℝ) / Q) / ((q : ℝ) ^ 2) : ℝ) : ℂ) *
              bumpHat ((h : ℝ) * M / (q : ℝ)) *
              SwitchSqrt.eC (((a : ℝ) * (h : ℝ)) / ((n₁ : ℝ) * (q : ℝ))) *
              SwitchSqrt.eC ((((-(a * h) : ℤ) : ℝ) * ((((q : ZMod n₁)⁻¹).val : ℕ) : ℝ)) / (n₁ : ℝ))‖ ≤
      (2 * (1 + Real.log (⌊3 * Q⌋₊ : ℝ)) ^ 2) * ((a.natAbs * n₂).divisors.card : ℝ) * B_dg := by
    calc _ ≤ ∑ d ∈ Dset, (1 / (d.totient : ℝ)) * ∑ g ∈ Gset, ‖(ArithmeticFunction.moebius g : ℂ)‖ * B_dg := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
            refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun g hg => ?_)) (by positivity)
            rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hdg_bound d hd g hg) (norm_nonneg _)
      _ = (∑ d ∈ Dset, (1 : ℝ) / (d.totient : ℝ)) * (∑ g ∈ Gset, ‖(ArithmeticFunction.moebius g : ℂ)‖) * B_dg := by
          have h1 : (∑ d ∈ Dset, (1 / (d.totient : ℝ)) * ∑ g ∈ Gset, ‖(ArithmeticFunction.moebius g : ℂ)‖ * B_dg) =
              ∑ d ∈ Dset, (1 / (d.totient : ℝ)) * ((∑ g ∈ Gset, ‖(ArithmeticFunction.moebius g : ℂ)‖) * B_dg) := by
            apply Finset.sum_congr rfl; intro d _; rw [← Finset.sum_mul]
          rw [h1, ← Finset.sum_mul, mul_assoc]
      _ ≤ (2 * (1 + Real.log (⌊3 * Q⌋₊ : ℝ)) ^ 2) * ((a.natAbs * n₂).divisors.card : ℝ) * B_dg :=
          mul_le_mul_of_nonneg_right (mul_le_mul hD_sum hG_sum
            (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)) (by positivity)
  exact (mul_le_mul_of_nonneg_left hsum_dg (by positivity)).trans_eq (by dsimp [B_dg]; ring)

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 8192 in
private lemma bfi_simple_swap_e1
    (a : ℤ) (Q E M K L : ℝ) (H₁ : ℕ) (α : ℕ → ℂ) :
    tripleE1 a Q E M K L H₁ α =
      ∑ e ∈ sqfreeDyadic E,
        ∑ n₁ ∈ (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n₁ => Nat.Coprime n₁ e),
          ∑ n₂ ∈ (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n₂ => Nat.Coprime n₂ e),
            α n₁ * star (α n₂) *
              ∑ h ∈ (Finset.Icc (-(H₁ : ℤ)) (H₁ : ℤ)).erase 0,
                ∑ q ∈ (Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q (a.natAbs * n₁ * n₂)),
                  ((bumpFun ((q : ℝ) / Q) / ((q : ℝ) * ((q * e).totient : ℝ)) : ℝ) : ℂ) *
                    bumpHat ((h : ℝ) * M / (q : ℝ)) *
                    SwitchSqrt.eC (((a : ℝ) * (h : ℝ) * ((((n₁ : ZMod q)⁻¹).val : ℕ) : ℝ)) / (q : ℝ)) := by
  set I : Finset ℕ := Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊
  set Hset : Finset ℤ := (Finset.Icc (-(H₁ : ℤ)) (H₁ : ℤ)).erase 0
  unfold tripleE1
  apply Finset.sum_congr rfl; intro e _
  have hexp : ∀ q ∈ (Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs),
      ((bumpFun ((q : ℝ) / Q) / ((q : ℝ) * ((q * e).totient : ℝ)) : ℝ) : ℂ) *
        (∑ n₂ ∈ I.filter (fun n₂ => Nat.Coprime n₂ (q * e)), star (α n₂)) *
        (∑ n₁ ∈ I.filter (fun n₁ => Nat.Coprime n₁ (q * e)),
            α n₁ * ∑ h ∈ Hset, bumpHat ((h : ℝ) * M / (q : ℝ)) *
              SwitchSqrt.eC (((a : ℝ) * (h : ℝ) * ((((n₁ : ZMod q)⁻¹).val : ℕ) : ℝ)) / (q : ℝ))) =
      ∑ n₁ ∈ I.filter (fun n₁ => Nat.Coprime n₁ e),
        ∑ n₂ ∈ I.filter (fun n₂ => Nat.Coprime n₂ e),
          ∑ h ∈ Hset,
            if Nat.Coprime q n₁ ∧ Nat.Coprime q n₂ then
              α n₁ * star (α n₂) *
                (((bumpFun ((q : ℝ) / Q) / ((q : ℝ) * ((q * e).totient : ℝ)) : ℝ) : ℂ) *
                  bumpHat ((h : ℝ) * M / (q : ℝ)) *
                  SwitchSqrt.eC (((a : ℝ) * (h : ℝ) * ((((n₁ : ZMod q)⁻¹).val : ℕ) : ℝ)) / (q : ℝ)))
            else 0 := by
    intro q _
    set Ie := I.filter (fun n => Nat.Coprime n e)
    have hfil : I.filter (fun n => Nat.Coprime n (q * e)) = Ie.filter (fun n => Nat.Coprime q n) := by
      ext n; simp only [Ie, Finset.mem_filter, Nat.coprime_mul_iff_right, Nat.coprime_comm]; tauto
    rw [hfil]
    set Cq : ℂ := ((bumpFun ((q : ℝ) / Q) / ((q : ℝ) * ((q * e).totient : ℝ)) : ℝ) : ℂ)
    calc Cq * (∑ n₂ ∈ Ie.filter (fun n₂ => Nat.Coprime q n₂), star (α n₂)) *
            (∑ n₁ ∈ Ie.filter (fun n₁ => Nat.Coprime q n₁),
              α n₁ * ∑ h ∈ Hset, bumpHat ((h : ℝ) * M / (q : ℝ)) *
                SwitchSqrt.eC (((a : ℝ) * (h : ℝ) * ((((n₁ : ZMod q)⁻¹).val : ℕ) : ℝ)) / (q : ℝ)))
        = ∑ n₁ ∈ Ie, ∑ n₂ ∈ Ie,
            (if Nat.Coprime q n₁ then
              α n₁ * ∑ h ∈ Hset, bumpHat ((h : ℝ) * M / (q : ℝ)) *
                SwitchSqrt.eC (((a : ℝ) * (h : ℝ) * ((((n₁ : ZMod q)⁻¹).val : ℕ) : ℝ)) / (q : ℝ))
             else 0) *
            (Cq * (if Nat.Coprime q n₂ then star (α n₂) else 0)) := by
          rw [mul_comm (Cq * _), Finset.sum_filter (s := Ie), Finset.sum_filter (s := Ie), Finset.sum_mul]
          apply Finset.sum_congr rfl; intro n₁ _
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      _ = _ := by
          apply Finset.sum_congr rfl; intro n₁ _
          apply Finset.sum_congr rfl; intro n₂ _
          by_cases h1 : Nat.Coprime q n₁ <;> by_cases h2 : Nat.Coprime q n₂
          · simp only [eq_true h1, eq_true h2, and_self, ↓reduceIte, Finset.mul_sum, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro h _; ring
          · simp only [eq_true h1, eq_false h2, and_false, ↓reduceIte, mul_zero, Finset.sum_const_zero]
          · simp only [eq_false h1, eq_true h2, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero]
          · simp only [eq_false h1, eq_false h2, and_self, ↓reduceIte, zero_mul, Finset.sum_const_zero]
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro n₁ _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro n₂ _
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro h _
  rw [Finset.mul_sum]
  have hcop_iff : ∀ q : ℕ, Nat.Coprime q (a.natAbs * n₁ * n₂) ↔
      Nat.Coprime q a.natAbs ∧ (Nat.Coprime q n₁ ∧ Nat.Coprime q n₂) := by
    intro q; rw [Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]; tauto
  have hfil_eq : (Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q (a.natAbs * n₁ * n₂)) =
      ((Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs)).filter
        (fun q => Nat.Coprime q n₁ ∧ Nat.Coprime q n₂) := by
    ext q; simp only [Finset.mem_filter, hcop_iff]; tauto
  rw [hfil_eq, Finset.sum_filter (s := (Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs))]

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 8192 in
private lemma bfi_simple_gcd_sum {a : ℤ} (ha : a ≠ 0) {H₁ n₁ : ℕ} (hn1 : 1 ≤ n₁) :
    (∑ h ∈ (Finset.Icc (-(H₁ : ℤ)) (H₁ : ℤ)).erase 0, (Nat.gcd (a * h).natAbs n₁ : ℝ)) ≤
      2 * (max 1 (a.natAbs : ℝ)) * (H₁ : ℝ) * (n₁.divisors.card : ℝ) := by
  set A_abs : ℝ := max 1 (a.natAbs : ℝ)
  set Hset : Finset ℤ := (Finset.Icc (-(H₁ : ℤ)) (H₁ : ℤ)).erase 0
  have ha_pos : 1 ≤ a.natAbs := Int.natAbs_pos.mpr ha
  have h1 : ∀ h ∈ Hset, (Nat.gcd (a * h).natAbs n₁ : ℝ) ≤ A_abs * (Nat.gcd h.natAbs n₁ : ℝ) := by
    intro h _
    have hdvd : Nat.gcd (a * h).natAbs n₁ ∣ a.natAbs * Nat.gcd h.natAbs n₁ := by
      rw [Int.natAbs_mul, ← Nat.gcd_mul_left]
      exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (dvd_mul_left n₁ a.natAbs))
    have hle : Nat.gcd (a * h).natAbs n₁ ≤ a.natAbs * Nat.gcd h.natAbs n₁ :=
      Nat.le_of_dvd (Nat.mul_pos ha_pos (Nat.gcd_pos_of_pos_right _ (by omega))) hdvd
    exact (by exact_mod_cast hle : (Nat.gcd (a * h).natAbs n₁ : ℝ) ≤ (a.natAbs : ℝ) * (Nat.gcd h.natAbs n₁ : ℝ)).trans
      (mul_le_mul_of_nonneg_right (le_max_right 1 _) (Nat.cast_nonneg _))
  have h2 : (∑ h ∈ Hset, (Nat.gcd h.natAbs n₁ : ℝ)) ≤ 2 * (H₁ : ℝ) * (n₁.divisors.card : ℝ) := by
    have hsp : Hset = (Finset.Icc 1 H₁).image (fun k : ℕ => (k : ℤ)) ∪
        (Finset.Icc 1 H₁).image (fun k : ℕ => -(k : ℤ)) := by
      ext z; simp only [Hset, Finset.mem_erase, Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨hz0, hlo, hhi⟩
        by_cases hzpos : 0 < z
        · left; exact ⟨z.toNat, ⟨by omega, by omega⟩, Int.toNat_of_nonneg (by omega)⟩
        · right; exact ⟨(-z).toNat, ⟨by omega, by omega⟩, by have := Int.toNat_of_nonneg (show 0 ≤ -z by omega); omega⟩
      · rintro (⟨k, ⟨hk1, hkH⟩, rfl⟩ | ⟨k, ⟨hk1, hkH⟩, rfl⟩) <;> refine ⟨by omega, by omega, by omega⟩
    have hpair : (∑ h ∈ Hset, (Nat.gcd h.natAbs n₁ : ℝ)) = 2 * ∑ k ∈ Finset.Icc 1 H₁, (Nat.gcd k n₁ : ℝ) := by
      rw [hsp, Finset.sum_union (by
        rw [Finset.disjoint_left]; intro z hz1 hz2
        obtain ⟨k₁, hk1, rfl⟩ := Finset.mem_image.mp hz1
        obtain ⟨k₂, hk2, heq⟩ := Finset.mem_image.mp hz2
        have := (Finset.mem_Icc.mp hk1).1; have := (Finset.mem_Icc.mp hk2).1; omega),
        Finset.sum_image (g := fun k : ℕ => (k : ℤ)) (fun _ _ _ _ h => Int.ofNat.inj h),
        Finset.sum_image (g := fun k : ℕ => -(k : ℤ)) (fun _ _ _ _ h => Int.ofNat.inj (neg_inj.mp h))]
      simp only [Int.natAbs_natCast, Int.natAbs_neg, two_mul]
    rw [hpair]
    have hpos_sum : (∑ k ∈ Finset.Icc 1 H₁, (Nat.gcd k n₁ : ℝ)) ≤ (H₁ : ℝ) * (n₁.divisors.card : ℝ) := by
      have hstep : ∀ k ∈ Finset.Icc 1 H₁, (Nat.gcd k n₁ : ℝ) ≤
          ∑ δ ∈ n₁.divisors, if δ ∣ k then (δ : ℝ) else 0 := by
        intro k _
        have hmem : Nat.gcd k n₁ ∈ n₁.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right k n₁, by omega⟩
        have h1 := Finset.single_le_sum (f := fun δ => if δ ∣ k then (δ : ℝ) else 0)
          (fun _ _ => by split_ifs <;> positivity) hmem
        simpa only [Nat.gcd_dvd_left k n₁, ↓reduceIte] using h1
      calc _ ≤ ∑ k ∈ Finset.Icc 1 H₁, ∑ δ ∈ n₁.divisors, if δ ∣ k then (δ : ℝ) else 0 := Finset.sum_le_sum hstep
        _ = ∑ δ ∈ n₁.divisors, (δ : ℝ) * (((Finset.Icc 1 H₁).filter (fun k => δ ∣ k)).card : ℝ) := by
            rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro δ _; rw [← Finset.sum_filter]; simp [mul_comm]
        _ ≤ ∑ _δ ∈ n₁.divisors, (H₁ : ℝ) := by
            apply Finset.sum_le_sum; intro δ hδ
            have hδ1 : 1 ≤ δ := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hδ) (by omega)
            have hsub : (Finset.Icc 1 H₁).filter (fun k => δ ∣ k) ⊆ (Finset.Icc 1 (H₁ / δ)).image (fun j => δ * j) := by
              intro k hk
              obtain ⟨hkI, hδk⟩ := Finset.mem_filter.mp hk
              exact Finset.mem_image.mpr ⟨k / δ, Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp hkI).1 hδk) hδ1,
                Nat.div_le_div_right (Finset.mem_Icc.mp hkI).2⟩, Nat.mul_div_cancel' hδk⟩
            have hc : ((Finset.Icc 1 H₁).filter (fun k => δ ∣ k)).card ≤ H₁ / δ :=
              (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp [Nat.card_Icc]))
            calc (δ : ℝ) * (((Finset.Icc 1 H₁).filter (fun k => δ ∣ k)).card : ℝ)
                ≤ (δ : ℝ) * ((H₁ / δ : ℕ) : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (Nat.cast_nonneg _)
              _ ≤ (H₁ : ℝ) := by exact_mod_cast Nat.mul_div_le H₁ δ
        _ = (H₁ : ℝ) * (n₁.divisors.card : ℝ) := by simp [mul_comm]
    linarith
  calc _ ≤ ∑ h ∈ Hset, A_abs * (Nat.gcd h.natAbs n₁ : ℝ) := Finset.sum_le_sum h1
    _ = A_abs * ∑ h ∈ Hset, (Nat.gcd h.natAbs n₁ : ℝ) := by rw [← Finset.mul_sum]
    _ ≤ A_abs * (2 * (H₁ : ℝ) * (n₁.divisors.card : ℝ)) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 8192 in
private lemma bfi_simple_rpow_finish
    {ε c₁ c₂ C_tv C_d1 C_d2 C_l A_abs x Q K L M : ℝ}
    (hε : 0 < ε) (hε_le : ε ≤ 1 / 1000) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hCtv : 0 < C_tv) (hCd1 : 0 < C_d1) (hCd2_1 : 1 ≤ C_d2) (hCl_ge1 : 1 ≤ C_l) (hA_ge1 : 1 ≤ A_abs)
    (hx : 16 ≤ x) (hKLM_lo : c₁ * x ≤ K * L * M)
    (hQpos : 0 < Q) (hQ_hi : Q ≤ x ^ (11 / 21 : ℝ)) (hKLpos : 0 < K * L) (hKL_hi : K * L ≤ x ^ (3 / 5 + ε))
    (hMpos : 0 < M) :
    let W_outer : ℝ :=
      (C_d1 * (4 * (c₂ + 1) * x) ^ (ε / 500)) *
      (C_d1 * (4 * (c₂ + 1) * x) ^ (ε / 500) * C_d2 * (A_abs * 4 * (c₂ + 1) * x) ^ (ε / 500)) *
      (C_tv * ((2 + A_abs / c₁) * x ^ (ε / 100)) / Q ^ 2) *
      (2 * C_l ^ 2 * (3 * x) ^ (2 * (ε / 500))) *
      (2 * A_abs * ((Q / M) * x ^ (ε / 100))) *
      (3 * Q / (K * L) + Real.sqrt (4 * K * L) * (3 + 4 * C_l * (4 * (c₂ + 1) * x) ^ (ε / 500)))
    let C_main : ℝ := 10 ^ 8 * C_tv * C_d1 ^ 2 * C_d2 ^ 2 * C_l ^ 5 * A_abs ^ 4 *
      (1 / c₁ + c₂ + 1) ^ 4 * (16 * A_abs + 16 * c₂ + 16) ^ 4
    (2 * C_l ^ 2 * (2 * x) ^ (2 * (ε / 500))) * (4 * K * L) ^ 2 * W_outer ≤
      C_main * (K * L) ^ 2 / (Q * x ^ (ε / 4)) := by
  intro W_outer C_main
  have hx1 : 1 < x := by linarith
  have hxpos : 0 < x := by linarith
  have hinvM : 1 / M ≤ (K * L) / (c₁ * x) := by
    rw [div_le_div_iff₀ hMpos (by positivity), one_mul]; linarith
  have hbracket : (1 / M) * (3 * Q / (K * L) + Real.sqrt (4 * K * L) * (3 + 4 * C_l * (4 * (c₂ + 1) * x) ^ (ε / 500))) ≤
      (1 / c₁) * (3 + 2 * (3 + 4 * C_l * (4 * (c₂ + 1)) ^ (ε / 500))) * x ^ (-(1 / 20 : ℝ) + ε / 500) := by
    have h1 : (1 / M) * (3 * Q / (K * L)) ≤ (3 / c₁) * x ^ (-(1 / 20 : ℝ)) := by
      have hQ_pow : Q / x ≤ x ^ (-(1 / 20 : ℝ)) := by
        calc Q / x ≤ x ^ (11 / 21 : ℝ) / x ^ (1 : ℝ) := by
              rw [Real.rpow_one]; exact div_le_div_of_nonneg_right hQ_hi hxpos.le
          _ = x ^ ((11 / 21 : ℝ) - 1) := (Real.rpow_sub hxpos _ _).symm
          _ ≤ x ^ (-(1 / 20 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num)
      calc (1 / M) * (3 * Q / (K * L))
          ≤ ((K * L) / (c₁ * x)) * (3 * Q / (K * L)) := mul_le_mul_of_nonneg_right hinvM (by positivity)
        _ = (3 / c₁) * (Q / x) := by
            have hKLne : K * L ≠ 0 := hKLpos.ne'
            rw [show (K * L) / (c₁ * x) * (3 * Q / (K * L)) = (3 / c₁) * (Q / x) * ((K * L) / (K * L)) by ring,
              div_self hKLne, mul_one]
        _ ≤ (3 / c₁) * x ^ (-(1 / 20 : ℝ)) := mul_le_mul_of_nonneg_left hQ_pow (by positivity)
    have h2 : (1 / M) * Real.sqrt (4 * K * L) ≤ (2 / c₁) * x ^ (-(1 / 20 : ℝ)) := by
      have hsq : Real.sqrt (4 * K * L) = 2 * (K * L) ^ (1 / 2 : ℝ) := by
        rw [show 4 * K * L = 4 * (K * L) by ring, Real.sqrt_mul (by norm_num),
          show Real.sqrt 4 = 2 by norm_num, Real.sqrt_eq_rpow]
      have hKL32 : (K * L) * (K * L) ^ (1 / 2 : ℝ) ≤ x ^ (19 / 20 : ℝ) := by
        have h32 : (K * L) * (K * L) ^ (1 / 2 : ℝ) = (K * L) ^ (3 / 2 : ℝ) := by
          nth_rw 1 [← Real.rpow_one (K * L)]; rw [← Real.rpow_add hKLpos]; norm_num
        rw [h32]
        calc (K * L) ^ (3 / 2 : ℝ) ≤ (x ^ (3 / 5 + ε)) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow hKLpos.le hKL_hi (by norm_num)
          _ = x ^ ((3 / 5 + ε) * (3 / 2 : ℝ)) := (Real.rpow_mul hxpos.le _ _).symm
          _ ≤ x ^ (19 / 20 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
      calc (1 / M) * Real.sqrt (4 * K * L)
          ≤ ((K * L) / (c₁ * x)) * (2 * (K * L) ^ (1 / 2 : ℝ)) := by
            rw [hsq]; exact mul_le_mul_of_nonneg_right hinvM (by positivity)
        _ = (2 / c₁) * (((K * L) * (K * L) ^ (1 / 2 : ℝ)) / x) := by ring
        _ ≤ (2 / c₁) * (x ^ (19 / 20 : ℝ) / x ^ (1 : ℝ)) := by
            rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hKL32 hxpos.le) (by positivity)
        _ = (2 / c₁) * x ^ ((19 / 20 : ℝ) - 1) := by rw [← Real.rpow_sub hxpos]
        _ = (2 / c₁) * x ^ (-(1 / 20 : ℝ)) := by norm_num
    have hsplit_c : (4 * (c₂ + 1) * x) ^ (ε / 500) = (4 * (c₂ + 1)) ^ (ε / 500) * x ^ (ε / 500) :=
      Real.mul_rpow (by positivity) hxpos.le
    have hx_e500 : (1 : ℝ) ≤ x ^ (ε / 500) := Real.one_le_rpow hx1.le (by positivity)
    have h3 : 3 + 4 * C_l * (4 * (c₂ + 1) * x) ^ (ε / 500) ≤
        (3 + 4 * C_l * (4 * (c₂ + 1)) ^ (ε / 500)) * x ^ (ε / 500) := by rw [hsplit_c]; nlinarith
    have h1' : (3 / c₁) * x ^ (-(1 / 20 : ℝ)) ≤ (3 / c₁) * x ^ (-(1 / 20 : ℝ) + ε / 500) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)) (by positivity)
    have h2' : (1 / M) * (Real.sqrt (4 * K * L) * (3 + 4 * C_l * (4 * (c₂ + 1) * x) ^ (ε / 500))) ≤
        (2 / c₁) * (3 + 4 * C_l * (4 * (c₂ + 1)) ^ (ε / 500)) * x ^ (-(1 / 20 : ℝ) + ε / 500) := by
      calc _ = ((1 / M) * Real.sqrt (4 * K * L)) * (3 + 4 * C_l * (4 * (c₂ + 1) * x) ^ (ε / 500)) := by ring
        _ ≤ ((2 / c₁) * x ^ (-(1 / 20 : ℝ))) * ((3 + 4 * C_l * (4 * (c₂ + 1)) ^ (ε / 500)) * x ^ (ε / 500)) :=
            mul_le_mul h2 h3 (by positivity) (by positivity)
        _ = (2 / c₁) * (3 + 4 * C_l * (4 * (c₂ + 1)) ^ (ε / 500)) * (x ^ (-(1 / 20 : ℝ)) * x ^ (ε / 500)) := by ring
        _ = _ := by rw [← Real.rpow_add hxpos]
    rw [mul_add]
    exact (add_le_add (h1.trans h1') h2').trans_eq (by ring)
  have hpow_split : ∀ (r α : ℝ), 1 ≤ r → 0 ≤ α → α ≤ 1 → r ^ α ≤ r := fun r α hr _ hα1 =>
    (Real.rpow_le_rpow_of_exponent_le hr hα1).trans_eq (Real.rpow_one r)
  have h2x : (2 * x) ^ (2 * (ε / 500)) ≤ 2 * x ^ (2 * (ε / 500)) := by
    rw [Real.mul_rpow (by norm_num) hxpos.le]
    exact mul_le_mul_of_nonneg_right (hpow_split 2 _ (by norm_num) (by positivity) (by linarith)) (by positivity)
  have h3x : (3 * x) ^ (2 * (ε / 500)) ≤ 3 * x ^ (2 * (ε / 500)) := by
    rw [Real.mul_rpow (by norm_num) hxpos.le]
    exact mul_le_mul_of_nonneg_right (hpow_split 3 _ (by norm_num) (by positivity) (by linarith)) (by positivity)
  have h4cx : (4 * (c₂ + 1) * x) ^ (ε / 500) ≤ (4 * (c₂ + 1)) * x ^ (ε / 500) := by
    rw [Real.mul_rpow (by positivity) hxpos.le]
    exact mul_le_mul_of_nonneg_right (hpow_split (4 * (c₂ + 1)) _ (by linarith) (by positivity) (by linarith)) (by positivity)
  have hA4cx : (A_abs * 4 * (c₂ + 1) * x) ^ (ε / 500) ≤ (A_abs * 4 * (c₂ + 1)) * x ^ (ε / 500) := by
    rw [Real.mul_rpow (by positivity) hxpos.le]
    exact mul_le_mul_of_nonneg_right (hpow_split (A_abs * 4 * (c₂ + 1)) _ (by nlinarith) (by positivity) (by linarith)) (by positivity)
  have h4c_only : (4 * (c₂ + 1)) ^ (ε / 500) ≤ 4 * (c₂ + 1) :=
    hpow_split (4 * (c₂ + 1)) _ (by linarith) (by positivity) (by linarith)
  have hx_total : x ^ (2 * (ε / 500)) * x ^ (ε / 500) * x ^ (ε / 500) * x ^ (ε / 500) *
      x ^ (ε / 100) * x ^ (2 * (ε / 500)) * x ^ (ε / 100) * x ^ (-(1 / 20 : ℝ) + ε / 500) ≤
      1 / x ^ (ε / 4) := by
    rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos,
        ← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos,
        show 1 / x ^ (ε / 4) = x ^ (-(ε / 4)) by rw [one_div, Real.rpow_neg hxpos.le]]
    exact Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
  have hLHS_rew : (2 * C_l ^ 2 * (2 * x) ^ (2 * (ε / 500))) * (4 * K * L) ^ 2 * W_outer =
      ((2 * C_l ^ 2 * (2 * x) ^ (2 * (ε / 500))) * (C_d1 * (4 * (c₂ + 1) * x) ^ (ε / 500)) *
        (C_d1 * (4 * (c₂ + 1) * x) ^ (ε / 500) * C_d2 * (A_abs * 4 * (c₂ + 1) * x) ^ (ε / 500)) *
        (C_tv * ((2 + A_abs / c₁) * x ^ (ε / 100))) *
        (2 * C_l ^ 2 * (3 * x) ^ (2 * (ε / 500))) *
        (2 * A_abs * x ^ (ε / 100)) * 16) *
      ((1 / M) * (3 * Q / (K * L) + Real.sqrt (4 * K * L) * (3 + 4 * C_l * (4 * (c₂ + 1) * x) ^ (ε / 500)))) *
      ((K * L) ^ 2 / Q) := by dsimp [W_outer]; field_simp; ring
  rw [hLHS_rew]
  have hpref_bd :
      ((2 * C_l ^ 2 * (2 * x) ^ (2 * (ε / 500))) * (C_d1 * (4 * (c₂ + 1) * x) ^ (ε / 500)) *
        (C_d1 * (4 * (c₂ + 1) * x) ^ (ε / 500) * C_d2 * (A_abs * 4 * (c₂ + 1) * x) ^ (ε / 500)) *
        (C_tv * ((2 + A_abs / c₁) * x ^ (ε / 100))) *
        (2 * C_l ^ 2 * (3 * x) ^ (2 * (ε / 500))) *
        (2 * A_abs * x ^ (ε / 100)) * 16) *
      ((1 / M) * (3 * Q / (K * L) + Real.sqrt (4 * K * L) * (3 + 4 * C_l * (4 * (c₂ + 1) * x) ^ (ε / 500)))) ≤
      C_main * (1 / x ^ (ε / 4)) := by
    have hstep1 :
        ((2 * C_l ^ 2 * (2 * x) ^ (2 * (ε / 500))) * (C_d1 * (4 * (c₂ + 1) * x) ^ (ε / 500)) *
          (C_d1 * (4 * (c₂ + 1) * x) ^ (ε / 500) * C_d2 * (A_abs * 4 * (c₂ + 1) * x) ^ (ε / 500)) *
          (C_tv * ((2 + A_abs / c₁) * x ^ (ε / 100))) *
          (2 * C_l ^ 2 * (3 * x) ^ (2 * (ε / 500))) *
          (2 * A_abs * x ^ (ε / 100)) * 16) *
        ((1 / M) * (3 * Q / (K * L) + Real.sqrt (4 * K * L) * (3 + 4 * C_l * (4 * (c₂ + 1) * x) ^ (ε / 500)))) ≤
        ((2 * C_l ^ 2 * (2 * x ^ (2 * (ε / 500)))) * (C_d1 * ((4 * (c₂ + 1)) * x ^ (ε / 500))) *
          (C_d1 * ((4 * (c₂ + 1)) * x ^ (ε / 500)) * C_d2 * ((A_abs * 4 * (c₂ + 1)) * x ^ (ε / 500))) *
          (C_tv * ((2 + A_abs / c₁) * x ^ (ε / 100))) *
          (2 * C_l ^ 2 * (3 * x ^ (2 * (ε / 500)))) *
          (2 * A_abs * x ^ (ε / 100)) * 16) *
        ((1 / c₁) * (3 + 2 * (3 + 4 * C_l * (4 * (c₂ + 1)) ^ (ε / 500))) * x ^ (-(1 / 20 : ℝ) + ε / 500)) := by
      refine mul_le_mul ?_ hbracket (by positivity) (by positivity)
      have ha : 2 * C_l ^ 2 * (2 * x) ^ (2 * (ε / 500)) ≤ 2 * C_l ^ 2 * (2 * x ^ (2 * (ε / 500))) :=
        mul_le_mul_of_nonneg_left h2x (by positivity)
      have hb : C_d1 * (4 * (c₂ + 1) * x) ^ (ε / 500) ≤ C_d1 * ((4 * (c₂ + 1)) * x ^ (ε / 500)) :=
        mul_le_mul_of_nonneg_left h4cx hCd1.le
      have hc : C_d1 * (4 * (c₂ + 1) * x) ^ (ε / 500) * C_d2 * (A_abs * 4 * (c₂ + 1) * x) ^ (ε / 500) ≤
          C_d1 * ((4 * (c₂ + 1)) * x ^ (ε / 500)) * C_d2 * ((A_abs * 4 * (c₂ + 1)) * x ^ (ε / 500)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hb (by positivity)) hA4cx (by positivity) (by positivity)
      have hd : 2 * C_l ^ 2 * (3 * x) ^ (2 * (ε / 500)) ≤ 2 * C_l ^ 2 * (3 * x ^ (2 * (ε / 500))) :=
        mul_le_mul_of_nonneg_left h3x (by positivity)
      have habc := mul_le_mul (mul_le_mul ha hb (by positivity) (by positivity)) hc (by positivity) (by positivity)
      have habcd := mul_le_mul (mul_le_mul_of_nonneg_right habc (show 0 ≤ C_tv * ((2 + A_abs / c₁) * x ^ (ε / 100)) by positivity)) hd (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right habcd (show 0 ≤ 2 * A_abs * x ^ (ε / 100) by positivity)) (by norm_num : (0 : ℝ) ≤ 16)
    refine hstep1.trans ?_
    have hconst_le :
        (2 * C_l ^ 2 * 2) * (C_d1 * (4 * (c₂ + 1))) *
          (C_d1 * (4 * (c₂ + 1)) * C_d2 * (A_abs * 4 * (c₂ + 1))) *
          (C_tv * (2 + A_abs / c₁)) * (2 * C_l ^ 2 * 3) * (2 * A_abs) * 16 *
          ((1 / c₁) * (3 + 2 * (3 + 4 * C_l * (4 * (c₂ + 1)) ^ (ε / 500)))) ≤ C_main := by
      have hfac1 : 2 + A_abs / c₁ ≤ 2 * A_abs * (1 / c₁ + c₂ + 1) := by
        have h1 : 1 / c₁ + 1 ≤ 1 / c₁ + c₂ + 1 := by linarith
        have h2 : 2 + A_abs / c₁ ≤ 2 * A_abs * (1 / c₁ + 1) := by
          have h3 : A_abs / c₁ = A_abs * (1 / c₁) := by ring
          have h4 : 0 ≤ A_abs * (1 / c₁) := by positivity
          linarith
        exact h2.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
      have hfac2 : 3 + 2 * (3 + 4 * C_l * (4 * (c₂ + 1)) ^ (ε / 500)) ≤
          3 * C_l * (16 * A_abs + 16 * c₂ + 16) := by
        have h1 : 4 * C_l * (4 * (c₂ + 1)) ^ (ε / 500) ≤ 4 * C_l * (4 * (c₂ + 1)) :=
          mul_le_mul_of_nonneg_left h4c_only (by positivity)
        have h2 : 9 ≤ 9 * C_l := by linarith
        have h3 : 0 ≤ 48 * C_l * A_abs := by positivity
        have h4 : 0 ≤ 16 * C_l * c₂ := by positivity
        linarith
      have hfac3 : 4 * (c₂ + 1) ≤ 16 * A_abs + 16 * c₂ + 16 := by linarith
      have hfac4 : 1 / c₁ ≤ 1 / c₁ + c₂ + 1 := by linarith
      have hCd2_sq : C_d2 ≤ C_d2 ^ 2 := by rw [sq]; exact le_mul_of_one_le_right (by linarith) hCd2_1
      set B_big : ℝ := 16 * A_abs + 16 * c₂ + 16
      set C_big : ℝ := 1 / c₁ + c₂ + 1
      have hB_nn : 0 ≤ B_big := by positivity
      have hC_nn : 0 ≤ C_big := by positivity
      have hp_a : C_d1 * (4 * (c₂ + 1)) ≤ C_d1 * B_big := mul_le_mul_of_nonneg_left hfac3 hCd1.le
      have hp_b : C_d1 * (4 * (c₂ + 1)) * C_d2 * (A_abs * 4 * (c₂ + 1)) ≤
          C_d1 * B_big * C_d2 ^ 2 * (A_abs * B_big) := by
        have h1 := mul_le_mul hp_a hCd2_sq (by positivity) (by positivity)
        have h2 : A_abs * 4 * (c₂ + 1) ≤ A_abs * B_big := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hfac3 (by positivity)
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
      have hp_c : C_tv * (2 + A_abs / c₁) ≤ C_tv * (2 * A_abs * C_big) :=
        mul_le_mul_of_nonneg_left hfac1 hCtv.le
      have hp_d : (1 / c₁) * (3 + 2 * (3 + 4 * C_l * (4 * (c₂ + 1)) ^ (ε / 500))) ≤
          C_big * (3 * C_l * B_big) :=
        mul_le_mul hfac4 hfac2 (by positivity) hC_nn
      have hprod1 : (2 * C_l ^ 2 * 2) * (C_d1 * (4 * (c₂ + 1))) *
            (C_d1 * (4 * (c₂ + 1)) * C_d2 * (A_abs * 4 * (c₂ + 1))) *
            (C_tv * (2 + A_abs / c₁)) * (2 * C_l ^ 2 * 3) * (2 * A_abs) * 16 *
            ((1 / c₁) * (3 + 2 * (3 + 4 * C_l * (4 * (c₂ + 1)) ^ (ε / 500)))) ≤
          (2 * C_l ^ 2 * 2) * (C_d1 * B_big) *
            (C_d1 * B_big * C_d2 ^ 2 * (A_abs * B_big)) *
            (C_tv * (2 * A_abs * C_big)) * (2 * C_l ^ 2 * 3) * (2 * A_abs) * 16 *
            (C_big * (3 * C_l * B_big)) := by
        have h12 := mul_le_mul (mul_le_mul_of_nonneg_left hp_a (show 0 ≤ 2 * C_l ^ 2 * 2 by positivity)) hp_b (by positivity) (by positivity)
        have h123 := mul_le_mul h12 hp_c (by positivity) (by positivity)
        have h1234 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h123 (show 0 ≤ 2 * C_l ^ 2 * 3 by positivity))
            (show 0 ≤ 2 * A_abs by positivity)) (by norm_num : (0 : ℝ) ≤ 16)
        exact mul_le_mul h1234 hp_d (by positivity) (by positivity)
      refine hprod1.trans ?_
      have hA_pow : A_abs ^ 3 ≤ A_abs ^ 4 := by
        have h1 : A_abs ^ 3 * 1 ≤ A_abs ^ 3 * A_abs := mul_le_mul_of_nonneg_left hA_ge1 (by positivity)
        simpa [pow_succ] using h1
      have hc_pow : C_big ^ 2 ≤ C_big ^ 4 :=
        pow_le_pow_right₀ (by dsimp [C_big]; linarith [show 0 < 1 / c₁ by positivity]) (by decide)
      calc (2 * C_l ^ 2 * 2) * (C_d1 * B_big) *
              (C_d1 * B_big * C_d2 ^ 2 * (A_abs * B_big)) *
              (C_tv * (2 * A_abs * C_big)) * (2 * C_l ^ 2 * 3) * (2 * A_abs) * 16 *
              (C_big * (3 * C_l * B_big))
          = 4608 * C_tv * C_d1 ^ 2 * C_d2 ^ 2 * C_l ^ 5 * A_abs ^ 3 * C_big ^ 2 * B_big ^ 4 := by ring
        _ ≤ 10 ^ 8 * C_tv * C_d1 ^ 2 * C_d2 ^ 2 * C_l ^ 5 * A_abs ^ 4 * C_big ^ 4 * B_big ^ 4 := by
            have h1 : (4608 : ℝ) ≤ 10 ^ 8 := by norm_num
            have h2 := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hCtv.le) (show 0 ≤ C_d1 ^ 2 by positivity))
                (show 0 ≤ C_d2 ^ 2 by positivity))
              (show 0 ≤ C_l ^ 5 by positivity)
            have h3 := mul_le_mul (mul_le_mul h2 hA_pow (by positivity) (by positivity)) hc_pow (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right h3 (show 0 ≤ B_big ^ 4 by positivity)
        _ = C_main := by rfl
    calc _ = ((2 * C_l ^ 2 * 2) * (C_d1 * (4 * (c₂ + 1))) *
            (C_d1 * (4 * (c₂ + 1)) * C_d2 * (A_abs * 4 * (c₂ + 1))) *
            (C_tv * (2 + A_abs / c₁)) * (2 * C_l ^ 2 * 3) * (2 * A_abs) * 16 *
            ((1 / c₁) * (3 + 2 * (3 + 4 * C_l * (4 * (c₂ + 1)) ^ (ε / 500))))) *
          (x ^ (2 * (ε / 500)) * x ^ (ε / 500) * x ^ (ε / 500) * x ^ (ε / 500) *
            x ^ (ε / 100) * x ^ (2 * (ε / 500)) * x ^ (ε / 100) * x ^ (-(1 / 20 : ℝ) + ε / 500)) := by ring
      _ ≤ C_main * (1 / x ^ (ε / 4)) := mul_le_mul hconst_le hx_total (by positivity) (by positivity)
  calc _ ≤ (C_main * (1 / x ^ (ε / 4))) * ((K * L) ^ 2 / Q) := mul_le_mul_of_nonneg_right hpref_bd (by positivity)
    _ = C_main * (K * L) ^ 2 / (Q * x ^ (ε / 4)) := by ring

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 8192 in
private lemma bfi_simple_per_en
    {a : ℤ} {ε B₀ c₁ c₂ C_tv C_d1 C_d2 C_l x Q E K L M : ℝ} {H₁ e n₁ n₂ : ℕ} {α : ℕ → ℂ}
    (ha : a ≠ 0) (hε : 0 < ε) (_hB₀ : 1 ≤ B₀) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hCtv : 0 < C_tv) (hCd1 : 0 < C_d1) (hCd2 : 0 < C_d2) (hCl : 0 < C_l)
    (htv : ∀ (Q M : ℝ) (m n₁ : ℕ) (a h : ℤ),
      1 ≤ Q → 0 < M → 1 ≤ m → 1 ≤ n₁ →
      let T := ⌊3 * Q⌋₊ / m
      let W : ℕ → ℂ := fun t =>
        ((bumpFun (((m * (t + 1) : ℕ) : ℝ) / Q) / (((m * (t + 1) : ℕ) : ℝ) ^ 2) : ℝ) : ℂ) *
          bumpHat ((h : ℝ) * M / ((m * (t + 1) : ℕ) : ℝ)) *
          SwitchSqrt.eC (((a : ℝ) * (h : ℝ)) / ((n₁ : ℝ) * ((m * (t + 1) : ℕ) : ℝ)))
      ((if T = 0 then (0 : ℝ) else ‖W (T - 1)‖) +
        ∑ t ∈ Finset.range (T - 1), ‖W t - W (t + 1)‖) ≤
        C_tv * (1 + |(h : ℝ)| * M / Q + |(a : ℝ) * (h : ℝ)| / ((n₁ : ℝ) * Q)) / Q ^ 2)
    (hd1 : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ^ (B₀ + 2) ≤ C_d1 * (n : ℝ) ^ (ε / 500))
    (hd2 : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ^ (2 : ℝ) ≤ C_d2 * (n : ℝ) ^ (ε / 500))
    (hlog_bd : ∀ y : ℝ, 1 ≤ y → 1 + Real.log y ≤ C_l * y ^ (ε / 500))
    (hx : 16 ≤ x) (hQ1 : 1 ≤ Q) (hMpos : 0 < M) (hKL1 : 1 ≤ K * L) (hQKL : Q * x ^ ε ≤ K * L)
    (hE1 : 1 ≤ E) (h4KL_le_x : 4 * K * L ≤ 4 * (c₂ + 1) * x)
    (hQ3_log : 2 * (1 + Real.log (⌊3 * Q⌋₊ : ℝ)) ^ 2 ≤ 2 * C_l ^ 2 * (3 * x) ^ (2 * (ε / 500)))
    (hH1 : (H₁ : ℝ) ≤ (Q / M) * x ^ (ε / 100))
    (hH1_fac : 1 + (H₁ : ℝ) * M / Q + (max 1 (a.natAbs : ℝ)) * (H₁ : ℝ) / ((n₁ : ℝ) * Q) ≤
      (2 + (max 1 (a.natAbs : ℝ)) / c₁) * x ^ (ε / 100))
    (hα : DivisorBounded B₀ α)
    (he : e ∈ sqfreeDyadic E) (hn₁ : n₁ ∈ Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊)
    (hn₂ : n₂ ∈ Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊) :
    let A_abs : ℝ := max 1 (a.natAbs : ℝ)
    let W_outer : ℝ :=
      (C_d1 * (4 * (c₂ + 1) * x) ^ (ε / 500)) *
      (C_d1 * (4 * (c₂ + 1) * x) ^ (ε / 500) * C_d2 * (A_abs * 4 * (c₂ + 1) * x) ^ (ε / 500)) *
      (C_tv * ((2 + A_abs / c₁) * x ^ (ε / 100)) / Q ^ 2) *
      (2 * C_l ^ 2 * (3 * x) ^ (2 * (ε / 500))) *
      (2 * A_abs * ((Q / M) * x ^ (ε / 100))) *
      (3 * Q / (K * L) + Real.sqrt (4 * K * L) * (3 + 4 * C_l * (4 * (c₂ + 1) * x) ^ (ε / 500)))
    ‖α n₁ * star (α n₂) *
      ∑ h ∈ (Finset.Icc (-(H₁ : ℤ)) (H₁ : ℤ)).erase 0,
        ∑ q ∈ (Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q (a.natAbs * n₁ * n₂)),
          ((bumpFun ((q : ℝ) / Q) / ((q : ℝ) * ((q * e).totient : ℝ)) : ℝ) : ℂ) *
            bumpHat ((h : ℝ) * M / (q : ℝ)) *
            SwitchSqrt.eC (((a : ℝ) * (h : ℝ) * ((((n₁ : ZMod q)⁻¹).val : ℕ) : ℝ)) / (q : ℝ))‖ ≤
      (1 / (e.totient : ℝ)) * W_outer := by
  intro A_abs W_outer
  have hx1 : 1 < x := by linarith
  have hxpos : 0 < x := by linarith
  have hQpos : 0 < Q := by linarith
  have hKLpos : 0 < K * L := by linarith
  have ha_pos : 1 ≤ a.natAbs := Int.natAbs_pos.mpr ha
  set Hset : Finset ℤ := (Finset.Icc (-(H₁ : ℤ)) (H₁ : ℤ)).erase 0
  have he1 : 1 ≤ e := by
    have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp he).1).1; have : 1 ≤ ⌊E⌋₊ := Nat.le_floor (by norm_cast); omega
  have hn1_1 : 1 ≤ n₁ := by
    have := (Finset.mem_Ioc.mp hn₁).1; have : 1 ≤ ⌊K * L⌋₊ := Nat.le_floor (by norm_cast); omega
  have hn2_1 : 1 ≤ n₂ := by
    have := (Finset.mem_Ioc.mp hn₂).1; have : 1 ≤ ⌊K * L⌋₊ := Nat.le_floor (by norm_cast); omega
  have hn1_gt : K * L < (n₁ : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast (Finset.mem_Ioc.mp hn₁).1)
  have hn1_le : (n₁ : ℝ) ≤ 4 * K * L := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hn₁).2).trans (Nat.floor_le (by linarith))
  have hn2_le : (n₂ : ℝ) ≤ 4 * K * L := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hn₂).2).trans (Nat.floor_le (by linarith))
  have hn1_x : (n₁ : ℝ) ≤ 4 * (c₂ + 1) * x := hn1_le.trans h4KL_le_x
  have hn2_x : (n₂ : ℝ) ≤ 4 * (c₂ + 1) * x := hn2_le.trans h4KL_le_x
  have hα1 : ‖α n₁‖ * ((n₁.divisors.card : ℝ) ^ 2) ≤ C_d1 * (4 * (c₂ + 1) * x) ^ (ε / 500) := by
    have h1 : ‖α n₁‖ * ((n₁.divisors.card : ℝ) ^ 2) ≤ (n₁.divisors.card : ℝ) ^ (B₀ + 2) := by
      have hpos : (0 : ℝ) < (n₁.divisors.card : ℝ) := by exact_mod_cast divisors_card_pos_of_pos hn1_1
      rw [Real.rpow_add hpos, Real.rpow_two]
      exact mul_le_mul_of_nonneg_right (hα n₁ hn1_1) (sq_nonneg _)
    exact h1.trans ((hd1 n₁ hn1_1).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hn1_x (by positivity)) hCd1.le))
  have hα2 : ‖α n₂‖ * ((a.natAbs * n₂).divisors.card : ℝ) ≤
      C_d1 * (4 * (c₂ + 1) * x) ^ (ε / 500) * C_d2 * (A_abs * 4 * (c₂ + 1) * x) ^ (ε / 500) := by
    have h1 : ‖α n₂‖ ≤ C_d1 * (4 * (c₂ + 1) * x) ^ (ε / 500) := by
      have htau1 : (1 : ℝ) ≤ (n₂.divisors.card : ℝ) := by exact_mod_cast divisors_card_pos_of_pos hn2_1
      exact ((hα n₂ hn2_1).trans (Real.rpow_le_rpow_of_exponent_le htau1 (show B₀ ≤ B₀ + 2 by linarith))).trans
        ((hd1 n₂ hn2_1).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hn2_x (by positivity)) hCd1.le))
    have h2 : ((a.natAbs * n₂).divisors.card : ℝ) ≤ C_d2 * (A_abs * 4 * (c₂ + 1) * x) ^ (ε / 500) := by
      have htau1 : (1 : ℝ) ≤ ((a.natAbs * n₂).divisors.card : ℝ) := by exact_mod_cast divisors_card_pos_of_pos (Nat.mul_pos ha_pos hn2_1)
      have hle : ((a.natAbs * n₂).divisors.card : ℝ) ≤ ((a.natAbs * n₂).divisors.card : ℝ) ^ (2 : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le htau1 (by norm_num : (1 : ℝ) ≤ 2)
      have han_le : ((a.natAbs * n₂ : ℕ) : ℝ) ≤ A_abs * 4 * (c₂ + 1) * x := by
        push_cast
        exact (mul_le_mul (le_max_right 1 _) hn2_x (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)
      exact hle.trans ((hd2 (a.natAbs * n₂) (Nat.mul_pos ha_pos hn2_1)).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) han_le (by positivity)) hCd2.le))
    exact (mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)
  have hlogn1 : 3 * Q / (n₁ : ℝ) + 2 * (Real.log (n₁ : ℝ) + 2) ≤
      3 + 4 * C_l * (4 * (c₂ + 1) * x) ^ (ε / 500) := by
    have h4cx_ge1 : (1 : ℝ) ≤ 4 * (c₂ + 1) * x :=
      le_trans (by linarith : (1 : ℝ) ≤ x) (le_mul_of_one_le_left hxpos.le (by linarith))
    have hQn : 3 * Q / (n₁ : ℝ) ≤ 3 := by
      rw [div_le_iff₀ (by exact_mod_cast hn1_1)]
      have : Q ≤ K * L := (le_mul_of_one_le_right hQpos.le (Real.one_le_rpow hx1.le hε.le)).trans hQKL
      linarith
    have hln : Real.log (n₁ : ℝ) + 2 ≤ 2 * (1 + Real.log (4 * (c₂ + 1) * x)) := by
      have h1 := Real.log_le_log (by exact_mod_cast hn1_1) hn1_x
      have hnn : 0 ≤ Real.log (4 * (c₂ + 1) * x) := Real.log_nonneg h4cx_ge1
      linarith
    linarith [hlog_bd (4 * (c₂ + 1) * x) h4cx_ge1]
  have hsum_h : (∑ h ∈ Hset,
        (((n₁.divisors.card : ℝ) * (Nat.gcd (a * h).natAbs n₁ : ℝ)) * (3 * Q / (n₁ : ℝ)) +
          (n₁.divisors.card : ℝ) * Real.sqrt ((Nat.gcd (a * h).natAbs n₁ : ℝ) * (n₁ : ℝ)) *
            (3 * Q / (n₁ : ℝ) + 2 * (Real.log (n₁ : ℝ) + 2)))) ≤
      ((n₁.divisors.card : ℝ) ^ 2) * (2 * A_abs * ((Q / M) * x ^ (ε / 100))) *
        (3 * Q / (K * L) + Real.sqrt (4 * K * L) * (3 + 4 * C_l * (4 * (c₂ + 1) * x) ^ (ε / 500))) := by
    have hterm_h : ∀ h ∈ Hset,
        (((n₁.divisors.card : ℝ) * (Nat.gcd (a * h).natAbs n₁ : ℝ)) * (3 * Q / (n₁ : ℝ)) +
          (n₁.divisors.card : ℝ) * Real.sqrt ((Nat.gcd (a * h).natAbs n₁ : ℝ) * (n₁ : ℝ)) *
            (3 * Q / (n₁ : ℝ) + 2 * (Real.log (n₁ : ℝ) + 2))) ≤
        (n₁.divisors.card : ℝ) * (Nat.gcd (a * h).natAbs n₁ : ℝ) *
          (3 * Q / (K * L) + Real.sqrt (4 * K * L) * (3 + 4 * C_l * (4 * (c₂ + 1) * x) ^ (ε / 500))) := by
      intro h _
      have hgcd_pos : (1 : ℝ) ≤ (Nat.gcd (a * h).natAbs n₁ : ℝ) := by exact_mod_cast Nat.gcd_pos_of_pos_right _ hn1_1
      have hsqrt_g : Real.sqrt (Nat.gcd (a * h).natAbs n₁ : ℝ) ≤ (Nat.gcd (a * h).natAbs n₁ : ℝ) := by
        calc _ ≤ Real.sqrt ((Nat.gcd (a * h).natAbs n₁ : ℝ) ^ 2) := Real.sqrt_le_sqrt (by rw [sq]; exact le_mul_of_one_le_right (by positivity) hgcd_pos)
          _ = _ := Real.sqrt_sq (by positivity)
      have hsqrt_n : Real.sqrt ((Nat.gcd (a * h).natAbs n₁ : ℝ) * (n₁ : ℝ)) ≤
          (Nat.gcd (a * h).natAbs n₁ : ℝ) * Real.sqrt (4 * K * L) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _)]
        exact mul_le_mul hsqrt_g (Real.sqrt_le_sqrt hn1_le) (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
      have h1 : 3 * Q / (n₁ : ℝ) ≤ 3 * Q / (K * L) := div_le_div_of_nonneg_left (by positivity) hKLpos hn1_gt.le
      have h2 : Real.sqrt ((Nat.gcd (a * h).natAbs n₁ : ℝ) * (n₁ : ℝ)) * (3 * Q / (n₁ : ℝ) + 2 * (Real.log (n₁ : ℝ) + 2)) ≤
          (Nat.gcd (a * h).natAbs n₁ : ℝ) * (Real.sqrt (4 * K * L) * (3 + 4 * C_l * (4 * (c₂ + 1) * x) ^ (ε / 500))) :=
        (mul_le_mul hsqrt_n hlogn1 (by have : 0 ≤ Real.log (n₁ : ℝ) := Real.log_nonneg (by exact_mod_cast hn1_1); positivity) (by positivity)).trans_eq (by ring)
      have ha1 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (n₁.divisors.card : ℝ) * (Nat.gcd (a * h).natAbs n₁ : ℝ) by positivity)
      have ha2 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n₁.divisors.card)
      linarith
    calc _ ≤ ∑ h ∈ Hset, (n₁.divisors.card : ℝ) * (Nat.gcd (a * h).natAbs n₁ : ℝ) *
            (3 * Q / (K * L) + Real.sqrt (4 * K * L) * (3 + 4 * C_l * (4 * (c₂ + 1) * x) ^ (ε / 500))) :=
          Finset.sum_le_sum hterm_h
      _ = (n₁.divisors.card : ℝ) * (∑ h ∈ Hset, (Nat.gcd (a * h).natAbs n₁ : ℝ)) *
            (3 * Q / (K * L) + Real.sqrt (4 * K * L) * (3 + 4 * C_l * (4 * (c₂ + 1) * x) ^ (ε / 500))) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ (n₁.divisors.card : ℝ) * (2 * A_abs * ((Q / M) * x ^ (ε / 100)) * (n₁.divisors.card : ℝ)) *
            (3 * Q / (K * L) + Real.sqrt (4 * K * L) * (3 + 4 * C_l * (4 * (c₂ + 1) * x) ^ (ε / 500))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            ((bfi_simple_gcd_sum ha hn1_1).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH1 (by positivity))
              (Nat.cast_nonneg _))) (Nat.cast_nonneg _)) (by positivity)
      _ = _ := by ring
  rw [norm_mul, norm_mul, norm_star]
  have htri_h := (norm_sum_le Hset _).trans (Finset.sum_le_sum fun h hh =>
    bfi_simple_inner_q hCtv htv ha hQ1 hMpos he1 hn1_1 hn2_1 hh)
  rw [← Finset.mul_sum] at htri_h
  calc ‖α n₁‖ * ‖α n₂‖ * ‖∑ h ∈ Hset, _‖
      ≤ ‖α n₁‖ * ‖α n₂‖ *
          (((1 / (e.totient : ℝ)) * (C_tv * (1 + (H₁ : ℝ) * M / Q + A_abs * (H₁ : ℝ) / ((n₁ : ℝ) * Q)) / Q ^ 2)) *
            (2 * (1 + Real.log (⌊3 * Q⌋₊ : ℝ)) ^ 2) * ((a.natAbs * n₂).divisors.card : ℝ) *
            (((n₁.divisors.card : ℝ) ^ 2) * (2 * A_abs * ((Q / M) * x ^ (ε / 100))) *
              (3 * Q / (K * L) + Real.sqrt (4 * K * L) * (3 + 4 * C_l * (4 * (c₂ + 1) * x) ^ (ε / 500))))) :=
        mul_le_mul_of_nonneg_left (htri_h.trans (mul_le_mul_of_nonneg_left hsum_h (by positivity))) (by positivity)
    _ = (1 / (e.totient : ℝ)) *
          (‖α n₁‖ * ((n₁.divisors.card : ℝ) ^ 2)) *
          (‖α n₂‖ * ((a.natAbs * n₂).divisors.card : ℝ)) *
          (C_tv * (1 + (H₁ : ℝ) * M / Q + A_abs * (H₁ : ℝ) / ((n₁ : ℝ) * Q)) / Q ^ 2) *
          (2 * (1 + Real.log (⌊3 * Q⌋₊ : ℝ)) ^ 2) *
          (2 * A_abs * ((Q / M) * x ^ (ε / 100))) *
          (3 * Q / (K * L) + Real.sqrt (4 * K * L) * (3 + 4 * C_l * (4 * (c₂ + 1) * x) ^ (ε / 500))) := by ring
    _ ≤ (1 / (e.totient : ℝ)) * W_outer := by
        dsimp [W_outer]
        have hfac_tv : C_tv * (1 + (H₁ : ℝ) * M / Q + A_abs * (H₁ : ℝ) / ((n₁ : ℝ) * Q)) / Q ^ 2 ≤
            C_tv * ((2 + A_abs / c₁) * x ^ (ε / 100)) / Q ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hH1_fac hCtv.le) (by positivity)
        have h12 := mul_le_mul hα1 hα2 (by positivity) (by positivity)
        have h34 := mul_le_mul hfac_tv hQ3_log (by positivity) (by positivity)
        have h1234 := mul_le_mul h12 h34 (by positivity) (by positivity)
        have h5 := mul_le_mul_of_nonneg_right h1234
          (show 0 ≤ (2 * A_abs * ((Q / M) * x ^ (ε / 100))) *
            (3 * Q / (K * L) + Real.sqrt (4 * K * L) * (3 + 4 * C_l * (4 * (c₂ + 1) * x) ^ (ε / 500))) by positivity)
        have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 1 / (e.totient : ℝ) by positivity)
        linarith

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 8192 in
private lemma bfi_simple_outer_sum
    {a : ℤ} {Q E M K L W C_l x ε : ℝ} {H₁ : ℕ} {α : ℕ → ℂ}
    (hW : 0 ≤ W) (hI_card : ((Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).card : ℝ) ≤ 4 * K * L)
    (he_sum : (∑ e ∈ sqfreeDyadic E, (1 : ℝ) / (e.totient : ℝ)) ≤ 2 * C_l ^ 2 * (2 * x) ^ (2 * (ε / 500)))
    (hper : ∀ e ∈ sqfreeDyadic E, ∀ n₁ ∈ Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊, ∀ n₂ ∈ Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊,
      ‖α n₁ * star (α n₂) *
        ∑ h ∈ (Finset.Icc (-(H₁ : ℤ)) (H₁ : ℤ)).erase 0,
          ∑ q ∈ (Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q (a.natAbs * n₁ * n₂)),
            ((bumpFun ((q : ℝ) / Q) / ((q : ℝ) * ((q * e).totient : ℝ)) : ℝ) : ℂ) *
              bumpHat ((h : ℝ) * M / (q : ℝ)) *
              SwitchSqrt.eC (((a : ℝ) * (h : ℝ) * ((((n₁ : ZMod q)⁻¹).val : ℕ) : ℝ)) / (q : ℝ))‖ ≤
        (1 / (e.totient : ℝ)) * W) :
    ‖tripleE1 a Q E M K L H₁ α‖ ≤
      (2 * C_l ^ 2 * (2 * x) ^ (2 * (ε / 500))) * (4 * K * L) ^ 2 * W := by
  set I : Finset ℕ := Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊
  rw [bfi_simple_swap_e1]
  have h1 : ‖∑ e ∈ sqfreeDyadic E, ∑ n₁ ∈ I.filter (fun n₁ => Nat.Coprime n₁ e),
        ∑ n₂ ∈ I.filter (fun n₂ => Nat.Coprime n₂ e), _‖ ≤
      ∑ e ∈ sqfreeDyadic E, ∑ n₁ ∈ I.filter (fun n₁ => Nat.Coprime n₁ e),
        ∑ n₂ ∈ I.filter (fun n₂ => Nat.Coprime n₂ e), (1 / (e.totient : ℝ)) * W :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun e he =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun n₁ hn₁ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun n₂ hn₂ =>
          hper e he n₁ (Finset.mem_filter.mp hn₁).1 n₂ (Finset.mem_filter.mp hn₂).1)))
  have h2 : (∑ e ∈ sqfreeDyadic E, ∑ n₁ ∈ I.filter (fun n₁ => Nat.Coprime n₁ e),
        ∑ n₂ ∈ I.filter (fun n₂ => Nat.Coprime n₂ e), (1 / (e.totient : ℝ)) * W) ≤
      (∑ e ∈ sqfreeDyadic E, (1 : ℝ) / (e.totient : ℝ)) * ((I.card : ℝ) ^ 2) * W := by
    have hinner : ∀ e ∈ sqfreeDyadic E,
        (∑ n₁ ∈ I.filter (fun n₁ => Nat.Coprime n₁ e),
          ∑ n₂ ∈ I.filter (fun n₂ => Nat.Coprime n₂ e), (1 / (e.totient : ℝ)) * W) ≤
        (1 / (e.totient : ℝ)) * ((I.card : ℝ) ^ 2) * W := by
      intro e _
      simp only [Finset.sum_const, nsmul_eq_mul]
      have hc : ((I.filter (fun n => Nat.Coprime n e)).card : ℝ) ≤ (I.card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_filter_le _ _)
      have hsq : ((I.filter (fun n => Nat.Coprime n e)).card : ℝ) *
          ((I.filter (fun n => Nat.Coprime n e)).card : ℝ) ≤ (I.card : ℝ) ^ 2 := by
        rw [sq]; exact mul_le_mul hc hc (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      calc ((I.filter (fun n => Nat.Coprime n e)).card : ℝ) *
            (((I.filter (fun n => Nat.Coprime n e)).card : ℝ) * ((1 / (e.totient : ℝ)) * W))
          = (((I.filter (fun n => Nat.Coprime n e)).card : ℝ) *
              ((I.filter (fun n => Nat.Coprime n e)).card : ℝ)) * ((1 / (e.totient : ℝ)) * W) := by ring
        _ ≤ ((I.card : ℝ) ^ 2) * ((1 / (e.totient : ℝ)) * W) :=
              mul_le_mul_of_nonneg_right hsq (mul_nonneg (by positivity) hW)
        _ = (1 / (e.totient : ℝ)) * ((I.card : ℝ) ^ 2) * W := by ring
    exact (Finset.sum_le_sum hinner).trans_eq (by rw [← Finset.sum_mul, ← Finset.sum_mul])
  exact (h1.trans h2).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul he_sum (pow_le_pow_left₀ (Nat.cast_nonneg _) hI_card 2) (sq_nonneg _)
      ((Finset.sum_nonneg fun _ _ => by positivity).trans he_sum)) hW)

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 8192 in
theorem triple_bfi_simple
    (a : ℤ) (ha : a ≠ 0) (ε B₀ c₁ c₂ : ℝ)
    (hε : 0 < ε) (hε_le : ε ≤ 1 / 1000) (hB₀ : 1 ≤ B₀) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x Q E K L M : ℝ) (H₁ : ℕ),
        16 ≤ x →
        c₁ * x ≤ K * L * M → K * L * M ≤ c₂ * x →
        x ^ ε ≤ K → x ^ ε ≤ L → x ^ ε ≤ M →
        1 ≤ Q → Q ≤ x ^ (11 / 21 : ℝ) → Q * x ^ ε ≤ K * L →
        K * L ≤ x ^ (3 / 5 + ε) →
        1 ≤ E → E ≤ x →
        (H₁ : ℝ) ≤ (Q / M) * x ^ (ε / 100) →
        ∀ (α : ℕ → ℂ),
          DivisorBounded B₀ α →
          ‖tripleE1 a Q E M K L H₁ α‖ ≤ C * (K * L) ^ 2 / (Q * x ^ (ε / 4)) := by
  obtain ⟨C_tv, hCtv, htv⟩ := bfi_simple_weight_tv_bound
  obtain ⟨C_d1, hCd1, hd1⟩ := divisors_rpow_le_rpow (B := B₀ + 2) (ε := ε / 500) (by linarith) (by positivity)
  obtain ⟨C_d2, hCd2, hd2⟩ := divisors_rpow_le_rpow (B := 2) (ε := ε / 500) (by norm_num) (by positivity)
  have hlog_rpow : ∃ C_l : ℝ, 1 ≤ C_l ∧ ∀ y : ℝ, 1 ≤ y → 1 + Real.log y ≤ C_l * y ^ (ε / 500) := by
    refine ⟨1 + 500 / ε, by linarith [show (0 : ℝ) < 500 / ε by positivity], fun y hy => ?_⟩
    have hypos : 0 < y := by linarith
    have hpow := Real.add_one_le_exp ((ε / 500) * Real.log y)
    rw [show Real.exp ((ε / 500) * Real.log y) = y ^ (ε / 500) by rw [Real.rpow_def_of_pos hypos, mul_comm]] at hpow
    have hge1 : 1 ≤ y ^ (ε / 500) := Real.one_le_rpow hy (by positivity)
    have h1 : Real.log y ≤ (500 / ε) * y ^ (ε / 500) := by
      have : (ε / 500) * Real.log y ≤ y ^ (ε / 500) := by linarith
      calc Real.log y = (500 / ε) * ((ε / 500) * Real.log y) := by field_simp
        _ ≤ (500 / ε) * y ^ (ε / 500) := mul_le_mul_of_nonneg_left this (by positivity)
    nlinarith
  obtain ⟨C_l, hCl_ge1, hlog_bd⟩ := hlog_rpow
  have hCl : 0 < C_l := by linarith
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  let A_abs : ℝ := max 1 (a.natAbs : ℝ)
  have hA_ge1 : 1 ≤ A_abs := le_max_left 1 _
  have hC_main_pos : 0 < 10 ^ 8 * C_tv * C_d1 ^ 2 * C_d2 ^ 2 * C_l ^ 5 * A_abs ^ 4 *
      (1 / c₁ + c₂ + 1) ^ 4 * (16 * A_abs + 16 * c₂ + 16) ^ 4 := by positivity
  let C_main : ℝ := 10 ^ 8 * C_tv * C_d1 ^ 2 * C_d2 ^ 2 * C_l ^ 5 * A_abs ^ 4 * (1 / c₁ + c₂ + 1) ^ 4 *
    (16 * A_abs + 16 * c₂ + 16) ^ 4
  refine ⟨C_main, hC_main_pos, ?_⟩
  intro x Q E K L M H₁ hx hKLM_lo hKLM_hi hK hL hM hQ1 hQ_hi hQKL hKL_hi hE1 hEx hH1 α hα
  by_cases hH0 : H₁ = 0
  · subst hH0
    have h0 : tripleE1 a Q E M K L 0 α = 0 := by unfold tripleE1; simp
    rw [h0, norm_zero]; positivity
  have hx1 : 1 < x := by linarith
  have hxpos : 0 < x := by linarith
  have hQpos : 0 < Q := by linarith
  have hMpos : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos ε) hM
  have hK1 : 1 ≤ K := (Real.one_le_rpow hx1.le hε.le).trans hK
  have hL1 : 1 ≤ L := (Real.one_le_rpow hx1.le hε.le).trans hL
  have hKL1 : 1 ≤ K * L := by nlinarith
  have hKLpos : 0 < K * L := by positivity
  have ha_pos : 1 ≤ a.natAbs := Int.natAbs_pos.mpr ha
  set I : Finset ℕ := Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊
  set Hset : Finset ℤ := (Finset.Icc (-(H₁ : ℤ)) (H₁ : ℤ)).erase 0
  have hE1_swap := bfi_simple_swap_e1 a Q E M K L H₁ α
  have hgcd_sum : ∀ n₁ : ℕ, 1 ≤ n₁ →
      (∑ h ∈ Hset, (Nat.gcd (a * h).natAbs n₁ : ℝ)) ≤ 2 * A_abs * (H₁ : ℝ) * (n₁.divisors.card : ℝ) :=
    fun _ hn1 => bfi_simple_gcd_sum ha hn1
  have hQ_le_x : Q ≤ x := hQ_hi.trans (Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num) |>.trans_eq (Real.rpow_one x))
  have h3Q_le : (⌊3 * Q⌋₊ : ℝ) ≤ 3 * x := (Nat.floor_le (by positivity)).trans (by linarith)
  have h2E_le : (⌊2 * E⌋₊ : ℝ) ≤ 2 * x := (Nat.floor_le (by positivity)).trans (by linarith)
  have h4KL_le_x : 4 * K * L ≤ 4 * (c₂ + 1) * x := by
    have h1 : K * L ≤ c₂ * x / M := (le_div_iff₀ hMpos).mpr hKLM_hi
    have h2 : c₂ * x / M ≤ c₂ * x / x ^ ε := div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hxpos ε) hM
    have h3 : c₂ * x / x ^ ε ≤ c₂ * x := div_le_self (by positivity) (Real.one_le_rpow hx1.le hε.le)
    linarith [h1.trans (h2.trans h3)]
  have he_sum : (∑ e ∈ sqfreeDyadic E, (1 : ℝ) / (e.totient : ℝ)) ≤ 2 * C_l ^ 2 * (2 * x) ^ (2 * (ε / 500)) := by
    have h2E1 : 1 ≤ ⌊2 * E⌋₊ := Nat.le_floor (by norm_cast; linarith)
    have hsub : sqfreeDyadic E ⊆ Finset.Icc 1 ⌊2 * E⌋₊ := by
      intro e he
      have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp he).1).1
      have hfl1 : 1 ≤ ⌊E⌋₊ := Nat.le_floor (by norm_cast)
      exact Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Ioc.mp (Finset.mem_filter.mp he).1).2⟩
    have h1 : (∑ e ∈ sqfreeDyadic E, (1 : ℝ) / (e.totient : ℝ)) ≤ 2 * (1 + Real.log (⌊2 * E⌋₊ : ℝ)) ^ 2 := by
      calc _ ≤ ∑ e ∈ Finset.Icc 1 ⌊2 * E⌋₊, ((e.divisors.card : ℝ) ^ (0 : ℝ)) / (e.totient : ℝ) :=
            (Finset.sum_le_sum fun _ _ => by simp).trans
              (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
        _ ≤ 2 * (1 + Real.log (⌊2 * E⌋₊ : ℝ)) ^ (2 ^ ⌈(0 : ℝ)⌉₊ + 1) := inv_totient_log h2E1
        _ = 2 * (1 + Real.log (⌊2 * E⌋₊ : ℝ)) ^ 2 := by simp
    have h2 : 1 + Real.log (⌊2 * E⌋₊ : ℝ) ≤ C_l * (2 * x) ^ (ε / 500) := by
      have := Real.log_le_log (by exact_mod_cast h2E1) h2E_le
      linarith [hlog_bd (2 * x) (by linarith)]
    calc _ ≤ 2 * (C_l * (2 * x) ^ (ε / 500)) ^ 2 :=
          h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by have : (0 : ℝ) ≤ Real.log (⌊2 * E⌋₊ : ℝ) := Real.log_nonneg (by exact_mod_cast h2E1); linarith) h2 2) (by norm_num))
      _ = 2 * C_l ^ 2 * (2 * x) ^ (2 * (ε / 500)) := by
          rw [mul_pow, ← Real.rpow_natCast ((2 * x) ^ (ε / 500)) 2, ← Real.rpow_mul (by positivity)]; push_cast; ring_nf
  have hQ3_log : 2 * (1 + Real.log (⌊3 * Q⌋₊ : ℝ)) ^ 2 ≤ 2 * C_l ^ 2 * (3 * x) ^ (2 * (ε / 500)) := by
    have h3Q1 : 1 ≤ ⌊3 * Q⌋₊ := Nat.le_floor (by norm_cast; linarith)
    have h2 : 1 + Real.log (⌊3 * Q⌋₊ : ℝ) ≤ C_l * (3 * x) ^ (ε / 500) := by
      have := Real.log_le_log (by exact_mod_cast h3Q1) h3Q_le
      linarith [hlog_bd (3 * x) (by linarith)]
    calc 2 * (1 + Real.log (⌊3 * Q⌋₊ : ℝ)) ^ 2
        ≤ 2 * (C_l * (3 * x) ^ (ε / 500)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by have : (0 : ℝ) ≤ Real.log (⌊3 * Q⌋₊ : ℝ) := Real.log_nonneg (by exact_mod_cast h3Q1); linarith) h2 2) (by norm_num)
      _ = _ := by rw [mul_pow, ← Real.rpow_natCast ((3 * x) ^ (ε / 500)) 2, ← Real.rpow_mul (by positivity)]; push_cast; ring_nf
  have hH1_factor : ∀ n₁ ∈ I,
      1 + (H₁ : ℝ) * M / Q + A_abs * (H₁ : ℝ) / ((n₁ : ℝ) * Q) ≤ (2 + A_abs / c₁) * x ^ (ε / 100) := by
    intro n₁ hn₁
    have hn1_gt : K * L < (n₁ : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast (Finset.mem_Ioc.mp hn₁).1)
    have h1 : (H₁ : ℝ) * M / Q ≤ x ^ (ε / 100) := by
      rw [div_le_iff₀ hQpos]
      calc (H₁ : ℝ) * M ≤ ((Q / M) * x ^ (ε / 100)) * M := mul_le_mul_of_nonneg_right hH1 hMpos.le
        _ = x ^ (ε / 100) * Q := by field_simp
    have h2 : A_abs * (H₁ : ℝ) / ((n₁ : ℝ) * Q) ≤ (A_abs / c₁) * x ^ (ε / 100) := by
      have h1' : (H₁ : ℝ) / ((n₁ : ℝ) * Q) ≤ (x ^ (ε / 100)) / (c₁ * x) := by
        calc (H₁ : ℝ) / ((n₁ : ℝ) * Q)
            ≤ ((Q / M) * x ^ (ε / 100)) / ((K * L) * Q) :=
              div_le_div₀ (by positivity) hH1 (by positivity) (mul_le_mul_of_nonneg_right hn1_gt.le hQpos.le)
          _ = x ^ (ε / 100) / (K * L * M) := by field_simp
          _ ≤ x ^ (ε / 100) / (c₁ * x) := div_le_div_of_nonneg_left (by positivity) (by positivity) hKLM_lo
      have h2' : x ^ (ε / 100) / (c₁ * x) ≤ (1 / c₁) * x ^ (ε / 100) := by
        rw [div_mul_eq_div_div, one_div_mul_eq_div]; exact div_le_self (by positivity) hx1.le
      calc A_abs * (H₁ : ℝ) / ((n₁ : ℝ) * Q) = A_abs * ((H₁ : ℝ) / ((n₁ : ℝ) * Q)) := by ring
        _ ≤ A_abs * ((1 / c₁) * x ^ (ε / 100)) := mul_le_mul_of_nonneg_left (h1'.trans h2') (by positivity)
        _ = (A_abs / c₁) * x ^ (ε / 100) := by ring
    have hxpow1 : (1 : ℝ) ≤ x ^ (ε / 100) := Real.one_le_rpow hx1.le (by positivity)
    linarith
  set W_outer : ℝ :=
    (C_d1 * (4 * (c₂ + 1) * x) ^ (ε / 500)) *
    (C_d1 * (4 * (c₂ + 1) * x) ^ (ε / 500) * C_d2 * (A_abs * 4 * (c₂ + 1) * x) ^ (ε / 500)) *
    (C_tv * ((2 + A_abs / c₁) * x ^ (ε / 100)) / Q ^ 2) *
    (2 * C_l ^ 2 * (3 * x) ^ (2 * (ε / 500))) *
    (2 * A_abs * ((Q / M) * x ^ (ε / 100))) *
    (3 * Q / (K * L) + Real.sqrt (4 * K * L) * (3 + 4 * C_l * (4 * (c₂ + 1) * x) ^ (ε / 500)))
  have hper_en : ∀ e ∈ sqfreeDyadic E, ∀ n₁ ∈ I, ∀ n₂ ∈ I,
      ‖α n₁ * star (α n₂) *
        ∑ h ∈ Hset,
          ∑ q ∈ (Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q (a.natAbs * n₁ * n₂)),
            ((bumpFun ((q : ℝ) / Q) / ((q : ℝ) * ((q * e).totient : ℝ)) : ℝ) : ℂ) *
              bumpHat ((h : ℝ) * M / (q : ℝ)) *
              SwitchSqrt.eC (((a : ℝ) * (h : ℝ) * ((((n₁ : ZMod q)⁻¹).val : ℕ) : ℝ)) / (q : ℝ))‖ ≤
        (1 / (e.totient : ℝ)) * W_outer :=
    fun _ he _ hn₁ _ hn₂ => bfi_simple_per_en ha hε hB₀ hc₁ hc₂ hCtv hCd1 hCd2 hCl htv hd1 hd2 hlog_bd
      hx hQ1 hMpos hKL1 hQKL hE1 h4KL_le_x hQ3_log hH1 (hH1_factor _ hn₁) hα he hn₁ hn₂
  have hW_nn : 0 ≤ W_outer := by dsimp [W_outer]; positivity
  have hI_card : (I.card : ℝ) ≤ 4 * K * L :=
    (Nat.cast_le.mpr ((Nat.card_Ioc _ _).le.trans (Nat.sub_le _ _))).trans (Nat.floor_le (by positivity))
  have hstep_all : ‖tripleE1 a Q E M K L H₁ α‖ ≤
      (2 * C_l ^ 2 * (2 * x) ^ (2 * (ε / 500))) * (4 * K * L) ^ 2 * W_outer :=
    bfi_simple_outer_sum hW_nn hI_card he_sum hper_en
  have hCd2_1 : 1 ≤ C_d2 := by
    have h1 := hd2 1 le_rfl
    simp only [Nat.divisors_one, Finset.card_singleton, Nat.cast_one, Real.one_rpow, mul_one] at h1
    exact h1
  exact hstep_all.trans (bfi_simple_rpow_finish hε hε_le hc₁ hc₂ hCtv hCd1 hCd2_1 hCl_ge1 hA_ge1
    hx hKLM_lo hQpos hQ_hi hKLpos hKL_hi hMpos)

end

end MaynardReduction.TripleDispersion
