import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TypePrep

/- The rough divisor switch and paired moment estimates of PrepLemmas2,
SmallTypeIIPart2 and BrunTypeI. The free lower sieve threshold uses
the unconditional prime and Buchstab leaves.
Finite estimates adapted from Meredith2328, Goldbach
10ed3398bc0117481174ea2782e043bb1e15d31a, with the private TypePrep
and RoughWindows inputs in place of the original proof environment. -/
namespace MaynardReduction.TypePrep
open Finset Filter TripleBoxes TripleDispersion TripleBDH RoughWindows
open scoped BigOperators Classical
noncomputable section

theorem siegelWalfiszSubinterval_buchstabAlpha_all_P'
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C_SW : ℝ → ℝ, (∀ A, 0 < C_SW A) ∧
      ∀ (x N z₁ P' : ℝ), 16 ≤ x → 3 ≤ N → x ^ ε ≤ N → N ≤ 2 * x →
        SiegelWalfiszSubintervalAt 1 C_SW N
          (fun n => if IsRoughGt (z0Param x) n ∧ IsRoughGe P' n then
            (buchstabAlpha (z0Param x) z₁ n : ℂ) else 0) := by
  obtain ⟨C_b, hCbPos, hBuch⟩ := siegelWalfiszSubinterval_buchstabAlpha hε
  obtain ⟨C_p, hCpPos, hPr⟩ := siegelWalfiszSubinterval_prime hε
  let C_SW : ℝ → ℝ := fun A => max (C_b A) (C_p A)
  refine ⟨C_SW, fun A => lt_of_lt_of_le (hCbPos A) (le_max_left _ _), ?_⟩
  intro x N z₁ P' hx hN3 hNxEps hN2x
  by_cases hP'le : P' ≤ N
  · have h := hBuch x N z₁ P' hx hN3 hNxEps hN2x hP'le
    intro A hA L' U' hL' hU' d q hd hq b hcop
    exact (h A hA L' U' hL' hU' d q hd hq b hcop).trans
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)) (by positivity))
        (Real.rpow_nonneg (Real.log_nonneg (by linarith)) A))
  ·
    have hP'gt : N < P' := lt_of_not_ge hP'le
    let L₁ : ℕ := ⌈P'⌉₊
    let U₁ : ℕ := min ⌊2 * N⌋₊ ⌊z₁⌋₊
    have hPrimeSW := siegelWalfiszSubinterval_restrict_Icc (hPr x N hx hN3 hNxEps hN2x) L₁ U₁
    intro A hA L' U' hL' hU' d q hd hq b hcop
    have hEqSum :
        (∑ n ∈ (Finset.Icc L' U').filter (fun n => Nat.Coprime n d),
          (if IsRoughGt (z0Param x) n ∧ IsRoughGe P' n then (buchstabAlpha (z0Param x) z₁ n : ℂ) else 0) *
            apWeightC b q n) =
        (-1 : ℂ) * ∑ n ∈ (Finset.Icc L' U').filter (fun n => Nat.Coprime n d),
          (if n ∈ Finset.Icc L₁ U₁ then (if n.Prime ∧ z0Param x < (n : ℝ) then (1 : ℂ) else 0) else 0) *
            apWeightC b q n := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
      have hNfl3 : 3 ≤ ⌊N⌋₊ := Nat.le_floor (by norm_num; linarith)
      have hn4 : 4 ≤ n := by omega
      have hnLe2N : n ≤ ⌊2 * N⌋₊ := hnI.2.trans hU'
      have hnLe2NR : (n : ℝ) ≤ 2 * N := (Nat.cast_le.mpr hnLe2N).trans (Nat.floor_le (by linarith))
      rw [← mul_assoc]
      congr 1
      by_cases hR : IsRoughGt (z0Param x) n ∧ IsRoughGe P' n
      · simp only [eq_true hR, ↓reduceIte]

        have hnPr : n.Prime := by
          let p := n.minFac
          have hpPr : p.Prime := Nat.minFac_prime (by omega)
          have hpDvd : p ∣ n := Nat.minFac_dvd n
          have hpGe : P' ≤ (p : ℝ) := hR.2 p hpPr hpDvd
          have hdiv1 : n / p = 1 := by
            by_contra hne1
            have hdivGe2 : 2 ≤ n / p := by
              have hpos : 1 ≤ n / p := Nat.pos_of_ne_zero fun h0 => by
                have := Nat.mul_div_cancel' hpDvd; rw [h0, mul_zero] at this; omega
              omega
            let q' := (n / p).minFac
            have hqPr : q'.Prime := Nat.minFac_prime (by omega)
            have hqDvd : q' ∣ n := (Nat.minFac_dvd _).trans (Nat.div_dvd_of_dvd hpDvd)
            have hqGe : P' ≤ (q' : ℝ) := hR.2 q' hqPr hqDvd
            have hqLe : q' ≤ n / p := Nat.le_of_dvd (by omega) (Nat.minFac_dvd _)
            have hProd : (p : ℝ) * (q' : ℝ) ≤ (n : ℝ) := by
              have h1 : p * q' ≤ p * (n / p) := Nat.mul_le_mul_left p hqLe
              rw [Nat.mul_div_cancel' hpDvd] at h1
              exact_mod_cast h1
            have hBig : 2 * N < (p : ℝ) * (q' : ℝ) := by nlinarith only [hpGe, hqGe, hP'gt, hN3]
            linarith only [hProd, hBig, hnLe2NR]
          have hEqP : p = n := by
            have := Nat.mul_div_cancel' hpDvd; rw [hdiv1, mul_one] at this; exact this
          exact hEqP ▸ hpPr
        have hgtZ : z0Param x < (n : ℝ) := hR.1 n hnPr dvd_rfl
        have hgeP' : P' ≤ (n : ℝ) := hR.2 n hnPr dvd_rfl
        have hL1le : L₁ ≤ n := Nat.ceil_le.mpr hgeP'
        by_cases hnz1 : (n : ℝ) ≤ z₁
        · have hnLeZ1 : n ≤ ⌊z₁⌋₊ := Nat.le_floor hnz1
          have hIn : n ∈ Finset.Icc L₁ U₁ := Finset.mem_Icc.mpr ⟨hL1le, le_min hnLe2N hnLeZ1⟩
          simp only [hIn, hnPr, hgtZ, and_self, ↓reduceIte, mul_one]
          dsimp [buchstabAlpha]
          have hCond : 1 ≤ n ∧ ∀ r ∈ n.primeFactors, z0Param x < (r : ℝ) ∧ (r : ℝ) ≤ z₁ := by
            refine ⟨by omega, fun r hr => ?_⟩
            rw [hnPr.primeFactors, Finset.mem_singleton] at hr
            subst hr; exact ⟨hgtZ, hnz1⟩
          simp only [eq_true hCond, ↓reduceIte]
          rw [ArithmeticFunction.moebius_apply_prime hnPr]; norm_num
        · have hNotIn : n ∉ Finset.Icc L₁ U₁ := by
            intro hmem
            have hnLeU : n ≤ ⌊z₁⌋₊ := (Finset.mem_Icc.mp hmem).2.trans (min_le_right _ _)
            by_cases hz1nn : 0 ≤ z₁
            · exact hnz1 ((Nat.cast_le.mpr hnLeU).trans (Nat.floor_le hz1nn))
            · have : ⌊z₁⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
              omega
          simp only [hNotIn, ↓reduceIte, mul_zero]
          dsimp [buchstabAlpha]
          have hNotCond : ¬ (1 ≤ n ∧ ∀ r ∈ n.primeFactors, z0Param x < (r : ℝ) ∧ (r : ℝ) ≤ z₁) := fun h =>
            hnz1 (h.2 n (by rw [hnPr.primeFactors]; exact Finset.mem_singleton_self n)).2
          simp only [eq_false hNotCond, ↓reduceIte]; simp
      · simp only [eq_false hR, ↓reduceIte]
        by_cases hIn : n ∈ Finset.Icc L₁ U₁
        · by_cases hPrZ : n.Prime ∧ z0Param x < (n : ℝ)
          · exfalso
            apply hR
            have hgeP' : P' ≤ (n : ℝ) := (Nat.le_ceil P').trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hIn).1)
            refine ⟨fun r hr hrd => ?_, fun r hr hrd => ?_⟩
            · rw [(Nat.prime_dvd_prime_iff_eq hr hPrZ.1).mp hrd]; exact hPrZ.2
            · rw [(Nat.prime_dvd_prime_iff_eq hr hPrZ.1).mp hrd]; exact hgeP'
          · simp [hIn, hPrZ]
        · simp [hIn]
    rw [hEqSum, norm_mul, norm_neg, norm_one, one_mul]
    exact (hPrimeSW A hA L' U' hL' hU' d q hd hq b hcop).trans
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)) (by positivity))
        (Real.rpow_nonneg (Real.log_nonneg (by linarith)) A))

lemma buchstab_one_step_ge {z₂ w : ℝ} (hw : z₂ < w) {m : ℕ} (hm : 1 ≤ m) :
    (if IsRoughGe w m then (1 : ℝ) else 0) =
      (if IsRoughGt z₂ m then (1 : ℝ) else 0) -
        ∑ p ∈ m.primeFactors.filter (fun p : ℕ => z₂ < (p : ℝ) ∧ (p : ℝ) < w),
          if IsRoughGe (p : ℝ) (m / p) then (1 : ℝ) else 0 := by
  have hm0 : m ≠ 0 := by omega
  by_cases hgt : IsRoughGt z₂ m
  · simp only [hgt, ite_true]
    let S := m.primeFactors.filter (fun p : ℕ => z₂ < (p : ℝ) ∧ (p : ℝ) < w)
    by_cases hS : S.Nonempty
    · have hNotGe : ¬ IsRoughGe w m := by
        obtain ⟨p, hp⟩ := hS
        obtain ⟨hpf, _, hpw⟩ := Finset.mem_filter.mp hp
        intro hge
        exact not_lt.mpr (hge p (Nat.prime_of_mem_primeFactors hpf) (Nat.dvd_of_mem_primeFactors hpf)) hpw
      simp only [hNotGe, ite_false]
      let p₀ := S.min' hS
      have hp0Mem : p₀ ∈ S := Finset.min'_mem S hS
      have hp0Pr : p₀.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp0Mem).1
      have hp0Dvd : p₀ ∣ m := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp0Mem).1
      have hSum1 : (∑ p ∈ S, if IsRoughGe (p : ℝ) (m / p) then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single p₀]
        · have hge : IsRoughGe (p₀ : ℝ) (m / p₀) := by
            intro q hqPr hqDvd
            have hqDvdM : q ∣ m := hqDvd.trans (Nat.div_dvd_of_dvd hp0Dvd)
            have hqGtZ2 : z₂ < (q : ℝ) := hgt q hqPr hqDvdM
            by_cases hqw : (q : ℝ) < w
            · have hqS : q ∈ S := Finset.mem_filter.mpr
                ⟨Nat.mem_primeFactors.mpr ⟨hqPr, hqDvdM, hm0⟩, hqGtZ2, hqw⟩
              exact_mod_cast Finset.min'_le S q hqS
            · have hp0w : (p₀ : ℝ) < w := (Finset.mem_filter.mp hp0Mem).2.2
              linarith
          simp [hge]
        · intro p hp hne
          have hlt : p₀ < p := lt_of_le_of_ne (Finset.min'_le S p hp) hne.symm
          have hpPr : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
          have hpDvd : p ∣ m := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1
          have hNotGeP : ¬ IsRoughGe (p : ℝ) (m / p) := by
            intro hge
            have hcop : Nat.Coprime p₀ p := (Nat.coprime_primes hp0Pr hpPr).mpr hlt.ne
            have hp0DvdDiv : p₀ ∣ m / p := by
              have hmul : p * (m / p) = m := Nat.mul_div_cancel' hpDvd
              exact hcop.dvd_of_dvd_mul_left (hmul.symm ▸ hp0Dvd)
            have := hge p₀ hp0Pr hp0DvdDiv
            have : (p₀ : ℝ) < (p : ℝ) := by exact_mod_cast hlt
            linarith
          simp [hNotGeP]
        · intro hnot; exact absurd hp0Mem hnot
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      have hGe : IsRoughGe w m := by
        intro q hqPr hqDvd
        by_contra! hlt
        have hqS : q ∈ S := Finset.mem_filter.mpr
          ⟨Nat.mem_primeFactors.mpr ⟨hqPr, hqDvd, hm0⟩, hgt q hqPr hqDvd, hlt⟩
        rw [hS] at hqS; exact Finset.notMem_empty _ hqS
      simp [S, hS, hGe]
  · have hNotGe : ¬ IsRoughGe w m := fun hge =>
      hgt fun q hqPr hqDvd => lt_of_lt_of_le hw (hge q hqPr hqDvd)
    simp only [hgt, hNotGe, ite_false]
    have hEx : ∃ q, q.Prime ∧ q ∣ m ∧ (q : ℝ) ≤ z₂ := by
      by_contra hno; push Not at hno; exact hgt hno
    obtain ⟨q, hqPr, hqDvd, hqLe⟩ := hEx
    have hZero : (∑ p ∈ m.primeFactors.filter (fun p : ℕ => z₂ < (p : ℝ) ∧ (p : ℝ) < w),
        if IsRoughGe (p : ℝ) (m / p) then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      obtain ⟨hpf, hpGt, _⟩ := Finset.mem_filter.mp hp
      have hpPr := Nat.prime_of_mem_primeFactors hpf
      have hpDvd := Nat.dvd_of_mem_primeFactors hpf
      have hqNe : q ≠ p := fun h => by subst h; linarith
      have hcop : Nat.Coprime q p := (Nat.coprime_primes hqPr hpPr).mpr hqNe
      have hqDiv : q ∣ m / p := hcop.dvd_of_dvd_mul_left ((Nat.mul_div_cancel' hpDvd).symm ▸ hqDvd)
      have hNot : ¬ IsRoughGe (p : ℝ) (m / p) := fun hge => by
        have := hge q hqPr hqDiv; linarith
      simp [hNot]
    linarith

lemma buchstab_one_step_gt {z₂ z₁ : ℝ} (hz : z₂ ≤ z₁) {n : ℕ} (hn : 1 ≤ n) :
    (if IsRoughGt z₁ n then (1 : ℝ) else 0) =
      (if IsRoughGt z₂ n then (1 : ℝ) else 0) -
        ∑ p ∈ n.primeFactors.filter (fun p : ℕ => z₂ < (p : ℝ) ∧ (p : ℝ) ≤ z₁),
          if IsRoughGe (p : ℝ) (n / p) then (1 : ℝ) else 0 := by
  have hn0 : n ≠ 0 := by omega
  by_cases hgt : IsRoughGt z₂ n
  · simp only [hgt, ite_true]
    let S := n.primeFactors.filter (fun p : ℕ => z₂ < (p : ℝ) ∧ (p : ℝ) ≤ z₁)
    by_cases hS : S.Nonempty
    · have hNotGt : ¬ IsRoughGt z₁ n := by
        obtain ⟨p, hp⟩ := hS
        obtain ⟨hpf, _, hpz⟩ := Finset.mem_filter.mp hp
        intro h1
        exact not_le.mpr (h1 p (Nat.prime_of_mem_primeFactors hpf) (Nat.dvd_of_mem_primeFactors hpf)) hpz
      simp only [hNotGt, ite_false]
      let p₀ := S.min' hS
      have hp0Mem : p₀ ∈ S := Finset.min'_mem S hS
      have hp0Pr : p₀.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp0Mem).1
      have hp0Dvd : p₀ ∣ n := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp0Mem).1
      have hSum1 : (∑ p ∈ S, if IsRoughGe (p : ℝ) (n / p) then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single p₀]
        · have hge : IsRoughGe (p₀ : ℝ) (n / p₀) := by
            intro q hqPr hqDvd
            have hqDvdN : q ∣ n := hqDvd.trans (Nat.div_dvd_of_dvd hp0Dvd)
            have hqGtZ2 : z₂ < (q : ℝ) := hgt q hqPr hqDvdN
            by_cases hqz : (q : ℝ) ≤ z₁
            · have hqS : q ∈ S := Finset.mem_filter.mpr
                ⟨Nat.mem_primeFactors.mpr ⟨hqPr, hqDvdN, hn0⟩, hqGtZ2, hqz⟩
              exact_mod_cast Finset.min'_le S q hqS
            · have hp0z : (p₀ : ℝ) ≤ z₁ := (Finset.mem_filter.mp hp0Mem).2.2
              linarith
          simp [hge]
        · intro p hp hne
          have hlt : p₀ < p := lt_of_le_of_ne (Finset.min'_le S p hp) hne.symm
          have hpPr : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
          have hpDvd : p ∣ n := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1
          have hNotGeP : ¬ IsRoughGe (p : ℝ) (n / p) := by
            intro hge
            have hcop : Nat.Coprime p₀ p := (Nat.coprime_primes hp0Pr hpPr).mpr hlt.ne
            have hp0DvdDiv : p₀ ∣ n / p := hcop.dvd_of_dvd_mul_left ((Nat.mul_div_cancel' hpDvd).symm ▸ hp0Dvd)
            have := hge p₀ hp0Pr hp0DvdDiv
            have : (p₀ : ℝ) < (p : ℝ) := by exact_mod_cast hlt
            linarith
          simp [hNotGeP]
        · intro hnot; exact absurd hp0Mem hnot
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      have hGt1 : IsRoughGt z₁ n := by
        intro q hqPr hqDvd
        by_contra! hle
        have hqS : q ∈ S := Finset.mem_filter.mpr
          ⟨Nat.mem_primeFactors.mpr ⟨hqPr, hqDvd, hn0⟩, hgt q hqPr hqDvd, hle⟩
        rw [hS] at hqS; exact Finset.notMem_empty _ hqS
      simp [S, hS, hGt1]
  · have hNotGt : ¬ IsRoughGt z₁ n := fun h1 =>
      hgt fun q hqPr hqDvd => lt_of_le_of_lt hz (h1 q hqPr hqDvd)
    simp only [hgt, hNotGt, ite_false]
    have hEx : ∃ q, q.Prime ∧ q ∣ n ∧ (q : ℝ) ≤ z₂ := by
      by_contra hno; push Not at hno; exact hgt hno
    obtain ⟨q, hqPr, hqDvd, hqLe⟩ := hEx
    have hZero : (∑ p ∈ n.primeFactors.filter (fun p : ℕ => z₂ < (p : ℝ) ∧ (p : ℝ) ≤ z₁),
        if IsRoughGe (p : ℝ) (n / p) then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      obtain ⟨hpf, hpGt, _⟩ := Finset.mem_filter.mp hp
      have hpPr := Nat.prime_of_mem_primeFactors hpf
      have hpDvd := Nat.dvd_of_mem_primeFactors hpf
      have hqNe : q ≠ p := fun h => by subst h; linarith
      have hcop : Nat.Coprime q p := (Nat.coprime_primes hqPr hpPr).mpr hqNe
      have hqDiv : q ∣ n / p := hcop.dvd_of_dvd_mul_left ((Nat.mul_div_cancel' hpDvd).symm ▸ hqDvd)
      have hNot : ¬ IsRoughGe (p : ℝ) (n / p) := fun hge => by
        have := hge q hqPr hqDiv; linarith
      simp [hNot]
    linarith

set_option maxHeartbeats 2200000 in
theorem buchstab_truncation {z₂ z₁ y : ℝ} (hz : z₂ ≤ z₁) (hy : 1 ≤ y) {n : ℕ} (hn : 1 ≤ n) :
    (if IsRoughGt z₁ n then (1 : ℝ) else 0) =
      (∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ y),
        buchstabAlpha z₂ z₁ d * (if IsRoughGt z₂ (n / d) then (1 : ℝ) else 0)) -
      (∑ p ∈ n.primeFactors.filter (fun p : ℕ => z₂ < (p : ℝ) ∧ (p : ℝ) ≤ z₁),
        ∑ d ∈ (n / p).divisors.filter (fun d : ℕ => (d : ℝ) ≤ y ∧ y < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d),
          buchstabAlpha z₂ z₁ d * (if IsRoughGe (p : ℝ) (n / (d * p)) then (1 : ℝ) else 0)) := by
  have hn0 : n ≠ 0 := by omega
  let Dset : ℕ → Finset ℕ := fun r =>
    n.divisors.filter (fun d : ℕ =>
      Squarefree d ∧ d.primeFactors.card = r ∧ (d : ℝ) ≤ y ∧
      ∀ p ∈ d.primeFactors, z₂ < (p : ℝ) ∧ (p : ℝ) ≤ z₁)
  let T : ℕ → ℝ := fun r =>
    ∑ d ∈ Dset r, if IsRoughGt z₂ (n / d) then (1 : ℝ) else 0
  let U : ℕ → ℝ := fun r =>
    if r = 0 then (if IsRoughGt z₁ n then (1 : ℝ) else 0)
    else ∑ d ∈ Dset r, if IsRoughGe (d.minFac : ℝ) (n / d) then (1 : ℝ) else 0
  let V : ℕ → ℝ := fun r =>
    ∑ p ∈ n.primeFactors.filter (fun p : ℕ => z₂ < (p : ℝ) ∧ (p : ℝ) ≤ z₁),
      ∑ d ∈ (n / p).divisors.filter (fun d : ℕ =>
        Squarefree d ∧ d.primeFactors.card = r ∧ (d : ℝ) ≤ y ∧ y < (d : ℝ) * (p : ℝ) ∧
        IsRoughGt (p : ℝ) d ∧ ∀ q ∈ d.primeFactors, z₂ < (q : ℝ) ∧ (q : ℝ) ≤ z₁),
        if IsRoughGe (p : ℝ) (n / (d * p)) then (1 : ℝ) else 0

  have hStep0 : T 0 - U 0 = U 1 + V 0 := by
    have hD0 : Dset 0 = {1} := by
      ext d; simp only [Dset, Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hdvd, _⟩, hsq, hcard, _, _⟩
        have hd0 : d ≠ 0 := fun h => by rw [h, zero_dvd_iff] at hdvd; exact hn0 hdvd
        have hpfEmpty : d.primeFactors = ∅ := Finset.card_eq_zero.mp hcard
        by_contra hne1
        have hp := Nat.minFac_prime hne1
        have hmem : d.minFac ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd d, hd0⟩
        rw [hpfEmpty] at hmem; exact Finset.notMem_empty _ hmem
      · rintro rfl; exact ⟨⟨one_dvd n, hn0⟩, squarefree_one, by simp, by simpa using hy, by simp⟩
    have hD1 : Dset 1 = n.primeFactors.filter (fun p : ℕ => z₂ < (p : ℝ) ∧ (p : ℝ) ≤ z₁ ∧ (p : ℝ) ≤ y) := by
      ext d; simp only [Dset, Finset.mem_filter, Nat.mem_divisors, Nat.mem_primeFactors]
      constructor
      · rintro ⟨⟨hdvd, _⟩, hsq, hcard, hdy, hall⟩
        have hd0 : d ≠ 0 := fun h => by rw [h, zero_dvd_iff] at hdvd; exact hn0 hdvd
        obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard
        have hpMem : p ∈ d.primeFactors := by rw [hp]; exact Finset.mem_singleton_self p
        have hpPr : p.Prime := Nat.prime_of_mem_primeFactors hpMem
        have hdEqP : d = p := by
          have hprod := Nat.prod_primeFactors_of_squarefree hsq
          rw [hp, Finset.prod_singleton] at hprod; exact hprod.symm
        subst hdEqP
        exact ⟨⟨hpPr, hdvd, hn0⟩, (hall d (Nat.mem_primeFactors.mp hpMem)).1, (hall d (Nat.mem_primeFactors.mp hpMem)).2, hdy⟩
      · rintro ⟨⟨hpr, hdvd, _⟩, hgt, hle, hdy⟩
        refine ⟨⟨hdvd, hn0⟩, hpr.squarefree, ?_, hdy, ?_⟩
        · rw [hpr.primeFactors]; simp
        · intro q hq
          have hqd : q = d := (Nat.prime_dvd_prime_iff_eq hq.1 hpr).mp hq.2.1
          subst hqd; exact ⟨hgt, hle⟩
    have hT0 : T 0 = if IsRoughGt z₂ n then (1 : ℝ) else 0 := by
      dsimp [T]; rw [hD0, Finset.sum_singleton, Nat.div_one]
    have hU0 : U 0 = if IsRoughGt z₁ n then (1 : ℝ) else 0 := by simp [U]
    have hU1 : U 1 = ∑ p ∈ n.primeFactors.filter (fun p : ℕ => z₂ < (p : ℝ) ∧ (p : ℝ) ≤ z₁),
        if (p : ℝ) ≤ y then (if IsRoughGe (p : ℝ) (n / p) then (1 : ℝ) else 0) else 0 := by
      dsimp [U]
      rw [hD1,
        ← Finset.sum_filter (f := fun p : ℕ => if IsRoughGe (p : ℝ) (n / p) then (1 : ℝ) else 0)]
      refine Finset.sum_congr (by ext p; simp only [Finset.mem_filter]; tauto) fun p hp => ?_
      have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
      rw [hpr.minFac_eq]
    have hV0 : V 0 = ∑ p ∈ n.primeFactors.filter (fun p : ℕ => z₂ < (p : ℝ) ∧ (p : ℝ) ≤ z₁),
        if ¬ (p : ℝ) ≤ y then (if IsRoughGe (p : ℝ) (n / p) then (1 : ℝ) else 0) else 0 := by
      dsimp [V]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpDvd : p ∣ n := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      have hnp0 : n / p ≠ 0 := by
        have := Nat.mul_div_cancel' hpDvd; intro h; rw [h, mul_zero] at this; exact hn0 this.symm
      by_cases hpy : (p : ℝ) ≤ y
      · simp only [hpy, not_true_eq_false, ite_false]
        refine Finset.sum_eq_zero fun d hd => ?_
        obtain ⟨hdDiv, hsq, hcard, hdy, hlt, _, _⟩ := Finset.mem_filter.mp hd
        have hd0 : d ≠ 0 := fun hd0 => by
          have hdvd := (Nat.mem_divisors.mp hdDiv).1
          rw [hd0, zero_dvd_iff] at hdvd; exact hnp0 hdvd
        have hd1 : d = 1 := by
          by_contra hne1
          have hmem : d.minFac ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hne1, Nat.minFac_dvd d, hd0⟩
          rw [Finset.card_eq_zero.mp hcard] at hmem; exact Finset.notMem_empty _ hmem
        subst hd1; simp at hlt; linarith
      · simp only [hpy, not_false_eq_true, ite_true]
        have hFilt1 : (n / p).divisors.filter (fun d : ℕ =>
            Squarefree d ∧ d.primeFactors.card = 0 ∧ (d : ℝ) ≤ y ∧ y < (d : ℝ) * (p : ℝ) ∧
            IsRoughGt (p : ℝ) d ∧ ∀ q ∈ d.primeFactors, z₂ < (q : ℝ) ∧ (q : ℝ) ≤ z₁) = {1} := by
          ext d; simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨hdvd, _⟩, _, hcard, _, _, _, _⟩
            have hd0 : d ≠ 0 := fun h => by rw [h, zero_dvd_iff] at hdvd; exact hnp0 hdvd
            by_contra hne1
            have hmem : d.minFac ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hne1, Nat.minFac_dvd d, hd0⟩
            rw [Finset.card_eq_zero.mp hcard] at hmem; exact Finset.notMem_empty _ hmem
          · rintro rfl
            refine ⟨⟨one_dvd _, hnp0⟩, squarefree_one, by simp, hy, by simpa using lt_of_not_ge hpy, ?_, by simp⟩
            intro q hqPr hq1; exact absurd (Nat.eq_one_of_dvd_one hq1) hqPr.ne_one
        rw [hFilt1, Finset.sum_singleton, one_mul]
    rw [hT0, hU0, hU1, hV0, ← Finset.sum_add_distrib]
    have hComb : (∑ p ∈ n.primeFactors.filter (fun p : ℕ => z₂ < (p : ℝ) ∧ (p : ℝ) ≤ z₁),
        ((if (p : ℝ) ≤ y then (if IsRoughGe (p : ℝ) (n / p) then (1 : ℝ) else 0) else 0) +
         (if ¬ (p : ℝ) ≤ y then (if IsRoughGe (p : ℝ) (n / p) then (1 : ℝ) else 0) else 0))) =
        ∑ p ∈ n.primeFactors.filter (fun p : ℕ => z₂ < (p : ℝ) ∧ (p : ℝ) ≤ z₁),
          if IsRoughGe (p : ℝ) (n / p) then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun p _ => by by_cases h : (p : ℝ) ≤ y <;> simp [h]
    rw [hComb]
    linarith [buchstab_one_step_gt hz hn]

  have hStepR : ∀ r : ℕ, 1 ≤ r → T r - U r = U (r + 1) + V r := by
    intro r hr
    have hSub : T r - U r = ∑ d ∈ Dset r,
        ∑ p ∈ (n / d).primeFactors.filter (fun p : ℕ => z₂ < (p : ℝ) ∧ (p : ℝ) < (d.minFac : ℝ)),
          if IsRoughGe (p : ℝ) (n / (d * p)) then (1 : ℝ) else 0 := by
      dsimp [T, U]
      simp only [show r ≠ 0 by omega, ite_false, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d hd => ?_
      obtain ⟨hdDiv, _hsq, hcard, _hdy, hall⟩ := Finset.mem_filter.mp hd
      have hdDvd : d ∣ n := (Nat.mem_divisors.mp hdDiv).1
      have hd0 : d ≠ 0 := fun h => by rw [h, zero_dvd_iff] at hdDvd; exact hn0 hdDvd
      have hdNe1 : d ≠ 1 := fun h => by subst h; simp at hcard; omega
      have hminMem : d.minFac ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hdNe1, Nat.minFac_dvd d, hd0⟩
      have hminGt : z₂ < (d.minFac : ℝ) := (hall d.minFac hminMem).1
      have hnd1 : 1 ≤ n / d := Nat.pos_of_ne_zero fun h => by
        have := Nat.mul_div_cancel' hdDvd; rw [h, mul_zero] at this; exact hn0 this.symm
      have h1 := buchstab_one_step_ge hminGt hnd1
      have hDivEq : ∀ p : ℕ, (n / d) / p = n / (d * p) := fun p => Nat.div_div_eq_div_mul n d p
      simp_rw [hDivEq] at h1
      linarith

    have hSplitY :
        (∑ d ∈ Dset r, ∑ p ∈ (n / d).primeFactors.filter (fun p : ℕ => z₂ < (p : ℝ) ∧ (p : ℝ) < (d.minFac : ℝ)),
          if IsRoughGe (p : ℝ) (n / (d * p)) then (1 : ℝ) else 0) =
        (∑ d ∈ Dset r, ∑ p ∈ (n / d).primeFactors.filter (fun p : ℕ =>
            z₂ < (p : ℝ) ∧ (p : ℝ) < (d.minFac : ℝ) ∧ (d : ℝ) * (p : ℝ) ≤ y),
          if IsRoughGe (p : ℝ) (n / (d * p)) then (1 : ℝ) else 0) +
        (∑ d ∈ Dset r, ∑ p ∈ (n / d).primeFactors.filter (fun p : ℕ =>
            z₂ < (p : ℝ) ∧ (p : ℝ) < (d.minFac : ℝ) ∧ y < (d : ℝ) * (p : ℝ)),
          if IsRoughGe (p : ℝ) (n / (d * p)) then (1 : ℝ) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      have hU : (n / d).primeFactors.filter (fun p : ℕ => z₂ < (p : ℝ) ∧ (p : ℝ) < (d.minFac : ℝ)) =
          (n / d).primeFactors.filter (fun p : ℕ => z₂ < (p : ℝ) ∧ (p : ℝ) < (d.minFac : ℝ) ∧ (d : ℝ) * (p : ℝ) ≤ y) ∪
          (n / d).primeFactors.filter (fun p : ℕ => z₂ < (p : ℝ) ∧ (p : ℝ) < (d.minFac : ℝ) ∧ y < (d : ℝ) * (p : ℝ)) := by
        ext p; simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨h1, h2, h3⟩; rcases le_or_gt ((d : ℝ) * (p : ℝ)) y with hle | hgt
          · left; exact ⟨h1, h2, h3, hle⟩
          · right; exact ⟨h1, h2, h3, hgt⟩
        · rintro (⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩) <;> exact ⟨h1, h2, h3⟩
      have hDisj : Disjoint
          ((n / d).primeFactors.filter (fun p : ℕ => z₂ < (p : ℝ) ∧ (p : ℝ) < (d.minFac : ℝ) ∧ (d : ℝ) * (p : ℝ) ≤ y))
          ((n / d).primeFactors.filter (fun p : ℕ => z₂ < (p : ℝ) ∧ (p : ℝ) < (d.minFac : ℝ) ∧ y < (d : ℝ) * (p : ℝ))) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => not_lt.mpr h1.2.2 h2.2.2
      rw [hU, Finset.sum_union hDisj]

    have hPartA :
        (∑ d ∈ Dset r, ∑ p ∈ (n / d).primeFactors.filter (fun p : ℕ =>
            z₂ < (p : ℝ) ∧ (p : ℝ) < (d.minFac : ℝ) ∧ (d : ℝ) * (p : ℝ) ≤ y),
          if IsRoughGe (p : ℝ) (n / (d * p)) then (1 : ℝ) else 0) = U (r + 1) := by
      dsimp [U]
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun x _ => x.1 * x.2) ?_ ?_ ?_ ?_
      · rintro ⟨d, p⟩ hdp
        obtain ⟨hd, hp⟩ := Finset.mem_sigma.mp hdp
        obtain ⟨hdDiv, hsq, hcard, _hdy, hall⟩ := Finset.mem_filter.mp hd
        obtain ⟨hpf, hpGt, hpLtMin, hdpy⟩ := Finset.mem_filter.mp hp
        have hdDvd : d ∣ n := (Nat.mem_divisors.mp hdDiv).1
        have hd0 : d ≠ 0 := fun h => by rw [h, zero_dvd_iff] at hdDvd; exact hn0 hdDvd
        have hdNe1 : d ≠ 1 := fun h => by subst h; simp at hcard; omega
        have hpPr : p.Prime := Nat.prime_of_mem_primeFactors hpf
        have hpDvdNd : p ∣ n / d := Nat.dvd_of_mem_primeFactors hpf
        have hdpDvd : d * p ∣ n := by
          obtain ⟨k, hk⟩ := hpDvdNd
          exact ⟨k, by have := Nat.mul_div_cancel' hdDvd; rw [hk] at this; linarith⟩
        have hpLtN : p < d.minFac := by exact_mod_cast hpLtMin
        have hNotDvd : ¬ p ∣ d := fun h => not_lt.mpr (Nat.minFac_le_of_dvd hpPr.two_le h) hpLtN
        have hcop : Nat.Coprime d p := (hpPr.coprime_iff_not_dvd.mpr hNotDvd).symm
        have hsqDP : Squarefree (d * p) := (Nat.squarefree_mul hcop).mpr ⟨hsq, hpPr.squarefree⟩
        have hpfDP : (d * p).primeFactors = insert p d.primeFactors := by
          rw [Nat.primeFactors_mul hd0 hpPr.ne_zero, hpPr.primeFactors, Finset.union_comm, Finset.singleton_union]
        have hpNotIn : p ∉ d.primeFactors := fun h => hNotDvd (Nat.dvd_of_mem_primeFactors h)
        have hcardDP : (d * p).primeFactors.card = r + 1 := by
          rw [hpfDP, Finset.card_insert_of_notMem hpNotIn, hcard]
        have hminZ1 : (d.minFac : ℝ) ≤ z₁ :=
          (hall d.minFac (Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hdNe1, Nat.minFac_dvd d, hd0⟩)).2
        refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdpDvd, hn0⟩, hsqDP, hcardDP,
          by simpa [Nat.cast_mul] using hdpy, ?_⟩
        intro q hq
        rw [hpfDP, Finset.mem_insert] at hq
        rcases hq with rfl | hqD
        · exact ⟨hpGt, le_of_lt (lt_of_lt_of_le hpLtMin hminZ1)⟩
        · exact hall q hqD
      · rintro ⟨d₁, p₁⟩ h1 ⟨d₂, p₂⟩ h2 heq
        dsimp only at heq
        have hMinEq : ∀ (d p : ℕ), ⟨d, p⟩ ∈ (Dset r).sigma (fun d => (n / d).primeFactors.filter
            (fun p : ℕ => z₂ < (p : ℝ) ∧ (p : ℝ) < (d.minFac : ℝ) ∧ (d : ℝ) * (p : ℝ) ≤ y)) →
            (d * p).minFac = p := by
          intro d p hmem
          obtain ⟨hd, hp⟩ := Finset.mem_sigma.mp hmem
          obtain ⟨hdDiv, _, hcard, _, _⟩ := Finset.mem_filter.mp hd
          obtain ⟨hpf, _, hpLtMin, _⟩ := Finset.mem_filter.mp hp
          have hd0 : d ≠ 0 := fun h => by
            have hdvd := (Nat.mem_divisors.mp hdDiv).1
            dsimp only at hdvd; rw [h, zero_dvd_iff] at hdvd; exact hn0 hdvd
          have hpPr : p.Prime := Nat.prime_of_mem_primeFactors hpf
          have hpLtN : p < d.minFac := by exact_mod_cast hpLtMin
          have h1le : (d * p).minFac ≤ p := Nat.minFac_le_of_dvd hpPr.two_le (dvd_mul_left p d)
          have hdpNe1 : d * p ≠ 1 := fun h => hpPr.ne_one (Nat.eq_one_of_mul_eq_one_left h)
          have h2le : p ≤ (d * p).minFac := by
            have hprM := Nat.minFac_prime hdpNe1
            have hdvdM := Nat.minFac_dvd (d * p)
            rcases hprM.dvd_mul.mp hdvdM with hdd | hdp
            · exact le_of_lt (lt_of_lt_of_le hpLtN (Nat.minFac_le_of_dvd hprM.two_le hdd))
            · exact ((Nat.prime_dvd_prime_iff_eq hprM hpPr).mp hdp).symm.le
          omega
        have hpEq : p₁ = p₂ := by rw [← hMinEq d₁ p₁ h1, ← hMinEq d₂ p₂ h2, heq]
        subst hpEq
        have hp0 : 0 < p₁ := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_sigma.mp h1).2).1).pos
        have hdEq : d₁ = d₂ := Nat.eq_of_mul_eq_mul_right hp0 heq
        subst hdEq; rfl
      · intro d' hd'
        obtain ⟨hd'Div, hsq', hcard', hd'y, hall'⟩ := Finset.mem_filter.mp hd'
        have hd'Dvd : d' ∣ n := (Nat.mem_divisors.mp hd'Div).1
        have hd'0 : d' ≠ 0 := fun h => by rw [h, zero_dvd_iff] at hd'Dvd; exact hn0 hd'Dvd
        have hd'Ne1 : d' ≠ 1 := fun h => by subst h; simp at hcard'
        let p := d'.minFac
        let d := d' / p
        have hpPr : p.Prime := Nat.minFac_prime hd'Ne1
        have hpDvd : p ∣ d' := Nat.minFac_dvd d'
        have hmul : d * p = d' := Nat.div_mul_cancel hpDvd
        have hd0 : d ≠ 0 := fun h => by rw [h, zero_mul] at hmul; exact hd'0 hmul.symm
        have hNotDvd : ¬ p ∣ d := by
          intro h
          have hpp : p * p ∣ d' := by rw [← hmul]; exact mul_dvd_mul_right h p
          exact hpPr.ne_one (Nat.isUnit_iff.mp (hsq' p hpp))
        have hcop : Nat.Coprime d p := (hpPr.coprime_iff_not_dvd.mpr hNotDvd).symm
        have hsqD : Squarefree d := (Nat.squarefree_mul hcop).mp (hmul.symm ▸ hsq') |>.1
        have hpfEq : d'.primeFactors = insert p d.primeFactors := by
          rw [← hmul, Nat.primeFactors_mul hd0 hpPr.ne_zero, hpPr.primeFactors, Finset.union_comm, Finset.singleton_union]
        have hpNotIn : p ∉ d.primeFactors := fun h => hNotDvd (Nat.dvd_of_mem_primeFactors h)
        have hcardD : d.primeFactors.card = r := by
          rw [hpfEq, Finset.card_insert_of_notMem hpNotIn] at hcard'; omega
        have hdNe1 : d ≠ 1 := fun h => by rw [h] at hcardD; simp at hcardD; omega
        have hpLtMin : p < d.minFac := by
          have hminPr := Nat.minFac_prime hdNe1
          have hminDvd : d.minFac ∣ d' := (Nat.minFac_dvd d).trans ⟨p, hmul.symm⟩
          have hle : p ≤ d.minFac := Nat.minFac_le_of_dvd hminPr.two_le hminDvd
          have hne : p ≠ d.minFac := fun h => hNotDvd (h ▸ Nat.minFac_dvd d)
          omega
        have hdd' : d ∣ d' := ⟨p, hmul.symm⟩
        have hdDvdN : d ∣ n := hdd'.trans hd'Dvd
        have hpDvdNd : p ∣ n / d := by
          obtain ⟨k, hk⟩ := hd'Dvd
          exact ⟨k, by
            have h1 : d * (n / d) = n := Nat.mul_div_cancel' hdDvdN
            have h2 : d * (p * k) = n := by rw [← mul_assoc, hmul]; exact hk.symm
            exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd0) (h1.trans h2.symm)⟩
        have hnd0 : n / d ≠ 0 := fun h => by
          have := Nat.mul_div_cancel' hdDvdN; rw [h, mul_zero] at this; exact hn0 this.symm
        have hdMem : d ∈ Dset r := by
          refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdDvdN, hn0⟩, hsqD, hcardD, ?_, ?_⟩
          · have hdLeD' : (d : ℝ) ≤ (d' : ℝ) := by
              have : d ≤ d' := Nat.div_le_self d' p; exact_mod_cast this
            exact hdLeD'.trans hd'y
          · intro q hq; exact hall' q (by rw [hpfEq]; exact Finset.mem_insert_of_mem hq)
        have hpMem : p ∈ (n / d).primeFactors.filter (fun p : ℕ =>
            z₂ < (p : ℝ) ∧ (p : ℝ) < (d.minFac : ℝ) ∧ (d : ℝ) * (p : ℝ) ≤ y) := by
          refine Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpPr, hpDvdNd, hnd0⟩,
            (hall' p (by rw [hpfEq]; exact Finset.mem_insert_self _ _)).1,
            by exact_mod_cast hpLtMin, by rw [← Nat.cast_mul, hmul]; exact hd'y⟩
        exact ⟨⟨d, p⟩, Finset.mem_sigma.mpr ⟨hdMem, hpMem⟩, hmul⟩
      · rintro ⟨d, p⟩ hdp
        obtain ⟨hd, hp⟩ := Finset.mem_sigma.mp hdp
        obtain ⟨hdDiv, _, _, _, _⟩ := Finset.mem_filter.mp hd
        obtain ⟨hpf, _, hpLtMin, _⟩ := Finset.mem_filter.mp hp
        have hpPr : p.Prime := Nat.prime_of_mem_primeFactors hpf
        have hpLtN : p < d.minFac := by exact_mod_cast hpLtMin
        have hdpNe1 : d * p ≠ 1 := fun h => hpPr.ne_one (Nat.eq_one_of_mul_eq_one_left h)
        have hmin : (d * p).minFac = p := by
          have h1le : (d * p).minFac ≤ p := Nat.minFac_le_of_dvd hpPr.two_le (dvd_mul_left p d)
          have h2le : p ≤ (d * p).minFac := by
            have hprM := Nat.minFac_prime hdpNe1
            rcases hprM.dvd_mul.mp (Nat.minFac_dvd (d * p)) with hdd | hdp'
            · exact le_of_lt (lt_of_lt_of_le hpLtN (Nat.minFac_le_of_dvd hprM.two_le hdd))
            · exact ((Nat.prime_dvd_prime_iff_eq hprM hpPr).mp hdp').symm.le
          omega
        rw [hmin]

    have hPartB :
        (∑ d ∈ Dset r, ∑ p ∈ (n / d).primeFactors.filter (fun p : ℕ =>
            z₂ < (p : ℝ) ∧ (p : ℝ) < (d.minFac : ℝ) ∧ y < (d : ℝ) * (p : ℝ)),
          if IsRoughGe (p : ℝ) (n / (d * p)) then (1 : ℝ) else 0) = V r := by
      dsimp [V]
      rw [Finset.sum_sigma' (s := Dset r)
            (f := fun (d p : ℕ) => if IsRoughGe (p : ℝ) (n / (d * p)) then (1 : ℝ) else 0),
          Finset.sum_sigma' (s := n.primeFactors.filter (fun p : ℕ => z₂ < (p : ℝ) ∧ (p : ℝ) ≤ z₁))
            (f := fun (p d : ℕ) => if IsRoughGe (p : ℝ) (n / (d * p)) then (1 : ℝ) else 0)]
      refine Finset.sum_bij (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ (fun _ _ => rfl)
      · rintro ⟨d, p⟩ hdp
        obtain ⟨hd, hp⟩ := Finset.mem_sigma.mp hdp
        obtain ⟨hdDiv, hsq, hcard, hdy, hall⟩ := Finset.mem_filter.mp hd
        obtain ⟨hpf, hpGt, hpLtMin, hdpy⟩ := Finset.mem_filter.mp hp
        have hdDvd : d ∣ n := (Nat.mem_divisors.mp hdDiv).1
        have hd0 : d ≠ 0 := fun h => by rw [h, zero_dvd_iff] at hdDvd; exact hn0 hdDvd
        have hdNe1 : d ≠ 1 := fun h => by subst h; simp at hcard; omega
        have hpPr : p.Prime := Nat.prime_of_mem_primeFactors hpf
        have hpDvdNd : p ∣ n / d := Nat.dvd_of_mem_primeFactors hpf
        have hdpDvd : d * p ∣ n := by
          obtain ⟨k, hk⟩ := hpDvdNd
          exact ⟨k, by have := Nat.mul_div_cancel' hdDvd; rw [hk] at this; linarith⟩
        have hpDvdN : p ∣ n := (dvd_mul_left p d).trans hdpDvd
        have hdDvdNp : d ∣ n / p := by
          obtain ⟨k, hk⟩ := hdpDvd
          exact ⟨k, by
            have h1 := Nat.mul_div_cancel' hpDvdN
            have h2 : p * (d * k) = n := by rw [← mul_assoc, mul_comm p d]; exact hk.symm
            exact Nat.eq_of_mul_eq_mul_left hpPr.pos (h1.trans h2.symm)⟩
        have hnp0 : n / p ≠ 0 := fun h => by
          have := Nat.mul_div_cancel' hpDvdN; rw [h, mul_zero] at this; exact hn0 this.symm
        have hminZ1 : (d.minFac : ℝ) ≤ z₁ :=
          (hall d.minFac (Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hdNe1, Nat.minFac_dvd d, hd0⟩)).2
        have hRoughP : IsRoughGt (p : ℝ) d := by
          intro q hqPr hqDvd
          have hle : (d.minFac : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.minFac_le_of_dvd hqPr.two_le hqDvd
          linarith
        exact Finset.mem_sigma.mpr
          ⟨Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpPr, hpDvdN, hn0⟩, hpGt, le_of_lt (lt_of_lt_of_le hpLtMin hminZ1)⟩,
           Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdDvdNp, hnp0⟩, hsq, hcard, hdy, hdpy, hRoughP, hall⟩⟩
      · rintro ⟨d₁, p₁⟩ _ ⟨d₂, p₂⟩ _ h
        injection h with hp hd
        dsimp only at hp hd
        subst hp; subst hd; rfl
      · rintro ⟨p, d⟩ hpd
        obtain ⟨hp, hd⟩ := Finset.mem_sigma.mp hpd
        obtain ⟨hpf, hpGt, _hpZ1⟩ := Finset.mem_filter.mp hp
        obtain ⟨hdDiv, hsq, hcard, hdy, hdpy, hRoughP, hall⟩ := Finset.mem_filter.mp hd
        have hpPr : p.Prime := Nat.prime_of_mem_primeFactors hpf
        have hpDvdN : p ∣ n := Nat.dvd_of_mem_primeFactors hpf
        have hdDvdNp : d ∣ n / p := (Nat.mem_divisors.mp hdDiv).1
        have hdpDvd : d * p ∣ n := by
          obtain ⟨k, hk⟩ := hdDvdNp
          exact ⟨k, by have := Nat.mul_div_cancel' hpDvdN; rw [hk] at this; linarith⟩
        have hdDvdN : d ∣ n := (dvd_mul_right d p).trans hdpDvd
        have hd0 : d ≠ 0 := fun h => by rw [h, zero_dvd_iff] at hdDvdN; exact hn0 hdDvdN
        have hdNe1 : d ≠ 1 := fun h => by subst h; simp at hcard; omega
        have hpDvdNd : p ∣ n / d := by
          obtain ⟨k, hk⟩ := hdpDvd
          exact ⟨k, by
            have h1 := Nat.mul_div_cancel' hdDvdN
            have h2 : d * (p * k) = n := by rw [← mul_assoc]; exact hk.symm
            exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd0) (h1.trans h2.symm)⟩
        have hnd0 : n / d ≠ 0 := fun h => by
          have := Nat.mul_div_cancel' hdDvdN; rw [h, mul_zero] at this; exact hn0 this.symm
        have hpLtMin : (p : ℝ) < (d.minFac : ℝ) := hRoughP d.minFac (Nat.minFac_prime hdNe1) (Nat.minFac_dvd d)
        exact ⟨⟨d, p⟩, Finset.mem_sigma.mpr
          ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdDvdN, hn0⟩, hsq, hcard, hdy, hall⟩,
           Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpPr, hpDvdNd, hnd0⟩, hpGt, hpLtMin, hdpy⟩⟩, rfl⟩
    linarith [hSub, hSplitY, hPartA, hPartB]

  let R : ℕ := n.primeFactors.card
  have hUvan : U (R + 1) = 0 := by
    dsimp [U]
    refine Finset.sum_eq_zero fun d hd => ?_
    obtain ⟨hdDiv, _, hcard, _, _⟩ := Finset.mem_filter.mp hd
    have hsub : d.primeFactors ⊆ n.primeFactors := Nat.primeFactors_mono (Nat.mem_divisors.mp hdDiv).1 hn0
    have hle : d.primeFactors.card ≤ R := Finset.card_le_card hsub
    omega
  have hTele : ∀ m : ℕ,
      (∑ r ∈ Finset.range (m + 1), (-1 : ℝ) ^ r * (T r - V r)) = U 0 + (-1 : ℝ) ^ m * U (m + 1) := by
    intro m
    induction m with
    | zero =>
      simp only [zero_add, Finset.sum_range_one, pow_zero, one_mul]
      linarith [hStep0]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have hsr := hStepR (k + 1) (by omega)
      rw [pow_succ]
      have hmul : (-1 : ℝ) ^ k * (T (k + 1) - U (k + 1)) = (-1 : ℝ) ^ k * (U (k + 1 + 1) + V (k + 1)) :=
        congrArg _ hsr
      linarith
  have hMain := hTele R
  rw [hUvan, mul_zero, add_zero] at hMain
  have hU0eq : U 0 = if IsRoughGt z₁ n then (1 : ℝ) else 0 := by simp [U]
  rw [← hU0eq, ← hMain, Finset.sum_congr rfl (fun r _ => mul_sub ((-1 : ℝ) ^ r) (T r) (V r)),
    Finset.sum_sub_distrib]

  have hMobSign : ∀ (d : ℕ), Squarefree d → (ArithmeticFunction.moebius d : ℝ) = (-1 : ℝ) ^ d.primeFactors.card := by
    intro d hsq
    have h1 := ArithmeticFunction.moebius_apply_of_squarefree hsq
    have hcard : d.primeFactorsList.length = d.primeFactors.card := by
      have hnd : d.primeFactorsList.Nodup := (Nat.squarefree_iff_nodup_primeFactorsList (Squarefree.ne_zero hsq)).mp hsq
      rw [← List.toFinset_card_of_nodup hnd, Nat.toFinset_factors]
    rw [h1, ArithmeticFunction.cardFactors_apply, hcard]; push_cast; rfl
  congr 1
  ·
    have hRHS : (∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ y),
          buchstabAlpha z₂ z₁ d * (if IsRoughGt z₂ (n / d) then (1 : ℝ) else 0)) =
        ∑ d ∈ n.divisors.filter (fun d : ℕ =>
          Squarefree d ∧ (d : ℝ) ≤ y ∧ ∀ p ∈ d.primeFactors, z₂ < (p : ℝ) ∧ (p : ℝ) ≤ z₁),
          (-1 : ℝ) ^ d.primeFactors.card * (if IsRoughGt z₂ (n / d) then (1 : ℝ) else 0) := by
      rw [← Finset.sum_subset (s₁ := n.divisors.filter (fun d : ℕ =>
          Squarefree d ∧ (d : ℝ) ≤ y ∧ ∀ p ∈ d.primeFactors, z₂ < (p : ℝ) ∧ (p : ℝ) ≤ z₁))
          (s₂ := n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ y))]
      · refine Finset.sum_congr rfl fun d hd => ?_
        obtain ⟨hdDiv, hsq, _, hall⟩ := Finset.mem_filter.mp hd
        have hd1 : 1 ≤ d := Nat.pos_of_ne_zero (Squarefree.ne_zero hsq)
        have hba : buchstabAlpha z₂ z₁ d = (-1 : ℝ) ^ d.primeFactors.card := by
          dsimp [buchstabAlpha]; split_ifs with h'
          · exact hMobSign d hsq
          · exact absurd ⟨hd1, hall⟩ h'
        rw [hba]
      · intro d hd; obtain ⟨h1, _, h2, _⟩ := Finset.mem_filter.mp hd
        exact Finset.mem_filter.mpr ⟨h1, h2⟩
      · intro d hd hnot
        obtain ⟨hdDiv, hdy⟩ := Finset.mem_filter.mp hd
        have hba : buchstabAlpha z₂ z₁ d = 0 := by
          dsimp [buchstabAlpha]; split_ifs with h1
          · have hNotSq : ¬ Squarefree d := fun hsq => hnot (Finset.mem_filter.mpr ⟨hdDiv, hsq, hdy, h1.2⟩)
            rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hNotSq]; rfl
          · rfl
        rw [hba, zero_mul]
    rw [hRHS]
    symm
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (R + 1)) (g := fun d : ℕ => d.primeFactors.card)]
    · refine Finset.sum_congr rfl fun r _ => ?_
      dsimp [T]; rw [Finset.mul_sum]
      have hFiltEq : (n.divisors.filter (fun d : ℕ =>
            Squarefree d ∧ (d : ℝ) ≤ y ∧ ∀ p ∈ d.primeFactors, z₂ < (p : ℝ) ∧ (p : ℝ) ≤ z₁)).filter
            (fun d : ℕ => d.primeFactors.card = r) = Dset r := by
        ext d; simp only [Dset, Finset.mem_filter]; tauto
      rw [hFiltEq]
      refine Finset.sum_congr rfl fun d hd => by rw [(Finset.mem_filter.mp hd).2.2.1]
    · intro d hd
      have hsub : d.primeFactors ⊆ n.primeFactors :=
        Nat.primeFactors_mono (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1 hn0
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card hsub))
  ·
    dsimp [V]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpDvd : p ∣ n := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hRHS2 : (∑ d ∈ (n / p).divisors.filter (fun d : ℕ =>
            (d : ℝ) ≤ y ∧ y < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d),
          buchstabAlpha z₂ z₁ d * (if IsRoughGe (p : ℝ) (n / (d * p)) then (1 : ℝ) else 0)) =
        ∑ d ∈ (n / p).divisors.filter (fun d : ℕ =>
            Squarefree d ∧ (d : ℝ) ≤ y ∧ y < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧
            ∀ q ∈ d.primeFactors, z₂ < (q : ℝ) ∧ (q : ℝ) ≤ z₁),
          (-1 : ℝ) ^ d.primeFactors.card * (if IsRoughGe (p : ℝ) (n / (d * p)) then (1 : ℝ) else 0) := by
      rw [← Finset.sum_subset (s₁ := (n / p).divisors.filter (fun d : ℕ =>
            Squarefree d ∧ (d : ℝ) ≤ y ∧ y < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧
            ∀ q ∈ d.primeFactors, z₂ < (q : ℝ) ∧ (q : ℝ) ≤ z₁))
          (s₂ := (n / p).divisors.filter (fun d : ℕ =>
            (d : ℝ) ≤ y ∧ y < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d))]
      · refine Finset.sum_congr rfl fun d hd => ?_
        obtain ⟨_, hsq, _, _, _, hall⟩ := Finset.mem_filter.mp hd
        have hd1 : 1 ≤ d := Nat.pos_of_ne_zero (Squarefree.ne_zero hsq)
        have hba : buchstabAlpha z₂ z₁ d = (-1 : ℝ) ^ d.primeFactors.card := by
          dsimp [buchstabAlpha]; split_ifs with h'
          · exact hMobSign d hsq
          · exact absurd ⟨hd1, hall⟩ h'
        rw [hba]
      · intro d hd; obtain ⟨h1, _, h2, h3, h4, _⟩ := Finset.mem_filter.mp hd
        exact Finset.mem_filter.mpr ⟨h1, h2, h3, h4⟩
      · intro d hd hnot
        obtain ⟨hdDiv, h2, h3, h4⟩ := Finset.mem_filter.mp hd
        have hba : buchstabAlpha z₂ z₁ d = 0 := by
          dsimp [buchstabAlpha]; split_ifs with h1
          · have hNotSq : ¬ Squarefree d := fun hsq => hnot (Finset.mem_filter.mpr ⟨hdDiv, hsq, h2, h3, h4, h1.2⟩)
            rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hNotSq]; rfl
          · rfl
        rw [hba, zero_mul]
    rw [hRHS2]
    symm
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (R + 1)) (g := fun d : ℕ => d.primeFactors.card)]
    · refine Finset.sum_congr rfl fun r _ => ?_
      have hFiltEq : ((n / p).divisors.filter (fun d : ℕ =>
            Squarefree d ∧ (d : ℝ) ≤ y ∧ y < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧
            ∀ q ∈ d.primeFactors, z₂ < (q : ℝ) ∧ (q : ℝ) ≤ z₁)).filter
            (fun d : ℕ => d.primeFactors.card = r) =
          (n / p).divisors.filter (fun d : ℕ =>
            Squarefree d ∧ d.primeFactors.card = r ∧ (d : ℝ) ≤ y ∧ y < (d : ℝ) * (p : ℝ) ∧
            IsRoughGt (p : ℝ) d ∧ ∀ q ∈ d.primeFactors, z₂ < (q : ℝ) ∧ (q : ℝ) ≤ z₁) := by
        ext d; simp only [Finset.mem_filter]; tauto
      rw [hFiltEq]
      refine Finset.sum_congr rfl fun d hd => by rw [(Finset.mem_filter.mp hd).2.2.1]
    · intro d hd
      have hdDvdN : d ∣ n := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1.trans (Nat.div_dvd_of_dvd hpDvd)
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card (Nat.primeFactors_mono hdDvdN hn0)))

lemma sum_q1q2_le_of_single_q_cutoff (a : ℤ) {Q₁ Q₂ T : ℝ}
    (hQ1 : 1 ≤ Q₁) (hQ2 : 1 ≤ Q₂) (hT : 0 < T) (g : ℕ → ℝ) (hg0 : ∀ q, 0 ≤ g q) :
    (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q : ℕ => Nat.Coprime q a.natAbs), g (q₁ * q₂)) ≤
    T * ((∑ q ∈ (dyadicIoc (Q₁ * Q₂)).filter (fun q : ℕ => Nat.Coprime q a.natAbs), g q) +
         (∑ q ∈ (dyadicIoc (2 * Q₁ * Q₂)).filter (fun q : ℕ => Nat.Coprime q a.natAbs), g q)) +
    (1 / T) * ((∑ q ∈ (dyadicIoc (Q₁ * Q₂)).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
                  ((q.divisors.card : ℝ) ^ 2) * g q) +
               (∑ q ∈ (dyadicIoc (2 * Q₁ * Q₂)).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
                  ((q.divisors.card : ℝ) ^ 2) * g q)) := by
  have hEach : ∀ Q : ℝ,
      (∑ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs), (q.divisors.card : ℝ) * g q) ≤
      T * (∑ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs), g q) +
      (1 / T) * (∑ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
        ((q.divisors.card : ℝ) ^ 2) * g q) := by
    intro Q
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun q _ => ?_
    have hAmGm : (q.divisors.card : ℝ) ≤ T + (1 / T) * ((q.divisors.card : ℝ) ^ 2) := by
      have hsq : 0 ≤ ((q.divisors.card : ℝ) - T) ^ 2 := sq_nonneg _
      have h1 : 2 * T * (q.divisors.card : ℝ) ≤ T ^ 2 + (q.divisors.card : ℝ) ^ 2 := by nlinarith only [hsq]
      have h2 : (q.divisors.card : ℝ) ≤ (T ^ 2 + (q.divisors.card : ℝ) ^ 2) / (2 * T) := by
        rw [le_div_iff₀ (by linarith)]; linarith only [h1]
      have h3 : (T ^ 2 + (q.divisors.card : ℝ) ^ 2) / (2 * T) =
          (1 / 2) * (T + (1 / T) * (q.divisors.card : ℝ) ^ 2) := by field_simp [hT.ne']
      have h4 : 0 ≤ T + (1 / T) * (q.divisors.card : ℝ) ^ 2 := by positivity
      linarith only [h2, h3, h4]
    have hMul := mul_le_mul_of_nonneg_right hAmGm (hg0 q)
    linarith only [hMul, show (T + (1 / T) * ((q.divisors.card : ℝ) ^ 2)) * g q =
      T * g q + (1 / T) * (((q.divisors.card : ℝ) ^ 2) * g q) by ring]
  have hMerge := q1q2_sum_le_two_dyadic_single_q a hQ1 hQ2 g hg0
  have h1 := hEach (Q₁ * Q₂)
  have h2 := hEach (2 * Q₁ * Q₂)
  linarith only [hMerge, h1, h2]

set_option maxHeartbeats 2200000 in
private lemma sum_tau_sq_apC_partA_le (a : ℤ) {c_x x Q : ℝ} {X k₀ : ℕ} {f : ℕ → ℂ}
    (hx16 : 16 ≤ x) (hQ1 : 1 ≤ Q) (hQleX : Q ≤ x) (hXleR : (X : ℝ) ≤ c_x * x)
    (hTauF : ∀ n ∈ Finset.Icc 1 X, ‖f n‖ ≤ ((n.divisors.card : ℝ) ^ k₀)) :
    let M_a : ℝ := max (c_x + (a.natAbs : ℝ) + 1) 1
    let logFactor : ℝ := Real.log (2 * M_a) + 3
    (∑ n ∈ Finset.Icc 1 X,
      if (n : ℤ) = a then ‖f n‖ * (∑ q ∈ dyadicIoc Q, ((q.divisors.card : ℝ) ^ 2))
      else ‖f n‖ * ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ (2 + 1))) ≤
    (2 * ((a.natAbs + 1 : ℝ) ^ k₀) * (3 : ℝ) ^ 4 + 2 * M_a * logFactor ^ (2 ^ (2 * k₀) + 32)) *
      x * (Real.log x) ^ (2 ^ (2 * k₀) + 40) := by
  intro M_a logFactor
  have hxPos : 0 < x := by linarith
  have hlogGe2 : 2 ≤ Real.log x := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  have hMa1 : 1 ≤ M_a := le_max_right _ _
  have hLogFacPos : 1 ≤ logFactor := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * M_a by linarith); dsimp [logFactor]; linarith
  have hTauQ2 : (∑ q ∈ dyadicIoc Q, ((q.divisors.card : ℝ) ^ 2)) ≤ 2 * Q * (3 * Real.log x) ^ 4 := by
    have hFl1 : 1 ≤ ⌊2 * Q⌋₊ := Nat.le_floor (by norm_num; linarith)
    have hFlLe : (⌊2 * Q⌋₊ : ℝ) ≤ 2 * Q := Nat.floor_le (by linarith)
    have hSub : dyadicIoc Q ⊆ Finset.Icc 1 ⌊2 * Q⌋₊ := fun q hq => by
      obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hq; exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
    have hLog : Real.log (⌊2 * Q⌋₊ : ℝ) + 1 ≤ 3 * Real.log x := by
      have h1 : (⌊2 * Q⌋₊ : ℝ) ≤ x ^ 2 := hFlLe.trans (by nlinarith only [hQleX, hx16])
      have h2 : Real.log (⌊2 * Q⌋₊ : ℝ) ≤ 2 * Real.log x := by
        have h := Real.log_le_log (by exact_mod_cast hFl1) h1
        rw [Real.log_pow] at h; push_cast at h; linarith only [h]
      linarith only [h2, hlogGe2]
    have hLogNn : 0 ≤ Real.log (⌊2 * Q⌋₊ : ℝ) + 1 := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ (⌊2 * Q⌋₊ : ℝ) by exact_mod_cast hFl1); linarith
    calc
      _ ≤ ∑ q ∈ Finset.Icc 1 ⌊2 * Q⌋₊, ((q.divisors.card : ℝ) ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => by positivity)
      _ ≤ (⌊2 * Q⌋₊ : ℝ) * (Real.log (⌊2 * Q⌋₊ : ℝ) + 1) ^ (2 ^ 2) := sum_divisors_pow_le_log 2 hFl1
      _ ≤ (2 * Q) * (3 * Real.log x) ^ 4 := by
        simpa using mul_le_mul hFlLe (pow_le_pow_left₀ hLogNn hLog 4) (by positivity) (by linarith)
  have hSplit :
      (∑ n ∈ Finset.Icc 1 X,
        if (n : ℤ) = a then ‖f n‖ * (∑ q ∈ dyadicIoc Q, ((q.divisors.card : ℝ) ^ 2))
        else ‖f n‖ * ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 3)) =
      (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) = a),
        ‖f n‖ * (∑ q ∈ dyadicIoc Q, ((q.divisors.card : ℝ) ^ 2))) +
      (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
        ‖f n‖ * ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 3)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 X) (fun n : ℕ => (n : ℤ) = a)]
    congr 1
    · refine Finset.sum_congr rfl fun n hn => by simp only [(Finset.mem_filter.mp hn).2, ↓reduceIte]
    · refine Finset.sum_congr rfl fun n hn => by simp only [(Finset.mem_filter.mp hn).2, ↓reduceIte]
  rw [show 2 + 1 = 3 by norm_num, hSplit]
  have hEqA :
      (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) = a),
        ‖f n‖ * (∑ q ∈ dyadicIoc Q, ((q.divisors.card : ℝ) ^ 2))) ≤
      2 * ((a.natAbs + 1 : ℝ) ^ k₀) * (3 : ℝ) ^ 4 * x * (Real.log x) ^ (2 ^ (2 * k₀) + 40) := by
    have hCard1 : ((Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) = a)).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun n₁ h1 n₂ h2 => ?_
      have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2; omega
    have hEach : ∀ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) = a),
        ‖f n‖ * (∑ q ∈ dyadicIoc Q, ((q.divisors.card : ℝ) ^ 2)) ≤
        2 * ((a.natAbs + 1 : ℝ) ^ k₀) * (3 : ℝ) ^ 4 * x * (Real.log x) ^ (2 ^ (2 * k₀) + 40) := by
      intro n hn
      obtain ⟨hnI, hna⟩ := Finset.mem_filter.mp hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnI).1
      have hTauLe : (n.divisors.card : ℝ) ≤ (a.natAbs + 1 : ℝ) := by
        have h1 : n.divisors ⊆ Finset.Icc 1 n := fun d hd =>
          Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h0 => by
            have := (Nat.mem_divisors.mp hd).1; rw [h0, zero_dvd_iff] at this; omega,
            Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hd).1⟩
        have h2 : n.divisors.card ≤ n := (Finset.card_le_card h1).trans_eq (by simp [Nat.card_Icc])
        have h3 : n = a.natAbs := by omega
        exact_mod_cast (show n.divisors.card ≤ a.natAbs + 1 by omega)
      have hfLe : ‖f n‖ ≤ (a.natAbs + 1 : ℝ) ^ k₀ :=
        (hTauF n hnI).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hTauLe k₀)
      have hLogPow4 : (Real.log x) ^ 4 ≤ (Real.log x) ^ (2 ^ (2 * k₀) + 40) :=
        pow_le_pow_right₀ (by linarith) (by have : 1 ≤ 2 ^ (2 * k₀) := Nat.one_le_two_pow; omega)
      calc
        _ ≤ ((a.natAbs + 1 : ℝ) ^ k₀) * (2 * Q * (3 * Real.log x) ^ 4) :=
          mul_le_mul hfLe hTauQ2 (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        _ = 2 * ((a.natAbs + 1 : ℝ) ^ k₀) * (3 : ℝ) ^ 4 * Q * (Real.log x) ^ 4 := by ring
        _ ≤ 2 * ((a.natAbs + 1 : ℝ) ^ k₀) * (3 : ℝ) ^ 4 * x * (Real.log x) ^ (2 ^ (2 * k₀) + 40) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hQleX (by positivity)) hLogPow4 (by positivity) (by positivity)
    calc
      _ ≤ ∑ _n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) = a),
            (2 * ((a.natAbs + 1 : ℝ) ^ k₀) * (3 : ℝ) ^ 4 * x * (Real.log x) ^ (2 ^ (2 * k₀) + 40)) :=
        Finset.sum_le_sum hEach
      _ = (((Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) = a)).card : ℝ) *
            (2 * ((a.natAbs + 1 : ℝ) ^ k₀) * (3 : ℝ) ^ 4 * x * (Real.log x) ^ (2 ^ (2 * k₀) + 40)) := by simp
      _ ≤ 1 * (2 * ((a.natAbs + 1 : ℝ) ^ k₀) * (3 : ℝ) ^ 4 * x * (Real.log x) ^ (2 ^ (2 * k₀) + 40)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hCard1) (by positivity)
      _ = _ := one_mul _
  have hNeA :
      (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
        ‖f n‖ * ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 3)) ≤
      2 * M_a * logFactor ^ (2 ^ (2 * k₀) + 32) * x * (Real.log x) ^ (2 ^ (2 * k₀) + 40) := by
    let S := (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a)
    let Y : ℕ := X + a.natAbs + 1
    have hY1 : 1 ≤ Y := by dsimp [Y]; omega
    have hYle : (Y : ℝ) ≤ M_a * x := by
      dsimp [Y, M_a]; push_cast
      have h1 : c_x + (a.natAbs : ℝ) + 1 ≤ max (c_x + (a.natAbs : ℝ) + 1) 1 := le_max_left _ _
      have h2 : c_x * x + (a.natAbs : ℝ) + 1 ≤ (c_x + (a.natAbs : ℝ) + 1) * x := by
        have : (a.natAbs : ℝ) + 1 ≤ ((a.natAbs : ℝ) + 1) * x := by
          have hnn : (0 : ℝ) ≤ (a.natAbs : ℝ) + 1 := by positivity
          nlinarith only [hnn, hx16]
        linarith
      nlinarith only [hXleR, h1, h2, hxPos]
    have hLogY : Real.log (Y : ℝ) + 1 ≤ logFactor * Real.log x := by
      have h1 : (Y : ℝ) ≤ (2 * M_a) * x := by nlinarith only [hYle, hMa1, hxPos]
      have h2 : Real.log (Y : ℝ) ≤ Real.log (2 * M_a) + Real.log x := by
        rw [← Real.log_mul (by positivity) hxPos.ne']
        exact Real.log_le_log (by exact_mod_cast (show 0 < Y by omega)) h1
      have h3 : (0 : ℝ) ≤ Real.log (2 * M_a) := Real.log_nonneg (by linarith)
      dsimp [logFactor]; nlinarith only [h2, h3, hlogGe2]
    have hLogYnn : 0 ≤ Real.log (Y : ℝ) + 1 := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ (Y : ℝ) by exact_mod_cast hY1); linarith
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq S (fun n => ‖f n‖)
      (fun n => (((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 3)
    have hSum1 : (∑ n ∈ S, ‖f n‖ ^ 2) ≤ M_a * x * (logFactor * Real.log x) ^ (2 ^ (2 * k₀)) := by
      have hSubY : S ⊆ Finset.Icc 1 Y := fun n hn => by
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
        exact Finset.mem_Icc.mpr ⟨h1, by dsimp [Y]; omega⟩
      calc
        (∑ n ∈ S, ‖f n‖ ^ 2)
            ≤ ∑ n ∈ S, ((n.divisors.card : ℝ) ^ (2 * k₀)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have h1 := pow_le_pow_left₀ (norm_nonneg _) (hTauF n (Finset.mem_filter.mp hn).1) 2
          rwa [← pow_mul, mul_comm k₀ 2] at h1
        _ ≤ ∑ n ∈ Finset.Icc 1 Y, ((n.divisors.card : ℝ) ^ (2 * k₀)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hSubY (fun _ _ _ => by positivity)
        _ ≤ (Y : ℝ) * (Real.log (Y : ℝ) + 1) ^ (2 ^ (2 * k₀)) := sum_divisors_pow_le_log (2 * k₀) hY1
        _ ≤ (M_a * x) * (logFactor * Real.log x) ^ (2 ^ (2 * k₀)) :=
          mul_le_mul hYle (pow_le_pow_left₀ hLogYnn hLogY _) (by positivity) (by positivity)
    have hSum2 : (∑ n ∈ S, ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 3) ^ 2) ≤
        2 * M_a * x * (logFactor * Real.log x) ^ 64 := by
      have hEq6 : (∑ n ∈ S, ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 3) ^ 2) =
          ∑ n ∈ S, ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 6) :=
        Finset.sum_congr rfl fun _ _ => by rw [← pow_mul]
      rw [hEq6]
      let Spos := S.filter (fun n : ℕ => a < (n : ℤ))
      let Sneg := S.filter (fun n : ℕ => ¬ a < (n : ℤ))
      have hSplitS := (Finset.sum_filter_add_sum_filter_not S (fun n : ℕ => a < (n : ℤ))
        (fun n => (((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 6)).symm
      have hSide : ∀ T : Finset ℕ, T ⊆ S →
          Set.InjOn (fun n : ℕ => ((n : ℤ) - a).natAbs) (T : Set ℕ) →
          (∑ n ∈ T, (((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 6) ≤
          ∑ m ∈ Finset.Icc 1 Y, ((m.divisors.card : ℝ) ^ 6) := by
        intro T hTsub hInj
        have hImg : T.image (fun n : ℕ => ((n : ℤ) - a).natAbs) ⊆ Finset.Icc 1 Y := by
          intro m hm
          obtain ⟨n, hnT, rfl⟩ := Finset.mem_image.mp hm
          obtain ⟨hnI, hne⟩ := Finset.mem_filter.mp (hTsub hnT)
          have hnX := (Finset.mem_Icc.mp hnI).2
          exact Finset.mem_Icc.mpr ⟨by omega, by dsimp [Y]; omega⟩
        rw [← Finset.sum_image (f := fun m : ℕ => ((m.divisors.card : ℝ) ^ 6))
          (fun u hu v hv h => hInj hu hv h)]
        exact Finset.sum_le_sum_of_subset_of_nonneg hImg (fun _ _ _ => by positivity)
      have hP := hSide Spos (Finset.filter_subset _ _) (fun n₁ h1 n₂ h2 heq => by
        dsimp only at heq
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega)
      have hN := hSide Sneg (Finset.filter_subset _ _) (fun n₁ h1 n₂ h2 heq => by
        dsimp only at heq
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2
        have := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
        have := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2; omega)
      have h2to1 : (∑ n ∈ S, (((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 6) ≤
          2 * ∑ m ∈ Finset.Icc 1 Y, ((m.divisors.card : ℝ) ^ 6) := by linarith only [hSplitS, hP, hN]
      calc
        _ ≤ 2 * ((Y : ℝ) * (Real.log (Y : ℝ) + 1) ^ (2 ^ 6)) :=
          h2to1.trans (mul_le_mul_of_nonneg_left (sum_divisors_pow_le_log 6 hY1) (by norm_num))
        _ = 2 * ((Y : ℝ) * (Real.log (Y : ℝ) + 1) ^ 64) := by rw [show (2 ^ 6 : ℕ) = 64 by norm_num]
        _ ≤ 2 * ((M_a * x) * (logFactor * Real.log x) ^ 64) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hYle (pow_le_pow_left₀ hLogYnn hLogY 64) (pow_nonneg hLogYnn 64) (by positivity)) (by norm_num)
        _ = 2 * M_a * x * (logFactor * Real.log x) ^ 64 := by ring
    have hSq := hCS.trans (mul_le_mul hSum1 hSum2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
    have hRt := Real.le_sqrt_of_sq_le hSq
    have hProdLe :
        (M_a * x * (logFactor * Real.log x) ^ (2 ^ (2 * k₀))) *
          (2 * M_a * x * (logFactor * Real.log x) ^ 64) ≤
        (2 * M_a * logFactor ^ (2 ^ (2 * k₀) + 32) * x * (Real.log x) ^ (2 ^ (2 * k₀) + 40)) ^ 2 := by
      have hLogGe1 : (1 : ℝ) ≤ logFactor * Real.log x := by nlinarith only [hLogFacPos, hlogGe2]
      have h2pow : 1 ≤ 2 ^ (2 * k₀) := Nat.one_le_two_pow
      have hPow1 : (logFactor * Real.log x) ^ (2 ^ (2 * k₀) + 64) ≤
          (logFactor * Real.log x) ^ (2 * (2 ^ (2 * k₀) + 32)) :=
        pow_le_pow_right₀ hLogGe1 (by omega)
      have hPow2 : (Real.log x) ^ (2 * (2 ^ (2 * k₀) + 32)) ≤ (Real.log x) ^ (2 * (2 ^ (2 * k₀) + 40)) :=
        pow_le_pow_right₀ (by linarith) (by omega)
      have hEqL : (M_a * x * (logFactor * Real.log x) ^ (2 ^ (2 * k₀))) *
            (2 * M_a * x * (logFactor * Real.log x) ^ 64) =
          2 * (M_a * x) ^ 2 * (logFactor * Real.log x) ^ (2 ^ (2 * k₀) + 64) := by rw [pow_add]; ring
      have hEqR : (2 * M_a * logFactor ^ (2 ^ (2 * k₀) + 32) * x * (Real.log x) ^ (2 ^ (2 * k₀) + 40)) ^ 2 =
          4 * (M_a * x) ^ 2 * (logFactor ^ (2 * (2 ^ (2 * k₀) + 32)) * (Real.log x) ^ (2 * (2 ^ (2 * k₀) + 40))) := by
        rw [mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm (2 ^ (2 * k₀) + 32) 2,
          mul_comm (2 ^ (2 * k₀) + 40) 2]; ring
      rw [hEqL, hEqR]
      have h24 : 2 * (M_a * x) ^ 2 ≤ 4 * (M_a * x) ^ 2 := by
        have : 0 ≤ (M_a * x) ^ 2 := sq_nonneg _; linarith
      have hLR : (logFactor * Real.log x) ^ (2 ^ (2 * k₀) + 64) ≤
          logFactor ^ (2 * (2 ^ (2 * k₀) + 32)) * (Real.log x) ^ (2 * (2 ^ (2 * k₀) + 40)) := by
        calc _ ≤ (logFactor * Real.log x) ^ (2 * (2 ^ (2 * k₀) + 32)) := hPow1
          _ = logFactor ^ (2 * (2 ^ (2 * k₀) + 32)) * (Real.log x) ^ (2 * (2 ^ (2 * k₀) + 32)) := mul_pow _ _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left hPow2 (by positivity)
      exact mul_le_mul h24 hLR (by positivity) (by positivity)
    exact hRt.trans ((Real.sqrt_le_sqrt hProdLe).trans_eq (Real.sqrt_sq (by positivity)))
  linarith only [hEqA, hNeA, show
    2 * ((a.natAbs + 1 : ℝ) ^ k₀) * (3 : ℝ) ^ 4 * x * (Real.log x) ^ (2 ^ (2 * k₀) + 40) +
    2 * M_a * logFactor ^ (2 ^ (2 * k₀) + 32) * x * (Real.log x) ^ (2 ^ (2 * k₀) + 40) =
    (2 * ((a.natAbs + 1 : ℝ) ^ k₀) * (3 : ℝ) ^ 4 + 2 * M_a * logFactor ^ (2 ^ (2 * k₀) + 32)) *
      x * (Real.log x) ^ (2 ^ (2 * k₀) + 40) by ring]

set_option maxHeartbeats 2200000 in
lemma sum_tau_sq_apC_le_div_log (a : ℤ) {B₀ c_x : ℝ} (_hB0 : 0 ≤ B₀) (hcx : 0 < c_x) :
    let k₀ : ℕ := ⌈B₀⌉₊
    ∃ C_div : ℝ, 0 < C_div ∧
      ∀ (x Q : ℝ) (X : ℕ) (f : ℕ → ℂ),
        16 ≤ x → 1 ≤ Q → Q ≤ x ^ ((3 : ℝ) / 4) → X ≤ ⌊c_x * x⌋₊ →
        DivisorBounded B₀ f →
        (∑ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
          ((q.divisors.card : ℝ) ^ 2) * ‖∑ n ∈ Finset.Icc 1 X, f n * apWeightC a q n‖) ≤
        C_div * x * (Real.log x) ^ (2 ^ (2 * k₀) + 40) := by
  intro k₀
  obtain ⟨C_phi, hCphiPos, hPhi⟩ := sum_dyadicIoc_tau_pow_div_totient_le 2
  let M_a : ℝ := max (c_x + (a.natAbs : ℝ) + 1) 1
  let logFactor : ℝ := Real.log (2 * M_a) + 3
  have hMa1 : 1 ≤ M_a := le_max_right _ _
  have hLogFacPos : 1 ≤ logFactor := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * M_a by linarith); dsimp [logFactor]; linarith
  let C_div : ℝ :=
    2 * ((a.natAbs + 1 : ℝ) ^ k₀) * (3 : ℝ) ^ 4 +
    2 * M_a * logFactor ^ (2 ^ (2 * k₀) + 32) +
    C_phi * 2 ^ 5 * c_x * logFactor ^ (2 ^ k₀) + 1
  refine ⟨C_div, by dsimp [C_div]; positivity, ?_⟩
  intro x Q X f hx16 hQ1 hQ34 hXle hDivF
  have hxPos : 0 < x := by linarith
  have hlogGe2 : 2 ≤ Real.log x := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  have hQleX : Q ≤ x := hQ34.trans (by simpa using Real.rpow_le_rpow_of_exponent_le (by linarith) (show (3 : ℝ) / 4 ≤ 1 by norm_num))
  have hXleR : (X : ℝ) ≤ c_x * x := (Nat.cast_le.mpr hXle).trans (Nat.floor_le (by positivity))
  have hMaster := sum_tau_pow_apC_le 2 a X Q f
  have hTauF : ∀ n ∈ Finset.Icc 1 X, ‖f n‖ ≤ ((n.divisors.card : ℝ) ^ k₀) := fun n hn => by
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hd1 : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by
      exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩⟩)
    calc ‖f n‖ ≤ (n.divisors.card : ℝ) ^ B₀ := hDivF n hn1
      _ ≤ (n.divisors.card : ℝ) ^ (k₀ : ℝ) := Real.rpow_le_rpow_of_exponent_le hd1 (Nat.le_ceil B₀)
      _ = (n.divisors.card : ℝ) ^ k₀ := Real.rpow_natCast _ k₀
  have hPartA := sum_tau_sq_apC_partA_le a hx16 hQ1 hQleX hXleR hTauF
  dsimp only at hPartA

  have hPartB :
      (∑ q ∈ dyadicIoc Q, ((q.divisors.card : ℝ) ^ 2) / (Nat.totient q : ℝ)) *
        (∑ n ∈ Finset.Icc 1 X, ‖f n‖) ≤
      (C_phi * 2 ^ 5 * c_x * logFactor ^ (2 ^ k₀)) * x * (Real.log x) ^ (2 ^ (2 * k₀) + 40) := by
    have h1 := hPhi Q hQ1
    have hLogMax : Real.log (max Q 3) ≤ 2 * Real.log x := by
      have hle : max Q 3 ≤ x := max_le hQleX (by linarith)
      have := Real.log_le_log (by positivity) hle
      linarith
    have hPhiBd : (∑ q ∈ dyadicIoc Q, ((q.divisors.card : ℝ) ^ 2) / (Nat.totient q : ℝ)) ≤
        C_phi * 2 ^ 5 * (Real.log x) ^ 5 := by
      have hPow := pow_le_pow_left₀ (Real.log_nonneg (by linarith [le_max_right Q (3 : ℝ)])) hLogMax 5
      rw [mul_pow] at hPow
      exact h1.trans (by simpa [mul_assoc] using mul_le_mul_of_nonneg_left hPow hCphiPos.le)
    have hSumF : (∑ n ∈ Finset.Icc 1 X, ‖f n‖) ≤ c_x * x * (logFactor * Real.log x) ^ (2 ^ k₀) := by
      by_cases hX0 : X = 0
      · rw [hX0]; simp; positivity
      · have hX1 : 1 ≤ X := Nat.pos_of_ne_zero hX0
        have hLogX : Real.log (X : ℝ) + 1 ≤ logFactor * Real.log x := by
          have h1' : (X : ℝ) ≤ (2 * M_a) * x := by
            have hcxLe : c_x ≤ M_a := by dsimp [M_a]; linarith [le_max_left (c_x + (a.natAbs : ℝ) + 1) 1, Nat.cast_nonneg (α := ℝ) a.natAbs]
            nlinarith only [hXleR, hcxLe, hMa1, hxPos]
          have h2' : Real.log (X : ℝ) ≤ Real.log (2 * M_a) + Real.log x := by
            rw [← Real.log_mul (by positivity) hxPos.ne']
            exact Real.log_le_log (by exact_mod_cast hX1) h1'
          have h3' : (0 : ℝ) ≤ Real.log (2 * M_a) := Real.log_nonneg (by linarith)
          dsimp [logFactor]; nlinarith only [h2', h3', hlogGe2]
        have hLogXnn : 0 ≤ Real.log (X : ℝ) + 1 := by
          have := Real.log_nonneg (show (1 : ℝ) ≤ (X : ℝ) by exact_mod_cast hX1); linarith
        calc
          (∑ n ∈ Finset.Icc 1 X, ‖f n‖)
              ≤ ∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ k₀) := Finset.sum_le_sum hTauF
          _ ≤ (X : ℝ) * (Real.log (X : ℝ) + 1) ^ (2 ^ k₀) := sum_divisors_pow_le_log k₀ hX1
          _ ≤ (c_x * x) * (logFactor * Real.log x) ^ (2 ^ k₀) :=
            mul_le_mul hXleR (pow_le_pow_left₀ hLogXnn hLogX _) (by positivity) (by positivity)
    have hExpLe : (Real.log x) ^ (5 + 2 ^ k₀) ≤ (Real.log x) ^ (2 ^ (2 * k₀) + 40) := by
      refine pow_le_pow_right₀ (by linarith) ?_
      have : 2 ^ k₀ ≤ 2 ^ (2 * k₀) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    calc
      _ ≤ (C_phi * 2 ^ 5 * (Real.log x) ^ 5) * (c_x * x * (logFactor * Real.log x) ^ (2 ^ k₀)) :=
        mul_le_mul hPhiBd hSumF (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
      _ = (C_phi * 2 ^ 5 * c_x * logFactor ^ (2 ^ k₀)) * x * (Real.log x) ^ (5 + 2 ^ k₀) := by
        rw [mul_pow, pow_add]; ring
      _ ≤ (C_phi * 2 ^ 5 * c_x * logFactor ^ (2 ^ k₀)) * x * (Real.log x) ^ (2 ^ (2 * k₀) + 40) :=
        mul_le_mul_of_nonneg_left hExpLe (by positivity)
  have hComb :
      (2 * ((a.natAbs + 1 : ℝ) ^ k₀) * (3 : ℝ) ^ 4 + 2 * M_a * logFactor ^ (2 ^ (2 * k₀) + 32)) *
        x * (Real.log x) ^ (2 ^ (2 * k₀) + 40) +
      (C_phi * 2 ^ 5 * c_x * logFactor ^ (2 ^ k₀)) * x * (Real.log x) ^ (2 ^ (2 * k₀) + 40) ≤
      C_div * x * (Real.log x) ^ (2 ^ (2 * k₀) + 40) := by
    have hnn : 0 ≤ x * (Real.log x) ^ (2 ^ (2 * k₀) + 40) := by positivity
    have hEq :
        (2 * ((a.natAbs + 1 : ℝ) ^ k₀) * (3 : ℝ) ^ 4 + 2 * M_a * logFactor ^ (2 ^ (2 * k₀) + 32)) *
          x * (Real.log x) ^ (2 ^ (2 * k₀) + 40) +
        (C_phi * 2 ^ 5 * c_x * logFactor ^ (2 ^ k₀)) * x * (Real.log x) ^ (2 ^ (2 * k₀) + 40) =
        (2 * ((a.natAbs + 1 : ℝ) ^ k₀) * (3 : ℝ) ^ 4 + 2 * M_a * logFactor ^ (2 ^ (2 * k₀) + 32) +
          C_phi * 2 ^ 5 * c_x * logFactor ^ (2 ^ k₀)) * (x * (Real.log x) ^ (2 ^ (2 * k₀) + 40)) := by ring
    rw [hEq, mul_assoc C_div]
    refine mul_le_mul_of_nonneg_right ?_ hnn
    dsimp [C_div]; linarith
  linarith only [hMaster, hPartA, hPartB, hComb]

set_option maxHeartbeats 2200000 in
lemma sum_q1q2_le_of_single_q_log_saving
    {a : ℤ} {B₀ A C_single C_div x Q₁ Q₂ : ℝ} {X : ℕ} {f : ℕ → ℂ}
    (hx16 : 16 ≤ x) (hQ1 : 1 ≤ Q₁) (hQ2 : 1 ≤ Q₂)
    (hSingle1 : (∑ q ∈ (dyadicIoc (Q₁ * Q₂)).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
        ‖∑ n ∈ Finset.Icc 1 X, f n * apWeightC a q n‖) ≤
      C_single * x / (Real.log x) ^ (2 * A + (2 ^ (2 * ⌈B₀⌉₊) + 40 : ℕ)))
    (hSingle2 : (∑ q ∈ (dyadicIoc (2 * Q₁ * Q₂)).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
        ‖∑ n ∈ Finset.Icc 1 X, f n * apWeightC a q n‖) ≤
      C_single * x / (Real.log x) ^ (2 * A + (2 ^ (2 * ⌈B₀⌉₊) + 40 : ℕ)))
    (hDiv1 : (∑ q ∈ (dyadicIoc (Q₁ * Q₂)).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
        ((q.divisors.card : ℝ) ^ 2) * ‖∑ n ∈ Finset.Icc 1 X, f n * apWeightC a q n‖) ≤
      C_div * x * (Real.log x) ^ (2 ^ (2 * ⌈B₀⌉₊) + 40))
    (hDiv2 : (∑ q ∈ (dyadicIoc (2 * Q₁ * Q₂)).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
        ((q.divisors.card : ℝ) ^ 2) * ‖∑ n ∈ Finset.Icc 1 X, f n * apWeightC a q n‖) ≤
      C_div * x * (Real.log x) ^ (2 ^ (2 * ⌈B₀⌉₊) + 40)) :
    (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
        ‖∑ n ∈ Finset.Icc 1 X, f n * apWeightC a (q₁ * q₂) n‖) ≤
    2 * (C_single + C_div) * x / (Real.log x) ^ A := by
  let D : ℕ := 2 ^ (2 * ⌈B₀⌉₊) + 40
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith)
  let T : ℝ := (Real.log x) ^ (A + (D : ℝ))
  have hTpos : 0 < T := Real.rpow_pos_of_pos hlogPos _
  have hCut := sum_q1q2_le_of_single_q_cutoff a hQ1 hQ2 hTpos
    (fun q => ‖∑ n ∈ Finset.Icc 1 X, f n * apWeightC a q n‖) (fun _ => norm_nonneg _)
  have hTerm1 : T * ((∑ q ∈ (dyadicIoc (Q₁ * Q₂)).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
        ‖∑ n ∈ Finset.Icc 1 X, f n * apWeightC a q n‖) +
      (∑ q ∈ (dyadicIoc (2 * Q₁ * Q₂)).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
        ‖∑ n ∈ Finset.Icc 1 X, f n * apWeightC a q n‖)) ≤
      2 * C_single * x / (Real.log x) ^ A := by
    calc
      _ ≤ T * (C_single * x / (Real.log x) ^ (2 * A + (D : ℝ)) +
               C_single * x / (Real.log x) ^ (2 * A + (D : ℝ))) :=
        mul_le_mul_of_nonneg_left (add_le_add hSingle1 hSingle2) hTpos.le
      _ = 2 * C_single * x / (Real.log x) ^ A := by
        dsimp [T]
        rw [show 2 * A + (D : ℝ) = (A + (D : ℝ)) + A by ring, Real.rpow_add hlogPos (A + (D : ℝ)) A]
        field_simp [(Real.rpow_pos_of_pos hlogPos (A + (D : ℝ))).ne', (Real.rpow_pos_of_pos hlogPos A).ne']
        ring
  have hTerm2 : (1 / T) * ((∑ q ∈ (dyadicIoc (Q₁ * Q₂)).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
        ((q.divisors.card : ℝ) ^ 2) * ‖∑ n ∈ Finset.Icc 1 X, f n * apWeightC a q n‖) +
      (∑ q ∈ (dyadicIoc (2 * Q₁ * Q₂)).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
        ((q.divisors.card : ℝ) ^ 2) * ‖∑ n ∈ Finset.Icc 1 X, f n * apWeightC a q n‖)) ≤
      2 * C_div * x / (Real.log x) ^ A := by
    calc
      _ ≤ (1 / T) * (C_div * x * (Real.log x) ^ D + C_div * x * (Real.log x) ^ D) :=
        mul_le_mul_of_nonneg_left (add_le_add hDiv1 hDiv2) (by positivity)
      _ = 2 * C_div * x / (Real.log x) ^ A := by
        dsimp [T]
        rw [Real.rpow_add hlogPos A (D : ℝ), Real.rpow_natCast]
        field_simp [(Real.rpow_pos_of_pos hlogPos A).ne', (pow_pos hlogPos D).ne']
        ring
  linarith only [hCut, hTerm1, hTerm2, show
    2 * C_single * x / (Real.log x) ^ A + 2 * C_div * x / (Real.log x) ^ A =
    2 * (C_single + C_div) * x / (Real.log x) ^ A by ring]

end

end MaynardReduction.TypePrep
