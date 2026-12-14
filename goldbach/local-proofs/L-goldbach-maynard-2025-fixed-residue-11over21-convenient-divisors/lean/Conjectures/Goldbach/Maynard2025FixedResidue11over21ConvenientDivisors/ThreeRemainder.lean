import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TypeFour

/- Three-variable prime removal. The exact semiprime reindexing, the four-,
five- and six-variable boxes and their inclusion-exclusion are adapted from
ThreePrimesPart1 by Meredith2328, Goldbach 10ed3398, Apache-2.0, as present at d7456e0c.
Here all remainder terms use the unconditional TypeBox estimates, so there
are no global zero-location or analytic-engine parameters. -/

namespace MaynardReduction.ThreePrimes
open Finset Filter TripleBoxes TripleDispersion TypePrep TypeBox
open scoped BigOperators Classical
noncomputable section

set_option maxHeartbeats 1800000 in
lemma isRoughGt_prime_or_semiprime {z₁ : ℝ} {n : ℕ} (hz1 : 1 ≤ z₁) (hn2 : 2 ≤ n)
    (hnLt : (n : ℝ) < z₁ ^ 3) (hR : IsRoughGt z₁ n) :
    n.Prime ∨ ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ z₁ < (p₁ : ℝ) ∧ p₁ ≤ p₂ ∧ n = p₁ * p₂ := by
  by_cases hPr : n.Prime
  · exact Or.inl hPr
  · right
    let p₁ : ℕ := n.minFac
    let p₂ : ℕ := n / p₁
    have hp1Pr : p₁.Prime := Nat.minFac_prime (by omega)
    have hp1Dvd : p₁ ∣ n := Nat.minFac_dvd n
    have hnEq : n = p₁ * p₂ := (Nat.mul_div_cancel' hp1Dvd).symm
    have hp1Gt : z₁ < (p₁ : ℝ) := hR p₁ hp1Pr hp1Dvd
    have hp2Ge2 : 2 ≤ p₂ := by
      by_contra hlt
      have hp2lt : p₂ < 2 := Nat.lt_of_not_ge hlt
      obtain ⟨r, hr⟩ : ∃ r : ℕ, p₂ = r := ⟨p₂, rfl⟩
      have : r = 0 ∨ r = 1 := by omega
      rcases this with h0 | h1
      · rw [hr, h0, mul_zero] at hnEq; omega
      · rw [hr, h1, mul_one] at hnEq; exact hPr (hnEq ▸ hp1Pr)
    have hp2Dvd : p₂ ∣ n := ⟨p₁, by linarith only [hnEq, mul_comm p₁ p₂]⟩
    have hp1LeP2 : p₁ ≤ p₂ := by
      have hmfPr : p₂.minFac.Prime := Nat.minFac_prime (by omega)
      have hmfDvd : p₂.minFac ∣ n := (Nat.minFac_dvd p₂).trans hp2Dvd
      exact (Nat.minFac_le_of_dvd hmfPr.two_le hmfDvd).trans (Nat.minFac_le (by omega))
    have hp2Pr : p₂.Prime := by
      by_contra hNotPr
      let q₁ : ℕ := p₂.minFac
      let q₂ : ℕ := p₂ / q₁
      have hq1Pr : q₁.Prime := Nat.minFac_prime (by omega)
      have hq1Dvd : q₁ ∣ p₂ := Nat.minFac_dvd p₂
      have hp2Eq : p₂ = q₁ * q₂ := (Nat.mul_div_cancel' hq1Dvd).symm
      have hq2Ge2 : 2 ≤ q₂ := by
        by_contra hlt
        have hq2lt : q₂ < 2 := Nat.lt_of_not_ge hlt
        obtain ⟨r, hr⟩ : ∃ r : ℕ, q₂ = r := ⟨q₂, rfl⟩
        have : r = 0 ∨ r = 1 := by omega
        rcases this with h0 | h1
        · rw [hr, h0, mul_zero] at hp2Eq; omega
        · rw [hr, h1, mul_one] at hp2Eq; exact hNotPr (hp2Eq ▸ hq1Pr)
      have hq1Gt : z₁ < (q₁ : ℝ) := hR q₁ hq1Pr (hq1Dvd.trans hp2Dvd)
      have hq2mfPr : q₂.minFac.Prime := Nat.minFac_prime (by omega)
      have hq2mfDvd : q₂.minFac ∣ n :=
        ((Nat.minFac_dvd q₂).trans ⟨q₁, by linarith only [hp2Eq, mul_comm q₁ q₂]⟩).trans hp2Dvd
      have hq2Gt : z₁ < (q₂ : ℝ) := (hR q₂.minFac hq2mfPr hq2mfDvd).trans_le (Nat.cast_le.mpr (Nat.minFac_le (by omega)))
      have hProdGt : z₁ ^ 3 < (n : ℝ) := by
        have hEqR : (n : ℝ) = (p₁ : ℝ) * (q₁ : ℝ) * (q₂ : ℝ) := by
          have : n = p₁ * q₁ * q₂ := by rw [hnEq, hp2Eq]; ring
          exact_mod_cast this
        rw [hEqR, pow_succ, pow_two]
        have h12 : z₁ * z₁ < (p₁ : ℝ) * (q₁ : ℝ) := mul_lt_mul'' hp1Gt hq1Gt (by linarith only [hz1]) (by linarith only [hz1])
        exact mul_lt_mul'' h12 hq2Gt (by positivity) (by linarith only [hz1])
      linarith only [hnLt, hProdGt]
    exact ⟨p₁, p₂, hp1Pr, hp2Pr, hp1Gt, hp1LeP2, hnEq⟩

lemma semiprime_factor_unique {p₁ p₂ q₁ q₂ : ℕ}
    (hp1 : p₁.Prime) (hp2 : p₂.Prime) (hp12 : p₁ ≤ p₂)
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hq12 : q₁ ≤ q₂)
    (heq : p₁ * p₂ = q₁ * q₂) : p₁ = q₁ ∧ p₂ = q₂ := by
  have hd1 : p₁ ∣ q₁ * q₂ := ⟨p₂, heq.symm⟩
  have hd2 : q₁ ∣ p₁ * p₂ := ⟨q₂, heq⟩
  rcases hp1.dvd_mul.mp hd1 with h1 | h1
  · have hEq1 : p₁ = q₁ := (Nat.prime_dvd_prime_iff_eq hp1 hq1).mp h1
    exact ⟨hEq1, Nat.mul_left_cancel hp1.pos (by rwa [← hEq1] at heq)⟩
  · have hEq1 : p₁ = q₂ := (Nat.prime_dvd_prime_iff_eq hp1 hq2).mp h1
    rcases hq1.dvd_mul.mp hd2 with h2 | h2
    · have hEq2 : q₁ = p₁ := (Nat.prime_dvd_prime_iff_eq hq1 hp1).mp h2
      exact ⟨hEq2.symm, Nat.mul_left_cancel hp1.pos (by rwa [hEq2] at heq)⟩
    · have hEq2 : q₁ = p₂ := (Nat.prime_dvd_prime_iff_eq hq1 hp2).mp h2
      have hAll : p₁ = q₁ := by omega
      exact ⟨hAll, by omega⟩

def semiPrimeSum (z₁ : ℝ) (L U : ℕ) (w : ℕ → ℂ) : ℂ :=
  ∑ p₁ ∈ (Finset.Icc 1 U).filter (fun p : ℕ => p.Prime ∧ z₁ < (p : ℝ)),
    ∑ p₂ ∈ (Finset.Icc p₁ U).filter Nat.Prime,
      if p₁ * p₂ ∈ Finset.Icc L U then w (p₁ * p₂) else 0

set_option maxHeartbeats 1800000 in
lemma sum_Icc_isRoughGt_eq_prime_add_semiPrimeSum {z₁ : ℝ} {L U : ℕ}
    (hz1 : 1 ≤ z₁) (hzL : z₁ < (L : ℝ)) (hU3 : (U : ℝ) < z₁ ^ 3) (w : ℕ → ℂ) :
    (∑ m ∈ (Finset.Icc L U).filter (IsRoughGt z₁), w m) =
    (∑ p ∈ (Finset.Icc L U).filter Nat.Prime, w p) + semiPrimeSum z₁ L U w := by
  have hL2 : 2 ≤ L := by
    have : (1 : ℝ) < (L : ℝ) := hz1.trans_lt hzL
    have : 1 < L := by exact_mod_cast this
    omega
  rw [← Finset.sum_filter_add_sum_filter_not ((Finset.Icc L U).filter (IsRoughGt z₁)) Nat.Prime]
  congr 1
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext p; simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hLU, _⟩, hPr⟩; exact ⟨hLU, hPr⟩
    · rintro ⟨hLU, hPr⟩
      refine ⟨⟨hLU, fun q hq hqp => ?_⟩, hPr⟩
      rw [(Nat.prime_dvd_prime_iff_eq hq hPr).mp hqp]
      exact hzL.trans_le (Nat.cast_le.mpr hLU.1)
  · dsimp [semiPrimeSum]
    let S₁ := (Finset.Icc 1 U).filter (fun p : ℕ => p.Prime ∧ z₁ < (p : ℝ))
    let S₂ : ℕ → Finset ℕ := fun p₁ =>
      (Finset.Icc p₁ U).filter (fun p₂ : ℕ => p₂.Prime ∧ p₁ * p₂ ∈ Finset.Icc L U)
    have hRHS :
        (∑ p₁ ∈ S₁, ∑ p₂ ∈ (Finset.Icc p₁ U).filter Nat.Prime,
          if p₁ * p₂ ∈ Finset.Icc L U then w (p₁ * p₂) else 0) =
        ∑ t ∈ S₁.sigma S₂, w (t.1 * t.2) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun p₁ _ => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext p₂; simp only [S₂, Finset.mem_filter]; tauto
    rw [hRHS]
    refine Finset.sum_nbij (fun m => (⟨m.minFac, m / m.minFac⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
    · intro m hm
      obtain ⟨hmF, hNotPr⟩ := Finset.mem_filter.mp hm
      obtain ⟨hmLU, hmR⟩ := Finset.mem_filter.mp hmF
      have hm2 : 2 ≤ m := hL2.trans (Finset.mem_Icc.mp hmLU).1
      have hmLt : (m : ℝ) < z₁ ^ 3 := (Nat.cast_le.mpr (Finset.mem_Icc.mp hmLU).2).trans_lt hU3
      rcases isRoughGt_prime_or_semiprime hz1 hm2 hmLt hmR with hPr | ⟨p₁, p₂, hp1, hp2, hp1z, hp12, hmEq⟩
      · exact (hNotPr hPr).elim
      · have hmfEq : m.minFac = p₁ := by
          have h1 : m.minFac ∣ p₁ * p₂ := hmEq ▸ Nat.minFac_dvd m
          have hmfPr : m.minFac.Prime := Nat.minFac_prime (by omega)
          rcases hmfPr.dvd_mul.mp h1 with h | h
          · exact (Nat.prime_dvd_prime_iff_eq hmfPr hp1).mp h
          · have hEq2 := (Nat.prime_dvd_prime_iff_eq hmfPr hp2).mp h
            have hle : m.minFac ≤ p₁ := Nat.minFac_le_of_dvd hp1.two_le ⟨p₂, hmEq⟩
            omega
        have hdivEq : m / m.minFac = p₂ := by rw [hmfEq, hmEq, Nat.mul_div_cancel_left _ hp1.pos]
        rw [hdivEq, hmfEq, Finset.mem_sigma]
        have hp1LeU : p₁ ≤ U := (Nat.le_mul_of_pos_right p₁ hp2.pos).trans (hmEq ▸ (Finset.mem_Icc.mp hmLU).2)
        have hp2LeU : p₂ ≤ U := (Nat.le_mul_of_pos_left p₂ hp1.pos).trans (hmEq ▸ (Finset.mem_Icc.mp hmLU).2)
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp1.pos, hp1LeU⟩, hp1, hp1z⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp12, hp2LeU⟩, hp2, hmEq ▸ hmLU⟩⟩
    · intro m₁ hm₁ m₂ hm₂ heq
      have h1 : m₁.minFac * (m₁ / m₁.minFac) = m₁ := Nat.mul_div_cancel' (Nat.minFac_dvd m₁)
      have h2 : m₂.minFac * (m₂ / m₂.minFac) = m₂ := Nat.mul_div_cancel' (Nat.minFac_dvd m₂)
      have hEq1 : m₁.minFac = m₂.minFac := congrArg Sigma.fst heq
      have hEq2 : m₁ / m₁.minFac = m₂ / m₂.minFac := by
        have := congrArg Sigma.snd heq; simpa using this
      rw [← h1, ← h2, hEq2, hEq1]
    · intro ⟨p₁, p₂⟩ ht
      obtain ⟨hp1M, hp2M⟩ := Finset.mem_sigma.mp ht
      obtain ⟨_, hp1Pr, hp1z⟩ := Finset.mem_filter.mp hp1M
      obtain ⟨hp2I, hp2Pr, hp12LU⟩ := Finset.mem_filter.mp hp2M
      have hp12 : p₁ ≤ p₂ := (Finset.mem_Icc.mp hp2I).1
      refine ⟨p₁ * p₂, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hp12LU, fun q hq hqd => ?_⟩, ?_⟩
        · rcases hq.dvd_mul.mp hqd with h | h
          · rw [(Nat.prime_dvd_prime_iff_eq hq hp1Pr).mp h]; exact hp1z
          · rw [(Nat.prime_dvd_prime_iff_eq hq hp2Pr).mp h]; exact hp1z.trans_le (Nat.cast_le.mpr hp12)
        · exact Nat.not_prime_mul hp1Pr.ne_one hp2Pr.ne_one
      · have hmf : (p₁ * p₂).minFac = p₁ := by
          have hmfPr : (p₁ * p₂).minFac.Prime := Nat.minFac_prime (by have := hp1Pr.two_le; have := hp2Pr.two_le; nlinarith)
          rcases hmfPr.dvd_mul.mp (Nat.minFac_dvd (p₁ * p₂)) with h | h
          · exact (Nat.prime_dvd_prime_iff_eq hmfPr hp1Pr).mp h
          · have hEq := (Nat.prime_dvd_prime_iff_eq hmfPr hp2Pr).mp h
            have hle := Nat.minFac_le_of_dvd hp1Pr.two_le (dvd_mul_right p₁ p₂)
            exact hEq.trans (le_antisymm (hEq ▸ hle) hp12)
        ext
        · exact hmf
        · simp [hmf, Nat.mul_div_cancel_left _ hp1Pr.pos]
    · intro m _
      simp only [Nat.mul_div_cancel' (Nat.minFac_dvd m)]

private lemma Ioc_floor_subset_biUnion_dyadicIoc_mul {z₁ : ℝ} (hz1 : 1 ≤ z₁) (U : ℕ) :
    Finset.Ioc ⌊z₁⌋₊ U ⊆ (Finset.range (Nat.log 2 U + 1)).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * z₁)) := by
  intro n hn
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hn
  have h1 : z₁ < (n : ℝ) := (Nat.floor_lt (by linarith only [hz1])).mp hlo
  have hU1 : 1 ≤ U := by omega
  have h2pow : (U : ℝ) < (2 : ℝ) ^ (Nat.log 2 U + 1) * z₁ := by
    have hlt : (U : ℝ) < ((2 ^ (Nat.log 2 U + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) U
    push_cast at hlt
    exact hlt.trans_le (le_mul_of_one_le_right (by positivity) hz1)
  have hnLe : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 U + 1) * z₁ := (Nat.cast_le.mpr hhi).trans h2pow.le
  let S := (Finset.range (Nat.log 2 U + 1)).filter (fun j => (2 : ℝ) ^ j * z₁ < (n : ℝ))
  have h0S : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simpa using h1⟩
  let j := S.max' ⟨0, h0S⟩
  have hjS := Finset.max'_mem S ⟨0, h0S⟩
  obtain ⟨hjR, hjLt⟩ := Finset.mem_filter.mp hjS
  refine Finset.mem_biUnion.mpr ⟨j, hjR, Finset.mem_Ioc.mpr ⟨(Nat.floor_lt (by positivity)).mpr hjLt, Nat.le_floor ?_⟩⟩
  by_cases hj1 : j + 1 < Nat.log 2 U + 1
  · by_contra hgt; push Not at hgt
    have hmem : j + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj1, by
      rwa [pow_succ, mul_comm _ (2 : ℝ), mul_assoc]⟩
    have := Finset.le_max' S (j + 1) hmem; omega
  · have hjEq : j + 1 = Nat.log 2 U + 1 := by have := Finset.mem_range.mp hjR; omega
    calc (n : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 U + 1) * z₁ := hnLe
      _ = 2 * ((2 : ℝ) ^ j * z₁) := by rw [← hjEq, pow_succ]; ring

lemma h5ThreePrimes_Ioc_one_subset_biUnion_dyadicIoc (U : ℕ) :
    Finset.Ioc 1 U ⊆ (Finset.range (Nat.log 2 U + 1)).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * 1)) := by
  simpa only [Nat.floor_one] using Ioc_floor_subset_biUnion_dyadicIoc_mul (le_refl (1 : ℝ)) U

private def mcCoordLe {J : ℕ} (i : Fin J) (U : ℕ) : MonomialConstraint J :=
  ⟨fun k => if k = i then (1 : ℝ) else 0, (U : ℝ), false, i, by simp⟩

private def mcCoordGe {J : ℕ} (i : Fin J) (L : ℕ) : MonomialConstraint J :=
  ⟨fun k => if k = i then (-1 : ℝ) else 0, ((L : ℝ))⁻¹, false, i, by simp⟩

private def mcLe {J : ℕ} {i j : Fin J} (_hij : i ≠ j) : MonomialConstraint J :=
  ⟨fun k => if k = i then (1 : ℝ) else if k = j then (-1 : ℝ) else 0, 1, false, i, by simp⟩

private def mcProdLe {J : ℕ} {i j : Fin J} (_hij : i ≠ j) (U : ℕ) : MonomialConstraint J :=
  ⟨fun k => if k = i then (1 : ℝ) else if k = j then (1 : ℝ) else 0, (U : ℝ), false, i, by simp⟩

private def mcProdGe {J : ℕ} {i j : Fin J} (_hij : i ≠ j) (L : ℕ) : MonomialConstraint J :=
  ⟨fun k => if k = i then (-1 : ℝ) else if k = j then (-1 : ℝ) else 0, ((L : ℝ))⁻¹, false, i, by simp⟩

private lemma mcCoordLe_sepWidth {J : ℕ} (i : Fin J) (U : ℕ) : (mcCoordLe i U).sepWidth ≤ 32 := by
  dsimp [MonomialConstraint.sepWidth, mcCoordLe]
  have h1 : (∑ k : Fin J, |if k = i then (1 : ℝ) else 0|) = 1 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact (h (Finset.mem_univ i)).elim
  rw [h1]; norm_num

private lemma mcCoordGe_sepWidth {J : ℕ} (i : Fin J) (L : ℕ) : (mcCoordGe i L).sepWidth ≤ 32 := by
  dsimp [MonomialConstraint.sepWidth, mcCoordGe]
  have h1 : (∑ k : Fin J, |if k = i then (-1 : ℝ) else 0|) = 1 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact (h (Finset.mem_univ i)).elim
  rw [h1]; norm_num

private lemma mcLe_sepWidth {J : ℕ} {i j : Fin J} (hij : i ≠ j) : (mcLe hij).sepWidth ≤ 32 := by
  dsimp [MonomialConstraint.sepWidth, mcLe]
  have h1 : (∑ k : Fin J, |if k = i then (1 : ℝ) else if k = j then (-1 : ℝ) else 0|) = 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Finset.sum_eq_single j]
    · simp [hij.symm]; norm_num
    · intro k hk hkj; simp [Finset.mem_erase.mp hk |>.1, hkj]
    · intro h; exact (h (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)).elim
  rw [h1]; norm_num

private lemma mcProdLe_sepWidth {J : ℕ} {i j : Fin J} (hij : i ≠ j) (U : ℕ) : (mcProdLe hij U).sepWidth ≤ 32 := by
  dsimp [MonomialConstraint.sepWidth, mcProdLe]
  have h1 : (∑ k : Fin J, |if k = i then (1 : ℝ) else if k = j then (1 : ℝ) else 0|) = 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Finset.sum_eq_single j]
    · simp [hij.symm]; norm_num
    · intro k hk hkj; simp [Finset.mem_erase.mp hk |>.1, hkj]
    · intro h; exact (h (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)).elim
  rw [h1]; norm_num

private lemma mcProdGe_sepWidth {J : ℕ} {i j : Fin J} (hij : i ≠ j) (L : ℕ) : (mcProdGe hij L).sepWidth ≤ 32 := by
  dsimp [MonomialConstraint.sepWidth, mcProdGe]
  have h1 : (∑ k : Fin J, |if k = i then (-1 : ℝ) else if k = j then (-1 : ℝ) else 0|) = 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Finset.sum_eq_single j]
    · simp [hij.symm]; norm_num
    · intro k hk hkj; simp [Finset.mem_erase.mp hk |>.1, hkj]
    · intro h; exact (h (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)).elim
  rw [h1]; norm_num

private lemma mcCoordLe_holds {J : ℕ} (i : Fin J) (U : ℕ) (n : Fin J → ℕ) :
    (mcCoordLe i U).holds n ↔ n i ≤ U := by
  dsimp [MonomialConstraint.holds, mcCoordLe]
  have h1 : (∏ k : Fin J, (n k : ℝ) ^ (if k = i then (1 : ℝ) else 0)) = (n i : ℝ) := by
    rw [Finset.prod_eq_single i]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact (h (Finset.mem_univ i)).elim
  rw [h1]; exact_mod_cast Iff.rfl

private lemma mcCoordGe_holds {J : ℕ} (i : Fin J) {L : ℕ} (hL : 1 ≤ L) (n : Fin J → ℕ) (hn : 1 ≤ n i) :
    (mcCoordGe i L).holds n ↔ L ≤ n i := by
  dsimp [MonomialConstraint.holds, mcCoordGe]
  have h1 : (∏ k : Fin J, (n k : ℝ) ^ (if k = i then (-1 : ℝ) else 0)) = ((n i : ℝ))⁻¹ := by
    rw [Finset.prod_eq_single i]
    · simp [Real.rpow_neg_one]
    · intro k _ hk; simp [hk]
    · intro h; exact (h (Finset.mem_univ i)).elim
  rw [h1, inv_le_inv₀ (by exact_mod_cast (show 0 < n i by omega)) (by exact_mod_cast (show 0 < L by omega))]
  exact_mod_cast Iff.rfl

private lemma mcLe_holds {J : ℕ} {i j : Fin J} (hij : i ≠ j) (n : Fin J → ℕ) (hnj : 1 ≤ n j) :
    (mcLe hij).holds n ↔ n i ≤ n j := by
  dsimp [MonomialConstraint.holds, mcLe]
  have h1 : (∏ k : Fin J, (n k : ℝ) ^ (if k = i then (1 : ℝ) else if k = j then (-1 : ℝ) else 0)) =
      (n i : ℝ) * ((n j : ℝ))⁻¹ := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Finset.prod_eq_single j]
    · simp [hij.symm, Real.rpow_neg_one]
    · intro k hk hkj; simp [(Finset.mem_erase.mp hk).1, hkj]
    · intro h; exact (h (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)).elim
  rw [h1, ← div_eq_mul_inv, div_le_one (by exact_mod_cast (show 0 < n j by omega))]
  exact_mod_cast Iff.rfl

private lemma mcProdLe_holds {J : ℕ} {i j : Fin J} (hij : i ≠ j) (U : ℕ) (n : Fin J → ℕ) :
    (mcProdLe hij U).holds n ↔ n i * n j ≤ U := by
  dsimp [MonomialConstraint.holds, mcProdLe]
  have h1 : (∏ k : Fin J, (n k : ℝ) ^ (if k = i then (1 : ℝ) else if k = j then (1 : ℝ) else 0)) =
      (n i : ℝ) * (n j : ℝ) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Finset.prod_eq_single j]
    · simp [hij.symm]
    · intro k hk hkj; simp [(Finset.mem_erase.mp hk).1, hkj]
    · intro h; exact (h (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)).elim
  rw [h1]; exact_mod_cast Iff.rfl

private lemma mcProdGe_holds {J : ℕ} {i j : Fin J} (hij : i ≠ j) {L : ℕ} (hL : 1 ≤ L) (n : Fin J → ℕ)
    (hni : 1 ≤ n i) (hnj : 1 ≤ n j) :
    (mcProdGe hij L).holds n ↔ L ≤ n i * n j := by
  dsimp [MonomialConstraint.holds, mcProdGe]
  have h1 : (∏ k : Fin J, (n k : ℝ) ^ (if k = i then (-1 : ℝ) else if k = j then (-1 : ℝ) else 0)) =
      ((n i : ℝ) * (n j : ℝ))⁻¹ := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Finset.prod_eq_single j]
    · simp [hij.symm, Real.rpow_neg_one]; ring
    · intro k hk hkj; simp [(Finset.mem_erase.mp hk).1, hkj]
    · intro h; exact (h (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)).elim
  rw [h1, inv_le_inv₀ (by positivity) (by exact_mod_cast (show 0 < L by omega))]
  exact_mod_cast Iff.rfl

set_option maxHeartbeats 1800000 in
private lemma semiPrimeSum_eq_dyadic {z₁ : ℝ} {L U : ℕ} (hz1 : 1 ≤ z₁) (w : ℕ → ℂ) :
    let k : ℕ := Nat.log 2 U + 1
    semiPrimeSum z₁ L U w =
    ∑ j₁ ∈ Finset.range k, ∑ j₂ ∈ Finset.range k,
      ∑ p₁ ∈ (dyadicIoc ((2 : ℝ) ^ j₁ * z₁)).filter Nat.Prime,
        ∑ p₂ ∈ (dyadicIoc ((2 : ℝ) ^ j₂ * z₁)).filter Nat.Prime,
          if p₁ ≤ p₂ ∧ p₁ * p₂ ∈ Finset.Icc L U then w (p₁ * p₂) else 0 := by
  intro k
  dsimp [semiPrimeSum]
  have hDisj := pairwiseDisjoint_dyadicIoc_pow2 (R := z₁) (by linarith only [hz1]) k
  have hBi : ∀ (F : ℕ → ℕ → ℂ),
      (∑ j₁ ∈ Finset.range k, ∑ j₂ ∈ Finset.range k,
        ∑ p₁ ∈ (dyadicIoc ((2 : ℝ) ^ j₁ * z₁)).filter Nat.Prime,
          ∑ p₂ ∈ (dyadicIoc ((2 : ℝ) ^ j₂ * z₁)).filter Nat.Prime, F p₁ p₂) =
      ∑ p₁ ∈ ((Finset.range k).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * z₁))).filter Nat.Prime,
        ∑ p₂ ∈ ((Finset.range k).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * z₁))).filter Nat.Prime, F p₁ p₂ := fun F => by
    have hDisjF : Set.PairwiseDisjoint (Finset.range k : Set ℕ) (fun j => (dyadicIoc ((2 : ℝ) ^ j * z₁)).filter Nat.Prime) :=
      fun j₁ hj₁ j₂ hj₂ hne => Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hDisj hj₁ hj₂ hne)
    calc _ = ∑ j₁ ∈ Finset.range k, ∑ p₁ ∈ (dyadicIoc ((2 : ℝ) ^ j₁ * z₁)).filter Nat.Prime,
              ∑ p₂ ∈ ((Finset.range k).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * z₁))).filter Nat.Prime, F p₁ p₂ := by
            refine Finset.sum_congr rfl fun j₁ _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p₁ _ => ?_
            rw [Finset.filter_biUnion, Finset.sum_biUnion hDisjF]
      _ = _ := by rw [Finset.filter_biUnion, Finset.sum_biUnion hDisjF]
  rw [hBi]
  have hSub1 : (Finset.Icc 1 U).filter (fun p : ℕ => p.Prime ∧ z₁ < (p : ℝ)) ⊆
      ((Finset.range k).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * z₁))).filter Nat.Prime := fun p hp => by
    obtain ⟨hpI, hpPr, hpz⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨Ioc_floor_subset_biUnion_dyadicIoc_mul hz1 U
      (Finset.mem_Ioc.mpr ⟨(Nat.floor_lt (by linarith only [hz1])).mpr hpz, (Finset.mem_Icc.mp hpI).2⟩), hpPr⟩
  rw [← Finset.sum_subset hSub1]
  · refine Finset.sum_congr rfl fun p₁ hp₁ => ?_
    obtain ⟨hp1I, hp1Pr, hp1z⟩ := Finset.mem_filter.mp hp₁
    have hSub2 : (Finset.Icc p₁ U).filter Nat.Prime ⊆
        ((Finset.range k).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * z₁))).filter Nat.Prime := fun p₂ hp₂ => by
      obtain ⟨hp2I, hp2Pr⟩ := Finset.mem_filter.mp hp₂
      have hp2z : z₁ < (p₂ : ℝ) := hp1z.trans_le (Nat.cast_le.mpr (Finset.mem_Icc.mp hp2I).1)
      exact Finset.mem_filter.mpr ⟨Ioc_floor_subset_biUnion_dyadicIoc_mul hz1 U
        (Finset.mem_Ioc.mpr ⟨(Nat.floor_lt (by linarith only [hz1])).mpr hp2z, (Finset.mem_Icc.mp hp2I).2⟩), hp2Pr⟩
    rw [← Finset.sum_subset hSub2]
    · refine Finset.sum_congr rfl fun p₂ hp₂ => ?_
      have hp12 : p₁ ≤ p₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp₂).1).1
      simp only [hp12, true_and]
    · intro p₂ hp₂ hp₂Not
      have hp2Pr : p₂.Prime := (Finset.mem_filter.mp hp₂).2
      split_ifs with hc
      · exfalso; apply hp₂Not
        have hp2LeU : p₂ ≤ U := (Nat.le_mul_of_pos_left p₂ hp1Pr.pos).trans (Finset.mem_Icc.mp hc.2).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hc.1, hp2LeU⟩, hp2Pr⟩
      · rfl
  · intro p₁ hp₁ hp₁Not
    refine Finset.sum_eq_zero fun p₂ hp₂ => ?_
    have hp1Pr : p₁.Prime := (Finset.mem_filter.mp hp₁).2
    have hp2Pr : p₂.Prime := (Finset.mem_filter.mp hp₂).2
    have hp1z : z₁ < (p₁ : ℝ) := by
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hp₁).1
      have hge : z₁ ≤ (2 : ℝ) ^ j * z₁ := le_mul_of_one_le_left (by linarith only [hz1]) (one_le_pow₀ (by norm_num))
      exact hge.trans_lt ((Nat.floor_lt (by positivity)).mp (Finset.mem_Ioc.mp hj).1)
    split_ifs with hc
    · exfalso; apply hp₁Not
      have hp1LeU : p₁ ≤ U := (Nat.le_mul_of_pos_right p₁ hp2Pr.pos).trans (Finset.mem_Icc.mp hc.2).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp1Pr.pos, hp1LeU⟩, hp1Pr, hp1z⟩
    · rfl

lemma h5ThreePrimes_nat_log2_add_one_le_four_log_3p {x : ℝ} {U : ℕ} (hx16 : 16 ≤ x) (hU : (U : ℝ) ≤ 8 * x) :
    ((Nat.log 2 U + 1 : ℕ) : ℝ) ≤ 4 * Real.log x := by
  have hxPos : 0 < x := by linarith only [hx16]
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
  have hlogGe2 : 2 ≤ Real.log x := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  by_cases hU0 : U = 0
  · subst hU0; simp only [Nat.log_zero_right, zero_add, Nat.cast_one]; linarith only [hlogGe2]
  · have hPow : (2 : ℝ) ^ Nat.log 2 U ≤ (U : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hU0
    have hLog : (Nat.log 2 U : ℝ) * Real.log 2 ≤ Real.log (8 * x) := by
      have h := Real.log_le_log (by positivity) (hPow.trans hU)
      simpa [Real.log_pow] using h
    have hLog8x : Real.log (8 * x) ≤ 2 * Real.log x := by
      calc Real.log (8 * x) ≤ Real.log (x ^ 2) := Real.log_le_log (by linarith only [hxPos]) (by nlinarith only [hx16])
        _ = 2 * Real.log x := by rw [Real.log_pow]; ring
    have hLog2 : (69 : ℝ) / 100 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h1 : (Nat.log 2 U : ℝ) * ((69 : ℝ) / 100) ≤ 2 * Real.log x :=
      (mul_le_mul_of_nonneg_left hLog2 (Nat.cast_nonneg _)).trans (hLog.trans hLog8x)
    push_cast; linarith only [h1, hlogGe2]

private lemma dyadic_semiprime_prod_bounds {P_slot P₁ P₂ : ℝ} {L U p₁ p₂ : ℕ}
    (hP1 : 1 ≤ P₁) (hP2 : 1 ≤ P₂) (hPslot : 1 ≤ P_slot)
    (hLgt : ⌊P_slot⌋₊ < L) (hUle : U ≤ ⌊2 * P_slot⌋₊)
    (hp1 : p₁ ∈ dyadicIoc P₁) (hp2 : p₂ ∈ dyadicIoc P₂) (hmem : p₁ * p₂ ∈ Finset.Icc L U) :
    P_slot / 4 ≤ P₁ * P₂ ∧ P₁ * P₂ ≤ 2 * P_slot := by
  have hp1Gt : P₁ < (p₁ : ℝ) := by
    have : (⌊P₁⌋₊ : ℝ) + 1 ≤ (p₁ : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hp1).1
    linarith [Nat.lt_floor_add_one P₁]
  have hp2Gt : P₂ < (p₂ : ℝ) := by
    have : (⌊P₂⌋₊ : ℝ) + 1 ≤ (p₂ : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hp2).1
    linarith [Nat.lt_floor_add_one P₂]
  have hp1Le : (p₁ : ℝ) ≤ 2 * P₁ := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hp1).2).trans (Nat.floor_le (by linarith only [hP1]))
  have hp2Le : (p₂ : ℝ) ≤ 2 * P₂ := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hp2).2).trans (Nat.floor_le (by linarith only [hP2]))
  have hPslotLt : P_slot < (p₁ : ℝ) * (p₂ : ℝ) := by
    have : (⌊P_slot⌋₊ : ℝ) + 1 ≤ ((p₁ * p₂ : ℕ) : ℝ) := by exact_mod_cast (lt_of_lt_of_le hLgt (Finset.mem_Icc.mp hmem).1)
    push_cast at this; linarith [Nat.lt_floor_add_one P_slot]
  have hUleR : (p₁ : ℝ) * (p₂ : ℝ) ≤ 2 * P_slot := by
    have : ((p₁ * p₂ : ℕ) : ℝ) ≤ (⌊2 * P_slot⌋₊ : ℝ) := Nat.cast_le.mpr ((Finset.mem_Icc.mp hmem).2.trans hUle)
    push_cast at this; exact this.trans (Nat.floor_le (by linarith only [hPslot]))
  constructor
  · have h4 : (p₁ : ℝ) * (p₂ : ℝ) ≤ 4 * (P₁ * P₂) := by nlinarith only [hp1Le, hp2Le, hP1, hP2]
    linarith only [hPslotLt, h4]
  · have hlt : P₁ * P₂ < (p₁ : ℝ) * (p₂ : ℝ) := mul_lt_mul'' hp1Gt hp2Gt (by linarith only [hP1]) (by linarith only [hP2])
    linarith only [hlt, hUleR]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma threePrimes_rem_J4_le
    {a : ℤ} (ha : a ≠ 0) {ε A c₁ c₂ : ℝ} (hε : 0 < ε) (hA : 0 < A) (hc1 : 0 < c₁) (hc12 : c₁ ≤ c₂) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x Q₁ Q₂ P₁ P₂ P₃ : ℝ) (L₁ U₁ L₂ U₂ L₃ U₃ : ℕ),
        16 ≤ x →
        MaynardModuliRegion x ε Q₁ Q₂ →
        x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂ →
        z1Param x ε ≤ P₁ → z1Param x ε ≤ P₂ → z1Param x ε ≤ P₃ →
        c₁ * x ≤ P₁ * P₂ * P₃ → P₁ * P₂ * P₃ ≤ c₂ * x →
        (U₃ : ℝ) ≤ 8 * x →
        ⌊P₁⌋₊ < L₁ → U₁ ≤ ⌊2 * P₁⌋₊ →
        ⌊P₂⌋₊ < L₂ → U₂ ≤ ⌊2 * P₂⌋₊ →
        ⌊P₃⌋₊ < L₃ → U₃ ≤ ⌊2 * P₃⌋₊ →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ p₁ ∈ (Finset.Icc L₁ U₁).filter Nat.Prime,
              ∑ p₂ ∈ (Finset.Icc L₂ U₂).filter Nat.Prime,
                semiPrimeSum (z1Param x ε) L₃ U₃ (fun m₃ => apWeightC a (q₁ * q₂) (p₁ * p₂ * m₃))‖ ≤
          C * x / (Real.log x) ^ A := by
  obtain ⟨C4, hC4Pos, h4⟩ := fourPrimes_prime_box_of_engines ha 4 224 le_rfl
    (c₁ := c₁ / 4) (c₂ := 2 * c₂) hε (show 0 < A + 2 by positivity) (show 0 < c₁ / 4 by positivity) (by linarith only [hc1, hc12])
  refine ⟨16 * C4, by positivity, ?_⟩
  intro x Q₁ Q₂ P₁ P₂ P₃ L₁ U₁ L₂ U₂ L₃ U₃ hx16 hReg hQlo hP1z hP2z hP3z hProdLo hProdHi hU3x
    hL1 hU1 hL2 hU2 hL3 hU3
  have hxPos : 0 < x := by linarith only [hx16]
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
  let z₁ : ℝ := z1Param x ε
  have hZ1ge1 : 1 ≤ z₁ := Real.one_le_rpow (by linarith only [hx16]) (by have := (internalEps_props hε).1; positivity)
  have hP1ge1 : 1 ≤ P₁ := hZ1ge1.trans hP1z
  have hP2ge1 : 1 ≤ P₂ := hZ1ge1.trans hP2z
  have hP3ge1 : 1 ≤ P₃ := hZ1ge1.trans hP3z
  have hL1_1 : 1 ≤ L₁ := by have : 1 ≤ ⌊P₁⌋₊ := Nat.le_floor hP1ge1; omega
  have hL2_1 : 1 ≤ L₂ := by have : 1 ≤ ⌊P₂⌋₊ := Nat.le_floor hP2ge1; omega
  have hL3_1 : 1 ≤ L₃ := by have : 1 ≤ ⌊P₃⌋₊ := Nat.le_floor hP3ge1; omega
  let k : ℕ := Nat.log 2 U₃ + 1
  have hkle : (k : ℝ) ≤ 4 * Real.log x := h5ThreePrimes_nat_log2_add_one_le_four_log_3p hx16 hU3x
  let constraints : List (MonomialConstraint 4) :=
    [mcCoordGe 0 L₁, mcCoordLe 0 U₁, mcCoordGe 1 L₂, mcCoordLe 1 U₂,
     mcLe (by decide : (2 : Fin 4) ≠ 3), mcProdGe (by decide : (2 : Fin 4) ≠ 3) L₃,
     mcProdLe (by decide : (2 : Fin 4) ≠ 3) U₃]
  have hWsum : (constraints.map MonomialConstraint.sepWidth).sum ≤ 224 := by
    have h1 := mcCoordGe_sepWidth (0 : Fin 4) L₁
    have h2 := mcCoordLe_sepWidth (0 : Fin 4) U₁
    have h3 := mcCoordGe_sepWidth (1 : Fin 4) L₂
    have h4' := mcCoordLe_sepWidth (1 : Fin 4) U₂
    have h5 := mcLe_sepWidth (by decide : (2 : Fin 4) ≠ 3)
    have h6 := mcProdGe_sepWidth (by decide : (2 : Fin 4) ≠ 3) L₃
    have h7 := mcProdLe_sepWidth (by decide : (2 : Fin 4) ≠ 3) U₃
    dsimp [constraints]; simp; omega
  have hRewrite : ∀ q : ℕ,
      (∑ p₁ ∈ (Finset.Icc L₁ U₁).filter Nat.Prime,
        ∑ p₂ ∈ (Finset.Icc L₂ U₂).filter Nat.Prime,
          semiPrimeSum z₁ L₃ U₃ (fun m₃ => apWeightC a q (p₁ * p₂ * m₃))) =
      ∑ j₁ ∈ Finset.range k, ∑ j₂ ∈ Finset.range k,
        ∑ n ∈ (dyadicBox (![P₁, P₂, (2 : ℝ) ^ j₁ * z₁, (2 : ℝ) ^ j₂ * z₁] : Fin 4 → ℝ)).filter
            (fun n => (∀ i : Fin 4, (n i).Prime) ∧ ∀ c ∈ constraints, c.holds n),
          apWeightC a q (∏ i : Fin 4, n i) := fun q => by
    simp_rw [semiPrimeSum_eq_dyadic hZ1ge1]
    have hPull :
        (∑ p₁ ∈ (Finset.Icc L₁ U₁).filter Nat.Prime, ∑ p₂ ∈ (Finset.Icc L₂ U₂).filter Nat.Prime,
          ∑ j₁ ∈ Finset.range k, ∑ j₂ ∈ Finset.range k,
            ∑ p₃ ∈ (dyadicIoc ((2 : ℝ) ^ j₁ * z₁)).filter Nat.Prime,
              ∑ p₄ ∈ (dyadicIoc ((2 : ℝ) ^ j₂ * z₁)).filter Nat.Prime,
                if p₃ ≤ p₄ ∧ p₃ * p₄ ∈ Finset.Icc L₃ U₃ then apWeightC a q (p₁ * p₂ * (p₃ * p₄)) else 0) =
        ∑ j₁ ∈ Finset.range k, ∑ j₂ ∈ Finset.range k,
          ∑ p₁ ∈ (Finset.Icc L₁ U₁).filter Nat.Prime, ∑ p₂ ∈ (Finset.Icc L₂ U₂).filter Nat.Prime,
            ∑ p₃ ∈ (dyadicIoc ((2 : ℝ) ^ j₁ * z₁)).filter Nat.Prime,
              ∑ p₄ ∈ (dyadicIoc ((2 : ℝ) ^ j₂ * z₁)).filter Nat.Prime,
                if p₃ ≤ p₄ ∧ p₃ * p₄ ∈ Finset.Icc L₃ U₃ then apWeightC a q (p₁ * p₂ * (p₃ * p₄)) else 0 := by
      calc _ = ∑ p₁ ∈ (Finset.Icc L₁ U₁).filter Nat.Prime, ∑ j₁ ∈ Finset.range k, ∑ j₂ ∈ Finset.range k,
                ∑ p₂ ∈ (Finset.Icc L₂ U₂).filter Nat.Prime,
                  ∑ p₃ ∈ (dyadicIoc ((2 : ℝ) ^ j₁ * z₁)).filter Nat.Prime,
                    ∑ p₄ ∈ (dyadicIoc ((2 : ℝ) ^ j₂ * z₁)).filter Nat.Prime,
                      if p₃ ≤ p₄ ∧ p₃ * p₄ ∈ Finset.Icc L₃ U₃ then apWeightC a q (p₁ * p₂ * (p₃ * p₄)) else 0 := by
            refine Finset.sum_congr rfl fun p₁ _ => ?_
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j₁ _ => Finset.sum_comm
        _ = _ := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j₁ _ => Finset.sum_comm
    rw [hPull]
    refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
    let Pv : Fin 4 → ℝ := ![P₁, P₂, (2 : ℝ) ^ j₁ * z₁, (2 : ℝ) ^ j₂ * z₁]
    let e : (((ℕ × ℕ) × ℕ) × ℕ) ≃ (Fin 4 → ℕ) :=
      { toFun := fun t => ![t.1.1.1, t.1.1.2, t.1.2, t.2]
        invFun := fun n => (((n 0, n 1), n 2), n 3)
        left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl
        right_inv := fun n => by ext i; fin_cases i <;> rfl }
    have hSub1 : (Finset.Icc L₁ U₁).filter Nat.Prime ⊆ (dyadicIoc P₁).filter Nat.Prime := fun p hp =>
      Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨lt_of_lt_of_le hL1 (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1,
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2.trans hU1⟩, (Finset.mem_filter.mp hp).2⟩
    have hSub2 : (Finset.Icc L₂ U₂).filter Nat.Prime ⊆ (dyadicIoc P₂).filter Nat.Prime := fun p hp =>
      Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨lt_of_lt_of_le hL2 (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1,
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2.trans hU2⟩, (Finset.mem_filter.mp hp).2⟩
    have hL :
        (∑ p₁ ∈ (Finset.Icc L₁ U₁).filter Nat.Prime, ∑ p₂ ∈ (Finset.Icc L₂ U₂).filter Nat.Prime,
          ∑ p₃ ∈ (dyadicIoc ((2 : ℝ) ^ j₁ * z₁)).filter Nat.Prime,
            ∑ p₄ ∈ (dyadicIoc ((2 : ℝ) ^ j₂ * z₁)).filter Nat.Prime,
              if p₃ ≤ p₄ ∧ p₃ * p₄ ∈ Finset.Icc L₃ U₃ then apWeightC a q (p₁ * p₂ * (p₃ * p₄)) else 0) =
        ∑ t ∈ (((dyadicIoc P₁ ×ˢ dyadicIoc P₂) ×ˢ dyadicIoc ((2 : ℝ) ^ j₁ * z₁)) ×ˢ dyadicIoc ((2 : ℝ) ^ j₂ * z₁)).filter
            (fun t => (t.1.1.1.Prime ∧ t.1.1.2.Prime ∧ t.1.2.Prime ∧ t.2.Prime) ∧
              t.1.1.1 ∈ Finset.Icc L₁ U₁ ∧ t.1.1.2 ∈ Finset.Icc L₂ U₂ ∧ t.1.2 ≤ t.2 ∧ t.1.2 * t.2 ∈ Finset.Icc L₃ U₃),
          apWeightC a q (t.1.1.1 * t.1.1.2 * (t.1.2 * t.2)) := by
      symm
      rw [Finset.sum_filter, Finset.sum_product, Finset.sum_product, Finset.sum_product]
      symm
      rw [← Finset.sum_subset (hSub1.trans (Finset.filter_subset _ _))]
      · refine Finset.sum_congr rfl fun p₁ hp₁ => ?_
        obtain ⟨hp1I, hp1Pr⟩ := Finset.mem_filter.mp hp₁
        rw [← Finset.sum_subset (hSub2.trans (Finset.filter_subset _ _))]
        · refine Finset.sum_congr rfl fun p₂ hp₂ => ?_
          obtain ⟨hp2I, hp2Pr⟩ := Finset.mem_filter.mp hp₂
          rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun p₃ _ => ?_
          by_cases hp3Pr : p₃.Prime
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hp3Pr), Finset.sum_filter]
            refine Finset.sum_congr rfl fun p₄ _ => ?_
            by_cases hp4Pr : p₄.Prime <;> by_cases h34 : p₃ ≤ p₄ ∧ p₃ * p₄ ∈ Finset.Icc L₃ U₃ <;>
              simp [hp1I, hp1Pr, hp2I, hp2Pr, hp3Pr, hp4Pr, h34]
          · simp [hp3Pr]
        · intro p₂ _ hp₂Not
          refine Finset.sum_eq_zero fun p₃ _ => Finset.sum_eq_zero fun p₄ _ => ?_
          split_ifs with hc
          · exact (hp₂Not (Finset.mem_filter.mpr ⟨hc.2.2.1, hc.1.2.1⟩)).elim
          · rfl
      · intro p₁ _ hp₁Not
        refine Finset.sum_eq_zero fun p₂ _ => Finset.sum_eq_zero fun p₃ _ => Finset.sum_eq_zero fun p₄ _ => ?_
        split_ifs with hc
        · exact (hp₁Not (Finset.mem_filter.mpr ⟨hc.2.1, hc.1.1⟩)).elim
        · rfl
    rw [hL]
    refine Finset.sum_nbij e.toFun ?_ (fun _ _ _ _ h => e.injective h) ?_ ?_
    · intro t ht
      obtain ⟨htBox, ⟨hp1, hp2, hp3, hp4⟩, h1I, h2I, h34le, h34I⟩ := Finset.mem_filter.mp ht
      obtain ⟨ht123, ht4⟩ := Finset.mem_product.mp htBox
      obtain ⟨ht12, ht3⟩ := Finset.mem_product.mp ht123
      obtain ⟨ht1, ht2⟩ := Finset.mem_product.mp ht12
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => by fin_cases i <;> assumption,
        fun i => by fin_cases i <;> assumption, ?_⟩
      intro c hc
      simp only [constraints, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (mcCoordGe_holds 0 hL1_1 _ hp1.pos).mpr (Finset.mem_Icc.mp h1I).1
      · exact (mcCoordLe_holds 0 U₁ _).mpr (Finset.mem_Icc.mp h1I).2
      · exact (mcCoordGe_holds 1 hL2_1 _ hp2.pos).mpr (Finset.mem_Icc.mp h2I).1
      · exact (mcCoordLe_holds 1 U₂ _).mpr (Finset.mem_Icc.mp h2I).2
      · exact (mcLe_holds (by decide : (2 : Fin 4) ≠ 3) _ hp4.pos).mpr h34le
      · exact (mcProdGe_holds (by decide : (2 : Fin 4) ≠ 3) hL3_1 _ hp3.pos hp4.pos).mpr (Finset.mem_Icc.mp h34I).1
      · exact (mcProdLe_holds (by decide : (2 : Fin 4) ≠ 3) U₃ _).mpr (Finset.mem_Icc.mp h34I).2
    · intro n hn
      obtain ⟨hnBox, hnPr, hnC⟩ := Finset.mem_filter.mp hn
      refine ⟨e.symm n, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Fintype.mem_piFinset.mp hnBox 0, Fintype.mem_piFinset.mp hnBox 1⟩, Fintype.mem_piFinset.mp hnBox 2⟩,
        Fintype.mem_piFinset.mp hnBox 3⟩, ⟨hnPr 0, hnPr 1, hnPr 2, hnPr 3⟩, ?_, ?_, ?_, ?_⟩, e.apply_symm_apply n⟩
      · exact Finset.mem_Icc.mpr ⟨(mcCoordGe_holds 0 hL1_1 n (hnPr 0).pos).mp (hnC _ (by simp [constraints])),
          (mcCoordLe_holds 0 U₁ n).mp (hnC _ (by simp [constraints]))⟩
      · exact Finset.mem_Icc.mpr ⟨(mcCoordGe_holds 1 hL2_1 n (hnPr 1).pos).mp (hnC _ (by simp [constraints])),
          (mcCoordLe_holds 1 U₂ n).mp (hnC _ (by simp [constraints]))⟩
      · exact (mcLe_holds (by decide : (2 : Fin 4) ≠ 3) n (hnPr 3).pos).mp (hnC _ (by simp [constraints]))
      · exact Finset.mem_Icc.mpr ⟨(mcProdGe_holds (by decide : (2 : Fin 4) ≠ 3) hL3_1 n (hnPr 2).pos (hnPr 3).pos).mp
            (hnC _ (by simp [constraints])),
          (mcProdLe_holds (by decide : (2 : Fin 4) ≠ 3) U₃ n).mp (hnC _ (by simp [constraints]))⟩
    · intro t _; simp [e, Fin.prod_univ_four, mul_assoc]
  have hEach : ∀ j₁ ∈ Finset.range k, ∀ j₂ ∈ Finset.range k,
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ n ∈ (dyadicBox (![P₁, P₂, (2 : ℝ) ^ j₁ * z₁, (2 : ℝ) ^ j₂ * z₁] : Fin 4 → ℝ)).filter
              (fun n => (∀ i : Fin 4, (n i).Prime) ∧ ∀ c ∈ constraints, c.holds n),
            apWeightC a (q₁ * q₂) (∏ i : Fin 4, n i)‖) ≤
      C4 * x / (Real.log x) ^ (A + 2) := by
    intro j₁ _ j₂ _
    let Pv : Fin 4 → ℝ := ![P₁, P₂, (2 : ℝ) ^ j₁ * z₁, (2 : ℝ) ^ j₂ * z₁]
    by_cases hNon : ((dyadicBox Pv).filter (fun n => (∀ i : Fin 4, (n i).Prime) ∧ ∀ c ∈ constraints, c.holds n)).Nonempty
    · obtain ⟨n₀, hn₀⟩ := hNon
      obtain ⟨hn0Box, hn0Pr, hn0C⟩ := Finset.mem_filter.mp hn₀
      have hP3'z : z₁ ≤ (2 : ℝ) ^ j₁ * z₁ := le_mul_of_one_le_left (by linarith only [hZ1ge1]) (one_le_pow₀ (by norm_num))
      have hP4'z : z₁ ≤ (2 : ℝ) ^ j₂ * z₁ := le_mul_of_one_le_left (by linarith only [hZ1ge1]) (one_le_pow₀ (by norm_num))
      have h34mem : n₀ 2 * n₀ 3 ∈ Finset.Icc L₃ U₃ := Finset.mem_Icc.mpr
        ⟨(mcProdGe_holds (by decide : (2 : Fin 4) ≠ 3) hL3_1 n₀ (hn0Pr 2).pos (hn0Pr 3).pos).mp (hn0C _ (by simp [constraints])),
         (mcProdLe_holds (by decide : (2 : Fin 4) ≠ 3) U₃ n₀).mp (hn0C _ (by simp [constraints]))⟩
      obtain ⟨h34lo, h34hi⟩ := dyadic_semiprime_prod_bounds (hZ1ge1.trans hP3'z) (hZ1ge1.trans hP4'z) hP3ge1 hL3 hU3
        (Fintype.mem_piFinset.mp hn0Box 2) (Fintype.mem_piFinset.mp hn0Box 3) h34mem
      have hPvProd : (∏ i : Fin 4, Pv i) = P₁ * P₂ * (((2 : ℝ) ^ j₁ * z₁) * ((2 : ℝ) ^ j₂ * z₁)) := by
        simp [Pv, Fin.prod_univ_four, mul_assoc]
      have hPlo : (c₁ / 4) * x ≤ ∏ i : Fin 4, Pv i := by
        rw [hPvProd]
        have h1 := mul_le_mul_of_nonneg_left h34lo (show 0 ≤ P₁ * P₂ by nlinarith only [hP1ge1, hP2ge1])
        linarith only [h1, hProdLo, show P₁ * P₂ * (P₃ / 4) = (P₁ * P₂ * P₃) / 4 by ring]
      have hPhi : (∏ i : Fin 4, Pv i) ≤ (2 * c₂) * x := by
        rw [hPvProd]
        have h1 := mul_le_mul_of_nonneg_left h34hi (show 0 ≤ P₁ * P₂ by nlinarith only [hP1ge1, hP2ge1])
        linarith only [h1, hProdHi, show P₁ * P₂ * (2 * P₃) = 2 * (P₁ * P₂ * P₃) by ring]
      exact h4 x Q₁ Q₂ Pv constraints hx16 hReg hQlo (fun i => by fin_cases i <;> assumption) hPlo hPhi hWsum
    · rw [Finset.not_nonempty_iff_eq_empty.mp hNon]
      simp only [Finset.sum_empty, norm_zero, Finset.sum_const_zero]; positivity
  simp_rw [show z1Param x ε = z₁ from rfl, hRewrite]
  have hTri : ∀ q₁ q₂ : ℕ,
      ‖∑ j₁ ∈ Finset.range k, ∑ j₂ ∈ Finset.range k,
        ∑ n ∈ (dyadicBox (![P₁, P₂, (2 : ℝ) ^ j₁ * z₁, (2 : ℝ) ^ j₂ * z₁] : Fin 4 → ℝ)).filter
            (fun n => (∀ i : Fin 4, (n i).Prime) ∧ ∀ c ∈ constraints, c.holds n),
          apWeightC a (q₁ * q₂) (∏ i : Fin 4, n i)‖ ≤
      ∑ j₁ ∈ Finset.range k, ∑ j₂ ∈ Finset.range k,
        ‖∑ n ∈ (dyadicBox (![P₁, P₂, (2 : ℝ) ^ j₁ * z₁, (2 : ℝ) ^ j₂ * z₁] : Fin 4 → ℝ)).filter
            (fun n => (∀ i : Fin 4, (n i).Prime) ∧ ∀ c ∈ constraints, c.holds n),
          apWeightC a (q₁ * q₂) (∏ i : Fin 4, n i)‖ :=
    fun _ _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
  have hSw :
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ∑ j₁ ∈ Finset.range k, ∑ j₂ ∈ Finset.range k,
            ‖∑ n ∈ (dyadicBox (![P₁, P₂, (2 : ℝ) ^ j₁ * z₁, (2 : ℝ) ^ j₂ * z₁] : Fin 4 → ℝ)).filter
                (fun n => (∀ i : Fin 4, (n i).Prime) ∧ ∀ c ∈ constraints, c.holds n),
              apWeightC a (q₁ * q₂) (∏ i : Fin 4, n i)‖) =
      ∑ j₁ ∈ Finset.range k, ∑ j₂ ∈ Finset.range k,
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ n ∈ (dyadicBox (![P₁, P₂, (2 : ℝ) ^ j₁ * z₁, (2 : ℝ) ^ j₂ * z₁] : Fin 4 → ℝ)).filter
                (fun n => (∀ i : Fin 4, (n i).Prime) ∧ ∀ c ∈ constraints, c.holds n),
              apWeightC a (q₁ * q₂) (∏ i : Fin 4, n i)‖ := by
    calc _ = ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
              ∑ j₁ ∈ Finset.range k, ∑ j₂ ∈ Finset.range k,
                ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs), _ :=
          Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  calc _ ≤ ∑ j₁ ∈ Finset.range k, ∑ _j₂ ∈ Finset.range k, (C4 * x / (Real.log x) ^ (A + 2)) :=
        ((Finset.sum_le_sum fun q₁ _ => Finset.sum_le_sum fun q₂ _ => hTri q₁ q₂).trans_eq hSw).trans
          (Finset.sum_le_sum fun j₁ hj₁ => Finset.sum_le_sum fun j₂ hj₂ => hEach j₁ hj₁ j₂ hj₂)
    _ = (k : ℝ) * (k : ℝ) * (C4 * x / (Real.log x) ^ (A + 2)) := by simp [mul_assoc]
    _ ≤ (4 * Real.log x) * (4 * Real.log x) * (C4 * x / (Real.log x) ^ (A + 2)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hkle hkle (Nat.cast_nonneg _) (by positivity)) (by positivity)
    _ = 16 * C4 * x / (Real.log x) ^ A := by
        rw [Real.rpow_add hlogPos A 2, Real.rpow_two]
        field_simp [(Real.rpow_pos_of_pos hlogPos A).ne', hlogPos.ne']; ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma threePrimes_rem_J5_le
    {a : ℤ} (ha : a ≠ 0) {ε A c₁ c₂ : ℝ} (hε : 0 < ε) (hA : 0 < A) (hc1 : 0 < c₁) (hc12 : c₁ ≤ c₂) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x Q₁ Q₂ P₁ P₂ P₃ : ℝ) (L₁ U₁ L₂ U₂ L₃ U₃ : ℕ),
        16 ≤ x →
        MaynardModuliRegion x ε Q₁ Q₂ →
        x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂ →
        z1Param x ε ≤ P₁ → z1Param x ε ≤ P₂ → z1Param x ε ≤ P₃ →
        c₁ * x ≤ P₁ * P₂ * P₃ → P₁ * P₂ * P₃ ≤ c₂ * x →
        (U₂ : ℝ) ≤ 8 * x → (U₃ : ℝ) ≤ 8 * x →
        ⌊P₁⌋₊ < L₁ → U₁ ≤ ⌊2 * P₁⌋₊ →
        ⌊P₂⌋₊ < L₂ → U₂ ≤ ⌊2 * P₂⌋₊ →
        ⌊P₃⌋₊ < L₃ → U₃ ≤ ⌊2 * P₃⌋₊ →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ p₁ ∈ (Finset.Icc L₁ U₁).filter Nat.Prime,
              semiPrimeSum (z1Param x ε) L₂ U₂ (fun m₂ =>
                semiPrimeSum (z1Param x ε) L₃ U₃ (fun m₃ => apWeightC a (q₁ * q₂) (p₁ * m₂ * m₃)))‖ ≤
          C * x / (Real.log x) ^ A := by
  obtain ⟨C5, hC5Pos, h5⟩ := fourPrimes_prime_box_of_engines ha 5 256 (by norm_num)
    (c₁ := c₁ / 16) (c₂ := 4 * c₂) hε (show 0 < A + 4 by positivity) (show 0 < c₁ / 16 by positivity) (by linarith only [hc1, hc12])
  refine ⟨256 * C5, by positivity, ?_⟩
  intro x Q₁ Q₂ P₁ P₂ P₃ L₁ U₁ L₂ U₂ L₃ U₃ hx16 hReg hQlo hP1z hP2z hP3z hProdLo hProdHi hU2x hU3x
    hL1 hU1 hL2 hU2 hL3 hU3
  have hxPos : 0 < x := by linarith only [hx16]
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
  let z₁ : ℝ := z1Param x ε
  have hZ1ge1 : 1 ≤ z₁ := Real.one_le_rpow (by linarith only [hx16]) (by have := (internalEps_props hε).1; positivity)
  have hP1ge1 : 1 ≤ P₁ := hZ1ge1.trans hP1z
  have hP2ge1 : 1 ≤ P₂ := hZ1ge1.trans hP2z
  have hP3ge1 : 1 ≤ P₃ := hZ1ge1.trans hP3z
  have hL1_1 : 1 ≤ L₁ := by have : 1 ≤ ⌊P₁⌋₊ := Nat.le_floor hP1ge1; omega
  have hL2_1 : 1 ≤ L₂ := by have : 1 ≤ ⌊P₂⌋₊ := Nat.le_floor hP2ge1; omega
  have hL3_1 : 1 ≤ L₃ := by have : 1 ≤ ⌊P₃⌋₊ := Nat.le_floor hP3ge1; omega
  let k₂ : ℕ := Nat.log 2 U₂ + 1
  let k₃ : ℕ := Nat.log 2 U₃ + 1
  have hk2le : (k₂ : ℝ) ≤ 4 * Real.log x := h5ThreePrimes_nat_log2_add_one_le_four_log_3p hx16 hU2x
  have hk3le : (k₃ : ℝ) ≤ 4 * Real.log x := h5ThreePrimes_nat_log2_add_one_le_four_log_3p hx16 hU3x
  let Idx := ((Finset.range k₂ ×ˢ Finset.range k₂) ×ˢ (Finset.range k₃ ×ˢ Finset.range k₃))
  let Pv : ((ℕ × ℕ) × (ℕ × ℕ)) → Fin 5 → ℝ := fun j =>
    ![P₁, (2 : ℝ) ^ j.1.1 * z₁, (2 : ℝ) ^ j.1.2 * z₁, (2 : ℝ) ^ j.2.1 * z₁, (2 : ℝ) ^ j.2.2 * z₁]
  let constraints : List (MonomialConstraint 5) :=
    [mcCoordGe 0 L₁, mcCoordLe 0 U₁,
     mcLe (by decide : (1 : Fin 5) ≠ 2), mcProdGe (by decide : (1 : Fin 5) ≠ 2) L₂, mcProdLe (by decide : (1 : Fin 5) ≠ 2) U₂,
     mcLe (by decide : (3 : Fin 5) ≠ 4), mcProdGe (by decide : (3 : Fin 5) ≠ 4) L₃, mcProdLe (by decide : (3 : Fin 5) ≠ 4) U₃]
  have hWsum : (constraints.map MonomialConstraint.sepWidth).sum ≤ 256 := by
    have h1 := mcCoordGe_sepWidth (0 : Fin 5) L₁; have h2 := mcCoordLe_sepWidth (0 : Fin 5) U₁
    have h3 := mcLe_sepWidth (by decide : (1 : Fin 5) ≠ 2)
    have h4' := mcProdGe_sepWidth (by decide : (1 : Fin 5) ≠ 2) L₂
    have h5' := mcProdLe_sepWidth (by decide : (1 : Fin 5) ≠ 2) U₂
    have h6 := mcLe_sepWidth (by decide : (3 : Fin 5) ≠ 4)
    have h7 := mcProdGe_sepWidth (by decide : (3 : Fin 5) ≠ 4) L₃
    have h8 := mcProdLe_sepWidth (by decide : (3 : Fin 5) ≠ 4) U₃
    dsimp [constraints]; simp; omega
  have hRewrite : ∀ q : ℕ,
      (∑ p₁ ∈ (Finset.Icc L₁ U₁).filter Nat.Prime,
        semiPrimeSum z₁ L₂ U₂ (fun m₂ => semiPrimeSum z₁ L₃ U₃ (fun m₃ => apWeightC a q (p₁ * m₂ * m₃)))) =
      ∑ j ∈ Idx,
        ∑ n ∈ (dyadicBox (Pv j)).filter (fun n => (∀ i : Fin 5, (n i).Prime) ∧ ∀ c ∈ constraints, c.holds n),
          apWeightC a q (∏ i : Fin 5, n i) := fun q => by
    simp_rw [semiPrimeSum_eq_dyadic hZ1ge1]
    have hPull :
        (∑ p₁ ∈ (Finset.Icc L₁ U₁).filter Nat.Prime,
          ∑ j₁ ∈ Finset.range k₂, ∑ j₂ ∈ Finset.range k₂,
            ∑ p₂ ∈ (dyadicIoc ((2 : ℝ) ^ j₁ * z₁)).filter Nat.Prime, ∑ p₃ ∈ (dyadicIoc ((2 : ℝ) ^ j₂ * z₁)).filter Nat.Prime,
              if p₂ ≤ p₃ ∧ p₂ * p₃ ∈ Finset.Icc L₂ U₂ then
                ∑ j₃ ∈ Finset.range k₃, ∑ j₄ ∈ Finset.range k₃,
                  ∑ p₄ ∈ (dyadicIoc ((2 : ℝ) ^ j₃ * z₁)).filter Nat.Prime, ∑ p₅ ∈ (dyadicIoc ((2 : ℝ) ^ j₄ * z₁)).filter Nat.Prime,
                    if p₄ ≤ p₅ ∧ p₄ * p₅ ∈ Finset.Icc L₃ U₃ then apWeightC a q (p₁ * (p₂ * p₃) * (p₄ * p₅)) else 0
              else 0) =
        ∑ j ∈ Idx,
          ∑ p₁ ∈ (Finset.Icc L₁ U₁).filter Nat.Prime,
            ∑ p₂ ∈ (dyadicIoc ((2 : ℝ) ^ j.1.1 * z₁)).filter Nat.Prime, ∑ p₃ ∈ (dyadicIoc ((2 : ℝ) ^ j.1.2 * z₁)).filter Nat.Prime,
              ∑ p₄ ∈ (dyadicIoc ((2 : ℝ) ^ j.2.1 * z₁)).filter Nat.Prime, ∑ p₅ ∈ (dyadicIoc ((2 : ℝ) ^ j.2.2 * z₁)).filter Nat.Prime,
                if (p₂ ≤ p₃ ∧ p₂ * p₃ ∈ Finset.Icc L₂ U₂) ∧ (p₄ ≤ p₅ ∧ p₄ * p₅ ∈ Finset.Icc L₃ U₃)
                then apWeightC a q (p₁ * (p₂ * p₃) * (p₄ * p₅)) else 0 := by
      have hIn : ∀ (p₁ p₂ p₃ : ℕ),
          (if p₂ ≤ p₃ ∧ p₂ * p₃ ∈ Finset.Icc L₂ U₂ then
            ∑ j₃ ∈ Finset.range k₃, ∑ j₄ ∈ Finset.range k₃,
              ∑ p₄ ∈ (dyadicIoc ((2 : ℝ) ^ j₃ * z₁)).filter Nat.Prime, ∑ p₅ ∈ (dyadicIoc ((2 : ℝ) ^ j₄ * z₁)).filter Nat.Prime,
                if p₄ ≤ p₅ ∧ p₄ * p₅ ∈ Finset.Icc L₃ U₃ then apWeightC a q (p₁ * (p₂ * p₃) * (p₄ * p₅)) else 0
          else 0) =
          ∑ j₃ ∈ Finset.range k₃, ∑ j₄ ∈ Finset.range k₃,
            ∑ p₄ ∈ (dyadicIoc ((2 : ℝ) ^ j₃ * z₁)).filter Nat.Prime, ∑ p₅ ∈ (dyadicIoc ((2 : ℝ) ^ j₄ * z₁)).filter Nat.Prime,
              if (p₂ ≤ p₃ ∧ p₂ * p₃ ∈ Finset.Icc L₂ U₂) ∧ (p₄ ≤ p₅ ∧ p₄ * p₅ ∈ Finset.Icc L₃ U₃)
              then apWeightC a q (p₁ * (p₂ * p₃) * (p₄ * p₅)) else 0 := fun p₁ p₂ p₃ => by
        by_cases h23 : p₂ ≤ p₃ ∧ p₂ * p₃ ∈ Finset.Icc L₂ U₂
        · simp only [h23, true_and, ↓reduceIte]
        · simp only [h23, false_and, ↓reduceIte, Finset.sum_const_zero]
      simp_rw [hIn]
      dsimp [Idx]
      rw [Finset.sum_product, Finset.sum_product]
      simp_rw [Finset.sum_product]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j₁ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j₂ _ => ?_
      have hSw3 : ∀ p₁ : ℕ,
          (∑ p₂ ∈ (dyadicIoc ((2 : ℝ) ^ j₁ * z₁)).filter Nat.Prime, ∑ p₃ ∈ (dyadicIoc ((2 : ℝ) ^ j₂ * z₁)).filter Nat.Prime,
            ∑ j₃ ∈ Finset.range k₃, ∑ j₄ ∈ Finset.range k₃,
              ∑ p₄ ∈ (dyadicIoc ((2 : ℝ) ^ j₃ * z₁)).filter Nat.Prime, ∑ p₅ ∈ (dyadicIoc ((2 : ℝ) ^ j₄ * z₁)).filter Nat.Prime,
                if (p₂ ≤ p₃ ∧ p₂ * p₃ ∈ Finset.Icc L₂ U₂) ∧ (p₄ ≤ p₅ ∧ p₄ * p₅ ∈ Finset.Icc L₃ U₃)
                then apWeightC a q (p₁ * (p₂ * p₃) * (p₄ * p₅)) else 0) =
          ∑ j₃ ∈ Finset.range k₃, ∑ j₄ ∈ Finset.range k₃,
            ∑ p₂ ∈ (dyadicIoc ((2 : ℝ) ^ j₁ * z₁)).filter Nat.Prime, ∑ p₃ ∈ (dyadicIoc ((2 : ℝ) ^ j₂ * z₁)).filter Nat.Prime,
              ∑ p₄ ∈ (dyadicIoc ((2 : ℝ) ^ j₃ * z₁)).filter Nat.Prime, ∑ p₅ ∈ (dyadicIoc ((2 : ℝ) ^ j₄ * z₁)).filter Nat.Prime,
                if (p₂ ≤ p₃ ∧ p₂ * p₃ ∈ Finset.Icc L₂ U₂) ∧ (p₄ ≤ p₅ ∧ p₄ * p₅ ∈ Finset.Icc L₃ U₃)
                then apWeightC a q (p₁ * (p₂ * p₃) * (p₄ * p₅)) else 0 := fun p₁ => by
        calc _ = ∑ p₂ ∈ (dyadicIoc ((2 : ℝ) ^ j₁ * z₁)).filter Nat.Prime, ∑ j₃ ∈ Finset.range k₃, ∑ j₄ ∈ Finset.range k₃,
                  ∑ p₃ ∈ (dyadicIoc ((2 : ℝ) ^ j₂ * z₁)).filter Nat.Prime,
                    ∑ p₄ ∈ (dyadicIoc ((2 : ℝ) ^ j₃ * z₁)).filter Nat.Prime, ∑ p₅ ∈ (dyadicIoc ((2 : ℝ) ^ j₄ * z₁)).filter Nat.Prime, _ := by
              refine Finset.sum_congr rfl fun _ _ => ?_; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      simp_rw [hSw3]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hPull]
    refine Finset.sum_congr rfl fun j _ => ?_
    let e : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) ≃ (Fin 5 → ℕ) :=
      { toFun := fun t => ![t.1.1.1.1, t.1.1.1.2, t.1.1.2, t.1.2, t.2]
        invFun := fun n => ((((n 0, n 1), n 2), n 3), n 4)
        left_inv := fun ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩ => rfl
        right_inv := fun n => by ext i; fin_cases i <;> rfl }
    have hSub1 : (Finset.Icc L₁ U₁).filter Nat.Prime ⊆ dyadicIoc P₁ := fun p hp =>
      Finset.mem_Ioc.mpr ⟨lt_of_lt_of_le hL1 (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1,
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2.trans hU1⟩
    have hL :
        (∑ p₁ ∈ (Finset.Icc L₁ U₁).filter Nat.Prime,
          ∑ p₂ ∈ (dyadicIoc ((2 : ℝ) ^ j.1.1 * z₁)).filter Nat.Prime, ∑ p₃ ∈ (dyadicIoc ((2 : ℝ) ^ j.1.2 * z₁)).filter Nat.Prime,
            ∑ p₄ ∈ (dyadicIoc ((2 : ℝ) ^ j.2.1 * z₁)).filter Nat.Prime, ∑ p₅ ∈ (dyadicIoc ((2 : ℝ) ^ j.2.2 * z₁)).filter Nat.Prime,
              if (p₂ ≤ p₃ ∧ p₂ * p₃ ∈ Finset.Icc L₂ U₂) ∧ (p₄ ≤ p₅ ∧ p₄ * p₅ ∈ Finset.Icc L₃ U₃)
              then apWeightC a q (p₁ * (p₂ * p₃) * (p₄ * p₅)) else 0) =
        ∑ t ∈ ((((dyadicIoc P₁ ×ˢ dyadicIoc ((2 : ℝ) ^ j.1.1 * z₁)) ×ˢ dyadicIoc ((2 : ℝ) ^ j.1.2 * z₁)) ×ˢ
            dyadicIoc ((2 : ℝ) ^ j.2.1 * z₁)) ×ˢ dyadicIoc ((2 : ℝ) ^ j.2.2 * z₁)).filter
            (fun t => (t.1.1.1.1.Prime ∧ t.1.1.1.2.Prime ∧ t.1.1.2.Prime ∧ t.1.2.Prime ∧ t.2.Prime) ∧
              t.1.1.1.1 ∈ Finset.Icc L₁ U₁ ∧ t.1.1.1.2 ≤ t.1.1.2 ∧ t.1.1.1.2 * t.1.1.2 ∈ Finset.Icc L₂ U₂ ∧
              t.1.2 ≤ t.2 ∧ t.1.2 * t.2 ∈ Finset.Icc L₃ U₃),
          apWeightC a q (t.1.1.1.1 * (t.1.1.1.2 * t.1.1.2) * (t.1.2 * t.2)) := by
      symm
      rw [Finset.sum_filter, Finset.sum_product, Finset.sum_product, Finset.sum_product, Finset.sum_product]
      symm
      rw [← Finset.sum_subset hSub1]
      · refine Finset.sum_congr rfl fun p₁ hp₁ => ?_
        obtain ⟨hp1I, hp1Pr⟩ := Finset.mem_filter.mp hp₁
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun p₂ _ => ?_
        by_cases hp2 : p₂.Prime
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hp2), Finset.sum_filter]
          refine Finset.sum_congr rfl fun p₃ _ => ?_
          by_cases hp3 : p₃.Prime
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hp3), Finset.sum_filter]
            refine Finset.sum_congr rfl fun p₄ _ => ?_
            by_cases hp4 : p₄.Prime
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hp4), Finset.sum_filter]
              refine Finset.sum_congr rfl fun p₅ _ => ?_
              by_cases hp5 : p₅.Prime <;> by_cases h23 : p₂ ≤ p₃ ∧ p₂ * p₃ ∈ Finset.Icc L₂ U₂ <;>
                by_cases h45 : p₄ ≤ p₅ ∧ p₄ * p₅ ∈ Finset.Icc L₃ U₃ <;>
                simp [hp1I, hp1Pr, hp2, hp3, hp4, hp5, h23, h45, and_assoc]
            · simp [hp4]
          · simp [hp3]
        · simp [hp2]
      · intro p₁ _ hp1Not
        refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
        split_ifs with hc
        · exact (hp1Not (Finset.mem_filter.mpr ⟨hc.2.1, hc.1.1⟩)).elim
        · rfl
    rw [hL]
    refine Finset.sum_nbij e.toFun ?_ (fun _ _ _ _ h => e.injective h) ?_ ?_
    · intro t ht
      obtain ⟨htBox, ⟨hp1, hp2, hp3, hp4, hp5⟩, h1I, h23le, h23I, h45le, h45I⟩ := Finset.mem_filter.mp ht
      obtain ⟨ht1234, ht5⟩ := Finset.mem_product.mp htBox
      obtain ⟨ht123, ht4⟩ := Finset.mem_product.mp ht1234
      obtain ⟨ht12, ht3⟩ := Finset.mem_product.mp ht123
      obtain ⟨ht1, ht2⟩ := Finset.mem_product.mp ht12
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => by fin_cases i <;> assumption,
        fun i => by fin_cases i <;> assumption, ?_⟩
      intro c hc
      simp only [constraints, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (mcCoordGe_holds 0 hL1_1 _ hp1.pos).mpr (Finset.mem_Icc.mp h1I).1
      · exact (mcCoordLe_holds 0 U₁ _).mpr (Finset.mem_Icc.mp h1I).2
      · exact (mcLe_holds (by decide : (1 : Fin 5) ≠ 2) _ hp3.pos).mpr h23le
      · exact (mcProdGe_holds (by decide : (1 : Fin 5) ≠ 2) hL2_1 _ hp2.pos hp3.pos).mpr (Finset.mem_Icc.mp h23I).1
      · exact (mcProdLe_holds (by decide : (1 : Fin 5) ≠ 2) U₂ _).mpr (Finset.mem_Icc.mp h23I).2
      · exact (mcLe_holds (by decide : (3 : Fin 5) ≠ 4) _ hp5.pos).mpr h45le
      · exact (mcProdGe_holds (by decide : (3 : Fin 5) ≠ 4) hL3_1 _ hp4.pos hp5.pos).mpr (Finset.mem_Icc.mp h45I).1
      · exact (mcProdLe_holds (by decide : (3 : Fin 5) ≠ 4) U₃ _).mpr (Finset.mem_Icc.mp h45I).2
    · intro n hn
      obtain ⟨hnBox, hnPr, hnC⟩ := Finset.mem_filter.mp hn
      refine ⟨e.symm n, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mp hnBox 0, Fintype.mem_piFinset.mp hnBox 1⟩,
          Fintype.mem_piFinset.mp hnBox 2⟩, Fintype.mem_piFinset.mp hnBox 3⟩, Fintype.mem_piFinset.mp hnBox 4⟩,
        ⟨hnPr 0, hnPr 1, hnPr 2, hnPr 3, hnPr 4⟩, ?_, ?_, ?_, ?_, ?_⟩, e.apply_symm_apply n⟩
      · exact Finset.mem_Icc.mpr ⟨(mcCoordGe_holds 0 hL1_1 n (hnPr 0).pos).mp (hnC _ (by simp [constraints])),
          (mcCoordLe_holds 0 U₁ n).mp (hnC _ (by simp [constraints]))⟩
      · exact (mcLe_holds (by decide : (1 : Fin 5) ≠ 2) n (hnPr 2).pos).mp (hnC _ (by simp [constraints]))
      · exact Finset.mem_Icc.mpr ⟨(mcProdGe_holds (by decide : (1 : Fin 5) ≠ 2) hL2_1 n (hnPr 1).pos (hnPr 2).pos).mp
            (hnC _ (by simp [constraints])),
          (mcProdLe_holds (by decide : (1 : Fin 5) ≠ 2) U₂ n).mp (hnC _ (by simp [constraints]))⟩
      · exact (mcLe_holds (by decide : (3 : Fin 5) ≠ 4) n (hnPr 4).pos).mp (hnC _ (by simp [constraints]))
      · exact Finset.mem_Icc.mpr ⟨(mcProdGe_holds (by decide : (3 : Fin 5) ≠ 4) hL3_1 n (hnPr 3).pos (hnPr 4).pos).mp
            (hnC _ (by simp [constraints])),
          (mcProdLe_holds (by decide : (3 : Fin 5) ≠ 4) U₃ n).mp (hnC _ (by simp [constraints]))⟩
    · intro t _; simp [e, Fin.prod_univ_five, mul_assoc]
  have hEach : ∀ j ∈ Idx,
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ n ∈ (dyadicBox (Pv j)).filter (fun n => (∀ i : Fin 5, (n i).Prime) ∧ ∀ c ∈ constraints, c.holds n),
            apWeightC a (q₁ * q₂) (∏ i : Fin 5, n i)‖) ≤
      C5 * x / (Real.log x) ^ (A + 4) := by
    intro j _
    by_cases hNon : ((dyadicBox (Pv j)).filter (fun n => (∀ i : Fin 5, (n i).Prime) ∧ ∀ c ∈ constraints, c.holds n)).Nonempty
    · obtain ⟨n₀, hn₀⟩ := hNon
      obtain ⟨hn0Box, hn0Pr, hn0C⟩ := Finset.mem_filter.mp hn₀
      have hPz' : ∀ i : Fin 5, z₁ ≤ Pv j i := fun i => by
        fin_cases i
        · exact hP1z
        · exact le_mul_of_one_le_left (by linarith only [hZ1ge1]) (one_le_pow₀ (by norm_num))
        · exact le_mul_of_one_le_left (by linarith only [hZ1ge1]) (one_le_pow₀ (by norm_num))
        · exact le_mul_of_one_le_left (by linarith only [hZ1ge1]) (one_le_pow₀ (by norm_num))
        · exact le_mul_of_one_le_left (by linarith only [hZ1ge1]) (one_le_pow₀ (by norm_num))
      have h12mem : n₀ 1 * n₀ 2 ∈ Finset.Icc L₂ U₂ := Finset.mem_Icc.mpr
        ⟨(mcProdGe_holds (by decide : (1 : Fin 5) ≠ 2) hL2_1 n₀ (hn0Pr 1).pos (hn0Pr 2).pos).mp (hn0C _ (by simp [constraints])),
         (mcProdLe_holds (by decide : (1 : Fin 5) ≠ 2) U₂ n₀).mp (hn0C _ (by simp [constraints]))⟩
      have h34mem : n₀ 3 * n₀ 4 ∈ Finset.Icc L₃ U₃ := Finset.mem_Icc.mpr
        ⟨(mcProdGe_holds (by decide : (3 : Fin 5) ≠ 4) hL3_1 n₀ (hn0Pr 3).pos (hn0Pr 4).pos).mp (hn0C _ (by simp [constraints])),
         (mcProdLe_holds (by decide : (3 : Fin 5) ≠ 4) U₃ n₀).mp (hn0C _ (by simp [constraints]))⟩
      obtain ⟨h12lo, h12hi⟩ := dyadic_semiprime_prod_bounds (hZ1ge1.trans (hPz' 1)) (hZ1ge1.trans (hPz' 2)) hP2ge1 hL2 hU2
        (Fintype.mem_piFinset.mp hn0Box 1) (Fintype.mem_piFinset.mp hn0Box 2) h12mem
      obtain ⟨h34lo, h34hi⟩ := dyadic_semiprime_prod_bounds (hZ1ge1.trans (hPz' 3)) (hZ1ge1.trans (hPz' 4)) hP3ge1 hL3 hU3
        (Fintype.mem_piFinset.mp hn0Box 3) (Fintype.mem_piFinset.mp hn0Box 4) h34mem
      have hPvProd : (∏ i : Fin 5, Pv j i) = P₁ * ((Pv j 1 * Pv j 2) * (Pv j 3 * Pv j 4)) := by
        simp [Pv, Fin.prod_univ_five]; ring
      have hPlo : (c₁ / 16) * x ≤ ∏ i : Fin 5, Pv j i := by
        rw [hPvProd]
        have h23 := mul_le_mul h12lo h34lo (by linarith only [hP3ge1]) (by nlinarith only [hZ1ge1.trans (hPz' 1), hZ1ge1.trans (hPz' 2)])
        have h123 := mul_le_mul_of_nonneg_left h23 (show 0 ≤ P₁ by linarith only [hP1ge1])
        linarith only [h123, hProdLo, show P₁ * (P₂ / 4 * (P₃ / 4)) = (P₁ * P₂ * P₃) / 16 by ring]
      have hPhi : (∏ i : Fin 5, Pv j i) ≤ (4 * c₂) * x := by
        rw [hPvProd]
        have h23 := mul_le_mul h12hi h34hi (by nlinarith only [hZ1ge1.trans (hPz' 3), hZ1ge1.trans (hPz' 4)]) (by linarith only [hP2ge1])
        have h123 := mul_le_mul_of_nonneg_left h23 (show 0 ≤ P₁ by linarith only [hP1ge1])
        linarith only [h123, hProdHi, show P₁ * (2 * P₂ * (2 * P₃)) = 4 * (P₁ * P₂ * P₃) by ring]
      exact h5 x Q₁ Q₂ (Pv j) constraints hx16 hReg hQlo hPz' hPlo hPhi hWsum
    · rw [Finset.not_nonempty_iff_eq_empty.mp hNon]
      simp only [Finset.sum_empty, norm_zero, Finset.sum_const_zero]; positivity
  simp_rw [show z1Param x ε = z₁ from rfl, hRewrite]
  have hSw :
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ∑ j ∈ Idx,
            ‖∑ n ∈ (dyadicBox (Pv j)).filter (fun n => (∀ i : Fin 5, (n i).Prime) ∧ ∀ c ∈ constraints, c.holds n),
              apWeightC a (q₁ * q₂) (∏ i : Fin 5, n i)‖) =
      ∑ j ∈ Idx,
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ n ∈ (dyadicBox (Pv j)).filter (fun n => (∀ i : Fin 5, (n i).Prime) ∧ ∀ c ∈ constraints, c.holds n),
              apWeightC a (q₁ * q₂) (∏ i : Fin 5, n i)‖ := by
    calc _ = ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
              ∑ j ∈ Idx, ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs), _ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  have hCardIdx : (Idx.card : ℝ) ≤ 256 * (Real.log x) ^ 4 := by
    have hEq : (Idx.card : ℝ) = ((k₂ : ℝ) * (k₂ : ℝ)) * ((k₃ : ℝ) * (k₃ : ℝ)) := by
      dsimp [Idx]; simp [Finset.card_product]
    rw [hEq]
    have h2 : (k₂ : ℝ) * (k₂ : ℝ) ≤ (4 * Real.log x) * (4 * Real.log x) := mul_le_mul hk2le hk2le (Nat.cast_nonneg _) (by positivity)
    have h3 : (k₃ : ℝ) * (k₃ : ℝ) ≤ (4 * Real.log x) * (4 * Real.log x) := mul_le_mul hk3le hk3le (Nat.cast_nonneg _) (by positivity)
    calc _ ≤ ((4 * Real.log x) * (4 * Real.log x)) * ((4 * Real.log x) * (4 * Real.log x)) :=
          mul_le_mul h2 h3 (by positivity) (by positivity)
      _ = 256 * (Real.log x) ^ 4 := by ring
  calc _ ≤ ∑ _j ∈ Idx, (C5 * x / (Real.log x) ^ (A + 4)) :=
        ((Finset.sum_le_sum fun q₁ _ => Finset.sum_le_sum fun q₂ _ => norm_sum_le _ _).trans_eq hSw).trans
          (Finset.sum_le_sum fun j hj => hEach j hj)
    _ = (Idx.card : ℝ) * (C5 * x / (Real.log x) ^ (A + 4)) := by simp
    _ ≤ (256 * (Real.log x) ^ 4) * (C5 * x / (Real.log x) ^ (A + 4)) := mul_le_mul_of_nonneg_right hCardIdx (by positivity)
    _ = 256 * C5 * x / (Real.log x) ^ A := by
        rw [Real.rpow_add hlogPos A 4, show (Real.log x) ^ (4 : ℝ) = (Real.log x) ^ (4 : ℕ) by rw [← Real.rpow_natCast]; norm_num]
        field_simp [(Real.rpow_pos_of_pos hlogPos A).ne', hlogPos.ne']

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private lemma threePrimes_rem_J6_box_eq
    {z₁ : ℝ} {L₁ U₁ L₂ U₂ L₃ U₃ : ℕ}
    (hL1_1 : 1 ≤ L₁) (hL2_1 : 1 ≤ L₂) (hL3_1 : 1 ≤ L₃) (w : ℕ → ℂ) (j₁ j₂ j₃ j₄ j₅ j₆ : ℕ) :
    let Pv : Fin 6 → ℝ :=
      ![(2 : ℝ) ^ j₁ * z₁, (2 : ℝ) ^ j₂ * z₁, (2 : ℝ) ^ j₃ * z₁,
        (2 : ℝ) ^ j₄ * z₁, (2 : ℝ) ^ j₅ * z₁, (2 : ℝ) ^ j₆ * z₁]
    let constraints : List (MonomialConstraint 6) :=
      [mcLe (by decide : (0 : Fin 6) ≠ 1), mcProdGe (by decide : (0 : Fin 6) ≠ 1) L₁, mcProdLe (by decide : (0 : Fin 6) ≠ 1) U₁,
       mcLe (by decide : (2 : Fin 6) ≠ 3), mcProdGe (by decide : (2 : Fin 6) ≠ 3) L₂, mcProdLe (by decide : (2 : Fin 6) ≠ 3) U₂,
       mcLe (by decide : (4 : Fin 6) ≠ 5), mcProdGe (by decide : (4 : Fin 6) ≠ 5) L₃, mcProdLe (by decide : (4 : Fin 6) ≠ 5) U₃]
    (∑ p₁ ∈ (dyadicIoc ((2 : ℝ) ^ j₁ * z₁)).filter Nat.Prime, ∑ p₂ ∈ (dyadicIoc ((2 : ℝ) ^ j₂ * z₁)).filter Nat.Prime,
      ∑ p₃ ∈ (dyadicIoc ((2 : ℝ) ^ j₃ * z₁)).filter Nat.Prime, ∑ p₄ ∈ (dyadicIoc ((2 : ℝ) ^ j₄ * z₁)).filter Nat.Prime,
        ∑ p₅ ∈ (dyadicIoc ((2 : ℝ) ^ j₅ * z₁)).filter Nat.Prime, ∑ p₆ ∈ (dyadicIoc ((2 : ℝ) ^ j₆ * z₁)).filter Nat.Prime,
          if (p₁ ≤ p₂ ∧ p₁ * p₂ ∈ Finset.Icc L₁ U₁) ∧ (p₃ ≤ p₄ ∧ p₃ * p₄ ∈ Finset.Icc L₂ U₂) ∧
              (p₅ ≤ p₆ ∧ p₅ * p₆ ∈ Finset.Icc L₃ U₃)
          then w ((p₁ * p₂) * (p₃ * p₄) * (p₅ * p₆)) else 0) =
      ∑ n ∈ (dyadicBox Pv).filter (fun n => (∀ i : Fin 6, (n i).Prime) ∧ ∀ c ∈ constraints, c.holds n),
        w (∏ i : Fin 6, n i) := by
  intro Pv constraints
  let e : (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) ≃ (Fin 6 → ℕ) :=
    { toFun := fun t => ![t.1.1.1.1.1, t.1.1.1.1.2, t.1.1.1.2, t.1.1.2, t.1.2, t.2]
      invFun := fun n => (((((n 0, n 1), n 2), n 3), n 4), n 5)
      left_inv := fun ⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩ => rfl
      right_inv := fun n => by ext i; fin_cases i <;> rfl }
  have hL :
      (∑ p₁ ∈ (dyadicIoc ((2 : ℝ) ^ j₁ * z₁)).filter Nat.Prime, ∑ p₂ ∈ (dyadicIoc ((2 : ℝ) ^ j₂ * z₁)).filter Nat.Prime,
        ∑ p₃ ∈ (dyadicIoc ((2 : ℝ) ^ j₃ * z₁)).filter Nat.Prime, ∑ p₄ ∈ (dyadicIoc ((2 : ℝ) ^ j₄ * z₁)).filter Nat.Prime,
          ∑ p₅ ∈ (dyadicIoc ((2 : ℝ) ^ j₅ * z₁)).filter Nat.Prime, ∑ p₆ ∈ (dyadicIoc ((2 : ℝ) ^ j₆ * z₁)).filter Nat.Prime,
            if (p₁ ≤ p₂ ∧ p₁ * p₂ ∈ Finset.Icc L₁ U₁) ∧ (p₃ ≤ p₄ ∧ p₃ * p₄ ∈ Finset.Icc L₂ U₂) ∧
                (p₅ ≤ p₆ ∧ p₅ * p₆ ∈ Finset.Icc L₃ U₃)
            then w ((p₁ * p₂) * (p₃ * p₄) * (p₅ * p₆)) else 0) =
      ∑ t ∈ (((((dyadicIoc ((2 : ℝ) ^ j₁ * z₁) ×ˢ dyadicIoc ((2 : ℝ) ^ j₂ * z₁)) ×ˢ dyadicIoc ((2 : ℝ) ^ j₃ * z₁)) ×ˢ
          dyadicIoc ((2 : ℝ) ^ j₄ * z₁)) ×ˢ dyadicIoc ((2 : ℝ) ^ j₅ * z₁)) ×ˢ dyadicIoc ((2 : ℝ) ^ j₆ * z₁)).filter
          (fun t => (t.1.1.1.1.1.Prime ∧ t.1.1.1.1.2.Prime ∧ t.1.1.1.2.Prime ∧ t.1.1.2.Prime ∧ t.1.2.Prime ∧ t.2.Prime) ∧
            (t.1.1.1.1.1 ≤ t.1.1.1.1.2 ∧ t.1.1.1.1.1 * t.1.1.1.1.2 ∈ Finset.Icc L₁ U₁) ∧
            (t.1.1.1.2 ≤ t.1.1.2 ∧ t.1.1.1.2 * t.1.1.2 ∈ Finset.Icc L₂ U₂) ∧
            (t.1.2 ≤ t.2 ∧ t.1.2 * t.2 ∈ Finset.Icc L₃ U₃)),
        w ((t.1.1.1.1.1 * t.1.1.1.1.2) * (t.1.1.1.2 * t.1.1.2) * (t.1.2 * t.2)) := by
    symm
    rw [Finset.sum_filter, Finset.sum_product, Finset.sum_product, Finset.sum_product, Finset.sum_product, Finset.sum_product]
    symm
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun p₁ _ => ?_
    by_cases hp1 : p₁.Prime
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hp1), Finset.sum_filter]
      refine Finset.sum_congr rfl fun p₂ _ => ?_
      by_cases hp2 : p₂.Prime
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hp2), Finset.sum_filter]
        refine Finset.sum_congr rfl fun p₃ _ => ?_
        by_cases hp3 : p₃.Prime
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hp3), Finset.sum_filter]
          refine Finset.sum_congr rfl fun p₄ _ => ?_
          by_cases hp4 : p₄.Prime
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hp4), Finset.sum_filter]
            refine Finset.sum_congr rfl fun p₅ _ => ?_
            by_cases hp5 : p₅.Prime
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hp5), Finset.sum_filter]
              refine Finset.sum_congr rfl fun p₆ _ => ?_
              by_cases hp6 : p₆.Prime <;>
                by_cases hc : (p₁ ≤ p₂ ∧ p₁ * p₂ ∈ Finset.Icc L₁ U₁) ∧ (p₃ ≤ p₄ ∧ p₃ * p₄ ∈ Finset.Icc L₂ U₂) ∧
                  (p₅ ≤ p₆ ∧ p₅ * p₆ ∈ Finset.Icc L₃ U₃) <;>
                simp only [hp1, hp2, hp3, hp4, hp5, hp6, hc, and_self, and_true, and_false, ↓reduceIte]
            · simp only [hp5, and_false, false_and, ↓reduceIte, Finset.sum_const_zero]
          · simp only [hp4, and_false, false_and, ↓reduceIte, Finset.sum_const_zero]
        · simp only [hp3, and_false, false_and, ↓reduceIte, Finset.sum_const_zero]
      · simp only [hp2, and_false, false_and, ↓reduceIte, Finset.sum_const_zero]
    · simp only [hp1, false_and, ↓reduceIte, Finset.sum_const_zero]
  rw [hL]
  refine Finset.sum_nbij e.toFun ?_ (fun _ _ _ _ h => e.injective h) ?_ ?_
  · intro t ht
    obtain ⟨htBox, ⟨hp1, hp2, hp3, hp4, hp5, hp6⟩, ⟨h12le, h12I⟩, ⟨h34le, h34I⟩, ⟨h56le, h56I⟩⟩ := Finset.mem_filter.mp ht
    obtain ⟨ht15, ht6⟩ := Finset.mem_product.mp htBox
    obtain ⟨ht14, ht5⟩ := Finset.mem_product.mp ht15
    obtain ⟨ht13, ht4⟩ := Finset.mem_product.mp ht14
    obtain ⟨ht12, ht3⟩ := Finset.mem_product.mp ht13
    obtain ⟨ht1, ht2⟩ := Finset.mem_product.mp ht12
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => by fin_cases i; exact ht1; exact ht2; exact ht3; exact ht4; exact ht5; exact ht6,
      fun i => by fin_cases i; exact hp1; exact hp2; exact hp3; exact hp4; exact hp5; exact hp6, ?_⟩
    intro c hc
    simp only [constraints, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (mcLe_holds (by decide : (0 : Fin 6) ≠ 1) _ hp2.pos).mpr h12le
    · exact (mcProdGe_holds (by decide : (0 : Fin 6) ≠ 1) hL1_1 _ hp1.pos hp2.pos).mpr (Finset.mem_Icc.mp h12I).1
    · exact (mcProdLe_holds (by decide : (0 : Fin 6) ≠ 1) U₁ _).mpr (Finset.mem_Icc.mp h12I).2
    · exact (mcLe_holds (by decide : (2 : Fin 6) ≠ 3) _ hp4.pos).mpr h34le
    · exact (mcProdGe_holds (by decide : (2 : Fin 6) ≠ 3) hL2_1 _ hp3.pos hp4.pos).mpr (Finset.mem_Icc.mp h34I).1
    · exact (mcProdLe_holds (by decide : (2 : Fin 6) ≠ 3) U₂ _).mpr (Finset.mem_Icc.mp h34I).2
    · exact (mcLe_holds (by decide : (4 : Fin 6) ≠ 5) _ hp6.pos).mpr h56le
    · exact (mcProdGe_holds (by decide : (4 : Fin 6) ≠ 5) hL3_1 _ hp5.pos hp6.pos).mpr (Finset.mem_Icc.mp h56I).1
    · exact (mcProdLe_holds (by decide : (4 : Fin 6) ≠ 5) U₃ _).mpr (Finset.mem_Icc.mp h56I).2
  · intro n hn
    obtain ⟨hnBox, hnPr, hnC⟩ := Finset.mem_filter.mp hn
    refine ⟨e.symm n, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mp hnBox 0, Fintype.mem_piFinset.mp hnBox 1⟩,
        Fintype.mem_piFinset.mp hnBox 2⟩, Fintype.mem_piFinset.mp hnBox 3⟩, Fintype.mem_piFinset.mp hnBox 4⟩,
      Fintype.mem_piFinset.mp hnBox 5⟩,
      ⟨hnPr 0, hnPr 1, hnPr 2, hnPr 3, hnPr 4, hnPr 5⟩, ?_, ?_, ?_⟩, e.apply_symm_apply n⟩
    · exact ⟨(mcLe_holds (by decide : (0 : Fin 6) ≠ 1) n (hnPr 1).pos).mp (hnC _ (by simp only [constraints, List.mem_cons, true_or])),
        Finset.mem_Icc.mpr ⟨(mcProdGe_holds (by decide : (0 : Fin 6) ≠ 1) hL1_1 n (hnPr 0).pos (hnPr 1).pos).mp
          (hnC _ (by simp only [constraints, List.mem_cons, true_or, or_true])),
          (mcProdLe_holds (by decide : (0 : Fin 6) ≠ 1) U₁ n).mp (hnC _ (by simp only [constraints, List.mem_cons, true_or, or_true]))⟩⟩
    · exact ⟨(mcLe_holds (by decide : (2 : Fin 6) ≠ 3) n (hnPr 3).pos).mp (hnC _ (by simp only [constraints, List.mem_cons, true_or, or_true])),
        Finset.mem_Icc.mpr ⟨(mcProdGe_holds (by decide : (2 : Fin 6) ≠ 3) hL2_1 n (hnPr 2).pos (hnPr 3).pos).mp
          (hnC _ (by simp only [constraints, List.mem_cons, true_or, or_true])),
          (mcProdLe_holds (by decide : (2 : Fin 6) ≠ 3) U₂ n).mp (hnC _ (by simp only [constraints, List.mem_cons, true_or, or_true]))⟩⟩
    · exact ⟨(mcLe_holds (by decide : (4 : Fin 6) ≠ 5) n (hnPr 5).pos).mp (hnC _ (by simp only [constraints, List.mem_cons, true_or, or_true])),
        Finset.mem_Icc.mpr ⟨(mcProdGe_holds (by decide : (4 : Fin 6) ≠ 5) hL3_1 n (hnPr 4).pos (hnPr 5).pos).mp
          (hnC _ (by simp only [constraints, List.mem_cons, true_or, or_true])),
          (mcProdLe_holds (by decide : (4 : Fin 6) ≠ 5) U₃ n).mp (hnC _ (by simp only [constraints, List.mem_cons, true_or, or_true]))⟩⟩
  · intro t _; congr 1; simp [e, Fin.prod_univ_six]; ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma threePrimes_rem_J6_rewrite
    {z₁ : ℝ} (hZ1ge1 : 1 ≤ z₁) {L₁ U₁ L₂ U₂ L₃ U₃ : ℕ}
    (hL1_1 : 1 ≤ L₁) (hL2_1 : 1 ≤ L₂) (hL3_1 : 1 ≤ L₃) (w : ℕ → ℂ) :
    let k₁ : ℕ := Nat.log 2 U₁ + 1
    let k₂ : ℕ := Nat.log 2 U₂ + 1
    let k₃ : ℕ := Nat.log 2 U₃ + 1
    let Idx := ((Finset.range k₁ ×ˢ Finset.range k₁) ×ˢ (Finset.range k₂ ×ˢ Finset.range k₂)) ×ˢ (Finset.range k₃ ×ˢ Finset.range k₃)
    let Pv : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) → Fin 6 → ℝ := fun j =>
      ![(2 : ℝ) ^ j.1.1.1 * z₁, (2 : ℝ) ^ j.1.1.2 * z₁, (2 : ℝ) ^ j.1.2.1 * z₁,
        (2 : ℝ) ^ j.1.2.2 * z₁, (2 : ℝ) ^ j.2.1 * z₁, (2 : ℝ) ^ j.2.2 * z₁]
    let constraints : List (MonomialConstraint 6) :=
      [mcLe (by decide : (0 : Fin 6) ≠ 1), mcProdGe (by decide : (0 : Fin 6) ≠ 1) L₁, mcProdLe (by decide : (0 : Fin 6) ≠ 1) U₁,
       mcLe (by decide : (2 : Fin 6) ≠ 3), mcProdGe (by decide : (2 : Fin 6) ≠ 3) L₂, mcProdLe (by decide : (2 : Fin 6) ≠ 3) U₂,
       mcLe (by decide : (4 : Fin 6) ≠ 5), mcProdGe (by decide : (4 : Fin 6) ≠ 5) L₃, mcProdLe (by decide : (4 : Fin 6) ≠ 5) U₃]
    semiPrimeSum z₁ L₁ U₁ (fun m₁ => semiPrimeSum z₁ L₂ U₂ (fun m₂ => semiPrimeSum z₁ L₃ U₃ (fun m₃ => w (m₁ * m₂ * m₃)))) =
      ∑ j ∈ Idx,
        ∑ n ∈ (dyadicBox (Pv j)).filter (fun n => (∀ i : Fin 6, (n i).Prime) ∧ ∀ c ∈ constraints, c.holds n),
          w (∏ i : Fin 6, n i) := by
  intro k₁ k₂ k₃ Idx Pv constraints
  simp_rw [semiPrimeSum_eq_dyadic hZ1ge1]
  have hStep2 : ∀ p₁ p₂ p₃ p₄ : ℕ,
      (if p₃ ≤ p₄ ∧ p₃ * p₄ ∈ Finset.Icc L₂ U₂ then
        ∑ j₅ ∈ Finset.range (Nat.log 2 U₃ + 1), ∑ j₆ ∈ Finset.range (Nat.log 2 U₃ + 1),
          ∑ p₅ ∈ (dyadicIoc ((2 : ℝ) ^ j₅ * z₁)).filter Nat.Prime, ∑ p₆ ∈ (dyadicIoc ((2 : ℝ) ^ j₆ * z₁)).filter Nat.Prime,
            if p₅ ≤ p₆ ∧ p₅ * p₆ ∈ Finset.Icc L₃ U₃ then w ((p₁ * p₂) * (p₃ * p₄) * (p₅ * p₆)) else 0
      else 0) =
      ∑ j₅ ∈ Finset.range k₃, ∑ j₆ ∈ Finset.range k₃,
        ∑ p₅ ∈ (dyadicIoc ((2 : ℝ) ^ j₅ * z₁)).filter Nat.Prime, ∑ p₆ ∈ (dyadicIoc ((2 : ℝ) ^ j₆ * z₁)).filter Nat.Prime,
          if (p₃ ≤ p₄ ∧ p₃ * p₄ ∈ Finset.Icc L₂ U₂) ∧ (p₅ ≤ p₆ ∧ p₅ * p₆ ∈ Finset.Icc L₃ U₃)
          then w ((p₁ * p₂) * (p₃ * p₄) * (p₅ * p₆)) else 0 := fun p₁ p₂ p₃ p₄ => by
    dsimp only [k₃]
    by_cases h : p₃ ≤ p₄ ∧ p₃ * p₄ ∈ Finset.Icc L₂ U₂
    · simp only [h, true_and, ↓reduceIte]
    · simp only [h, false_and, ↓reduceIte, Finset.sum_const_zero]
  have hEq2 :
      (∑ j₁ ∈ Finset.range k₁, ∑ j₂ ∈ Finset.range k₁,
        ∑ p₁ ∈ (dyadicIoc ((2 : ℝ) ^ j₁ * z₁)).filter Nat.Prime, ∑ p₂ ∈ (dyadicIoc ((2 : ℝ) ^ j₂ * z₁)).filter Nat.Prime,
          if p₁ ≤ p₂ ∧ p₁ * p₂ ∈ Finset.Icc L₁ U₁ then
            ∑ j₃ ∈ Finset.range k₂, ∑ j₄ ∈ Finset.range k₂,
              ∑ p₃ ∈ (dyadicIoc ((2 : ℝ) ^ j₃ * z₁)).filter Nat.Prime, ∑ p₄ ∈ (dyadicIoc ((2 : ℝ) ^ j₄ * z₁)).filter Nat.Prime,
                if p₃ ≤ p₄ ∧ p₃ * p₄ ∈ Finset.Icc L₂ U₂ then
                  ∑ j₅ ∈ Finset.range k₃, ∑ j₆ ∈ Finset.range k₃,
                    ∑ p₅ ∈ (dyadicIoc ((2 : ℝ) ^ j₅ * z₁)).filter Nat.Prime, ∑ p₆ ∈ (dyadicIoc ((2 : ℝ) ^ j₆ * z₁)).filter Nat.Prime,
                      if p₅ ≤ p₆ ∧ p₅ * p₆ ∈ Finset.Icc L₃ U₃ then w ((p₁ * p₂) * (p₃ * p₄) * (p₅ * p₆)) else 0
                else 0
          else 0) =
      ∑ j₁ ∈ Finset.range k₁, ∑ j₂ ∈ Finset.range k₁,
        ∑ p₁ ∈ (dyadicIoc ((2 : ℝ) ^ j₁ * z₁)).filter Nat.Prime, ∑ p₂ ∈ (dyadicIoc ((2 : ℝ) ^ j₂ * z₁)).filter Nat.Prime,
          if p₁ ≤ p₂ ∧ p₁ * p₂ ∈ Finset.Icc L₁ U₁ then
            ∑ j₃ ∈ Finset.range k₂, ∑ j₄ ∈ Finset.range k₂,
              ∑ p₃ ∈ (dyadicIoc ((2 : ℝ) ^ j₃ * z₁)).filter Nat.Prime, ∑ p₄ ∈ (dyadicIoc ((2 : ℝ) ^ j₄ * z₁)).filter Nat.Prime,
                ∑ j₅ ∈ Finset.range k₃, ∑ j₆ ∈ Finset.range k₃,
                  ∑ p₅ ∈ (dyadicIoc ((2 : ℝ) ^ j₅ * z₁)).filter Nat.Prime, ∑ p₆ ∈ (dyadicIoc ((2 : ℝ) ^ j₆ * z₁)).filter Nat.Prime,
                    if (p₃ ≤ p₄ ∧ p₃ * p₄ ∈ Finset.Icc L₂ U₂) ∧ (p₅ ≤ p₆ ∧ p₅ * p₆ ∈ Finset.Icc L₃ U₃)
                    then w ((p₁ * p₂) * (p₃ * p₄) * (p₅ * p₆)) else 0
          else 0 :=
    Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ =>
      Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => by
        by_cases h : p₁ ≤ p₂ ∧ p₁ * p₂ ∈ Finset.Icc L₁ U₁
        · simp only [h, and_self, ↓reduceIte]
          dsimp only [k₃]
          exact Finset.sum_congr rfl fun j₃ _ => Finset.sum_congr rfl fun j₄ _ =>
            Finset.sum_congr rfl fun p₃ _ => Finset.sum_congr rfl fun p₄ _ => hStep2 p₁ p₂ p₃ p₄
        · simp only [h, ↓reduceIte]
  dsimp only [k₁, k₂] at hEq2
  rw [hEq2]
  have hStep1 : ∀ p₁ p₂ : ℕ,
      (if p₁ ≤ p₂ ∧ p₁ * p₂ ∈ Finset.Icc L₁ U₁ then
        ∑ j₃ ∈ Finset.range (Nat.log 2 U₂ + 1), ∑ j₄ ∈ Finset.range (Nat.log 2 U₂ + 1),
          ∑ p₃ ∈ (dyadicIoc ((2 : ℝ) ^ j₃ * z₁)).filter Nat.Prime, ∑ p₄ ∈ (dyadicIoc ((2 : ℝ) ^ j₄ * z₁)).filter Nat.Prime,
            ∑ j₅ ∈ Finset.range k₃, ∑ j₆ ∈ Finset.range k₃,
              ∑ p₅ ∈ (dyadicIoc ((2 : ℝ) ^ j₅ * z₁)).filter Nat.Prime, ∑ p₆ ∈ (dyadicIoc ((2 : ℝ) ^ j₆ * z₁)).filter Nat.Prime,
                if (p₃ ≤ p₄ ∧ p₃ * p₄ ∈ Finset.Icc L₂ U₂) ∧ (p₅ ≤ p₆ ∧ p₅ * p₆ ∈ Finset.Icc L₃ U₃)
                then w ((p₁ * p₂) * (p₃ * p₄) * (p₅ * p₆)) else 0
      else 0) =
      ∑ j₃ ∈ Finset.range k₂, ∑ j₄ ∈ Finset.range k₂, ∑ j₅ ∈ Finset.range k₃, ∑ j₆ ∈ Finset.range k₃,
        ∑ p₃ ∈ (dyadicIoc ((2 : ℝ) ^ j₃ * z₁)).filter Nat.Prime, ∑ p₄ ∈ (dyadicIoc ((2 : ℝ) ^ j₄ * z₁)).filter Nat.Prime,
          ∑ p₅ ∈ (dyadicIoc ((2 : ℝ) ^ j₅ * z₁)).filter Nat.Prime, ∑ p₆ ∈ (dyadicIoc ((2 : ℝ) ^ j₆ * z₁)).filter Nat.Prime,
            if (p₁ ≤ p₂ ∧ p₁ * p₂ ∈ Finset.Icc L₁ U₁) ∧ (p₃ ≤ p₄ ∧ p₃ * p₄ ∈ Finset.Icc L₂ U₂) ∧
                (p₅ ≤ p₆ ∧ p₅ * p₆ ∈ Finset.Icc L₃ U₃)
            then w ((p₁ * p₂) * (p₃ * p₄) * (p₅ * p₆)) else 0 := fun p₁ p₂ => by
    dsimp only [k₂]
    by_cases h : p₁ ≤ p₂ ∧ p₁ * p₂ ∈ Finset.Icc L₁ U₁
    · simp only [h, true_and, ↓reduceIte]
      refine Finset.sum_congr rfl fun j₃ _ => Finset.sum_congr rfl fun j₄ _ => ?_
      calc _ = ∑ p₃ ∈ _, ∑ j₅ ∈ Finset.range k₃, ∑ j₆ ∈ Finset.range k₃, ∑ p₄ ∈ _, _ := by
            refine Finset.sum_congr rfl fun _ _ => ?_; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    · simp only [h, false_and, ↓reduceIte, Finset.sum_const_zero]
  refine (Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ =>
    Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => hStep1 p₁ p₂).trans ?_
  have hSw4 : ∀ {α β γ δ ι κ : Type} (S₁ : Finset α) (S₂ : Finset β) (T₁ : Finset γ) (T₂ : Finset δ)
      (T₃ : Finset ι) (T₄ : Finset κ) (F : α → β → γ → δ → ι → κ → ℂ),
      (∑ x₁ ∈ S₁, ∑ x₂ ∈ S₂, ∑ y₁ ∈ T₁, ∑ y₂ ∈ T₂, ∑ y₃ ∈ T₃, ∑ y₄ ∈ T₄, F x₁ x₂ y₁ y₂ y₃ y₄) =
      ∑ y₁ ∈ T₁, ∑ y₂ ∈ T₂, ∑ y₃ ∈ T₃, ∑ y₄ ∈ T₄, ∑ x₁ ∈ S₁, ∑ x₂ ∈ S₂, F x₁ x₂ y₁ y₂ y₃ y₄ := by
    intro _ _ _ _ _ _ S₁ S₂ T₁ T₂ T₃ T₄ F
    have hOne : ∀ x₁, (∑ x₂ ∈ S₂, ∑ y₁ ∈ T₁, ∑ y₂ ∈ T₂, ∑ y₃ ∈ T₃, ∑ y₄ ∈ T₄, F x₁ x₂ y₁ y₂ y₃ y₄) =
        ∑ y₁ ∈ T₁, ∑ y₂ ∈ T₂, ∑ y₃ ∈ T₃, ∑ y₄ ∈ T₄, ∑ x₂ ∈ S₂, F x₁ x₂ y₁ y₂ y₃ y₄ := fun x₁ => by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    refine (Finset.sum_congr rfl fun x₁ _ => hOne x₁).trans ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have hPull :
      (∑ j₁ ∈ Finset.range k₁, ∑ j₂ ∈ Finset.range k₁,
        ∑ p₁ ∈ (dyadicIoc ((2 : ℝ) ^ j₁ * z₁)).filter Nat.Prime, ∑ p₂ ∈ (dyadicIoc ((2 : ℝ) ^ j₂ * z₁)).filter Nat.Prime,
          ∑ j₃ ∈ Finset.range k₂, ∑ j₄ ∈ Finset.range k₂, ∑ j₅ ∈ Finset.range k₃, ∑ j₆ ∈ Finset.range k₃,
            ∑ p₃ ∈ (dyadicIoc ((2 : ℝ) ^ j₃ * z₁)).filter Nat.Prime, ∑ p₄ ∈ (dyadicIoc ((2 : ℝ) ^ j₄ * z₁)).filter Nat.Prime,
              ∑ p₅ ∈ (dyadicIoc ((2 : ℝ) ^ j₅ * z₁)).filter Nat.Prime, ∑ p₆ ∈ (dyadicIoc ((2 : ℝ) ^ j₆ * z₁)).filter Nat.Prime,
                if (p₁ ≤ p₂ ∧ p₁ * p₂ ∈ Finset.Icc L₁ U₁) ∧ (p₃ ≤ p₄ ∧ p₃ * p₄ ∈ Finset.Icc L₂ U₂) ∧
                    (p₅ ≤ p₆ ∧ p₅ * p₆ ∈ Finset.Icc L₃ U₃)
                then w ((p₁ * p₂) * (p₃ * p₄) * (p₅ * p₆)) else 0) =
      ∑ j ∈ Idx,
        ∑ p₁ ∈ (dyadicIoc ((2 : ℝ) ^ j.1.1.1 * z₁)).filter Nat.Prime, ∑ p₂ ∈ (dyadicIoc ((2 : ℝ) ^ j.1.1.2 * z₁)).filter Nat.Prime,
          ∑ p₃ ∈ (dyadicIoc ((2 : ℝ) ^ j.1.2.1 * z₁)).filter Nat.Prime, ∑ p₄ ∈ (dyadicIoc ((2 : ℝ) ^ j.1.2.2 * z₁)).filter Nat.Prime,
            ∑ p₅ ∈ (dyadicIoc ((2 : ℝ) ^ j.2.1 * z₁)).filter Nat.Prime, ∑ p₆ ∈ (dyadicIoc ((2 : ℝ) ^ j.2.2 * z₁)).filter Nat.Prime,
              if (p₁ ≤ p₂ ∧ p₁ * p₂ ∈ Finset.Icc L₁ U₁) ∧ (p₃ ≤ p₄ ∧ p₃ * p₄ ∈ Finset.Icc L₂ U₂) ∧
                  (p₅ ≤ p₆ ∧ p₅ * p₆ ∈ Finset.Icc L₃ U₃)
              then w ((p₁ * p₂) * (p₃ * p₄) * (p₅ * p₆)) else 0 := by
    dsimp only [Idx]; symm
    rw [Finset.sum_product, Finset.sum_product, Finset.sum_product]
    refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
    rw [Finset.sum_product]
    refine (Finset.sum_congr rfl fun j₃ _ => Finset.sum_congr rfl fun j₄ _ => Finset.sum_product _ _ _).trans ?_
    dsimp only
    exact (hSw4 _ _ _ _ _ _ _).symm
  rw [hPull]
  exact Finset.sum_congr rfl fun j _ =>
    threePrimes_rem_J6_box_eq hL1_1 hL2_1 hL3_1 w j.1.1.1 j.1.1.2 j.1.2.1 j.1.2.2 j.2.1 j.2.2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma threePrimes_rem_J6_le
    {a : ℤ} (ha : a ≠ 0) {ε A c₁ c₂ : ℝ} (hε : 0 < ε) (hA : 0 < A) (hc1 : 0 < c₁) (hc12 : c₁ ≤ c₂) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x Q₁ Q₂ P₁ P₂ P₃ : ℝ) (L₁ U₁ L₂ U₂ L₃ U₃ : ℕ),
        16 ≤ x →
        MaynardModuliRegion x ε Q₁ Q₂ →
        x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂ →
        z1Param x ε ≤ P₁ → z1Param x ε ≤ P₂ → z1Param x ε ≤ P₃ →
        c₁ * x ≤ P₁ * P₂ * P₃ → P₁ * P₂ * P₃ ≤ c₂ * x →
        (U₁ : ℝ) ≤ 8 * x → (U₂ : ℝ) ≤ 8 * x → (U₃ : ℝ) ≤ 8 * x →
        ⌊P₁⌋₊ < L₁ → U₁ ≤ ⌊2 * P₁⌋₊ →
        ⌊P₂⌋₊ < L₂ → U₂ ≤ ⌊2 * P₂⌋₊ →
        ⌊P₃⌋₊ < L₃ → U₃ ≤ ⌊2 * P₃⌋₊ →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖semiPrimeSum (z1Param x ε) L₁ U₁ (fun m₁ =>
              semiPrimeSum (z1Param x ε) L₂ U₂ (fun m₂ =>
                semiPrimeSum (z1Param x ε) L₃ U₃ (fun m₃ => apWeightC a (q₁ * q₂) (m₁ * m₂ * m₃))))‖ ≤
          C * x / (Real.log x) ^ A := by
  obtain ⟨C6, hC6Pos, h6⟩ := fourPrimes_prime_box_of_engines ha 6 288 (by norm_num)
    (c₁ := c₁ / 64) (c₂ := 8 * c₂) hε (show 0 < A + 6 by positivity) (show 0 < c₁ / 64 by positivity) (by linarith only [hc1, hc12])
  refine ⟨4096 * C6, by positivity, ?_⟩
  intro x Q₁ Q₂ P₁ P₂ P₃ L₁ U₁ L₂ U₂ L₃ U₃ hx16 hReg hQlo hP1z hP2z hP3z hProdLo hProdHi hU1x hU2x hU3x
    hL1 hU1 hL2 hU2 hL3 hU3
  have hxPos : 0 < x := by linarith only [hx16]
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
  let z₁ : ℝ := z1Param x ε
  have hZ1ge1 : 1 ≤ z₁ := Real.one_le_rpow (by linarith only [hx16]) (by have := (internalEps_props hε).1; positivity)
  have hP1ge1 : 1 ≤ P₁ := hZ1ge1.trans hP1z
  have hP2ge1 : 1 ≤ P₂ := hZ1ge1.trans hP2z
  have hP3ge1 : 1 ≤ P₃ := hZ1ge1.trans hP3z
  have hL1_1 : 1 ≤ L₁ := by have : 1 ≤ ⌊P₁⌋₊ := Nat.le_floor hP1ge1; omega
  have hL2_1 : 1 ≤ L₂ := by have : 1 ≤ ⌊P₂⌋₊ := Nat.le_floor hP2ge1; omega
  have hL3_1 : 1 ≤ L₃ := by have : 1 ≤ ⌊P₃⌋₊ := Nat.le_floor hP3ge1; omega
  let k₁ : ℕ := Nat.log 2 U₁ + 1
  let k₂ : ℕ := Nat.log 2 U₂ + 1
  let k₃ : ℕ := Nat.log 2 U₃ + 1
  have hk1le : (k₁ : ℝ) ≤ 4 * Real.log x := h5ThreePrimes_nat_log2_add_one_le_four_log_3p hx16 hU1x
  have hk2le : (k₂ : ℝ) ≤ 4 * Real.log x := h5ThreePrimes_nat_log2_add_one_le_four_log_3p hx16 hU2x
  have hk3le : (k₃ : ℝ) ≤ 4 * Real.log x := h5ThreePrimes_nat_log2_add_one_le_four_log_3p hx16 hU3x
  let Idx := ((Finset.range k₁ ×ˢ Finset.range k₁) ×ˢ (Finset.range k₂ ×ˢ Finset.range k₂)) ×ˢ (Finset.range k₃ ×ˢ Finset.range k₃)
  let Pv : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) → Fin 6 → ℝ := fun j =>
    ![(2 : ℝ) ^ j.1.1.1 * z₁, (2 : ℝ) ^ j.1.1.2 * z₁, (2 : ℝ) ^ j.1.2.1 * z₁,
      (2 : ℝ) ^ j.1.2.2 * z₁, (2 : ℝ) ^ j.2.1 * z₁, (2 : ℝ) ^ j.2.2 * z₁]
  let constraints : List (MonomialConstraint 6) :=
    [mcLe (by decide : (0 : Fin 6) ≠ 1), mcProdGe (by decide : (0 : Fin 6) ≠ 1) L₁, mcProdLe (by decide : (0 : Fin 6) ≠ 1) U₁,
     mcLe (by decide : (2 : Fin 6) ≠ 3), mcProdGe (by decide : (2 : Fin 6) ≠ 3) L₂, mcProdLe (by decide : (2 : Fin 6) ≠ 3) U₂,
     mcLe (by decide : (4 : Fin 6) ≠ 5), mcProdGe (by decide : (4 : Fin 6) ≠ 5) L₃, mcProdLe (by decide : (4 : Fin 6) ≠ 5) U₃]
  have hWsum : (constraints.map MonomialConstraint.sepWidth).sum ≤ 288 := by
    have h1 := mcLe_sepWidth (by decide : (0 : Fin 6) ≠ 1)
    have h2 := mcProdGe_sepWidth (by decide : (0 : Fin 6) ≠ 1) L₁
    have h3 := mcProdLe_sepWidth (by decide : (0 : Fin 6) ≠ 1) U₁
    have h4' := mcLe_sepWidth (by decide : (2 : Fin 6) ≠ 3)
    have h5' := mcProdGe_sepWidth (by decide : (2 : Fin 6) ≠ 3) L₂
    have h6' := mcProdLe_sepWidth (by decide : (2 : Fin 6) ≠ 3) U₂
    have h7 := mcLe_sepWidth (by decide : (4 : Fin 6) ≠ 5)
    have h8 := mcProdGe_sepWidth (by decide : (4 : Fin 6) ≠ 5) L₃
    have h9 := mcProdLe_sepWidth (by decide : (4 : Fin 6) ≠ 5) U₃
    dsimp [constraints]; simp; omega
  have hRewrite : ∀ q : ℕ,
      semiPrimeSum z₁ L₁ U₁ (fun m₁ => semiPrimeSum z₁ L₂ U₂ (fun m₂ => semiPrimeSum z₁ L₃ U₃ (fun m₃ => apWeightC a q (m₁ * m₂ * m₃)))) =
      ∑ j ∈ Idx,
        ∑ n ∈ (dyadicBox (Pv j)).filter (fun n => (∀ i : Fin 6, (n i).Prime) ∧ ∀ c ∈ constraints, c.holds n),
          apWeightC a q (∏ i : Fin 6, n i) := fun q =>
    threePrimes_rem_J6_rewrite hZ1ge1 hL1_1 hL2_1 hL3_1 (apWeightC a q)
  have hEach : ∀ j ∈ Idx,
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ n ∈ (dyadicBox (Pv j)).filter (fun n => (∀ i : Fin 6, (n i).Prime) ∧ ∀ c ∈ constraints, c.holds n),
            apWeightC a (q₁ * q₂) (∏ i : Fin 6, n i)‖) ≤
      C6 * x / (Real.log x) ^ (A + 6) := by
    intro j _
    by_cases hNon : ((dyadicBox (Pv j)).filter (fun n => (∀ i : Fin 6, (n i).Prime) ∧ ∀ c ∈ constraints, c.holds n)).Nonempty
    · obtain ⟨n₀, hn₀⟩ := hNon
      obtain ⟨hn0Box, hn0Pr, hn0C⟩ := Finset.mem_filter.mp hn₀
      have hPz' : ∀ i : Fin 6, z₁ ≤ Pv j i := fun i => by
        fin_cases i <;> exact le_mul_of_one_le_left (by linarith only [hZ1ge1]) (one_le_pow₀ (by norm_num))
      have h01mem : n₀ 0 * n₀ 1 ∈ Finset.Icc L₁ U₁ := Finset.mem_Icc.mpr
        ⟨(mcProdGe_holds (by decide : (0 : Fin 6) ≠ 1) hL1_1 n₀ (hn0Pr 0).pos (hn0Pr 1).pos).mp (hn0C _ (by simp [constraints])),
         (mcProdLe_holds (by decide : (0 : Fin 6) ≠ 1) U₁ n₀).mp (hn0C _ (by simp [constraints]))⟩
      have h23mem : n₀ 2 * n₀ 3 ∈ Finset.Icc L₂ U₂ := Finset.mem_Icc.mpr
        ⟨(mcProdGe_holds (by decide : (2 : Fin 6) ≠ 3) hL2_1 n₀ (hn0Pr 2).pos (hn0Pr 3).pos).mp (hn0C _ (by simp [constraints])),
         (mcProdLe_holds (by decide : (2 : Fin 6) ≠ 3) U₂ n₀).mp (hn0C _ (by simp [constraints]))⟩
      have h45mem : n₀ 4 * n₀ 5 ∈ Finset.Icc L₃ U₃ := Finset.mem_Icc.mpr
        ⟨(mcProdGe_holds (by decide : (4 : Fin 6) ≠ 5) hL3_1 n₀ (hn0Pr 4).pos (hn0Pr 5).pos).mp (hn0C _ (by simp [constraints])),
         (mcProdLe_holds (by decide : (4 : Fin 6) ≠ 5) U₃ n₀).mp (hn0C _ (by simp [constraints]))⟩
      obtain ⟨h01lo, h01hi⟩ := dyadic_semiprime_prod_bounds (hZ1ge1.trans (hPz' 0)) (hZ1ge1.trans (hPz' 1)) hP1ge1 hL1 hU1
        (Fintype.mem_piFinset.mp hn0Box 0) (Fintype.mem_piFinset.mp hn0Box 1) h01mem
      obtain ⟨h23lo, h23hi⟩ := dyadic_semiprime_prod_bounds (hZ1ge1.trans (hPz' 2)) (hZ1ge1.trans (hPz' 3)) hP2ge1 hL2 hU2
        (Fintype.mem_piFinset.mp hn0Box 2) (Fintype.mem_piFinset.mp hn0Box 3) h23mem
      obtain ⟨h45lo, h45hi⟩ := dyadic_semiprime_prod_bounds (hZ1ge1.trans (hPz' 4)) (hZ1ge1.trans (hPz' 5)) hP3ge1 hL3 hU3
        (Fintype.mem_piFinset.mp hn0Box 4) (Fintype.mem_piFinset.mp hn0Box 5) h45mem
      have hPvProd : (∏ i : Fin 6, Pv j i) = (Pv j 0 * Pv j 1) * (Pv j 2 * Pv j 3) * (Pv j 4 * Pv j 5) := by
        simp [Pv, Fin.prod_univ_six]; ring
      have hPlo : (c₁ / 64) * x ≤ ∏ i : Fin 6, Pv j i := by
        rw [hPvProd]
        have h12 := mul_le_mul h01lo h23lo (by linarith only [hP2ge1]) (by nlinarith only [hZ1ge1.trans (hPz' 0), hZ1ge1.trans (hPz' 1)])
        have h123 := mul_le_mul h12 h45lo (by linarith only [hP3ge1])
          (mul_nonneg (by nlinarith only [hZ1ge1.trans (hPz' 0), hZ1ge1.trans (hPz' 1)])
            (by nlinarith only [hZ1ge1.trans (hPz' 2), hZ1ge1.trans (hPz' 3)]))
        linarith only [h123, hProdLo, show (P₁ / 4) * (P₂ / 4) * (P₃ / 4) = (P₁ * P₂ * P₃) / 64 by ring]
      have hPhi : (∏ i : Fin 6, Pv j i) ≤ (8 * c₂) * x := by
        rw [hPvProd]
        have h12 := mul_le_mul h01hi h23hi (by nlinarith only [hZ1ge1.trans (hPz' 2), hZ1ge1.trans (hPz' 3)]) (by linarith only [hP1ge1])
        have h123 := mul_le_mul h12 h45hi (by nlinarith only [hZ1ge1.trans (hPz' 4), hZ1ge1.trans (hPz' 5)]) (by positivity)
        linarith only [h123, hProdHi, show (2 * P₁) * (2 * P₂) * (2 * P₃) = 8 * (P₁ * P₂ * P₃) by ring]
      exact h6 x Q₁ Q₂ (Pv j) constraints hx16 hReg hQlo hPz' hPlo hPhi hWsum
    · rw [Finset.not_nonempty_iff_eq_empty.mp hNon]
      simp only [Finset.sum_empty, norm_zero, Finset.sum_const_zero]; positivity
  simp_rw [show z1Param x ε = z₁ from rfl, hRewrite]
  have hSw :
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ∑ j ∈ Idx,
            ‖∑ n ∈ (dyadicBox (Pv j)).filter (fun n => (∀ i : Fin 6, (n i).Prime) ∧ ∀ c ∈ constraints, c.holds n),
              apWeightC a (q₁ * q₂) (∏ i : Fin 6, n i)‖) =
      ∑ j ∈ Idx,
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ n ∈ (dyadicBox (Pv j)).filter (fun n => (∀ i : Fin 6, (n i).Prime) ∧ ∀ c ∈ constraints, c.holds n),
              apWeightC a (q₁ * q₂) (∏ i : Fin 6, n i)‖ := by
    calc _ = ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
              ∑ j ∈ Idx, ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs), _ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  have hCardIdx : (Idx.card : ℝ) ≤ 4096 * (Real.log x) ^ 6 := by
    have hEq : (Idx.card : ℝ) = (((k₁ : ℝ) * (k₁ : ℝ)) * ((k₂ : ℝ) * (k₂ : ℝ))) * ((k₃ : ℝ) * (k₃ : ℝ)) := by
      dsimp [Idx]; simp [Finset.card_product]
    rw [hEq]
    have h1 : (k₁ : ℝ) * (k₁ : ℝ) ≤ (4 * Real.log x) * (4 * Real.log x) := mul_le_mul hk1le hk1le (Nat.cast_nonneg _) (by positivity)
    have h2 : (k₂ : ℝ) * (k₂ : ℝ) ≤ (4 * Real.log x) * (4 * Real.log x) := mul_le_mul hk2le hk2le (Nat.cast_nonneg _) (by positivity)
    have h3 : (k₃ : ℝ) * (k₃ : ℝ) ≤ (4 * Real.log x) * (4 * Real.log x) := mul_le_mul hk3le hk3le (Nat.cast_nonneg _) (by positivity)
    calc _ ≤ (((4 * Real.log x) * (4 * Real.log x)) * ((4 * Real.log x) * (4 * Real.log x))) * ((4 * Real.log x) * (4 * Real.log x)) :=
          mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (by positivity) (by positivity)
      _ = 4096 * (Real.log x) ^ 6 := by ring
  calc _ ≤ ∑ _j ∈ Idx, (C6 * x / (Real.log x) ^ (A + 6)) :=
        ((Finset.sum_le_sum fun q₁ _ => Finset.sum_le_sum fun q₂ _ => norm_sum_le _ _).trans_eq hSw).trans
          (Finset.sum_le_sum fun j hj => hEach j hj)
    _ = (Idx.card : ℝ) * (C6 * x / (Real.log x) ^ (A + 6)) := by simp
    _ ≤ (4096 * (Real.log x) ^ 6) * (C6 * x / (Real.log x) ^ (A + 6)) := mul_le_mul_of_nonneg_right hCardIdx (by positivity)
    _ = 4096 * C6 * x / (Real.log x) ^ A := by
        rw [Real.rpow_add hlogPos A 6, show (Real.log x) ^ (6 : ℝ) = (Real.log x) ^ (6 : ℕ) by rw [← Real.rpow_natCast]; norm_num]
        field_simp [(Real.rpow_pos_of_pos hlogPos A).ne', hlogPos.ne']

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma h5ThreePrimes_threePrimes_prime_sub_rough_le
    {a : ℤ} (ha : a ≠ 0) {ε A c₁ c₂ : ℝ} (hε : 0 < ε) (hA : 0 < A) (hc1 : 0 < c₁) (hc12 : c₁ ≤ c₂) :
    ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, 16 ≤ x₀ ∧
      ∀ (x Q₁ Q₂ P₁ P₂ P₃ : ℝ) (L₁ U₁ L₂ U₂ L₃ U₃ : ℕ),
        x₀ ≤ x →
        MaynardModuliRegion x ε Q₁ Q₂ →
        x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂ →
        z1Param x ε ≤ P₁ → P₁ ≤ x ^ ((3 : ℝ) / 7 + (4 : ℝ) / 5 * internalEps ε) →
        z1Param x ε ≤ P₂ → P₂ ≤ x ^ ((3 : ℝ) / 7 + (4 : ℝ) / 5 * internalEps ε) →
        z1Param x ε ≤ P₃ → P₃ ≤ x ^ ((3 : ℝ) / 7 + (4 : ℝ) / 5 * internalEps ε) →
        c₁ * x ≤ P₁ * P₂ * P₃ → P₁ * P₂ * P₃ ≤ c₂ * x →
        ⌊P₁⌋₊ < L₁ → U₁ ≤ ⌊2 * P₁⌋₊ →
        ⌊P₂⌋₊ < L₂ → U₂ ≤ ⌊2 * P₂⌋₊ →
        ⌊P₃⌋₊ < L₃ → U₃ ≤ ⌊2 * P₃⌋₊ →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖(∑ p₁ ∈ (Finset.Icc L₁ U₁).filter Nat.Prime,
                ∑ p₂ ∈ (Finset.Icc L₂ U₂).filter Nat.Prime,
                  ∑ p₃ ∈ (Finset.Icc L₃ U₃).filter Nat.Prime, apWeightC a (q₁ * q₂) (p₁ * p₂ * p₃)) -
              (∑ m₁ ∈ (Finset.Icc L₁ U₁).filter (IsRoughGt (z1Param x ε)),
                ∑ m₂ ∈ (Finset.Icc L₂ U₂).filter (IsRoughGt (z1Param x ε)),
                  ∑ m₃ ∈ (Finset.Icc L₃ U₃).filter (IsRoughGt (z1Param x ε)), apWeightC a (q₁ * q₂) (m₁ * m₂ * m₃))‖ ≤
          C * x / (Real.log x) ^ A := by
  let ε₁ : ℝ := internalEps ε
  obtain ⟨hε1Pos, hε1Le, _⟩ := internalEps_props hε
  obtain ⟨C4, hC4Pos, hJ4⟩ := threePrimes_rem_J4_le ha hε hA hc1 hc12
  obtain ⟨C5, hC5Pos, hJ5⟩ := threePrimes_rem_J5_le ha hε hA hc1 hc12
  obtain ⟨C6, hC6Pos, hJ6⟩ := threePrimes_rem_J6_le ha hε hA hc1 hc12
  have hEv : ∀ᶠ x : ℝ in atTop, (2 : ℝ) < x ^ (14 * ε₁) :=
    (tendsto_rpow_atTop (show 0 < 14 * ε₁ by positivity)).eventually_gt_atTop (2 : ℝ)
  obtain ⟨x_ev, hxEv⟩ := eventually_atTop.mp hEv
  refine ⟨3 * C4 + 3 * C5 + C6, by positivity, max 16 x_ev, le_max_left _ _, ?_⟩
  intro x Q₁ Q₂ P₁ P₂ P₃ L₁ U₁ L₂ U₂ L₃ U₃ hx0 hReg hQlo hP1lo hP1hi hP2lo hP2hi hP3lo hP3hi hProdLo hProdHi
    hL1 hU1 hL2 hU2 hL3 hU3
  have hx16 : 16 ≤ x := (le_max_left _ _).trans hx0
  have hxPos : 0 < x := by linarith only [hx16]
  have h2lt : (2 : ℝ) < x ^ (14 * ε₁) := hxEv x ((le_max_right _ _).trans hx0)
  let z₁ : ℝ := z1Param x ε
  have hZ1ge1 : 1 ≤ z₁ := Real.one_le_rpow (by linarith only [hx16]) (by positivity)
  have hP1z : z₁ ≤ P₁ := hP1lo
  have hP2z : z₁ ≤ P₂ := hP2lo
  have hP3z : z₁ ≤ P₃ := hP3lo
  have hP1ge1 : 1 ≤ P₁ := hZ1ge1.trans hP1z
  have hP2ge1 : 1 ≤ P₂ := hZ1ge1.trans hP2z
  have hP3ge1 : 1 ≤ P₃ := hZ1ge1.trans hP3z
  have hUbound : ∀ {P : ℝ} {U : ℕ}, 0 ≤ P → P ≤ x ^ ((3 : ℝ) / 7 + (4 : ℝ) / 5 * ε₁) → U ≤ ⌊2 * P⌋₊ →
      (U : ℝ) < z₁ ^ 3 ∧ (U : ℝ) ≤ 8 * x := fun {P} {U} hPnn hPhi hUle => by
    have hU2P : (U : ℝ) ≤ 2 * P := (Nat.cast_le.mpr hUle).trans (Nat.floor_le (by linarith only [hPnn]))
    have h2P : 2 * P < z₁ ^ 3 := by
      calc 2 * P ≤ 2 * x ^ ((3 : ℝ) / 7 + (4 : ℝ) / 5 * ε₁) := by linarith only [hPhi]
        _ < x ^ (14 * ε₁) * x ^ ((3 : ℝ) / 7 + (4 : ℝ) / 5 * ε₁) := mul_lt_mul_of_pos_right h2lt (by positivity)
        _ = x ^ ((3 : ℝ) / 7 + (74 : ℝ) / 5 * ε₁) := by rw [← Real.rpow_add hxPos]; congr 1; ring
        _ ≤ x ^ ((3 : ℝ) / 7 + 15 * ε₁) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Pos])
        _ = z₁ ^ 3 := by dsimp [z₁, z1Param]; rw [← Real.rpow_natCast, ← Real.rpow_mul hxPos.le]; congr 1; push_cast; ring
    have hU8x : (U : ℝ) ≤ 8 * x := by
      have hPx : P ≤ x := hPhi.trans ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Le])).trans_eq (Real.rpow_one x))
      linarith only [hU2P, hPx, hxPos]
    exact ⟨hU2P.trans_lt h2P, hU8x⟩
  have hzL : ∀ {P : ℝ} {L : ℕ}, z₁ ≤ P → ⌊P⌋₊ < L → z₁ < (L : ℝ) := fun {P} {L} hPz hL => by
    have : (⌊P⌋₊ : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast hL
    linarith [Nat.lt_floor_add_one P, hPz]
  obtain ⟨hU1z3, hU1x⟩ := hUbound (by linarith only [hP1ge1]) hP1hi hU1
  obtain ⟨hU2z3, hU2x⟩ := hUbound (by linarith only [hP2ge1]) hP2hi hU2
  obtain ⟨hU3z3, hU3x⟩ := hUbound (by linarith only [hP3ge1]) hP3hi hU3
  have hzL1 : z₁ < (L₁ : ℝ) := hzL hP1z hL1
  have hzL2 : z₁ < (L₂ : ℝ) := hzL hP2z hL2
  have hzL3 : z₁ < (L₃ : ℝ) := hzL hP3z hL3

  have hTri7 : ∀ q : ℕ,
      ‖(∑ p₁ ∈ (Finset.Icc L₁ U₁).filter Nat.Prime,
          ∑ p₂ ∈ (Finset.Icc L₂ U₂).filter Nat.Prime,
            ∑ p₃ ∈ (Finset.Icc L₃ U₃).filter Nat.Prime, apWeightC a q (p₁ * p₂ * p₃)) -
        (∑ m₁ ∈ (Finset.Icc L₁ U₁).filter (IsRoughGt z₁),
          ∑ m₂ ∈ (Finset.Icc L₂ U₂).filter (IsRoughGt z₁),
            ∑ m₃ ∈ (Finset.Icc L₃ U₃).filter (IsRoughGt z₁), apWeightC a q (m₁ * m₂ * m₃))‖ ≤
      ‖∑ p₁ ∈ (Finset.Icc L₁ U₁).filter Nat.Prime, ∑ p₂ ∈ (Finset.Icc L₂ U₂).filter Nat.Prime,
          semiPrimeSum z₁ L₃ U₃ (fun m₃ => apWeightC a q (p₁ * p₂ * m₃))‖ +
      ‖∑ p₁ ∈ (Finset.Icc L₁ U₁).filter Nat.Prime, ∑ p₃ ∈ (Finset.Icc L₃ U₃).filter Nat.Prime,
          semiPrimeSum z₁ L₂ U₂ (fun m₂ => apWeightC a q (p₁ * p₃ * m₂))‖ +
      ‖∑ p₂ ∈ (Finset.Icc L₂ U₂).filter Nat.Prime, ∑ p₃ ∈ (Finset.Icc L₃ U₃).filter Nat.Prime,
          semiPrimeSum z₁ L₁ U₁ (fun m₁ => apWeightC a q (p₂ * p₃ * m₁))‖ +
      ‖∑ p₁ ∈ (Finset.Icc L₁ U₁).filter Nat.Prime,
          semiPrimeSum z₁ L₂ U₂ (fun m₂ => semiPrimeSum z₁ L₃ U₃ (fun m₃ => apWeightC a q (p₁ * m₂ * m₃)))‖ +
      ‖∑ p₂ ∈ (Finset.Icc L₂ U₂).filter Nat.Prime,
          semiPrimeSum z₁ L₁ U₁ (fun m₁ => semiPrimeSum z₁ L₃ U₃ (fun m₃ => apWeightC a q (p₂ * m₁ * m₃)))‖ +
      ‖∑ p₃ ∈ (Finset.Icc L₃ U₃).filter Nat.Prime,
          semiPrimeSum z₁ L₁ U₁ (fun m₁ => semiPrimeSum z₁ L₂ U₂ (fun m₂ => apWeightC a q (p₃ * m₁ * m₂)))‖ +
      ‖semiPrimeSum z₁ L₁ U₁ (fun m₁ => semiPrimeSum z₁ L₂ U₂ (fun m₂ => semiPrimeSum z₁ L₃ U₃ (fun m₃ => apWeightC a q (m₁ * m₂ * m₃))))‖ := by
    intro q
    have hExp :
        (∑ m₁ ∈ (Finset.Icc L₁ U₁).filter (IsRoughGt z₁),
          ∑ m₂ ∈ (Finset.Icc L₂ U₂).filter (IsRoughGt z₁),
            ∑ m₃ ∈ (Finset.Icc L₃ U₃).filter (IsRoughGt z₁), apWeightC a q (m₁ * m₂ * m₃)) =
        (∑ p₁ ∈ (Finset.Icc L₁ U₁).filter Nat.Prime, ∑ p₂ ∈ (Finset.Icc L₂ U₂).filter Nat.Prime,
            ∑ p₃ ∈ (Finset.Icc L₃ U₃).filter Nat.Prime, apWeightC a q (p₁ * p₂ * p₃)) +
        ((∑ p₁ ∈ (Finset.Icc L₁ U₁).filter Nat.Prime, ∑ p₂ ∈ (Finset.Icc L₂ U₂).filter Nat.Prime,
            semiPrimeSum z₁ L₃ U₃ (fun m₃ => apWeightC a q (p₁ * p₂ * m₃))) +
         (∑ p₁ ∈ (Finset.Icc L₁ U₁).filter Nat.Prime, ∑ p₃ ∈ (Finset.Icc L₃ U₃).filter Nat.Prime,
            semiPrimeSum z₁ L₂ U₂ (fun m₂ => apWeightC a q (p₁ * p₃ * m₂))) +
         (∑ p₂ ∈ (Finset.Icc L₂ U₂).filter Nat.Prime, ∑ p₃ ∈ (Finset.Icc L₃ U₃).filter Nat.Prime,
            semiPrimeSum z₁ L₁ U₁ (fun m₁ => apWeightC a q (p₂ * p₃ * m₁))) +
         (∑ p₁ ∈ (Finset.Icc L₁ U₁).filter Nat.Prime,
            semiPrimeSum z₁ L₂ U₂ (fun m₂ => semiPrimeSum z₁ L₃ U₃ (fun m₃ => apWeightC a q (p₁ * m₂ * m₃)))) +
         (∑ p₂ ∈ (Finset.Icc L₂ U₂).filter Nat.Prime,
            semiPrimeSum z₁ L₁ U₁ (fun m₁ => semiPrimeSum z₁ L₃ U₃ (fun m₃ => apWeightC a q (p₂ * m₁ * m₃)))) +
         (∑ p₃ ∈ (Finset.Icc L₃ U₃).filter Nat.Prime,
            semiPrimeSum z₁ L₁ U₁ (fun m₁ => semiPrimeSum z₁ L₂ U₂ (fun m₂ => apWeightC a q (p₃ * m₁ * m₂)))) +
         semiPrimeSum z₁ L₁ U₁ (fun m₁ => semiPrimeSum z₁ L₂ U₂ (fun m₂ => semiPrimeSum z₁ L₃ U₃ (fun m₃ => apWeightC a q (m₁ * m₂ * m₃))))) := by
      have hS2 : ∀ m₁ : ℕ,
          (∑ m₂ ∈ (Finset.Icc L₂ U₂).filter (IsRoughGt z₁), ∑ m₃ ∈ (Finset.Icc L₃ U₃).filter (IsRoughGt z₁), apWeightC a q (m₁ * m₂ * m₃)) =
          (∑ p₂ ∈ (Finset.Icc L₂ U₂).filter Nat.Prime, ∑ p₃ ∈ (Finset.Icc L₃ U₃).filter Nat.Prime, apWeightC a q (m₁ * p₂ * p₃)) +
          (∑ p₂ ∈ (Finset.Icc L₂ U₂).filter Nat.Prime, semiPrimeSum z₁ L₃ U₃ (fun m₃ => apWeightC a q (m₁ * p₂ * m₃))) +
          semiPrimeSum z₁ L₂ U₂ (fun m₂ => ∑ p₃ ∈ (Finset.Icc L₃ U₃).filter Nat.Prime, apWeightC a q (m₁ * m₂ * p₃)) +
          semiPrimeSum z₁ L₂ U₂ (fun m₂ => semiPrimeSum z₁ L₃ U₃ (fun m₃ => apWeightC a q (m₁ * m₂ * m₃))) := fun m₁ => by
        rw [sum_Icc_isRoughGt_eq_prime_add_semiPrimeSum hZ1ge1 hzL2 hU2z3]
        simp_rw [sum_Icc_isRoughGt_eq_prime_add_semiPrimeSum hZ1ge1 hzL3 hU3z3]
        have hSemiAdd : ∀ (f g : ℕ → ℂ), semiPrimeSum z₁ L₂ U₂ (fun m => f m + g m) = semiPrimeSum z₁ L₂ U₂ f + semiPrimeSum z₁ L₂ U₂ g :=
          fun f g => by
            dsimp [semiPrimeSum]; simp_rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
            split_ifs <;> ring
        rw [Finset.sum_add_distrib, hSemiAdd]; ring
      have hSemiAdd1 : ∀ (f g : ℕ → ℂ), semiPrimeSum z₁ L₁ U₁ (fun m => f m + g m) = semiPrimeSum z₁ L₁ U₁ f + semiPrimeSum z₁ L₁ U₁ g :=
        fun f g => by
          dsimp [semiPrimeSum]; simp_rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
          split_ifs <;> ring
      have hSemiSwapSum : ∀ {L U : ℕ} (S : Finset ℕ) (F : ℕ → ℕ → ℂ),
          semiPrimeSum z₁ L U (fun m => ∑ p ∈ S, F m p) = ∑ p ∈ S, semiPrimeSum z₁ L U (fun m => F m p) := fun {L U} S F => by
        dsimp [semiPrimeSum]
        calc _ = ∑ p₁ ∈ (Finset.Icc 1 U).filter (fun p : ℕ => p.Prime ∧ z₁ < (p : ℝ)),
                  ∑ p₂ ∈ (Finset.Icc p₁ U).filter Nat.Prime, ∑ p ∈ S, if p₁ * p₂ ∈ Finset.Icc L U then F (p₁ * p₂) p else 0 := by
              refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
              split_ifs <;> simp
          _ = _ := by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
              rw [Finset.sum_comm]
      rw [sum_Icc_isRoughGt_eq_prime_add_semiPrimeSum hZ1ge1 hzL1 hU1z3]
      simp_rw [hS2, Finset.sum_add_distrib, hSemiAdd1]

      have hM2 : (∑ p₁ ∈ (Finset.Icc L₁ U₁).filter Nat.Prime,
            semiPrimeSum z₁ L₂ U₂ (fun m₂ => ∑ p₃ ∈ (Finset.Icc L₃ U₃).filter Nat.Prime, apWeightC a q (p₁ * m₂ * p₃))) =
          ∑ p₁ ∈ (Finset.Icc L₁ U₁).filter Nat.Prime, ∑ p₃ ∈ (Finset.Icc L₃ U₃).filter Nat.Prime,
            semiPrimeSum z₁ L₂ U₂ (fun m₂ => apWeightC a q (p₁ * p₃ * m₂)) := by
        refine Finset.sum_congr rfl fun p₁ _ => ?_
        rw [hSemiSwapSum]
        refine Finset.sum_congr rfl fun p₃ _ => ?_
        dsimp [semiPrimeSum]
        refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
        split_ifs
        · rw [show p₁ * (r₁ * r₂) * p₃ = p₁ * p₃ * (r₁ * r₂) by ring]
        · rfl
      have hM3 : semiPrimeSum z₁ L₁ U₁ (fun m₁ => ∑ p₂ ∈ (Finset.Icc L₂ U₂).filter Nat.Prime,
            ∑ p₃ ∈ (Finset.Icc L₃ U₃).filter Nat.Prime, apWeightC a q (m₁ * p₂ * p₃)) =
          ∑ p₂ ∈ (Finset.Icc L₂ U₂).filter Nat.Prime, ∑ p₃ ∈ (Finset.Icc L₃ U₃).filter Nat.Prime,
            semiPrimeSum z₁ L₁ U₁ (fun m₁ => apWeightC a q (p₂ * p₃ * m₁)) := by
        rw [hSemiSwapSum]; refine Finset.sum_congr rfl fun p₂ _ => ?_
        rw [hSemiSwapSum]; refine Finset.sum_congr rfl fun p₃ _ => ?_
        dsimp [semiPrimeSum]
        refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
        split_ifs
        · rw [show (r₁ * r₂) * p₂ * p₃ = p₂ * p₃ * (r₁ * r₂) by ring]
        · rfl
      have hM5 : semiPrimeSum z₁ L₁ U₁ (fun m₁ => ∑ p₂ ∈ (Finset.Icc L₂ U₂).filter Nat.Prime,
            semiPrimeSum z₁ L₃ U₃ (fun m₃ => apWeightC a q (m₁ * p₂ * m₃))) =
          ∑ p₂ ∈ (Finset.Icc L₂ U₂).filter Nat.Prime,
            semiPrimeSum z₁ L₁ U₁ (fun m₁ => semiPrimeSum z₁ L₃ U₃ (fun m₃ => apWeightC a q (p₂ * m₁ * m₃))) := by
        rw [hSemiSwapSum]; refine Finset.sum_congr rfl fun p₂ _ => ?_
        dsimp [semiPrimeSum]
        refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
        split_ifs
        · refine Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun s₂ _ => ?_
          split_ifs
          · rw [show (r₁ * r₂) * p₂ * (s₁ * s₂) = p₂ * (r₁ * r₂) * (s₁ * s₂) by ring]
          · rfl
        · rfl
      have hM6 : semiPrimeSum z₁ L₁ U₁ (fun m₁ => semiPrimeSum z₁ L₂ U₂ (fun m₂ =>
            ∑ p₃ ∈ (Finset.Icc L₃ U₃).filter Nat.Prime, apWeightC a q (m₁ * m₂ * p₃))) =
          ∑ p₃ ∈ (Finset.Icc L₃ U₃).filter Nat.Prime,
            semiPrimeSum z₁ L₁ U₁ (fun m₁ => semiPrimeSum z₁ L₂ U₂ (fun m₂ => apWeightC a q (p₃ * m₁ * m₂))) := by
        have h1 : ∀ m₁ : ℕ, semiPrimeSum z₁ L₂ U₂ (fun m₂ => ∑ p₃ ∈ (Finset.Icc L₃ U₃).filter Nat.Prime, apWeightC a q (m₁ * m₂ * p₃)) =
            ∑ p₃ ∈ (Finset.Icc L₃ U₃).filter Nat.Prime, semiPrimeSum z₁ L₂ U₂ (fun m₂ => apWeightC a q (p₃ * m₁ * m₂)) := fun m₁ => by
          rw [hSemiSwapSum]; refine Finset.sum_congr rfl fun p₃ _ => ?_
          dsimp [semiPrimeSum]
          refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
          split_ifs
          · rw [show m₁ * (r₁ * r₂) * p₃ = p₃ * m₁ * (r₁ * r₂) by ring]
          · rfl
        simp_rw [h1]; exact hSemiSwapSum _ _
      rw [hM2, hM3, hM5, hM6]; ring
    rw [hExp, sub_add_cancel_left, norm_neg]
    exact ((((((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
      (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl)).trans
      (add_le_add (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl) le_rfl)).trans
      (add_le_add (add_le_add (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl) le_rfl) le_rfl)).trans
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl))
  have hSum := Finset.sum_le_sum (s := (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs)) fun q₁ _ =>
    Finset.sum_le_sum (s := (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs)) fun q₂ _ => hTri7 (q₁ * q₂)
  simp only [Finset.sum_add_distrib] at hSum
  have hB1 := hJ4 x Q₁ Q₂ P₁ P₂ P₃ L₁ U₁ L₂ U₂ L₃ U₃ hx16 hReg hQlo hP1z hP2z hP3z hProdLo hProdHi hU3x hL1 hU1 hL2 hU2 hL3 hU3
  have hB2 := hJ4 x Q₁ Q₂ P₁ P₃ P₂ L₁ U₁ L₃ U₃ L₂ U₂ hx16 hReg hQlo hP1z hP3z hP2z
    (by linarith only [hProdLo, show P₁ * P₃ * P₂ = P₁ * P₂ * P₃ by ring])
    (by linarith only [hProdHi, show P₁ * P₃ * P₂ = P₁ * P₂ * P₃ by ring]) hU2x hL1 hU1 hL3 hU3 hL2 hU2
  have hB3 := hJ4 x Q₁ Q₂ P₂ P₃ P₁ L₂ U₂ L₃ U₃ L₁ U₁ hx16 hReg hQlo hP2z hP3z hP1z
    (by linarith only [hProdLo, show P₂ * P₃ * P₁ = P₁ * P₂ * P₃ by ring])
    (by linarith only [hProdHi, show P₂ * P₃ * P₁ = P₁ * P₂ * P₃ by ring]) hU1x hL2 hU2 hL3 hU3 hL1 hU1
  have hB4 := hJ5 x Q₁ Q₂ P₁ P₂ P₃ L₁ U₁ L₂ U₂ L₃ U₃ hx16 hReg hQlo hP1z hP2z hP3z hProdLo hProdHi hU2x hU3x hL1 hU1 hL2 hU2 hL3 hU3
  have hB5 := hJ5 x Q₁ Q₂ P₂ P₁ P₃ L₂ U₂ L₁ U₁ L₃ U₃ hx16 hReg hQlo hP2z hP1z hP3z
    (by linarith only [hProdLo, show P₂ * P₁ * P₃ = P₁ * P₂ * P₃ by ring])
    (by linarith only [hProdHi, show P₂ * P₁ * P₃ = P₁ * P₂ * P₃ by ring]) hU1x hU3x hL2 hU2 hL1 hU1 hL3 hU3
  have hB6 := hJ5 x Q₁ Q₂ P₃ P₁ P₂ L₃ U₃ L₁ U₁ L₂ U₂ hx16 hReg hQlo hP3z hP1z hP2z
    (by linarith only [hProdLo, show P₃ * P₁ * P₂ = P₁ * P₂ * P₃ by ring])
    (by linarith only [hProdHi, show P₃ * P₁ * P₂ = P₁ * P₂ * P₃ by ring]) hU1x hU2x hL3 hU3 hL1 hU1 hL2 hU2
  have hB7 := hJ6 x Q₁ Q₂ P₁ P₂ P₃ L₁ U₁ L₂ U₂ L₃ U₃ hx16 hReg hQlo hP1z hP2z hP3z hProdLo hProdHi hU1x hU2x hU3x hL1 hU1 hL2 hU2 hL3 hU3
  linarith only [hSum, hB1, hB2, hB3, hB4, hB5, hB6, hB7,
    show C4 * x / (Real.log x) ^ A + C4 * x / (Real.log x) ^ A + C4 * x / (Real.log x) ^ A +
         C5 * x / (Real.log x) ^ A + C5 * x / (Real.log x) ^ A + C5 * x / (Real.log x) ^ A +
         C6 * x / (Real.log x) ^ A = (3 * C4 + 3 * C5 + C6) * x / (Real.log x) ^ A by ring]

end
end MaynardReduction.ThreePrimes
