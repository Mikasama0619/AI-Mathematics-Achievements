import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.BoxSeparation

/- Adapted from DecompositionPart1 by Meredith2328,
Goldbach 10ed3398bc0117481174ea2782e043bb1e15d31a, Apache-2.0.
The exact signed ten-term identity and the finite dyadic cutoffs
are isolated from the analytic estimates. The rough thresholds use the
same endpoint conventions as RoughWindows. -/

namespace MaynardReduction.Deco
open Finset Filter Topology TripleBoxes TripleDispersion TypePrep RoughWindows
open scoped BigOperators Classical
noncomputable section

def sieveSGe (L U d Z : ℕ) (w : ℕ → ℂ) : ℂ :=
  ∑ m ∈ (Finset.Icc 1 U).filter (fun m => d * m ∈ Finset.Icc L U ∧ RoughWindows.IsRoughGe (Z : ℝ) m), w (d * m)

lemma isRoughGe_floor_succ_iff_isRoughGt {z : ℝ} (hz : 0 ≤ z) (m : ℕ) :
    RoughWindows.IsRoughGe (((⌊z⌋₊ + 1 : ℕ) : ℝ)) m ↔ IsRoughGt z m := by
  constructor
  · intro h p hp hpm
    have h1 : ⌊z⌋₊ + 1 ≤ p := by exact_mod_cast h p hp hpm
    exact (Nat.lt_floor_add_one z).trans_le (by exact_mod_cast h1)
  · intro h p hp hpm
    have h1 : ⌊z⌋₊ < p := (Nat.floor_lt hz).mpr (h p hp hpm)
    exact_mod_cast h1

set_option maxHeartbeats 1800000 in
private lemma sieveSGe_buchstab {L U d Z_lo Z_hi : ℕ}
    (_hZlo : 2 ≤ Z_lo) (hZle : Z_lo ≤ Z_hi) (hd : 1 ≤ d) (w : ℕ → ℂ) :
    sieveSGe L U d Z_hi w =
      sieveSGe L U d Z_lo w -
      ∑ p ∈ (Finset.Ico Z_lo Z_hi).filter Nat.Prime, sieveSGe L U (d * p) p w := by
  rw [eq_sub_iff_add_eq]
  dsimp [sieveSGe]
  let S_lo := (Finset.Icc 1 U).filter (fun m => d * m ∈ Finset.Icc L U ∧ RoughWindows.IsRoughGe (Z_lo : ℝ) m)
  let S_hi := (Finset.Icc 1 U).filter (fun m => d * m ∈ Finset.Icc L U ∧ RoughWindows.IsRoughGe (Z_hi : ℝ) m)
  let S_diff := S_lo.filter (fun m => ¬ RoughWindows.IsRoughGe (Z_hi : ℝ) m)
  have hPart : (∑ m ∈ S_hi, w (d * m)) + (∑ m ∈ S_diff, w (d * m)) = ∑ m ∈ S_lo, w (d * m) := by
    rw [← Finset.sum_filter_add_sum_filter_not S_lo (fun m => RoughWindows.IsRoughGe (Z_hi : ℝ) m)]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext m; simp only [S_lo, S_hi, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h2, fun q hq hqm => (Nat.cast_le.mpr hZle).trans (h3 q hq hqm)⟩, h3⟩
    · rintro ⟨⟨h1, h2, _⟩, h3⟩; exact ⟨h1, h2, h3⟩
  rw [← hPart]; congr 1
  let P_set := (Finset.Ico Z_lo Z_hi).filter Nat.Prime
  let M_set : ℕ → Finset ℕ := fun p =>
    (Finset.Icc 1 U).filter (fun m' => (d * p) * m' ∈ Finset.Icc L U ∧ RoughWindows.IsRoughGe (p : ℝ) m')
  have hSig : (∑ p ∈ P_set, ∑ m' ∈ M_set p, w ((d * p) * m')) =
      ∑ t ∈ P_set.sigma M_set, w (d * (t.1 * t.2)) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun m' _ => by rw [mul_assoc]
  rw [hSig]
  symm
  refine Finset.sum_nbij (fun m => (⟨m.minFac, m / m.minFac⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
  · intro m hm
    obtain ⟨hmLo, hNotHi⟩ := Finset.mem_filter.mp hm
    obtain ⟨hmU, hdmLU, hmRlo⟩ := Finset.mem_filter.mp hmLo
    have hNotAll : ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ q < Z_hi := by
      by_contra hAll; push Not at hAll
      exact hNotHi fun q hq hqm => by exact_mod_cast hAll q hq hqm
    obtain ⟨q, hqPr, hqm, hqLt⟩ := hNotAll
    have hmNe1 : m ≠ 1 := fun h1 => hqPr.ne_one (Nat.eq_one_of_dvd_one (h1 ▸ hqm))
    have hmfPr : m.minFac.Prime := Nat.minFac_prime hmNe1
    have hmfDvd : m.minFac ∣ m := Nat.minFac_dvd m
    have hmfGe : Z_lo ≤ m.minFac := by exact_mod_cast hmRlo m.minFac hmfPr hmfDvd
    have hmfLt : m.minFac < Z_hi := (Nat.minFac_le_of_dvd hqPr.two_le hqm).trans_lt hqLt
    have hmEq : m.minFac * (m / m.minFac) = m := Nat.mul_div_cancel' hmfDvd
    have hdiv1 : 1 ≤ m / m.minFac :=
      Nat.div_pos (Nat.minFac_le (Finset.mem_Icc.mp hmU).1) hmfPr.pos
    have hdivU : m / m.minFac ≤ U := (Nat.div_le_self m m.minFac).trans (Finset.mem_Icc.mp hmU).2
    refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hmfGe, hmfLt⟩, hmfPr⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hdiv1, hdivU⟩, ?_, ?_⟩⟩
    · rwa [mul_assoc, hmEq]
    · intro r hr hrm'
      have hrm : r ∣ m := hrm'.trans ⟨m.minFac, by rw [mul_comm, hmEq]⟩
      exact_mod_cast Nat.minFac_le_of_dvd hr.two_le hrm
  · intro m₁ _ m₂ _ heq
    have h1 : m₁.minFac * (m₁ / m₁.minFac) = m₁ := Nat.mul_div_cancel' (Nat.minFac_dvd m₁)
    have h2 : m₂.minFac * (m₂ / m₂.minFac) = m₂ := Nat.mul_div_cancel' (Nat.minFac_dvd m₂)
    have hEq1 : m₁.minFac = m₂.minFac := congrArg Sigma.fst heq
    have hEq2 : m₁ / m₁.minFac = m₂ / m₂.minFac := by have := congrArg Sigma.snd heq; simpa using this
    rw [← h1, ← h2, hEq2, hEq1]
  · intro ⟨p, m'⟩ ht
    obtain ⟨hpM, hm'M⟩ := Finset.mem_sigma.mp ht
    obtain ⟨hpIco, hpPr⟩ := Finset.mem_filter.mp hpM
    obtain ⟨hm'U, hdpm'LU, hm'R⟩ := Finset.mem_filter.mp hm'M
    have hpm'U : p * m' ≤ U := (Nat.le_mul_of_pos_left (p * m') hd).trans (by rw [← mul_assoc]; exact (Finset.mem_Icc.mp hdpm'LU).2)
    have hpm'1 : 1 ≤ p * m' := Nat.mul_pos hpPr.pos (Finset.mem_Icc.mp hm'U).1
    have hmf : (p * m').minFac = p := by
      have hne1 : p * m' ≠ 1 := by
        have := hpPr.two_le; have := (Finset.mem_Icc.mp hm'U).1; nlinarith
      have hmfPr : (p * m').minFac.Prime := Nat.minFac_prime hne1
      have hle : (p * m').minFac ≤ p := Nat.minFac_le_of_dvd hpPr.two_le (dvd_mul_right p m')
      rcases hmfPr.dvd_mul.mp (Nat.minFac_dvd (p * m')) with h | h
      · exact (Nat.prime_dvd_prime_iff_eq hmfPr hpPr).mp h
      · have hge : p ≤ (p * m').minFac := by exact_mod_cast hm'R _ hmfPr h
        omega
    refine ⟨p * m', Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpm'1, hpm'U⟩,
      by rwa [← mul_assoc], fun q hq hqpm' => ?_⟩, ?_⟩, ?_⟩
    · rcases hq.dvd_mul.mp hqpm' with h | h
      · rw [(Nat.prime_dvd_prime_iff_eq hq hpPr).mp h]; exact_mod_cast (Finset.mem_Ico.mp hpIco).1
      · exact (Nat.cast_le.mpr (Finset.mem_Ico.mp hpIco).1).trans (hm'R q hq h)
    · intro hHi
      have hpGe : Z_hi ≤ p := by exact_mod_cast hHi p hpPr (dvd_mul_right p m')
      have hpLt : p < Z_hi := (Finset.mem_Ico.mp hpIco).2
      omega
    · ext
      · exact hmf
      · simp [hmf, Nat.mul_div_cancel_left _ hpPr.pos]
  · intro m _
    simp only [Nat.mul_div_cancel' (Nat.minFac_dvd m)]

set_option maxHeartbeats 1800000 in
private lemma sieveSGe_top_eq_primes {x : ℝ} {L U : ℕ} (hx20 : 20 ≤ x)
    (hL : ⌊x / 2⌋₊ ≤ L) (hU : U ≤ ⌊x⌋₊) (w : ℕ → ℂ) :
    sieveSGe L U 1 (⌊2 * Real.sqrt x⌋₊ + 1) w =
      ∑ p ∈ (Finset.Icc L U).filter Nat.Prime, w p := by
  dsimp [sieveSGe]
  have hxPos : 0 < x := by linarith only [hx20]
  have hLgtTop : ⌊2 * Real.sqrt x⌋₊ + 1 ≤ L := by
    have h1 : 2 * Real.sqrt x + 1 ≤ x / 2 := by
      have hsq : Real.sqrt x ≤ x / 4 - 1 / 2 := by
        have hnn : 0 ≤ x / 4 - 1 / 2 := by linarith only [hx20]
        rw [Real.sqrt_le_left hnn]
        nlinarith only [hx20]
      linarith only [hsq]
    have h2 : (⌊2 * Real.sqrt x⌋₊ : ℝ) + 1 ≤ x / 2 := by
      have := Nat.floor_le (by positivity : 0 ≤ 2 * Real.sqrt x)
      linarith only [this, h1]
    have h3 : (⌊2 * Real.sqrt x⌋₊ + 1 : ℕ) ≤ ⌊x / 2⌋₊ := by
      refine Nat.le_floor ?_; push_cast; linarith only [h2]
    exact h3.trans hL
  have hL2 : 2 ≤ L := by
    have : 2 ≤ ⌊x / 2⌋₊ := Nat.le_floor (by linarith only [hx20])
    omega
  have hSqGtU : (U : ℝ) < (((⌊2 * Real.sqrt x⌋₊ + 1 : ℕ) : ℝ)) ^ 2 := by
    have hUleX : (U : ℝ) ≤ x := (Nat.cast_le.mpr hU).trans (Nat.floor_le hxPos.le)
    have hgt : 2 * Real.sqrt x < ((⌊2 * Real.sqrt x⌋₊ + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one _
    have hsq : (2 * Real.sqrt x) ^ 2 < (((⌊2 * Real.sqrt x⌋₊ + 1 : ℕ) : ℝ)) ^ 2 :=
      pow_lt_pow_left₀ hgt (by positivity) (by norm_num)
    have h4x : (2 * Real.sqrt x) ^ 2 = 4 * x := by rw [mul_pow, Real.sq_sqrt hxPos.le]; ring
    linarith only [hUleX, hsq, h4x, hxPos]
  refine Finset.sum_congr ?_ fun m _ => by rw [one_mul]
  ext m; simp only [Finset.mem_filter, Finset.mem_Icc, one_mul]
  constructor
  · rintro ⟨_, ⟨hmL, hmU⟩, hmR⟩
    refine ⟨⟨hmL, hmU⟩, ?_⟩
    by_contra hNotPr
    have hmNe1 : m ≠ 1 := by omega
    have hmfPr : m.minFac.Prime := Nat.minFac_prime hmNe1
    have hmfSq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hNotPr
    have hmfGe : ((⌊2 * Real.sqrt x⌋₊ + 1 : ℕ) : ℝ) ≤ (m.minFac : ℝ) := hmR _ hmfPr (Nat.minFac_dvd m)
    have hSqLe : (((⌊2 * Real.sqrt x⌋₊ + 1 : ℕ) : ℝ)) ^ 2 ≤ (U : ℝ) := by
      have h1 : (((⌊2 * Real.sqrt x⌋₊ + 1 : ℕ) : ℝ)) ^ 2 ≤ (m.minFac : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hmfGe 2
      have h2 : (m.minFac : ℝ) ^ 2 ≤ (m : ℝ) := by exact_mod_cast hmfSq
      exact (h1.trans h2).trans (Nat.cast_le.mpr hmU)
    linarith only [hSqGtU, hSqLe]
  · rintro ⟨⟨hmL, hmU⟩, hmPr⟩
    refine ⟨⟨by omega, hmU⟩, ⟨hmL, hmU⟩, fun q hq hqm => ?_⟩
    rw [(Nat.prime_dvd_prime_iff_eq hq hmPr).mp hqm]
    exact_mod_cast hLgtTop.trans hmL

private lemma sieveSGe_shrink_cutoff {x : ℝ} {L U p : ℕ} (hxPos : 0 < x)
    (hp1 : 1 ≤ p) (hp2LtL : p ^ 2 < L) (hUleX : (U : ℝ) ≤ x) (w : ℕ → ℂ) :
    sieveSGe L U p p w = sieveSGe L U p (min p (⌊Real.sqrt (x / (p : ℝ))⌋₊ + 1)) w := by
  dsimp [sieveSGe]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext m; simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨hmU, hpmLU, hmR⟩
    exact ⟨hmU, hpmLU, fun q hq hqm => (Nat.cast_le.mpr (min_le_left _ _)).trans (hmR q hq hqm)⟩
  · rintro ⟨hmU, hpmLU, hmR⟩
    refine ⟨hmU, hpmLU, ?_⟩
    by_cases hMin : p ≤ ⌊Real.sqrt (x / (p : ℝ))⌋₊ + 1
    · rwa [min_eq_left hMin] at hmR
    · rw [min_eq_right (le_of_not_ge hMin)] at hmR
      have hmGtP : p < m := by
        have h1 : p * p < p * m := by nlinarith only [hp2LtL, hpmLU.1]
        exact Nat.lt_of_mul_lt_mul_left h1
      have hmPr : m.Prime := by
        by_contra hNotPr
        have hmNe1 : m ≠ 1 := by omega
        have hmfPr : m.minFac.Prime := Nat.minFac_prime hmNe1
        have hmfSq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hNotPr
        have hmfGe : ((⌊Real.sqrt (x / (p : ℝ))⌋₊ + 1 : ℕ) : ℝ) ≤ (m.minFac : ℝ) := hmR _ hmfPr (Nat.minFac_dvd m)
        have hGtSqrt : Real.sqrt (x / (p : ℝ)) < (m.minFac : ℝ) :=
          (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hmfGe)
        have hSqGt : x / (p : ℝ) < (m.minFac : ℝ) ^ 2 := by
          have := pow_lt_pow_left₀ hGtSqrt (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
          rwa [Real.sq_sqrt (div_nonneg hxPos.le (Nat.cast_nonneg p))] at this
        have hmLeXP : (m : ℝ) ≤ x / (p : ℝ) := by
          have hpPos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp1
          rw [le_div_iff₀ hpPos]
          have h1 : ((p * m : ℕ) : ℝ) ≤ (U : ℝ) := by exact_mod_cast hpmLU.2
          push_cast at h1; linarith only [h1, hUleX, mul_comm (p : ℝ) (m : ℝ)]
        have hmfSqR : (m.minFac : ℝ) ^ 2 ≤ (m : ℝ) := by exact_mod_cast hmfSq
        linarith only [hSqGt, hmfSqR, hmLeXP]
      intro q hq hqm
      rw [(Nat.prime_dvd_prime_iff_eq hq hmPr).mp hqm]
      exact_mod_cast hmGtP.le

lemma h5Decomposition_sieveSGe_eq_one_prime {L U d Z : ℕ} (_hd : 1 ≤ d) (hZ : 2 ≤ Z)
    (hdLtL : d < L) (hUZ2 : U < d * Z ^ 2) (w : ℕ → ℂ) :
    sieveSGe L U d Z w =
      ∑ u ∈ (Finset.Icc Z U).filter Nat.Prime, if d * u ∈ Finset.Icc L U then w (d * u) else 0 := by
  dsimp [sieveSGe]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext m; simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hm1, hmU⟩, ⟨hdmL, hdmU⟩, hmR⟩
    have hmNe1 : m ≠ 1 := by intro h1; rw [h1, mul_one] at hdmL; omega
    have hmPr : m.Prime := by
      by_contra hNotPr
      have hmfPr : m.minFac.Prime := Nat.minFac_prime hmNe1
      have hmfSq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hNotPr
      have hmfGe : Z ≤ m.minFac := by exact_mod_cast hmR _ hmfPr (Nat.minFac_dvd m)
      have hZ2Le : Z ^ 2 ≤ m := (Nat.pow_le_pow_left hmfGe 2).trans hmfSq
      have := Nat.mul_le_mul_left d hZ2Le
      omega
    have hmGeZ : Z ≤ m := by exact_mod_cast hmR m hmPr dvd_rfl
    exact ⟨⟨⟨hmGeZ, hmU⟩, hmPr⟩, hdmL, hdmU⟩
  · rintro ⟨⟨⟨hmZ, hmU⟩, hmPr⟩, hdmL, hdmU⟩
    refine ⟨⟨by omega, hmU⟩, ⟨hdmL, hdmU⟩, fun q hq hqm => ?_⟩
    rw [(Nat.prime_dvd_prime_iff_eq hq hmPr).mp hqm]; exact_mod_cast hmZ

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
lemma h5Decomposition_sieveSGe_eq_one_or_two_primes {L U d Z : ℕ} (hd : 1 ≤ d) (hZ : 2 ≤ Z)
    (hdLtL : d < L) (hUZ3 : U < d * Z ^ 3) (w : ℕ → ℂ) :
    sieveSGe L U d Z w =
      (∑ u ∈ (Finset.Icc Z U).filter Nat.Prime, if d * u ∈ Finset.Icc L U then w (d * u) else 0) +
      (∑ u ∈ (Finset.Icc Z U).filter Nat.Prime, ∑ v ∈ (Finset.Icc u U).filter Nat.Prime,
        if d * (u * v) ∈ Finset.Icc L U then w (d * (u * v)) else 0) := by
  dsimp [sieveSGe]
  let S := (Finset.Icc 1 U).filter (fun m => d * m ∈ Finset.Icc L U ∧ RoughWindows.IsRoughGe (Z : ℝ) m)
  rw [← Finset.sum_filter_add_sum_filter_not S Nat.Prime]
  congr 1
  · rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext m; simp only [S, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨_, hmU⟩, ⟨hdmL, hdmU⟩, hmR⟩, hmPr⟩
      exact ⟨⟨⟨by exact_mod_cast hmR m hmPr dvd_rfl, hmU⟩, hmPr⟩, hdmL, hdmU⟩
    · rintro ⟨⟨⟨hmZ, hmU⟩, hmPr⟩, hdmL, hdmU⟩
      refine ⟨⟨⟨by omega, hmU⟩, ⟨hdmL, hdmU⟩, fun q hq hqm => ?_⟩, hmPr⟩
      rw [(Nat.prime_dvd_prime_iff_eq hq hmPr).mp hqm]; exact_mod_cast hmZ
  · let P₁ := (Finset.Icc Z U).filter Nat.Prime
    let P₂ : ℕ → Finset ℕ := fun u => (Finset.Icc u U).filter (fun v => v.Prime ∧ d * (u * v) ∈ Finset.Icc L U)
    have hRHS : (∑ u ∈ P₁, ∑ v ∈ (Finset.Icc u U).filter Nat.Prime,
          if d * (u * v) ∈ Finset.Icc L U then w (d * (u * v)) else 0) =
        ∑ t ∈ P₁.sigma P₂, w (d * (t.1 * t.2)) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ => rfl
      ext v; simp only [P₂, Finset.mem_filter]; tauto
    rw [hRHS]
    refine Finset.sum_nbij (fun m => (⟨m.minFac, m / m.minFac⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
    · intro m hm
      obtain ⟨hmS, hNotPr⟩ := Finset.mem_filter.mp hm
      obtain ⟨hmU, hdmLU, hmR⟩ := Finset.mem_filter.mp hmS
      have hmNe1 : m ≠ 1 := fun h1 => by rw [h1, mul_one] at hdmLU; have := (Finset.mem_Icc.mp hdmLU).1; omega
      have huPr : m.minFac.Prime := Nat.minFac_prime hmNe1
      have huDvd : m.minFac ∣ m := Nat.minFac_dvd m
      have hmEq : m.minFac * (m / m.minFac) = m := Nat.mul_div_cancel' huDvd
      have huGeZ : Z ≤ m.minFac := by exact_mod_cast hmR _ huPr huDvd
      have hvGe2 : 2 ≤ m / m.minFac := by
        by_contra hlt
        obtain ⟨r, hr⟩ : ∃ r, m / m.minFac = r := ⟨m / m.minFac, rfl⟩
        have : r = 0 ∨ r = 1 := by omega
        rcases this with h0 | h1
        · rw [hr, h0, mul_zero] at hmEq; have := (Finset.mem_Icc.mp hmU).1; omega
        · rw [hr, h1, mul_one] at hmEq; exact hNotPr (hmEq ▸ huPr)
      have hvGeU : m.minFac ≤ m / m.minFac := by
        have hmfPr : (m / m.minFac).minFac.Prime := Nat.minFac_prime (by omega)
        have hmfDvd : (m / m.minFac).minFac ∣ m := (Nat.minFac_dvd _).trans ⟨m.minFac, by rw [mul_comm, hmEq]⟩
        exact (Nat.minFac_le_of_dvd hmfPr.two_le hmfDvd).trans (Nat.minFac_le (by omega))
      have hvPr : (m / m.minFac).Prime := by
        by_contra hvNot
        have hmfPr : (m / m.minFac).minFac.Prime := Nat.minFac_prime (by omega)
        have hmfSq : (m / m.minFac).minFac ^ 2 ≤ m / m.minFac :=
          Nat.minFac_sq_le_self (by omega) hvNot
        have hmfGeZ : Z ≤ (m / m.minFac).minFac := by
          exact_mod_cast hmR _ hmfPr ((Nat.minFac_dvd _).trans ⟨m.minFac, by rw [mul_comm, hmEq]⟩)
        have hmGeZ3 : Z ^ 3 ≤ m := by
          calc Z ^ 3 = Z * Z ^ 2 := by ring
            _ ≤ m.minFac * (m / m.minFac).minFac ^ 2 := Nat.mul_le_mul huGeZ (Nat.pow_le_pow_left hmfGeZ 2)
            _ ≤ m.minFac * (m / m.minFac) := Nat.mul_le_mul_left _ hmfSq
            _ = m := hmEq
        have := (Nat.mul_le_mul_left d hmGeZ3).trans (Finset.mem_Icc.mp hdmLU).2
        omega
      refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨huGeZ, (Nat.minFac_le (Finset.mem_Icc.mp hmU).1).trans (Finset.mem_Icc.mp hmU).2⟩, huPr⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hvGeU, (Nat.div_le_self _ _).trans (Finset.mem_Icc.mp hmU).2⟩, hvPr, by rwa [hmEq]⟩⟩
    · intro m₁ _ m₂ _ heq
      have h1 := Nat.mul_div_cancel' (Nat.minFac_dvd m₁)
      have h2 := Nat.mul_div_cancel' (Nat.minFac_dvd m₂)
      have hEq1 : m₁.minFac = m₂.minFac := congrArg Sigma.fst heq
      have hEq2 : m₁ / m₁.minFac = m₂ / m₂.minFac := by have := congrArg Sigma.snd heq; simpa using this
      rw [← h1, ← h2, hEq2, hEq1]
    · intro ⟨u, v⟩ ht
      obtain ⟨huM, hvM⟩ := Finset.mem_sigma.mp ht
      obtain ⟨huI, huPr⟩ := Finset.mem_filter.mp huM
      obtain ⟨hvI, hvPr, hduvLU⟩ := Finset.mem_filter.mp hvM
      have huv : u ≤ v := (Finset.mem_Icc.mp hvI).1
      have huvU : u * v ≤ U := (Nat.le_mul_of_pos_left (u * v) hd).trans (Finset.mem_Icc.mp hduvLU).2
      have hmf : (u * v).minFac = u := by
        have hne1 : u * v ≠ 1 := by have := huPr.two_le; have := hvPr.two_le; nlinarith
        have hmfPr : (u * v).minFac.Prime := Nat.minFac_prime hne1
        rcases hmfPr.dvd_mul.mp (Nat.minFac_dvd (u * v)) with h | h
        · exact (Nat.prime_dvd_prime_iff_eq hmfPr huPr).mp h
        · have hEq := (Nat.prime_dvd_prime_iff_eq hmfPr hvPr).mp h
          have hle := Nat.minFac_le_of_dvd huPr.two_le (dvd_mul_right u v)
          exact hEq.trans (le_antisymm (hEq ▸ hle) huv)
      refine ⟨u * v, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos huPr.pos hvPr.pos, huvU⟩,
        hduvLU, fun q hq hquv => ?_⟩, Nat.not_prime_mul huPr.ne_one hvPr.ne_one⟩, ?_⟩
      · rcases hq.dvd_mul.mp hquv with h | h
        · rw [(Nat.prime_dvd_prime_iff_eq hq huPr).mp h]; exact_mod_cast (Finset.mem_Icc.mp huI).1
        · rw [(Nat.prime_dvd_prime_iff_eq hq hvPr).mp h]; exact_mod_cast (Finset.mem_Icc.mp huI).1.trans huv
      · ext
        · exact hmf
        · simp [hmf, Nat.mul_div_cancel_left _ huPr.pos]
    · intro m _
      simp only [Nat.mul_div_cancel' (Nat.minFac_dvd m)]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma h5Decomposition_sieveSGe_eq_one_two_or_three_primes {L U d Z : ℕ} (hd : 1 ≤ d) (hZ : 2 ≤ Z)
    (hdLtL : d < L) (hUZ4 : U < d * Z ^ 4) (w : ℕ → ℂ) :
    sieveSGe L U d Z w =
      (∑ u ∈ (Finset.Icc Z U).filter Nat.Prime, if d * u ∈ Finset.Icc L U then w (d * u) else 0) +
      (∑ u ∈ (Finset.Icc Z U).filter Nat.Prime, ∑ v ∈ (Finset.Icc u U).filter Nat.Prime,
        if d * (u * v) ∈ Finset.Icc L U then w (d * (u * v)) else 0) +
      (∑ u ∈ (Finset.Icc Z U).filter Nat.Prime, ∑ v ∈ (Finset.Icc u U).filter Nat.Prime,
        ∑ t ∈ (Finset.Icc v U).filter Nat.Prime,
          if d * (u * v * t) ∈ Finset.Icc L U then w (d * (u * v * t)) else 0) := by

  have h1 : sieveSGe L U d Z w =
      (∑ u ∈ (Finset.Icc Z U).filter Nat.Prime, if d * u ∈ Finset.Icc L U then w (d * u) else 0) +
      ∑ u ∈ (Finset.Icc Z U).filter Nat.Prime,
        sieveSGe L U (d * u) u (fun n => if d * u < n then w n else 0) := by
    dsimp [sieveSGe]
    let S := (Finset.Icc 1 U).filter (fun m => d * m ∈ Finset.Icc L U ∧ RoughWindows.IsRoughGe (Z : ℝ) m)
    rw [← Finset.sum_filter_add_sum_filter_not S Nat.Prime]
    congr 1
    · rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext m; simp only [S, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨⟨_, hmU⟩, ⟨hdmL, hdmU⟩, hmR⟩, hmPr⟩
        exact ⟨⟨⟨by exact_mod_cast hmR m hmPr dvd_rfl, hmU⟩, hmPr⟩, hdmL, hdmU⟩
      · rintro ⟨⟨⟨hmZ, hmU⟩, hmPr⟩, hdmL, hdmU⟩
        refine ⟨⟨⟨by omega, hmU⟩, ⟨hdmL, hdmU⟩, fun q hq hqm => ?_⟩, hmPr⟩
        rw [(Nat.prime_dvd_prime_iff_eq hq hmPr).mp hqm]; exact_mod_cast hmZ
    · let P₁ := (Finset.Icc Z U).filter Nat.Prime
      let M₂ : ℕ → Finset ℕ := fun u =>
        (Finset.Icc 1 U).filter (fun m' => (d * u) * m' ∈ Finset.Icc L U ∧ RoughWindows.IsRoughGe (u : ℝ) m' ∧ 2 ≤ m')
      have hRHS : (∑ u ∈ P₁, ∑ m' ∈ (Finset.Icc 1 U).filter (fun m' => (d * u) * m' ∈ Finset.Icc L U ∧ RoughWindows.IsRoughGe (u : ℝ) m'),
            if d * u < (d * u) * m' then w ((d * u) * m') else 0) =
          ∑ t ∈ P₁.sigma M₂, w (d * (t.1 * t.2)) := by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun u hu => ?_
        have hduPos : 0 < d * u := Nat.mul_pos hd (Finset.mem_filter.mp hu).2.pos
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun m' _ => by rw [mul_assoc]
        ext m'; simp only [M₂, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, hlt⟩
          have hm2 : 2 ≤ m' := by
            by_contra h; have : m' = 1 := by omega
            rw [this, mul_one] at hlt; exact lt_irrefl _ hlt
          exact ⟨⟨h1, h2⟩, h3, h4, hm2⟩
        · rintro ⟨⟨h1, h2⟩, h3, h4, hm2⟩
          exact ⟨⟨⟨h1, h2⟩, h3, h4⟩, by nlinarith only [hduPos, hm2]⟩
      rw [hRHS]
      refine Finset.sum_nbij (fun m => (⟨m.minFac, m / m.minFac⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
      · intro m hm
        obtain ⟨hmS, hNotPr⟩ := Finset.mem_filter.mp hm
        obtain ⟨hmU, hdmLU, hmR⟩ := Finset.mem_filter.mp hmS
        have hmNe1 : m ≠ 1 := fun h1 => by rw [h1, mul_one] at hdmLU; have := (Finset.mem_Icc.mp hdmLU).1; omega
        have huPr : m.minFac.Prime := Nat.minFac_prime hmNe1
        have huDvd : m.minFac ∣ m := Nat.minFac_dvd m
        have hmEq : m.minFac * (m / m.minFac) = m := Nat.mul_div_cancel' huDvd
        have huGeZ : Z ≤ m.minFac := by exact_mod_cast hmR _ huPr huDvd
        have hm'2 : 2 ≤ m / m.minFac := by
          by_contra hlt
          obtain ⟨r, hr⟩ : ∃ r, m / m.minFac = r := ⟨m / m.minFac, rfl⟩
          have : r = 0 ∨ r = 1 := by omega
          rcases this with h0 | h1
          · rw [hr, h0, mul_zero] at hmEq; have := (Finset.mem_Icc.mp hmU).1; omega
          · rw [hr, h1, mul_one] at hmEq; exact hNotPr (hmEq ▸ huPr)
        refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨huGeZ, (Nat.minFac_le (Finset.mem_Icc.mp hmU).1).trans (Finset.mem_Icc.mp hmU).2⟩, huPr⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.le_of_succ_le hm'2, (Nat.div_le_self _ _).trans (Finset.mem_Icc.mp hmU).2⟩,
            by rwa [mul_assoc, hmEq], fun q hq hqm' => by exact_mod_cast Nat.minFac_le_of_dvd hq.two_le (hqm'.trans ⟨m.minFac, by rw [mul_comm, hmEq]⟩), hm'2⟩⟩
      · intro m₁ _ m₂ _ heq
        have h1 := Nat.mul_div_cancel' (Nat.minFac_dvd m₁)
        have h2 := Nat.mul_div_cancel' (Nat.minFac_dvd m₂)
        have hEq1 : m₁.minFac = m₂.minFac := congrArg Sigma.fst heq
        have hEq2 : m₁ / m₁.minFac = m₂ / m₂.minFac := by have := congrArg Sigma.snd heq; simpa using this
        rw [← h1, ← h2, hEq2, hEq1]
      · intro ⟨u, m'⟩ ht
        obtain ⟨huM, hm'M⟩ := Finset.mem_sigma.mp ht
        obtain ⟨huI, huPr⟩ := Finset.mem_filter.mp huM
        obtain ⟨hm'U, hdum'LU, hm'R, hm'2⟩ := Finset.mem_filter.mp hm'M
        have hum'U : u * m' ≤ U := (Nat.le_mul_of_pos_left (u * m') hd).trans (by rw [← mul_assoc]; exact (Finset.mem_Icc.mp hdum'LU).2)
        have hmf : (u * m').minFac = u := by
          have hne1 : u * m' ≠ 1 := by have := huPr.two_le; nlinarith
          have hmfPr : (u * m').minFac.Prime := Nat.minFac_prime hne1
          have hle : (u * m').minFac ≤ u := Nat.minFac_le_of_dvd huPr.two_le (dvd_mul_right u m')
          rcases hmfPr.dvd_mul.mp (Nat.minFac_dvd (u * m')) with h | h
          · exact (Nat.prime_dvd_prime_iff_eq hmfPr huPr).mp h
          · have hge : u ≤ (u * m').minFac := by exact_mod_cast hm'R _ hmfPr h
            omega
        have hm'2' : 2 ≤ m' := hm'2
        have hm'Pos : 0 < m' := Nat.lt_of_lt_of_le (by decide) hm'2'
        have hm'Ne1 : m' ≠ 1 := by omega
        refine ⟨u * m', Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos huPr.pos hm'Pos, hum'U⟩,
          by rwa [← mul_assoc], fun q hq hqum' => ?_⟩, Nat.not_prime_mul huPr.ne_one hm'Ne1⟩, ?_⟩
        · rcases hq.dvd_mul.mp hqum' with h | h
          · rw [(Nat.prime_dvd_prime_iff_eq hq huPr).mp h]; exact_mod_cast (Finset.mem_Icc.mp huI).1
          · exact (Nat.cast_le.mpr (Finset.mem_Icc.mp huI).1).trans (hm'R q hq h)
        · ext
          · exact hmf
          · simp [hmf, Nat.mul_div_cancel_left _ huPr.pos]
      · intro m _
        simp only [Nat.mul_div_cancel' (Nat.minFac_dvd m)]
  rw [h1, add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  obtain ⟨huI, huPr⟩ := Finset.mem_filter.mp hu
  have huGeZ : Z ≤ u := (Finset.mem_Icc.mp huI).1
  have hdu1 : 1 ≤ d * u := Nat.mul_pos hd huPr.pos
  by_cases hduLtL : d * u < L
  · have hUZ3 : U < (d * u) * u ^ 3 := by
      have : d * Z ^ 4 ≤ (d * u) * u ^ 3 := by
        calc d * Z ^ 4 = d * (Z * Z ^ 3) := by ring
          _ ≤ d * (u * u ^ 3) := Nat.mul_le_mul_left d (Nat.mul_le_mul huGeZ (Nat.pow_le_pow_left huGeZ 3))
          _ = (d * u) * u ^ 3 := by ring
      omega
    rw [h5Decomposition_sieveSGe_eq_one_or_two_primes hdu1 huPr.two_le hduLtL hUZ3]
    congr 1
    · refine Finset.sum_congr rfl fun v hv => ?_
      have hgt : d * u < d * (u * v) := by
        rw [← mul_assoc]
        exact Nat.lt_of_lt_of_le (by omega : d * u < d * u * 2) (Nat.mul_le_mul_left (d * u) (Finset.mem_filter.mp hv).2.two_le)
      rw [mul_assoc]; simp only [hgt, ↓reduceIte]
    · refine Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun t ht => ?_
      have hvt2 : 2 ≤ v * t := by
        have hv2 := (Finset.mem_filter.mp hv).2.two_le
        have ht2 := (Finset.mem_filter.mp ht).2.two_le
        nlinarith only [hv2, ht2]
      have hmul : (d * u) * (v * t) = d * (u * v * t) := by ring
      have hgt : d * u < d * (u * v * t) := by
        rw [← hmul]
        exact Nat.lt_of_lt_of_le (by omega : d * u < d * u * 2) (Nat.mul_le_mul_left (d * u) hvt2)
      rw [hmul]; simp only [hgt, ↓reduceIte]
  ·
    have hEqShift : sieveSGe L U (d * u) u (fun n => if d * u < n then w n else 0) =
        sieveSGe (max L (d * u + 1)) U (d * u) u w := by
      dsimp [sieveSGe]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext m'; simp only [Finset.mem_filter, Finset.mem_Icc, max_le_iff]; constructor
      · rintro ⟨⟨hm'U, ⟨hL1, hU1⟩, hm'R⟩, hgt⟩; exact ⟨hm'U, ⟨⟨hL1, by omega⟩, hU1⟩, hm'R⟩
      · rintro ⟨hm'U, ⟨⟨hL1, hgt⟩, hU1⟩, hm'R⟩; exact ⟨⟨hm'U, ⟨hL1, hU1⟩, hm'R⟩, by omega⟩
    have hUZ3 : U < (d * u) * u ^ 3 := by
      have : d * Z ^ 4 ≤ (d * u) * u ^ 3 := by
        calc d * Z ^ 4 = d * (Z * Z ^ 3) := by ring
          _ ≤ d * (u * u ^ 3) := Nat.mul_le_mul_left d (Nat.mul_le_mul huGeZ (Nat.pow_le_pow_left huGeZ 3))
          _ = (d * u) * u ^ 3 := by ring
      omega
    rw [hEqShift, h5Decomposition_sieveSGe_eq_one_or_two_primes hdu1 huPr.two_le (by omega) hUZ3]
    congr 1
    · refine Finset.sum_congr rfl fun v hv => ?_
      have hgt : d * u < d * (u * v) := by
        rw [← mul_assoc]
        exact Nat.lt_of_lt_of_le (by omega : d * u < d * u * 2) (Nat.mul_le_mul_left (d * u) (Finset.mem_filter.mp hv).2.two_le)
      have hiff : (d * u) * v ∈ Finset.Icc (max L (d * u + 1)) U ↔ d * (u * v) ∈ Finset.Icc L U := by
        rw [mul_assoc]; simp only [Finset.mem_Icc, max_le_iff]; omega
      rw [if_congr hiff (by rw [mul_assoc]) rfl]
    · refine Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun t ht => ?_
      have hvt2 : 2 ≤ v * t := by
        have hv2 := (Finset.mem_filter.mp hv).2.two_le
        have ht2 := (Finset.mem_filter.mp ht).2.two_le
        nlinarith only [hv2, ht2]
      have hmul : (d * u) * (v * t) = d * (u * v * t) := by ring
      have hgt : d * u < d * (u * v * t) := by
        rw [← hmul]
        exact Nat.lt_of_lt_of_le (by omega : d * u < d * u * 2) (Nat.mul_le_mul_left (d * u) hvt2)
      have hiff : (d * u) * (v * t) ∈ Finset.Icc (max L (d * u + 1)) U ↔ d * (u * v * t) ∈ Finset.Icc L U := by
        rw [hmul]; simp only [Finset.mem_Icc, max_le_iff]; omega
      rw [if_congr hiff (by rw [hmul]) rfl]

private lemma dec_prod_rpow_ite_one {r : ℕ} (a : Fin r) (c : ℝ) (n : Fin r → ℕ) :
    (∏ i : Fin r, (n i : ℝ) ^ (if i = a then c else (0 : ℝ))) = (n a : ℝ) ^ c := by
  rw [Finset.prod_eq_single a]
  · simp
  · intro i _ hia; simp [hia]
  · intro ha; exact absurd (Finset.mem_univ a) ha

private lemma dec_prod_rpow_ite_two {r : ℕ} {a b : Fin r} (hab : a ≠ b) (c₁ c₂ : ℝ) (n : Fin r → ℕ) :
    (∏ i : Fin r, (n i : ℝ) ^ (if i = a then c₁ else if i = b then c₂ else (0 : ℝ))) =
    (n a : ℝ) ^ c₁ * (n b : ℝ) ^ c₂ := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
  have hb : b ∈ (Finset.univ : Finset (Fin r)).erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  rw [← Finset.mul_prod_erase _ _ hb]
  have hRest : (∏ i ∈ ((Finset.univ : Finset (Fin r)).erase a).erase b,
      (n i : ℝ) ^ (if i = a then c₁ else if i = b then c₂ else (0 : ℝ))) = 1 :=
    Finset.prod_eq_one fun i hi => by
      have h1 : i ≠ b := (Finset.mem_erase.mp hi).1
      have h2 : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp [h1, h2]
  rw [hRest, mul_one]; simp [hab.symm]

def h5Decomposition_dcVarLe {r : ℕ} (a : Fin r) (B : ℝ) : MonomialConstraint r :=
  ⟨fun i => if i = a then 1 else 0, B, false, a, by simp⟩

def h5Decomposition_dcVarLt {r : ℕ} (a : Fin r) (B : ℝ) : MonomialConstraint r :=
  ⟨fun i => if i = a then 1 else 0, B, true, a, by simp⟩

def dcVarGt {r : ℕ} (a : Fin r) (B : ℝ) : MonomialConstraint r :=
  ⟨fun i => if i = a then -1 else 0, B⁻¹, true, a, by simp⟩

def h5Decomposition_dcLe {r : ℕ} {a b : Fin r} (_hab : a ≠ b) : MonomialConstraint r :=
  ⟨fun i => if i = a then 1 else if i = b then -1 else 0, 1, false, a, by simp⟩

def h5Decomposition_dcLt {r : ℕ} {a b : Fin r} (_hab : a ≠ b) : MonomialConstraint r :=
  ⟨fun i => if i = a then 1 else if i = b then -1 else 0, 1, true, a, by simp⟩

def h5Decomposition_dcProd2Le {r : ℕ} {a b : Fin r} (_hab : a ≠ b) (B : ℝ) : MonomialConstraint r :=
  ⟨fun i => if i = a then 1 else if i = b then 1 else 0, B, false, a, by simp⟩

def h5Decomposition_dcProd2Gt {r : ℕ} {a b : Fin r} (_hab : a ≠ b) (B : ℝ) : MonomialConstraint r :=
  ⟨fun i => if i = a then -1 else if i = b then -1 else 0, B⁻¹, true, a, by simp⟩

def h5Decomposition_dcPR2Le {r : ℕ} {a b : Fin r} (hab : a ≠ b) (B : ℝ) : MonomialConstraint r :=
  ⟨fun i => if i = a then 1 else if i = b then 2 else 0, B, false, b, by simp [hab.symm]⟩

def h5Decomposition_dcProdAllLe {r : ℕ} (hr : 0 < r) (U : ℕ) : MonomialConstraint r :=
  ⟨fun _ => 1, (U : ℝ), false, ⟨0, hr⟩, by norm_num⟩

def h5Decomposition_dcProdAllGe {r : ℕ} (hr : 0 < r) (L : ℕ) : MonomialConstraint r :=
  ⟨fun _ => -1, (L : ℝ)⁻¹, false, ⟨0, hr⟩, by norm_num⟩

lemma h5Decomposition_dcVarLe_holds {r : ℕ} (a : Fin r) (B : ℝ) (n : Fin r → ℕ) :
    (h5Decomposition_dcVarLe a B).holds n ↔ (n a : ℝ) ≤ B := by
  dsimp [MonomialConstraint.holds, h5Decomposition_dcVarLe]
  rw [dec_prod_rpow_ite_one, Real.rpow_one]

lemma h5Decomposition_dcVarLt_holds {r : ℕ} (a : Fin r) (B : ℝ) (n : Fin r → ℕ) :
    (h5Decomposition_dcVarLt a B).holds n ↔ (n a : ℝ) < B := by
  dsimp [MonomialConstraint.holds, h5Decomposition_dcVarLt]
  rw [dec_prod_rpow_ite_one, Real.rpow_one]

lemma dcVarGt_holds {r : ℕ} (a : Fin r) {B : ℝ} (hB : 0 < B) {n : Fin r → ℕ} (hna : 0 < n a) :
    (dcVarGt a B).holds n ↔ B < (n a : ℝ) := by
  dsimp [MonomialConstraint.holds, dcVarGt]
  rw [dec_prod_rpow_ite_one, Real.rpow_neg_one, inv_lt_inv₀ (by exact_mod_cast hna) hB]

lemma h5Decomposition_dcLe_holds {r : ℕ} {a b : Fin r} (hab : a ≠ b) {n : Fin r → ℕ} (hnb : 0 < n b) :
    (h5Decomposition_dcLe hab).holds n ↔ n a ≤ n b := by
  dsimp [MonomialConstraint.holds, h5Decomposition_dcLe]
  rw [dec_prod_rpow_ite_two hab, Real.rpow_one, Real.rpow_neg_one, ← div_eq_mul_inv,
    div_le_one (by exact_mod_cast hnb)]
  exact_mod_cast Iff.rfl

lemma h5Decomposition_dcLt_holds {r : ℕ} {a b : Fin r} (hab : a ≠ b) {n : Fin r → ℕ} (hnb : 0 < n b) :
    (h5Decomposition_dcLt hab).holds n ↔ n a < n b := by
  dsimp [MonomialConstraint.holds, h5Decomposition_dcLt]
  rw [dec_prod_rpow_ite_two hab, Real.rpow_one, Real.rpow_neg_one, ← div_eq_mul_inv,
    div_lt_one (by exact_mod_cast hnb)]
  exact_mod_cast Iff.rfl

lemma h5Decomposition_dcProd2Le_holds {r : ℕ} {a b : Fin r} (hab : a ≠ b) (B : ℝ) (n : Fin r → ℕ) :
    (h5Decomposition_dcProd2Le hab B).holds n ↔ (n a : ℝ) * (n b : ℝ) ≤ B := by
  dsimp [MonomialConstraint.holds, h5Decomposition_dcProd2Le]
  rw [dec_prod_rpow_ite_two hab, Real.rpow_one, Real.rpow_one]

lemma h5Decomposition_dcProd2Gt_holds {r : ℕ} {a b : Fin r} (hab : a ≠ b) {B : ℝ} (hB : 0 < B)
    {n : Fin r → ℕ} (hna : 0 < n a) (hnb : 0 < n b) :
    (h5Decomposition_dcProd2Gt hab B).holds n ↔ B < (n a : ℝ) * (n b : ℝ) := by
  dsimp [MonomialConstraint.holds, h5Decomposition_dcProd2Gt]
  have hpos : (0 : ℝ) < (n a : ℝ) * (n b : ℝ) := mul_pos (by exact_mod_cast hna) (by exact_mod_cast hnb)
  rw [dec_prod_rpow_ite_two hab, Real.rpow_neg_one, Real.rpow_neg_one, ← mul_inv, inv_lt_inv₀ hpos hB]

lemma h5Decomposition_dcPR2Le_holds {r : ℕ} {a b : Fin r} (hab : a ≠ b) (B : ℝ) (n : Fin r → ℕ) :
    (h5Decomposition_dcPR2Le hab B).holds n ↔ (n a : ℝ) * (n b : ℝ) ^ 2 ≤ B := by
  dsimp [MonomialConstraint.holds, h5Decomposition_dcPR2Le]
  rw [dec_prod_rpow_ite_two hab, Real.rpow_one, Real.rpow_two]

lemma h5Decomposition_dcProdAllLe_holds {r : ℕ} (hr : 0 < r) (U : ℕ) (n : Fin r → ℕ) :
    (h5Decomposition_dcProdAllLe hr U).holds n ↔ (∏ i : Fin r, n i) ≤ U := by
  dsimp [MonomialConstraint.holds, h5Decomposition_dcProdAllLe]
  simp only [Real.rpow_one, ← Nat.cast_prod]; exact_mod_cast Iff.rfl

lemma h5Decomposition_dcProdAllGe_holds {r : ℕ} (hr : 0 < r) {L : ℕ} (hL : 0 < L)
    {n : Fin r → ℕ} (hn : ∀ i, 0 < n i) :
    (h5Decomposition_dcProdAllGe hr L).holds n ↔ L ≤ (∏ i : Fin r, n i) := by
  dsimp [MonomialConstraint.holds, h5Decomposition_dcProdAllGe]
  have hprodPos : 0 < ∏ i : Fin r, n i := Finset.prod_pos fun i _ => hn i
  simp only [Real.rpow_neg_one]
  rw [Finset.prod_inv_distrib, ← Nat.cast_prod,
    inv_le_inv₀ (by exact_mod_cast hprodPos) (by exact_mod_cast hL)]
  exact_mod_cast Iff.rfl

private lemma dc_sum_abs_one {r : ℕ} (a : Fin r) (c : ℝ) :
    (∑ i : Fin r, |if i = a then c else (0 : ℝ)|) = |c| := by
  rw [Finset.sum_eq_single a]
  · simp
  · intro i _ hia; simp [hia]
  · intro ha; exact absurd (Finset.mem_univ a) ha

private lemma dc_sum_abs_two {r : ℕ} {a b : Fin r} (hab : a ≠ b) (c₁ c₂ : ℝ) :
    (∑ i : Fin r, |if i = a then c₁ else if i = b then c₂ else (0 : ℝ)|) = |c₁| + |c₂| := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
  have hb : b ∈ (Finset.univ : Finset (Fin r)).erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  rw [← Finset.add_sum_erase _ _ hb]
  have hRest : (∑ i ∈ ((Finset.univ : Finset (Fin r)).erase a).erase b,
      |if i = a then c₁ else if i = b then c₂ else (0 : ℝ)|) = 0 :=
    Finset.sum_eq_zero fun i hi => by
      have h1 : i ≠ b := (Finset.mem_erase.mp hi).1
      have h2 : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp [h1, h2]
  rw [hRest, add_zero]; simp [hab.symm]

lemma h5Decomposition_dcVarLe_sepWidth {r : ℕ} (a : Fin r) (B : ℝ) : (h5Decomposition_dcVarLe a B).sepWidth ≤ 20 := by
  dsimp [MonomialConstraint.sepWidth, h5Decomposition_dcVarLe]; rw [dc_sum_abs_one]; norm_num

lemma h5Decomposition_dcVarLt_sepWidth {r : ℕ} (a : Fin r) (B : ℝ) : (h5Decomposition_dcVarLt a B).sepWidth ≤ 20 := by
  dsimp [MonomialConstraint.sepWidth, h5Decomposition_dcVarLt]; rw [dc_sum_abs_one]; norm_num

lemma dcVarGt_sepWidth {r : ℕ} (a : Fin r) (B : ℝ) : (dcVarGt a B).sepWidth ≤ 20 := by
  dsimp [MonomialConstraint.sepWidth, dcVarGt]; rw [dc_sum_abs_one]; norm_num

lemma h5Decomposition_dcLe_sepWidth {r : ℕ} {a b : Fin r} (hab : a ≠ b) : (h5Decomposition_dcLe hab).sepWidth ≤ 30 := by
  dsimp [MonomialConstraint.sepWidth, h5Decomposition_dcLe]; rw [dc_sum_abs_two hab]; norm_num

lemma h5Decomposition_dcLt_sepWidth {r : ℕ} {a b : Fin r} (hab : a ≠ b) : (h5Decomposition_dcLt hab).sepWidth ≤ 30 := by
  dsimp [MonomialConstraint.sepWidth, h5Decomposition_dcLt]; rw [dc_sum_abs_two hab]; norm_num

lemma h5Decomposition_dcProd2Le_sepWidth {r : ℕ} {a b : Fin r} (hab : a ≠ b) (B : ℝ) : (h5Decomposition_dcProd2Le hab B).sepWidth ≤ 30 := by
  dsimp [MonomialConstraint.sepWidth, h5Decomposition_dcProd2Le]; rw [dc_sum_abs_two hab]; norm_num

lemma h5Decomposition_dcProd2Gt_sepWidth {r : ℕ} {a b : Fin r} (hab : a ≠ b) (B : ℝ) : (h5Decomposition_dcProd2Gt hab B).sepWidth ≤ 30 := by
  dsimp [MonomialConstraint.sepWidth, h5Decomposition_dcProd2Gt]; rw [dc_sum_abs_two hab]; norm_num

lemma h5Decomposition_dcPR2Le_sepWidth {r : ℕ} {a b : Fin r} (hab : a ≠ b) (B : ℝ) : (h5Decomposition_dcPR2Le hab B).sepWidth ≤ 30 := by
  dsimp [MonomialConstraint.sepWidth, h5Decomposition_dcPR2Le]; rw [dc_sum_abs_two hab]; simp [hab.symm]; norm_num

lemma h5Decomposition_dcProdAllLe_sepWidth {r : ℕ} (hr : 0 < r) (U : ℕ) : (h5Decomposition_dcProdAllLe hr U).sepWidth ≤ 12 * r + 4 := by
  dsimp [MonomialConstraint.sepWidth, h5Decomposition_dcProdAllLe]; simp only [abs_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, div_one]
  have hEq : (12 : ℝ) * (r : ℝ) = ((12 * r : ℕ) : ℝ) := by push_cast; ring
  rw [hEq, Nat.ceil_natCast]

lemma h5Decomposition_dcProdAllGe_sepWidth {r : ℕ} (hr : 0 < r) (L : ℕ) : (h5Decomposition_dcProdAllGe hr L).sepWidth ≤ 12 * r + 4 := by
  dsimp [MonomialConstraint.sepWidth, h5Decomposition_dcProdAllGe]; simp only [abs_neg, abs_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, div_one]
  have hEq : (12 : ℝ) * (r : ℝ) = ((12 * r : ℕ) : ℝ) := by push_cast; ring
  rw [hEq, Nat.ceil_natCast]

private lemma dec_nat_log2_add_one_le {x : ℝ} (hx16 : 16 ≤ x) :
    ((Nat.log 2 ⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ 4 * Real.log x := by
  have hxPos : 0 < x := by linarith only [hx16]
  have hlogGe2 : 2 ≤ Real.log x := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  have hPow : ((2 ^ Nat.log 2 ⌊x⌋₊ : ℕ) : ℝ) ≤ x :=
    (Nat.cast_le.mpr (Nat.pow_log_le_self 2 (by have : 16 ≤ ⌊x⌋₊ := Nat.le_floor hx16; omega))).trans (Nat.floor_le hxPos.le)
  have hLog : (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log 2 ≤ Real.log x := by
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < ((2 ^ Nat.log 2 ⌊x⌋₊ : ℕ) : ℝ)) hPow
    simpa [Real.log_pow] using h1
  have hLog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  push_cast; nlinarith only [hLog, hLog2, hlogGe2]

private lemma dec_Icc_subset_biUnion_dyadicIoc {z : ℝ} (hz : 1 ≤ z) (M : ℕ) :
    Finset.Icc (⌊z⌋₊ + 1) M ⊆ (Finset.range (Nat.log 2 M + 1)).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * z)) := by
  rw [← Ioc_pow2_eq_biUnion_dyadicIoc (by linarith only [hz])]
  intro n hn
  obtain ⟨hnLo, hnHi⟩ := Finset.mem_Icc.mp hn
  have hMlt : (M : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 M + 1) * z := by
    have h1 : M < 2 ^ (Nat.log 2 M + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) M
    have h2 : (M : ℝ) ≤ ((2 ^ (Nat.log 2 M + 1) : ℕ) : ℝ) := by exact_mod_cast h1.le
    push_cast at h2
    exact h2.trans (le_mul_of_one_le_right (by positivity) hz)
  exact Finset.mem_Ioc.mpr ⟨by omega, hnHi.trans (Nat.le_floor hMlt)⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
lemma h5Decomposition_dec_prime_tuple_dyadic_le
    {J : ℕ} {a : ℤ} {A C_box x Q₁ Q₂ : ℝ} {z : Fin J → ℝ}
    {constraints : List (MonomialConstraint J)}
    (hx16 : 16 ≤ x) (hCboxNn : 0 ≤ C_box) (hz1 : ∀ i : Fin J, 1 ≤ z i)
    (hBox : ∀ (k : Fin J → ℕ),
      let P : Fin J → ℝ := fun i => (2 : ℝ) ^ (k i) * z i
      (∃ n₀ ∈ dyadicBox P, (∀ i, (n₀ i).Prime) ∧ (∀ i, n₀ i ≤ ⌊x⌋₊) ∧ ∀ c ∈ constraints, c.holds n₀) →
      ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ n ∈ (dyadicBox P).filter (fun n => (∀ i, (n i).Prime) ∧ ∀ c ∈ constraints, c.holds n),
            apWeightC a (q₁ * q₂) (∏ i : Fin J, n i)‖ ≤
        C_box * x / (Real.log x) ^ (A + (J : ℝ)))
    (hSubX : ∀ n : Fin J → ℕ, (∀ i, (n i).Prime) → (∀ c ∈ constraints, c.holds n) → ∀ i, n i ≤ ⌊x⌋₊) :
    ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
        ‖∑ n ∈ (Fintype.piFinset fun i : Fin J => (Finset.Icc (⌊z i⌋₊ + 1) ⌊x⌋₊).filter Nat.Prime).filter
              (fun n => ∀ c ∈ constraints, c.holds n),
            apWeightC a (q₁ * q₂) (∏ i : Fin J, n i)‖ ≤
      ((4 : ℝ) ^ J * C_box) * x / (Real.log x) ^ A := by
  have hxPos : 0 < x := by linarith only [hx16]
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
  let Kx : ℕ := Nat.log 2 ⌊x⌋₊ + 1
  let Kgrid : Finset (Fin J → ℕ) := Fintype.piFinset fun _ : Fin J => Finset.range Kx
  have hSplit : ∀ q : ℕ,
      (∑ n ∈ (Fintype.piFinset fun i : Fin J => (Finset.Icc (⌊z i⌋₊ + 1) ⌊x⌋₊).filter Nat.Prime).filter
          (fun n => ∀ c ∈ constraints, c.holds n),
        apWeightC a q (∏ i : Fin J, n i)) =
      ∑ k ∈ Kgrid,
        ∑ n ∈ (dyadicBox (fun i => (2 : ℝ) ^ (k i) * z i)).filter
            (fun n => (∀ i, (n i).Prime) ∧ ∀ c ∈ constraints, c.holds n),
          apWeightC a q (∏ i : Fin J, n i) := fun q => by
    have hDisj : Set.PairwiseDisjoint (Kgrid : Set (Fin J → ℕ))
        (fun k => (dyadicBox (fun i => (2 : ℝ) ^ (k i) * z i)).filter
          (fun n => (∀ i, (n i).Prime) ∧ ∀ c ∈ constraints, c.holds n)) := by
      intro k₁ hk₁ k₂ hk₂ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro n h1 h2
      have hEx : ∃ i : Fin J, k₁ i ≠ k₂ i := by by_contra hAll; push Not at hAll; exact hne (funext hAll)
      obtain ⟨i, hi⟩ := hEx
      have hD := pairwiseDisjoint_dyadicIoc_pow2 (R := z i) (by linarith only [hz1 i]) Kx
        (Fintype.mem_piFinset.mp hk₁ i) (Fintype.mem_piFinset.mp hk₂ i) hi
      exact Finset.disjoint_left.mp hD
        (Fintype.mem_piFinset.mp (Finset.mem_filter.mp h1).1 i)
        (Fintype.mem_piFinset.mp (Finset.mem_filter.mp h2).1 i)
    rw [← Finset.sum_biUnion hDisj]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext n
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_biUnion, Kgrid, dyadicBox]
    constructor
    · rintro ⟨hIcc, hC⟩
      have hAllPr : ∀ i : Fin J, (n i).Prime := fun i => (hIcc i).2
      have hExK : ∀ i : Fin J, ∃ ki ∈ Finset.range Kx, n i ∈ dyadicIoc ((2 : ℝ) ^ ki * z i) := fun i =>
        Finset.mem_biUnion.mp (dec_Icc_subset_biUnion_dyadicIoc (hz1 i) ⌊x⌋₊ (hIcc i).1)
      refine ⟨fun i => (hExK i).choose, fun i => (hExK i).choose_spec.1,
        fun i => (hExK i).choose_spec.2, hAllPr, hC⟩
    · rintro ⟨k, _, hBoxN, hAllPr, hC⟩
      refine ⟨fun i => ⟨Finset.mem_Icc.mpr ⟨?_, hSubX n hAllPr hC i⟩, hAllPr i⟩, hC⟩
      have hZle : ⌊z i⌋₊ ≤ ⌊(2 : ℝ) ^ (k i) * z i⌋₊ :=
        Nat.floor_mono (le_mul_of_one_le_left (by linarith only [hz1 i]) (one_le_pow₀ (by norm_num)))
      have hLt := (Finset.mem_Ioc.mp (hBoxN i)).1
      omega
  simp_rw [hSplit]
  have hEachK : ∀ k ∈ Kgrid,
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ n ∈ (dyadicBox (fun i => (2 : ℝ) ^ (k i) * z i)).filter
              (fun n => (∀ i, (n i).Prime) ∧ ∀ c ∈ constraints, c.holds n),
            apWeightC a (q₁ * q₂) (∏ i : Fin J, n i)‖) ≤
      C_box * x / (Real.log x) ^ (A + (J : ℝ)) := fun k _ => by
    let S_k := (dyadicBox (fun i => (2 : ℝ) ^ (k i) * z i)).filter
      (fun n => (∀ i, (n i).Prime) ∧ ∀ c ∈ constraints, c.holds n)
    by_cases hNon : S_k.Nonempty
    · obtain ⟨n₀, hn0⟩ := hNon
      obtain ⟨hn0B, hn0P, hn0C⟩ := Finset.mem_filter.mp hn0
      exact hBox k ⟨n₀, hn0B, hn0P, hSubX n₀ hn0P hn0C, hn0C⟩
    · have hEmp : S_k = ∅ := Finset.not_nonempty_iff_eq_empty.mp hNon
      simp only [S_k] at hEmp; simp only [hEmp, Finset.sum_empty, norm_zero, Finset.sum_const_zero]
      exact div_nonneg (mul_nonneg hCboxNn hxPos.le) (Real.rpow_nonneg hlogPos.le _)
  have hTri := Finset.sum_le_sum (s := (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs)) fun q₁ _ =>
    Finset.sum_le_sum (s := (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs)) fun q₂ _ =>
      norm_sum_le Kgrid (fun k =>
        ∑ n ∈ (dyadicBox (fun i => (2 : ℝ) ^ (k i) * z i)).filter
            (fun n => (∀ i, (n i).Prime) ∧ ∀ c ∈ constraints, c.holds n),
          apWeightC a (q₁ * q₂) (∏ i : Fin J, n i))
  have hSw :
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ∑ k ∈ Kgrid,
            ‖∑ n ∈ (dyadicBox (fun i => (2 : ℝ) ^ (k i) * z i)).filter
                (fun n => (∀ i, (n i).Prime) ∧ ∀ c ∈ constraints, c.holds n),
              apWeightC a (q₁ * q₂) (∏ i : Fin J, n i)‖) =
      ∑ k ∈ Kgrid,
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ n ∈ (dyadicBox (fun i => (2 : ℝ) ^ (k i) * z i)).filter
                (fun n => (∀ i, (n i).Prime) ∧ ∀ c ∈ constraints, c.holds n),
              apWeightC a (q₁ * q₂) (∏ i : Fin J, n i)‖ := by
    calc _ = ∑ q₁ ∈ _, ∑ k ∈ Kgrid, ∑ q₂ ∈ _, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  have hCard : (Kgrid.card : ℝ) ≤ (4 : ℝ) ^ J * (Real.log x) ^ J := by
    have hc : Kgrid.card = Kx ^ J := by simp [Kgrid, Fintype.card_piFinset]
    rw [hc, Nat.cast_pow, ← mul_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg Kx) (dec_nat_log2_add_one_le hx16) J
  calc _ ≤ ∑ k ∈ Kgrid, (C_box * x / (Real.log x) ^ (A + (J : ℝ))) :=
        (hTri.trans_eq hSw).trans (Finset.sum_le_sum hEachK)
    _ = (Kgrid.card : ℝ) * (C_box * x / (Real.log x) ^ (A + (J : ℝ))) := by simp
    _ ≤ ((4 : ℝ) ^ J * (Real.log x) ^ J) * (C_box * x / (Real.log x) ^ (A + (J : ℝ))) :=
        mul_le_mul_of_nonneg_right hCard (div_nonneg (mul_nonneg hCboxNn hxPos.le) (Real.rpow_nonneg hlogPos.le _))
    _ = ((4 : ℝ) ^ J * C_box) * x / (Real.log x) ^ A := by
        rw [Real.rpow_add hlogPos, Real.rpow_natCast]
        field_simp [(Real.rpow_pos_of_pos hlogPos A).ne', (pow_pos hlogPos J).ne']

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma h5Decomposition_dec_sieveAsymp_dyadic_le
    {r : ℕ} {a : ℤ} {ε A C_box x Q₁ Q₂ : ℝ} {L U : ℕ}
    {constraints : List (MonomialConstraint r)}
    (hx16 : 16 ≤ x) (hε : 0 < ε) (hCboxNn : 0 ≤ C_box) (hUleX : U ≤ ⌊x⌋₊)
    (hBox : ∀ (k : Fin r → ℕ),
      let P : Fin r → ℝ := fun i => (2 : ℝ) ^ (k i) * z1Param x ε
      (∃ p₀ ∈ dyadicBox P, (∀ i, (p₀ i).Prime) ∧ (∀ i, p₀ i ≤ ⌊x⌋₊) ∧ ∀ c ∈ constraints, c.holds p₀) →
      ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ p ∈ (dyadicBox P).filter (fun p => (∀ i, (p i).Prime) ∧ ∀ c ∈ constraints, c.holds p),
            ∑ m ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun m => (∏ i : Fin r, p i) * m ∈ Finset.Icc L U ∧ IsRoughGt (z1Param x ε) m),
              apWeightC a (q₁ * q₂) ((∏ i : Fin r, p i) * m)‖ ≤
        C_box * x / (Real.log x) ^ (A + (r : ℝ)))
    (hSubX : ∀ p : Fin r → ℕ, (∀ i, (p i).Prime) → (∀ c ∈ constraints, c.holds p) → ∀ i, p i ≤ ⌊x⌋₊) :
    ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
        ‖∑ p ∈ (Fintype.piFinset fun _ : Fin r => (Finset.Icc (⌊z1Param x ε⌋₊ + 1) ⌊x⌋₊).filter Nat.Prime).filter
              (fun p => ∀ c ∈ constraints, c.holds p),
            sieveSGe L U (∏ i : Fin r, p i) (⌊z1Param x ε⌋₊ + 1) (apWeightC a (q₁ * q₂))‖ ≤
      ((4 : ℝ) ^ r * C_box) * x / (Real.log x) ^ A := by
  have hxPos : 0 < x := by linarith only [hx16]
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
  have hZ1ge1 : 1 ≤ z1Param x ε := Real.one_le_rpow (by linarith only [hx16]) (by have := (internalEps_props hε).1; positivity)
  have hSieveEq : ∀ (q : ℕ) (p : Fin r → ℕ), (∀ i, (p i).Prime) →
      sieveSGe L U (∏ i : Fin r, p i) (⌊z1Param x ε⌋₊ + 1) (apWeightC a q) =
      ∑ m ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun m => (∏ i : Fin r, p i) * m ∈ Finset.Icc L U ∧ IsRoughGt (z1Param x ε) m),
        apWeightC a q ((∏ i : Fin r, p i) * m) := fun q p hpPr => by
    dsimp [sieveSGe]
    have hd1 : 1 ≤ ∏ i : Fin r, p i := Finset.one_le_prod fun i _ => (hpPr i).one_le
    have hUle2x : U ≤ ⌊2 * x⌋₊ := hUleX.trans (Nat.floor_mono (by linarith only [hxPos]))
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext m; simp only [Finset.mem_filter, Finset.mem_Icc, isRoughGe_floor_succ_iff_isRoughGt (by linarith only [hZ1ge1])]
    constructor
    · rintro ⟨⟨hm1, hmU⟩, hLU, hR⟩; exact ⟨⟨hm1, hmU.trans hUle2x⟩, hLU, hR⟩
    · rintro ⟨⟨hm1, _⟩, ⟨hL, hU⟩, hR⟩
      exact ⟨⟨hm1, (Nat.le_mul_of_pos_left m hd1).trans hU⟩, ⟨hL, hU⟩, hR⟩
  let Kx : ℕ := Nat.log 2 ⌊x⌋₊ + 1
  let Kgrid : Finset (Fin r → ℕ) := Fintype.piFinset fun _ : Fin r => Finset.range Kx
  have hSplit : ∀ q : ℕ,
      (∑ p ∈ (Fintype.piFinset fun _ : Fin r => (Finset.Icc (⌊z1Param x ε⌋₊ + 1) ⌊x⌋₊).filter Nat.Prime).filter
          (fun p => ∀ c ∈ constraints, c.holds p),
        sieveSGe L U (∏ i : Fin r, p i) (⌊z1Param x ε⌋₊ + 1) (apWeightC a q)) =
      ∑ k ∈ Kgrid,
        ∑ p ∈ (dyadicBox (fun i => (2 : ℝ) ^ (k i) * z1Param x ε)).filter
            (fun p => (∀ i, (p i).Prime) ∧ ∀ c ∈ constraints, c.holds p),
          ∑ m ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun m => (∏ i : Fin r, p i) * m ∈ Finset.Icc L U ∧ IsRoughGt (z1Param x ε) m),
            apWeightC a q ((∏ i : Fin r, p i) * m) := fun q => by
    have hDisj : Set.PairwiseDisjoint (Kgrid : Set (Fin r → ℕ))
        (fun k => (dyadicBox (fun i => (2 : ℝ) ^ (k i) * z1Param x ε)).filter
          (fun p => (∀ i, (p i).Prime) ∧ ∀ c ∈ constraints, c.holds p)) := by
      intro k₁ hk₁ k₂ hk₂ hne
      dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro p h1 h2
      have hEx : ∃ i : Fin r, k₁ i ≠ k₂ i := by by_contra hAll; push Not at hAll; exact hne (funext hAll)
      obtain ⟨i, hi⟩ := hEx
      have hD := pairwiseDisjoint_dyadicIoc_pow2 (R := z1Param x ε) (by linarith only [hZ1ge1]) Kx
        (Fintype.mem_piFinset.mp hk₁ i) (Fintype.mem_piFinset.mp hk₂ i) hi
      exact Finset.disjoint_left.mp hD
        (Fintype.mem_piFinset.mp (Finset.mem_filter.mp h1).1 i)
        (Fintype.mem_piFinset.mp (Finset.mem_filter.mp h2).1 i)
    rw [← Finset.sum_biUnion hDisj]
    have hSetEq :
        (Fintype.piFinset fun _ : Fin r => (Finset.Icc (⌊z1Param x ε⌋₊ + 1) ⌊x⌋₊).filter Nat.Prime).filter
            (fun p => ∀ c ∈ constraints, c.holds p) =
        Kgrid.biUnion (fun k => (dyadicBox (fun i => (2 : ℝ) ^ (k i) * z1Param x ε)).filter
          (fun p => (∀ i, (p i).Prime) ∧ ∀ c ∈ constraints, c.holds p)) := by
      ext p
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_biUnion, Kgrid, dyadicBox]
      constructor
      · rintro ⟨hIcc, hC⟩
        have hAllPr : ∀ i : Fin r, (p i).Prime := fun i => (hIcc i).2
        have hExK : ∀ i : Fin r, ∃ ki ∈ Finset.range Kx, p i ∈ dyadicIoc ((2 : ℝ) ^ ki * z1Param x ε) := fun i =>
          Finset.mem_biUnion.mp (dec_Icc_subset_biUnion_dyadicIoc hZ1ge1 ⌊x⌋₊ (hIcc i).1)
        refine ⟨fun i => (hExK i).choose, fun i => (hExK i).choose_spec.1,
          fun i => (hExK i).choose_spec.2, hAllPr, hC⟩
      · rintro ⟨k, _, hBoxP, hAllPr, hC⟩
        refine ⟨fun i => ⟨Finset.mem_Icc.mpr ⟨?_, hSubX p hAllPr hC i⟩, hAllPr i⟩, hC⟩
        have hZle : ⌊z1Param x ε⌋₊ ≤ ⌊(2 : ℝ) ^ (k i) * z1Param x ε⌋₊ :=
          Nat.floor_mono (le_mul_of_one_le_left (by linarith only [hZ1ge1]) (one_le_pow₀ (by norm_num)))
        have hLt := (Finset.mem_Ioc.mp (hBoxP i)).1
        omega
    exact Finset.sum_congr hSetEq fun p hp =>
      hSieveEq q p (by obtain ⟨_, _, hk⟩ := Finset.mem_biUnion.mp hp; exact (Finset.mem_filter.mp hk).2.1)
  simp_rw [hSplit]
  have hEachK : ∀ k ∈ Kgrid,
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ p ∈ (dyadicBox (fun i => (2 : ℝ) ^ (k i) * z1Param x ε)).filter
              (fun p => (∀ i, (p i).Prime) ∧ ∀ c ∈ constraints, c.holds p),
            ∑ m ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun m => (∏ i : Fin r, p i) * m ∈ Finset.Icc L U ∧ IsRoughGt (z1Param x ε) m),
              apWeightC a (q₁ * q₂) ((∏ i : Fin r, p i) * m)‖) ≤
      C_box * x / (Real.log x) ^ (A + (r : ℝ)) := fun k _ => by
    let S_k := (dyadicBox (fun i => (2 : ℝ) ^ (k i) * z1Param x ε)).filter
      (fun p => (∀ i, (p i).Prime) ∧ ∀ c ∈ constraints, c.holds p)
    by_cases hNon : S_k.Nonempty
    · obtain ⟨p₀, hp0⟩ := hNon
      obtain ⟨hp0B, hp0P, hp0C⟩ := Finset.mem_filter.mp hp0
      exact hBox k ⟨p₀, hp0B, hp0P, hSubX p₀ hp0P hp0C, hp0C⟩
    · have hEmp : S_k = ∅ := Finset.not_nonempty_iff_eq_empty.mp hNon
      simp only [S_k] at hEmp; simp only [hEmp, Finset.sum_empty, norm_zero, Finset.sum_const_zero]
      exact div_nonneg (mul_nonneg hCboxNn hxPos.le) (Real.rpow_nonneg hlogPos.le _)
  have hTri := Finset.sum_le_sum (s := (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs)) fun q₁ _ =>
    Finset.sum_le_sum (s := (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs)) fun q₂ _ =>
      norm_sum_le Kgrid (fun k =>
        ∑ p ∈ (dyadicBox (fun i => (2 : ℝ) ^ (k i) * z1Param x ε)).filter
            (fun p => (∀ i, (p i).Prime) ∧ ∀ c ∈ constraints, c.holds p),
          ∑ m ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun m => (∏ i : Fin r, p i) * m ∈ Finset.Icc L U ∧ IsRoughGt (z1Param x ε) m),
            apWeightC a (q₁ * q₂) ((∏ i : Fin r, p i) * m))
  have hSw :
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ∑ k ∈ Kgrid,
            ‖∑ p ∈ (dyadicBox (fun i => (2 : ℝ) ^ (k i) * z1Param x ε)).filter
                (fun p => (∀ i, (p i).Prime) ∧ ∀ c ∈ constraints, c.holds p),
              ∑ m ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun m => (∏ i : Fin r, p i) * m ∈ Finset.Icc L U ∧ IsRoughGt (z1Param x ε) m),
                apWeightC a (q₁ * q₂) ((∏ i : Fin r, p i) * m)‖) =
      ∑ k ∈ Kgrid,
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ p ∈ (dyadicBox (fun i => (2 : ℝ) ^ (k i) * z1Param x ε)).filter
                (fun p => (∀ i, (p i).Prime) ∧ ∀ c ∈ constraints, c.holds p),
              ∑ m ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun m => (∏ i : Fin r, p i) * m ∈ Finset.Icc L U ∧ IsRoughGt (z1Param x ε) m),
                apWeightC a (q₁ * q₂) ((∏ i : Fin r, p i) * m)‖ := by
    calc _ = ∑ q₁ ∈ _, ∑ k ∈ Kgrid, ∑ q₂ ∈ _, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  have hCard : (Kgrid.card : ℝ) ≤ (4 : ℝ) ^ r * (Real.log x) ^ r := by
    have hc : Kgrid.card = Kx ^ r := by simp [Kgrid, Fintype.card_piFinset]
    rw [hc, Nat.cast_pow, ← mul_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg Kx) (dec_nat_log2_add_one_le hx16) r
  calc _ ≤ ∑ k ∈ Kgrid, (C_box * x / (Real.log x) ^ (A + (r : ℝ))) :=
        (hTri.trans_eq hSw).trans (Finset.sum_le_sum hEachK)
    _ = (Kgrid.card : ℝ) * (C_box * x / (Real.log x) ^ (A + (r : ℝ))) := by simp
    _ ≤ ((4 : ℝ) ^ r * (Real.log x) ^ r) * (C_box * x / (Real.log x) ^ (A + (r : ℝ))) :=
        mul_le_mul_of_nonneg_right hCard (div_nonneg (mul_nonneg hCboxNn hxPos.le) (Real.rpow_nonneg hlogPos.le _))
    _ = ((4 : ℝ) ^ r * C_box) * x / (Real.log x) ^ A := by
        rw [Real.rpow_add hlogPos, Real.rpow_natCast]
        field_simp [(Real.rpow_pos_of_pos hlogPos A).ne', (pow_pos hlogPos r).ne']

lemma h5Decomposition_internalEps_ten_mul {ε : ℝ} (hε : 0 < ε) :
    internalEps (10 * internalEps ε) = internalEps ε / 10 := by
  have hLe := (internalEps_props hε).2.1
  conv_lhs => rw [internalEps]
  rw [min_eq_left (by linarith only [hLe])]
  ring

lemma h5Decomposition_maynardModuliRegion_mono_eps {x ε ε_lo Q₁ Q₂ : ℝ} (hx1 : 1 ≤ x)
    (hle : ε_lo ≤ ε) (hReg : MaynardModuliRegion x ε Q₁ Q₂) :
    MaynardModuliRegion x ε_lo Q₁ Q₂ :=
  ⟨hReg.1, hReg.2.1,
   hReg.2.2.1.trans_le (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hle])),
   hReg.2.2.2.1.trans_le (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hle])),
   hReg.2.2.2.2.trans_le (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hle]))⟩

structure h5Decomposition_DecCutoffProps (x ε : ℝ) : Prop where
  hx20 : 20 ≤ x
  hZ1_ge2 : 2 ≤ ⌊z1Param x ε⌋₊ + 1
  hZ1_le_Z2 : ⌊z1Param x ε⌋₊ + 1 ≤ ⌊x ^ ((3 : ℝ) / 7 + (2 : ℝ) / 5 * internalEps ε)⌋₊ + 1
  hZ2_le_Ztop : ⌊x ^ ((3 : ℝ) / 7 + (2 : ℝ) / 5 * internalEps ε)⌋₊ + 1 ≤ ⌊2 * Real.sqrt x⌋₊ + 1
  hZ2_le_x : ⌊x ^ ((3 : ℝ) / 7 + (2 : ℝ) / 5 * internalEps ε)⌋₊ + 1 ≤ ⌊x⌋₊
  hz2_sq_lt_qtr : (x ^ ((3 : ℝ) / 7 + (2 : ℝ) / 5 * internalEps ε)) ^ 2 < x / 4
  hz2_sqrt_lt_qtr : x ^ ((3 : ℝ) / 7 + (2 : ℝ) / 5 * internalEps ε) * x ^ ((1 : ℝ) / 2) < x / 4
  hx_lt_z2_cube : x < (x ^ ((3 : ℝ) / 7 + (2 : ℝ) / 5 * internalEps ε)) ^ 3
  hx_lt_z2_z1_4 : x < x ^ ((3 : ℝ) / 7 + (2 : ℝ) / 5 * internalEps ε) * (z1Param x ε) ^ 4
  hx_lt_z3_sqrt : x < x ^ ((4 : ℝ) / 7 - (2 : ℝ) / 5 * internalEps ε) * x ^ ((1 : ℝ) / 2)
  hx_lt_z3_z1_3 : x < x ^ ((4 : ℝ) / 7 - (2 : ℝ) / 5 * internalEps ε) * (z1Param x ε) ^ 3
  hx_lt_z1_7 : x < (z1Param x ε) ^ 7
  hz1_sq_z2_lt_x : (z1Param x ε + 1) ^ 2 * x ^ ((3 : ℝ) / 7 + (2 : ℝ) / 5 * internalEps ε) < x
  htwo_sqrt_le_z3lo : 2 * Real.sqrt x ≤ z3Param x (10 * internalEps ε)
  hfour_z2lo_le_z2 : 4 * z2Param x (10 * internalEps ε) ≤ x ^ ((3 : ℝ) / 7 + (2 : ℝ) / 5 * internalEps ε)
  hz2_ge1 : 1 ≤ x ^ ((3 : ℝ) / 7 + (2 : ℝ) / 5 * internalEps ε)
  hz1_ge1 : 1 ≤ z1Param x ε
  hz2_le_z3 : x ^ ((3 : ℝ) / 7 + (2 : ℝ) / 5 * internalEps ε) ≤ x ^ ((4 : ℝ) / 7 - (2 : ℝ) / 5 * internalEps ε)
  htwo_sqrt_lt_qtr : 2 * Real.sqrt x < x / 4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma h5Decomposition_dec_cutoffs_eventually {ε : ℝ} (hε : 0 < ε) :
    ∃ x_par : ℝ, 20 ≤ x_par ∧ ∀ x : ℝ, x_par ≤ x → h5Decomposition_DecCutoffProps x ε := by
  let ε₁ : ℝ := internalEps ε
  obtain ⟨hε1Pos, hε1Le, _⟩ := internalEps_props hε
  have hEv : ∀ᶠ x : ℝ in atTop,
      (100 : ℝ) ≤ x ∧
      (4 : ℝ) ≤ x ^ (ε₁ / 10) ∧
      (4 : ℝ) < x ^ ((1 : ℝ) / 14 - (2 : ℝ) / 5 * ε₁) ∧
      (4 : ℝ) < x ^ ((1 : ℝ) / 7 - (4 : ℝ) / 5 * ε₁) ∧
      (4 : ℝ) < x ^ ((2 : ℝ) / 7 - (52 : ℝ) / 5 * ε₁) ∧
      (2 : ℝ) ≤ x ^ ((1 : ℝ) / 14 - (3 : ℝ) / 10 * ε₁) ∧
      (2 : ℝ) ≤ x ^ ((1 : ℝ) / 7) ∧
      (2 : ℝ) < x ^ ((1 : ℝ) / 2 - (3 : ℝ) / 7 - (2 : ℝ) / 5 * ε₁) := by
    have h1 := eventually_ge_atTop (100 : ℝ)
    have h2 := (tendsto_rpow_atTop (by positivity : 0 < ε₁ / 10)).eventually_ge_atTop (4 : ℝ)
    have h3 := (tendsto_rpow_atTop (by linarith only [hε1Le] : (0 : ℝ) < 1 / 14 - 2 / 5 * ε₁)).eventually_gt_atTop (4 : ℝ)
    have h4 := (tendsto_rpow_atTop (by linarith only [hε1Le] : (0 : ℝ) < 1 / 7 - 4 / 5 * ε₁)).eventually_gt_atTop (4 : ℝ)
    have h5 := (tendsto_rpow_atTop (by linarith only [hε1Le] : (0 : ℝ) < 2 / 7 - 52 / 5 * ε₁)).eventually_gt_atTop (4 : ℝ)
    have h6 := (tendsto_rpow_atTop (by linarith only [hε1Le] : (0 : ℝ) < 1 / 14 - 3 / 10 * ε₁)).eventually_ge_atTop (2 : ℝ)
    have h7 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 7)).eventually_ge_atTop (2 : ℝ)
    have h8 := (tendsto_rpow_atTop (by linarith only [hε1Le] : (0 : ℝ) < 1 / 2 - 3 / 7 - 2 / 5 * ε₁)).eventually_gt_atTop (2 : ℝ)
    filter_upwards [h1, h2, h3, h4, h5, h6, h7, h8] with x a1 a2 a3 a4 a5 a6 a7 a8
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
  obtain ⟨x₀, hx0⟩ := eventually_atTop.mp hEv
  refine ⟨max 20 x₀, le_max_left _ _, fun x hx => ?_⟩
  obtain ⟨hx100, h4_e10, h4_114, h4_17, h4_27, h2_114, h2_17, _h2_gap⟩ := hx0 x ((le_max_right _ _).trans hx)
  have hx20 : (20 : ℝ) ≤ x := by linarith only [hx100]
  have hxPos : 0 < x := by linarith only [hx20]
  have hx1 : 1 < x := by linarith only [hx20]
  have hz1_ge2 : 2 ≤ z1Param x ε := h2_17.trans (Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith only [hε1Pos]))
  have hz1_ge1 : 1 ≤ z1Param x ε := by linarith only [hz1_ge2]
  have hz2_ge1 : 1 ≤ x ^ ((3 : ℝ) / 7 + (2 : ℝ) / 5 * ε₁) := Real.one_le_rpow hx1.le (by positivity)
  have hZ1_le_Z2 : ⌊z1Param x ε⌋₊ + 1 ≤ ⌊x ^ ((3 : ℝ) / 7 + (2 : ℝ) / 5 * ε₁)⌋₊ + 1 :=
    Nat.succ_le_succ (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith only [hε1Le])))
  have hz2_lt_2sqrt : x ^ ((3 : ℝ) / 7 + (2 : ℝ) / 5 * ε₁) ≤ 2 * Real.sqrt x := by
    rw [Real.sqrt_eq_rpow]
    calc x ^ ((3 : ℝ) / 7 + (2 : ℝ) / 5 * ε₁)
        ≤ 1 * x ^ ((1 : ℝ) / 2) := by rw [one_mul]; exact Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith only [hε1Le])
      _ ≤ 2 * x ^ ((1 : ℝ) / 2) := by linarith only [Real.rpow_pos_of_pos hxPos ((1 : ℝ) / 2)]
  have hZ2_le_x : ⌊x ^ ((3 : ℝ) / 7 + (2 : ℝ) / 5 * ε₁)⌋₊ + 1 ≤ ⌊x⌋₊ := by
    have h1 : x ^ ((3 : ℝ) / 7 + (2 : ℝ) / 5 * ε₁) + 1 ≤ x := by
      have hsq : x ^ ((3 : ℝ) / 7 + (2 : ℝ) / 5 * ε₁) ≤ x / 2 := by
        have h1' : x ^ ((3 : ℝ) / 7 + (2 : ℝ) / 5 * ε₁) * 2 ≤ x := by
          calc x ^ ((3 : ℝ) / 7 + (2 : ℝ) / 5 * ε₁) * 2
              ≤ x ^ ((3 : ℝ) / 7 + (2 : ℝ) / 5 * ε₁) * x ^ ((1 : ℝ) / 7) := mul_le_mul_of_nonneg_left h2_17 (by positivity)
            _ = x ^ ((4 : ℝ) / 7 + (2 : ℝ) / 5 * ε₁) := by rw [← Real.rpow_add hxPos]; congr 1; ring
            _ ≤ x := (Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith only [hε1Le])).trans_eq (Real.rpow_one x)
        linarith only [h1']
      linarith only [hsq, hx20]
    refine Nat.le_floor ?_; push_cast; linarith only [Nat.floor_le (by positivity : 0 ≤ x ^ ((3 : ℝ) / 7 + (2 : ℝ) / 5 * ε₁)), h1]
  have hz2_sq_lt_qtr : (x ^ ((3 : ℝ) / 7 + (2 : ℝ) / 5 * ε₁)) ^ 2 < x / 4 := by
    have h1 : 4 * (x ^ ((3 : ℝ) / 7 + (2 : ℝ) / 5 * ε₁)) ^ 2 < x := by
      calc 4 * (x ^ ((3 : ℝ) / 7 + (2 : ℝ) / 5 * ε₁)) ^ 2
          < x ^ ((1 : ℝ) / 7 - (4 : ℝ) / 5 * ε₁) * (x ^ ((3 : ℝ) / 7 + (2 : ℝ) / 5 * ε₁)) ^ 2 :=
            mul_lt_mul_of_pos_right h4_17 (by positivity)
        _ = x ^ ((1 : ℝ) / 7 - (4 : ℝ) / 5 * ε₁) * x ^ (2 * ((3 : ℝ) / 7 + (2 : ℝ) / 5 * ε₁)) := by
            rw [← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hxPos.le]; push_cast; ring_nf
        _ = x := by rw [← Real.rpow_add hxPos, show (1 : ℝ) / 7 - 4 / 5 * ε₁ + 2 * (3 / 7 + 2 / 5 * ε₁) = 1 by ring, Real.rpow_one]
    linarith only [h1]
  have hz2_sqrt_lt_qtr : x ^ ((3 : ℝ) / 7 + (2 : ℝ) / 5 * ε₁) * x ^ ((1 : ℝ) / 2) < x / 4 := by
    have h1 : 4 * (x ^ ((3 : ℝ) / 7 + (2 : ℝ) / 5 * ε₁) * x ^ ((1 : ℝ) / 2)) < x := by
      calc 4 * (x ^ ((3 : ℝ) / 7 + (2 : ℝ) / 5 * ε₁) * x ^ ((1 : ℝ) / 2))
          < x ^ ((1 : ℝ) / 14 - (2 : ℝ) / 5 * ε₁) * (x ^ ((3 : ℝ) / 7 + (2 : ℝ) / 5 * ε₁) * x ^ ((1 : ℝ) / 2)) :=
            mul_lt_mul_of_pos_right h4_114 (by positivity)
        _ = x := by
            rw [← mul_assoc, ← Real.rpow_add hxPos, ← Real.rpow_add hxPos,
              show (1 : ℝ) / 14 - 2 / 5 * ε₁ + (3 / 7 + 2 / 5 * ε₁) + 1 / 2 = 1 by ring, Real.rpow_one]
    linarith only [h1]
  have hx_lt_z2_cube : x < (x ^ ((3 : ℝ) / 7 + (2 : ℝ) / 5 * ε₁)) ^ 3 := by
    rw [← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hxPos.le]
    conv_lhs => rw [← Real.rpow_one x]
    exact Real.rpow_lt_rpow_of_exponent_lt hx1 (by push_cast; linarith only [hε1Pos])
  have hx_lt_z2_z1_4 : x < x ^ ((3 : ℝ) / 7 + (2 : ℝ) / 5 * ε₁) * (z1Param x ε) ^ 4 := by
    dsimp [z1Param]; rw [← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hxPos.le, ← Real.rpow_add hxPos]
    conv_lhs => rw [← Real.rpow_one x]
    exact Real.rpow_lt_rpow_of_exponent_lt hx1 (by push_cast; linarith only [hε1Pos])
  have hx_lt_z3_sqrt : x < x ^ ((4 : ℝ) / 7 - (2 : ℝ) / 5 * ε₁) * x ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_add hxPos]
    conv_lhs => rw [← Real.rpow_one x]
    exact Real.rpow_lt_rpow_of_exponent_lt hx1 (by linarith only [hε1Le])
  have hx_lt_z3_z1_3 : x < x ^ ((4 : ℝ) / 7 - (2 : ℝ) / 5 * ε₁) * (z1Param x ε) ^ 3 := by
    dsimp [z1Param]; rw [← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hxPos.le, ← Real.rpow_add hxPos]
    conv_lhs => rw [← Real.rpow_one x]
    exact Real.rpow_lt_rpow_of_exponent_lt hx1 (by push_cast; linarith only [hε1Pos])
  have hx_lt_z1_7 : x < (z1Param x ε) ^ 7 := by
    dsimp [z1Param]; rw [← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hxPos.le]
    conv_lhs => rw [← Real.rpow_one x]
    exact Real.rpow_lt_rpow_of_exponent_lt hx1 (by push_cast; linarith only [hε1Pos])
  have hz1_sq_z2_lt_x : (z1Param x ε + 1) ^ 2 * x ^ ((3 : ℝ) / 7 + (2 : ℝ) / 5 * ε₁) < x := by
    have hle2z1 : z1Param x ε + 1 ≤ 2 * z1Param x ε := by linarith only [hz1_ge1]
    calc (z1Param x ε + 1) ^ 2 * x ^ ((3 : ℝ) / 7 + (2 : ℝ) / 5 * ε₁)
        ≤ (2 * z1Param x ε) ^ 2 * x ^ ((3 : ℝ) / 7 + (2 : ℝ) / 5 * ε₁) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith only [hz1_ge1]) hle2z1 2) (by positivity)
      _ = 4 * ((z1Param x ε) ^ 2 * x ^ ((3 : ℝ) / 7 + (2 : ℝ) / 5 * ε₁)) := by ring
      _ < x ^ ((2 : ℝ) / 7 - (52 : ℝ) / 5 * ε₁) * ((z1Param x ε) ^ 2 * x ^ ((3 : ℝ) / 7 + (2 : ℝ) / 5 * ε₁)) :=
          mul_lt_mul_of_pos_right h4_27 (by positivity)
      _ = x := by
          dsimp [z1Param]
          rw [← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hxPos.le, ← Real.rpow_add hxPos, ← Real.rpow_add hxPos]
          have hExp : (2 : ℝ) / 7 - 52 / 5 * ε₁ + (((1 : ℝ) / 7 + 5 * ε₁) * ((2 : ℕ) : ℝ) + (3 / 7 + 2 / 5 * ε₁)) = 1 := by
            push_cast; ring
          rw [hExp, Real.rpow_one]
  have htwo_sqrt_le_z3lo : 2 * Real.sqrt x ≤ z3Param x (10 * ε₁) := by
    dsimp [z3Param]; rw [h5Decomposition_internalEps_ten_mul hε, Real.sqrt_eq_rpow]
    calc 2 * x ^ ((1 : ℝ) / 2)
        ≤ x ^ ((1 : ℝ) / 14 - (3 : ℝ) / 10 * ε₁) * x ^ ((1 : ℝ) / 2) := mul_le_mul_of_nonneg_right h2_114 (by positivity)
      _ = x ^ ((4 : ℝ) / 7 - 3 * (ε₁ / 10)) := by rw [← Real.rpow_add hxPos]; congr 1; ring
  have hfour_z2lo_le_z2 : 4 * z2Param x (10 * ε₁) ≤ x ^ ((3 : ℝ) / 7 + (2 : ℝ) / 5 * ε₁) := by
    dsimp [z2Param]; rw [h5Decomposition_internalEps_ten_mul hε]
    calc 4 * x ^ ((3 : ℝ) / 7 + 3 * (ε₁ / 10))
        ≤ x ^ (ε₁ / 10) * x ^ ((3 : ℝ) / 7 + 3 * (ε₁ / 10)) := mul_le_mul_of_nonneg_right h4_e10 (by positivity)
      _ = x ^ ((3 : ℝ) / 7 + (2 : ℝ) / 5 * ε₁) := by rw [← Real.rpow_add hxPos]; congr 1; ring
  have hz2_le_z3 : x ^ ((3 : ℝ) / 7 + (2 : ℝ) / 5 * ε₁) ≤ x ^ ((4 : ℝ) / 7 - (2 : ℝ) / 5 * ε₁) :=
    Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith only [hε1Le])
  have htwo_sqrt_lt_qtr : 2 * Real.sqrt x < x / 4 := by
    have h1 : (8 : ℝ) < Real.sqrt x := by
      have hsq : (8 : ℝ) ^ 2 < x := by linarith only [hx100]
      have := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ (8 : ℝ) ^ 2) hsq
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)] at this
    have h2 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hxPos.le
    nlinarith only [h1, h2, Real.sqrt_nonneg x]
  exact ⟨hx20, by have : 2 ≤ ⌊z1Param x ε⌋₊ := Nat.le_floor hz1_ge2; omega,
    hZ1_le_Z2, Nat.succ_le_succ (Nat.floor_mono hz2_lt_2sqrt), hZ2_le_x,
    hz2_sq_lt_qtr, hz2_sqrt_lt_qtr, hx_lt_z2_cube, hx_lt_z2_z1_4, hx_lt_z3_sqrt, hx_lt_z3_z1_3,
    hx_lt_z1_7, hz1_sq_z2_lt_x, htwo_sqrt_le_z3lo, hfour_z2lo_le_z2, hz2_ge1, hz1_ge1,
    hz2_le_z3, htwo_sqrt_lt_qtr⟩

private lemma dec_prod_le_prod_nn {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.prod_cons]
      exact mul_le_mul (hfg a (Finset.mem_cons_self a s))
        (ih (fun i hi => hf i (Finset.mem_cons_of_mem hi)) (fun i hi => hfg i (Finset.mem_cons_of_mem hi)))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_cons_of_mem hi))
        ((hf a (Finset.mem_cons_self a s)).trans (hfg a (Finset.mem_cons_self a s)))

lemma h5Decomposition_dec_prime_box_prod_bounds {J : ℕ} {x : ℝ} {L U : ℕ} {P : Fin J → ℝ} {n₀ : Fin J → ℕ}
    (hx20 : 20 ≤ x) (hL : ⌊x / 2⌋₊ ≤ L) (hU : U ≤ ⌊x⌋₊)
    (hP1 : ∀ i : Fin J, 1 ≤ P i) (hn0Box : n₀ ∈ dyadicBox P)
    (hProdL : L ≤ ∏ i : Fin J, n₀ i) (hProdU : (∏ i : Fin J, n₀ i) ≤ U) :
    (∀ i : Fin J, P i < (n₀ i : ℝ) ∧ (n₀ i : ℝ) ≤ 2 * P i) ∧
    (1 / (4 * (2 : ℝ) ^ J)) * x ≤ (∏ i : Fin J, P i) ∧
    (∏ i : Fin J, P i) ≤ x := by
  have hCoord : ∀ i : Fin J, P i < (n₀ i : ℝ) ∧ (n₀ i : ℝ) ≤ 2 * P i := fun i => by
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hn0Box i)
    refine ⟨?_, (Nat.cast_le.mpr hhi).trans (Nat.floor_le (by linarith only [hP1 i]))⟩
    have h1 : (⌊P i⌋₊ : ℝ) + 1 ≤ (n₀ i : ℝ) := by exact_mod_cast hlo
    linarith only [h1, Nat.lt_floor_add_one (P i)]
  have hLgtQtr : x / 4 ≤ (L : ℝ) := by
    have h1 : x / 2 - 1 < (⌊x / 2⌋₊ : ℝ) := by linarith only [Nat.lt_floor_add_one (x / 2)]
    have h2 : (⌊x / 2⌋₊ : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hL
    linarith only [h1, h2, hx20]
  have hUleX : (U : ℝ) ≤ x := (Nat.cast_le.mpr hU).trans (Nat.floor_le (by linarith only [hx20]))
  have hPprodLe : (∏ i : Fin J, P i) ≤ ((∏ i : Fin J, n₀ i : ℕ) : ℝ) := by
    rw [Nat.cast_prod]
    exact dec_prod_le_prod_nn Finset.univ (fun i _ => by linarith only [hP1 i]) (fun i _ => (hCoord i).1.le)
  have hNprodLe : ((∏ i : Fin J, n₀ i : ℕ) : ℝ) ≤ (2 : ℝ) ^ J * (∏ i : Fin J, P i) := by
    rw [Nat.cast_prod]
    calc (∏ i : Fin J, (n₀ i : ℝ)) ≤ ∏ i : Fin J, (2 * P i) :=
          dec_prod_le_prod_nn Finset.univ (fun i _ => Nat.cast_nonneg _) (fun i _ => (hCoord i).2)
      _ = (∏ _i : Fin J, (2 : ℝ)) * (∏ i : Fin J, P i) := Finset.prod_mul_distrib
      _ = (2 : ℝ) ^ J * (∏ i : Fin J, P i) := by simp
  refine ⟨hCoord, ?_, hPprodLe.trans ((Nat.cast_le.mpr hProdU).trans hUleX)⟩
  have hQtrLe : x / 4 ≤ (2 : ℝ) ^ J * (∏ i : Fin J, P i) :=
    hLgtQtr.trans ((Nat.cast_le.mpr hProdL).trans hNprodLe)
  have h2Jpos : (0 : ℝ) < (2 : ℝ) ^ J := by positivity
  rw [show (1 : ℝ) / (4 * (2 : ℝ) ^ J) * x = (x / 4) / (2 : ℝ) ^ J by ring, div_le_iff₀ h2Jpos, mul_comm]
  exact hQtrLe

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma h5Decomposition_maynard_sec4_buchstab_sieve_identity
    {x ε : ℝ} {L U : ℕ} (hP : h5Decomposition_DecCutoffProps x ε)
    (hL : ⌊x / 2⌋₊ ≤ L) (hU : U ≤ ⌊x⌋₊) (w : ℕ → ℂ) :
    let z₂ : ℝ := x ^ ((3 : ℝ) / 7 + (2 : ℝ) / 5 * internalEps ε)
    let z₃ : ℝ := x ^ ((4 : ℝ) / 7 - (2 : ℝ) / 5 * internalEps ε)
    let Z₁ : ℕ := ⌊z1Param x ε⌋₊ + 1
    let Z₂ : ℕ := ⌊z₂⌋₊ + 1
    let Z_top : ℕ := ⌊2 * Real.sqrt x⌋₊ + 1
    let P_mid := (Finset.Ico Z₁ Z₂).filter Nat.Prime
    let P_hi := (Finset.Ico Z₂ Z_top).filter Nat.Prime
    let PR := (P_mid ×ˢ P_mid).filter (fun pr => pr.2 < pr.1 ∧ (pr.1 : ℝ) * (pr.2 : ℝ) ^ 2 ≤ x)
    let PR₁ := PR.filter (fun pr => (pr.1 : ℝ) * (pr.2 : ℝ) ≤ z₂)
    let PR₂ := PR.filter (fun pr => z₂ < (pr.1 : ℝ) * (pr.2 : ℝ) ∧ (pr.1 : ℝ) * (pr.2 : ℝ) ≤ z₃)
    let PR₃ := PR.filter (fun pr => z₃ < (pr.1 : ℝ) * (pr.2 : ℝ) ∧ (pr.2 : ℝ) ≤ x ^ ((1 : ℝ) / 4))
    let PR₄ := PR.filter (fun pr => z₃ < (pr.1 : ℝ) * (pr.2 : ℝ) ∧ x ^ ((1 : ℝ) / 4) < (pr.2 : ℝ))
    (∑ p ∈ (Finset.Icc L U).filter Nat.Prime, w p) =
      sieveSGe L U 1 Z₁ w -
      (∑ p ∈ P_hi, sieveSGe L U p p w) -
      (∑ p ∈ P_mid, sieveSGe L U p Z₁ w) +
      (∑ pr ∈ PR₂, sieveSGe L U (pr.1 * pr.2) pr.2 w) +
      (∑ pr ∈ PR₄, sieveSGe L U (pr.1 * pr.2) pr.2 w) +
      (∑ pr ∈ PR₃, sieveSGe L U (pr.1 * pr.2) Z₁ w) -
      (∑ pr ∈ PR₃, ∑ s ∈ (Finset.Ico Z₁ pr.2).filter Nat.Prime, sieveSGe L U (pr.1 * pr.2 * s) s w) +
      (∑ pr ∈ PR₁, sieveSGe L U (pr.1 * pr.2) Z₁ w) -
      (∑ pr ∈ PR₁, ∑ s ∈ (Finset.Ico Z₁ pr.2).filter Nat.Prime, sieveSGe L U (pr.1 * pr.2 * s) Z₁ w) +
      (∑ pr ∈ PR₁, ∑ s ∈ (Finset.Ico Z₁ pr.2).filter Nat.Prime,
        ∑ t ∈ (Finset.Ico Z₁ s).filter Nat.Prime, sieveSGe L U (pr.1 * pr.2 * s * t) t w) := by
  intro z₂ z₃ Z₁ Z₂ Z_top P_mid P_hi PR PR₁ PR₂ PR₃ PR₄
  have hxPos : 0 < x := by linarith only [hP.hx20]
  have hUleX : (U : ℝ) ≤ x := (Nat.cast_le.mpr hU).trans (Nat.floor_le hxPos.le)
  have hLgtQtr : x / 4 ≤ (L : ℝ) := by
    have h1 : x / 2 - 1 < (⌊x / 2⌋₊ : ℝ) := by linarith only [Nat.lt_floor_add_one (x / 2)]
    linarith only [h1, (Nat.cast_le.mpr hL : (⌊x / 2⌋₊ : ℝ) ≤ (L : ℝ)), hP.hx20]

  rw [← sieveSGe_top_eq_primes hP.hx20 hL hU w,
    sieveSGe_buchstab hP.hZ1_ge2 (hP.hZ1_le_Z2.trans hP.hZ2_le_Ztop) le_rfl w]
  have hSplitTop :
      (∑ p ∈ (Finset.Ico Z₁ Z_top).filter Nat.Prime, sieveSGe L U (1 * p) p w) =
      (∑ p ∈ P_hi, sieveSGe L U p p w) + (∑ p ∈ P_mid, sieveSGe L U p p w) := by
    have hIco : Finset.Ico Z₁ Z_top = Finset.Ico Z₁ Z₂ ∪ Finset.Ico Z₂ Z_top :=
      (Finset.Ico_union_Ico_eq_Ico hP.hZ1_le_Z2 hP.hZ2_le_Ztop).symm
    have hDisj : Disjoint P_mid P_hi :=
      Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        (Finset.Ico_disjoint_Ico_consecutive Z₁ Z₂ Z_top)
    rw [hIco, Finset.filter_union, Finset.sum_union hDisj, add_comm]
    congr 1 <;> exact Finset.sum_congr rfl fun p _ => by rw [one_mul]
  rw [hSplitTop]

  have hMidExpand :
      (∑ p ∈ P_mid, sieveSGe L U p p w) =
      (∑ p ∈ P_mid, sieveSGe L U p Z₁ w) - (∑ pr ∈ PR, sieveSGe L U (pr.1 * pr.2) pr.2 w) := by
    have hEachP : ∀ p ∈ P_mid,
        sieveSGe L U p p w =
        sieveSGe L U p Z₁ w -
        ∑ r ∈ P_mid.filter (fun r => r < p ∧ (p : ℝ) * (r : ℝ) ^ 2 ≤ x), sieveSGe L U (p * r) r w := fun p hp => by
      obtain ⟨hpIco, hpPr⟩ := Finset.mem_filter.mp hp
      have hpLeZ2 : (p : ℝ) ≤ z₂ := by
        have h1 : p ≤ ⌊z₂⌋₊ := by have := (Finset.mem_Ico.mp hpIco).2; dsimp [Z₂] at this; omega
        exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by linarith only [hP.hz2_ge1]))
      have hp2LtL : p ^ 2 < L := by
        have h1 : ((p ^ 2 : ℕ) : ℝ) < (L : ℝ) := by
          push_cast
          exact ((pow_le_pow_left₀ (Nat.cast_nonneg p) hpLeZ2 2).trans_lt hP.hz2_sq_lt_qtr).trans_le hLgtQtr
        exact_mod_cast h1
      have hZ1leSqrt : Z₁ ≤ ⌊Real.sqrt (x / (p : ℝ))⌋₊ + 1 := by
        have hZ1lt : (Z₁ : ℝ) < Real.sqrt (x / (p : ℝ)) := by
          have h1 : (Z₁ : ℝ) ≤ z1Param x ε + 1 := by
            dsimp [Z₁]; push_cast; linarith only [Nat.floor_le (by linarith only [hP.hz1_ge1] : 0 ≤ z1Param x ε)]
          have hsq : (Z₁ : ℝ) ^ 2 < x / (p : ℝ) := by
            rw [lt_div_iff₀ (by exact_mod_cast hpPr.pos : (0 : ℝ) < (p : ℝ))]
            calc (Z₁ : ℝ) ^ 2 * (p : ℝ) ≤ (z1Param x ε + 1) ^ 2 * z₂ :=
                  mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2) hpLeZ2 (Nat.cast_nonneg _) (by positivity)
              _ < x := hP.hz1_sq_z2_lt_x
          have h2 := Real.sqrt_lt_sqrt (by positivity) hsq
          rwa [Real.sqrt_sq (Nat.cast_nonneg Z₁)] at h2
        have h2 : Z₁ ≤ ⌊Real.sqrt (x / (p : ℝ))⌋₊ := Nat.le_floor hZ1lt.le
        omega
      have hZ1leMin : Z₁ ≤ min p (⌊Real.sqrt (x / (p : ℝ))⌋₊ + 1) :=
        le_min (Finset.mem_Ico.mp hpIco).1 hZ1leSqrt
      rw [sieveSGe_shrink_cutoff hxPos hpPr.pos hp2LtL hUleX w,
        sieveSGe_buchstab hP.hZ1_ge2 hZ1leMin hpPr.pos w]
      refine congrArg₂ Sub.sub rfl (Finset.sum_congr ?_ fun _ _ => rfl)
      ext r; simp only [P_mid, Finset.mem_filter, Finset.mem_Ico, lt_min_iff]
      constructor
      · rintro ⟨⟨hrZ1, hrLtP, hrLtS⟩, hrPr⟩
        have hrLeS : (r : ℝ) ≤ Real.sqrt (x / (p : ℝ)) := by
          have h1 : r ≤ ⌊Real.sqrt (x / (p : ℝ))⌋₊ := by omega
          exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (Real.sqrt_nonneg _))
        have hPR2 : (p : ℝ) * (r : ℝ) ^ 2 ≤ x := by
          have h1 : (r : ℝ) ^ 2 ≤ x / (p : ℝ) := by
            have := pow_le_pow_left₀ (Nat.cast_nonneg r) hrLeS 2
            rwa [Real.sq_sqrt (div_nonneg hxPos.le (Nat.cast_nonneg p))] at this
          have h2 := (le_div_iff₀ (by exact_mod_cast hpPr.pos : (0 : ℝ) < (p : ℝ))).mp h1
          linarith only [h2]
        exact ⟨⟨⟨hrZ1, hrLtP.trans (Finset.mem_Ico.mp hpIco).2⟩, hrPr⟩, hrLtP, hPR2⟩
      · rintro ⟨⟨⟨hrZ1, _⟩, hrPr⟩, hrLtP, hPR2⟩
        have hrLeS : (r : ℝ) ≤ Real.sqrt (x / (p : ℝ)) := by
          rw [Real.le_sqrt (Nat.cast_nonneg r) (div_nonneg hxPos.le (Nat.cast_nonneg p)),
            le_div_iff₀ (by exact_mod_cast hpPr.pos : (0 : ℝ) < (p : ℝ))]
          linarith only [hPR2]
        have hrLeFl : r ≤ ⌊Real.sqrt (x / (p : ℝ))⌋₊ := Nat.le_floor hrLeS
        exact ⟨⟨hrZ1, hrLtP, by omega⟩, hrPr⟩
    rw [Finset.sum_congr rfl hEachP, Finset.sum_sub_distrib]
    refine congrArg₂ Sub.sub rfl ?_
    symm
    rw [Finset.sum_filter, Finset.sum_product]
    exact Finset.sum_congr rfl fun p _ => (Finset.sum_filter _ _).symm

  have hPR4 :
      (∑ pr ∈ PR, sieveSGe L U (pr.1 * pr.2) pr.2 w) =
      (∑ pr ∈ PR₁, sieveSGe L U (pr.1 * pr.2) pr.2 w) +
      (∑ pr ∈ PR₂, sieveSGe L U (pr.1 * pr.2) pr.2 w) +
      (∑ pr ∈ PR₃, sieveSGe L U (pr.1 * pr.2) pr.2 w) +
      (∑ pr ∈ PR₄, sieveSGe L U (pr.1 * pr.2) pr.2 w) := by
    have h1 : (∑ pr ∈ PR, sieveSGe L U (pr.1 * pr.2) pr.2 w) =
        (∑ pr ∈ PR₁, sieveSGe L U (pr.1 * pr.2) pr.2 w) +
        (∑ pr ∈ PR.filter (fun pr => z₂ < (pr.1 : ℝ) * (pr.2 : ℝ)), sieveSGe L U (pr.1 * pr.2) pr.2 w) := by
      have h := (Finset.sum_filter_add_sum_filter_not PR (fun pr => (pr.1 : ℝ) * (pr.2 : ℝ) ≤ z₂)
        (fun pr => sieveSGe L U (pr.1 * pr.2) pr.2 w)).symm
      rw [h]; refine congrArg₂ HAdd.hAdd rfl (Finset.sum_congr ?_ fun _ _ => rfl)
      ext pr; simp only [Finset.mem_filter, not_le]
    have h2 : (∑ pr ∈ PR.filter (fun pr => z₂ < (pr.1 : ℝ) * (pr.2 : ℝ)), sieveSGe L U (pr.1 * pr.2) pr.2 w) =
        (∑ pr ∈ PR₂, sieveSGe L U (pr.1 * pr.2) pr.2 w) +
        (∑ pr ∈ PR.filter (fun pr => z₃ < (pr.1 : ℝ) * (pr.2 : ℝ)), sieveSGe L U (pr.1 * pr.2) pr.2 w) := by
      have h := (Finset.sum_filter_add_sum_filter_not (PR.filter (fun pr => z₂ < (pr.1 : ℝ) * (pr.2 : ℝ)))
        (fun pr => (pr.1 : ℝ) * (pr.2 : ℝ) ≤ z₃) (fun pr => sieveSGe L U (pr.1 * pr.2) pr.2 w)).symm
      rw [h]; refine congrArg₂ HAdd.hAdd (Finset.sum_congr ?_ fun _ _ => rfl) (Finset.sum_congr ?_ fun _ _ => rfl)
      · ext pr; simp only [PR₂, Finset.mem_filter]; tauto
      · ext pr; simp only [Finset.mem_filter, not_le]
        exact ⟨fun ⟨⟨hPR, _⟩, hgt⟩ => ⟨hPR, hgt⟩, fun ⟨hPR, hgt⟩ => ⟨⟨hPR, lt_of_le_of_lt hP.hz2_le_z3 hgt⟩, hgt⟩⟩
    have h3 : (∑ pr ∈ PR.filter (fun pr => z₃ < (pr.1 : ℝ) * (pr.2 : ℝ)), sieveSGe L U (pr.1 * pr.2) pr.2 w) =
        (∑ pr ∈ PR₃, sieveSGe L U (pr.1 * pr.2) pr.2 w) +
        (∑ pr ∈ PR₄, sieveSGe L U (pr.1 * pr.2) pr.2 w) := by
      have h := (Finset.sum_filter_add_sum_filter_not (PR.filter (fun pr => z₃ < (pr.1 : ℝ) * (pr.2 : ℝ)))
        (fun pr => (pr.2 : ℝ) ≤ x ^ ((1 : ℝ) / 4)) (fun pr => sieveSGe L U (pr.1 * pr.2) pr.2 w)).symm
      rw [h]; refine congrArg₂ HAdd.hAdd (Finset.sum_congr ?_ fun _ _ => rfl) (Finset.sum_congr ?_ fun _ _ => rfl)
      · ext pr; simp only [PR₃, Finset.mem_filter]; tauto
      · ext pr; simp only [PR₄, Finset.mem_filter, not_le]; tauto
    rw [h1, h2, h3]; ring

  have hPR3_exp :
      (∑ pr ∈ PR₃, sieveSGe L U (pr.1 * pr.2) pr.2 w) =
      (∑ pr ∈ PR₃, sieveSGe L U (pr.1 * pr.2) Z₁ w) -
      (∑ pr ∈ PR₃, ∑ s ∈ (Finset.Ico Z₁ pr.2).filter Nat.Prime, sieveSGe L U (pr.1 * pr.2 * s) s w) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun pr hpr => ?_
    have hInPR := (Finset.mem_filter.mp hpr).1
    have hInMid := Finset.mem_product.mp (Finset.mem_filter.mp hInPR).1
    have hp1 : 1 ≤ pr.1 := (Finset.mem_filter.mp hInMid.1).2.pos
    have hr1 : 1 ≤ pr.2 := (Finset.mem_filter.mp hInMid.2).2.pos
    have hZ1leR : Z₁ ≤ pr.2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hInMid.2).1).1
    exact sieveSGe_buchstab hP.hZ1_ge2 hZ1leR (Nat.mul_pos hp1 hr1) w
  have hPR1_exp :
      (∑ pr ∈ PR₁, sieveSGe L U (pr.1 * pr.2) pr.2 w) =
      (∑ pr ∈ PR₁, sieveSGe L U (pr.1 * pr.2) Z₁ w) -
      (∑ pr ∈ PR₁, ∑ s ∈ (Finset.Ico Z₁ pr.2).filter Nat.Prime, sieveSGe L U (pr.1 * pr.2 * s) Z₁ w) +
      (∑ pr ∈ PR₁, ∑ s ∈ (Finset.Ico Z₁ pr.2).filter Nat.Prime,
        ∑ t ∈ (Finset.Ico Z₁ s).filter Nat.Prime, sieveSGe L U (pr.1 * pr.2 * s * t) t w) := by
    have hStepA : ∀ pr ∈ PR₁,
        sieveSGe L U (pr.1 * pr.2) pr.2 w =
        sieveSGe L U (pr.1 * pr.2) Z₁ w -
        ((∑ s ∈ (Finset.Ico Z₁ pr.2).filter Nat.Prime, sieveSGe L U (pr.1 * pr.2 * s) Z₁ w) -
         (∑ s ∈ (Finset.Ico Z₁ pr.2).filter Nat.Prime,
           ∑ t ∈ (Finset.Ico Z₁ s).filter Nat.Prime, sieveSGe L U (pr.1 * pr.2 * s * t) t w)) := fun pr hpr => by
      have hInPR := (Finset.mem_filter.mp hpr).1
      have hInMid := Finset.mem_product.mp (Finset.mem_filter.mp hInPR).1
      have hp1 : 1 ≤ pr.1 := (Finset.mem_filter.mp hInMid.1).2.pos
      have hr1 : 1 ≤ pr.2 := (Finset.mem_filter.mp hInMid.2).2.pos
      have hZ1leR : Z₁ ≤ pr.2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hInMid.2).1).1
      rw [sieveSGe_buchstab hP.hZ1_ge2 hZ1leR (Nat.mul_pos hp1 hr1) w]
      refine congrArg₂ Sub.sub rfl ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s hs => ?_
      obtain ⟨hsIco, hsPr⟩ := Finset.mem_filter.mp hs
      exact sieveSGe_buchstab hP.hZ1_ge2 (Finset.mem_Ico.mp hsIco).1 (Nat.mul_pos (Nat.mul_pos hp1 hr1) hsPr.pos) w
    rw [Finset.sum_congr rfl hStepA]
    simp only [Finset.sum_sub_distrib]; ring
  rw [hMidExpand, hPR4, hPR3_exp, hPR1_exp]; ring

end
end MaynardReduction.Deco
