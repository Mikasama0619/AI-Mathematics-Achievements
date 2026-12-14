import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.E2Rational

/-
Section 18. Restricted adaptation of Goldbach 10ed3398bc0117481174ea2782e043bb1e15d31a
(Meredith2328), with Erdos287 vendor arguments from
github.com/Galuisss/erdos-287-lean at 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef,
Apache-2.0, see LICENSE. The raised rational column only, under local namespaces.
No project leaf theorem, no unrelated analytic dependency.
-/

-- Control of unit peaks by signed divisor fibers, from PointwiseRationalMass.
namespace MaynardReduction.TripleSpectrum.Raised.PointwiseRationalMass

open Finset
open MaynardReduction.TripleSpectrum.Raised
open MaynardReduction.TripleSpectrum.Raised.Additive
open Erdos287 Erdos287.ClassicalDI Erdos287.ClassicalDI.IntervalMean
open Erdos287.DIBilinear Erdos287.DIAverage Erdos287.DIMellin
open Erdos287.PairPrimeMoment Erdos287.SpectralProbe.ExchangeBudget
open MaynardReduction.TripleSpectrum.Raised.RationalPhaseMass
open MaynardReduction.TripleSpectrum.Raised.RationalPhaseMass.PhaseFamily

noncomputable section

private theorem eight_pi_exp10_le_pt : 8 * Real.pi * Real.exp 10 ≤ 10 ^ 7 := by
  have he := pow_le_pow_left₀ (Real.exp_nonneg 1) Real.exp_one_lt_three.le 10
  norm_num [Real.exp_one_pow] at he
  calc
    8 * Real.pi * Real.exp 10 ≤ 8 * 4 * 59049 := by
      have := Real.pi_lt_four.le
      gcongr
    _ ≤ 10 ^ 7 := by norm_num

private theorem card_cong_sub_Icc_le {q : ℕ} (hq : 0 < q) (r : ℤ) {B : ℝ} (hB : 0 ≤ B) :
    (((Finset.Icc (-⌊B⌋) ⌊B⌋).filter (fun t : ℤ => (q : ℤ) ∣ (t - r))).card : ℝ) ≤
      2 * B / (q : ℝ) + 1 := by
  let S := (Finset.Icc (-⌊B⌋) ⌊B⌋).filter (fun t : ℤ => (q : ℤ) ∣ (t - r))
  let lo : ℤ := ⌈((-⌊B⌋ - r : ℤ) : ℝ) / (q : ℝ)⌉
  let hi : ℤ := ⌊((⌊B⌋ - r : ℤ) : ℝ) / (q : ℝ)⌋
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hqZ : (q : ℤ) ≠ 0 := by omega
  have hmap : S.card ≤ (Finset.Icc lo hi).card := by
    refine Finset.card_le_card_of_injOn (fun t => (t - r) / (q : ℤ)) ?_ ?_
    · intro t ht
      rw [Finset.mem_coe] at ht
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at ht
      obtain ⟨⟨ht1, ht2⟩, ⟨k, hk⟩⟩ := ht
      have hdiv : (t - r) / (q : ℤ) = k := by
        rw [hk, Int.mul_ediv_cancel_left k hqZ]
      dsimp only
      rw [hdiv, Finset.mem_coe, Finset.mem_Icc]
      have hlo : (-⌊B⌋ - r : ℤ) ≤ (q : ℤ) * k := by omega
      have hhi : (q : ℤ) * k ≤ (⌊B⌋ - r : ℤ) := by omega
      constructor
      · refine Int.ceil_le.mpr ?_
        rw [div_le_iff₀ hqR]
        have : ((-⌊B⌋ - r : ℤ) : ℝ) ≤ ((q : ℤ) * k : ℤ) := by exact_mod_cast hlo
        push_cast at this ⊢
        linarith
      · refine Int.le_floor.mpr ?_
        rw [le_div_iff₀ hqR]
        have : (((q : ℤ) * k : ℤ) : ℝ) ≤ ((⌊B⌋ - r : ℤ) : ℝ) := by exact_mod_cast hhi
        push_cast at this ⊢
        linarith
    · intro t₁ ht₁ t₂ ht₂ heq
      rw [Finset.mem_coe] at ht₁ ht₂
      simp only [S, Finset.mem_filter] at ht₁ ht₂
      obtain ⟨k₁, hk₁⟩ := ht₁.2
      obtain ⟨k₂, hk₂⟩ := ht₂.2
      dsimp only at heq
      rw [hk₁, hk₂, Int.mul_ediv_cancel_left _ hqZ, Int.mul_ediv_cancel_left _ hqZ] at heq
      have : (q : ℤ) * k₁ = (q : ℤ) * k₂ := by rw [heq]
      linarith
  refine (Nat.cast_le.mpr hmap).trans ?_
  by_cases hlh : lo ≤ hi
  · rw [Int.card_Icc]
    have hnn : (0 : ℤ) ≤ hi + 1 - lo := by omega
    have hcast : (((hi + 1 - lo).toNat : ℕ) : ℝ) = (hi : ℝ) - (lo : ℝ) + 1 := by
      have h1 : (((hi + 1 - lo).toNat : ℤ) : ℝ) = ((hi + 1 - lo : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hnn
      push_cast at h1 ⊢
      linarith
    rw [hcast]
    have h1 : ((-⌊B⌋ - r : ℤ) : ℝ) / (q : ℝ) ≤ (lo : ℝ) := Int.le_ceil _
    have h2 : (hi : ℝ) ≤ ((⌊B⌋ - r : ℤ) : ℝ) / (q : ℝ) := Int.floor_le _
    have hfl : (⌊B⌋ : ℝ) ≤ B := Int.floor_le B
    calc
      (hi : ℝ) - (lo : ℝ) + 1
        ≤ ((⌊B⌋ - r : ℤ) : ℝ) / (q : ℝ) - ((-⌊B⌋ - r : ℤ) : ℝ) / (q : ℝ) + 1 := by linarith
      _ = 2 * (⌊B⌋ : ℝ) / (q : ℝ) + 1 := by push_cast; ring
      _ ≤ 2 * B / (q : ℝ) + 1 := by gcongr
  · rw [Finset.Icc_eq_empty hlh, Finset.card_empty, Nat.cast_zero]
    positivity

private theorem harmonic_Icc_le_pt (N : ℕ) (hN : 1 ≤ N) :
    (∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ)) ≤ 1 + Real.log (N : ℝ) := by
  induction N with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · simp
    · have hm : 1 ≤ m + 1 := by omega
      have hsplit : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m + 2 ∉ Finset.Icc 1 (m + 1) := by simp
      rw [hsplit, Finset.sum_insert hnot]
      have hstep : (1 : ℝ) / ((m + 2 : ℕ) : ℝ) ≤ Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) := by
        have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hm2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
        rw [← Real.log_div hm2.ne' hm1.ne']
        have hinv : ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) = 1 - 1 / ((m + 2 : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        have hlog_neg := Real.log_le_sub_one_of_pos (div_pos hm1 hm2)
        have hlog_inv : Real.log (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) =
            -Real.log (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
          rw [Real.log_div hm1.ne' hm2.ne', Real.log_div hm2.ne' hm1.ne']; ring
        rw [hlog_inv, hinv] at hlog_neg
        linarith
      linarith [ih hm]

private theorem natLog2_add_one_le_pt (n : ℕ) (hn : 1 ≤ n) :
    ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ 2 + 2 * Real.log (n : ℝ) := by
  have hpow : (2 : ℕ) ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hpowR : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by exact_mod_cast hpow
  have hlog : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hpowR
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hmul : (Nat.log 2 n : ℝ) * (1 / 2) ≤ Real.log (n : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _)) hlog
  push_cast
  linarith

private theorem geom_half_sum_le_pt (K : ℕ) :
    (∑ k ∈ Finset.range (K + 1), (1 : ℝ) / (2 : ℝ) ^ k) ≤ 2 := by
  have h : ∑ k ∈ Finset.range (K + 1), ((1 / 2 : ℝ)) ^ k = 2 - 2 * ((1 / 2 : ℝ)) ^ (K + 1) := by
    rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    ring
  have heq : (∑ k ∈ Finset.range (K + 1), (1 : ℝ) / (2 : ℝ) ^ k) =
      ∑ k ∈ Finset.range (K + 1), ((1 / 2 : ℝ)) ^ k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [one_div_pow]
  rw [heq, h]
  have : 0 ≤ ((1 / 2 : ℝ)) ^ (K + 1) := by positivity
  linarith

private theorem sum_inv_sq_Icc_le (N : ℕ) :
    (∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / ((k : ℝ) ^ 2)) ≤ 2 := by
  cases N with
  | zero => simp
  | succ m =>
    suffices h : (∑ k ∈ Finset.Icc 1 (m + 1), (1 : ℝ) / ((k : ℝ) ^ 2)) ≤
        2 - 1 / ((m + 1 : ℕ) : ℝ) by
      have : (0 : ℝ) ≤ 1 / ((m + 1 : ℕ) : ℝ) := by positivity
      linarith
    induction m with
    | zero => norm_num
    | succ r ih =>
      have hsplit : Finset.Icc 1 (r + 2) = insert (r + 2) (Finset.Icc 1 (r + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : r + 2 ∉ Finset.Icc 1 (r + 1) := by simp
      rw [hsplit, Finset.sum_insert hnot]
      have hstep : (1 : ℝ) / (((r + 2 : ℕ) : ℝ) ^ 2) ≤
          1 / ((r + 1 : ℕ) : ℝ) - 1 / ((r + 2 : ℕ) : ℝ) := by
        have hr1 : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
        have hr2 : (0 : ℝ) < ((r + 2 : ℕ) : ℝ) := by positivity
        rw [div_sub_div _ _ hr1.ne' hr2.ne', div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast
        nlinarith
      linarith

private theorem sum_gcd_Icc_le (D q₁ : ℕ) (hq₁ : 0 < q₁) :
    (∑ d ∈ Finset.Icc 1 D, (Nat.gcd d q₁ : ℝ)) ≤ (q₁.divisors.card : ℝ) * (D : ℝ) := by
  have hpt : ∀ d ∈ Finset.Icc 1 D,
      (Nat.gcd d q₁ : ℝ) ≤ ∑ g ∈ q₁.divisors, if g ∣ d then (g : ℝ) else 0 := by
    intro d _
    have hmem : Nat.gcd d q₁ ∈ q₁.divisors :=
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d q₁, hq₁.ne'⟩
    calc
      (Nat.gcd d q₁ : ℝ) = if Nat.gcd d q₁ ∣ d then (Nat.gcd d q₁ : ℝ) else 0 := by
        simp only [Nat.gcd_dvd_left, ↓reduceIte]
      _ ≤ ∑ g ∈ q₁.divisors, if g ∣ d then (g : ℝ) else 0 :=
        Finset.single_le_sum (f := fun g => if g ∣ d then (g : ℝ) else 0)
          (fun g _ => by split_ifs <;> positivity) hmem
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_comm]
  have hinner : ∀ g ∈ q₁.divisors,
      (∑ d ∈ Finset.Icc 1 D, if g ∣ d then (g : ℝ) else 0) ≤ (D : ℝ) := by
    intro g hg
    have hgpos : 0 < g := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hg).1 hq₁
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.Icc 1 D).filter (fun d => g ∣ d)).card ≤ D / g := by
      have h1 : ((Finset.Icc 1 D).filter (fun d => g ∣ d)).card ≤ (Finset.Icc 1 (D / g)).card := by
        refine Finset.card_le_card_of_injOn (fun d => d / g) ?_ ?_
        · intro d hd
          rw [Finset.mem_coe] at hd ⊢
          simp only [Finset.mem_filter, Finset.mem_Icc] at hd ⊢
          have hlo : 1 ≤ d / g := Nat.div_pos (Nat.le_of_dvd hd.1.1 hd.2) hgpos
          exact ⟨hlo, Nat.div_le_div_right hd.1.2⟩
        · intro d₁ hd₁ d₂ hd₂ heq
          rw [Finset.mem_coe] at hd₁ hd₂
          simp only [Finset.mem_filter] at hd₁ hd₂
          have h1 := Nat.mul_div_cancel' hd₁.2
          have h2 := Nat.mul_div_cancel' hd₂.2
          dsimp only at heq
          rw [← h1, ← h2, heq]
      simpa using h1
    have hmul_le : (((Finset.Icc 1 D).filter (fun d => g ∣ d)).card : ℕ) * g ≤ D :=
      (Nat.mul_le_mul_right g hcard).trans (Nat.div_mul_le_self D g)
    exact_mod_cast hmul_le
  refine (Finset.sum_le_sum hinner).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]

private theorem sum_gcd_div_sq_Icc_le (D q₁ : ℕ) (hq₁ : 0 < q₁) :
    (∑ d ∈ Finset.Icc 1 D, (Nat.gcd d q₁ : ℝ) / ((d : ℝ) ^ 2)) ≤ 2 * (q₁.divisors.card : ℝ) := by
  have hpt : ∀ d ∈ Finset.Icc 1 D,
      (Nat.gcd d q₁ : ℝ) / ((d : ℝ) ^ 2) ≤
        ∑ g ∈ q₁.divisors, if g ∣ d then (g : ℝ) / ((d : ℝ) ^ 2) else 0 := by
    intro d _
    have hmem : Nat.gcd d q₁ ∈ q₁.divisors :=
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d q₁, hq₁.ne'⟩
    calc
      (Nat.gcd d q₁ : ℝ) / ((d : ℝ) ^ 2) =
          if Nat.gcd d q₁ ∣ d then (Nat.gcd d q₁ : ℝ) / ((d : ℝ) ^ 2) else 0 := by
        simp only [Nat.gcd_dvd_left, ↓reduceIte]
      _ ≤ ∑ g ∈ q₁.divisors, if g ∣ d then (g : ℝ) / ((d : ℝ) ^ 2) else 0 :=
        Finset.single_le_sum (f := fun g => if g ∣ d then (g : ℝ) / ((d : ℝ) ^ 2) else 0)
          (fun g _ => by split_ifs <;> positivity) hmem
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_comm]
  have hinner : ∀ g ∈ q₁.divisors,
      (∑ d ∈ Finset.Icc 1 D, if g ∣ d then (g : ℝ) / ((d : ℝ) ^ 2) else 0) ≤ 2 := by
    intro g hg
    have hgpos : 0 < g := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hg).1 hq₁
    have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hgpos
    rw [← Finset.sum_filter]
    have hbij :
        (∑ d ∈ (Finset.Icc 1 D).filter (fun d => g ∣ d), (g : ℝ) / ((d : ℝ) ^ 2)) =
        (1 / (g : ℝ)) * ∑ k ∈ Finset.Icc 1 (D / g), (1 : ℝ) / ((k : ℝ) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun d _ => d / g) ?_ ?_ ?_ ?_
      · intro d hd
        simp only [Finset.mem_filter, Finset.mem_Icc] at hd ⊢
        have hlo : 1 ≤ d / g := Nat.div_pos (Nat.le_of_dvd hd.1.1 hd.2) hgpos
        exact ⟨hlo, Nat.div_le_div_right hd.1.2⟩
      · intro d₁ hd₁ d₂ hd₂ heq
        simp only [Finset.mem_filter] at hd₁ hd₂
        have h1 := Nat.mul_div_cancel' hd₁.2
        have h2 := Nat.mul_div_cancel' hd₂.2
        rw [← h1, ← h2, heq]
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        have hgk : g * k ≤ D := (Nat.mul_le_mul_left g hk.2).trans (Nat.mul_div_le D g)
        have hgk1 : 1 ≤ g * k := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hgpos.ne' (by omega))
        exact ⟨g * k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hgk1, hgk⟩, dvd_mul_right g k⟩,
          Nat.mul_div_cancel_left k hgpos⟩
      · intro d hd
        simp only [Finset.mem_filter] at hd
        have hmul : ((g * (d / g) : ℕ) : ℝ) = (d : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hd.2
        rw [← hmul, Nat.cast_mul]
        have hgne : (g : ℝ) ≠ 0 := by positivity
        have hdg_pos : 0 < d / g := Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp hd.1).1 hd.2) hgpos
        have hdgne : ((d / g : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp
    rw [hbij]
    have hinv_le : (1 : ℝ) / (g : ℝ) ≤ 1 := div_le_one_of_le₀ hg1 (by positivity)
    have hsq := sum_inv_sq_Icc_le (D / g)
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 (D / g), (1 : ℝ) / ((k : ℝ) ^ 2) :=
      Finset.sum_nonneg fun _ _ => by positivity
    calc
      (1 / (g : ℝ)) * ∑ k ∈ Finset.Icc 1 (D / g), (1 : ℝ) / ((k : ℝ) ^ 2)
        ≤ 1 * 2 := mul_le_mul hinv_le hsq hsum_nn (by norm_num)
      _ = 2 := by ring
  refine (Finset.sum_le_sum hinner).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem peakM2_mem {f q₁ c' μ zInvVal : ℕ} (hf : 0 < f) (hq₁ : 0 < q₁) (hc' : 0 < c')
    (hμ : μ < f * q₁) (hz : zInvVal < f * c') :
    peakM2 f q₁ c' μ zInvVal ∈ Finset.Icc (-1 : ℤ) 1 := by
  unfold peakM2
  set D : ℝ := ((f * c' * q₁ : ℕ) : ℝ)
  set x : ℝ := (((c' * μ : ℤ) - (q₁ * zInvVal : ℤ)) : ℝ)
  have hDpos : 0 < D := by dsimp only [D]; positivity
  have hlt_hi : x < D := by
    dsimp only [x, D]
    have h1 : c' * μ < c' * (f * q₁) := Nat.mul_lt_mul_of_pos_left hμ hc'
    have h1R : ((c' * μ : ℕ) : ℝ) < ((c' * (f * q₁) : ℕ) : ℝ) := Nat.cast_lt.mpr h1
    have h2R : (0 : ℝ) ≤ ((q₁ * zInvVal : ℕ) : ℝ) := by positivity
    push_cast at h1R h2R ⊢
    linarith
  have hgt_lo : -D < x := by
    dsimp only [x, D]
    have h1 : q₁ * zInvVal < q₁ * (f * c') := Nat.mul_lt_mul_of_pos_left hz hq₁
    have h1R : ((q₁ * zInvVal : ℕ) : ℝ) < ((q₁ * (f * c') : ℕ) : ℝ) := Nat.cast_lt.mpr h1
    have h2R : (0 : ℝ) ≤ ((c' * μ : ℕ) : ℝ) := by positivity
    push_cast at h1R h2R ⊢
    linarith
  have hdiv_lt : x / D < 1 := (div_lt_one hDpos).mpr hlt_hi
  have hdiv_gt : -1 < x / D := (lt_div_iff₀ hDpos).mpr (by linarith)
  have hr := abs_sub_round (x / D)
  have hr1 := (abs_le.mp hr).1
  have hr2 := (abs_le.mp hr).2
  have hm_gt : (-2 : ℝ) < (round (x / D) : ℝ) := by linarith
  have hm_lt : (round (x / D) : ℝ) < 2 := by linarith
  have hm_lo : (-1 : ℤ) ≤ round (x / D) := by
    have : (-2 : ℤ) < round (x / D) := by exact_mod_cast hm_gt
    omega
  have hm_hi : round (x / D) ≤ 1 := by
    have : round (x / D) < (2 : ℤ) := by exact_mod_cast hm_lt
    omega
  exact Finset.mem_Icc.mpr ⟨hm_lo, hm_hi⟩

theorem z_eq_of_peakV_eq {f q₁ c' μ : ℕ} (hf : 0 < f) (hq₁ : 0 < q₁) (hc' : 0 < c')
    (z₁ z₂ : (ZMod (f * c'))ˣ)
    (hv : peakV f q₁ c' μ (uInvVal z₁) = peakV f q₁ c' μ (uInvVal z₂))
    (hm : peakM2 f q₁ c' μ (uInvVal z₁) = peakM2 f q₁ c' μ (uInvVal z₂)) :
    z₁ = z₂ := by
  have : NeZero (f * c') := ⟨(Nat.mul_pos hf hc').ne'⟩
  unfold peakV at hv
  change (((c' * μ : ℤ) - (q₁ * uInvVal z₁ : ℤ)) -
      peakM2 f q₁ c' μ (uInvVal z₁) * ((f * c' * q₁ : ℕ) : ℤ)) =
    (((c' * μ : ℤ) - (q₁ * uInvVal z₂ : ℤ)) -
      peakM2 f q₁ c' μ (uInvVal z₂) * ((f * c' * q₁ : ℕ) : ℤ)) at hv
  rw [hm] at hv
  have hqZ : (q₁ : ℤ) ≠ 0 := by omega
  have hvalZ : (uInvVal z₁ : ℤ) = (uInvVal z₂ : ℤ) := by
    have : (q₁ : ℤ) * (uInvVal z₁ : ℤ) = (q₁ : ℤ) * (uInvVal z₂ : ℤ) := by
      push_cast at hv
      linarith
    exact mul_left_cancel₀ hqZ this
  have hval : uInvVal z₁ = uInvVal z₂ := by exact_mod_cast hvalZ
  have hinv_eq : (z₁⁻¹ : (ZMod (f * c'))ˣ) = z₂⁻¹ := by
    ext
    exact (ZMod.val_injective (f * c')) hval
  exact inv_injective hinv_eq

private theorem q1_dvd_d_of_peakU_eq_zero {f q₁ N' d μ zVal : ℕ}
    (hcop_N : Nat.Coprime N' q₁) (hcop_μ : Nat.Coprime μ q₁)
    (hu : peakU f q₁ (N' * d) μ zVal = 0) : q₁ ∣ d := by
  have hdvdZ : (q₁ : ℤ) ∣ (((N' * d * μ : ℕ) : ℤ)) := by
    unfold peakU at hu
    refine ⟨peakM1 f q₁ (N' * d) μ zVal * ((f * (N' * d) : ℕ) : ℤ) - (zVal : ℤ), ?_⟩
    unfold peakM1
    push_cast at hu ⊢
    linarith
  have hdvdN : q₁ ∣ (N' * d) * μ := Int.natCast_dvd_natCast.mp hdvdZ
  have hcop : Nat.Coprime q₁ (N' * μ) := (hcop_N.symm).mul_right hcop_μ.symm
  have hdvd' : q₁ ∣ (N' * μ) * d := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using hdvdN
  exact hcop.dvd_of_dvd_mul_left hdvd'

private theorem q1_dvd_d_of_peakV_eq_zero {f q₁ N' d μ zInvVal : ℕ}
    (hcop_N : Nat.Coprime N' q₁) (hcop_μ : Nat.Coprime μ q₁)
    (hv : peakV f q₁ (N' * d) μ zInvVal = 0) : q₁ ∣ d := by
  have hdvdZ : (q₁ : ℤ) ∣ (((N' * d * μ : ℕ) : ℤ)) := by
    unfold peakV at hv
    refine ⟨peakM2 f q₁ (N' * d) μ zInvVal * ((f * (N' * d) : ℕ) : ℤ) + (zInvVal : ℤ), ?_⟩
    unfold peakM2
    push_cast at hv ⊢
    linarith
  have hdvdN : q₁ ∣ (N' * d) * μ := Int.natCast_dvd_natCast.mp hdvdZ
  have hcop : Nat.Coprime q₁ (N' * μ) := (hcop_N.symm).mul_right hcop_μ.symm
  have hdvd' : q₁ ∣ (N' * μ) * d := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using hdvdN
  exact hcop.dvd_of_dvd_mul_left hdvd'

def peakT (f q₁ c' μ : ℕ) (z : (ZMod (f * c'))ˣ) : ℤ :=
  (peakU f q₁ c' μ (uVal z) * peakV f q₁ c' μ (uInvVal z) + (q₁ : ℤ) ^ 2) / (c' : ℤ)

theorem peakT_mul_c'_eq {f q₁ c' μ : ℕ} (hf : 0 < f) (hc' : 0 < c')
    (z : (ZMod (f * c'))ˣ) :
    peakT f q₁ c' μ z * (c' : ℤ) =
      peakU f q₁ c' μ (uVal z) * peakV f q₁ c' μ (uInvVal z) + (q₁ : ℤ) ^ 2 := by
  unfold peakT
  exact Int.ediv_mul_cancel (c'_dvd_peakU_mul_peakV_add_sq (μ := μ) hf hc' z)

theorem peakT_cong {f q₁ c' μ : ℕ} (hf : 0 < f) (hq₁ : 0 < q₁) (hc' : 0 < c')
    (z : (ZMod (f * c'))ˣ) :
    ((q₁ / Nat.gcd c' q₁ : ℕ) : ℤ) ∣ (peakT f q₁ c' μ z - ((c' * μ ^ 2 : ℕ) : ℤ)) := by
  set u := peakU f q₁ c' μ (uVal z)
  set v := peakV f q₁ c' μ (uInvVal z)
  set t := peakT f q₁ c' μ z
  set g := Nat.gcd c' q₁
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right c' hq₁
  have hgu : (q₁ : ℤ) ∣ (u - ((c' * μ : ℕ) : ℤ)) := by
    refine ⟨(uVal z : ℤ) - peakM1 f q₁ c' μ (uVal z) * ((f * c' : ℕ) : ℤ), ?_⟩
    dsimp only [u]
    unfold peakU peakM1
    push_cast
    ring
  have hgv : (q₁ : ℤ) ∣ (v - ((c' * μ : ℕ) : ℤ)) := by
    refine ⟨-(uInvVal z : ℤ) - peakM2 f q₁ c' μ (uInvVal z) * ((f * c' : ℕ) : ℤ), ?_⟩
    dsimp only [v]
    unfold peakV peakM2
    push_cast
    ring
  have hprod : (q₁ : ℤ) ∣ (u * v - ((c' * μ : ℕ) : ℤ) ^ 2) := by
    have hid : u * v - ((c' * μ : ℕ) : ℤ) ^ 2 =
        (u - ((c' * μ : ℕ) : ℤ)) * v + ((c' * μ : ℕ) : ℤ) * (v - ((c' * μ : ℕ) : ℤ)) := by ring
    rw [hid]
    exact dvd_add (dvd_mul_of_dvd_left hgu v) (dvd_mul_of_dvd_right hgv _)
  have ht_mul : t * (c' : ℤ) = u * v + (q₁ : ℤ) ^ 2 := peakT_mul_c'_eq (q₁ := q₁) (μ := μ) hf hc' z
  have hq1_dvd : (q₁ : ℤ) ∣ ((c' : ℤ) * (t - ((c' * μ ^ 2 : ℕ) : ℤ))) := by
    have hid : (c' : ℤ) * (t - ((c' * μ ^ 2 : ℕ) : ℤ)) =
        (u * v - ((c' * μ : ℕ) : ℤ) ^ 2) + (q₁ : ℤ) ^ 2 := by
      have : t * (c' : ℤ) = u * v + (q₁ : ℤ) ^ 2 := ht_mul
      push_cast
      linarith
    rw [hid]
    exact dvd_add hprod ⟨(q₁ : ℤ), by ring⟩
  have hq1_eq : q₁ = g * (q₁ / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right c' q₁)).symm
  have hc'_eq : c' = g * (c' / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left c' q₁)).symm
  have hq1_eqZ : (q₁ : ℤ) = (g : ℤ) * ((q₁ / g : ℕ) : ℤ) := by exact_mod_cast hq1_eq
  have hc'_eqZ : (c' : ℤ) = (g : ℤ) * ((c' / g : ℕ) : ℤ) := by exact_mod_cast hc'_eq
  have hdiv_g : ((q₁ / g : ℕ) : ℤ) ∣ (((c' / g : ℕ) : ℤ) * (t - ((c' * μ ^ 2 : ℕ) : ℤ))) := by
    obtain ⟨k, hk⟩ := hq1_dvd
    refine ⟨k, ?_⟩
    have hgZ : (g : ℤ) ≠ 0 := by omega
    apply mul_left_cancel₀ hgZ
    calc
      (g : ℤ) * (((c' / g : ℕ) : ℤ) * (t - ((c' * μ ^ 2 : ℕ) : ℤ)))
        = (c' : ℤ) * (t - ((c' * μ ^ 2 : ℕ) : ℤ)) := by rw [hc'_eqZ]; ring
      _ = (q₁ : ℤ) * k := hk
      _ = (g : ℤ) * (((q₁ / g : ℕ) : ℤ) * k) := by rw [hq1_eqZ]; ring
  have hcopNat : Nat.Coprime (q₁ / g) (c' / g) :=
    (Nat.coprime_div_gcd_div_gcd hg_pos).symm
  have hcopInt : IsCoprime ((q₁ / g : ℕ) : ℤ) ((c' / g : ℕ) : ℤ) :=
    hcopNat.isCoprime
  exact hcopInt.dvd_of_dvd_mul_left hdiv_g

set_option maxHeartbeats 1200000 in

theorem pointwise_phaseUnitSum_le
    {f q₁ N' μ : ℕ} (hf : 0 < f) (hq₁ : 0 < q₁) (hN' : 0 < N')
    (hμ_lt : μ < f * q₁) (hcop_N : Nat.Coprime N' q₁) (hcop_μ : Nat.Coprime μ q₁)
    {L Y T : ℝ} (hL : 1 ≤ L) (hY : 1 ≤ Y) (hT : 1 ≤ T)
    (h_tau : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ 10 ^ 24 * ((q₁ : ℝ) * L * Y) ^ 2 →
      (m.divisors.card : ℝ) ≤ T) :
    phaseUnitSum (f * N') L Y ((μ : ℝ) / ((f * q₁ : ℕ) : ℝ)) ≤
      (10 : ℝ) ^ 11 * T ^ 2 * (1 + Real.log (10 ^ 8 * L * Y)) ^ 2 *
        (L ^ 2 / ((f * N' : ℕ) : ℝ) +
          ((f * q₁ : ℕ) : ℝ) / ((f * N' : ℕ) : ℝ) * L * Y +
          ((f * q₁ : ℕ) : ℝ) / (((f * N' : ℕ) : ℝ) ^ 2) * L ^ 2) := by
  classical
  have hfR : (1 : ℝ) ≤ (f : ℝ) := by exact_mod_cast hf
  have hq₁R : (1 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast hq₁
  have hN'R : (1 : ℝ) ≤ (N' : ℝ) := by exact_mod_cast hN'
  have hfN'_pos : (0 : ℝ) < ((f * N' : ℕ) : ℝ) := by positivity
  have hlog_ge : 1 ≤ 1 + Real.log (10 ^ 8 * L * Y) := by
    have : (0 : ℝ) ≤ Real.log (10 ^ 8 * L * Y) := Real.log_nonneg (by nlinarith)
    linarith
  have htau_q1 : (q₁.divisors.card : ℝ) ≤ T := by
    apply h_tau q₁ hq₁
    have hq_le_sq : (q₁ : ℝ) ≤ (q₁ : ℝ) ^ 2 := by nlinarith
    have hLY_ge : (1 : ℝ) ≤ (L * Y) ^ 2 := by
      have : (1 : ℝ) ≤ L * Y := one_le_mul_of_one_le_of_one_le hL hY
      nlinarith
    have h1 : (q₁ : ℝ) ^ 2 ≤ ((q₁ : ℝ) * L * Y) ^ 2 := by
      calc
        (q₁ : ℝ) ^ 2 = (q₁ : ℝ) ^ 2 * 1 := by ring
        _ ≤ (q₁ : ℝ) ^ 2 * (L * Y) ^ 2 := mul_le_mul_of_nonneg_left hLY_ge (by positivity)
        _ = ((q₁ : ℝ) * L * Y) ^ 2 := by ring
    nlinarith
  set D_top : ℕ := ⌊10 ^ 7 * L * Y / ((f * N' : ℕ) : ℝ)⌋₊
  have hd_le_top : ∀ d ∈ divisorsAt (f * N') L Y, 1 ≤ d ∧ d ≤ D_top := by
    intro d hd
    obtain ⟨hd_pos, hmul⟩ := mem_divisorsAt.mp hd
    refine ⟨hd_pos, Nat.le_floor ?_⟩
    rw [le_div_iff₀ hfN'_pos]
    have hle : (((f * N' : ℕ) : ℝ) * (d : ℝ)) ≤ 8 * Real.pi * Real.exp 10 * L * Y := by
      have h2 := (le_div_iff₀ hfN'_pos).mp hmul
      linarith
    have hconst := eight_pi_exp10_le_pt
    have hLYnn : 0 ≤ L * Y := by positivity
    calc
      (d : ℝ) * ((f * N' : ℕ) : ℝ) = ((f * N' : ℕ) : ℝ) * (d : ℝ) := by ring
      _ ≤ 8 * Real.pi * Real.exp 10 * L * Y := hle
      _ ≤ 10 ^ 7 * L * Y := by nlinarith
  by_cases hD0 : D_top = 0
  · have hemp : divisorsAt (f * N') L Y = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro d hd
      have := hd_le_top d hd
      omega
    unfold phaseUnitSum
    rw [hemp, Finset.sum_empty]
    positivity
  have hD_pos : 1 ≤ D_top := Nat.pos_of_ne_zero hD0
  have hD_le_real : (D_top : ℝ) ≤ 10 ^ 7 * L * Y / ((f * N' : ℕ) : ℝ) :=
    Nat.floor_le (by positivity)
  have hD_le_LY : (D_top : ℝ) ≤ 10 ^ 7 * L * Y := by
    have hfN'_ge1 : (1 : ℝ) ≤ ((f * N' : ℕ) : ℝ) := by
      push_cast; nlinarith
    exact hD_le_real.trans (div_le_self (by positivity) hfN'_ge1)
  have hlogD_le : 1 + Real.log (D_top : ℝ) ≤ 1 + Real.log (10 ^ 8 * L * Y) := by
    gcongr
    linarith [show (0 : ℝ) ≤ L * Y by positivity]
  set θ : ℝ := (μ : ℝ) / ((f * q₁ : ℕ) : ℝ)
  set wTerm : (d : ℕ) → (ZMod (f * (N' * d)))ˣ → ℝ := fun d z =>
    (L / (1 + L * δ (θ + coordinate z))) * (L / (1 + L * δ (θ - coordinate z⁻¹)))
  have hw_nonneg : ∀ d z, 0 ≤ wTerm d z := fun d z => by
    have h1 := δ_nonneg (θ + coordinate z)
    have h2 := δ_nonneg (θ - coordinate z⁻¹)
    positivity
  have hw_le_Lsq : ∀ d z, wTerm d z ≤ L ^ 2 := fun d z => by
    have h1 : 1 ≤ 1 + L * δ (θ + coordinate z) := by
      have := δ_nonneg (θ + coordinate z); nlinarith
    have h2 : 1 ≤ 1 + L * δ (θ - coordinate z⁻¹) := by
      have := δ_nonneg (θ - coordinate z⁻¹); nlinarith
    have hle1 : L / (1 + L * δ (θ + coordinate z)) ≤ L := div_le_self (by positivity) h1
    have hle2 : L / (1 + L * δ (θ - coordinate z⁻¹)) ≤ L := div_le_self (by positivity) h2
    calc
      wTerm d z ≤ L * L := mul_le_mul hle1 hle2 (by positivity) (by positivity)
      _ = L ^ 2 := by ring
  set isZero : (d : ℕ) → (ZMod (f * (N' * d)))ˣ → Prop := fun d z =>
    peakU f q₁ (N' * d) μ (uVal z) = 0 ∨ peakV f q₁ (N' * d) μ (uInvVal z) = 0

  have hsplit_all :
      phaseUnitSum (f * N') L Y θ ≤
        (∑ d ∈ Finset.Icc 1 D_top,
          (1 / ((f * (N' * d) : ℕ) : ℝ)) *
            ∑ z ∈ (unitRange (f * (N' * d))).filter (isZero d), wTerm d z) +
        (∑ d ∈ Finset.Icc 1 D_top,
          (1 / ((f * (N' * d) : ℕ) : ℝ)) *
            ∑ z ∈ (unitRange (f * (N' * d))).filter (fun z => ¬ isZero d z), wTerm d z) := by
    unfold phaseUnitSum
    have hrew : ∀ d : ℕ,
        (1 / ((f * N' * d : ℕ) : ℝ)) *
          ∑ z ∈ unitRange (f * N' * d),
            (L / (1 + L * δ (θ + coordinate z))) * (L / (1 + L * δ (θ - coordinate z⁻¹))) =
        (1 / ((f * (N' * d) : ℕ) : ℝ)) *
          ∑ z ∈ unitRange (f * (N' * d)), wTerm d z := by
      intro d
      have haux : ∀ m₁ m₂ : ℕ, m₁ = m₂ →
          (1 / (m₁ : ℝ)) * ∑ z ∈ unitRange m₁,
            (L / (1 + L * δ (θ + coordinate z))) * (L / (1 + L * δ (θ - coordinate z⁻¹))) =
          (1 / (m₂ : ℝ)) * ∑ z ∈ unitRange m₂,
            (L / (1 + L * δ (θ + coordinate z))) * (L / (1 + L * δ (θ - coordinate z⁻¹))) := by
        rintro m _ rfl; rfl
      exact haux (f * N' * d) (f * (N' * d)) (Nat.mul_assoc f N' d)
    simp_rw [hrew]
    have hsub : divisorsAt (f * N') L Y ⊆ Finset.Icc 1 D_top := fun d hd =>
      Finset.mem_Icc.mpr (hd_le_top d hd)
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ =>
      mul_nonneg (by positivity) (Finset.sum_nonneg fun z _ => hw_nonneg d z)).trans ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun d _ => ?_
    rw [← mul_add, Finset.sum_filter_add_sum_filter_not]

  have hZero :
      (∑ d ∈ Finset.Icc 1 D_top,
        (1 / ((f * (N' * d) : ℕ) : ℝ)) *
          ∑ z ∈ (unitRange (f * (N' * d))).filter (isZero d), wTerm d z) ≤
      6 * (1 + Real.log (10 ^ 8 * L * Y)) * (L ^ 2 / ((f * N' : ℕ) : ℝ)) := by
    have hzero_d : ∀ d ∈ Finset.Icc 1 D_top,
        (1 / ((f * (N' * d) : ℕ) : ℝ)) *
          ∑ z ∈ (unitRange (f * (N' * d))).filter (isZero d), wTerm d z ≤
        if q₁ ∣ d then (1 / ((f * (N' * d) : ℕ) : ℝ)) * (6 * L ^ 2) else 0 := by
      intro d hd
      have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
      have hc'_pos : 0 < N' * d := Nat.mul_pos hN' hd_pos
      have : NeZero (f * (N' * d)) := ⟨(Nat.mul_pos hf hc'_pos).ne'⟩
      by_cases hdvd : q₁ ∣ d
      · simp only [hdvd, ↓reduceIte]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (Finset.sum_le_sum fun z _ => hw_le_Lsq d z).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        suffices hcard : (((unitRange (f * (N' * d))).filter (isZero d)).card : ℝ) ≤ 6 by
          have : 0 ≤ L ^ 2 := by positivity
          nlinarith
        have hsub : (unitRange (f * (N' * d))).filter (isZero d) ⊆
            (unitRange (f * (N' * d))).filter (fun z => peakU f q₁ (N' * d) μ (uVal z) = 0) ∪
            (unitRange (f * (N' * d))).filter (fun z => peakV f q₁ (N' * d) μ (uInvVal z) = 0) := by
          intro z hz
          simp only [Finset.mem_filter, Finset.mem_union, isZero] at hz ⊢
          rcases hz.2 with h | h
          · exact Or.inl ⟨hz.1, h⟩
          · exact Or.inr ⟨hz.1, h⟩
        have hcU : ((unitRange (f * (N' * d))).filter (fun z => peakU f q₁ (N' * d) μ (uVal z) = 0)).card ≤ 3 := by
          have h1 : ((unitRange (f * (N' * d))).filter (fun z => peakU f q₁ (N' * d) μ (uVal z) = 0)).card ≤
              (Finset.Icc (0 : ℤ) 2).card := by
            refine Finset.card_le_card_of_injOn (fun z => peakM1 f q₁ (N' * d) μ (uVal z)) ?_ ?_
            · intro z _
              rw [Finset.mem_coe]
              exact peakM1_mem hf hq₁ hc'_pos hμ_lt (ZMod.val_lt (z : ZMod (f * (N' * d))))
            · intro z₁ hz₁ z₂ hz₂ heq
              rw [Finset.mem_coe, Finset.mem_filter] at hz₁ hz₂
              exact z_eq_of_peakU_eq hf hq₁ hc'_pos z₁ z₂ (hz₁.2.trans hz₂.2.symm) heq
          simpa using h1
        have hcV : ((unitRange (f * (N' * d))).filter (fun z => peakV f q₁ (N' * d) μ (uInvVal z) = 0)).card ≤ 3 := by
          have h1 : ((unitRange (f * (N' * d))).filter (fun z => peakV f q₁ (N' * d) μ (uInvVal z) = 0)).card ≤
              (Finset.Icc (-1 : ℤ) 1).card := by
            refine Finset.card_le_card_of_injOn (fun z => peakM2 f q₁ (N' * d) μ (uInvVal z)) ?_ ?_
            · intro z _
              rw [Finset.mem_coe]
              exact peakM2_mem hf hq₁ hc'_pos hμ_lt
                (ZMod.val_lt ((z⁻¹ : (ZMod (f * (N' * d)))ˣ) : ZMod (f * (N' * d))))
            · intro z₁ hz₁ z₂ hz₂ heq
              rw [Finset.mem_coe, Finset.mem_filter] at hz₁ hz₂
              exact z_eq_of_peakV_eq hf hq₁ hc'_pos z₁ z₂ (hz₁.2.trans hz₂.2.symm) heq
          simpa using h1
        have htot : ((unitRange (f * (N' * d))).filter (isZero d)).card ≤ 6 :=
          (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
        exact_mod_cast htot
      · simp only [hdvd, ↓reduceIte]
        have hemp : (unitRange (f * (N' * d))).filter (isZero d) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro z hz
          simp only [Finset.mem_filter, isZero] at hz
          rcases hz.2 with h | h
          · exact hdvd (q1_dvd_d_of_peakU_eq_zero hcop_N hcop_μ h)
          · exact hdvd (q1_dvd_d_of_peakV_eq_zero hcop_N hcop_μ h)
        rw [hemp, Finset.sum_empty, mul_zero]
    refine (Finset.sum_le_sum hzero_d).trans ?_
    rw [← Finset.sum_filter]
    have hbij :
        (∑ d ∈ (Finset.Icc 1 D_top).filter (fun d => q₁ ∣ d),
          (1 / ((f * (N' * d) : ℕ) : ℝ)) * (6 * L ^ 2)) =
        (6 * L ^ 2 / (((f * N' : ℕ) : ℝ) * (q₁ : ℝ))) *
          ∑ k ∈ Finset.Icc 1 (D_top / q₁), (1 : ℝ) / (k : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun d _ => d / q₁) ?_ ?_ ?_ ?_
      · intro d hd
        simp only [Finset.mem_filter, Finset.mem_Icc] at hd ⊢
        have hlo : 1 ≤ d / q₁ := Nat.div_pos (Nat.le_of_dvd hd.1.1 hd.2) hq₁
        exact ⟨hlo, Nat.div_le_div_right hd.1.2⟩
      · intro d₁ hd₁ d₂ hd₂ heq
        simp only [Finset.mem_filter] at hd₁ hd₂
        have h1 := Nat.mul_div_cancel' hd₁.2
        have h2 := Nat.mul_div_cancel' hd₂.2
        rw [← h1, ← h2, heq]
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        have hqk : q₁ * k ≤ D_top := (Nat.mul_le_mul_left q₁ hk.2).trans (Nat.mul_div_le D_top q₁)
        have hqk1 : 1 ≤ q₁ * k := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hq₁.ne' (by omega))
        exact ⟨q₁ * k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqk1, hqk⟩, dvd_mul_right q₁ k⟩,
          Nat.mul_div_cancel_left k hq₁⟩
      · intro d hd
        simp only [Finset.mem_filter] at hd
        have hmul : ((q₁ * (d / q₁) : ℕ) : ℝ) = (d : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hd.2
        have hdq_pos : 0 < d / q₁ := Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp hd.1).1 hd.2) hq₁
        push_cast
        rw [← hmul, Nat.cast_mul]
        have : (f : ℝ) ≠ 0 := by positivity
        have : (N' : ℝ) ≠ 0 := by positivity
        have : (q₁ : ℝ) ≠ 0 := by positivity
        have : ((d / q₁ : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp
    rw [hbij]
    have hharm : (∑ k ∈ Finset.Icc 1 (D_top / q₁), (1 : ℝ) / (k : ℝ)) ≤
        1 + Real.log (10 ^ 8 * L * Y) := by
      by_cases hqD : D_top / q₁ = 0
      · rw [hqD]
        have : Finset.Icc 1 0 = ∅ := by decide
        rw [this, Finset.sum_empty]
        linarith
      · have hpos : 1 ≤ D_top / q₁ := Nat.pos_of_ne_zero hqD
        have h1 := harmonic_Icc_le_pt (D_top / q₁) hpos
        have hle : ((D_top / q₁ : ℕ) : ℝ) ≤ (D_top : ℝ) :=
          Nat.cast_le.mpr (Nat.div_le_self D_top q₁)
        have h2 : Real.log ((D_top / q₁ : ℕ) : ℝ) ≤ Real.log (D_top : ℝ) :=
          Real.log_le_log (by positivity) hle
        exact h1.trans ((add_le_add le_rfl h2).trans hlogD_le)
    have hpref : 6 * L ^ 2 / (((f * N' : ℕ) : ℝ) * (q₁ : ℝ)) ≤ 6 * (L ^ 2 / ((f * N' : ℕ) : ℝ)) := by
      have : ((f * N' : ℕ) : ℝ) ≤ ((f * N' : ℕ) : ℝ) * (q₁ : ℝ) := by
        nlinarith [hfN'_pos]
      calc
        6 * L ^ 2 / (((f * N' : ℕ) : ℝ) * (q₁ : ℝ))
          ≤ 6 * L ^ 2 / ((f * N' : ℕ) : ℝ) := div_le_div_of_nonneg_left (by positivity) hfN'_pos this
        _ = 6 * (L ^ 2 / ((f * N' : ℕ) : ℝ)) := by ring
    calc
      (6 * L ^ 2 / (((f * N' : ℕ) : ℝ) * (q₁ : ℝ))) *
          ∑ k ∈ Finset.Icc 1 (D_top / q₁), (1 : ℝ) / (k : ℝ)
        ≤ (6 * (L ^ 2 / ((f * N' : ℕ) : ℝ))) * (1 + Real.log (10 ^ 8 * L * Y)) :=
          mul_le_mul hpref hharm (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = 6 * (1 + Real.log (10 ^ 8 * L * Y)) * (L ^ 2 / ((f * N' : ℕ) : ℝ)) := by ring

  set J_max : ℕ := Nat.log 2 (⌊L⌋₊ + 1)
  have hJ_bound : ((J_max + 1 : ℕ) : ℝ) ≤ 4 * (1 + Real.log (10 ^ 8 * L * Y)) := by
    have h1 := natLog2_add_one_le_pt (⌊L⌋₊ + 1) (by omega)
    have harg_le : ((⌊L⌋₊ + 1 : ℕ) : ℝ) ≤ 10 ^ 8 * L * Y := by
      push_cast
      have hfl := Nat.floor_le (by positivity : (0 : ℝ) ≤ L)
      nlinarith
    have hlog_le : Real.log ((⌊L⌋₊ + 1 : ℕ) : ℝ) ≤ Real.log (10 ^ 8 * L * Y) :=
      Real.log_le_log (by positivity) harg_le
    linarith
  have hNonZero_d : ∀ d ∈ Finset.Icc 1 D_top,
      (1 / ((f * (N' * d) : ℕ) : ℝ)) *
        ∑ z ∈ (unitRange (f * (N' * d))).filter (fun z => ¬ isZero d z), wTerm d z ≤
      ∑ j₁ ∈ Finset.range (J_max + 1), ∑ j₂ ∈ Finset.range (J_max + 1),
        (6 * T * (L ^ 2 / ((f * N' : ℕ) : ℝ)) * (1 / (2 : ℝ) ^ j₁) * (1 / (2 : ℝ) ^ j₂) * (1 / (d : ℝ)) +
         48 * T * ((f * q₁ : ℕ) : ℝ) * (Nat.gcd d q₁ : ℝ) +
         12 * T * (((f * q₁ : ℕ) : ℝ) / (((f * N' : ℕ) : ℝ) ^ 2)) * L ^ 2 *
           (1 / (2 : ℝ) ^ j₁) * (1 / (2 : ℝ) ^ j₂) * ((Nat.gcd d q₁ : ℝ) / ((d : ℝ) ^ 2))) := by
    intro d hd
    have hd_icc := Finset.mem_Icc.mp hd
    have hd_pos : 0 < d := hd_icc.1
    have hd_le : d ≤ D_top := hd_icc.2
    set c' : ℕ := N' * d
    have hc'_pos : 0 < c' := Nat.mul_pos hN' hd_pos
    have : NeZero (f * c') := ⟨(Nat.mul_pos hf hc'_pos).ne'⟩
    have hc'_real : (c' : ℝ) = (N' : ℝ) * (d : ℝ) := by dsimp only [c']; push_cast; rfl
    have hfc'_pos : (0 : ℝ) < ((f * c' : ℕ) : ℝ) := by positivity
    set U₀ : ℝ := ((f * c' * q₁ : ℕ) : ℝ) / L
    have hU0_pos : 0 < U₀ := by dsimp only [U₀]; positivity
    let jU : (ZMod (f * c'))ˣ → ℕ := fun z =>
      Nat.log 2 (⌊|(peakU f q₁ c' μ (uVal z) : ℝ)| / U₀⌋₊ + 1)
    let jV : (ZMod (f * c'))ˣ → ℕ := fun z =>
      Nat.log 2 (⌊|(peakV f q₁ c' μ (uInvVal z) : ℝ)| / U₀⌋₊ + 1)
    have hj_le : ∀ z ∈ unitRange (f * c'), jU z ≤ J_max ∧ jV z ≤ J_max := by
      intro z _
      constructor
      · refine Nat.log_mono_right (Nat.add_le_add_right (Nat.floor_mono ?_) 1)
        have hpk := peakU_abs_le (f := f) (q₁ := q₁) (c' := c') (μ := μ) (zVal := uVal z) hf hq₁ hc'_pos
        rw [div_le_iff₀ hU0_pos]
        dsimp only [U₀]
        have hLne : L ≠ 0 := by positivity
        have : (((f * c' * q₁ : ℕ) : ℝ) / L) * L = ((f * c' * q₁ : ℕ) : ℝ) := by field_simp
        linarith
      · refine Nat.log_mono_right (Nat.add_le_add_right (Nat.floor_mono ?_) 1)
        have hpk := peakV_abs_le (f := f) (q₁ := q₁) (c' := c') (μ := μ) (zInvVal := uInvVal z) hf hq₁ hc'_pos
        rw [div_le_iff₀ hU0_pos]
        dsimp only [U₀]
        have hLne : L ≠ 0 := by positivity
        have : (((f * c' * q₁ : ℕ) : ℝ) / L) * L = ((f * c' * q₁ : ℕ) : ℝ) := by field_simp
        linarith

    have hpart_j :
        (∑ z ∈ (unitRange (f * c')).filter (fun z => ¬ isZero d z), wTerm d z) =
        ∑ j₁ ∈ Finset.range (J_max + 1), ∑ j₂ ∈ Finset.range (J_max + 1),
          ∑ z ∈ (unitRange (f * c')).filter (fun z => ¬ isZero d z ∧ jU z = j₁ ∧ jV z = j₂),
            wTerm d z := by
      have h1 :
          (∑ z ∈ (unitRange (f * c')).filter (fun z => ¬ isZero d z), wTerm d z) =
          ∑ p ∈ Finset.range (J_max + 1) ×ˢ Finset.range (J_max + 1),
            ∑ z ∈ ((unitRange (f * c')).filter (fun z => ¬ isZero d z)).filter
              (fun z => (jU z, jV z) = p), wTerm d z := by
        symm
        refine Finset.sum_fiberwise_of_maps_to (g := fun z => (jU z, jV z)) ?_ (wTerm d)
        intro z hz
        rw [Finset.mem_filter] at hz
        have hle := hj_le z hz.1
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle.1),
          Finset.mem_range.mpr (Nat.lt_succ_of_le hle.2)⟩
      rw [h1, Finset.sum_product]
      refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext z
      simp only [Finset.mem_filter, Prod.mk.injEq, and_assoc]
    rw [hpart_j, Finset.mul_sum]
    refine Finset.sum_le_sum fun j₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j₂ _ => ?_
    set R₁ : ℝ := (2 : ℝ) ^ j₁
    set R₂ : ℝ := (2 : ℝ) ^ j₂
    have hR1_pos : 0 < R₁ := by dsimp only [R₁]; positivity
    have hR2_pos : 0 < R₂ := by dsimp only [R₂]; positivity
    set Zb := (unitRange (f * c')).filter (fun z => ¬ isZero d z ∧ jU z = j₁ ∧ jV z = j₂)

    have hwt_z : ∀ z ∈ Zb, wTerm d z ≤ L ^ 2 / (R₁ * R₂) := by
      intro z hz
      simp only [Zb, Finset.mem_filter] at hz
      have hdu := delta_add_eq_peakU (μ := μ) hf hq₁ hc'_pos z
      have hdv := delta_sub_eq_peakV (μ := μ) hf hq₁ hc'_pos z
      have hden1 : R₁ ≤ 1 + L * δ (θ + coordinate z) := by
        have hpow : 2 ^ j₁ ≤ ⌊|(peakU f q₁ c' μ (uVal z) : ℝ)| / U₀⌋₊ + 1 := by
          rw [← hz.2.2.1]; exact Nat.pow_log_le_self 2 (Nat.succ_ne_zero _)
        have hpowR : R₁ ≤ (⌊|(peakU f q₁ c' μ (uVal z) : ℝ)| / U₀⌋₊ : ℝ) + 1 := by
          dsimp only [R₁]; exact_mod_cast hpow
        have heq : |(peakU f q₁ c' μ (uVal z) : ℝ)| / U₀ = L * δ (θ + coordinate z) := by
          rw [hdu]; dsimp only [U₀]; field_simp
        have hfl := Nat.floor_le (div_nonneg (abs_nonneg _) hU0_pos.le :
          0 ≤ |(peakU f q₁ c' μ (uVal z) : ℝ)| / U₀)
        linarith
      have hden2 : R₂ ≤ 1 + L * δ (θ - coordinate z⁻¹) := by
        have hpow : 2 ^ j₂ ≤ ⌊|(peakV f q₁ c' μ (uInvVal z) : ℝ)| / U₀⌋₊ + 1 := by
          rw [← hz.2.2.2]; exact Nat.pow_log_le_self 2 (Nat.succ_ne_zero _)
        have hpowR : R₂ ≤ (⌊|(peakV f q₁ c' μ (uInvVal z) : ℝ)| / U₀⌋₊ : ℝ) + 1 := by
          dsimp only [R₂]; exact_mod_cast hpow
        have heq : |(peakV f q₁ c' μ (uInvVal z) : ℝ)| / U₀ = L * δ (θ - coordinate z⁻¹) := by
          rw [hdv]; dsimp only [U₀]; field_simp
        have hfl := Nat.floor_le (div_nonneg (abs_nonneg _) hU0_pos.le :
          0 ≤ |(peakV f q₁ c' μ (uInvVal z) : ℝ)| / U₀)
        linarith
      have hw1 : L / (1 + L * δ (θ + coordinate z)) ≤ L / R₁ :=
        div_le_div_of_nonneg_left (by positivity) hR1_pos hden1
      have hw2 : L / (1 + L * δ (θ - coordinate z⁻¹)) ≤ L / R₂ :=
        div_le_div_of_nonneg_left (by positivity) hR2_pos hden2
      calc
        wTerm d z ≤ (L / R₁) * (L / R₂) := mul_le_mul hw1 hw2
          (by have := δ_nonneg (θ - coordinate z⁻¹); positivity) (by positivity)
        _ = L ^ 2 / (R₁ * R₂) := by ring

    set g : ℕ := Nat.gcd c' q₁
    have hg_eq : g = Nat.gcd d q₁ := by
      dsimp only [g, c']
      rw [Nat.mul_comm N' d]
      exact Nat.Coprime.gcd_mul_right_cancel d hcop_N
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right c' hq₁
    set q₁' : ℕ := q₁ / g
    have hq1'_pos : 0 < q₁' := Nat.div_pos (Nat.le_of_dvd hq₁ (Nat.gcd_dvd_right c' q₁)) hg_pos
    have hq1_fac : (q₁ : ℝ) = (g : ℝ) * (q₁' : ℝ) := by
      exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right c' q₁)).symm
    set B_t : ℝ :=
      4 * R₁ * R₂ * ((f : ℝ) ^ 2) * (c' : ℝ) * ((q₁ : ℝ) ^ 2) / (L ^ 2) +
        ((q₁ : ℝ) ^ 2) / (c' : ℝ)
    have hBt_nn : 0 ≤ B_t := by dsimp only [B_t]; positivity
    set Tbox : Finset ℤ :=
      (Finset.Icc (-⌊B_t⌋) ⌊B_t⌋).filter (fun t₀ : ℤ => (q₁' : ℤ) ∣ (t₀ - ((c' * μ ^ 2 : ℕ) : ℤ)))
    have hmap_t : ∀ z ∈ Zb, peakT f q₁ c' μ z ∈ Tbox := by
      intro z hz
      simp only [Zb, Finset.mem_filter] at hz
      have hu_lt : |(peakU f q₁ c' μ (uVal z) : ℝ)| ≤ 2 * R₁ * U₀ := by
        have hlt : ⌊|(peakU f q₁ c' μ (uVal z) : ℝ)| / U₀⌋₊ + 1 < 2 ^ (j₁ + 1) := by
          rw [← hz.2.2.1]; exact Nat.lt_pow_succ_log_self (by norm_num) _
        have hltR : (⌊|(peakU f q₁ c' μ (uVal z) : ℝ)| / U₀⌋₊ : ℝ) + 1 ≤ 2 * R₁ := by
          have h1 : ((⌊|(peakU f q₁ c' μ (uVal z) : ℝ)| / U₀⌋₊ + 1 : ℕ) : ℝ) ≤
              ((2 ^ (j₁ + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hlt.le
          push_cast at h1; dsimp only [R₁]; linarith [pow_succ (2 : ℝ) j₁]
        exact (div_le_iff₀ hU0_pos).mp ((Nat.lt_floor_add_one _).le.trans hltR)
      have hv_lt : |(peakV f q₁ c' μ (uInvVal z) : ℝ)| ≤ 2 * R₂ * U₀ := by
        have hlt : ⌊|(peakV f q₁ c' μ (uInvVal z) : ℝ)| / U₀⌋₊ + 1 < 2 ^ (j₂ + 1) := by
          rw [← hz.2.2.2]; exact Nat.lt_pow_succ_log_self (by norm_num) _
        have hltR : (⌊|(peakV f q₁ c' μ (uInvVal z) : ℝ)| / U₀⌋₊ : ℝ) + 1 ≤ 2 * R₂ := by
          have h1 : ((⌊|(peakV f q₁ c' μ (uInvVal z) : ℝ)| / U₀⌋₊ + 1 : ℕ) : ℝ) ≤
              ((2 ^ (j₂ + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hlt.le
          push_cast at h1; dsimp only [R₂]; linarith [pow_succ (2 : ℝ) j₂]
        exact (div_le_iff₀ hU0_pos).mp ((Nat.lt_floor_add_one _).le.trans hltR)
      have ht_abs : |(peakT f q₁ c' μ z : ℝ)| ≤ B_t := by
        have hc'R_pos : (0 : ℝ) < (c' : ℝ) := by positivity
        have hmul_eq : (peakT f q₁ c' μ z : ℝ) * (c' : ℝ) =
            (peakU f q₁ c' μ (uVal z) : ℝ) * (peakV f q₁ c' μ (uInvVal z) : ℝ) + ((q₁ : ℝ) ^ 2) := by
          exact_mod_cast peakT_mul_c'_eq (q₁ := q₁) (μ := μ) hf hc'_pos z
        have habs_mul : |(peakT f q₁ c' μ z : ℝ)| * (c' : ℝ) ≤ B_t * (c' : ℝ) := by
          calc
            |(peakT f q₁ c' μ z : ℝ)| * (c' : ℝ)
              = |(peakT f q₁ c' μ z : ℝ) * (c' : ℝ)| := by
                rw [abs_mul, abs_of_pos hc'R_pos]
            _ = |(peakU f q₁ c' μ (uVal z) : ℝ) * (peakV f q₁ c' μ (uInvVal z) : ℝ) + ((q₁ : ℝ) ^ 2)| := by
                rw [hmul_eq]
            _ ≤ |(peakU f q₁ c' μ (uVal z) : ℝ) * (peakV f q₁ c' μ (uInvVal z) : ℝ)| + |((q₁ : ℝ) ^ 2)| :=
                abs_add_le _ _
            _ = |(peakU f q₁ c' μ (uVal z) : ℝ)| * |(peakV f q₁ c' μ (uInvVal z) : ℝ)| + ((q₁ : ℝ) ^ 2) := by
                rw [abs_mul, abs_of_nonneg (sq_nonneg (q₁ : ℝ))]
            _ ≤ (2 * R₁ * U₀) * (2 * R₂ * U₀) + ((q₁ : ℝ) ^ 2) := add_le_add (mul_le_mul hu_lt hv_lt (abs_nonneg _) (by positivity)) le_rfl

            _ = B_t * (c' : ℝ) := by
                dsimp only [B_t, U₀]
                push_cast
                field_simp
                ring
        exact le_of_mul_le_mul_right habs_mul hc'R_pos
      simp only [Tbox, Finset.mem_filter, Finset.mem_Icc]
      have ht1 := abs_le.mp ht_abs
      have ht_lo : -⌊B_t⌋ ≤ peakT f q₁ c' μ z := by
        have hneg : -(peakT f q₁ c' μ z) ≤ ⌊B_t⌋ := Int.le_floor.mpr (by push_cast; linarith)
        omega
      exact ⟨⟨ht_lo, Int.le_floor.mpr ht1.2⟩, peakT_cong hf hq₁ hc'_pos z⟩
    have hfib_t : ∀ t₀ ∈ Tbox,
        ((Zb.filter (fun z => peakT f q₁ c' μ z = t₀)).card : ℝ) ≤ 6 * T := by
      intro t₀ _
      set P₀ : ℤ := t₀ * (c' : ℤ) - (q₁ : ℤ) ^ 2
      by_cases hP0 : P₀ = 0
      · have hemp : Zb.filter (fun z => peakT f q₁ c' μ z = t₀) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro z hz
          simp only [Zb, Finset.mem_filter, isZero, not_or] at hz
          have hmul := peakT_mul_c'_eq (q₁ := q₁) (μ := μ) hf hc'_pos z
          rw [hz.2] at hmul
          have huv0 : peakU f q₁ c' μ (uVal z) * peakV f q₁ c' μ (uInvVal z) = 0 := by
            dsimp only [P₀] at hP0; linarith
          rcases mul_eq_zero.mp huv0 with hu0 | hv0
          · exact hz.1.2.1.1 hu0
          · exact hz.1.2.1.2 hv0
        rw [hemp, Finset.card_empty, Nat.cast_zero]
        positivity
      · have hP_pos : 0 < P₀.natAbs := Int.natAbs_pos.mpr hP0

        by_cases hne : (Zb.filter (fun z => peakT f q₁ c' μ z = t₀)).Nonempty
        · obtain ⟨z₀, hz₀⟩ := hne
          simp only [Zb, Finset.mem_filter] at hz₀
          have hP_eq : P₀ = peakU f q₁ c' μ (uVal z₀) * peakV f q₁ c' μ (uInvVal z₀) := by
            have hmul := peakT_mul_c'_eq (q₁ := q₁) (μ := μ) hf hc'_pos z₀
            rw [hz₀.2] at hmul
            dsimp only [P₀]; linarith
          have hP_cap : (P₀.natAbs : ℝ) ≤ 10 ^ 24 * ((q₁ : ℝ) * L * Y) ^ 2 := by
            have hcast : (P₀.natAbs : ℝ) = |(peakU f q₁ c' μ (uVal z₀) : ℝ)| * |(peakV f q₁ c' μ (uInvVal z₀) : ℝ)| := by
              rw [hP_eq]
              have hm := Int.natCast_natAbs (peakU f q₁ c' μ (uVal z₀) * peakV f q₁ c' μ (uInvVal z₀))
              have h1 := congrArg (Int.cast (R := ℝ)) hm
              simp only [Int.cast_natCast, Int.cast_abs, Int.cast_mul] at h1
              rw [h1, abs_mul]
            rw [hcast]
            have hu_cap := peakU_abs_le (f := f) (q₁ := q₁) (c' := c') (μ := μ) (zVal := uVal z₀) hf hq₁ hc'_pos
            have hv_cap := peakV_abs_le (f := f) (q₁ := q₁) (c' := c') (μ := μ) (zInvVal := uInvVal z₀) hf hq₁ hc'_pos
            have hfc'_le : ((f * c' : ℕ) : ℝ) ≤ 10 ^ 7 * L * Y := by
              have h1 : ((f * c' : ℕ) : ℝ) = ((f * N' : ℕ) : ℝ) * (d : ℝ) := by
                dsimp only [c']; push_cast; ring
              rw [h1]
              have hdR : (d : ℝ) ≤ (D_top : ℝ) := Nat.cast_le.mpr hd_le
              calc
                ((f * N' : ℕ) : ℝ) * (d : ℝ) ≤ ((f * N' : ℕ) : ℝ) * (D_top : ℝ) := by gcongr
                _ ≤ ((f * N' : ℕ) : ℝ) * (10 ^ 7 * L * Y / ((f * N' : ℕ) : ℝ)) := by gcongr
                _ = 10 ^ 7 * L * Y := by field_simp
            have hD_cap : ((f * c' * q₁ : ℕ) : ℝ) / 2 ≤ 10 ^ 7 * ((q₁ : ℝ) * L * Y) := by
              have : ((f * c' * q₁ : ℕ) : ℝ) = ((f * c' : ℕ) : ℝ) * (q₁ : ℝ) := by push_cast; ring
              rw [this]
              nlinarith
            calc
              |(peakU f q₁ c' μ (uVal z₀) : ℝ)| * |(peakV f q₁ c' μ (uInvVal z₀) : ℝ)|
                ≤ (10 ^ 7 * ((q₁ : ℝ) * L * Y)) * (10 ^ 7 * ((q₁ : ℝ) * L * Y)) :=
                  mul_le_mul (hu_cap.trans hD_cap) (hv_cap.trans hD_cap) (abs_nonneg _) (by positivity)
              _ = 10 ^ 14 * ((q₁ : ℝ) * L * Y) ^ 2 := by ring
              _ ≤ 10 ^ 24 * ((q₁ : ℝ) * L * Y) ^ 2 := by nlinarith [sq_nonneg ((q₁ : ℝ) * L * Y)]

          set divSigned : Finset ℤ := P₀.natAbs.divisors.biUnion (fun a => ({(a : ℤ), -(a : ℤ)} : Finset ℤ))
          have hcard_inj : (Zb.filter (fun z => peakT f q₁ c' μ z = t₀)).card ≤
              (divSigned ×ˢ Finset.Icc (0 : ℤ) 2).card := by
            refine Finset.card_le_card_of_injOn
              (fun z => (peakU f q₁ c' μ (uVal z), peakM1 f q₁ c' μ (uVal z))) ?_ ?_
            · intro z hz
              rw [Finset.mem_coe] at hz ⊢
              simp only [Zb, Finset.mem_filter] at hz
              rw [Finset.mem_product]
              refine ⟨?_, peakM1_mem hf hq₁ hc'_pos hμ_lt (ZMod.val_lt (z : ZMod (f * c')))⟩
              have hmul := peakT_mul_c'_eq (q₁ := q₁) (μ := μ) hf hc'_pos z
              rw [hz.2] at hmul
              have huv : peakU f q₁ c' μ (uVal z) * peakV f q₁ c' μ (uInvVal z) = P₀ := by
                dsimp only [P₀]; linarith
              have hdvd_nat : (peakU f q₁ c' μ (uVal z)).natAbs ∣ P₀.natAbs := by
                rw [← huv, Int.natAbs_mul]
                exact dvd_mul_right _ _
              simp only [divSigned, Finset.mem_biUnion, Nat.mem_divisors, Finset.mem_insert,
                Finset.mem_singleton]
              refine ⟨(peakU f q₁ c' μ (uVal z)).natAbs, ⟨hdvd_nat, hP_pos.ne'⟩, ?_⟩
              rcases Int.natAbs_eq (peakU f q₁ c' μ (uVal z)) with hpos | hneg
              · exact Or.inl hpos
              · exact Or.inr (by omega)
            · intro z₁ _ z₂ _ heq
              exact z_eq_of_peakU_eq hf hq₁ hc'_pos z₁ z₂
                (congrArg Prod.fst heq) (congrArg Prod.snd heq)
          have hcard_ds : divSigned.card ≤ 2 * P₀.natAbs.divisors.card := by
            refine Finset.card_biUnion_le.trans ?_
            calc
              ∑ a ∈ P₀.natAbs.divisors, ({(a : ℤ), -(a : ℤ)} : Finset ℤ).card
                ≤ ∑ _a ∈ P₀.natAbs.divisors, 2 :=
                  Finset.sum_le_sum fun a _ => Finset.card_le_two
              _ = 2 * P₀.natAbs.divisors.card := by rw [Finset.sum_const, smul_eq_mul]; ring
          have hcard_le : ((Zb.filter (fun z => peakT f q₁ c' μ z = t₀)).card : ℝ) ≤
              6 * (P₀.natAbs.divisors.card : ℝ) := by
            have h1 : (Zb.filter (fun z => peakT f q₁ c' μ z = t₀)).card ≤
                6 * P₀.natAbs.divisors.card := by
              calc
                (Zb.filter (fun z => peakT f q₁ c' μ z = t₀)).card
                  ≤ divSigned.card * (Finset.Icc (0 : ℤ) 2).card := by
                    simpa [Finset.card_product] using hcard_inj
                _ ≤ (2 * P₀.natAbs.divisors.card) * 3 := by
                    have hI : (Finset.Icc (0 : ℤ) 2).card = 3 := by decide
                    rw [hI]
                    exact Nat.mul_le_mul_right 3 hcard_ds
                _ = 6 * P₀.natAbs.divisors.card := by ring
            exact_mod_cast h1
          exact hcard_le.trans (mul_le_mul_of_nonneg_left (h_tau P₀.natAbs hP_pos hP_cap) (by norm_num))
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
          positivity

    have hZb_card : (Zb.card : ℝ) ≤ 6 * T * (Tbox.card : ℝ) := by
      have hpart_t : (Zb.card : ℝ) = ∑ t₀ ∈ Tbox, ((Zb.filter (fun z => peakT f q₁ c' μ z = t₀)).card : ℝ) := by
        have hnat : Zb.card = ∑ t₀ ∈ Tbox, (Zb.filter (fun z => peakT f q₁ c' μ z = t₀)).card :=
          Finset.card_eq_sum_card_fiberwise (f := peakT f q₁ c' μ) (s := Zb) (t := Tbox)
            (fun z hz => hmap_t z hz)
        exact_mod_cast hnat
      rw [hpart_t]
      refine (Finset.sum_le_sum hfib_t).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact le_of_eq (by ring)
    have hTbox_card : (Tbox.card : ℝ) ≤
        1 + 8 * R₁ * R₂ * ((f : ℝ) ^ 2) * (c' : ℝ) * (q₁ : ℝ) * (g : ℝ) / (L ^ 2) +
          2 * (q₁ : ℝ) * (g : ℝ) / (c' : ℝ) := by
      have h1 := card_cong_sub_Icc_le hq1'_pos ((c' * μ ^ 2 : ℕ) : ℤ) hBt_nn
      refine h1.trans_eq ?_
      dsimp only [B_t]
      have hq1'ne : (q₁' : ℝ) ≠ 0 := by positivity
      have hgne : (g : ℝ) ≠ 0 := by positivity
      have hc'ne : (c' : ℝ) ≠ 0 := by positivity
      have hLne : L ≠ 0 := by positivity
      rw [hq1_fac]
      field_simp
      ring

    calc
      (1 / ((f * c' : ℕ) : ℝ)) * ∑ z ∈ Zb, wTerm d z
        ≤ (1 / ((f * c' : ℕ) : ℝ)) * ((Zb.card : ℝ) * (L ^ 2 / (R₁ * R₂))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine (Finset.sum_le_sum hwt_z).trans ?_
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (1 / ((f * c' : ℕ) : ℝ)) * ((6 * T * (Tbox.card : ℝ)) * (L ^ 2 / (R₁ * R₂))) := by
          gcongr
      _ ≤ (1 / ((f * c' : ℕ) : ℝ)) *
            ((6 * T * (1 + 8 * R₁ * R₂ * ((f : ℝ) ^ 2) * (c' : ℝ) * (q₁ : ℝ) * (g : ℝ) / (L ^ 2) +
              2 * (q₁ : ℝ) * (g : ℝ) / (c' : ℝ))) * (L ^ 2 / (R₁ * R₂))) := by
          gcongr
      _ = 6 * T * (L ^ 2 / ((f * N' : ℕ) : ℝ)) * (1 / R₁) * (1 / R₂) * (1 / (d : ℝ)) +
          48 * T * ((f * q₁ : ℕ) : ℝ) * (Nat.gcd d q₁ : ℝ) +
          12 * T * (((f * q₁ : ℕ) : ℝ) / (((f * N' : ℕ) : ℝ) ^ 2)) * L ^ 2 *
            (1 / R₁) * (1 / R₂) * ((Nat.gcd d q₁ : ℝ) / ((d : ℝ) ^ 2)) := by
          rw [← hg_eq]
          push_cast [c']
          have : (f : ℝ) ≠ 0 := by positivity
          have : (N' : ℝ) ≠ 0 := by positivity
          have : (d : ℝ) ≠ 0 := by positivity
          have : L ≠ 0 := by positivity
          have : R₁ ≠ 0 := hR1_pos.ne'
          have : R₂ ≠ 0 := hR2_pos.ne'
          field_simp
          ring

  have hNonZero :
      (∑ d ∈ Finset.Icc 1 D_top,
        (1 / ((f * (N' * d) : ℕ) : ℝ)) *
          ∑ z ∈ (unitRange (f * (N' * d))).filter (fun z => ¬ isZero d z), wTerm d z) ≤
      24 * T * (1 + Real.log (10 ^ 8 * L * Y)) * (L ^ 2 / ((f * N' : ℕ) : ℝ)) +
      8 * 10 ^ 9 * T ^ 2 * (1 + Real.log (10 ^ 8 * L * Y)) ^ 2 *
        (((f * q₁ : ℕ) : ℝ) / ((f * N' : ℕ) : ℝ) * L * Y) +
      96 * T ^ 2 * ((((f * q₁ : ℕ) : ℝ) / (((f * N' : ℕ) : ℝ) ^ 2)) * L ^ 2) := by
    refine (Finset.sum_le_sum hNonZero_d).trans ?_
    simp_rw [Finset.sum_add_distrib]
    have hT1 :
        (∑ d ∈ Finset.Icc 1 D_top, ∑ j₁ ∈ Finset.range (J_max + 1), ∑ j₂ ∈ Finset.range (J_max + 1),
          6 * T * (L ^ 2 / ((f * N' : ℕ) : ℝ)) * (1 / (2 : ℝ) ^ j₁) * (1 / (2 : ℝ) ^ j₂) * (1 / (d : ℝ))) ≤
        24 * T * (1 + Real.log (10 ^ 8 * L * Y)) * (L ^ 2 / ((f * N' : ℕ) : ℝ)) := by
      have hfac :
          (∑ d ∈ Finset.Icc 1 D_top, ∑ j₁ ∈ Finset.range (J_max + 1), ∑ j₂ ∈ Finset.range (J_max + 1),
            6 * T * (L ^ 2 / ((f * N' : ℕ) : ℝ)) * (1 / (2 : ℝ) ^ j₁) * (1 / (2 : ℝ) ^ j₂) * (1 / (d : ℝ))) =
          6 * T * (L ^ 2 / ((f * N' : ℕ) : ℝ)) *
            (∑ d ∈ Finset.Icc 1 D_top, (1 : ℝ) / (d : ℝ)) *
            (∑ j₁ ∈ Finset.range (J_max + 1), (1 : ℝ) / (2 : ℝ) ^ j₁) *
            (∑ j₂ ∈ Finset.range (J_max + 1), (1 : ℝ) / (2 : ℝ) ^ j₂) := by
        have hrew : ∀ d j₁ j₂ : ℕ,
            6 * T * (L ^ 2 / ((f * N' : ℕ) : ℝ)) * (1 / (2 : ℝ) ^ j₁) * (1 / (2 : ℝ) ^ j₂) * (1 / (d : ℝ)) =
            (6 * T * (L ^ 2 / ((f * N' : ℕ) : ℝ))) * ((1 / (d : ℝ)) * ((1 / (2 : ℝ) ^ j₁) * (1 / (2 : ℝ) ^ j₂))) := by
          intros; ring
        simp_rw [hrew, ← Finset.mul_sum, ← Finset.sum_mul]
        ring
      rw [hfac]
      have h1 := (harmonic_Icc_le_pt D_top hD_pos).trans hlogD_le
      have h2 := geom_half_sum_le_pt J_max
      have hsn1 : 0 ≤ ∑ d ∈ Finset.Icc 1 D_top, (1 : ℝ) / (d : ℝ) :=
        Finset.sum_nonneg fun _ _ => by positivity
      have hsn2 : 0 ≤ ∑ j₁ ∈ Finset.range (J_max + 1), (1 : ℝ) / (2 : ℝ) ^ j₁ :=
        Finset.sum_nonneg fun _ _ => by positivity
      calc
        6 * T * (L ^ 2 / ((f * N' : ℕ) : ℝ)) *
            (∑ d ∈ Finset.Icc 1 D_top, (1 : ℝ) / (d : ℝ)) *
            (∑ j₁ ∈ Finset.range (J_max + 1), (1 : ℝ) / (2 : ℝ) ^ j₁) *
            (∑ j₂ ∈ Finset.range (J_max + 1), (1 : ℝ) / (2 : ℝ) ^ j₂)
          ≤ 6 * T * (L ^ 2 / ((f * N' : ℕ) : ℝ)) *
              (1 + Real.log (10 ^ 8 * L * Y)) * 2 * 2 := by gcongr
        _ = 24 * T * (1 + Real.log (10 ^ 8 * L * Y)) * (L ^ 2 / ((f * N' : ℕ) : ℝ)) := by ring
    have hT2 :
        (∑ d ∈ Finset.Icc 1 D_top, ∑ j₁ ∈ Finset.range (J_max + 1), ∑ j₂ ∈ Finset.range (J_max + 1),
          48 * T * ((f * q₁ : ℕ) : ℝ) * (Nat.gcd d q₁ : ℝ)) ≤
        8 * 10 ^ 9 * T ^ 2 * (1 + Real.log (10 ^ 8 * L * Y)) ^ 2 *
          (((f * q₁ : ℕ) : ℝ) / ((f * N' : ℕ) : ℝ) * L * Y) := by
      have hfac :
          (∑ d ∈ Finset.Icc 1 D_top, ∑ j₁ ∈ Finset.range (J_max + 1), ∑ j₂ ∈ Finset.range (J_max + 1),
            48 * T * ((f * q₁ : ℕ) : ℝ) * (Nat.gcd d q₁ : ℝ)) =
          48 * T * ((f * q₁ : ℕ) : ℝ) * (((J_max + 1 : ℕ) : ℝ) ^ 2) *
            ∑ d ∈ Finset.Icc 1 D_top, (Nat.gcd d q₁ : ℝ) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
        ring
      rw [hfac]
      have hgcd := (sum_gcd_Icc_le D_top q₁ hq₁).trans
        (mul_le_mul htau_q1 hD_le_real (Nat.cast_nonneg _) (by positivity))
      have hJsq : ((J_max + 1 : ℕ) : ℝ) ^ 2 ≤ 16 * (1 + Real.log (10 ^ 8 * L * Y)) ^ 2 := by
        have := mul_le_mul hJ_bound hJ_bound (by positivity) (by positivity)
        nlinarith
      calc
        48 * T * ((f * q₁ : ℕ) : ℝ) * (((J_max + 1 : ℕ) : ℝ) ^ 2) *
            ∑ d ∈ Finset.Icc 1 D_top, (Nat.gcd d q₁ : ℝ)
          ≤ 48 * T * ((f * q₁ : ℕ) : ℝ) * (16 * (1 + Real.log (10 ^ 8 * L * Y)) ^ 2) *
              (T * (10 ^ 7 * L * Y / ((f * N' : ℕ) : ℝ))) := by gcongr
        _ = 768 * 10 ^ 7 * T ^ 2 * (1 + Real.log (10 ^ 8 * L * Y)) ^ 2 *
              (((f * q₁ : ℕ) : ℝ) / ((f * N' : ℕ) : ℝ) * L * Y) := by ring
        _ ≤ 8 * 10 ^ 9 * T ^ 2 * (1 + Real.log (10 ^ 8 * L * Y)) ^ 2 *
              (((f * q₁ : ℕ) : ℝ) / ((f * N' : ℕ) : ℝ) * L * Y) := by
            have : 0 ≤ T ^ 2 * (1 + Real.log (10 ^ 8 * L * Y)) ^ 2 *
                (((f * q₁ : ℕ) : ℝ) / ((f * N' : ℕ) : ℝ) * L * Y) := by positivity
            nlinarith
    have hT3 :
        (∑ d ∈ Finset.Icc 1 D_top, ∑ j₁ ∈ Finset.range (J_max + 1), ∑ j₂ ∈ Finset.range (J_max + 1),
          12 * T * (((f * q₁ : ℕ) : ℝ) / (((f * N' : ℕ) : ℝ) ^ 2)) * L ^ 2 *
            (1 / (2 : ℝ) ^ j₁) * (1 / (2 : ℝ) ^ j₂) * ((Nat.gcd d q₁ : ℝ) / ((d : ℝ) ^ 2))) ≤
        96 * T ^ 2 * ((((f * q₁ : ℕ) : ℝ) / (((f * N' : ℕ) : ℝ) ^ 2)) * L ^ 2) := by
      have hfac :
          (∑ d ∈ Finset.Icc 1 D_top, ∑ j₁ ∈ Finset.range (J_max + 1), ∑ j₂ ∈ Finset.range (J_max + 1),
            12 * T * (((f * q₁ : ℕ) : ℝ) / (((f * N' : ℕ) : ℝ) ^ 2)) * L ^ 2 *
              (1 / (2 : ℝ) ^ j₁) * (1 / (2 : ℝ) ^ j₂) * ((Nat.gcd d q₁ : ℝ) / ((d : ℝ) ^ 2))) =
          12 * T * ((((f * q₁ : ℕ) : ℝ) / (((f * N' : ℕ) : ℝ) ^ 2)) * L ^ 2) *
            (∑ d ∈ Finset.Icc 1 D_top, (Nat.gcd d q₁ : ℝ) / ((d : ℝ) ^ 2)) *
            (∑ j₁ ∈ Finset.range (J_max + 1), (1 : ℝ) / (2 : ℝ) ^ j₁) *
            (∑ j₂ ∈ Finset.range (J_max + 1), (1 : ℝ) / (2 : ℝ) ^ j₂) := by
        have hrew : ∀ d j₁ j₂ : ℕ,
            12 * T * (((f * q₁ : ℕ) : ℝ) / (((f * N' : ℕ) : ℝ) ^ 2)) * L ^ 2 *
              (1 / (2 : ℝ) ^ j₁) * (1 / (2 : ℝ) ^ j₂) * ((Nat.gcd d q₁ : ℝ) / ((d : ℝ) ^ 2)) =
            (12 * T * ((((f * q₁ : ℕ) : ℝ) / (((f * N' : ℕ) : ℝ) ^ 2)) * L ^ 2)) *
              (((Nat.gcd d q₁ : ℝ) / ((d : ℝ) ^ 2)) * ((1 / (2 : ℝ) ^ j₁) * (1 / (2 : ℝ) ^ j₂))) := by
          intros; ring
        simp_rw [hrew, ← Finset.mul_sum, ← Finset.sum_mul]
        ring
      rw [hfac]
      have hgcd2 : (∑ d ∈ Finset.Icc 1 D_top, (Nat.gcd d q₁ : ℝ) / ((d : ℝ) ^ 2)) ≤ 2 * T :=
        (sum_gcd_div_sq_Icc_le D_top q₁ hq₁).trans (mul_le_mul_of_nonneg_left htau_q1 (by norm_num))
      have h2 := geom_half_sum_le_pt J_max
      have hsn1 : 0 ≤ ∑ d ∈ Finset.Icc 1 D_top, (Nat.gcd d q₁ : ℝ) / ((d : ℝ) ^ 2) :=
        Finset.sum_nonneg fun _ _ => by positivity
      have hsn2 : 0 ≤ ∑ j₁ ∈ Finset.range (J_max + 1), (1 : ℝ) / (2 : ℝ) ^ j₁ :=
        Finset.sum_nonneg fun _ _ => by positivity
      calc
        12 * T * ((((f * q₁ : ℕ) : ℝ) / (((f * N' : ℕ) : ℝ) ^ 2)) * L ^ 2) *
            (∑ d ∈ Finset.Icc 1 D_top, (Nat.gcd d q₁ : ℝ) / ((d : ℝ) ^ 2)) *
            (∑ j₁ ∈ Finset.range (J_max + 1), (1 : ℝ) / (2 : ℝ) ^ j₁) *
            (∑ j₂ ∈ Finset.range (J_max + 1), (1 : ℝ) / (2 : ℝ) ^ j₂)
          ≤ 12 * T * ((((f * q₁ : ℕ) : ℝ) / (((f * N' : ℕ) : ℝ) ^ 2)) * L ^ 2) *
              (2 * T) * 2 * 2 := by gcongr
        _ = 96 * T ^ 2 * ((((f * q₁ : ℕ) : ℝ) / (((f * N' : ℕ) : ℝ) ^ 2)) * L ^ 2) := by ring
    exact add_le_add (add_le_add hT1 hT2) hT3

  have hT_le_Tsq : T ≤ T ^ 2 := by nlinarith
  have hlog_le_sq : 1 + Real.log (10 ^ 8 * L * Y) ≤ (1 + Real.log (10 ^ 8 * L * Y)) ^ 2 := by nlinarith
  have h1_le_logsq : (1 : ℝ) ≤ (1 + Real.log (10 ^ 8 * L * Y)) ^ 2 := by nlinarith
  have h1_le_Tsq : (1 : ℝ) ≤ T ^ 2 := by nlinarith
  have hA_nn : 0 ≤ L ^ 2 / ((f * N' : ℕ) : ℝ) := by positivity
  have hB_nn : 0 ≤ ((f * q₁ : ℕ) : ℝ) / ((f * N' : ℕ) : ℝ) * L * Y := by positivity
  have hC_nn : 0 ≤ ((f * q₁ : ℕ) : ℝ) / (((f * N' : ℕ) : ℝ) ^ 2) * L ^ 2 := by positivity
  have hZ1 : 6 * (1 + Real.log (10 ^ 8 * L * Y)) * (L ^ 2 / ((f * N' : ℕ) : ℝ)) ≤
      6 * T ^ 2 * (1 + Real.log (10 ^ 8 * L * Y)) ^ 2 * (L ^ 2 / ((f * N' : ℕ) : ℝ)) := by
    have hmul : 1 * (1 + Real.log (10 ^ 8 * L * Y)) ≤ T ^ 2 * (1 + Real.log (10 ^ 8 * L * Y)) ^ 2 :=
      mul_le_mul h1_le_Tsq hlog_le_sq (by positivity) (by positivity)
    calc
      6 * (1 + Real.log (10 ^ 8 * L * Y)) * (L ^ 2 / ((f * N' : ℕ) : ℝ))
        = 6 * (1 * (1 + Real.log (10 ^ 8 * L * Y))) * (L ^ 2 / ((f * N' : ℕ) : ℝ)) := by ring
      _ ≤ 6 * (T ^ 2 * (1 + Real.log (10 ^ 8 * L * Y)) ^ 2) * (L ^ 2 / ((f * N' : ℕ) : ℝ)) := by
          gcongr
      _ = _ := by ring
  have hN1 : 24 * T * (1 + Real.log (10 ^ 8 * L * Y)) * (L ^ 2 / ((f * N' : ℕ) : ℝ)) ≤
      24 * T ^ 2 * (1 + Real.log (10 ^ 8 * L * Y)) ^ 2 * (L ^ 2 / ((f * N' : ℕ) : ℝ)) := by
    have hmul : T * (1 + Real.log (10 ^ 8 * L * Y)) ≤ T ^ 2 * (1 + Real.log (10 ^ 8 * L * Y)) ^ 2 :=
      mul_le_mul hT_le_Tsq hlog_le_sq (by positivity) (by positivity)
    calc
      24 * T * (1 + Real.log (10 ^ 8 * L * Y)) * (L ^ 2 / ((f * N' : ℕ) : ℝ))
        = 24 * (T * (1 + Real.log (10 ^ 8 * L * Y))) * (L ^ 2 / ((f * N' : ℕ) : ℝ)) := by ring
      _ ≤ 24 * (T ^ 2 * (1 + Real.log (10 ^ 8 * L * Y)) ^ 2) * (L ^ 2 / ((f * N' : ℕ) : ℝ)) := by
          gcongr
      _ = _ := by ring
  have hN3 : 96 * T ^ 2 * ((((f * q₁ : ℕ) : ℝ) / (((f * N' : ℕ) : ℝ) ^ 2)) * L ^ 2) ≤
      96 * T ^ 2 * (1 + Real.log (10 ^ 8 * L * Y)) ^ 2 *
        ((((f * q₁ : ℕ) : ℝ) / (((f * N' : ℕ) : ℝ) ^ 2)) * L ^ 2) := by
    calc
      96 * T ^ 2 * ((((f * q₁ : ℕ) : ℝ) / (((f * N' : ℕ) : ℝ) ^ 2)) * L ^ 2)
        = (96 * T ^ 2) * 1 * ((((f * q₁ : ℕ) : ℝ) / (((f * N' : ℕ) : ℝ) ^ 2)) * L ^ 2) := by ring
      _ ≤ (96 * T ^ 2) * (1 + Real.log (10 ^ 8 * L * Y)) ^ 2 *
            ((((f * q₁ : ℕ) : ℝ) / (((f * N' : ℕ) : ℝ) ^ 2)) * L ^ 2) := by gcongr
      _ = _ := by ring
  refine hsplit_all.trans ?_
  have hsum_le := add_le_add (hZero.trans hZ1) (hNonZero.trans (add_le_add (add_le_add hN1 le_rfl) hN3))
  refine hsum_le.trans ?_
  have hM_nn : 0 ≤ T ^ 2 * (1 + Real.log (10 ^ 8 * L * Y)) ^ 2 := by positivity
  calc
    6 * T ^ 2 * (1 + Real.log (10 ^ 8 * L * Y)) ^ 2 * (L ^ 2 / ((f * N' : ℕ) : ℝ)) +
        (24 * T ^ 2 * (1 + Real.log (10 ^ 8 * L * Y)) ^ 2 * (L ^ 2 / ((f * N' : ℕ) : ℝ)) +
          8 * 10 ^ 9 * T ^ 2 * (1 + Real.log (10 ^ 8 * L * Y)) ^ 2 *
            (((f * q₁ : ℕ) : ℝ) / ((f * N' : ℕ) : ℝ) * L * Y) +
          96 * T ^ 2 * (1 + Real.log (10 ^ 8 * L * Y)) ^ 2 *
            ((((f * q₁ : ℕ) : ℝ) / (((f * N' : ℕ) : ℝ) ^ 2)) * L ^ 2))
      = (T ^ 2 * (1 + Real.log (10 ^ 8 * L * Y)) ^ 2) *
          (30 * (L ^ 2 / ((f * N' : ℕ) : ℝ)) +
           8 * 10 ^ 9 * (((f * q₁ : ℕ) : ℝ) / ((f * N' : ℕ) : ℝ) * L * Y) +
           96 * (((f * q₁ : ℕ) : ℝ) / (((f * N' : ℕ) : ℝ) ^ 2) * L ^ 2)) := by ring
    _ ≤ (T ^ 2 * (1 + Real.log (10 ^ 8 * L * Y)) ^ 2) *
          ((10 : ℝ) ^ 11 * (L ^ 2 / ((f * N' : ℕ) : ℝ) +
            ((f * q₁ : ℕ) : ℝ) / ((f * N' : ℕ) : ℝ) * L * Y +
            ((f * q₁ : ℕ) : ℝ) / (((f * N' : ℕ) : ℝ) ^ 2) * L ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ hM_nn
        nlinarith
    _ = _ := by ring

end

end MaynardReduction.TripleSpectrum.Raised.PointwiseRationalMass

-- Twisting and sign reduction from SingleLevelKloosterman and TripleRoughBFICompletion.
namespace MaynardReduction.TripleSpectrum.Raised.SingleLevelKloosterman

open Finset MeasureTheory Set Filter
open MaynardReduction.TripleSpectrum.Raised MaynardReduction.TripleSpectrum.Raised.Additive
open Erdos287 Erdos287.MaassPoincare Erdos287.KuznetsovRadial Erdos287.BesselTransform
open Erdos287.DoubleHeight
open Erdos287.SpectralResolution Erdos287.SpectralProbe Erdos287.SpectralProbe.ExchangeBudget
open Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound Erdos287.ClassicalDI.IntervalMean
open Erdos287.DIBilinear Erdos287.DIAverage Erdos287.DIMellin Erdos287.PairPrimeMoment
open MaynardReduction.TripleSpectrum.Raised.RationalPhaseMass
open MaynardReduction.TripleSpectrum.Raised.RationalPhaseMass.PhaseFamily
open MaynardReduction.TripleSpectrum.Raised.PointwiseRationalMass
open scoped Topology ComplexConjugate SchwartzMap FourierTransform ContDiff

noncomputable section

theorem pointwise_rational_phase_l_mass_twist
    {f q₁ N' μ : ℕ} (hf : 0 < f) (hq₁ : 0 < q₁) (hN' : 0 < N')
    (hμ_lt : μ < f * q₁) (hcop_N : Nat.Coprime N' q₁) (hcop_μ : Nat.Coprime μ q₁)
    {L Y W T L₀ : ℝ} (hL : 1 ≤ L) (hY : 1 ≤ Y) (hW : 0 ≤ W) (hT : 1 ≤ T) (hL₀ : 0 < L₀)
    (w τ : ℝ) (hw : |w| ≤ W / L)
    (h_tau : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ 10 ^ 24 * ((q₁ : ℝ) * L * Y) ^ 2 →
      (m.divisors.card : ℝ) ≤ T) :
    IntervalMean.surfaceMass (Nat.mul_pos hf hN') Y (natCarrier (DIMellin.frequencyWindow L))
      (fun n => Additive.phase ((n : ℝ) * (((μ : ℝ) / ((f * q₁ : ℕ) : ℝ)) - w)) *
        geometricMellinPhase τ ((n : ℝ) / L₀))
      (natCarrier_nonzero _ (fun _ hn => frequencyWindow_pos hn)) ≤
    (1 + 4 * Real.pi * |τ|) ^ 2 *
      (16 * (2 * Real.exp 301200 * (1 + Real.log (2 * Y)) * 10000000000000 *
        (1 + L / ((f * N' : ℕ) : ℝ)) * (3 * L) +
        144 * density6Cost * (1 + W) ^ 2 *
          ((10 : ℝ) ^ 11 * T ^ 2 * (1 + Real.log (10 ^ 8 * L * Y)) ^ 2 *
            (L ^ 2 / ((f * N' : ℕ) : ℝ) +
              ((f * q₁ : ℕ) : ℝ) / ((f * N' : ℕ) : ℝ) * L * Y +
              ((f * q₁ : ℕ) : ℝ) / (((f * N' : ℕ) : ℝ) ^ 2) * L ^ 2)))) := by
  let q : ℕ+ := ⟨f * N', Nat.mul_pos hf hN'⟩
  have h1 := surfaceMass_phase_logTwist_le_unitSum hL hY hW hL₀ q
    ((μ : ℝ) / ((f * q₁ : ℕ) : ℝ)) w τ hw
  have h2 := pointwise_phaseUnitSum_le hf hq₁ hN' hμ_lt hcop_N hcop_μ hL hY hT h_tau
  have hτ1 : (1 : ℝ) ≤ (1 + 4 * Real.pi * |τ|) ^ 2 := by
    have : 0 ≤ 4 * Real.pi * |τ| := by positivity
    nlinarith
  have hd6 := density6Cost_nonneg
  have hlogY : 0 ≤ 1 + Real.log (2 * Y) := by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * Y by linarith)]
  refine h1.trans ?_
  calc
    16 * (2 * Real.exp 301200 * (1 + Real.log (2 * Y)) * 10000000000000 *
        (1 + L / ((f * N' : ℕ) : ℝ)) * (3 * L) +
        144 * density6Cost * (1 + W) ^ 2 * (1 + 4 * Real.pi * |τ|) ^ 2 *
          phaseUnitSum (f * N') L Y ((μ : ℝ) / ((f * q₁ : ℕ) : ℝ)))
      ≤ 16 * ((1 + 4 * Real.pi * |τ|) ^ 2 *
          (2 * Real.exp 301200 * (1 + Real.log (2 * Y)) * 10000000000000 *
            (1 + L / ((f * N' : ℕ) : ℝ)) * (3 * L)) +
        144 * density6Cost * (1 + W) ^ 2 * (1 + 4 * Real.pi * |τ|) ^ 2 *
          ((10 : ℝ) ^ 11 * T ^ 2 * (1 + Real.log (10 ^ 8 * L * Y)) ^ 2 *
            (L ^ 2 / ((f * N' : ℕ) : ℝ) +
              ((f * q₁ : ℕ) : ℝ) / ((f * N' : ℕ) : ℝ) * L * Y +
              ((f * q₁ : ℕ) : ℝ) / (((f * N' : ℕ) : ℝ) ^ 2) * L ^ 2))) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num)
        · exact le_mul_of_one_le_left (by positivity) hτ1
        · exact mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

lemma star_phase (x : ℝ) : star (Additive.phase x) = Additive.phase (-x) := by
  unfold Additive.phase
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [Complex.conj_I, Complex.conj_ofReal, map_ofNat]

lemma star_geometricMellinPhase (t x : ℝ) :
    star (geometricMellinPhase t x) = geometricMellinPhase (-t) x := by
  unfold geometricMellinPhase
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [Complex.conj_I, Complex.conj_ofReal, map_ofNat]

private lemma bandCoefficientVector_congr {N : ℕ} (hN : 0 < N) (T : ℝ) (I : Finset ℤ)
    (a b : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) (hab : ∀ n ∈ I, a n = b n) :
    Erdos287.SpectralProbe.bandCoefficientVector hN T I a hn0 =
      Erdos287.SpectralProbe.bandCoefficientVector hN T I b hn0 := by
  unfold Erdos287.SpectralProbe.bandCoefficientVector
  exact Finset.sum_congr rfl fun n _ => by rw [hab n.val n.property]

private lemma surfaceMass_congr_coeff {N : ℕ} (hN : 0 < N) (Y : ℝ) (I : Finset ℤ)
    (a b : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) (hab : ∀ n ∈ I, a n = b n) :
    IntervalMean.surfaceMass hN Y I a hn0 = IntervalMean.surfaceMass hN Y I b hn0 := by
  unfold IntervalMean.surfaceMass
  rw [bandCoefficientVector_congr hN (1 / 4) I (fun n => star (a n)) (fun n => star (b n)) hn0
    (fun n hn => by rw [hab n hn])]

theorem pointwise_rational_phase_l_mass_dualSign
    (σ_pos ρ_pos : Bool) {f q₁ N' μ : ℕ} (hf : 0 < f) (hq₁ : 0 < q₁) (hN' : 0 < N')
    (hμ_lt : μ < f * q₁) (hcop_N : Nat.Coprime N' q₁) (hcop_μ : Nat.Coprime μ q₁)
    {P Y W T : ℝ} (hP : 1 ≤ P) (hY : 1 ≤ Y) (hW : 0 ≤ W) (hT : 1 ≤ T)
    (w τ : ℝ) (hw : |w| ≤ W / P)
    (h_tau : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ 10 ^ 24 * ((q₁ : ℝ) * P * Y) ^ 2 →
      (m.divisors.card : ℝ) ≤ T) :
    let same := (σ_pos == ρ_pos)
    let a : ℕ → ℂ := fun p => Additive.phase
      ((if σ_pos then (p : ℝ) else -(p : ℝ)) * (((μ : ℝ) / ((f * q₁ : ℕ) : ℝ)) - w))
    IntervalMean.surfaceMass (Nat.mul_pos hf hN') Y (natCarrier (DIMellin.frequencyWindow P))
      (fun n => if same
        then natCoefficient (fun m => a m * geometricMellinPhase (τ / 2) ((m : ℝ) / P)) n
        else star (natCoefficient (fun m => a m * geometricMellinPhase (τ / 2) ((m : ℝ) / P)) n))
      (natCarrier_nonzero _ (fun _ hm => frequencyWindow_pos hm)) ≤
    64 * (1 + |τ|) ^ 2 *
      (16 * (2 * Real.exp 301200 * (1 + Real.log (2 * Y)) * 10000000000000 *
        (1 + P / ((f * N' : ℕ) : ℝ)) * (3 * P) +
        144 * density6Cost * (1 + W) ^ 2 *
          ((10 : ℝ) ^ 11 * T ^ 2 * (1 + Real.log (10 ^ 8 * P * Y)) ^ 2 *
            (P ^ 2 / ((f * N' : ℕ) : ℝ) +
              ((f * q₁ : ℕ) : ℝ) / ((f * N' : ℕ) : ℝ) * P * Y +
              ((f * q₁ : ℕ) : ℝ) / (((f * N' : ℕ) : ℝ) ^ 2) * P ^ 2)))) := by
  intro same a
  have hBpos : 0 < f * q₁ := Nat.mul_pos hf hq₁
  have hBR : (0 : ℝ) < ((f * q₁ : ℕ) : ℝ) := by exact_mod_cast hBpos
  have hPpos : 0 < P := lt_of_lt_of_le zero_lt_one hP

  let μ' : ℕ := if ρ_pos then μ else (f * q₁ - μ) % (f * q₁)
  let w' : ℝ := if ρ_pos then w else -w
  let τ' : ℝ := if same then τ / 2 else -(τ / 2)
  have hμ'_lt : μ' < f * q₁ := by
    dsimp only [μ']; split_ifs
    · exact hμ_lt
    · exact Nat.mod_lt _ hBpos
  have hcop_μ' : Nat.Coprime μ' q₁ := by
    dsimp only [μ']; split_ifs
    · exact hcop_μ
    · by_cases hμ0 : μ = 0
      · subst hμ0; simpa using hcop_μ
      · have hmod : (f * q₁ - μ) % (f * q₁) = f * q₁ - μ := Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        refine Nat.coprime_of_dvd fun p hp hpd hpq => ?_
        have hpfq : p ∣ f * q₁ := hpq.trans (dvd_mul_left q₁ f)
        have hpμ : p ∣ μ := by
          have := Nat.dvd_sub hpfq hpd
          rwa [Nat.sub_sub_self hμ_lt.le] at this
        exact hp.not_dvd_one (hcop_μ.gcd_eq_one ▸ Nat.dvd_gcd hpμ hpq)
  have hw' : |w'| ≤ W / P := by dsimp only [w']; split_ifs <;> simpa using hw
  have hcoeff_eq : ∀ n ∈ natCarrier (DIMellin.frequencyWindow P),
      (if same
        then natCoefficient (fun m => a m * geometricMellinPhase (τ / 2) ((m : ℝ) / P)) n
        else star (natCoefficient (fun m => a m * geometricMellinPhase (τ / 2) ((m : ℝ) / P)) n)) =
      Additive.phase ((n : ℝ) * (((μ' : ℝ) / ((f * q₁ : ℕ) : ℝ)) - w')) *
        geometricMellinPhase τ' ((n : ℝ) / P) := by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
    have hphase_neg : Additive.phase (-(m : ℝ) * (((μ : ℝ) / ((f * q₁ : ℕ) : ℝ)) - w)) =
        Additive.phase ((m : ℝ) * ((((f * q₁ - μ) % (f * q₁) : ℕ) : ℝ) / ((f * q₁ : ℕ) : ℝ) - (-w))) := by
      by_cases hμ0 : μ = 0
      · subst hμ0; simp
      · have hmod : (f * q₁ - μ) % (f * q₁) = f * q₁ - μ := Nat.mod_eq_of_lt (by omega)
        rw [hmod, Nat.cast_sub hμ_lt.le]
        have hdiff : (m : ℝ) * (((((f * q₁ : ℕ) : ℝ) - (μ : ℝ)) / ((f * q₁ : ℕ) : ℝ)) - (-w)) =
            ((m : ℤ) : ℝ) + (-(m : ℝ) * (((μ : ℝ) / ((f * q₁ : ℕ) : ℝ)) - w)) := by
          push_cast; field_simp [hBR.ne']; ring
        rw [hdiff, Additive.phase_add, Additive.phase_int, one_mul]
    have hnc : natCoefficient (fun k => a k * geometricMellinPhase (τ / 2) ((k : ℝ) / P)) (Int.ofNat m) =
        a m * geometricMellinPhase (τ / 2) ((m : ℝ) / P) := by
      simp [natCoefficient]
    have hm_cast : ((Int.ofNat m : ℤ) : ℝ) = (m : ℝ) := by simp
    rw [hnc, hm_cast]
    dsimp only [same, a, μ', w', τ']
    cases σ_pos <;> cases ρ_pos <;> simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
      Bool.true_eq_false, beq_iff_eq, star_mul', star_phase, star_geometricMellinPhase]
    · exact congrArg (· * _) (by simpa [neg_mul] using hphase_neg)
    · congr 1; congr 1; ring
    · exact congrArg (· * _) (by rw [← neg_mul]; exact hphase_neg)
  have hsm_eq := surfaceMass_congr_coeff (Nat.mul_pos hf hN') Y (natCarrier (DIMellin.frequencyWindow P))
    _ _ (natCarrier_nonzero _ (fun _ hm => frequencyWindow_pos hm)) hcoeff_eq
  rw [hsm_eq]
  have hpt := pointwise_rational_phase_l_mass_twist hf hq₁ hN' hμ'_lt hcop_N hcop_μ'
    hP hY hW hT hPpos w' τ' hw' h_tau
  refine hpt.trans ?_
  have hτ_bd : (1 + 4 * Real.pi * |τ'|) ^ 2 ≤ 64 * (1 + |τ|) ^ 2 := by
    have hτabs : |τ'| = |τ| / 2 := by
      dsimp only [τ']; split_ifs <;> simp [abs_div]
    rw [hτabs]
    have h1 : 1 + 4 * Real.pi * (|τ| / 2) ≤ 8 * (1 + |τ|) := by
      nlinarith only [Real.pi_lt_four, abs_nonneg τ]
    have h0 : 0 ≤ 1 + 4 * Real.pi * (|τ| / 2) := add_nonneg zero_le_one (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (div_nonneg (abs_nonneg τ) (by norm_num)))

    calc (1 + 4 * Real.pi * (|τ| / 2)) ^ 2 ≤ (8 * (1 + |τ|)) ^ 2 := pow_le_pow_left₀ h0 h1 2
      _ = 64 * (1 + |τ|) ^ 2 := by ring
  have hd6 : 0 ≤ density6Cost := density6Cost_nonneg
  have hlogY : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith only [hY])
  have hlogPY : 0 ≤ Real.log (10 ^ 8 * P * Y) := Real.log_nonneg (by nlinarith only [hP, hY])
  have hfn_nn : (0 : ℝ) ≤ ((f * N' : ℕ) : ℝ) := Nat.cast_nonneg _
  have hfq_nn : (0 : ℝ) ≤ ((f * q₁ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hrhs_nn : 0 ≤ 16 * (2 * Real.exp 301200 * (1 + Real.log (2 * Y)) * 10000000000000 *
        (1 + P / ((f * N' : ℕ) : ℝ)) * (3 * P) +
        144 * density6Cost * (1 + W) ^ 2 *
          ((10 : ℝ) ^ 11 * T ^ 2 * (1 + Real.log (10 ^ 8 * P * Y)) ^ 2 *
            (P ^ 2 / ((f * N' : ℕ) : ℝ) +
              ((f * q₁ : ℕ) : ℝ) / ((f * N' : ℕ) : ℝ) * P * Y +
              ((f * q₁ : ℕ) : ℝ) / (((f * N' : ℕ) : ℝ) ^ 2) * P ^ 2))) := by
    refine mul_nonneg (by norm_num) (add_nonneg ?_ ?_)
    · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le)
        (by linarith only [hlogY])) (by norm_num)) (add_nonneg zero_le_one (div_nonneg hPpos.le hfn_nn)))
        (mul_nonneg (by norm_num) hPpos.le)
    · exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hd6) (sq_nonneg _))
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _))
          (add_nonneg (add_nonneg (div_nonneg (sq_nonneg _) hfn_nn)
            (mul_nonneg (mul_nonneg (div_nonneg hfq_nn hfn_nn) hPpos.le) (zero_le_one.trans hY)))
            (mul_nonneg (div_nonneg hfq_nn (sq_nonneg _)) (sq_nonneg _))))
  exact mul_le_mul_of_nonneg_right hτ_bd hrhs_nn

end

end MaynardReduction.TripleSpectrum.Raised.SingleLevelKloosterman

namespace MaynardReduction.TripleSpectrum

open Finset MeasureTheory Filter
open Erdos287 Erdos287.ClassicalDI Erdos287.ClassicalDI.IntervalMean
open Erdos287.DIBilinear Erdos287.DIAverage Erdos287.DIMellin Erdos287.PairPrimeMoment
open MaynardReduction.TripleSpectrum.Raised.Additive
open MaynardReduction.TripleSpectrum.Raised.SingleLevelKloosterman
open scoped BigOperators Topology ComplexConjugate

noncomputable section

-- Use an actual finite divisor envelope, not an unproved asymptotic estimate.
def divisorEnvelope (B : ℕ) (P Z : ℝ) : ℝ :=
  ((max 1 ((Finset.Icc 1 ⌊10 ^ 24 * ((B : ℝ) * P * Z) ^ 2⌋₊).sup
    (fun m : ℕ => m.divisors.card)) : ℕ) : ℝ)

set_option maxHeartbeats 800000 in
theorem divisorEnvelope_one (B : ℕ) (P Z : ℝ) : 1 ≤ divisorEnvelope B P Z := by
  unfold divisorEnvelope
  exact (Nat.cast_one (R := ℝ)).symm.le.trans (Nat.cast_le.mpr (le_max_left _ _))

theorem divisorEnvelope_ge {q B : ℕ} {P Z : ℝ} (hq : q ≤ B) (hP : 1 ≤ P) (hZ : 1 ≤ Z)
    (m : ℕ) (hm : 1 ≤ m) (hu : (m : ℝ) ≤ 10 ^ 24 * ((q : ℝ) * P * Z) ^ 2) :
    (m.divisors.card : ℝ) ≤ divisorEnvelope B P Z := by
  have htop : (m : ℝ) ≤ 10 ^ 24 * ((B : ℝ) * P * Z) ^ 2 := hu.trans (by gcongr)
  have hmem : m ∈ Finset.Icc 1 ⌊10 ^ 24 * ((B : ℝ) * P * Z) ^ 2⌋₊ :=
    Finset.mem_Icc.mpr ⟨hm, Nat.le_floor htop⟩
  unfold divisorEnvelope
  exact Nat.cast_le.mpr ((Finset.le_sup (f := fun m : ℕ => m.divisors.card) hmem).trans
    (le_max_right _ _))

def raisedShift (B : ℕ) (P C D : ℝ) : ℝ := D * 10 / ((B : ℝ) * C) * P

def raisedBudget (N B : ℕ) (P C D : ℝ) : ℝ :=
  let Z := (N : ℝ) / B
  64 * (16 * (2 * Real.exp 301200 * (1 + Real.log (2 * Z)) * 10000000000000 *
    (1 + P / (N : ℝ)) * (3 * P) +
    144 * density6Cost * (1 + raisedShift B P C D) ^ 2 *
      ((10 : ℝ) ^ 11 * divisorEnvelope B P Z ^ 2 * (1 + Real.log (10 ^ 8 * P * Z)) ^ 2 *
        ((1 + 2 * P / (N : ℝ)) * P))))

private lemma raised_peak_payment {N B : ℕ} (hB : 0 < B) (hBN : B ≤ N) (P : ℝ) :
    P ^ 2 / (N : ℝ) + (B : ℝ) / (N : ℝ) * P * ((N : ℝ) / B) +
      (B : ℝ) / ((N : ℝ) ^ 2) * P ^ 2 ≤ (1 + 2 * P / (N : ℝ)) * P := by
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hN' : (0 : ℝ) < N := by exact_mod_cast hB.trans_le hBN
  have hmid : (B : ℝ) / (N : ℝ) * P * ((N : ℝ) / B) = P := by field_simp
  have hlast : (B : ℝ) / ((N : ℝ) ^ 2) * P ^ 2 ≤ P ^ 2 / (N : ℝ) := by
    have hr : (B : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN').mpr (by exact_mod_cast hBN)
    calc
      _ = ((B : ℝ) / (N : ℝ)) * (P ^ 2 / (N : ℝ)) := by ring
      _ ≤ 1 * (P ^ 2 / (N : ℝ)) := mul_le_mul_of_nonneg_right hr (by positivity)
      _ = _ := one_mul _
  rw [hmid]
  exact (add_le_add le_rfl hlast).trans_eq (by ring)

private lemma raisedBudget_nonneg {N B : ℕ} {P : ℝ} (hB : 0 < B) (hBN : B ≤ N)
    (hP : 1 ≤ P) (C D : ℝ) : 0 ≤ raisedBudget N B P C D := by
  have hZ : 1 ≤ (N : ℝ) / B :=
    (one_le_div (by exact_mod_cast hB : (0 : ℝ) < B)).mpr (by exact_mod_cast hBN)
  have hl : 0 ≤ Real.log (2 * ((N : ℝ) / B)) := Real.log_nonneg (by linarith)
  have hd6 := density6Cost_nonneg
  dsimp only [raisedBudget]
  positivity

-- This coefficient is exactly the first column of stageB_family_spectral_bound_varS.
def raisedCoeff (σ_pos ρ_pos : Bool) (B μ : ℕ) (P C D y τ : ℝ) (n : ℤ) : ℂ :=
  let a : ℕ → ℂ := fun m =>
    slicePhase ((if σ_pos then (m : ℝ) else -(m : ℝ)) *
      (((μ : ℝ) / B) - D * y / ((B : ℝ) * C))) *
      geometricMellinPhase (τ / 2) ((m : ℝ) / P)
  if (σ_pos == ρ_pos) then natCoefficient a n else star (natCoefficient a n)

set_option maxHeartbeats 1500000 in
private theorem raised_first_column_factored (σ_pos ρ_pos : Bool)
    {N B f q M μ : ℕ} (hN : 0 < N) (hB : 0 < B) (hBN : B ≤ N)
    (hf : 0 < f) (hq : 0 < q) (hM : 0 < M) (hN_eq : f * M = N) (hB_eq : f * q = B)
    (hμ : μ < B) (hMq : Nat.Coprime M q) (hμq : Nat.Coprime μ q)
    {P C D : ℝ} (hP : 1 ≤ P) (hC : 0 < C) (hD : 0 < D)
    (y : ℝ) (hy : y ∈ Set.Icc ((1 : ℝ) / 10) 10) (τ : ℝ) :
    IntervalMean.surfaceMass hN ((N : ℝ) / B) (natCarrier (DIMellin.frequencyWindow P))
      (raisedCoeff σ_pos ρ_pos B μ P C D y τ)
      (natCarrier_nonzero _ (fun _ hm => frequencyWindow_pos hm)) ≤
    (1 + |τ|) ^ 2 * raisedBudget N B P C D := by
  subst N
  subst B
  let Z := ((f * M : ℕ) : ℝ) / ((f * q : ℕ) : ℝ)
  let W := raisedShift (f * q) P C D
  have hZ : 1 ≤ Z :=
    (one_le_div (by exact_mod_cast hB : (0 : ℝ) < ((f * q : ℕ) : ℝ))).mpr (by exact_mod_cast hBN)
  have hW : 0 ≤ W := by dsimp only [W, raisedShift]; positivity
  have hP' : 0 < P := zero_lt_one.trans_le hP
  have hy' : 0 ≤ y := (by norm_num : (0 : ℝ) ≤ 1 / 10).trans hy.1
  have hw : |D * y / (((f * q : ℕ) : ℝ) * C)| ≤ W / P := by
    rw [abs_of_nonneg (by positivity)]
    dsimp only [W, raisedShift]
    rw [mul_div_cancel_right₀ _ hP'.ne']
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy.2 hD.le) (by positivity)
  have hqB : q ≤ f * q := Nat.le_mul_of_pos_left q hf
  have hp := pointwise_rational_phase_l_mass_dualSign σ_pos ρ_pos hf hq hM hμ hMq hμq
    hP hZ hW (divisorEnvelope_one (f * q) P Z) (D * y / (((f * q : ℕ) : ℝ) * C)) τ hw
    (divisorEnvelope_ge hqB hP hZ)
  refine hp.trans ?_
  dsimp only [raisedBudget, Z, W]
  rw [mul_comm (64 : ℝ) ((1 + |τ|) ^ 2), mul_assoc]
  have hd6 := density6Cost_nonneg
  have hpay := raised_peak_payment hB hBN P
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpay (by positivity))
      (by positivity))) (by positivity)) (by positivity)) (by positivity)

theorem raised_first_column (σ_pos ρ_pos : Bool)
    {N B μ : ℕ} (hN : 0 < N) (hB : 0 < B) (hBN : B ≤ N)
    (hμ : μ < B) (hμq : Nat.Coprime μ (B / Nat.gcd B N))
    {P C D : ℝ} (hP : 1 ≤ P) (hC : 0 < C) (hD : 0 < D)
    (y : ℝ) (hy : y ∈ Set.Icc ((1 : ℝ) / 10) 10) (τ : ℝ) :
    IntervalMean.surfaceMass hN ((N : ℝ) / B) (natCarrier (DIMellin.frequencyWindow P))
      (raisedCoeff σ_pos ρ_pos B μ P C D y τ)
      (natCarrier_nonzero _ (fun _ hm => frequencyWindow_pos hm)) ≤
    (1 + |τ|) ^ 2 * raisedBudget N B P C D := by
  have hf := Nat.gcd_pos_of_pos_left N hB
  have hq := Nat.div_pos (Nat.le_of_dvd hB (Nat.gcd_dvd_left B N)) hf
  have hM := Nat.div_pos (Nat.le_of_dvd hN (Nat.gcd_dvd_right B N)) hf
  exact raised_first_column_factored σ_pos ρ_pos hN hB hBN hf hq hM
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right B N)) (Nat.mul_div_cancel' (Nat.gcd_dvd_left B N))
    hμ (Nat.coprime_div_gcd_div_gcd hf).symm hμq hP hC hD y hy τ

theorem raised_first_mass_varS {ι : Type*} [DecidableEq ι]
    (Idx : Finset ι) (σ_pos ρ_pos : Bool) (S B μ r₂ : ι → ℕ)
    (hS : ∀ i ∈ Idx, 0 < S i) (hB : ∀ i ∈ Idx, 0 < B i) (hr₂ : ∀ i ∈ Idx, 0 < r₂ i)
    (hBN : ∀ i ∈ Idx, B i ≤ r₂ i * S i)
    (hμ : ∀ i ∈ Idx, μ i < B i)
    (hμq : ∀ i ∈ Idx, Nat.Coprime (μ i) (B i / Nat.gcd (B i) (r₂ i * S i)))
    {P C D : ℝ} (hP : 1 ≤ P) (hC : 0 < C) (hD : 0 < D)
    (y : ℝ) (hy : y ∈ Set.Icc ((1 : ℝ) / 10) 10) (τ : ℝ) :
    (∑ i ∈ Idx.attach,
      IntervalMean.surfaceMass (Nat.mul_pos (hr₂ i.val i.property) (hS i.val i.property))
        (((r₂ i.val * S i.val : ℕ) : ℝ) / (B i.val : ℝ))
        (natCarrier (DIMellin.frequencyWindow P))
        (raisedCoeff σ_pos ρ_pos (B i.val) (μ i.val) P C D y τ)
        (natCarrier_nonzero _ (fun _ hm => frequencyWindow_pos hm))) ≤
    (1 + |τ|) ^ 2 * (∑ i ∈ Idx, raisedBudget (r₂ i * S i) (B i) P C D) := by
  calc
    _ ≤ ∑ i ∈ Idx.attach, (1 + |τ|) ^ 2 * raisedBudget (r₂ i.val * S i.val) (B i.val) P C D :=
      Finset.sum_le_sum fun i _ => raised_first_column σ_pos ρ_pos
        (Nat.mul_pos (hr₂ i.val i.property) (hS i.val i.property)) (hB i.val i.property)
        (hBN i.val i.property) (hμ i.val i.property) (hμq i.val i.property) hP hC hD y hy τ
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_attach Idx (fun i => raisedBudget (r₂ i * S i) (B i) P C D)]

-- Mode B. The second column is arbitrary; the first rises from N / P to N / B.
-- All masses have been eliminated from the hypotheses.
set_option maxHeartbeats 2200000 in
theorem stageB_family_rational {ι : Type*} [DecidableEq ι]
    (Idx : Finset ι) (σ_pos ρ_pos : Bool)
    (S B μ r₂ : ι → ℕ)
    (hS : ∀ i ∈ Idx, 0 < S i) (hB : ∀ i ∈ Idx, 0 < B i)
    (hr₂ : ∀ i ∈ Idx, 1 < r₂ i) (hcop_rS : ∀ i ∈ Idx, (r₂ i).Coprime (S i))
    (hBN : ∀ i ∈ Idx, B i ≤ r₂ i * S i)
    (hμ : ∀ i ∈ Idx, μ i < B i)
    (hμq : ∀ i ∈ Idx, Nat.Coprime (μ i) (B i / Nat.gcd (B i) (r₂ i * S i)))
    (w_lbl : ι → ℂ) (g_m : ι → ℕ → ℂ)
    {C D P Q B_min M_w C_scale Y_max G M_lev E_B : ℝ}
    (hC : 0 < C) (hD : 0 < D) (hP : 1 ≤ P) (hQ : 0 < Q)
    (hB_min : 0 < B_min) (hM_w : 0 ≤ M_w)
    (hC_scale : 0 ≤ C_scale) (hY_max : 1 ≤ Y_max) (hG : 1 ≤ G) (hM_lev : 0 < M_lev)
    (hB_lo : ∀ i ∈ Idx, B_min ≤ (B i : ℝ))
    (hw_hi : ∀ i ∈ Idx, ‖w_lbl i‖ ≤ M_w)
    (hY_lo : ∀ i ∈ Idx, 100 * Real.exp 6 ≤ spectralHeight (r₂ i) (S i) (C / (S i : ℝ)) P Q)
    (hY_hi : ∀ i ∈ Idx, spectralHeight (r₂ i) (S i) (C / (S i : ℝ)) P Q ≤ Y_max)
    (hmod_lo : ∀ i ∈ Idx, M_lev ≤ ((r₂ i * S i : ℕ) : ℝ))
    (hC_hi : ∀ i ∈ Idx, Real.sqrt (r₂ i : ℝ) * (S i : ℝ) * (C / (S i : ℝ)) ≤ C_scale)
    (hscale : ∀ i ∈ Idx, spectralHeight (r₂ i) (S i) (C / (S i : ℝ)) P Q ^ 2 ≤
      G ^ 4 * ((((r₂ i * S i : ℕ) : ℝ) / (B i : ℝ)) * max 1 (((r₂ i * S i : ℕ) : ℝ) / Q)))
    (hEB_sum : (∑ i ∈ Idx, ∑ n ∈ DIMellin.frequencyWindow Q, ‖g_m i n‖ ^ 2) ≤ E_B) :
    let E_A := (Idx.card : ℝ) * ((DIMellin.frequencyWindow P).card : ℝ)
    let M_A := ∑ i ∈ Idx, raisedBudget (r₂ i * S i) (B i) P C D
    let M_B := 100000000 * (1 + Q / M_lev) * E_B
    ‖∑ i ∈ Idx, w_lbl i * stageBSlicedSum σ_pos ρ_pos (S i) C D P Q (B i) (μ i) (r₂ i) (g_m i)‖ ≤
      (40 * M_w * D / (B_min * C)) *
        ((10 ^ 20 * fixedSourceConstant ^ 8 * Real.exp 200) * C_scale * (1 + Real.log (2 * Y_max)) *
          (Real.sqrt ((1 + P / M_lev) * E_A) * Real.sqrt ((1 + Q / M_lev) * E_B) +
           G * Real.sqrt (Real.exp 301000 * (1 + P / M_lev) * E_A + M_A) *
               Real.sqrt (Real.exp 301000 * (1 + Q / M_lev) * E_B + M_B))) := by
  intro E_A M_A M_B
  have hr : ∀ i ∈ Idx, 0 < r₂ i := fun i hi => zero_lt_one.trans (hr₂ i hi)
  have hB₀ : 0 ≤ E_B :=
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hEB_sum
  have hA₀ : 0 ≤ E_A := by dsimp only [E_A]; positivity
  let a : ℝ → ι → ℕ → ℂ := fun y i m =>
    slicePhase ((if σ_pos then (m : ℝ) else -(m : ℝ)) *
      (((μ i : ℝ) / (B i : ℝ)) - D * y / ((B i : ℝ) * C)))
  have hA (y : ℝ) : (∑ i ∈ Idx, ∑ m ∈ DIMellin.frequencyWindow P, ‖a y i m‖ ^ 2) ≤ E_A := by
    simp [a, E_A, norm_slicePhase]
  exact stageB_family_spectral_bound_varS Idx σ_pos ρ_pos S B μ r₂ hS hB hr₂ hcop_rS w_lbl g_m
    hC hD (zero_lt_one.trans_le hP) hQ hB_min hM_w hC_scale hY_max hG hM_lev hA₀ hB₀
    (show 0 ≤ M_A from Finset.sum_nonneg fun i hi => raisedBudget_nonneg (hB i hi) (hBN i hi) hP C D)
    (show 0 ≤ M_B by dsimp only [M_B]; positivity)
    hB_lo hw_hi
    (fun i => (((r₂ i * S i : ℕ) : ℝ) / (B i : ℝ)))
    (fun i => max 1 (((r₂ i * S i : ℕ) : ℝ) / Q))
    (fun i hi => div_pos (Nat.cast_pos.mpr (Nat.mul_pos (hr i hi) (hS i hi)))
      (Nat.cast_pos.mpr (hB i hi)))
    (fun _ _ => zero_lt_one.trans_le (le_max_left _ _))
    hY_lo hY_hi hmod_lo hC_hi hscale (fun y _ => hA y) hEB_sum
    (raised_first_mass_varS Idx σ_pos ρ_pos S B μ r₂ hS hB hr hBN hμ hμq hP hC hD)
    (fixed_surface_mass_m_twist_varS Idx r₂ S hr hS g_m hQ hM_lev hmod_lo hEB_sum)

end

end MaynardReduction.TripleSpectrum
