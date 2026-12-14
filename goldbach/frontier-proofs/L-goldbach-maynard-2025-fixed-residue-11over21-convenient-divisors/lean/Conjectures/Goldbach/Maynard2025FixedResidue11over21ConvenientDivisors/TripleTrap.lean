import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleRectangle
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleLifts
import Conjectures.TwinPrimes.SwitchThroughSquareRoot.SmoothPoisson

/-
Goldbach 10ed3398bc0117481174ea2782e043bb1e15d31a by Meredith2328,
TripleDivisorCorrelation:214–390, TripleDivisorSmooth and TripleSmoothDI.lean, Apache-2.0. Only the trapezoid, its AP
completion and the logarithmic Fourier separation are included. The pinned
SwitchThroughSquareRoot smooth Poisson package supplies the one-dimensional
Schwartz transform without the duplicate WeakChen namespace.
-/
namespace MaynardReduction.TripleDivisor

open Finset MeasureTheory
open scoped BigOperators Classical

noncomputable section
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private lemma summable_and_tsum_inv_one_add_sq {α : ℝ} (hα : 0 < α) :
    Summable (fun k : ℤ => 1 / (1 + (|k| : ℝ) * α) ^ 2) ∧
    α * (∑' k : ℤ, 1 / (1 + (|k| : ℝ) * α) ^ 2) ≤ 4 * (α + 1) := by
  have hsum_nat_sq : Summable (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) := by
    have h := (Real.summable_nat_rpow_inv (p := 2)).mpr (by norm_num : (1 : ℝ) < 2)
    have hshift : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-(2 : ℝ))) := by
      simpa only [Real.rpow_neg (Nat.cast_nonneg _), inv_eq_one_div] using
        (summable_nat_add_iff 1).mpr h
    refine hshift.congr fun n => ?_
    rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_two, inv_eq_one_div]
  have hsum_nat : Summable (fun n : ℕ => 1 / (1 + ((n + 1 : ℕ) : ℝ) * α) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      (hsum_nat_sq.mul_left (α⁻¹ ^ 2))
    have h1 : ((n + 1 : ℕ) : ℝ) * α ≤ 1 + ((n + 1 : ℕ) : ℝ) * α := by linarith
    have h2 : (((n + 1 : ℕ) : ℝ) * α) ^ 2 ≤ (1 + ((n + 1 : ℕ) : ℝ) * α) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    calc
      1 / (1 + ((n + 1 : ℕ) : ℝ) * α) ^ 2 ≤ 1 / (((n + 1 : ℕ) : ℝ) * α) ^ 2 :=
        one_div_le_one_div_of_le (by positivity) h2
      _ = α⁻¹ ^ 2 * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) := by field_simp [hα.ne']
  have hpos_nat : Summable (fun n : ℕ => 1 / (1 + ((n : ℕ) : ℝ) * α) ^ 2) :=
    (summable_nat_add_iff 1).mp hsum_nat
  have hcast_eq (n : ℕ) : |((n : ℤ) : ℝ)| = (n : ℝ) := by
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n)]
  have hcast_neg_nat (n : ℕ) : |((-(n : ℤ) : ℤ) : ℝ)| = (n : ℝ) := by
    rw [Int.cast_neg, abs_neg, hcast_eq n]
  have hcast_neg_succ (n : ℕ) : |((-((n : ℤ) + 1) : ℤ) : ℝ)| = ((n + 1 : ℕ) : ℝ) := by
    rw [Int.cast_neg, abs_neg]
    push_cast
    exact abs_of_nonneg (by positivity)
  let fz : ℤ → ℝ := fun k => 1 / (1 + |(k : ℝ)| * α) ^ 2
  have hpos_int : Summable (fun n : ℕ => fz (n : ℤ)) :=
    hpos_nat.congr fun n => by dsimp only [fz]; rw [hcast_eq n]
  have hneg_int : Summable (fun n : ℕ => fz (-((n : ℤ) + 1))) :=
    hsum_nat.congr fun n => by dsimp only [fz]; rw [hcast_neg_succ n]
  have hsum_int : Summable fz := by
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨hpos_int, ?_⟩
    exact hpos_nat.congr fun n => by dsimp only [fz]; rw [hcast_neg_nat n]
  refine ⟨hsum_int, ?_⟩

  have htsum_eq : (∑' k : ℤ, fz k) =
      1 + 2 * (∑' n : ℕ, 1 / (1 + ((n + 1 : ℕ) : ℝ) * α) ^ 2) := by
    have hsplit_z := tsum_of_nat_of_neg_add_one (f := fz) hpos_int hneg_int
    have h0 : (∑' n : ℕ, fz (n : ℤ)) =
        1 + ∑' n : ℕ, 1 / (1 + ((n + 1 : ℕ) : ℝ) * α) ^ 2 := by
      have hcongr : (∑' n : ℕ, fz (n : ℤ)) = ∑' n : ℕ, 1 / (1 + ((n : ℕ) : ℝ) * α) ^ 2 :=
        tsum_congr fun n => by dsimp only [fz]; rw [hcast_eq n]
      rw [hcongr, hpos_nat.tsum_eq_zero_add]
      norm_num
    have hneg : (∑' n : ℕ, fz (-((n : ℤ) + 1))) =
        ∑' n : ℕ, 1 / (1 + ((n + 1 : ℕ) : ℝ) * α) ^ 2 :=
      tsum_congr fun n => by dsimp only [fz]; rw [hcast_neg_succ n]
    rw [hsplit_z, h0, hneg]
    ring

  let K : ℕ := Nat.ceil (1 / α)
  have hK_ge : 1 / α ≤ (K : ℝ) := Nat.le_ceil (1 / α)
  have hK_pos : 0 < K := by
    have : (0 : ℝ) < (K : ℝ) := (one_div_pos.mpr hα).trans_le hK_ge
    exact_mod_cast this
  have hK_lt : (K : ℝ) < 1 / α + 1 := Nat.ceil_lt_add_one (by positivity)
  have hsplit := hsum_nat.sum_add_tsum_nat_add K
  have hhead : (∑ n ∈ range K, 1 / (1 + ((n + 1 : ℕ) : ℝ) * α) ^ 2) ≤ (K : ℝ) := by
    calc
      (∑ n ∈ range K, 1 / (1 + ((n + 1 : ℕ) : ℝ) * α) ^ 2)
        ≤ ∑ _n ∈ range K, (1 : ℝ) := by
          refine sum_le_sum fun n _ => ?_
          rw [div_le_one (by positivity)]
          have : (1 : ℝ) ≤ 1 + ((n + 1 : ℕ) : ℝ) * α := by
            linarith [show (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * α by positivity]
          nlinarith
      _ = (K : ℝ) := by simp

  have htail : (∑' m : ℕ, 1 / (1 + ((m + K + 1 : ℕ) : ℝ) * α) ^ 2) ≤ (1 / α ^ 2) * (1 / (K : ℝ)) := by
    have hsum_tail : Summable (fun m : ℕ => 1 / (1 + ((m + K + 1 : ℕ) : ℝ) * α) ^ 2) :=
      (summable_nat_add_iff K).mpr hsum_nat
    refine hsum_tail.tsum_le_of_sum_range_le fun N => ?_
    have htele : (∑ m ∈ range N, ((1 : ℝ) / ((K + m : ℕ) : ℝ) - 1 / ((K + m + 1 : ℕ) : ℝ))) =
        1 / (K : ℝ) - 1 / ((K + N : ℕ) : ℝ) := by
      induction N with
      | zero => simp
      | succ n ih =>
        rw [sum_range_succ, ih]
        push_cast
        ring
    have hstep : (∑ m ∈ range N, 1 / (1 + ((m + K + 1 : ℕ) : ℝ) * α) ^ 2) ≤
        (1 / α ^ 2) * ∑ m ∈ range N, ((1 : ℝ) / ((K + m : ℕ) : ℝ) - 1 / ((K + m + 1 : ℕ) : ℝ)) := by
      rw [mul_sum]
      refine sum_le_sum fun m _ => ?_
      have hKm_pos : (0 : ℝ) < ((K + m : ℕ) : ℝ) := by exact_mod_cast (show 0 < K + m by omega)
      have hKm1_pos : (0 : ℝ) < ((K + m + 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < K + m + 1 by omega)
      have hdiff : (1 : ℝ) / ((K + m : ℕ) : ℝ) - 1 / ((K + m + 1 : ℕ) : ℝ) =
          1 / (((K + m : ℕ) : ℝ) * ((K + m + 1 : ℕ) : ℝ)) := by
        have hinc : ((K + m + 1 : ℕ) : ℝ) = ((K + m : ℕ) : ℝ) + 1 := by push_cast; ring
        field_simp [hKm_pos.ne', hKm1_pos.ne']
        linarith
      rw [hdiff]
      have hden : ((K + m : ℕ) : ℝ) * ((K + m + 1 : ℕ) : ℝ) * α ^ 2 ≤
          (1 + ((m + K + 1 : ℕ) : ℝ) * α) ^ 2 := by
        have hle1 : ((K + m : ℕ) : ℝ) ≤ ((m + K + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : K + m ≤ m + K + 1)
        have hle2 : ((K + m + 1 : ℕ) : ℝ) = ((m + K + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : K + m + 1 = m + K + 1)
        rw [hle2]
        have hprod : ((K + m : ℕ) : ℝ) * ((m + K + 1 : ℕ) : ℝ) ≤ ((m + K + 1 : ℕ) : ℝ) ^ 2 := by
          rw [sq]; exact mul_le_mul_of_nonneg_right hle1 (by positivity)
        have hsq : (((m + K + 1 : ℕ) : ℝ) * α) ^ 2 ≤ (1 + ((m + K + 1 : ℕ) : ℝ) * α) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 2
        calc
          ((K + m : ℕ) : ℝ) * ((m + K + 1 : ℕ) : ℝ) * α ^ 2
            ≤ ((m + K + 1 : ℕ) : ℝ) ^ 2 * α ^ 2 := mul_le_mul_of_nonneg_right hprod (by positivity)
          _ = (((m + K + 1 : ℕ) : ℝ) * α) ^ 2 := by ring
          _ ≤ (1 + ((m + K + 1 : ℕ) : ℝ) * α) ^ 2 := hsq
      calc
        1 / (1 + ((m + K + 1 : ℕ) : ℝ) * α) ^ 2
          ≤ 1 / (((K + m : ℕ) : ℝ) * ((K + m + 1 : ℕ) : ℝ) * α ^ 2) :=
            one_div_le_one_div_of_le (by positivity) hden
        _ = (1 / α ^ 2) * (1 / (((K + m : ℕ) : ℝ) * ((K + m + 1 : ℕ) : ℝ))) := by
            field_simp [hKm_pos.ne', hKm1_pos.ne', hα.ne']
    calc
      (∑ m ∈ range N, 1 / (1 + ((m + K + 1 : ℕ) : ℝ) * α) ^ 2)
        ≤ (1 / α ^ 2) * (1 / (K : ℝ) - 1 / ((K + N : ℕ) : ℝ)) := by rwa [htele] at hstep
      _ ≤ (1 / α ^ 2) * (1 / (K : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have : (0 : ℝ) ≤ 1 / ((K + N : ℕ) : ℝ) := by positivity
        linarith
  have htail2 : (1 / α ^ 2) * (1 / (K : ℝ)) ≤ 1 / α := by
    have hinv : 1 / (K : ℝ) ≤ α := by
      have := one_div_le_one_div_of_le (one_div_pos.mpr hα) hK_ge
      simpa using this
    calc
      (1 / α ^ 2) * (1 / (K : ℝ)) ≤ (1 / α ^ 2) * α :=
        mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = 1 / α := by field_simp [hα.ne']
  have hnat_le : (∑' n : ℕ, 1 / (1 + ((n + 1 : ℕ) : ℝ) * α) ^ 2) ≤ 2 / α + 1 := by
    rw [← hsplit]
    have h2div : (2 : ℝ) / α = 1 / α + 1 / α := by ring
    linarith [hhead, htail.trans htail2, hK_lt, h2div]
  rw [htsum_eq]
  have hcomb : 1 + 2 * (∑' n : ℕ, 1 / (1 + ((n + 1 : ℕ) : ℝ) * α) ^ 2) ≤ 4 / α + 3 := by
    have h4div : (4 : ℝ) / α = 2 * (2 / α) := by ring
    linarith [hnat_le, h4div]
  calc
    α * (1 + 2 * ∑' n : ℕ, 1 / (1 + ((n + 1 : ℕ) : ℝ) * α) ^ 2)
      ≤ α * (4 / α + 3) := mul_le_mul_of_nonneg_left hcomb hα.le
    _ = 3 * α + 4 := by field_simp [hα.ne']; ring
    _ ≤ 4 * (α + 1) := by linarith

set_option maxHeartbeats 700000 in
lemma exists_bumpHat_poisson_l1_const :
    ∃ C : ℝ, 0 < C ∧ ∀ {H M : ℝ}, 0 < H → 0 < M →
      Summable (fun k : ℤ => ‖SwitchSqrt.bumpHat ((k : ℝ) * H / M)‖) ∧
      (H / M) * (∑' k : ℤ, ‖SwitchSqrt.bumpHat ((k : ℝ) * H / M)‖) ≤ C * (H / M + 1) := by
  obtain ⟨C₂, hC₂, hdec⟩ := SwitchSqrt.bumpHat_decay 2
  refine ⟨4 * C₂, by positivity, fun {H M} hH hM => ?_⟩
  have hα : 0 < H / M := div_pos hH hM
  obtain ⟨hsum_ref, hbound_ref⟩ := summable_and_tsum_inv_one_add_sq hα
  have hpoint (k : ℤ) :
      ‖SwitchSqrt.bumpHat ((k : ℝ) * H / M)‖ ≤ C₂ * (1 / (1 + (|k| : ℝ) * (H / M)) ^ 2) := by
    have h1 := hdec ((k : ℝ) * H / M)
    have habs : |(k : ℝ) * H / M| = (|k| : ℝ) * (H / M) := by
      rw [mul_div_assoc, abs_mul, abs_of_pos hα]
    rw [habs] at h1
    simpa only [mul_one_div] using h1
  have hsum : Summable (fun k : ℤ => ‖SwitchSqrt.bumpHat ((k : ℝ) * H / M)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpoint (hsum_ref.mul_left C₂)
  refine ⟨hsum, ?_⟩
  have htsum_le : (∑' k : ℤ, ‖SwitchSqrt.bumpHat ((k : ℝ) * H / M)‖) ≤
      C₂ * ∑' k : ℤ, 1 / (1 + (|k| : ℝ) * (H / M)) ^ 2 := by
    rw [← tsum_mul_left]
    exact hsum.tsum_le_tsum hpoint (hsum_ref.mul_left C₂)
  calc
    (H / M) * (∑' k : ℤ, ‖SwitchSqrt.bumpHat ((k : ℝ) * H / M)‖)
      ≤ (H / M) * (C₂ * ∑' k : ℤ, 1 / (1 + (|k| : ℝ) * (H / M)) ^ 2) :=
        mul_le_mul_of_nonneg_left htsum_le hα.le
    _ = C₂ * ((H / M) * ∑' k : ℤ, 1 / (1 + (|k| : ℝ) * (H / M)) ^ 2) := by ring
    _ ≤ C₂ * (4 * (H / M + 1)) := mul_le_mul_of_nonneg_left hbound_ref hC₂.le
    _ = (4 * C₂) * (H / M + 1) := by ring
private lemma continuous_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t hat ih =>
    have hfn : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      ext x; exact sum_insert hat
    rw [hfn]
    exact (hf a (mem_insert_self _ _)).add (ih fun i hi => hf i (mem_insert_of_mem hi))

set_option maxHeartbeats 700000 in
private lemma integral_sum_finset {ι : Type*} (s : Finset ι) (a b : ℝ) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k t hkt ih =>
    have hfn : (fun x => ∑ i ∈ insert k t, f i x) = fun x => f k x + ∑ i ∈ t, f i x := by
      ext x; exact sum_insert hkt
    rw [hfn, sum_insert hkt]
    have htk : IntervalIntegrable (f k) volume a b := hf k (mem_insert_self _ _)
    have htt : IntervalIntegrable (fun x => ∑ i ∈ t, f i x) volume a b := by
      clear ih hfn hkt htk
      induction t using Finset.induction_on with
      | empty => simp
      | insert j u hju ihu =>
        have hfn' : (fun x => ∑ i ∈ insert j u, f i x) = fun x => f j x + ∑ i ∈ u, f i x := by
          ext x; exact sum_insert hju
        rw [hfn']
        exact (hf j (mem_insert_of_mem (mem_insert_self _ _))).add
          (ihu fun i hi => hf i (by
            rcases mem_insert.mp hi with rfl | h'
            · exact mem_insert_self _ _
            · exact mem_insert_of_mem (mem_insert_of_mem h')))
    rw [intervalIntegral.integral_add htk htt, ih fun i hi => hf i (mem_insert_of_mem hi)]

private lemma norm_moebius_le_one (d : ℕ) : ‖(ArithmeticFunction.moebius d : ℂ)‖ ≤ 1 := by
  by_cases hsq : Squarefree d
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
    push_cast
    rw [norm_pow, norm_neg, norm_one, one_pow]
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
    simp

set_option maxHeartbeats 400000 in
private lemma sum_divisors_moebius_eq_ite {m : ℕ} (hm : 1 ≤ m) :
    (∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℂ)) = if m = 1 then 1 else 0 := by
  have h1 := congrArg (fun f : ArithmeticFunction ℤ => f m) ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (f := fun x y =>
    ArithmeticFunction.moebius x * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) y)] at h1
  have hl : (∑ d ∈ m.divisors,
      ArithmeticFunction.moebius d * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) (m / d)) =
      ∑ d ∈ m.divisors, ArithmeticFunction.moebius d := by
    refine sum_congr rfl fun d hd => ?_
    have hdvd := (Nat.mem_divisors.mp hd).1
    have hq0 : m / d ≠ 0 := by
      intro hz; have hmul := Nat.mul_div_cancel' hdvd; rw [hz, mul_zero] at hmul; omega
    simp [ArithmeticFunction.zeta_apply, hq0]
  rw [hl, ArithmeticFunction.one_apply] at h1
  have hC : (∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℂ)) =
      ((if m = 1 then (1 : ℤ) else 0) : ℂ) := by exact_mod_cast h1
  rw [hC]
  split_ifs <;> simp

set_option maxHeartbeats 400000 in
private lemma moebius_coprime_indicator (n q : ℕ) (hq : 1 ≤ q) :
    (if Nat.Coprime n q then (1 : ℂ) else 0) =
    ∑ d ∈ q.divisors, if d ∣ n then (ArithmeticFunction.moebius d : ℂ) else 0 := by
  have hgcd_pos : 0 < Nat.gcd n q := Nat.gcd_pos_of_pos_right n (by omega)
  have hfilt : q.divisors.filter (fun d => d ∣ n) = (Nat.gcd n q).divisors := by
    ext d
    simp only [mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hdq, _⟩, hdn⟩; exact ⟨Nat.dvd_gcd hdn hdq, hgcd_pos.ne'⟩
    · rintro ⟨hdg, _⟩
      exact ⟨⟨hdg.trans (Nat.gcd_dvd_right n q), by omega⟩, hdg.trans (Nat.gcd_dvd_left n q)⟩
  rw [← sum_filter, hfilt, sum_divisors_moebius_eq_ite hgcd_pos]

set_option maxHeartbeats 2100000 in
lemma tsum_inv_pow_tail (K M : ℕ) (hK : 1 ≤ K) (hM : 1 ≤ M) :
    (∑' k : ℕ, if M < k then (1 : ℝ) / (k : ℝ) ^ (K + 1) else 0) ≤ 1 / (M : ℝ) ^ K := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hKgt : 1 < K + 1 := by omega
  have hsum_all : Summable (fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ (K + 1)) :=
    Real.summable_one_div_nat_pow.mpr hKgt
  have hsum_tail : Summable (fun k : ℕ => if M < k then (1 : ℝ) / (k : ℝ) ^ (K + 1) else 0) :=
    Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity)
      (fun k => by split_ifs <;> [exact le_rfl; positivity]) hsum_all
  refine hsum_tail.tsum_le_of_sum_range_le fun N => ?_
  have hterm (k : ℕ) (hk : M < k) :
      (1 : ℝ) / (k : ℝ) ^ (K + 1) ≤
        (1 / (M : ℝ) ^ (K - 1)) * (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) := by
    have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 1 by omega)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hdiff : 1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ) = 1 / (((k - 1 : ℕ) : ℝ) * (k : ℝ)) := by
      have hinc : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (show k = (k - 1) + 1 by omega)
      field_simp [hk1_pos.ne', hk_pos.ne']
      linarith
    rw [hdiff]
    have hle1 : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show k - 1 ≤ k by omega)
    have hMle : (M : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show M ≤ k by omega)
    have hpowM : (M : ℝ) ^ (K - 1) ≤ (k : ℝ) ^ (K - 1) :=
      pow_le_pow_left₀ hMpos.le hMle (K - 1)
    have hden : (M : ℝ) ^ (K - 1) * (((k - 1 : ℕ) : ℝ) * (k : ℝ)) ≤ (k : ℝ) ^ (K + 1) := by
      have hkk : ((k - 1 : ℕ) : ℝ) * (k : ℝ) ≤ (k : ℝ) ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hle1 hk_pos.le
      calc
        (M : ℝ) ^ (K - 1) * (((k - 1 : ℕ) : ℝ) * (k : ℝ))
          ≤ (k : ℝ) ^ (K - 1) * (k : ℝ) ^ 2 := mul_le_mul hpowM hkk (by positivity) (by positivity)
        _ = (k : ℝ) ^ (K - 1 + 2) := (pow_add _ _ _).symm
        _ = (k : ℝ) ^ (K + 1) := by congr 1; omega
    calc
      (1 : ℝ) / (k : ℝ) ^ (K + 1)
        ≤ 1 / ((M : ℝ) ^ (K - 1) * (((k - 1 : ℕ) : ℝ) * (k : ℝ))) :=
          one_div_le_one_div_of_le (by positivity) hden
      _ = (1 / (M : ℝ) ^ (K - 1)) * (1 / (((k - 1 : ℕ) : ℝ) * (k : ℝ))) := by
          field_simp [hMpos.ne', hk1_pos.ne', hk_pos.ne']
  by_cases hNM : N ≤ M + 1
  · have hzero : (∑ k ∈ range N, if M < k then (1 : ℝ) / (k : ℝ) ^ (K + 1) else 0) = 0 := by
      refine sum_eq_zero fun k hk => ?_
      have hklt : k < N := mem_range.mp hk
      split_ifs with hgt
      · omega
      · rfl
    rw [hzero]; positivity
  · have hsplit : (∑ k ∈ range N, if M < k then (1 : ℝ) / (k : ℝ) ^ (K + 1) else 0) =
        ∑ k ∈ Finset.Icc (M + 1) (N - 1), (1 : ℝ) / (k : ℝ) ^ (K + 1) := by
      rw [← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext k; simp only [mem_filter, mem_range, mem_Icc]; omega
    rw [hsplit]
    have htele : ∀ n : ℕ, M ≤ n →
        (∑ k ∈ Finset.Icc (M + 1) n, ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ))) =
          1 / (M : ℝ) - 1 / (n : ℝ) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base =>
        have hempty : Finset.Icc (M + 1) M = ∅ := by
          ext k; simp only [mem_Icc, notMem_empty, iff_false]; omega
        rw [hempty, sum_empty, sub_self]
      | succ m hm ih =>
        have hIcc : Finset.Icc (M + 1) (m + 1) = insert (m + 1) (Finset.Icc (M + 1) m) := by
          ext k; simp only [mem_Icc, mem_insert]; omega
        rw [hIcc, sum_insert (by simp only [mem_Icc]; omega), ih]
        simp only [Nat.add_sub_cancel]; ring
    calc
      (∑ k ∈ Finset.Icc (M + 1) (N - 1), (1 : ℝ) / (k : ℝ) ^ (K + 1))
        ≤ ∑ k ∈ Finset.Icc (M + 1) (N - 1),
            (1 / (M : ℝ) ^ (K - 1)) * (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) :=
          sum_le_sum fun k hk => hterm k (by have := (mem_Icc.mp hk).1; omega)
      _ = (1 / (M : ℝ) ^ (K - 1)) *
            ∑ k ∈ Finset.Icc (M + 1) (N - 1), (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) := by rw [mul_sum]
      _ = (1 / (M : ℝ) ^ (K - 1)) * (1 / (M : ℝ) - 1 / ((N - 1 : ℕ) : ℝ)) := by
          rw [htele (N - 1) (by omega)]
      _ ≤ (1 / (M : ℝ) ^ (K - 1)) * (1 / (M : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith [show (0 : ℝ) ≤ 1 / ((N - 1 : ℕ) : ℝ) by positivity]
      _ = 1 / (M : ℝ) ^ K := by
          rw [one_div_mul_one_div, ← pow_succ]; congr 2; omega

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem poisson_ap_bump_trunc_deg (K : ℕ) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ), 1 ≤ d → ∀ (a : ℤ) (R₀ L : ℝ), 0 < L → ∀ (M : ℕ), 1 ≤ M →
      ‖(∑' m : ℤ, SwitchSqrt.bumpC (((a : ℝ) + (d : ℝ) * (m : ℝ) - R₀) / L)) -
        ((L / (d : ℝ) : ℝ) : ℂ) *
          ∑ h ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            SwitchSqrt.bumpHat ((h : ℝ) * L / (d : ℝ)) *
              SwitchSqrt.eC (((h : ℝ) * ((a : ℝ) - R₀)) / (d : ℝ))‖ ≤
        C * ((d : ℝ) / ((M : ℝ) * L)) ^ K := by
  obtain ⟨CK, hCK, hdec⟩ := SwitchSqrt.bumpHat_decay (K + 1)
  refine ⟨2 * CK, by positivity, ?_⟩
  intro d hd a R₀ L hL M hM
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  rw [SwitchSqrt.poisson_ap_bump d hd a R₀ L hL]
  let f (h : ℤ) : ℂ :=
    SwitchSqrt.bumpHat ((h : ℝ) * L / (d : ℝ)) *
      SwitchSqrt.eC (((h : ℝ) * ((a : ℝ) - R₀)) / (d : ℝ))
  have hf_bd : ∀ h : ℤ, h ≠ 0 →
      ‖f h‖ ≤ CK * ((d : ℝ) / L) ^ (K + 1) * (1 / (h.natAbs : ℝ) ^ (K + 1)) := by
    intro h hh
    dsimp only [f]
    rw [norm_mul, SwitchSqrt.norm_eC, mul_one]
    have h1 := hdec ((h : ℝ) * L / (d : ℝ))
    have habs : |(h : ℝ) * L / (d : ℝ)| = (h.natAbs : ℝ) * (L / (d : ℝ)) := by
      rw [abs_div, abs_mul, abs_of_pos hL, abs_of_pos hdpos, ← Int.cast_abs, Int.abs_eq_natAbs,
        Int.cast_natCast]
      ring
    have hpos_h : (0 : ℝ) < (h.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hh
    have hden_le : ((h.natAbs : ℝ) * (L / (d : ℝ))) ^ (K + 1) ≤
        (1 + |(h : ℝ) * L / (d : ℝ)|) ^ (K + 1) := by
      rw [habs]
      exact pow_le_pow_left₀ (by positivity) (by linarith) (K + 1)
    calc
      ‖SwitchSqrt.bumpHat ((h : ℝ) * L / (d : ℝ))‖
        ≤ CK / (1 + |(h : ℝ) * L / (d : ℝ)|) ^ (K + 1) := h1
      _ ≤ CK / ((h.natAbs : ℝ) * (L / (d : ℝ))) ^ (K + 1) :=
          div_le_div_of_nonneg_left hCK.le (by positivity) hden_le
      _ = CK * ((d : ℝ) / L) ^ (K + 1) * (1 / (h.natAbs : ℝ) ^ (K + 1)) := by
          rw [mul_pow, div_pow, div_pow]
          field_simp [hpos_h.ne', hL.ne', hdpos.ne']
  have hKgt : 1 < K + 1 := by omega
  have hnat_sum : Summable (fun n : ℕ => CK * ((d : ℝ) / L) ^ (K + 1) * (1 / (n : ℝ) ^ (K + 1))) :=
    (Real.summable_one_div_nat_pow.mpr hKgt).mul_left _
  have hf_sum : Summable (fun h : ℤ => ‖f h‖) := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor
    · refine Summable.of_norm_bounded_eventually_nat hnat_sum ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      simpa using hf_bd (n : ℤ) (by omega)
    · refine Summable.of_norm_bounded_eventually_nat hnat_sum ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      simpa using hf_bd (-(n : ℤ)) (by omega)
  have hf_summable : Summable f := hf_sum.of_norm
  let S : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
  have hsplit := hf_summable.sum_add_tsum_compl (s := S)
  have hsub : (∑' h : ℤ, f h) - ∑ h ∈ S, f h = ∑' h : {x : ℤ // x ∉ S}, f h := by
    linear_combination -hsplit
  rw [← mul_sub, hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  let A_c : ℝ := CK * ((d : ℝ) / L) ^ (K + 1)
  have hA_nonneg : 0 ≤ A_c := by positivity
  have htail_norm : ‖∑' h : {x : ℤ // x ∉ S}, f h‖ ≤ 2 * A_c * (1 / (M : ℝ) ^ K) := by
    have h1 : ‖∑' h : {x : ℤ // x ∉ S}, f h‖ ≤ ∑' h : {x : ℤ // x ∉ S}, ‖f h‖ :=
      norm_tsum_le_tsum_norm (hf_sum.subtype (· ∉ S))
    have h2 : (∑' h : {x : ℤ // x ∉ S}, ‖f h‖) = ∑' h : ℤ, if h ∉ S then ‖f h‖ else 0 := by
      have ht : (∑' h : {x : ℤ // x ∉ S}, ‖f h‖) = ∑' h : ℤ, Set.indicator {x : ℤ | x ∉ S} (fun h : ℤ => ‖f h‖) h :=
        tsum_subtype {x : ℤ | x ∉ S} (fun h : ℤ => ‖f h‖)
      rw [ht]
      refine tsum_congr fun h => ?_
      by_cases hh : h ∈ S <;> simp [Set.indicator, hh]
    have hsum_ind : Summable (fun h : ℤ => if h ∉ S then ‖f h‖ else 0) :=
      Summable.of_nonneg_of_le
        (fun h => by by_cases hh : h ∈ S <;> simp [hh, norm_nonneg])
        (fun h => by by_cases hh : h ∈ S <;> simp [hh, norm_nonneg]) hf_sum
    have hpos_sum : Summable (fun n : ℕ => if (n : ℤ) ∉ S then ‖f (n : ℤ)‖ else 0) :=
      hsum_ind.comp_injective Nat.cast_injective
    have hneg_sum : Summable (fun n : ℕ => if (-((n : ℤ) + 1)) ∉ S then ‖f (-((n : ℤ) + 1))‖ else 0) :=
      hsum_ind.comp_injective (fun a b hab => by omega)
    have hsplit_z := tsum_of_nat_of_neg_add_one
      (f := fun h : ℤ => if h ∉ S then ‖f h‖ else 0) hpos_sum hneg_sum
    have hsum_ref : Summable (fun k : ℕ => A_c * (if M < k then (1 : ℝ) / (k : ℝ) ^ (K + 1) else 0)) :=
      (Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity)
        (fun k => by split_ifs <;> [exact le_rfl; positivity])
        (Real.summable_one_div_nat_pow.mpr hKgt)).mul_left A_c
    have hpos_le : (∑' n : ℕ, if (n : ℤ) ∉ S then ‖f (n : ℤ)‖ else 0) ≤ A_c * (1 / (M : ℝ) ^ K) := by
      have hpw : ∀ n : ℕ, (if (n : ℤ) ∉ S then ‖f (n : ℤ)‖ else 0) ≤
          A_c * (if M < n then (1 : ℝ) / (n : ℝ) ^ (K + 1) else 0) := by
        intro n
        by_cases hgt : M < n
        · have hnot : (n : ℤ) ∉ S := by simp [S]; omega
          simp only [hgt, hnot, ↓reduceIte]
          simpa [A_c] using hf_bd (n : ℤ) (by omega)
        · have hmem : (n : ℤ) ∈ S := by simp [S]; omega
          simp [hgt, hmem]
      calc
        (∑' n : ℕ, if (n : ℤ) ∉ S then ‖f (n : ℤ)‖ else 0)
          ≤ ∑' n : ℕ, A_c * (if M < n then (1 : ℝ) / (n : ℝ) ^ (K + 1) else 0) :=
            hpos_sum.tsum_le_tsum hpw hsum_ref
        _ = A_c * ∑' n : ℕ, (if M < n then (1 : ℝ) / (n : ℝ) ^ (K + 1) else 0) := tsum_mul_left
        _ ≤ A_c * (1 / (M : ℝ) ^ K) := mul_le_mul_of_nonneg_left (tsum_inv_pow_tail K M hK hM) hA_nonneg
    have hneg_le : (∑' n : ℕ, if (-((n : ℤ) + 1)) ∉ S then ‖f (-((n : ℤ) + 1))‖ else 0) ≤
        A_c * (1 / (M : ℝ) ^ K) := by
      have hshift : Summable (fun n : ℕ => A_c * (if M < n + 1 then (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ (K + 1) else 0)) :=
        (summable_nat_add_iff 1).mpr hsum_ref
      have hpw : ∀ n : ℕ, (if (-((n : ℤ) + 1)) ∉ S then ‖f (-((n : ℤ) + 1))‖ else 0) ≤
          A_c * (if M < n + 1 then (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ (K + 1) else 0) := by
        intro n
        by_cases hgt : M < n + 1
        · have hnot : (-((n : ℤ) + 1)) ∉ S := by simp [S]; omega
          simp only [hgt, hnot, ↓reduceIte]
          have habs : (-((n : ℤ) + 1)).natAbs = n + 1 := by omega
          have h := hf_bd (-((n : ℤ) + 1)) (by omega)
          rw [habs] at h
          exact h
        · have hmem : (-((n : ℤ) + 1)) ∈ S := by simp [S]; omega
          have hnot_f : ¬ ((-((n : ℤ) + 1)) ∉ S) := not_not.mpr hmem
          simp only [hgt, hnot_f, ↓reduceIte, mul_zero, le_rfl]
      have htsum_shift : (∑' n : ℕ, A_c * (if M < n + 1 then (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ (K + 1) else 0)) =
          ∑' k : ℕ, A_c * (if M < k then (1 : ℝ) / (k : ℝ) ^ (K + 1) else 0) := by
        rw [hsum_ref.tsum_eq_zero_add]
        simp
      calc
        (∑' n : ℕ, if (-((n : ℤ) + 1)) ∉ S then ‖f (-((n : ℤ) + 1))‖ else 0)
          ≤ ∑' n : ℕ, A_c * (if M < n + 1 then (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ (K + 1) else 0) :=
            hneg_sum.tsum_le_tsum hpw hshift
        _ = ∑' k : ℕ, A_c * (if M < k then (1 : ℝ) / (k : ℝ) ^ (K + 1) else 0) := htsum_shift
        _ = A_c * ∑' k : ℕ, (if M < k then (1 : ℝ) / (k : ℝ) ^ (K + 1) else 0) := tsum_mul_left
        _ ≤ A_c * (1 / (M : ℝ) ^ K) := mul_le_mul_of_nonneg_left (tsum_inv_pow_tail K M hK hM) hA_nonneg
    linarith [h1, h2, hsplit_z, hpos_le, hneg_le]
  calc
    (L / (d : ℝ)) * ‖∑' h : {x : ℤ // x ∉ S}, f h‖
      ≤ (L / (d : ℝ)) * (2 * A_c * (1 / (M : ℝ) ^ K)) :=
        mul_le_mul_of_nonneg_left htail_norm (by positivity)
    _ = 2 * CK * ((d : ℝ) / ((M : ℝ) * L)) ^ K := by
        dsimp only [A_c]
        rw [pow_succ, div_pow, div_pow, mul_pow]
        field_simp [hdpos.ne', hL.ne', hMpos.ne']

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
lemma poisson_ap_bump_zero_err :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ), 1 ≤ d → ∀ (a : ℤ) (R₀ L : ℝ), 0 < L →
      ‖(∑' m : ℤ, SwitchSqrt.bumpC (((a : ℝ) + (d : ℝ) * (m : ℝ) - R₀) / L)) -
        ((L / (d : ℝ) : ℝ) : ℂ) * SwitchSqrt.bumpHat 0‖ ≤ C := by
  obtain ⟨C_tr, hC_tr, htrunc⟩ := poisson_ap_bump_trunc_deg 1 le_rfl
  obtain ⟨C₁, hC₁, hdec1⟩ := SwitchSqrt.bumpHat_decay 1
  obtain ⟨C_l1, hC_l1, hl1⟩ := exists_bumpHat_poisson_l1_const
  obtain ⟨c₀, hc₀1, hc₀2, hbh0⟩ := SwitchSqrt.bumpHat_zero_real
  refine ⟨max (C_tr + 2 * C₁) (2 * C_l1 + 2), by positivity, ?_⟩
  intro d hd a R₀ L hL
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  by_cases hLd : L ≤ (d : ℝ)
  · rw [SwitchSqrt.poisson_ap_bump d hd a R₀ L hL]
    obtain ⟨hsum_hat, hbound_l1⟩ := hl1 hL hdpos
    have hsum_term : Summable (fun h : ℤ =>
        ‖SwitchSqrt.bumpHat ((h : ℝ) * L / (d : ℝ)) *
          SwitchSqrt.eC (((h : ℝ) * ((a : ℝ) - R₀)) / (d : ℝ))‖) :=
      hsum_hat.congr fun h => by rw [norm_mul, SwitchSqrt.norm_eC, mul_one]
    have hnorm_sum : ‖((L / (d : ℝ) : ℝ) : ℂ) *
        ∑' h : ℤ, SwitchSqrt.bumpHat ((h : ℝ) * L / (d : ℝ)) *
          SwitchSqrt.eC (((h : ℝ) * ((a : ℝ) - R₀)) / (d : ℝ))‖ ≤ 2 * C_l1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc
        (L / (d : ℝ)) * ‖∑' h : ℤ, SwitchSqrt.bumpHat ((h : ℝ) * L / (d : ℝ)) *
            SwitchSqrt.eC (((h : ℝ) * ((a : ℝ) - R₀)) / (d : ℝ))‖
          ≤ (L / (d : ℝ)) * ∑' h : ℤ, ‖SwitchSqrt.bumpHat ((h : ℝ) * L / (d : ℝ)) *
              SwitchSqrt.eC (((h : ℝ) * ((a : ℝ) - R₀)) / (d : ℝ))‖ :=
            mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hsum_term) (by positivity)
        _ = (L / (d : ℝ)) * ∑' h : ℤ, ‖SwitchSqrt.bumpHat ((h : ℝ) * L / (d : ℝ))‖ :=
            congrArg ((L / (d : ℝ)) * ·) (tsum_congr fun h => by rw [norm_mul, SwitchSqrt.norm_eC, mul_one])
        _ ≤ C_l1 * (L / (d : ℝ) + 1) := hbound_l1
        _ ≤ 2 * C_l1 := by
            have hle1 : L / (d : ℝ) ≤ 1 := (div_le_one hdpos).mpr hLd
            nlinarith
    have hnorm_0 : ‖((L / (d : ℝ) : ℝ) : ℂ) * SwitchSqrt.bumpHat 0‖ ≤ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hbh0,
        Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      have hle1 : L / (d : ℝ) ≤ 1 := (div_le_one hdpos).mpr hLd
      nlinarith
    calc
      ‖((L / (d : ℝ) : ℝ) : ℂ) *
          (∑' h : ℤ, SwitchSqrt.bumpHat ((h : ℝ) * L / (d : ℝ)) *
            SwitchSqrt.eC (((h : ℝ) * ((a : ℝ) - R₀)) / (d : ℝ))) -
          ((L / (d : ℝ) : ℝ) : ℂ) * SwitchSqrt.bumpHat 0‖
        ≤ ‖((L / (d : ℝ) : ℝ) : ℂ) *
            ∑' h : ℤ, SwitchSqrt.bumpHat ((h : ℝ) * L / (d : ℝ)) *
              SwitchSqrt.eC (((h : ℝ) * ((a : ℝ) - R₀)) / (d : ℝ))‖ +
          ‖((L / (d : ℝ) : ℝ) : ℂ) * SwitchSqrt.bumpHat 0‖ := norm_sub_le _ _
      _ ≤ 2 * C_l1 + 2 := by linarith
      _ ≤ max (C_tr + 2 * C₁) (2 * C_l1 + 2) := le_max_right _ _
  · have hdltL : (d : ℝ) < L := lt_of_not_ge hLd
    have ht1 := htrunc d hd a R₀ L hL 1 le_rfl
    have hset : Finset.Icc (-(1 : ℤ)) (1 : ℤ) = {-1, 0, 1} := by decide
    have hsum1 :
        (∑ h ∈ Finset.Icc (-(1 : ℤ)) (1 : ℤ),
          SwitchSqrt.bumpHat ((h : ℝ) * L / (d : ℝ)) *
            SwitchSqrt.eC (((h : ℝ) * ((a : ℝ) - R₀)) / (d : ℝ))) =
        SwitchSqrt.bumpHat 0 +
          (SwitchSqrt.bumpHat ((-(1 : ℤ) : ℝ) * L / (d : ℝ)) *
            SwitchSqrt.eC (((-(1 : ℤ) : ℝ) * ((a : ℝ) - R₀)) / (d : ℝ)) +
          SwitchSqrt.bumpHat (((1 : ℤ) : ℝ) * L / (d : ℝ)) *
            SwitchSqrt.eC ((((1 : ℤ) : ℝ) * ((a : ℝ) - R₀)) / (d : ℝ))) := by
      rw [hset]
      simp only [mem_insert, mem_singleton, sum_insert, sum_singleton,
        show (-1 : ℤ) ≠ 0 by decide, show (-1 : ℤ) ≠ 1 by decide, show (0 : ℤ) ≠ 1 by decide,
        or_self, not_false_eq_true, Int.cast_zero, zero_mul, zero_div, SwitchSqrt.eC_zero, mul_one]
      ring
    have hpm (s : ℝ) (hs : |s| = 1) :
        (L / (d : ℝ)) * ‖SwitchSqrt.bumpHat (s * L / (d : ℝ)) *
          SwitchSqrt.eC ((s * ((a : ℝ) - R₀)) / (d : ℝ))‖ ≤ C₁ := by
      rw [norm_mul, SwitchSqrt.norm_eC, mul_one]
      have h1 := hdec1 (s * L / (d : ℝ))
      have habs : |s * L / (d : ℝ)| = L / (d : ℝ) := by
        rw [abs_div, abs_mul, hs, one_mul, abs_of_pos hL, abs_of_pos hdpos]
      rw [habs, pow_one] at h1
      calc
        (L / (d : ℝ)) * ‖SwitchSqrt.bumpHat (s * L / (d : ℝ))‖
          ≤ (L / (d : ℝ)) * (C₁ / (1 + L / (d : ℝ))) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = C₁ * ((L / (d : ℝ)) / (1 + L / (d : ℝ))) := by ring
        _ ≤ C₁ * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ hC₁.le
            rw [div_le_one (by positivity)]; linarith
        _ = C₁ := mul_one C₁
    have htail_le : C_tr * ((d : ℝ) / ((1 : ℕ) * L)) ^ 1 ≤ C_tr := by
      simp only [Nat.cast_one, one_mul, pow_one]
      have hle1 : (d : ℝ) / L ≤ 1 := (div_le_one hL).mpr hdltL.le
      nlinarith
    let S := ∑' m : ℤ, SwitchSqrt.bumpC (((a : ℝ) + (d : ℝ) * (m : ℝ) - R₀) / L)
    let T1 := ((L / (d : ℝ) : ℝ) : ℂ) *
      (SwitchSqrt.bumpHat ((-(1 : ℤ) : ℝ) * L / (d : ℝ)) *
        SwitchSqrt.eC (((-(1 : ℤ) : ℝ) * ((a : ℝ) - R₀)) / (d : ℝ)) +
      SwitchSqrt.bumpHat (((1 : ℤ) : ℝ) * L / (d : ℝ)) *
        SwitchSqrt.eC ((((1 : ℤ) : ℝ) * ((a : ℝ) - R₀)) / (d : ℝ)))
    have hdecomp : S - ((L / (d : ℝ) : ℝ) : ℂ) * SwitchSqrt.bumpHat 0 =
        (S - ((L / (d : ℝ) : ℝ) : ℂ) *
          ∑ h ∈ Finset.Icc (-(1 : ℤ)) (1 : ℤ),
            SwitchSqrt.bumpHat ((h : ℝ) * L / (d : ℝ)) *
              SwitchSqrt.eC (((h : ℝ) * ((a : ℝ) - R₀)) / (d : ℝ))) + T1 := by
      rw [hsum1]; dsimp only [S, T1]; ring
    have hT1 : ‖T1‖ ≤ 2 * C₁ := by
      dsimp only [T1]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc
        (L / (d : ℝ)) * ‖SwitchSqrt.bumpHat ((-(1 : ℤ) : ℝ) * L / (d : ℝ)) *
            SwitchSqrt.eC (((-(1 : ℤ) : ℝ) * ((a : ℝ) - R₀)) / (d : ℝ)) +
          SwitchSqrt.bumpHat (((1 : ℤ) : ℝ) * L / (d : ℝ)) *
            SwitchSqrt.eC ((((1 : ℤ) : ℝ) * ((a : ℝ) - R₀)) / (d : ℝ))‖
          ≤ (L / (d : ℝ)) * (‖SwitchSqrt.bumpHat ((-(1 : ℤ) : ℝ) * L / (d : ℝ)) *
              SwitchSqrt.eC (((-(1 : ℤ) : ℝ) * ((a : ℝ) - R₀)) / (d : ℝ))‖ +
            ‖SwitchSqrt.bumpHat (((1 : ℤ) : ℝ) * L / (d : ℝ)) *
              SwitchSqrt.eC ((((1 : ℤ) : ℝ) * ((a : ℝ) - R₀)) / (d : ℝ))‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
        _ = (L / (d : ℝ)) * ‖SwitchSqrt.bumpHat ((-(1 : ℤ) : ℝ) * L / (d : ℝ)) *
              SwitchSqrt.eC (((-(1 : ℤ) : ℝ) * ((a : ℝ) - R₀)) / (d : ℝ))‖ +
            (L / (d : ℝ)) * ‖SwitchSqrt.bumpHat (((1 : ℤ) : ℝ) * L / (d : ℝ)) *
              SwitchSqrt.eC ((((1 : ℤ) : ℝ) * ((a : ℝ) - R₀)) / (d : ℝ))‖ := mul_add _ _ _
        _ ≤ C₁ + C₁ := add_le_add (hpm (-1) (by norm_num)) (hpm 1 (by norm_num))
        _ = 2 * C₁ := by ring
    calc
      ‖S - ((L / (d : ℝ) : ℝ) : ℂ) * SwitchSqrt.bumpHat 0‖
        ≤ ‖S - ((L / (d : ℝ) : ℝ) : ℂ) *
            ∑ h ∈ Finset.Icc (-(1 : ℤ)) (1 : ℤ),
              SwitchSqrt.bumpHat ((h : ℝ) * L / (d : ℝ)) *
                SwitchSqrt.eC (((h : ℝ) * ((a : ℝ) - R₀)) / (d : ℝ))‖ + ‖T1‖ := by
          rw [hdecomp]; exact norm_add_le _ _
      _ ≤ C_tr + 2 * C₁ := add_le_add (ht1.trans htail_le) hT1
      _ ≤ max (C_tr + 2 * C₁) (2 * C_l1 + 2) := le_max_left _ _

def bumpMass : ℝ := ∫ u : ℝ, SwitchSqrt.bumpFun u

set_option maxHeartbeats 400000 in
lemma bumpHat_zero_eq_bumpMass : SwitchSqrt.bumpHat 0 = (bumpMass : ℂ) := by
  have hint : Integrable SwitchSqrt.bumpFun :=
    SwitchSqrt.bumpFun_contDiff.continuous.integrable_of_hasCompactSupport
      SwitchSqrt.bumpFun_hasCompactSupport
  unfold SwitchSqrt.bumpHat bumpMass
  rw [SwitchSqrt.fourier_real_eq_eC]
  have h1 : (∫ u : ℝ, SwitchSqrt.eC (-(u * 0)) * SwitchSqrt.bumpC u) =
      ∫ u : ℝ, Complex.ofRealCLM (SwitchSqrt.bumpFun u) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    simp [SwitchSqrt.eC_zero, SwitchSqrt.bumpC]
  rw [h1, Complex.ofRealCLM.integral_comp_comm hint]
  rfl

lemma bumpMass_bounds : 1 ≤ bumpMass ∧ bumpMass ≤ 2 := by
  obtain ⟨c₀, h1, h2, heq⟩ := SwitchSqrt.bumpHat_zero_real
  have hcm : bumpMass = c₀ :=
    Complex.ofReal_injective (bumpHat_zero_eq_bumpMass.symm.trans heq)
  rw [hcm]
  exact ⟨h1, h2⟩

set_option maxHeartbeats 700000 in
lemma bumpMass_pos : 0 < bumpMass := by linarith [bumpMass_bounds.1]

def trapBump (A B Δ t : ℝ) : ℝ :=
  (1 / (Δ * bumpMass)) * ∫ s in (A - 2 * Δ)..(B + 2 * Δ),
    SwitchSqrt.bumpFun ((t - (s - 3 * Δ / 2)) / Δ)

def trapBumpC (A B Δ t : ℝ) : ℂ := (trapBump A B Δ t : ℂ)

def shiftBumpHat (r Δ ξ : ℝ) : ℂ :=
  SwitchSqrt.eC (-(r * ξ)) * SwitchSqrt.bumpHat (Δ * ξ)

def trapHat (A B Δ ξ : ℝ) : ℂ :=
  ((1 / bumpMass : ℝ) : ℂ) *
    ∫ s in (A - 2 * Δ)..(B + 2 * Δ), shiftBumpHat (s - 3 * Δ / 2) Δ ξ

lemma trapBumpC_eq_integral (A B Δ t : ℝ) :
    trapBumpC A B Δ t =
      ((1 / (Δ * bumpMass) : ℝ) : ℂ) *
        ∫ s in (A - 2 * Δ)..(B + 2 * Δ),
          SwitchSqrt.bumpC ((t - (s - 3 * Δ / 2)) / Δ) := by
  unfold trapBumpC trapBump SwitchSqrt.bumpC
  rw [Complex.ofReal_mul]
  refine congrArg (((1 / (Δ * bumpMass) : ℝ) : ℂ) * ·) ?_
  symm
  exact intervalIntegral.integral_ofReal

lemma trapHat_zero (A B Δ : ℝ) :
    trapHat A B Δ 0 = (((B - A + 4 * Δ : ℝ) : ℂ)) := by
  unfold trapHat shiftBumpHat
  simp only [mul_zero, neg_zero, SwitchSqrt.eC_zero, one_mul, intervalIntegral.integral_const,
    Complex.real_smul, bumpHat_zero_eq_bumpMass]
  have hbm : (bumpMass : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr bumpMass_pos.ne'
  push_cast
  field_simp [hbm]
  ring

set_option maxHeartbeats 400000 in
private lemma trapBump_integral_subst (A B Δ t : ℝ) (hΔ : 0 < Δ) :
    (∫ s in (A - 2 * Δ)..(B + 2 * Δ), SwitchSqrt.bumpFun ((t - (s - 3 * Δ / 2)) / Δ)) =
    Δ * ∫ u in ((t - B - Δ / 2) / Δ)..((t - A + 7 * Δ / 2) / Δ), SwitchSqrt.bumpFun u := by
  have hc : -(1 / Δ) ≠ 0 := neg_ne_zero.mpr (by positivity)
  have hsub := intervalIntegral.integral_comp_mul_add
    (f := SwitchSqrt.bumpFun) (a := A - 2 * Δ) (b := B + 2 * Δ)
    (c := -(1 / Δ)) (d := (t + 3 * Δ / 2) / Δ) hc
  have heq : (fun s : ℝ => SwitchSqrt.bumpFun (-(1 / Δ) * s + (t + 3 * Δ / 2) / Δ)) =
      (fun s : ℝ => SwitchSqrt.bumpFun ((t - (s - 3 * Δ / 2)) / Δ)) := by
    ext s; congr 1; field_simp [hΔ.ne']; ring
  rw [heq] at hsub
  rw [hsub, intervalIntegral.integral_symm]
  have ha : -(1 / Δ) * (B + 2 * Δ) + (t + 3 * Δ / 2) / Δ = (t - B - Δ / 2) / Δ := by
    field_simp [hΔ.ne']; ring
  have hb : -(1 / Δ) * (A - 2 * Δ) + (t + 3 * Δ / 2) / Δ = (t - A + 7 * Δ / 2) / Δ := by
    field_simp [hΔ.ne']; ring
  rw [ha, hb]
  simp only [smul_eq_mul]
  field_simp [hΔ.ne']

lemma trapBump_nonneg {A B Δ : ℝ} (hAB : A ≤ B) (hΔ : 0 < Δ) (t : ℝ) :
    0 ≤ trapBump A B Δ t := by
  unfold trapBump
  have hbm := bumpMass_pos
  refine mul_nonneg (by positivity) ?_
  refine intervalIntegral.integral_nonneg (by linarith) fun s _ => SwitchSqrt.bumpFun_nonneg _

set_option maxHeartbeats 700000 in
lemma trapBump_le_one {A B Δ : ℝ} (hAB : A ≤ B) (hΔ : 0 < Δ) (t : ℝ) :
    trapBump A B Δ t ≤ 1 := by
  unfold trapBump
  rw [trapBump_integral_subst A B Δ t hΔ]
  have hint : Integrable SwitchSqrt.bumpFun :=
    SwitchSqrt.bumpFun_contDiff.continuous.integrable_of_hasCompactSupport
      SwitchSqrt.bumpFun_hasCompactSupport
  have hlo : (t - B - Δ / 2) / Δ ≤ (t - A + 7 * Δ / 2) / Δ :=
    div_le_div_of_nonneg_right (by linarith) hΔ.le
  have hle : (∫ u in ((t - B - Δ / 2) / Δ)..((t - A + 7 * Δ / 2) / Δ), SwitchSqrt.bumpFun u) ≤
      bumpMass := by
    rw [intervalIntegral.integral_of_le hlo]
    exact setIntegral_le_integral hint (Filter.Eventually.of_forall SwitchSqrt.bumpFun_nonneg)
  have hbm := bumpMass_pos
  calc
    (1 / (Δ * bumpMass)) * (Δ * ∫ u in ((t - B - Δ / 2) / Δ)..((t - A + 7 * Δ / 2) / Δ),
        SwitchSqrt.bumpFun u)
      ≤ (1 / (Δ * bumpMass)) * (Δ * bumpMass) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle hΔ.le) (by positivity)
    _ = 1 := by field_simp [hΔ.ne', hbm.ne']

set_option maxHeartbeats 700000 in
lemma trapBump_eq_one {A B Δ t : ℝ} (hΔ : 0 < Δ) (htA : A ≤ t) (htB : t ≤ B) :
    trapBump A B Δ t = 1 := by
  unfold trapBump
  rw [trapBump_integral_subst A B Δ t hΔ]
  have hlo : (t - B - Δ / 2) / Δ ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hΔ (by norm_num : (0 : ℝ) < 2)]; linarith
  have hhi : 5 / 2 ≤ (t - A + 7 * Δ / 2) / Δ := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hΔ]; linarith
  have hle : (t - B - Δ / 2) / Δ ≤ (t - A + 7 * Δ / 2) / Δ := by linarith
  have heq : (∫ u in ((t - B - Δ / 2) / Δ)..((t - A + 7 * Δ / 2) / Δ), SwitchSqrt.bumpFun u) =
      bumpMass := by
    rw [intervalIntegral.integral_of_le hle]
    unfold bumpMass
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro u hu
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hu
    rcases hu with h1 | h2
    · exact SwitchSqrt.bumpFun_eq_zero_of_le (h1.trans hlo)
    · exact SwitchSqrt.bumpFun_eq_zero_of_ge (hhi.trans h2.le)
  rw [heq]
  have hbm := bumpMass_pos
  field_simp [hΔ.ne', hbm.ne']

set_option maxHeartbeats 400000 in
lemma trapBump_eq_zero_of_le {A B Δ t : ℝ} (hAB : A ≤ B) (hΔ : 0 < Δ) (ht : t ≤ A - 3 * Δ) :
    trapBump A B Δ t = 0 := by
  unfold trapBump
  have hzero : ∀ s ∈ Set.uIcc (A - 2 * Δ) (B + 2 * Δ),
      SwitchSqrt.bumpFun ((t - (s - 3 * Δ / 2)) / Δ) = 0 := by
    intro s hs
    rw [Set.uIcc_of_le (by linarith)] at hs
    apply SwitchSqrt.bumpFun_eq_zero_of_le
    rw [div_le_div_iff₀ hΔ (by norm_num : (0 : ℝ) < 2)]
    linarith [hs.1]
  have hint0 : (∫ s in (A - 2 * Δ)..(B + 2 * Δ), SwitchSqrt.bumpFun ((t - (s - 3 * Δ / 2)) / Δ)) = 0 :=
    (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => hzero s hs).trans
      intervalIntegral.integral_zero
  rw [hint0, mul_zero]

set_option maxHeartbeats 400000 in
lemma trapBump_eq_zero_of_ge {A B Δ t : ℝ} (hAB : A ≤ B) (hΔ : 0 < Δ) (ht : B + 3 * Δ ≤ t) :
    trapBump A B Δ t = 0 := by
  unfold trapBump
  have hzero : ∀ s ∈ Set.uIcc (A - 2 * Δ) (B + 2 * Δ),
      SwitchSqrt.bumpFun ((t - (s - 3 * Δ / 2)) / Δ) = 0 := by
    intro s hs
    rw [Set.uIcc_of_le (by linarith)] at hs
    apply SwitchSqrt.bumpFun_eq_zero_of_ge
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hΔ]
    linarith [hs.2]
  have hint0 : (∫ s in (A - 2 * Δ)..(B + 2 * Δ), SwitchSqrt.bumpFun ((t - (s - 3 * Δ / 2)) / Δ)) = 0 :=
    (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => hzero s hs).trans
      intervalIntegral.integral_zero
  rw [hint0, mul_zero]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem trapBump_poisson_ap_trunc (K : ℕ) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (q r N : ℕ), 1 ≤ q → r < q →
        ∀ (A B Δ : ℝ), 0 < Δ → 4 * Δ ≤ A → A ≤ B → B + 5 * Δ ≤ (N : ℝ) →
          ∀ (M : ℕ), 1 ≤ M →
            ‖(∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % q = r), trapBumpC A B Δ (n : ℝ)) -
              ((1 / (q : ℝ) : ℝ) : ℂ) *
                ∑ h ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
                  trapHat A B Δ ((h : ℝ) / (q : ℝ)) *
                    SwitchSqrt.eC (((h : ℝ) * (r : ℝ)) / (q : ℝ))‖ ≤
              C * ((B - A + 4 * Δ) / Δ) * ((q : ℝ) / ((M : ℝ) * Δ)) ^ K := by
  obtain ⟨CK, hCK, htrunc⟩ := poisson_ap_bump_trunc_deg K hK
  refine ⟨CK, hCK, ?_⟩
  intro q r N hq hr A B Δ hΔ hA4 hAB hBN M hM
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hbm := bumpMass_pos
  have hbm1 : 1 ≤ bumpMass := bumpMass_bounds.1
  have hab_le : A - 2 * Δ ≤ B + 2 * Δ := by linarith
  let F_lhs (s : ℝ) : ℂ :=
    ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % q = r),
      SwitchSqrt.bumpC (((n : ℝ) - (s - 3 * Δ / 2)) / Δ)
  let F_rhs (s : ℝ) : ℂ :=
    ((Δ / (q : ℝ) : ℝ) : ℂ) *
      ∑ h ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        SwitchSqrt.bumpHat ((h : ℝ) * Δ / (q : ℝ)) *
          SwitchSqrt.eC (((h : ℝ) * ((r : ℝ) - (s - 3 * Δ / 2))) / (q : ℝ))
  have hcont_lhs : Continuous F_lhs :=
    continuous_sum_finset _ _ fun n _ => SwitchSqrt.bumpC_contDiff.continuous.comp (by fun_prop)
  have hcont_rhs : Continuous F_rhs :=
    continuous_const.mul (continuous_sum_finset _ _ fun h _ =>
      continuous_const.mul (by unfold SwitchSqrt.eC; fun_prop))
  have hlhs_eq :
      (∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % q = r), trapBumpC A B Δ (n : ℝ)) =
      ((1 / (Δ * bumpMass) : ℝ) : ℂ) * ∫ s in (A - 2 * Δ)..(B + 2 * Δ), F_lhs s := by
    simp_rw [trapBumpC_eq_integral]
    rw [← mul_sum]
    refine congrArg (((1 / (Δ * bumpMass) : ℝ) : ℂ) * ·) ?_
    exact (integral_sum_finset _ _ _ _ fun n _ =>
      (SwitchSqrt.bumpC_contDiff.continuous.comp (by fun_prop)).intervalIntegrable _ _).symm
  have hrhs_eq :
      ((1 / (q : ℝ) : ℝ) : ℂ) *
        (∑ h ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          trapHat A B Δ ((h : ℝ) / (q : ℝ)) *
            SwitchSqrt.eC (((h : ℝ) * (r : ℝ)) / (q : ℝ))) =
      ((1 / (Δ * bumpMass) : ℝ) : ℂ) * ∫ s in (A - 2 * Δ)..(B + 2 * Δ), F_rhs s := by
    have hF_pull : (∫ s in (A - 2 * Δ)..(B + 2 * Δ), F_rhs s) =
        ((Δ / (q : ℝ) : ℝ) : ℂ) *
          ∑ h ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            ∫ s in (A - 2 * Δ)..(B + 2 * Δ),
              SwitchSqrt.bumpHat ((h : ℝ) * Δ / (q : ℝ)) *
                SwitchSqrt.eC (((h : ℝ) * ((r : ℝ) - (s - 3 * Δ / 2))) / (q : ℝ)) := by
      dsimp only [F_rhs]
      rw [intervalIntegral.integral_const_mul]
      refine congrArg (((Δ / (q : ℝ) : ℝ) : ℂ) * ·) ?_
      refine integral_sum_finset _ _ _ _ fun h _ => ?_
      have hc : Continuous (fun s : ℝ => SwitchSqrt.bumpHat ((h : ℝ) * Δ / (q : ℝ)) *
          SwitchSqrt.eC (((h : ℝ) * ((r : ℝ) - (s - 3 * Δ / 2))) / (q : ℝ))) :=
        continuous_const.mul (by unfold SwitchSqrt.eC; fun_prop)
      exact hc.intervalIntegrable _ _
    rw [hF_pull, ← mul_assoc]
    have hcoeff : ((1 / (Δ * bumpMass) : ℝ) : ℂ) * ((Δ / (q : ℝ) : ℝ) : ℂ) =
        ((1 / (q : ℝ) : ℝ) : ℂ) * ((1 / bumpMass : ℝ) : ℂ) := by
      push_cast
      have hΔc : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ.ne'
      have hqc : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hqpos.ne'
      have hbmc : (bumpMass : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hbm.ne'
      field_simp [hΔc, hqc, hbmc]
    rw [hcoeff, mul_assoc]
    refine congrArg (((1 / (q : ℝ) : ℝ) : ℂ) * ·) ?_
    rw [mul_sum]
    refine sum_congr rfl fun h _ => ?_
    unfold trapHat shiftBumpHat
    rw [mul_assoc]
    refine congrArg (((1 / bumpMass : ℝ) : ℂ) * ·) ?_
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun s _ => ?_
    have hec : SwitchSqrt.eC (((h : ℝ) * ((r : ℝ) - (s - 3 * Δ / 2))) / (q : ℝ)) =
        SwitchSqrt.eC (-((s - 3 * Δ / 2) * ((h : ℝ) / (q : ℝ)))) *
          SwitchSqrt.eC (((h : ℝ) * (r : ℝ)) / (q : ℝ)) := by
      rw [← SwitchSqrt.eC_add]; congr 1; ring
    have harg : Δ * ((h : ℝ) / (q : ℝ)) = (h : ℝ) * Δ / (q : ℝ) := by ring
    rw [hec, harg]; ring
  rw [hlhs_eq, hrhs_eq, ← mul_sub, ← intervalIntegral.integral_sub
    (hcont_lhs.intervalIntegrable _ _) (hcont_rhs.intervalIntegrable _ _)]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hpw : ∀ s ∈ Set.Icc (A - 2 * Δ) (B + 2 * Δ),
      ‖F_lhs s - F_rhs s‖ ≤ CK * ((q : ℝ) / ((M : ℝ) * Δ)) ^ K := by
    intro s hs
    have hR0_nn : 0 ≤ s - 3 * Δ / 2 := by linarith [hs.1]
    have hR0_N : (s - 3 * Δ / 2) + 3 * Δ ≤ (N : ℝ) := by linarith [hs.2]
    have heq_tsum := SwitchSqrt.finset_ap_bump_eq_tsum q r N hq hr (s - 3 * Δ / 2) Δ hR0_nn hΔ hR0_N
    have hcast_r : ((r : ℕ) : ℝ) = ((r : ℤ) : ℝ) := by norm_cast
    dsimp only [F_lhs, F_rhs]
    rw [heq_tsum]
    simp_rw [hcast_r]
    exact htrunc q hq (r : ℤ) (s - 3 * Δ / 2) Δ hΔ M hM
  have hint_bd := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := A - 2 * Δ) (b := B + 2 * Δ) (C := CK * ((q : ℝ) / ((M : ℝ) * Δ)) ^ K)
    (fun s hs => hpw s (by rw [Set.uIoc_of_le hab_le] at hs; exact ⟨hs.1.le, hs.2⟩))
  have hlen : |(B + 2 * Δ) - (A - 2 * Δ)| = B - A + 4 * Δ := by
    rw [abs_of_nonneg (by linarith)]; ring
  rw [hlen] at hint_bd
  calc
    (1 / (Δ * bumpMass)) * ‖∫ s in (A - 2 * Δ)..(B + 2 * Δ), (F_lhs s - F_rhs s)‖
      ≤ (1 / (Δ * bumpMass)) * (CK * ((q : ℝ) / ((M : ℝ) * Δ)) ^ K * (B - A + 4 * Δ)) :=
        mul_le_mul_of_nonneg_left hint_bd (by positivity)
    _ ≤ (1 / Δ) * (CK * ((q : ℝ) / ((M : ℝ) * Δ)) ^ K * (B - A + 4 * Δ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact one_div_le_one_div_of_le hΔ (by nlinarith)
    _ = CK * ((B - A + 4 * Δ) / Δ) * ((q : ℝ) / ((M : ℝ) * Δ)) ^ K := by ring

set_option maxHeartbeats 2100000 in
lemma trapBump_ap_zero_err :
    ∃ C : ℝ, 0 < C ∧
      ∀ (q r N : ℕ), 1 ≤ q → r < q →
        ∀ (A B Δ : ℝ), 0 < Δ → 4 * Δ ≤ A → A ≤ B → B + 5 * Δ ≤ (N : ℝ) →
          ‖(∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % q = r), trapBumpC A B Δ (n : ℝ)) -
            (((B - A + 4 * Δ) / (q : ℝ) : ℝ) : ℂ)‖ ≤
            C * ((B - A + 4 * Δ) / Δ) := by
  obtain ⟨C₀, hC₀, herr⟩ := poisson_ap_bump_zero_err
  refine ⟨C₀, hC₀, ?_⟩
  intro q r N hq hr A B Δ hΔ hA4 hAB hBN
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hbm := bumpMass_pos
  have hbm1 : 1 ≤ bumpMass := bumpMass_bounds.1
  have hab_le : A - 2 * Δ ≤ B + 2 * Δ := by linarith
  let F_lhs (s : ℝ) : ℂ :=
    ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % q = r),
      SwitchSqrt.bumpC (((n : ℝ) - (s - 3 * Δ / 2)) / Δ)
  let c_rhs : ℂ := ((Δ / (q : ℝ) : ℝ) : ℂ) * SwitchSqrt.bumpHat 0
  have hcont_lhs : Continuous F_lhs :=
    continuous_sum_finset _ _ fun n _ => SwitchSqrt.bumpC_contDiff.continuous.comp (by fun_prop)
  have hlhs_eq :
      (∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % q = r), trapBumpC A B Δ (n : ℝ)) =
      ((1 / (Δ * bumpMass) : ℝ) : ℂ) * ∫ s in (A - 2 * Δ)..(B + 2 * Δ), F_lhs s := by
    simp_rw [trapBumpC_eq_integral]
    rw [← mul_sum]
    refine congrArg (((1 / (Δ * bumpMass) : ℝ) : ℂ) * ·) ?_
    exact (integral_sum_finset _ _ _ _ fun n _ =>
      (SwitchSqrt.bumpC_contDiff.continuous.comp (by fun_prop)).intervalIntegrable _ _).symm
  have hrhs_eq :
      (((B - A + 4 * Δ) / (q : ℝ) : ℝ) : ℂ) =
      ((1 / (Δ * bumpMass) : ℝ) : ℂ) * ∫ _s in (A - 2 * Δ)..(B + 2 * Δ), c_rhs := by
    rw [intervalIntegral.integral_const, Complex.real_smul]
    dsimp only [c_rhs]
    rw [bumpHat_zero_eq_bumpMass]
    have hΔc : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ.ne'
    have hqc : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hqpos.ne'
    have hbmc : (bumpMass : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hbm.ne'
    push_cast
    field_simp [hΔc, hqc, hbmc]
    ring
  rw [hlhs_eq, hrhs_eq, ← mul_sub, ← intervalIntegral.integral_sub
    (hcont_lhs.intervalIntegrable _ _) (intervalIntegrable_const)]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hpw : ∀ s ∈ Set.Icc (A - 2 * Δ) (B + 2 * Δ), ‖F_lhs s - c_rhs‖ ≤ C₀ := by
    intro s hs
    have hR0_nn : 0 ≤ s - 3 * Δ / 2 := by linarith [hs.1]
    have hR0_N : (s - 3 * Δ / 2) + 3 * Δ ≤ (N : ℝ) := by linarith [hs.2]
    have heq_tsum := SwitchSqrt.finset_ap_bump_eq_tsum q r N hq hr (s - 3 * Δ / 2) Δ hR0_nn hΔ hR0_N
    have hcast_r : ((r : ℕ) : ℝ) = ((r : ℤ) : ℝ) := by norm_cast
    dsimp only [F_lhs, c_rhs]
    rw [heq_tsum]
    simp_rw [hcast_r]
    exact herr q hq (r : ℤ) (s - 3 * Δ / 2) Δ hΔ
  have hint_bd := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := A - 2 * Δ) (b := B + 2 * Δ) (C := C₀)
    (fun s hs => hpw s (by rw [Set.uIoc_of_le hab_le] at hs; exact ⟨hs.1.le, hs.2⟩))
  have hlen : |(B + 2 * Δ) - (A - 2 * Δ)| = B - A + 4 * Δ := by
    rw [abs_of_nonneg (by linarith)]; ring
  rw [hlen] at hint_bd
  calc
    (1 / (Δ * bumpMass)) * ‖∫ s in (A - 2 * Δ)..(B + 2 * Δ), (F_lhs s - c_rhs)‖
      ≤ (1 / (Δ * bumpMass)) * (C₀ * (B - A + 4 * Δ)) :=
        mul_le_mul_of_nonneg_left hint_bd (by positivity)
    _ ≤ (1 / Δ) * (C₀ * (B - A + 4 * Δ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact one_div_le_one_div_of_le hΔ (by nlinarith)
    _ = C₀ * ((B - A + 4 * Δ) / Δ) := by ring

set_option maxHeartbeats 1300000 in
lemma sum_divisors_moebius_div_eq_totient_div {q : ℕ} (hq : 1 ≤ q) :
    (∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ)) =
      (Nat.totient q : ℝ) / (q : ℝ) := by
  have hq0 : q ≠ 0 := by omega
  have hqr : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq0
  let phi : ArithmeticFunction ℤ := ⟨fun n => (Nat.totient n : ℤ), by simp⟩
  have hzeta_phi : (ArithmeticFunction.zeta : ArithmeticFunction ℤ) * phi =
      (ArithmeticFunction.id : ArithmeticFunction ℤ) := by
    ext n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [phi]
    · rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal' (f := fun x y =>
        (ArithmeticFunction.zeta : ArithmeticFunction ℤ) x * phi y)]
      have hsum : (∑ d ∈ n.divisors, (ArithmeticFunction.zeta : ArithmeticFunction ℤ) (n / d) * phi d) =
          ∑ d ∈ n.divisors, (Nat.totient d : ℤ) := by
        refine sum_congr rfl fun d hd => ?_
        have hdvd := (Nat.mem_divisors.mp hd).1
        have hnd0 : n / d ≠ 0 := by
          intro hz; have hm := Nat.mul_div_cancel' hdvd; rw [hz, mul_zero] at hm; exact hn0 hm.symm
        simp [phi, ArithmeticFunction.zeta_apply, hnd0]
      rw [hsum]
      simp only [ArithmeticFunction.natCoe_apply, ArithmeticFunction.id_apply]
      exact_mod_cast Nat.sum_totient n
  have hphi : phi = ArithmeticFunction.moebius * (ArithmeticFunction.id : ArithmeticFunction ℤ) := by
    calc
      phi = 1 * phi := (one_mul _).symm
      _ = (ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) * phi := by
          rw [ArithmeticFunction.moebius_mul_coe_zeta]
      _ = ArithmeticFunction.moebius * ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) * phi) :=
          mul_assoc _ _ _
      _ = ArithmeticFunction.moebius * (ArithmeticFunction.id : ArithmeticFunction ℤ) := by
          rw [hzeta_phi]
  have hid : (∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℤ) * ((q / d : ℕ) : ℤ)) =
      (Nat.totient q : ℤ) := by
    have hval := congrArg (fun f : ArithmeticFunction ℤ => f q) hphi
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (f := fun x y =>
      ArithmeticFunction.moebius x * (ArithmeticFunction.id : ArithmeticFunction ℤ) y)] at hval
    simpa [phi] using hval.symm
  have hidR : (∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℝ) * ((q / d : ℕ) : ℝ)) =
      (Nat.totient q : ℝ) := by
    have hcast := congrArg (Int.cast : ℤ → ℝ) hid
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] using hcast
  rw [eq_div_iff hqr, sum_mul, ← hidR]
  refine sum_congr rfl fun d hd => ?_
  have hdvd : d ∣ q := (Nat.mem_divisors.mp hd).1
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_dvd_of_pos hdvd (by omega))
  have hmul_eq : (d : ℝ) * ((q / d : ℕ) : ℝ) = (q : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hdvd
  field_simp [hdpos.ne']
  linarith [congrArg ((ArithmeticFunction.moebius d : ℝ) * ·) hmul_eq]

set_option maxHeartbeats 2100000 in
theorem trapBump_coprime_sum :
    ∃ C : ℝ, 0 < C ∧
      ∀ (q N : ℕ), 1 ≤ q →
        ∀ (A B Δ : ℝ), 0 < Δ → 4 * Δ ≤ A → A ≤ B → B + 5 * Δ ≤ (N : ℝ) →
          ‖(∑ n ∈ (Finset.Icc 1 N).filter (fun n => Nat.Coprime n q), trapBumpC A B Δ (n : ℝ)) -
            (((Nat.totient q : ℝ) / (q : ℝ) * (B - A + 4 * Δ) : ℝ) : ℂ)‖ ≤
            C * (q.divisors.card : ℝ) * ((B - A + 4 * Δ) / Δ) := by
  obtain ⟨C₀, hC₀, herr⟩ := trapBump_ap_zero_err
  refine ⟨C₀, hC₀, ?_⟩
  intro q N hq A B Δ hΔ hA4 hAB hBN
  have hrewrite :
      (∑ n ∈ (Finset.Icc 1 N).filter (fun n => Nat.Coprime n q), trapBumpC A B Δ (n : ℝ)) =
      ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℂ) *
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % d = 0), trapBumpC A B Δ (n : ℝ) := by
    rw [sum_filter]
    have h1 : (∑ n ∈ Finset.Icc 1 N, if Nat.Coprime n q then trapBumpC A B Δ (n : ℝ) else 0) =
        ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ q.divisors,
          if d ∣ n then (ArithmeticFunction.moebius d : ℂ) * trapBumpC A B Δ (n : ℝ) else 0 := by
      refine sum_congr rfl fun n _ => ?_
      have hite : (if Nat.Coprime n q then trapBumpC A B Δ (n : ℝ) else 0) =
          (if Nat.Coprime n q then (1 : ℂ) else 0) * trapBumpC A B Δ (n : ℝ) := by
        split_ifs <;> ring
      rw [hite, moebius_coprime_indicator n q hq, sum_mul]
      refine sum_congr rfl fun d _ => by split_ifs <;> ring
    rw [h1, sum_comm]
    refine sum_congr rfl fun d _ => ?_
    rw [← sum_filter, mul_sum]
    refine sum_congr ?_ fun _ _ => rfl
    ext n; simp only [mem_filter, Nat.dvd_iff_mod_eq_zero]
  have hmain :
      (((Nat.totient q : ℝ) / (q : ℝ) * (B - A + 4 * Δ) : ℝ) : ℂ) =
      ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℂ) *
        (((B - A + 4 * Δ) / (d : ℝ) : ℝ) : ℂ) := by
    have hR : (Nat.totient q : ℝ) / (q : ℝ) * (B - A + 4 * Δ) =
        ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℝ) * ((B - A + 4 * Δ) / (d : ℝ)) := by
      rw [← sum_divisors_moebius_div_eq_totient_div hq, sum_mul]
      refine sum_congr rfl fun d _ => by ring
    exact_mod_cast hR
  rw [hrewrite, hmain, ← sum_sub_distrib]
  calc
    ‖∑ d ∈ q.divisors, ((ArithmeticFunction.moebius d : ℂ) *
        (∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % d = 0), trapBumpC A B Δ (n : ℝ)) -
      (ArithmeticFunction.moebius d : ℂ) * (((B - A + 4 * Δ) / (d : ℝ) : ℝ) : ℂ))‖
      ≤ ∑ d ∈ q.divisors, ‖(ArithmeticFunction.moebius d : ℂ) *
          ((∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % d = 0), trapBumpC A B Δ (n : ℝ)) -
            (((B - A + 4 * Δ) / (d : ℝ) : ℝ) : ℂ))‖ := by
        refine (norm_sum_le _ _).trans_eq ?_
        refine sum_congr rfl fun d _ => by rw [← mul_sub]
    _ ≤ ∑ _d ∈ q.divisors, C₀ * ((B - A + 4 * Δ) / Δ) := by
        refine sum_le_sum fun d hd => ?_
        have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (by omega)
        rw [norm_mul]
        calc
          ‖(ArithmeticFunction.moebius d : ℂ)‖ *
              ‖(∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % d = 0), trapBumpC A B Δ (n : ℝ)) -
                (((B - A + 4 * Δ) / (d : ℝ) : ℝ) : ℂ)‖
            ≤ 1 * (C₀ * ((B - A + 4 * Δ) / Δ)) :=
              mul_le_mul (norm_moebius_le_one d) (herr d 0 N hd1 hd1 A B Δ hΔ hA4 hAB hBN)
                (norm_nonneg _) zero_le_one
          _ = C₀ * ((B - A + 4 * Δ) / Δ) := one_mul _
    _ = C₀ * (q.divisors.card : ℝ) * ((B - A + 4 * Δ) / Δ) := by
        rw [sum_const, nsmul_eq_mul]; ring

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private lemma shift_mul_C2_bounds {f : ℝ → ℂ} {Mb : ℝ} (hMb : 0 < Mb)
    (hcd_b : ContDiff ℝ 2 f) (hb0 : ∀ ξ, ‖f ξ‖ ≤ Mb) (hb1 : ∀ ξ, ‖deriv f ξ‖ ≤ Mb)
    (hb2 : ∀ ξ, ‖deriv (deriv f) ξ‖ ≤ Mb) (r Δ : ℝ) (hΔ : 0 < Δ) :
    let M : ℝ := (1 + 2 * Real.pi) ^ 2 * Mb
    let g (ξ : ℝ) : ℂ := SwitchSqrt.eC (-(r * ξ)) * f (Δ * ξ)
    ContDiff ℝ 2 g ∧
    (∀ ξ : ℝ, ‖g ξ‖ ≤ M) ∧
    (∀ ξ : ℝ, ‖deriv g ξ‖ ≤ M * (|r| + Δ)) ∧
    (∀ ξ : ℝ, ‖deriv (deriv g) ξ‖ ≤ M * (|r| + Δ) ^ 2) := by
  intro M g
  let α : ℂ := (-(2 * Real.pi * r : ℝ) : ℂ) * Complex.I
  let efun (ξ : ℝ) : ℂ := SwitchSqrt.eC (-(r * ξ))
  let bfun (ξ : ℝ) : ℂ := f (Δ * ξ)
  have he_eq (ξ : ℝ) : efun ξ = Complex.exp (α * Complex.ofRealCLM ξ) := by
    dsimp only [efun, α]; unfold SwitchSqrt.eC; congr 1; simp [Complex.ofRealCLM_apply]; ring
  have hcd_e : ContDiff ℝ 2 efun := by
    have hfn : efun = fun ξ : ℝ => Complex.exp (α * Complex.ofRealCLM ξ) := funext he_eq
    rw [hfn]
    exact Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
  have hcd_bf : ContDiff ℝ 2 bfun := hcd_b.comp (contDiff_const.mul contDiff_id)
  have hcd_g : ContDiff ℝ 2 g := hcd_e.mul hcd_bf
  have hd_e (ξ : ℝ) : HasDerivAt efun (α * efun ξ) ξ := by
    have hlin : HasDerivAt (fun x : ℝ => α * Complex.ofRealCLM x) α ξ := by
      have h1 := (Complex.ofRealCLM.hasDerivAt (x := ξ)).const_mul α
      simpa [Complex.ofRealCLM_apply] using h1
    have h2 : HasDerivAt (fun x : ℝ => Complex.exp (α * Complex.ofRealCLM x))
        (Complex.exp (α * Complex.ofRealCLM ξ) * α) ξ := hlin.cexp
    rw [mul_comm (Complex.exp _) α, ← he_eq ξ] at h2
    exact h2.congr_of_eventuallyEq (Filter.Eventually.of_forall he_eq)
  have hcd_b1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hcd_b).2.2
  have hd_b (ξ : ℝ) : HasDerivAt bfun ((Δ : ℂ) * deriv f (Δ * ξ)) ξ := by
    have hdiff : HasDerivAt f (deriv f (Δ * ξ)) (Δ * ξ) :=
      ((hcd_b.differentiable (by norm_num)).differentiableAt).hasDerivAt
    have haff : HasDerivAt (fun x : ℝ => Δ * x) Δ ξ := by
      simpa only [mul_one] using (hasDerivAt_id' ξ).const_mul Δ
    simpa [bfun, Function.comp_def, Complex.real_smul] using hdiff.scomp ξ haff
  have hd_b1 (ξ : ℝ) : HasDerivAt (fun x : ℝ => deriv f (Δ * x))
      ((Δ : ℂ) * deriv (deriv f) (Δ * ξ)) ξ := by
    have hdiff : HasDerivAt (deriv f) (deriv (deriv f) (Δ * ξ)) (Δ * ξ) :=
      ((hcd_b1.differentiable (by norm_num)).differentiableAt).hasDerivAt
    have haff : HasDerivAt (fun x : ℝ => Δ * x) Δ ξ := by
      simpa only [mul_one] using (hasDerivAt_id' ξ).const_mul Δ
    simpa [Function.comp_def, Complex.real_smul] using hdiff.scomp ξ haff
  have hα_norm : ‖α‖ = 2 * Real.pi * |r| := by
    dsimp only [α]
    rw [norm_mul, Complex.norm_I, mul_one, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_of_pos (by positivity [Real.pi_pos])]
  have hd1 (ξ : ℝ) : deriv g ξ =
      α * efun ξ * bfun ξ + efun ξ * ((Δ : ℂ) * deriv f (Δ * ξ)) :=
    ((hd_e ξ).mul (hd_b ξ)).deriv
  have hd2 (ξ : ℝ) : deriv (deriv g) ξ =
      α ^ 2 * efun ξ * bfun ξ +
      2 * α * efun ξ * ((Δ : ℂ) * deriv f (Δ * ξ)) +
      efun ξ * ((Δ : ℂ) ^ 2 * deriv (deriv f) (Δ * ξ)) := by
    have hfn : deriv g =
        (fun x => α * (efun x * bfun x)) + (fun x => (Δ : ℂ) * (efun x * deriv f (Δ * x))) := by
      ext x; simp only [Pi.add_apply]; rw [hd1 x]; ring
    rw [hfn]
    have hterm1 : HasDerivAt (fun x => α * (efun x * bfun x))
        (α * (α * efun ξ * bfun ξ + efun ξ * ((Δ : ℂ) * deriv f (Δ * ξ)))) ξ :=
      ((hd_e ξ).mul (hd_b ξ)).const_mul α
    have hterm2 : HasDerivAt (fun x => (Δ : ℂ) * (efun x * deriv f (Δ * x)))
        ((Δ : ℂ) * (α * efun ξ * deriv f (Δ * ξ) +
          efun ξ * ((Δ : ℂ) * deriv (deriv f) (Δ * ξ)))) ξ :=
      ((hd_e ξ).mul (hd_b1 ξ)).const_mul (Δ : ℂ)
    rw [(hterm1.add hterm2).deriv]; ring
  have htri3 : ∀ x y z : ℂ, ‖x + y + z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ := fun x y z =>
    (norm_add_le (x + y) z).trans (add_le_add (norm_add_le x y) le_rfl)
  refine ⟨hcd_g, ?_, ?_, ?_⟩
  · intro ξ
    dsimp only [g]
    rw [norm_mul, SwitchSqrt.norm_eC, one_mul]
    calc ‖f (Δ * ξ)‖ ≤ Mb := hb0 _
      _ ≤ M := by
        dsimp only [M]
        have : (1 : ℝ) ≤ (1 + 2 * Real.pi) ^ 2 := by nlinarith [Real.pi_pos]
        nlinarith
  · intro ξ
    rw [hd1 ξ]
    have he1 : ‖efun ξ‖ = 1 := SwitchSqrt.norm_eC _
    calc
      ‖α * efun ξ * bfun ξ + efun ξ * ((Δ : ℂ) * deriv f (Δ * ξ))‖
        ≤ ‖α * efun ξ * bfun ξ‖ + ‖efun ξ * ((Δ : ℂ) * deriv f (Δ * ξ))‖ := norm_add_le _ _
      _ = ‖α‖ * 1 * ‖bfun ξ‖ + 1 * (Δ * ‖deriv f (Δ * ξ)‖) := by
          simp only [norm_mul, he1, Complex.norm_real, Real.norm_of_nonneg hΔ.le]
      _ ≤ (2 * Real.pi * |r|) * Mb + Δ * Mb := by
          rw [hα_norm, mul_one, one_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left (hb0 _) (by positivity [Real.pi_pos]))
            (mul_le_mul_of_nonneg_left (hb1 _) hΔ.le)
      _ = Mb * (2 * Real.pi * |r| + Δ) := by ring
      _ ≤ M * (|r| + Δ) := by
          dsimp only [M]
          have h1 : (2 * Real.pi : ℝ) ≤ (1 + 2 * Real.pi) ^ 2 := by nlinarith [Real.pi_pos]
          have h2 : (1 : ℝ) ≤ (1 + 2 * Real.pi) ^ 2 := by nlinarith [Real.pi_pos]
          have hlin : 2 * Real.pi * |r| + Δ ≤ (1 + 2 * Real.pi) ^ 2 * (|r| + Δ) := by
            nlinarith [abs_nonneg r, hΔ.le]
          have := mul_le_mul_of_nonneg_left hlin hMb.le
          linarith
  · intro ξ
    rw [hd2 ξ]
    have he1 : ‖efun ξ‖ = 1 := SwitchSqrt.norm_eC _
    calc
      ‖α ^ 2 * efun ξ * bfun ξ +
          2 * α * efun ξ * ((Δ : ℂ) * deriv f (Δ * ξ)) +
          efun ξ * ((Δ : ℂ) ^ 2 * deriv (deriv f) (Δ * ξ))‖
        ≤ ‖α ^ 2 * efun ξ * bfun ξ‖ +
          ‖2 * α * efun ξ * ((Δ : ℂ) * deriv f (Δ * ξ))‖ +
          ‖efun ξ * ((Δ : ℂ) ^ 2 * deriv (deriv f) (Δ * ξ))‖ := htri3 _ _ _
      _ = ‖α‖ ^ 2 * ‖bfun ξ‖ + 2 * ‖α‖ * Δ * ‖deriv f (Δ * ξ)‖ +
          Δ ^ 2 * ‖deriv (deriv f) (Δ * ξ)‖ := by
          simp only [norm_mul, norm_pow, he1, Complex.norm_real, Real.norm_of_nonneg hΔ.le,
            Complex.norm_ofNat]
          ring
      _ ≤ (2 * Real.pi * |r|) ^ 2 * Mb + 2 * (2 * Real.pi * |r|) * Δ * Mb + Δ ^ 2 * Mb := by
          rw [hα_norm]
          refine add_le_add (add_le_add ?_ ?_) ?_
          · exact mul_le_mul_of_nonneg_left (hb0 _) (by positivity)
          · exact mul_le_mul_of_nonneg_left (hb1 _) (by positivity [Real.pi_pos])
          · exact mul_le_mul_of_nonneg_left (hb2 _) (by positivity)
      _ = Mb * (2 * Real.pi * |r| + Δ) ^ 2 := by ring
      _ ≤ M * (|r| + Δ) ^ 2 := by
          dsimp only [M]
          have hlin : 2 * Real.pi * |r| + Δ ≤ (1 + 2 * Real.pi) * (|r| + Δ) := by
            nlinarith [Real.pi_pos, abs_nonneg r]
          have hsq : (2 * Real.pi * |r| + Δ) ^ 2 ≤ ((1 + 2 * Real.pi) * (|r| + Δ)) ^ 2 :=
            pow_le_pow_left₀ (by positivity [Real.pi_pos]) hlin 2
          calc
            Mb * (2 * Real.pi * |r| + Δ) ^ 2
              ≤ Mb * ((1 + 2 * Real.pi) * (|r| + Δ)) ^ 2 := mul_le_mul_of_nonneg_left hsq hMb.le
            _ = (1 + 2 * Real.pi) ^ 2 * Mb * (|r| + Δ) ^ 2 := by ring

lemma shiftBumpHat_C2_bounds :
    ∃ M : ℝ, 0 < M ∧ ∀ (r Δ : ℝ), 0 < Δ →
      ContDiff ℝ 2 (shiftBumpHat r Δ) ∧
      (∀ ξ : ℝ, ‖shiftBumpHat r Δ ξ‖ ≤ M) ∧
      (∀ ξ : ℝ, ‖deriv (shiftBumpHat r Δ) ξ‖ ≤ M * (|r| + Δ)) ∧
      (∀ ξ : ℝ, ‖deriv (deriv (shiftBumpHat r Δ)) ξ‖ ≤ M * (|r| + Δ) ^ 2) := by
  obtain ⟨Mb, hMb, hcd_b, hb0, hb1, hb2⟩ := SwitchSqrt.bumpHat_deriv_bounds
  exact ⟨(1 + 2 * Real.pi) ^ 2 * Mb, by positivity [Real.pi_pos],
    fun r Δ hΔ => shift_mul_C2_bounds hMb hcd_b hb0 hb1 hb2 r Δ hΔ⟩

end
end MaynardReduction.TripleDivisor

namespace MaynardReduction.TripleSmooth
open Finset MeasureTheory Set Filter
open Erdos287 Erdos287.MaassPoincare Erdos287.KuznetsovRadial Erdos287.BesselTransform
open Erdos287.SpectralResolution Erdos287.SpectralProbe Erdos287.SpectralProbe.ExchangeBudget
open Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound Erdos287.ClassicalDI.IntervalMean
open Erdos287.DIBilinear Erdos287.DIAverage Erdos287.DIMellin Erdos287.PairPrimeMoment
open Erdos287.DICutoff
open MaynardReduction.TripleSpectrum.Pairing
open scoped BigOperators Topology ComplexConjugate SchwartzMap FourierTransform ContDiff Classical
noncomputable section
def logCut (W v : ℝ) : ℝ :=
  KernelIntegrals.averagedCutoff 4 (-v) * KernelIntegrals.averagedCutoff 4 (v - W)

lemma logCut_bounds (W v : ℝ) : 0 ≤ logCut W v ∧ logCut W v ≤ 1 := by
  have h1 := KernelIntegrals.averagedCutoff_bounds 4 (-v)
  have h2 := KernelIntegrals.averagedCutoff_bounds 4 (v - W)
  exact ⟨mul_nonneg h1.1 h2.1, (mul_le_mul h1.2 h2.2 h2.1 zero_le_one).trans_eq (one_mul 1)⟩

lemma logCut_eq_one {W v : ℝ} (hv0 : 0 ≤ v) (hvW : v ≤ W) : logCut W v = 1 := by
  unfold logCut
  rw [KernelIntegrals.averagedCutoff_eq_one (by linarith only [hv0]),
    KernelIntegrals.averagedCutoff_eq_one (by linarith only [hvW]), one_mul]

lemma logCut_eq_zero_left {W v : ℝ} (hv : v ≤ -1) : logCut W v = 0 := by
  unfold logCut
  rw [KernelIntegrals.averagedCutoff_eq_zero (r := 4) (x := -v) (by linarith only [hv]), zero_mul]

lemma logCut_eq_zero_right {W v : ℝ} (hv : W + 1 ≤ v) : logCut W v = 0 := by
  unfold logCut
  rw [KernelIntegrals.averagedCutoff_eq_zero (r := 4) (x := v - W) (by linarith only [hv]), mul_zero]

lemma logCut_contDiff (W : ℝ) : ContDiff ℝ ∞ (logCut W) :=
  ((KernelIntegrals.averagedCutoff_contDiff 4).comp contDiff_neg).mul
    ((KernelIntegrals.averagedCutoff_contDiff 4).comp (contDiff_id.sub contDiff_const))

set_option maxHeartbeats 2100000 in
private lemma logCut_deriv_bounds (W : ℝ) :
    (∀ v, |logCut W v| ≤ 1) ∧
    (∀ v, |deriv (logCut W) v| ≤ 80) ∧
    (∀ v, |deriv (deriv (logCut W)) v| ≤ 6400) := by
  let f (v : ℝ) : ℝ := KernelIntegrals.averagedCutoff 4 (-v)
  let g (v : ℝ) : ℝ := KernelIntegrals.averagedCutoff 4 (v - W)
  have hcd_a : ContDiff ℝ ∞ (KernelIntegrals.averagedCutoff 4) := KernelIntegrals.averagedCutoff_contDiff 4
  have hcd_f : ContDiff ℝ 2 f := (hcd_a.comp contDiff_neg).of_le (by simp)
  have hcd_g : ContDiff ℝ 2 g := (hcd_a.comp (contDiff_id.sub contDiff_const)).of_le (by simp)
  have ha0 (x : ℝ) : |KernelIntegrals.averagedCutoff 4 x| ≤ 1 := by
    have hb := KernelIntegrals.averagedCutoff_bounds 4 x
    exact abs_le.mpr ⟨by linarith only [hb.1], hb.2⟩
  have ha1 (x : ℝ) : |deriv (KernelIntegrals.averagedCutoff 4) x| ≤ 40 := by
    rw [← iteratedDeriv_one]
    exact (KernelIntegrals.averagedCutoff_derivative_bound 4 1 (by norm_num) x).trans (by norm_num)
  have ha2 (x : ℝ) : |deriv (deriv (KernelIntegrals.averagedCutoff 4)) x| ≤ 1600 := by
    have h2 : deriv (deriv (KernelIntegrals.averagedCutoff 4)) x =
        iteratedDeriv 2 (KernelIntegrals.averagedCutoff 4) x := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [h2]
    exact (KernelIntegrals.averagedCutoff_derivative_bound 4 2 (by norm_num) x).trans (by norm_num)
  have hdf1 (v : ℝ) : HasDerivAt f (-deriv (KernelIntegrals.averagedCutoff 4) (-v)) v := by
    have hd := ((hcd_a.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).differentiable (by norm_num)).differentiableAt.hasDerivAt (x := -v)
    simpa [f, Function.comp_def] using hd.comp v (hasDerivAt_neg v)
  have hdg1 (v : ℝ) : HasDerivAt g (deriv (KernelIntegrals.averagedCutoff 4) (v - W)) v := by
    have hd := ((hcd_a.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).differentiable (by norm_num)).differentiableAt.hasDerivAt (x := v - W)
    simpa [g, Function.comp_def] using hd.comp v ((hasDerivAt_id v).sub_const W)
  have hcd_a1 : ContDiff ℝ 1 (deriv (KernelIntegrals.averagedCutoff 4)) :=
    (contDiff_succ_iff_deriv.mp (hcd_a.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞))).2.2
  have hdf2 (v : ℝ) : HasDerivAt (deriv f) (deriv (deriv (KernelIntegrals.averagedCutoff 4)) (-v)) v := by
    have hfn : deriv f = fun x => -deriv (KernelIntegrals.averagedCutoff 4) (-x) := funext fun x => (hdf1 x).deriv
    rw [hfn]
    have hd := (hcd_a1.differentiable (by norm_num)).differentiableAt.hasDerivAt (x := -v)
    simpa [Function.comp_def] using (hd.comp v (hasDerivAt_neg v)).fun_neg
  have hdg2 (v : ℝ) : HasDerivAt (deriv g) (deriv (deriv (KernelIntegrals.averagedCutoff 4)) (v - W)) v := by
    have hfn : deriv g = fun x => deriv (KernelIntegrals.averagedCutoff 4) (x - W) := funext fun x => (hdg1 x).deriv
    rw [hfn]
    have hd := (hcd_a1.differentiable (by norm_num)).differentiableAt.hasDerivAt (x := v - W)
    simpa [Function.comp_def] using hd.comp v ((hasDerivAt_id v).sub_const W)
  have hfg_eq : logCut W = fun v => f v * g v := rfl
  have hd1 (v : ℝ) : deriv (logCut W) v = deriv f v * g v + f v * deriv g v := by
    have h1 := ((hdf1 v).mul (hdg1 v)).deriv
    rw [← (hdf1 v).deriv, ← (hdg1 v).deriv] at h1
    exact h1
  have hd2 (v : ℝ) : deriv (deriv (logCut W)) v =
      deriv (deriv f) v * g v + 2 * deriv f v * deriv g v + f v * deriv (deriv g) v := by
    have hfn : deriv (logCut W) = fun x => deriv f x * g x + f x * deriv g x := funext hd1
    rw [hfn]
    have h1 := (((hdf2 v).mul (hdg1 v)).add ((hdf1 v).mul (hdg2 v))).deriv
    rw [← (hdf1 v).deriv, ← (hdg1 v).deriv, ← (hdf2 v).deriv, ← (hdg2 v).deriv] at h1
    change deriv (deriv f * g + f * deriv g) v = _
    rw [h1]; ring
  refine ⟨fun v => ?_, fun v => ?_, fun v => ?_⟩
  · have hb := logCut_bounds W v; exact abs_le.mpr ⟨by linarith only [hb.1], hb.2⟩
  · rw [hd1 v]
    have h1 : |deriv f v| ≤ 40 := by rw [(hdf1 v).deriv, abs_neg]; exact ha1 (-v)
    have h2 : |deriv g v| ≤ 40 := by rw [(hdg1 v).deriv]; exact ha1 (v - W)
    calc |deriv f v * g v + f v * deriv g v|
        ≤ |deriv f v * g v| + |f v * deriv g v| := abs_add_le _ _
      _ = |deriv f v| * |g v| + |f v| * |deriv g v| := by rw [abs_mul, abs_mul]
      _ ≤ 40 * 1 + 1 * 40 := add_le_add (mul_le_mul h1 (ha0 _) (abs_nonneg _) (by norm_num))
          (mul_le_mul (ha0 _) h2 (abs_nonneg _) zero_le_one)
      _ = 80 := by norm_num
  · rw [hd2 v]
    have hf1 : |deriv f v| ≤ 40 := by rw [(hdf1 v).deriv, abs_neg]; exact ha1 (-v)
    have hg1 : |deriv g v| ≤ 40 := by rw [(hdg1 v).deriv]; exact ha1 (v - W)
    have hf2 : |deriv (deriv f) v| ≤ 1600 := by rw [(hdf2 v).deriv]; exact ha2 (-v)
    have hg2 : |deriv (deriv g) v| ≤ 1600 := by rw [(hdg2 v).deriv]; exact ha2 (v - W)
    calc |deriv (deriv f) v * g v + 2 * deriv f v * deriv g v + f v * deriv (deriv g) v|
        ≤ |deriv (deriv f) v * g v| + |2 * deriv f v * deriv g v| + |f v * deriv (deriv g) v| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ = |deriv (deriv f) v| * |g v| + 2 * |deriv f v| * |deriv g v| + |f v| * |deriv (deriv g) v| := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
      _ ≤ 1600 * 1 + 2 * 40 * 40 + 1 * 1600 := add_le_add (add_le_add (mul_le_mul hf2 (ha0 _) (abs_nonneg _) (by norm_num))

            (mul_le_mul (mul_le_mul_of_nonneg_left hf1 zero_le_two) hg1 (abs_nonneg _) (by norm_num)))
            (mul_le_mul (ha0 _) hg2 (abs_nonneg _) zero_le_one)
      _ = 6400 := by norm_num

def logShiftKern (r Δ Q W v : ℝ) : ℂ :=
  (logCut W v : ℂ) * TripleDivisor.shiftBumpHat r Δ (Real.exp v / (4 * Q))

set_option maxHeartbeats 2100000 in
private lemma fourierMajorant_integrable_eq_four :
    Integrable SwitchSqrt.fourierMajorant ∧ (∫ ξ : ℝ, SwitchSqrt.fourierMajorant ξ) = 4 := by
  let g1 (ξ : ℝ) : ℝ := Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ => (1 : ℝ)) ξ
  let g2 (ξ : ℝ) : ℝ := Set.indicator (Set.Ioi (1 : ℝ)) (fun x => x ^ (-2 : ℝ)) ξ
  let g3 (ξ : ℝ) : ℝ := Set.indicator (Set.Iio (-1 : ℝ)) (fun x => (-x) ^ (-2 : ℝ)) ξ
  have h1 : Integrable g1 :=
    IntegrableOn.integrable_indicator (integrableOn_const (by simp : volume (Set.Icc (-1 : ℝ) 1) ≠ ⊤))
      measurableSet_Icc
  have h2 : Integrable g2 :=
    (integrableOn_Ioi_rpow_of_lt (a := -2) (c := 1) (by norm_num) (by norm_num)).integrable_indicator
      measurableSet_Ioi
  have h3 : Integrable g3 := by
    refine h2.comp_neg.congr (Filter.Eventually.of_forall fun x => ?_)
    have hiff : (1 < -x) ↔ (x < -1) := by constructor <;> intro h <;> linarith
    simp [g2, g3, Set.indicator, Set.mem_Iio, Set.mem_Ioi, hiff]
  have heq : ∀ ξ : ℝ, SwitchSqrt.fourierMajorant ξ = g1 ξ + g2 ξ + g3 ξ := by
    intro ξ; dsimp only [SwitchSqrt.fourierMajorant, g1, g2, g3]
    by_cases h1le : |ξ| ≤ 1
    · have hmem : ξ ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp h1le
      have hno1 : ξ ∉ Set.Ioi (1 : ℝ) := by simp [Set.mem_Ioi]; linarith only [hmem.2]
      have hno2 : ξ ∉ Set.Iio (-1 : ℝ) := by simp [Set.mem_Iio]; linarith only [hmem.1]
      simp [h1le, hmem, hno1, hno2]
    · have hgt : 1 < |ξ| := lt_of_not_ge h1le
      have hno0 : ξ ∉ Set.Icc (-1 : ℝ) 1 := fun hm => h1le (abs_le.mpr hm)
      rcases lt_or_gt_of_ne (show ξ ≠ 0 by intro hz; rw [hz, abs_zero] at hgt; linarith only [hgt]) with hneg | hpos
      · have hm2 : ξ ∈ Set.Iio (-1 : ℝ) := by rw [abs_of_neg hneg] at hgt; simp [Set.mem_Iio]; linarith only [hgt]
        have hno1 : ξ ∉ Set.Ioi (1 : ℝ) := by simp [Set.mem_Ioi]; linarith only [hneg]
        simp only [h1le, ↓reduceIte, Set.indicator_of_notMem hno0, Set.indicator_of_notMem hno1,
          Set.indicator_of_mem hm2, zero_add]
        rw [Real.rpow_neg (by linarith only [hneg]), Real.rpow_two, neg_sq, one_div]
      · have hm1 : ξ ∈ Set.Ioi (1 : ℝ) := by rw [abs_of_pos hpos] at hgt; exact hgt
        have hno2 : ξ ∉ Set.Iio (-1 : ℝ) := by simp [Set.mem_Iio]; linarith only [hpos]
        simp only [h1le, ↓reduceIte, Set.indicator_of_notMem hno0, Set.indicator_of_mem hm1,
          Set.indicator_of_notMem hno2, zero_add, add_zero]
        rw [Real.rpow_neg hpos.le, Real.rpow_two, one_div]
  refine ⟨((h1.add h2).add h3).congr (Filter.Eventually.of_forall fun ξ => (heq ξ).symm), ?_⟩
  have hIeq : (∫ ξ : ℝ, SwitchSqrt.fourierMajorant ξ) =
      (∫ ξ : ℝ, g1 ξ) + (∫ ξ : ℝ, g2 ξ) + (∫ ξ : ℝ, g3 ξ) := by
    have h12 : Integrable (fun ξ : ℝ => g1 ξ + g2 ξ) := h1.add h2
    rw [← integral_add h1 h2, ← integral_add h12 h3]
    exact integral_congr_ae (Filter.Eventually.of_forall heq)
  have hI1 : (∫ ξ : ℝ, g1 ξ) = 2 := by
    dsimp only [g1]
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, Measure.real_def,
      Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hI2 : (∫ ξ : ℝ, g2 ξ) = 1 := by
    dsimp only [g2]
    rw [integral_indicator measurableSet_Ioi,
      integral_Ioi_rpow_of_lt (a := (-2 : ℝ)) (c := (1 : ℝ)) (by norm_num) (by norm_num),
      Real.one_rpow]
    norm_num
  have hI3 : (∫ ξ : ℝ, g3 ξ) = 1 := by
    have hneg := Measure.integral_comp_mul_left g2 (-1 : ℝ)
    simp only [inv_neg, inv_one, abs_neg, abs_one, one_smul, neg_mul, one_mul] at hneg
    have hcongr : (∫ ξ : ℝ, g3 ξ) = ∫ ξ : ℝ, g2 (-ξ) :=
      integral_congr_ae (Filter.Eventually.of_forall fun x => by
        have hiff : (1 < -x) ↔ (x < -1) := by constructor <;> intro h <;> linarith
        simp [g2, g3, Set.indicator, Set.mem_Iio, Set.mem_Ioi, hiff])
    rw [hcongr, hneg, hI2]
  linarith only [hIeq, hI1, hI2, hI3]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private lemma logShiftKern_C2_and_bounds {M r Δ Q : ℝ} {J : ℕ} (hM : 0 < M) (hQ : 1 ≤ Q) (hJ : 1 ≤ J)
    (hcd_sh : ContDiff ℝ 2 (TripleDivisor.shiftBumpHat r Δ))
    (hsh0 : ∀ ξ : ℝ, ‖TripleDivisor.shiftBumpHat r Δ ξ‖ ≤ M)
    (hsh1 : ∀ ξ : ℝ, ‖deriv (TripleDivisor.shiftBumpHat r Δ) ξ‖ ≤ M * (|r| + Δ))
    (hsh2 : ∀ ξ : ℝ, ‖deriv (deriv (TripleDivisor.shiftBumpHat r Δ)) ξ‖ ≤ M * (|r| + Δ) ^ 2) :
    let W : ℝ := Real.log (4 * (J : ℝ)) + 1
    let F : ℝ → ℂ := logShiftKern r Δ Q W
    let S_r : ℝ := (|r| + Δ) * ((J : ℝ) / Q)
    ContDiff ℝ 2 F ∧
    (∀ v : ℝ, v ∉ Set.Icc (-1 : ℝ) (W + 1) → F v = 0) ∧
    (∀ v : ℝ, ‖F v‖ ≤ M) ∧
    (∀ v : ℝ, v ≤ W + 1 → ‖deriv (deriv F) v‖ ≤ 100000 * M * (1 + S_r) ^ 2) := by
  intro W F S_r
  have hQpos : 0 < Q := by linarith only [hQ]
  have hJpos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
  have hSr_nn : 0 ≤ S_r := by
    dsimp only [S_r]
    have hΔ0 : 0 ≤ |r| + Δ := by
      have h0 := hsh1 0
      have hnn : 0 ≤ ‖deriv (TripleDivisor.shiftBumpHat r Δ) 0‖ := norm_nonneg _
      nlinarith only [h0, hnn, hM]
    exact mul_nonneg hΔ0 (div_nonneg hJpos.le hQpos.le)
  obtain ⟨hc0, hc1, hc2⟩ := logCut_deriv_bounds W
  let cutC (v : ℝ) : ℂ := (logCut W v : ℂ)
  let shE (v : ℝ) : ℂ := TripleDivisor.shiftBumpHat r Δ (Real.exp v / (4 * Q))
  have hcd_cutC : ContDiff ℝ 2 cutC :=
    Complex.ofRealCLM.contDiff.comp ((logCut_contDiff W).of_le (by simp))
  have hcd_exp : ContDiff ℝ 2 (fun v : ℝ => Real.exp v / (4 * Q)) :=
    Real.contDiff_exp.div_const (4 * Q)
  have hcd_shE : ContDiff ℝ 2 shE := hcd_sh.comp hcd_exp
  have hcd_F : ContDiff ℝ 2 F := hcd_cutC.mul hcd_shE
  have hF_supp : ∀ v : ℝ, v ∉ Set.Icc (-1 : ℝ) (W + 1) → F v = 0 := by
    intro v hv
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hv
    dsimp only [F, logShiftKern]
    rcases hv with hlt | hgt
    · rw [logCut_eq_zero_left hlt.le, Complex.ofReal_zero, zero_mul]
    · rw [logCut_eq_zero_right hgt.le, Complex.ofReal_zero, zero_mul]
  have hcutC_d1 (v : ℝ) : HasDerivAt cutC ((deriv (logCut W) v : ℝ) : ℂ) v :=
    (((logCut_contDiff W).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).differentiable
      (by norm_num)).differentiableAt.hasDerivAt.ofReal_comp
  have hcutC_d2 (v : ℝ) : HasDerivAt (deriv cutC) ((deriv (deriv (logCut W)) v : ℝ) : ℂ) v := by
    have hfn : deriv cutC = fun x => ((deriv (logCut W) x : ℝ) : ℂ) := funext fun x => (hcutC_d1 x).deriv
    rw [hfn]
    have hcd1 : ContDiff ℝ 1 (deriv (logCut W)) :=
      (contDiff_succ_iff_deriv.mp ((logCut_contDiff W).of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞))).2.2
    exact (hcd1.differentiable (by norm_num)).differentiableAt.hasDerivAt.ofReal_comp
  have hshE_d1 (v : ℝ) : HasDerivAt shE (((Real.exp v / (4 * Q) : ℝ) : ℂ) *
      deriv (TripleDivisor.shiftBumpHat r Δ) (Real.exp v / (4 * Q))) v := by
    have hd1 := (hcd_sh.differentiable (by norm_num)).differentiableAt.hasDerivAt (x := Real.exp v / (4 * Q))
    have hd2 : HasDerivAt (fun x : ℝ => Real.exp x / (4 * Q)) (Real.exp v / (4 * Q)) v :=
      (Real.hasDerivAt_exp v).div_const (4 * Q)
    simpa [shE, Function.comp_def, Complex.real_smul] using hd1.scomp v hd2
  have hcd_sh1 : ContDiff ℝ 1 (deriv (TripleDivisor.shiftBumpHat r Δ)) :=
    (contDiff_succ_iff_deriv.mp hcd_sh).2.2
  have hshE_d2 (v : ℝ) : HasDerivAt (deriv shE)
      ((((Real.exp v / (4 * Q) : ℝ) : ℂ) * deriv (TripleDivisor.shiftBumpHat r Δ) (Real.exp v / (4 * Q))) +
       (((Real.exp v / (4 * Q) : ℝ) : ℂ) ^ 2 *
          deriv (deriv (TripleDivisor.shiftBumpHat r Δ)) (Real.exp v / (4 * Q)))) v := by
    have hfn : deriv shE = fun x => (((Real.exp x / (4 * Q) : ℝ) : ℂ) *
        deriv (TripleDivisor.shiftBumpHat r Δ) (Real.exp x / (4 * Q))) := funext fun x => (hshE_d1 x).deriv
    rw [hfn]
    have hde : HasDerivAt (fun x : ℝ => ((Real.exp x / (4 * Q) : ℝ) : ℂ))
        ((Real.exp v / (4 * Q) : ℝ) : ℂ) v := ((Real.hasDerivAt_exp v).div_const (4 * Q)).ofReal_comp
    have hds : HasDerivAt (fun x : ℝ => deriv (TripleDivisor.shiftBumpHat r Δ) (Real.exp x / (4 * Q)))
        (((Real.exp v / (4 * Q) : ℝ) : ℂ) *
          deriv (deriv (TripleDivisor.shiftBumpHat r Δ)) (Real.exp v / (4 * Q))) v := by
      have hd1 := (hcd_sh1.differentiable (by norm_num)).differentiableAt.hasDerivAt (x := Real.exp v / (4 * Q))
      have hd2 : HasDerivAt (fun x : ℝ => Real.exp x / (4 * Q)) (Real.exp v / (4 * Q)) v :=
        (Real.hasDerivAt_exp v).div_const (4 * Q)
      simpa [Function.comp_def, Complex.real_smul] using hd1.scomp v hd2
    have hm := hde.mul hds
    refine hm.congr_deriv ?_; ring
  have hexp_ub (v : ℝ) (hv : v ≤ W + 1) : Real.exp v / (4 * Q) ≤ 8 * ((J : ℝ) / Q) := by
    have he2 : Real.exp 2 ≤ 8 := by
      have h1 : Real.exp 1 ≤ 2.8 := by linarith only [Real.exp_one_lt_d9]
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [h2]; nlinarith only [h1, Real.exp_pos 1]
    have h1 : Real.exp v ≤ Real.exp (W + 1) := Real.exp_le_exp.mpr hv
    have h2 : Real.exp (W + 1) = Real.exp 2 * (4 * (J : ℝ)) := by
      dsimp only [W]
      rw [show Real.log (4 * (J : ℝ)) + 1 + 1 = 2 + Real.log (4 * (J : ℝ)) by ring,
        Real.exp_add, Real.exp_log (by positivity)]
    calc Real.exp v / (4 * Q) ≤ (Real.exp 2 * (4 * (J : ℝ))) / (4 * Q) :=
          div_le_div_of_nonneg_right (h1.trans_eq h2) (by positivity)
      _ = Real.exp 2 * ((J : ℝ) / Q) := by ring
      _ ≤ 8 * ((J : ℝ) / Q) := mul_le_mul_of_nonneg_right he2 (by positivity)
  have hF0_bd (v : ℝ) : ‖F v‖ ≤ M := by
    dsimp only [F, logShiftKern]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul (hc0 v) (hsh0 _) (norm_nonneg _) zero_le_one).trans_eq (one_mul M)
  have hF2_bd (v : ℝ) (hv : v ≤ W + 1) : ‖deriv (deriv F) v‖ ≤ 100000 * M * (1 + S_r) ^ 2 := by
    have hdF1 (x : ℝ) : deriv F x = deriv cutC x * shE x + cutC x * deriv shE x := by
      have h1 := ((hcutC_d1 x).mul (hshE_d1 x)).deriv
      rw [← (hcutC_d1 x).deriv, ← (hshE_d1 x).deriv] at h1
      exact h1
    have hdF2 : deriv (deriv F) v =
        deriv (deriv cutC) v * shE v + 2 * deriv cutC v * deriv shE v + cutC v * deriv (deriv shE) v := by
      have hfn : deriv F = fun x => deriv cutC x * shE x + cutC x * deriv shE x := funext hdF1
      rw [hfn]
      have h1 := (((hcutC_d2 v).mul (hshE_d1 v)).add ((hcutC_d1 v).mul (hshE_d2 v))).deriv
      rw [← (hshE_d2 v).deriv, ← (hcutC_d2 v).deriv, ← (hcutC_d1 v).deriv, ← (hshE_d1 v).deriv] at h1
      change deriv (deriv cutC * shE + cutC * deriv shE) v = _
      rw [h1]; ring
    have hEv := hexp_ub v hv
    have hE_nn : 0 ≤ Real.exp v / (4 * Q) := by positivity
    have hshE1 : ‖deriv shE v‖ ≤ 8 * M * S_r := by
      rw [(hshE_d1 v).deriv, norm_mul, Complex.norm_real, Real.norm_of_nonneg hE_nn]
      calc (Real.exp v / (4 * Q)) * ‖deriv (TripleDivisor.shiftBumpHat r Δ) (Real.exp v / (4 * Q))‖
          ≤ (8 * ((J : ℝ) / Q)) * (M * (|r| + Δ)) :=
            mul_le_mul hEv (hsh1 _) (norm_nonneg _) (by positivity)
        _ = 8 * M * S_r := by dsimp only [S_r]; ring
    have hshE2 : ‖deriv (deriv shE) v‖ ≤ 72 * M * (1 + S_r) ^ 2 := by
      rw [(hshE_d2 v).deriv]
      have ha : ‖(((Real.exp v / (4 * Q) : ℝ) : ℂ) * deriv (TripleDivisor.shiftBumpHat r Δ) (Real.exp v / (4 * Q)))‖ ≤
          8 * M * S_r := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hE_nn]
        calc _ ≤ (8 * ((J : ℝ) / Q)) * (M * (|r| + Δ)) := mul_le_mul hEv (hsh1 _) (norm_nonneg _) (by positivity)
          _ = 8 * M * S_r := by dsimp only [S_r]; ring
      have hb : ‖(((Real.exp v / (4 * Q) : ℝ) : ℂ) ^ 2 *
          deriv (deriv (TripleDivisor.shiftBumpHat r Δ)) (Real.exp v / (4 * Q)))‖ ≤ 64 * M * S_r ^ 2 := by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hE_nn]
        calc _ ≤ (8 * ((J : ℝ) / Q)) ^ 2 * (M * (|r| + Δ) ^ 2) :=
              mul_le_mul (pow_le_pow_left₀ hE_nn hEv 2) (hsh2 _) (norm_nonneg _) (by positivity)
          _ = 64 * M * S_r ^ 2 := by dsimp only [S_r]; ring
      have hSr_le : S_r ≤ (1 + S_r) ^ 2 := by nlinarith only [hSr_nn]
      have hSr2_le : S_r ^ 2 ≤ (1 + S_r) ^ 2 := by nlinarith only [hSr_nn]
      refine (norm_add_le _ _).trans ?_
      nlinarith only [ha, hb, hSr_le, hSr2_le, hM]
    have hnc0 : ‖cutC v‖ ≤ 1 := by dsimp only [cutC]; rw [Complex.norm_real, Real.norm_eq_abs]; exact hc0 v
    have hnc1 : ‖deriv cutC v‖ ≤ 80 := by rw [(hcutC_d1 v).deriv, Complex.norm_real, Real.norm_eq_abs]; exact hc1 v
    have hnc2 : ‖deriv (deriv cutC) v‖ ≤ 6400 := by
      rw [(hcutC_d2 v).deriv, Complex.norm_real, Real.norm_eq_abs]; exact hc2 v
    have h1_sq : (1 : ℝ) ≤ (1 + S_r) ^ 2 := by nlinarith only [hSr_nn]
    have hSr_sq : S_r ≤ (1 + S_r) ^ 2 := by nlinarith only [hSr_nn]
    rw [hdF2]
    have htri : ‖deriv (deriv cutC) v * shE v + 2 * deriv cutC v * deriv shE v + cutC v * deriv (deriv shE) v‖ ≤
        ‖deriv (deriv cutC) v * shE v‖ + ‖2 * deriv cutC v * deriv shE v‖ + ‖cutC v * deriv (deriv shE) v‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have ht1 : ‖deriv (deriv cutC) v * shE v‖ ≤ 6400 * M * (1 + S_r) ^ 2 := by
      rw [norm_mul]
      calc _ ≤ 6400 * M := mul_le_mul hnc2 (hsh0 _) (norm_nonneg _) (by norm_num)
        _ ≤ 6400 * M * (1 + S_r) ^ 2 := le_mul_of_one_le_right (by positivity) h1_sq
    have ht2 : ‖2 * deriv cutC v * deriv shE v‖ ≤ 1280 * M * (1 + S_r) ^ 2 := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat]
      calc 2 * ‖deriv cutC v‖ * ‖deriv shE v‖
          ≤ 2 * 80 * (8 * M * S_r) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hnc1 zero_le_two) hshE1 (norm_nonneg _) (by norm_num)
        _ = 1280 * M * S_r := by ring
        _ ≤ 1280 * M * (1 + S_r) ^ 2 := mul_le_mul_of_nonneg_left hSr_sq (by positivity)
    have ht3 : ‖cutC v * deriv (deriv shE) v‖ ≤ 72 * M * (1 + S_r) ^ 2 := by
      rw [norm_mul]
      exact (mul_le_mul hnc0 hshE2 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    nlinarith only [htri, ht1, ht2, ht3, hM, h1_sq]
  exact ⟨hcd_F, hF_supp, hF0_bd, hF2_bd⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem shiftBumpHat_log_fourier_sep :
    ∃ C_sep : ℝ, 0 < C_sep ∧
      ∀ (r Δ Q : ℝ) (J : ℕ), 0 < Δ → 1 ≤ Q → 1 ≤ J →
        let W : ℝ := Real.log (4 * (J : ℝ)) + 1
        let H (ξ : ℝ) : ℂ := 𝓕 (logShiftKern r Δ Q W) ξ
        Integrable H ∧
        (∫ ξ : ℝ, ‖H ξ‖) ≤ C_sep * (W + 2) * (1 + (|r| + Δ) * ((J : ℝ) / Q)) ^ 2 ∧
        ∀ (j q : ℕ), 1 ≤ j → j ≤ J → q ∈ TripleDispersion.dyadicIoc Q →
          TripleDivisor.shiftBumpHat r Δ ((j : ℝ) / (q : ℝ)) =
            ∫ ξ : ℝ, H ξ * SwitchSqrt.eC (ξ * Real.log (4 * Q * (j : ℝ))) *
              SwitchSqrt.eC (-(ξ * Real.log (q : ℝ))) := by
  obtain ⟨M, hM, hsh⟩ := TripleDivisor.shiftBumpHat_C2_bounds
  refine ⟨4 * (100000 * M), by positivity, ?_⟩
  intro r Δ Q J hΔ hQ hJ W H
  have hQpos : 0 < Q := by linarith only [hQ]
  have hJpos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
  have hJ1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
  have hW_ge1 : 1 ≤ W := by
    dsimp only [W]
    linarith only [Real.log_nonneg (show (1 : ℝ) ≤ 4 * (J : ℝ) by linarith only [hJ1])]
  obtain ⟨hcd_sh, hsh0, hsh1, hsh2⟩ := hsh r Δ hΔ
  let F : ℝ → ℂ := logShiftKern r Δ Q W
  set S_r : ℝ := (|r| + Δ) * ((J : ℝ) / Q)
  have hSr_nn : 0 ≤ S_r := by dsimp only [S_r]; positivity
  obtain ⟨hcd_F, hF_supp, hF0_bd, hF2_bd⟩ :=
    logShiftKern_C2_and_bounds hM hQ hJ hcd_sh hsh0 hsh1 hsh2
  have hF_cont : Continuous F := hcd_F.continuous
  have hF_cs : HasCompactSupport F :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun v hv => by
      by_contra hnot; exact hv (hF_supp v hnot)
  have hF_int : Integrable F := hF_cont.integrable_of_hasCompactSupport hF_cs

  have hFhat_int (ξ : ℝ) : H ξ = ∫ v in (-1 : ℝ)..(W + 1), SwitchSqrt.eC (-(v * ξ)) * F v := by
    dsimp only [H]
    rw [SwitchSqrt.fourier_real_eq_eC, intervalIntegral.integral_of_le (by linarith only [hW_ge1] : (-1 : ℝ) ≤ W + 1)]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc (-1 : ℝ) (W + 1))]
    intro x hx
    have hnot : x ∉ Set.Icc (-1 : ℝ) (W + 1) ∨ x = -1 := by
      simp only [Set.mem_Ioc, Set.mem_Icc] at hx ⊢
      by_cases hx1 : x = -1
      · right; exact hx1
      · left; intro ⟨h1, h2⟩; exact hx ⟨lt_of_le_of_ne h1 (Ne.symm hx1), h2⟩
    rcases hnot with hnot | rfl
    · change SwitchSqrt.eC (-(x * ξ)) * F x = 0; rw [show F x = 0 from hF_supp x hnot, mul_zero]
    · dsimp only [F, logShiftKern]; rw [logCut_eq_zero_left le_rfl, Complex.ofReal_zero, zero_mul, mul_zero]
  have hbd_small (ξ : ℝ) : ‖H ξ‖ ≤ (W + 2) * M := by
    rw [hFhat_int ξ]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1 : ℝ)) (b := W + 1)
      (C := M) (f := fun v => SwitchSqrt.eC (-(v * ξ)) * F v) fun v _ => by
        rw [norm_mul, SwitchSqrt.norm_eC, one_mul]; exact hF0_bd v
    have hlen : |(W + 1) - (-1 : ℝ)| = W + 2 := (abs_of_pos (by linarith only [hW_ge1])).trans (by ring)
    rw [hlen] at hle; linarith only [hle]
  have hbd_large (ξ : ℝ) (hξ : ξ ≠ 0) :
      ‖H ξ‖ ≤ (W + 2) * (100000 * M * (1 + S_r) ^ 2) / (4 * Real.pi ^ 2 * ξ ^ 2) := by
    rw [hFhat_int ξ]
    let c : ℂ := ((-2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I
    have hc_ne : c ≠ 0 := by
      dsimp only [c]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_pos.ne') hξ))
        Complex.I_ne_zero
    have hev_deriv (v : ℝ) : HasDerivAt (fun x : ℝ => (1 / c) * SwitchSqrt.eC (-(x * ξ)))
        (SwitchSqrt.eC (-(v * ξ))) v := by
      have hr : HasDerivAt (fun x : ℝ => 2 * Real.pi * (-(x * ξ))) (-2 * Real.pi * ξ) v := by
        have h1 : HasDerivAt (fun x : ℝ => -(x * ξ)) (-ξ) v := by
          simpa using ((hasDerivAt_id v).mul_const ξ).fun_neg
        exact (h1.const_mul (2 * Real.pi)).congr_deriv (by ring)
      have hexp := (hr.ofReal_comp.mul_const Complex.I).cexp.const_mul (1 / c)
      refine hexp.congr_deriv ?_; unfold SwitchSqrt.eC; field_simp [hc_ne]; dsimp only [c]; push_cast; ring
    have hF_l : F (-1) = 0 := by dsimp only [F, logShiftKern]; rw [logCut_eq_zero_left le_rfl, Complex.ofReal_zero, zero_mul]
    have hF_r : F (W + 1) = 0 := by dsimp only [F, logShiftKern]; rw [logCut_eq_zero_right le_rfl, Complex.ofReal_zero, zero_mul]

    have hF_cd1 : ContDiff ℝ 1 (deriv F) := hcd_F.deriv' (n := 1)
    have hdF_l : deriv F (-1) = 0 := by
      have h_eq : ∀ᶠ x in nhdsWithin (-1 : ℝ) (Set.Iio (-1 : ℝ)), deriv F x = 0 := by
        filter_upwards [self_mem_nhdsWithin] with x hx
        have hev : F =ᶠ[nhds x] (fun _ => (0 : ℂ)) := by
          filter_upwards [Iio_mem_nhds (Set.mem_Iio.mp hx)] with y hy
          dsimp only [F, logShiftKern]
          rw [logCut_eq_zero_left (Set.mem_Iio.mp hy).le, Complex.ofReal_zero, zero_mul]
        rw [hev.deriv_eq]; simp
      have hlim := (hF_cd1.continuous.continuousWithinAt (s := Set.Iio (-1 : ℝ)) (x := -1)).tendsto
      exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (h_eq.mono fun _ h => h.symm))
    have hdF_r : deriv F (W + 1) = 0 := by
      have h_eq : ∀ᶠ x in nhdsWithin (W + 1) (Set.Ioi (W + 1)), deriv F x = 0 := by
        filter_upwards [self_mem_nhdsWithin] with x hx
        have hev : F =ᶠ[nhds x] (fun _ => (0 : ℂ)) := by
          filter_upwards [Ioi_mem_nhds (Set.mem_Ioi.mp hx)] with y hy
          dsimp only [F, logShiftKern]
          rw [logCut_eq_zero_right (Set.mem_Ioi.mp hy).le, Complex.ofReal_zero, zero_mul]
        rw [hev.deriv_eq]; simp
      have hlim := (hF_cd1.continuous.continuousWithinAt (s := Set.Ioi (W + 1)) (x := W + 1)).tendsto
      exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (h_eq.mono fun _ h => h.symm))
    have hF_d1 : ∀ x ∈ Set.uIcc (-1 : ℝ) (W + 1), HasDerivAt F (deriv F x) x := fun x _ =>
      (hcd_F.differentiable (by norm_num)).differentiableAt.hasDerivAt
    have hF_d2 : ∀ x ∈ Set.uIcc (-1 : ℝ) (W + 1), HasDerivAt (deriv F) (deriv (deriv F) x) x := fun x _ =>
      (hF_cd1.differentiable (by norm_num)).differentiableAt.hasDerivAt
    have hd1_cont : Continuous (deriv F) := hF_cd1.continuous
    have hd2_cont : Continuous (deriv (deriv F)) := (hF_cd1.deriv' (n := 0)).continuous
    have heC_cont : Continuous (fun v : ℝ => SwitchSqrt.eC (-(v * ξ))) := by unfold SwitchSqrt.eC; fun_prop
    have hibp1 : (∫ v in (-1 : ℝ)..(W + 1), SwitchSqrt.eC (-(v * ξ)) * F v) =
        -(1 / c) * ∫ v in (-1 : ℝ)..(W + 1), SwitchSqrt.eC (-(v * ξ)) * deriv F v := by
      have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (u := F) (u' := deriv F) (v := fun x => (1 / c) * SwitchSqrt.eC (-(x * ξ)))
        (v' := fun x => SwitchSqrt.eC (-(x * ξ))) hF_d1 (fun x _ => hev_deriv x)
        (hd1_cont.intervalIntegrable _ _) (heC_cont.intervalIntegrable _ _)
      rw [hF_r, hF_l, zero_mul, zero_mul, sub_zero, zero_sub] at h1
      have hcomm : (∫ v in (-1 : ℝ)..(W + 1), SwitchSqrt.eC (-(v * ξ)) * F v) =
          ∫ v in (-1 : ℝ)..(W + 1), F v * SwitchSqrt.eC (-(v * ξ)) :=
        intervalIntegral.integral_congr fun _ _ => by ring
      rw [hcomm, h1]
      have hpull : (∫ v in (-1 : ℝ)..(W + 1), deriv F v * ((1 / c) * SwitchSqrt.eC (-(v * ξ)))) =
          (1 / c) * ∫ v in (-1 : ℝ)..(W + 1), SwitchSqrt.eC (-(v * ξ)) * deriv F v := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun _ _ => by ring
      rw [hpull]; ring
    have hibp2 : (∫ v in (-1 : ℝ)..(W + 1), SwitchSqrt.eC (-(v * ξ)) * deriv F v) =
        -(1 / c) * ∫ v in (-1 : ℝ)..(W + 1), SwitchSqrt.eC (-(v * ξ)) * deriv (deriv F) v := by
      have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (u := deriv F) (u' := deriv (deriv F)) (v := fun x => (1 / c) * SwitchSqrt.eC (-(x * ξ)))
        (v' := fun x => SwitchSqrt.eC (-(x * ξ))) hF_d2 (fun x _ => hev_deriv x)
        (hd2_cont.intervalIntegrable _ _) (heC_cont.intervalIntegrable _ _)
      rw [hdF_r, hdF_l, zero_mul, zero_mul, sub_zero, zero_sub] at h2
      have hcomm : (∫ v in (-1 : ℝ)..(W + 1), SwitchSqrt.eC (-(v * ξ)) * deriv F v) =
          ∫ v in (-1 : ℝ)..(W + 1), deriv F v * SwitchSqrt.eC (-(v * ξ)) :=
        intervalIntegral.integral_congr fun _ _ => by ring
      rw [hcomm, h2]
      have hpull : (∫ v in (-1 : ℝ)..(W + 1), deriv (deriv F) v * ((1 / c) * SwitchSqrt.eC (-(v * ξ)))) =
          (1 / c) * ∫ v in (-1 : ℝ)..(W + 1), SwitchSqrt.eC (-(v * ξ)) * deriv (deriv F) v := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun _ _ => by ring
      rw [hpull]; ring
    rw [hibp1, hibp2, norm_mul, norm_mul, norm_neg]
    have hcnorm : ‖(1 : ℂ) / c‖ = 1 / (2 * Real.pi * |ξ|) := by
      rw [one_div, norm_inv, one_div]; dsimp only [c]
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_mul, abs_neg, abs_of_pos zero_lt_two, abs_of_pos Real.pi_pos]
    rw [hcnorm]
    have hint_le : ‖∫ v in (-1 : ℝ)..(W + 1), SwitchSqrt.eC (-(v * ξ)) * deriv (deriv F) v‖ ≤
        (W + 2) * (100000 * M * (1 + S_r) ^ 2) := by
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1 : ℝ)) (b := W + 1)
        (C := 100000 * M * (1 + S_r) ^ 2) (f := fun v => SwitchSqrt.eC (-(v * ξ)) * deriv (deriv F) v)
        fun v hv => by
          rw [Set.uIoc_of_le (by linarith only [hW_ge1] : (-1 : ℝ) ≤ W + 1)] at hv
          rw [norm_mul, SwitchSqrt.norm_eC, one_mul]
          exact hF2_bd v hv.2
      have hlen : |(W + 1) - (-1 : ℝ)| = W + 2 := (abs_of_pos (by linarith only [hW_ge1])).trans (by ring)
      rw [hlen] at hle; linarith only [hle]
    calc (1 / (2 * Real.pi * |ξ|)) * ((1 / (2 * Real.pi * |ξ|)) *
            ‖∫ v in (-1 : ℝ)..(W + 1), SwitchSqrt.eC (-(v * ξ)) * deriv (deriv F) v‖)
        ≤ (1 / (2 * Real.pi * |ξ|)) * ((1 / (2 * Real.pi * |ξ|)) * ((W + 2) * (100000 * M * (1 + S_r) ^ 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint_le (by positivity)) (by positivity)
      _ = (W + 2) * (100000 * M * (1 + S_r) ^ 2) / (4 * Real.pi ^ 2 * ξ ^ 2) := by
          rw [← sq_abs ξ]; field_simp [Real.pi_pos.ne', (abs_pos.mpr hξ).ne']; ring

  set B_dom : ℝ := (W + 2) * (100000 * M * (1 + S_r) ^ 2)
  have hBdom_nn : 0 ≤ B_dom := by dsimp only [B_dom]; positivity
  have hpt_dom (ξ : ℝ) : ‖H ξ‖ ≤ B_dom * SwitchSqrt.fourierMajorant ξ := by
    unfold SwitchSqrt.fourierMajorant
    have h1_sq : (1 : ℝ) ≤ (1 + S_r) ^ 2 := by nlinarith only [hSr_nn]
    split_ifs with h1le
    · rw [mul_one]
      refine (hbd_small ξ).trans ?_
      dsimp only [B_dom]
      have hW2_nn : 0 ≤ W + 2 := by linarith only [hW_ge1]
      have hM1 : M ≤ 100000 * M * (1 + S_r) ^ 2 := by nlinarith only [hM, h1_sq]
      exact mul_le_mul_of_nonneg_left hM1 hW2_nn
    · have hne : ξ ≠ 0 := by intro hz; rw [hz, abs_zero] at h1le; linarith only [h1le]
      have hpi4 : (1 : ℝ) ≤ 4 * Real.pi ^ 2 := by nlinarith only [Real.pi_gt_three]
      refine (hbd_large ξ hne).trans ?_
      dsimp only [B_dom]
      calc B_dom / (4 * Real.pi ^ 2 * ξ ^ 2)
          = (B_dom / (4 * Real.pi ^ 2)) * (1 / ξ ^ 2) := by ring
        _ ≤ B_dom * (1 / ξ ^ 2) :=
            mul_le_mul_of_nonneg_right (div_le_self hBdom_nn hpi4) (by positivity)
  obtain ⟨hmaj_int, hmaj_eq⟩ := fourierMajorant_integrable_eq_four
  have hH_cont : Continuous H :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hF_int
  have hH_int : Integrable H :=
    (hmaj_int.const_mul B_dom).mono' hH_cont.aestronglyMeasurable (Filter.Eventually.of_forall hpt_dom)
  have hH_l1 : (∫ ξ : ℝ, ‖H ξ‖) ≤ 4 * (100000 * M) * (W + 2) * (1 + S_r) ^ 2 := by
    calc (∫ ξ : ℝ, ‖H ξ‖) ≤ ∫ ξ : ℝ, B_dom * SwitchSqrt.fourierMajorant ξ :=
          integral_mono hH_int.norm (hmaj_int.const_mul B_dom) hpt_dom
      _ = B_dom * ∫ ξ : ℝ, SwitchSqrt.fourierMajorant ξ := integral_const_mul B_dom _
      _ = 4 * (100000 * M) * (W + 2) * (1 + S_r) ^ 2 := by rw [hmaj_eq]; dsimp only [B_dom]; ring
  refine ⟨hH_int, hH_l1, ?_⟩
  intro j q hj1 hjJ hq
  have hq_lo : Q < (q : ℝ) := (Nat.floor_lt hQpos.le).mp (mem_Ioc.mp hq).1
  have hq_hi : (q : ℝ) ≤ 2 * Q := (Nat.cast_le.mpr (mem_Ioc.mp hq).2).trans (Nat.floor_le (by positivity))
  have hq_pos : (0 : ℝ) < (q : ℝ) := lt_trans hQpos hq_lo
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
  have harg_ge1 : (1 : ℝ) ≤ 4 * Q * (j : ℝ) / (q : ℝ) := by
    rw [one_le_div hq_pos]
    have hj1R : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    nlinarith only [hq_hi, hQ, hj1R]
  have harg_le : 4 * Q * (j : ℝ) / (q : ℝ) ≤ 4 * (J : ℝ) := by
    rw [div_le_iff₀ hq_pos]
    have hjJR : (j : ℝ) ≤ (J : ℝ) := by exact_mod_cast hjJ
    nlinarith only [hq_lo, hQpos, hjJR, hJpos]
  let v : ℝ := Real.log (4 * Q * (j : ℝ) / (q : ℝ))
  have hv0 : 0 ≤ v := Real.log_nonneg harg_ge1
  have hvW : v ≤ W := (Real.log_le_log (by positivity) harg_le).trans (by dsimp only [W]; linarith only)
  have hFv : F v = TripleDivisor.shiftBumpHat r Δ ((j : ℝ) / (q : ℝ)) := by
    dsimp only [F, logShiftKern, v]
    rw [logCut_eq_one hv0 hvW, Complex.ofReal_one, one_mul, Real.exp_log (by positivity)]
    congr 1; field_simp [hQpos.ne', hq_pos.ne']
  have hinv := congrFun (hF_cont.fourierInv_fourier_eq hF_int hH_int) v
  rw [← hFv, ← hinv, SwitchSqrt.fourierInv_real_eq_eC]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  have hv_sub : v = Real.log (4 * Q * (j : ℝ)) - Real.log (q : ℝ) :=
    Real.log_div (by positivity) hq_pos.ne'
  have hec : SwitchSqrt.eC (ξ * v) =
      SwitchSqrt.eC (ξ * Real.log (4 * Q * (j : ℝ))) * SwitchSqrt.eC (-(ξ * Real.log (q : ℝ))) := by
    rw [← SwitchSqrt.eC_add, hv_sub]; congr 1; ring
  dsimp only [H, F]; rw [hec]; ring

end
end MaynardReduction.TripleSmooth
