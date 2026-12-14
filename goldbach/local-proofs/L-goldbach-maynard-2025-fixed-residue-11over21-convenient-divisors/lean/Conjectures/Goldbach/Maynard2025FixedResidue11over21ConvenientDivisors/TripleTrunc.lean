import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleSift

/-
Goldbach 10ed3398bc0117481174ea2782e043bb1e15d31a by Meredith2328,
TripleSmoothPrepPart2.lean, Apache-2.0. Reduction from two
divisor-bounded rows and an arbitrary sharp rough interval to bounded rows
and a smooth progression. The old weak easy-regime duplicate is omitted.
-/
namespace MaynardReduction.TripleSmooth
open Finset Filter MaynardReduction.TripleDispersion
open scoped BigOperators Classical
noncomputable section
def smoothTruncSum (a : ℤ) (q d N' : ℕ) (K M A' B' Δ' : ℝ) (η β : ℕ → ℂ) : ℂ :=
  ∑ k ∈ dyadicIoc K, ∑ m ∈ dyadicIoc M,
    ∑ ℓ' ∈ Finset.Icc 1 N',
      η k * β m * TripleDivisor.trapBumpC A' B' Δ' (ℓ' : ℝ) * apWeightC a q (d * k * m * ℓ')

def truncSeq (T : ℝ) (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  if ‖f n‖ ≤ T then f n else 0

lemma norm_truncSeq_le {T : ℝ} (hT : 0 ≤ T) (f : ℕ → ℂ) (n : ℕ) :
    ‖truncSeq T f n‖ ≤ T := by
  unfold truncSeq; split_ifs with h <;> [exact h; simpa using hT]

lemma norm_truncSeq_le_self (T : ℝ) (f : ℕ → ℂ) (n : ℕ) :
    ‖truncSeq T f n‖ ≤ ‖f n‖ := by
  unfold truncSeq; split_ifs
  · exact le_rfl
  · rw [norm_zero]; exact norm_nonneg _

lemma norm_sub_truncSeq_le_self (T : ℝ) (f : ℕ → ℂ) (n : ℕ) :
    ‖f n - truncSeq T f n‖ ≤ ‖f n‖ := by
  unfold truncSeq; split_ifs <;> simp

set_option maxHeartbeats 1300000 in
lemma sum_norm_sub_truncSeq_le {b : ℕ} {T N : ℝ} (hT : 0 < T) (hN : 1 / 2 ≤ N)
    (f : ℕ → ℂ) (hf : ∀ n ∈ dyadicIoc N, ‖f n‖ ≤ (n.divisors.card : ℝ) ^ b) :
    (∑ n ∈ dyadicIoc N, ‖f n - truncSeq T f n‖) ≤
      (2 * N) * (Real.log (2 * N) + 1) ^ (2 ^ (2 * b)) / T := by
  have hNpos : 0 < N := by linarith only [hN]
  have h2N1 : 1 ≤ ⌊2 * N⌋₊ := Nat.le_floor (by rw [Nat.cast_one]; linarith only [hN])
  have hsub : dyadicIoc N ⊆ Finset.Icc 1 ⌊2 * N⌋₊ := fun n hn => by
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hn; exact mem_Icc.mpr ⟨by omega, hhi⟩
  have hterm (n : ℕ) (hn : n ∈ dyadicIoc N) :
      ‖f n - truncSeq T f n‖ ≤ ((n.divisors.card : ℝ) ^ (2 * b)) / T := by
    unfold truncSeq
    split_ifs with hle
    · rw [sub_self, norm_zero]; positivity
    · rw [sub_zero]
      have hgt : T < ‖f n‖ := lt_of_not_ge hle
      have hsq : ‖f n‖ * T ≤ ‖f n‖ ^ 2 := by nlinarith only [hgt, hT]
      have h1 : ‖f n‖ ≤ ‖f n‖ ^ 2 / T := (le_div_iff₀ hT).mpr hsq
      have h2 : ‖f n‖ ^ 2 ≤ (n.divisors.card : ℝ) ^ (2 * b) := by
        have := pow_le_pow_left₀ (norm_nonneg _) (hf n hn) 2
        rwa [← pow_mul, mul_comm b 2] at this
      exact h1.trans (div_le_div_of_nonneg_right h2 hT.le)
  have hlog_le : Real.log ((⌊2 * N⌋₊ : ℕ) : ℝ) + 1 ≤ Real.log (2 * N) + 1 := by
    linarith only [Real.log_le_log (by exact_mod_cast h2N1) (Nat.floor_le (by positivity : 0 ≤ 2 * N))]
  have hlog_nn : 0 ≤ Real.log ((⌊2 * N⌋₊ : ℕ) : ℝ) + 1 := by
    linarith only [Real.log_nonneg (by exact_mod_cast h2N1 : (1 : ℝ) ≤ ((⌊2 * N⌋₊ : ℕ) : ℝ))]
  calc (∑ n ∈ dyadicIoc N, ‖f n - truncSeq T f n‖)
      ≤ ∑ n ∈ dyadicIoc N, ((n.divisors.card : ℝ) ^ (2 * b)) / T := sum_le_sum hterm
    _ ≤ ∑ n ∈ Finset.Icc 1 ⌊2 * N⌋₊, ((n.divisors.card : ℝ) ^ (2 * b)) / T :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = (∑ n ∈ Finset.Icc 1 ⌊2 * N⌋₊, (n.divisors.card : ℝ) ^ (2 * b)) / T := (sum_div _ _ _).symm
    _ ≤ (((⌊2 * N⌋₊ : ℕ) : ℝ) * (Real.log ((⌊2 * N⌋₊ : ℕ) : ℝ) + 1) ^ (2 ^ (2 * b))) / T :=
        div_le_div_of_nonneg_right (sum_divisors_pow_le_log (2 * b) h2N1) hT.le
    _ ≤ ((2 * N) * (Real.log (2 * N) + 1) ^ (2 ^ (2 * b))) / T :=
        div_le_div_of_nonneg_right (mul_le_mul (Nat.floor_le (by positivity))
          (pow_le_pow_left₀ hlog_nn hlog_le _) (by positivity) (by positivity)) hT.le

set_option maxHeartbeats 700000 in
lemma sum_norm_div_pow_dyadic_le {b : ℕ} {N : ℝ} (hN : 1 / 2 ≤ N)
    (f : ℕ → ℂ) (hf : ∀ n ∈ dyadicIoc N, ‖f n‖ ≤ (n.divisors.card : ℝ) ^ b) :
    (∑ n ∈ dyadicIoc N, ‖f n‖) ≤ (2 * N) * (Real.log (2 * N) + 1) ^ (2 ^ b) := by
  have hNpos : 0 < N := by linarith only [hN]
  have h2N1 : 1 ≤ ⌊2 * N⌋₊ := Nat.le_floor (by rw [Nat.cast_one]; linarith only [hN])
  have hsub : dyadicIoc N ⊆ Finset.Icc 1 ⌊2 * N⌋₊ := fun n hn => by
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hn; exact mem_Icc.mpr ⟨by omega, hhi⟩
  have hlog_le : Real.log ((⌊2 * N⌋₊ : ℕ) : ℝ) + 1 ≤ Real.log (2 * N) + 1 := by
    linarith only [Real.log_le_log (by exact_mod_cast h2N1) (Nat.floor_le (by positivity : 0 ≤ 2 * N))]
  have hlog_nn : 0 ≤ Real.log ((⌊2 * N⌋₊ : ℕ) : ℝ) + 1 := by
    linarith only [Real.log_nonneg (by exact_mod_cast h2N1 : (1 : ℝ) ≤ ((⌊2 * N⌋₊ : ℕ) : ℝ))]
  calc (∑ n ∈ dyadicIoc N, ‖f n‖)
      ≤ ∑ n ∈ dyadicIoc N, (n.divisors.card : ℝ) ^ b := sum_le_sum hf
    _ ≤ ∑ n ∈ Finset.Icc 1 ⌊2 * N⌋₊, (n.divisors.card : ℝ) ^ b :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ ((⌊2 * N⌋₊ : ℕ) : ℝ) * (Real.log ((⌊2 * N⌋₊ : ℕ) : ℝ) + 1) ^ (2 ^ b) :=
        sum_divisors_pow_le_log b h2N1
    _ ≤ (2 * N) * (Real.log (2 * N) + 1) ^ (2 ^ b) :=
        mul_le_mul (Nat.floor_le (by positivity)) (pow_le_pow_left₀ hlog_nn hlog_le _)
          (by positivity) (by positivity)

set_option maxHeartbeats 2100000 in
private lemma brun_swap_smoothTruncSum (a : ℤ) (q N_L Y₀ : ℕ) (K M A_L B_L Δ_L : ℝ) (hΔ : 0 < Δ_L)
    (η β : ℕ → ℂ) (lamP : ℕ → ℝ)
    (hsupp : ∀ d, lamP d ≠ 0 → 1 ≤ d ∧ d ≤ Y₀) :
    (∑ k ∈ dyadicIoc K, ∑ m ∈ dyadicIoc M,
      ∑ ℓ ∈ Finset.Icc 1 N_L,
        η k * β m * (TripleDivisor.trapBumpC A_L B_L Δ_L (ℓ : ℝ) *
          ((∑ d ∈ ℓ.divisors, lamP d : ℝ) : ℂ)) * apWeightC a q (k * m * ℓ)) =
    ∑ d ∈ Finset.Icc 1 Y₀, (lamP d : ℂ) *
      smoothTruncSum a q d (N_L / d) K M (A_L / (d : ℝ)) (B_L / (d : ℝ)) (Δ_L / (d : ℝ)) η β := by
  have hinner (k m : ℕ) :
      (∑ ℓ ∈ Finset.Icc 1 N_L,
        η k * β m * (TripleDivisor.trapBumpC A_L B_L Δ_L (ℓ : ℝ) *
          ((∑ d ∈ ℓ.divisors, lamP d : ℝ) : ℂ)) * apWeightC a q (k * m * ℓ)) =
      ∑ d ∈ Finset.Icc 1 Y₀, (lamP d : ℂ) *
        ∑ ℓ' ∈ Finset.Icc 1 (N_L / d),
          η k * β m * TripleDivisor.trapBumpC (A_L / (d : ℝ)) (B_L / (d : ℝ)) (Δ_L / (d : ℝ)) (ℓ' : ℝ) *
            apWeightC a q (d * k * m * ℓ') := by
    have h1 :
        (∑ ℓ ∈ Finset.Icc 1 N_L,
          η k * β m * (TripleDivisor.trapBumpC A_L B_L Δ_L (ℓ : ℝ) *
            ((∑ d ∈ ℓ.divisors, lamP d : ℝ) : ℂ)) * apWeightC a q (k * m * ℓ)) =
        ∑ ℓ ∈ Finset.Icc 1 N_L, ∑ d ∈ Finset.Icc 1 Y₀,
          if d ∣ ℓ then (lamP d : ℂ) * (η k * β m * TripleDivisor.trapBumpC A_L B_L Δ_L (ℓ : ℝ) *
            apWeightC a q (k * m * ℓ)) else 0 := by
      refine sum_congr rfl fun ℓ hℓ => ?_
      have hℓ1 : 1 ≤ ℓ := (mem_Icc.mp hℓ).1
      have hdiv_eq : (∑ d ∈ ℓ.divisors, (lamP d : ℂ)) =
          ∑ d ∈ Finset.Icc 1 Y₀, if d ∣ ℓ then (lamP d : ℂ) else 0 := by
        rw [← sum_filter]
        symm
        refine sum_subset_zero_on_sdiff ?_ ?_ (fun _ _ => rfl)
        · exact fun d hd => by
            obtain ⟨_, hdvd⟩ := mem_filter.mp hd
            exact Nat.mem_divisors.mpr ⟨hdvd, by omega⟩
        · intro d hd
          obtain ⟨hd_div, hd_not⟩ := mem_sdiff.mp hd
          by_contra hne
          have hneR : lamP d ≠ 0 := fun h => hne (by simp [h])
          obtain ⟨hd1, hdY⟩ := hsupp d hneR
          exact hd_not (mem_filter.mpr ⟨mem_Icc.mpr ⟨hd1, hdY⟩, (Nat.mem_divisors.mp hd_div).1⟩)
      rw [Complex.ofReal_sum, hdiv_eq]
      rw [mul_sum, mul_sum, sum_mul]
      refine sum_congr rfl fun d _ => by split_ifs <;> ring
    rw [h1, sum_comm]
    refine sum_congr rfl fun d hd => ?_
    have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    rw [← sum_filter, mul_sum]
    refine Finset.sum_bij (fun ℓ _ => ℓ / d) ?_ ?_ ?_ ?_
    · intro ℓ hℓ
      obtain ⟨hI, hdvd⟩ := mem_filter.mp hℓ
      obtain ⟨hℓ1, hℓN⟩ := mem_Icc.mp hI
      have hqpos : 1 ≤ ℓ / d := Nat.pos_of_ne_zero fun hz => by
        have hmul := Nat.mul_div_cancel' hdvd; rw [hz, mul_zero] at hmul; omega
      exact mem_Icc.mpr ⟨hqpos, Nat.div_le_div_right hℓN⟩
    · intro ℓ₁ h₁ ℓ₂ h₂ heq
      rw [← Nat.mul_div_cancel' (mem_filter.mp h₁).2, ← Nat.mul_div_cancel' (mem_filter.mp h₂).2, heq]
    · intro ℓ' hℓ'
      obtain ⟨h1', hN'⟩ := mem_Icc.mp hℓ'
      have hdm : d * ℓ' ≤ N_L := (Nat.mul_le_mul_left d hN').trans (Nat.mul_div_le N_L d)
      have hdm1 : 1 ≤ d * ℓ' := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
      exact ⟨d * ℓ', mem_filter.mpr ⟨mem_Icc.mpr ⟨hdm1, hdm⟩, dvd_mul_right d ℓ'⟩,
        Nat.mul_div_cancel_left ℓ' (by omega)⟩
    · intro ℓ hℓ
      have hdvd := (mem_filter.mp hℓ).2
      have hmul : d * (ℓ / d) = ℓ := Nat.mul_div_cancel' hdvd
      have harg : (ℓ : ℝ) = (d : ℝ) * ((ℓ / d : ℕ) : ℝ) := by exact_mod_cast hmul.symm
      rw [harg, trapBumpC_scale hdpos hΔ]
      have hprod : k * m * ℓ = d * k * m * (ℓ / d) := by
        calc k * m * ℓ = k * m * (d * (ℓ / d)) := by rw [hmul]
          _ = d * k * m * (ℓ / d) := by ring
      rw [hprod]
  simp_rw [hinner]
  unfold smoothTruncSum
  rw [sum_congr rfl fun _ _ => sum_comm, sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [mul_sum]; refine sum_congr rfl fun k _ => ?_
  rw [mul_sum]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private lemma ap_l1_kill_helper (a : ℤ) {k_c E_log A_nat D_cut s X_ub : ℕ} {ε A c₂ C_big x Q : ℝ}
    (hε : 0 < ε) (_hA : 0 < A) (_hc₂ : 0 < c₂) (hXub1 : 1 ≤ X_ub) (hx1000 : 1000 ≤ x)
    (hQ : 1 ≤ Q) (hQ_ub : Q ≤ c₂ * x ^ (1 - 2 * ε))
    (hElog : 2 ^ (4 * k_c) + 2 ^ 8 + 10 ≤ E_log) (hs : s ≤ D_cut)
    (hCbig_ge1 : 1 ≤ C_big) (hCbig_tau : 60 * c₂ * (a.natAbs.divisors.card : ℝ) ^ k_c ≤ C_big)
    (hCbig_M : 14 * c₂ + (a.natAbs : ℝ) ≤ C_big)
    (hCbig_2pow : (2 : ℝ) ^ (2 ^ (4 * k_c) + 2 ^ 8) ≤ C_big)
    (hM_le : ((X_ub + a.natAbs : ℕ) : ℝ) ≤ (14 * c₂ + (a.natAbs : ℝ)) * x)
    (hlogM_le : Real.log ((X_ub + a.natAbs : ℕ) : ℝ) + 1 ≤ 2 * (Real.log x + 1))
    (hlog2Q_le : Real.log (2 * Q) + 1 ≤ 2 * (Real.log x + 1))
    (h200C : 200 * C_big ≤ Real.log x + 1)
    (hlogA : (Real.log x) ^ A ≤ (Real.log x + 1) ^ A_nat)
    (hxl2 : (Real.log x + 1) ^ (2 * D_cut + A_nat) ≤ x ^ (ε / 100))
    (hxc1 : C_big ≤ x ^ (ε / 200))
    (f : ℕ → ℂ) {C_f : ℝ} (hCf : 0 ≤ C_f) (hCf_ub : C_f ≤ 2 * (Real.log x + 1) ^ (2 * s))
    (hf_pt : ∀ n ∈ Finset.Icc 1 X_ub, ‖f n‖ ≤ C_f * (n.divisors.card : ℝ) ^ k_c)
    (hf_l1 : (∑ n ∈ Finset.Icc 1 X_ub, ‖f n‖) ≤
      C_big * x / (Real.log x + 1) ^ (2 * A_nat + 2 * E_log + 2 * s + 10)) :
    (∑ q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs),
      ‖∑ n ∈ Finset.Icc 1 X_ub, f n * apWeightC a q n‖) ≤
      x / (5 * (Real.log x) ^ A) := by
  have hxpos : 0 < x := by linarith only [hx1000]
  set L_x : ℝ := Real.log x + 1
  have hLx_ge10 : 10 ≤ L_x := by linarith only [h200C, hCbig_ge1]
  have hLx_pos : 0 < L_x := by linarith only [hLx_ge10]
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith only [hx1000])
  let E_1 : ℝ := C_big * x / L_x ^ (2 * A_nat + 2 * E_log + 2 * s + 10)
  have hE1_nn : 0 ≤ E_1 := by dsimp only [E_1]; positivity
  have hraw := sum_apWeightC_l1_err_1d_le k_c a hXub1 hQ f hCf hE1_nn hf_pt hf_l1
  have htarget : x / (5 * L_x ^ A_nat) ≤ x / (5 * (Real.log x) ^ A) :=
    div_le_div_of_nonneg_left hxpos.le (by positivity) (mul_le_mul_of_nonneg_left hlogA (by norm_num))

  have ht1 : C_f * ((a.natAbs.divisors.card : ℝ) ^ k_c) * (2 * Q) ≤ x / (15 * L_x ^ A_nat) := by
    have hCf2 : C_f ≤ 2 * L_x ^ (2 * D_cut) :=
      hCf_ub.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith only [hLx_ge10]) (by omega)) zero_le_two)
    rw [le_div_iff₀ (by positivity)]
    calc C_f * ((a.natAbs.divisors.card : ℝ) ^ k_c) * (2 * Q) * (15 * L_x ^ A_nat)
        ≤ (2 * L_x ^ (2 * D_cut)) * ((a.natAbs.divisors.card : ℝ) ^ k_c) *
            (2 * (c₂ * x ^ (1 - 2 * ε))) * (15 * L_x ^ A_nat) :=
          mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right hCf2 (by positivity))
            (mul_le_mul_of_nonneg_left hQ_ub zero_le_two) (by positivity) (by positivity)) (by positivity)
      _ = (60 * c₂ * (a.natAbs.divisors.card : ℝ) ^ k_c) * L_x ^ (2 * D_cut + A_nat) * x ^ (1 - 2 * ε) := by
          rw [pow_add]; ring
      _ ≤ C_big * x ^ (ε / 100) * x ^ (1 - 2 * ε) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hCbig_tau hxl2 (by positivity) (by linarith only [hCbig_ge1]))
            (Real.rpow_nonneg hxpos.le _)
      _ ≤ x ^ (ε / 200) * x ^ (ε / 100) * x ^ (1 - 2 * ε) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hxc1 (by positivity))
            (Real.rpow_nonneg hxpos.le _)
      _ = x ^ (1 - 397 * ε / 200) := by
          rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; congr 1; ring
      _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hx1000]) (by linarith only [hε])
      _ = x := Real.rpow_one x

  have ht2 :
      2 * Real.sqrt E_1 * Real.sqrt C_f * Real.sqrt ((X_ub + a.natAbs : ℕ) : ℝ) *
        (Real.log ((X_ub + a.natAbs : ℕ) : ℝ) + 1) ^ (2 ^ (4 * k_c) + 2 ^ 8) ≤
      x / (15 * L_x ^ A_nat) := by
    have hsqrt_E1 : Real.sqrt E_1 ≤ C_big * Real.sqrt x / L_x ^ (A_nat + E_log + s + 5) := by
      dsimp only [E_1]
      have hpow2 : (L_x ^ (A_nat + E_log + s + 5)) ^ 2 = L_x ^ (2 * A_nat + 2 * E_log + 2 * s + 10) := by
        rw [← pow_mul]; congr 1; ring
      rw [← hpow2, Real.sqrt_div (by positivity), Real.sqrt_mul (by linarith only [hCbig_ge1]),
        Real.sqrt_sq (by positivity)]
      have hsc : Real.sqrt C_big ≤ C_big :=
        (Real.sqrt_le_sqrt (by nlinarith only [hCbig_ge1] : C_big ≤ C_big ^ 2)).trans_eq
          (Real.sqrt_sq (by linarith only [hCbig_ge1]))
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsc (Real.sqrt_nonneg _)) (by positivity)
    have hsqrt_Cf : Real.sqrt C_f ≤ 2 * L_x ^ s := by
      have h1 : C_f ≤ (2 * L_x ^ s) ^ 2 := by
        have : (2 * L_x ^ s) ^ 2 = 4 * L_x ^ (2 * s) := by rw [mul_pow, ← pow_mul, mul_comm s 2]; norm_num
        rw [this]; nlinarith only [hCf_ub, show (0 : ℝ) ≤ L_x ^ (2 * s) by positivity]
      exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
    have hsqrt_M : Real.sqrt ((X_ub + a.natAbs : ℕ) : ℝ) ≤ C_big * Real.sqrt x := by
      have hM_sq : ((X_ub + a.natAbs : ℕ) : ℝ) ≤ (C_big * Real.sqrt x) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hxpos.le]
        have hC_sq : C_big ≤ C_big ^ 2 := by nlinarith only [hCbig_ge1]
        exact hM_le.trans (mul_le_mul_of_nonneg_right (hCbig_M.trans hC_sq) hxpos.le)
      exact (Real.sqrt_le_sqrt hM_sq).trans_eq (Real.sqrt_sq (by positivity))
    have hlog_p : (Real.log ((X_ub + a.natAbs : ℕ) : ℝ) + 1) ^ (2 ^ (4 * k_c) + 2 ^ 8) ≤
        C_big * L_x ^ E_log := by
      have h1 := pow_le_pow_left₀ (by linarith only [Real.log_nonneg (by exact_mod_cast (show 1 ≤ X_ub + a.natAbs by omega) :
        (1 : ℝ) ≤ ((X_ub + a.natAbs : ℕ) : ℝ))]) hlogM_le (2 ^ (4 * k_c) + 2 ^ 8)
      rw [mul_pow] at h1
      have h2 : L_x ^ (2 ^ (4 * k_c) + 2 ^ 8) ≤ L_x ^ E_log :=
        pow_le_pow_right₀ (by linarith only [hLx_ge10]) (by omega)
      exact h1.trans (mul_le_mul hCbig_2pow h2 (by positivity) (by linarith only [hCbig_ge1]))
    have h60C3 : 60 * C_big ^ 3 ≤ L_x ^ 5 := by
      have h1 : (200 * C_big) ^ 3 ≤ L_x ^ 3 := pow_le_pow_left₀ (by positivity) h200C 3
      have h2 : L_x ^ 3 ≤ L_x ^ 5 := pow_le_pow_right₀ (by linarith only [hLx_ge10]) (by omega)
      have h3 : 60 * C_big ^ 3 ≤ (200 * C_big) ^ 3 := by
        have : (0 : ℝ) ≤ C_big ^ 3 := by positivity
        nlinarith only [this]
      exact h3.trans (h1.trans h2)
    calc
      2 * Real.sqrt E_1 * Real.sqrt C_f * Real.sqrt ((X_ub + a.natAbs : ℕ) : ℝ) *
          (Real.log ((X_ub + a.natAbs : ℕ) : ℝ) + 1) ^ (2 ^ (4 * k_c) + 2 ^ 8)
        ≤ 2 * (C_big * Real.sqrt x / L_x ^ (A_nat + E_log + s + 5)) * (2 * L_x ^ s) *
            (C_big * Real.sqrt x) * (C_big * L_x ^ E_log) :=
          mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_E1 zero_le_two)
            hsqrt_Cf (Real.sqrt_nonneg _) (by positivity)) hsqrt_M (Real.sqrt_nonneg _) (by positivity))
            hlog_p (by positivity) (by positivity)
      _ = (4 * C_big ^ 3) * (Real.sqrt x * Real.sqrt x) / L_x ^ (A_nat + 5) := by
          have hpow : L_x ^ (A_nat + E_log + s + 5) = L_x ^ (A_nat + 5) * L_x ^ s * L_x ^ E_log := by
            rw [← pow_add, ← pow_add]; congr 1; omega
          rw [hpow]; field_simp [hLx_pos.ne']; ring
      _ = (4 * C_big ^ 3) * x / (L_x ^ A_nat * L_x ^ 5) := by
          rw [Real.mul_self_sqrt hxpos.le, pow_add]
      _ ≤ x / (15 * L_x ^ A_nat) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hnn : 0 ≤ x * L_x ^ A_nat := by positivity
          calc 4 * C_big ^ 3 * x * (15 * L_x ^ A_nat) = (60 * C_big ^ 3) * (x * L_x ^ A_nat) := by ring
            _ ≤ L_x ^ 5 * (x * L_x ^ A_nat) := mul_le_mul_of_nonneg_right h60C3 hnn
            _ = x * (L_x ^ A_nat * L_x ^ 5) := by ring

  have ht3 : 2 * (Real.log (2 * Q) + 1) ^ 2 * E_1 ≤ x / (15 * L_x ^ A_nat) := by
    have hq2 : (Real.log (2 * Q) + 1) ^ 2 ≤ (2 * L_x) ^ 2 :=
      pow_le_pow_left₀ (by linarith only [Real.log_nonneg (by linarith only [hQ] : (1 : ℝ) ≤ 2 * Q)]) hlog2Q_le 2
    have h120 : 120 * C_big ≤ L_x ^ (A_nat + 2 * E_log + 2 * s + 8) := by
      have h1 : 120 * C_big ≤ L_x := by linarith only [h200C, hCbig_ge1]
      exact h1.trans ((pow_one L_x).symm.le.trans (pow_le_pow_right₀ (by linarith only [hLx_ge10]) (by omega)))
    calc 2 * (Real.log (2 * Q) + 1) ^ 2 * E_1
        ≤ 2 * (2 * L_x) ^ 2 * E_1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq2 zero_le_two) hE1_nn
      _ = (8 * C_big * x) / (L_x ^ A_nat * L_x ^ (A_nat + 2 * E_log + 2 * s + 8)) := by
          dsimp only [E_1]
          have hpow : L_x ^ (2 * A_nat + 2 * E_log + 2 * s + 10) =
              L_x ^ 2 * (L_x ^ A_nat * L_x ^ (A_nat + 2 * E_log + 2 * s + 8)) := by
            rw [← pow_add, ← pow_add]; congr 1; omega
          rw [hpow]; field_simp [hLx_pos.ne']; ring
      _ ≤ x / (15 * L_x ^ A_nat) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hnn : 0 ≤ x * L_x ^ A_nat := by positivity
          calc 8 * C_big * x * (15 * L_x ^ A_nat) = (120 * C_big) * (x * L_x ^ A_nat) := by ring
            _ ≤ L_x ^ (A_nat + 2 * E_log + 2 * s + 8) * (x * L_x ^ A_nat) := mul_le_mul_of_nonneg_right h120 hnn
            _ = x * (L_x ^ A_nat * L_x ^ (A_nat + 2 * E_log + 2 * s + 8)) := by ring
  dsimp only at hraw
  have h3 : x / (15 * L_x ^ A_nat) + x / (15 * L_x ^ A_nat) + x / (15 * L_x ^ A_nat) =
      x / (5 * L_x ^ A_nat) := by ring
  exact (hraw.trans ((add_le_add (add_le_add ht1 ht2) ht3).trans_eq h3)).trans htarget

set_option maxHeartbeats 700000 in
private lemma stage1_conv_pt_b0 {b₀ k_c X_ub : ℕ} {K L M : ℝ} (hkc : 2 * b₀ + 2 ≤ k_c)
    (f1 f2 w : ℕ → ℂ)
    (hf1 : ∀ k ∈ dyadicIoc K, ‖f1 k‖ ≤ (k.divisors.card : ℝ) ^ b₀)
    (hf2 : ∀ m ∈ dyadicIoc M, ‖f2 m‖ ≤ (m.divisors.card : ℝ) ^ b₀)
    (hw : ∀ ℓ ∈ Finset.Icc 1 ⌊3 * L⌋₊, ‖w ℓ‖ ≤ 1)
    {n : ℕ} (hn : n ∈ Finset.Icc 1 X_ub) :
    ‖conv3 (dyadicIoc K) (dyadicIoc M) (Finset.Icc 1 ⌊3 * L⌋₊) f1 f2 w n‖ ≤
      1 * (n.divisors.card : ℝ) ^ k_c := by
  have h1 := norm_conv3_le (mem_Icc.mp hn).1 (dyadicIoc K) (dyadicIoc M) (Finset.Icc 1 ⌊3 * L⌋₊)
    f1 f2 w (B_K := 1) (B_M := 1) (B_L := 1) (k_K := b₀) (k_M := b₀) (k_L := 0)
    zero_le_one zero_le_one zero_le_one
    (fun k hk => by simpa only [one_mul] using hf1 k hk)
    (fun m hm => by simpa only [one_mul] using hf2 m hm)
    (fun ℓ hℓ => by simpa only [pow_zero, mul_one] using hw ℓ hℓ)
  have htau1 : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd n, by have := (mem_Icc.mp hn).1; omega⟩⟩)
  have hp : (n.divisors.card : ℝ) ^ (b₀ + b₀ + 0 + 2) ≤ (n.divisors.card : ℝ) ^ k_c :=
    pow_le_pow_right₀ htau1 (by omega)
  simpa only [one_mul] using h1.trans (by simpa only [one_mul] using hp)

set_option maxHeartbeats 700000 in
private lemma stage1_conv_pt_T {k_c X_ub : ℕ} {K L M T : ℝ} (hkc : 3 ≤ k_c) (hT : 0 ≤ T)
    (ηt βt w : ℕ → ℂ)
    (hηt : ∀ k ∈ dyadicIoc K, ‖ηt k‖ ≤ T)
    (hβt : ∀ m ∈ dyadicIoc M, ‖βt m‖ ≤ T)
    (hw : ∀ ℓ ∈ Finset.Icc 1 ⌊3 * L⌋₊, ‖w ℓ‖ ≤ 2 * (ℓ.divisors.card : ℝ) ^ 1)
    {n : ℕ} (hn : n ∈ Finset.Icc 1 X_ub) :
    ‖conv3 (dyadicIoc K) (dyadicIoc M) (Finset.Icc 1 ⌊3 * L⌋₊) ηt βt w n‖ ≤
      (2 * T ^ 2) * (n.divisors.card : ℝ) ^ k_c := by
  have h1 := norm_conv3_le (mem_Icc.mp hn).1 (dyadicIoc K) (dyadicIoc M) (Finset.Icc 1 ⌊3 * L⌋₊)
    ηt βt w (B_K := T) (B_M := T) (B_L := 2) (k_K := 0) (k_M := 0) (k_L := 1)
    hT hT zero_le_two
    (fun k hk => by simpa only [pow_zero, mul_one] using hηt k hk)
    (fun m hm => by simpa only [pow_zero, mul_one] using hβt m hm)
    hw
  have htau1 : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd n, by have := (mem_Icc.mp hn).1; omega⟩⟩)
  have hp : (n.divisors.card : ℝ) ^ (0 + 0 + 1 + 2) ≤ (n.divisors.card : ℝ) ^ k_c :=
    pow_le_pow_right₀ htau1 (by omega)
  have hcoeff : T * T * 2 = 2 * T ^ 2 := by ring
  rw [hcoeff] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left hp (by positivity))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private lemma stage1_trunc_step_le (strict : Bool) (a : ℤ) {b₀ k_c E_log A_nat D_cut X_ub L₁ L₂ : ℕ}
    {A c₂ C_big x Q K L M : ℝ}
    (hkc : 2 * b₀ + 2 ≤ k_c) (hD_eq : D_cut = 2 * A_nat + 2 * E_log + 2 ^ (2 * b₀) + 2 ^ b₀ + 20)
    (hxpos : 0 < x) (hLx_ge100 : 100 ≤ Real.log x + 1)
    (hKhalf : 1 / 2 ≤ K) (hL_ge100 : 100 ≤ L) (hMhalf : 1 / 2 ≤ M)
    (hc2_le : K * L * M ≤ c₂ * x)
    (hCbig_12 : 12 * c₂ * (2 : ℝ) ^ (2 ^ (2 * b₀) + 2 ^ b₀) ≤ C_big)
    (hlog2K_le : Real.log (2 * K) + 1 ≤ 2 * (Real.log x + 1))
    (hlog2M_le : Real.log (2 * M) + 1 ≤ 2 * (Real.log x + 1))
    (hL12_sub : Finset.Icc L₁ L₂ ⊆ Finset.Icc 1 ⌊3 * L⌋₊)
    (hprod_le_Xub : ∀ k ∈ dyadicIoc K, ∀ m ∈ dyadicIoc M, ∀ ℓ ∈ Finset.Icc 1 ⌊3 * L⌋₊,
      1 ≤ k * m * ℓ ∧ k * m * ℓ ≤ X_ub)
    (hkill0 : ∀ (f : ℕ → ℂ),
      (∀ n ∈ Finset.Icc 1 X_ub, ‖f n‖ ≤ 1 * (n.divisors.card : ℝ) ^ k_c) →
      (∑ n ∈ Finset.Icc 1 X_ub, ‖f n‖) ≤ C_big * x / (Real.log x + 1) ^ (2 * A_nat + 2 * E_log + 2 * 0 + 10) →
      (∑ q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs),
        ‖∑ n ∈ Finset.Icc 1 X_ub, f n * apWeightC a q n‖) ≤ x / (5 * (Real.log x) ^ A))
    (η β : ℕ → ℂ)
    (hη_b0 : ∀ k ∈ dyadicIoc K, ‖η k‖ ≤ (k.divisors.card : ℝ) ^ b₀)
    (hβ_b0 : ∀ m ∈ dyadicIoc M, ‖β m‖ ≤ (m.divisors.card : ℝ) ^ b₀) :
    let L_x : ℝ := Real.log x + 1
    let T : ℝ := L_x ^ D_cut
    let ηt : ℕ → ℂ := truncSeq T η
    let βt : ℕ → ℂ := truncSeq T β
    let w_rough (ℓ : ℕ) : ℂ := if ℓ ∈ Finset.Icc L₁ L₂ ∧ roughEdge strict (z0Param x) ℓ then 1 else 0
    (∑ q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs),
      ‖edgeDisc strict a q x K M L₁ L₂ η β‖) ≤
    (∑ q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs),
      ‖∑ k ∈ dyadicIoc K, ∑ m ∈ dyadicIoc M, ∑ ℓ ∈ Finset.Icc 1 ⌊3 * L⌋₊,
        ηt k * βt m * w_rough ℓ * apWeightC a q (k * m * ℓ)‖) +
    2 * (x / (5 * (Real.log x) ^ A)) := by
  intro L_x T ηt βt w_rough
  have hLx_pos : 0 < L_x := by dsimp only [L_x]; linarith only [hLx_ge100]
  have hKpos : 0 < K := by linarith only [hKhalf]
  have hLpos : 0 < L := by linarith only [hL_ge100]
  have hMpos : 0 < M := by linarith only [hMhalf]
  have hTpos : 0 < T := by dsimp only [T]; positivity
  let QF := (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs)
  have hdisc_eq (q : ℕ) :
      edgeDisc strict a q x K M L₁ L₂ η β =
      ∑ k ∈ dyadicIoc K, ∑ m ∈ dyadicIoc M, ∑ ℓ ∈ Finset.Icc 1 ⌊3 * L⌋₊,
        η k * β m * w_rough ℓ * apWeightC a q (k * m * ℓ) := by
    unfold edgeDisc
    refine sum_congr rfl fun k _ => sum_congr rfl fun m _ => ?_
    have hfilt : (Finset.Icc L₁ L₂).filter (roughEdge strict (z0Param x)) =
        (Finset.Icc 1 ⌊3 * L⌋₊).filter (fun ℓ => ℓ ∈ Finset.Icc L₁ L₂ ∧ roughEdge strict (z0Param x) ℓ) := by
      ext ℓ; simp only [mem_filter]; exact ⟨fun ⟨h1, h2⟩ => ⟨hL12_sub h1, h1, h2⟩, fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩⟩
    rw [hfilt, sum_filter]
    refine sum_congr rfl fun ℓ _ => by dsimp only [w_rough]; split_ifs <;> ring
  have hcard_L12 : (∑ ℓ ∈ Finset.Icc 1 ⌊3 * L⌋₊, ‖w_rough ℓ‖) ≤ 3 * L := by
    calc (∑ ℓ ∈ Finset.Icc 1 ⌊3 * L⌋₊, ‖w_rough ℓ‖)
        ≤ ∑ _ℓ ∈ Finset.Icc 1 ⌊3 * L⌋₊, (1 : ℝ) := sum_le_sum fun _ _ => by dsimp only [w_rough]; split_ifs <;> simp
      _ = ((⌊3 * L⌋₊ : ℕ) : ℝ) := by simp [Nat.card_Icc]
      _ ≤ 3 * L := Nat.floor_le (by linarith only [hL_ge100])
  have hpow_D : L_x ^ D_cut = L_x ^ (2 ^ (2 * b₀) + 2 ^ b₀) * L_x ^ (2 * A_nat + 2 * E_log + 20) := by
    rw [← pow_add]; congr 1; omega
  have hnum_12 : 12 * (K * L * M) * (2 : ℝ) ^ (2 ^ (2 * b₀) + 2 ^ b₀) ≤ C_big * x := by
    have h1 : 12 * (K * L * M) * (2 : ℝ) ^ (2 ^ (2 * b₀) + 2 ^ b₀) ≤
        (12 * c₂ * (2 : ℝ) ^ (2 ^ (2 * b₀) + 2 ^ b₀)) * x := by
      have : (0 : ℝ) ≤ 12 * (2 : ℝ) ^ (2 ^ (2 * b₀) + 2 ^ b₀) := by positivity
      nlinarith only [hc2_le, this]
    exact h1.trans (mul_le_mul_of_nonneg_right hCbig_12 hxpos.le)
  have hden_10 : L_x ^ (2 * A_nat + 2 * E_log + 2 * 0 + 10) ≤ L_x ^ (2 * A_nat + 2 * E_log + 20) :=
    pow_le_pow_right₀ (by dsimp only [L_x]; linarith only [hLx_ge100]) (by omega)
  have herr_η :
      (∑ q ∈ QF, ‖∑ k ∈ dyadicIoc K, ∑ m ∈ dyadicIoc M, ∑ ℓ ∈ Finset.Icc 1 ⌊3 * L⌋₊,
        (η k - ηt k) * β m * w_rough ℓ * apWeightC a q (k * m * ℓ)‖) ≤ x / (5 * (Real.log x) ^ A) := by
    let f := conv3 (dyadicIoc K) (dyadicIoc M) (Finset.Icc 1 ⌊3 * L⌋₊) (fun k => η k - ηt k) β w_rough
    simp_rw [sum_conv3_apWeightC a _ X_ub _ _ _ _ _ _ hprod_le_Xub]
    refine hkill0 f (fun n hn => stage1_conv_pt_b0 hkc _ _ _
        (fun k hk => (norm_sub_truncSeq_le_self T η k).trans (hη_b0 k hk)) hβ_b0
        (fun ℓ _ => by dsimp only [w_rough]; split_ifs <;> simp) hn) ?_
    have hl1 := sum_norm_conv3_le X_ub (dyadicIoc K) (dyadicIoc M) (Finset.Icc 1 ⌊3 * L⌋₊) (fun k => η k - ηt k) β w_rough
    have hs1 := sum_norm_sub_truncSeq_le hTpos (by linarith only [hKhalf]) η hη_b0
    have hs2 := sum_norm_div_pow_dyadic_le (by linarith only [hMhalf]) β hβ_b0
    have hL2K : (Real.log (2 * K) + 1) ^ (2 ^ (2 * b₀)) ≤ (2 * L_x) ^ (2 ^ (2 * b₀)) :=
      pow_le_pow_left₀ (by linarith only [Real.log_nonneg (by linarith only [hKhalf] : (1 : ℝ) ≤ 2 * K)]) hlog2K_le _
    have hL2M : (Real.log (2 * M) + 1) ^ (2 ^ b₀) ≤ (2 * L_x) ^ (2 ^ b₀) :=
      pow_le_pow_left₀ (by linarith only [Real.log_nonneg (by linarith only [hMhalf] : (1 : ℝ) ≤ 2 * M)]) hlog2M_le _
    calc (∑ n ∈ Finset.Icc 1 X_ub, ‖f n‖)
        ≤ ((2 * K) * (2 * L_x) ^ (2 ^ (2 * b₀)) / T) * ((2 * M) * (2 * L_x) ^ (2 ^ b₀)) * (3 * L) :=
          hl1.trans (mul_le_mul (mul_le_mul
            (hs1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL2K (by positivity)) hTpos.le))
            (hs2.trans (mul_le_mul_of_nonneg_left hL2M (by positivity)))
            (sum_nonneg fun _ _ => norm_nonneg _) (by positivity))
            hcard_L12 (sum_nonneg fun _ _ => norm_nonneg _) (by positivity))
      _ = (12 * (K * L * M) * (2 : ℝ) ^ (2 ^ (2 * b₀) + 2 ^ b₀)) / L_x ^ (2 * A_nat + 2 * E_log + 20) := by
          dsimp only [T]; rw [mul_pow, mul_pow, pow_add, hpow_D]; field_simp [hLx_pos.ne']; ring
      _ ≤ C_big * x / L_x ^ (2 * A_nat + 2 * E_log + 2 * 0 + 10) :=
          div_le_div₀ ((by positivity : 0 ≤ 12 * (K * L * M) * (2 : ℝ) ^ (2 ^ (2 * b₀) + 2 ^ b₀)).trans hnum_12)
            hnum_12 (by positivity) hden_10
  have herr_β :
      (∑ q ∈ QF, ‖∑ k ∈ dyadicIoc K, ∑ m ∈ dyadicIoc M, ∑ ℓ ∈ Finset.Icc 1 ⌊3 * L⌋₊,
        ηt k * (β m - βt m) * w_rough ℓ * apWeightC a q (k * m * ℓ)‖) ≤ x / (5 * (Real.log x) ^ A) := by
    let f := conv3 (dyadicIoc K) (dyadicIoc M) (Finset.Icc 1 ⌊3 * L⌋₊) ηt (fun m => β m - βt m) w_rough
    simp_rw [sum_conv3_apWeightC a _ X_ub _ _ _ _ _ _ hprod_le_Xub]
    refine hkill0 f (fun n hn => stage1_conv_pt_b0 hkc _ _ _
        (fun k hk => (norm_truncSeq_le_self T η k).trans (hη_b0 k hk))
        (fun m hm => (norm_sub_truncSeq_le_self T β m).trans (hβ_b0 m hm))
        (fun ℓ _ => by dsimp only [w_rough]; split_ifs <;> simp) hn) ?_
    have hl1 := sum_norm_conv3_le X_ub (dyadicIoc K) (dyadicIoc M) (Finset.Icc 1 ⌊3 * L⌋₊) ηt (fun m => β m - βt m) w_rough
    have hs1 := sum_norm_div_pow_dyadic_le (by linarith only [hKhalf]) ηt
      (fun k hk => (norm_truncSeq_le_self T η k).trans (hη_b0 k hk))
    have hs2 := sum_norm_sub_truncSeq_le hTpos (by linarith only [hMhalf]) β hβ_b0
    have hL2K : (Real.log (2 * K) + 1) ^ (2 ^ b₀) ≤ (2 * L_x) ^ (2 ^ b₀) :=
      pow_le_pow_left₀ (by linarith only [Real.log_nonneg (by linarith only [hKhalf] : (1 : ℝ) ≤ 2 * K)]) hlog2K_le _
    have hL2M : (Real.log (2 * M) + 1) ^ (2 ^ (2 * b₀)) ≤ (2 * L_x) ^ (2 ^ (2 * b₀)) :=
      pow_le_pow_left₀ (by linarith only [Real.log_nonneg (by linarith only [hMhalf] : (1 : ℝ) ≤ 2 * M)]) hlog2M_le _
    calc (∑ n ∈ Finset.Icc 1 X_ub, ‖f n‖)
        ≤ ((2 * K) * (2 * L_x) ^ (2 ^ b₀)) * ((2 * M) * (2 * L_x) ^ (2 ^ (2 * b₀)) / T) * (3 * L) :=
          hl1.trans (mul_le_mul (mul_le_mul
            (hs1.trans (mul_le_mul_of_nonneg_left hL2K (by positivity)))
            (hs2.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL2M (by positivity)) hTpos.le))
            (sum_nonneg fun _ _ => norm_nonneg _) (by positivity))
            hcard_L12 (sum_nonneg fun _ _ => norm_nonneg _) (by positivity))
      _ = (12 * (K * L * M) * (2 : ℝ) ^ (2 ^ (2 * b₀) + 2 ^ b₀)) / L_x ^ (2 * A_nat + 2 * E_log + 20) := by
          dsimp only [T]; rw [mul_pow, mul_pow, pow_add, hpow_D]; field_simp [hLx_pos.ne']; ring
      _ ≤ C_big * x / L_x ^ (2 * A_nat + 2 * E_log + 2 * 0 + 10) :=
          div_le_div₀ ((by positivity : 0 ≤ 12 * (K * L * M) * (2 : ℝ) ^ (2 ^ (2 * b₀) + 2 ^ b₀)).trans hnum_12)
            hnum_12 (by positivity) hden_10
  have hstep (q : ℕ) :
      ‖edgeDisc strict a q x K M L₁ L₂ η β‖ ≤
      ‖∑ k ∈ dyadicIoc K, ∑ m ∈ dyadicIoc M, ∑ ℓ ∈ Finset.Icc 1 ⌊3 * L⌋₊,
        (η k - ηt k) * β m * w_rough ℓ * apWeightC a q (k * m * ℓ)‖ +
      ‖∑ k ∈ dyadicIoc K, ∑ m ∈ dyadicIoc M, ∑ ℓ ∈ Finset.Icc 1 ⌊3 * L⌋₊,
        ηt k * (β m - βt m) * w_rough ℓ * apWeightC a q (k * m * ℓ)‖ +
      ‖∑ k ∈ dyadicIoc K, ∑ m ∈ dyadicIoc M, ∑ ℓ ∈ Finset.Icc 1 ⌊3 * L⌋₊,
        ηt k * βt m * w_rough ℓ * apWeightC a q (k * m * ℓ)‖ := by
    rw [hdisc_eq q]
    have hdecomp :
        (∑ k ∈ dyadicIoc K, ∑ m ∈ dyadicIoc M, ∑ ℓ ∈ Finset.Icc 1 ⌊3 * L⌋₊,
          η k * β m * w_rough ℓ * apWeightC a q (k * m * ℓ)) =
        (∑ k ∈ dyadicIoc K, ∑ m ∈ dyadicIoc M, ∑ ℓ ∈ Finset.Icc 1 ⌊3 * L⌋₊,
          (η k - ηt k) * β m * w_rough ℓ * apWeightC a q (k * m * ℓ)) +
        (∑ k ∈ dyadicIoc K, ∑ m ∈ dyadicIoc M, ∑ ℓ ∈ Finset.Icc 1 ⌊3 * L⌋₊,
          ηt k * (β m - βt m) * w_rough ℓ * apWeightC a q (k * m * ℓ)) +
        (∑ k ∈ dyadicIoc K, ∑ m ∈ dyadicIoc M, ∑ ℓ ∈ Finset.Icc 1 ⌊3 * L⌋₊,
          ηt k * βt m * w_rough ℓ * apWeightC a q (k * m * ℓ)) := by
      simp only [← sum_add_distrib]
      refine sum_congr rfl fun k _ => sum_congr rfl fun m _ => sum_congr rfl fun ℓ _ => by ring
    rw [hdecomp]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hsum :
      (∑ q ∈ QF, ‖edgeDisc strict a q x K M L₁ L₂ η β‖) ≤
      (∑ q ∈ QF, ‖∑ k ∈ dyadicIoc K, ∑ m ∈ dyadicIoc M, ∑ ℓ ∈ Finset.Icc 1 ⌊3 * L⌋₊,
        (η k - ηt k) * β m * w_rough ℓ * apWeightC a q (k * m * ℓ)‖) +
      (∑ q ∈ QF, ‖∑ k ∈ dyadicIoc K, ∑ m ∈ dyadicIoc M, ∑ ℓ ∈ Finset.Icc 1 ⌊3 * L⌋₊,
        ηt k * (β m - βt m) * w_rough ℓ * apWeightC a q (k * m * ℓ)‖) +
      (∑ q ∈ QF, ‖∑ k ∈ dyadicIoc K, ∑ m ∈ dyadicIoc M, ∑ ℓ ∈ Finset.Icc 1 ⌊3 * L⌋₊,
        ηt k * βt m * w_rough ℓ * apWeightC a q (k * m * ℓ)‖) :=
    (sum_le_sum fun q _ => hstep q).trans_eq (by simp only [sum_add_distrib])
  change (∑ q ∈ QF, _) ≤ (∑ q ∈ QF, _) + _
  linarith only [hsum, herr_η, herr_β]

set_option maxHeartbeats 1300000 in
private lemma stage1_smooth_err_le (a : ℤ) {k_c E_log A_nat D_cut C_sm X_ub : ℕ}
    {A c₂ C_big x Q K L M Δ_L : ℝ}
    (hkc : 3 ≤ k_c) (hCsm_eq : C_sm = 2 * A_nat + 2 * E_log + 4 * D_cut + 20)
    (hxpos : 0 < x) (hLx_ge100 : 100 ≤ Real.log x + 1)
    (hKpos : 0 < K) (hLpos : 0 < L) (hMpos : 0 < M)
    (hc2_le : K * L * M ≤ c₂ * x) (hCbig_56 : 56 * c₂ ≤ C_big)
    (hΔ_eq : Δ_L = L / (Real.log x + 1) ^ C_sm)
    (hprod_le_Xub : ∀ k ∈ dyadicIoc K, ∀ m ∈ dyadicIoc M, ∀ ℓ ∈ Finset.Icc 1 ⌊3 * L⌋₊,
      1 ≤ k * m * ℓ ∧ k * m * ℓ ≤ X_ub)
    (hkillD : ∀ (f : ℕ → ℂ),
      (∀ n ∈ Finset.Icc 1 X_ub, ‖f n‖ ≤ (2 * ((Real.log x + 1) ^ D_cut) ^ 2) * (n.divisors.card : ℝ) ^ k_c) →
      (∑ n ∈ Finset.Icc 1 X_ub, ‖f n‖) ≤ C_big * x / (Real.log x + 1) ^ (2 * A_nat + 2 * E_log + 2 * D_cut + 10) →
      (∑ q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs),
        ‖∑ n ∈ Finset.Icc 1 X_ub, f n * apWeightC a q n‖) ≤ x / (5 * (Real.log x) ^ A))
    (ηt βt : ℕ → ℂ)
    (hηt : ∀ k ∈ dyadicIoc K, ‖ηt k‖ ≤ (Real.log x + 1) ^ D_cut)
    (hβt : ∀ m ∈ dyadicIoc M, ‖βt m‖ ≤ (Real.log x + 1) ^ D_cut)
    (w_diff : ℕ → ℂ)
    (hw_pt : ∀ ℓ ∈ Finset.Icc 1 ⌊3 * L⌋₊, ‖w_diff ℓ‖ ≤ 2 * (ℓ.divisors.card : ℝ) ^ 1)
    (hw_l1 : (∑ ℓ ∈ Finset.Icc 1 ⌊3 * L⌋₊, ‖w_diff ℓ‖) ≤ 14 * Δ_L) :
    (∑ q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs),
      ‖∑ k ∈ dyadicIoc K, ∑ m ∈ dyadicIoc M, ∑ ℓ ∈ Finset.Icc 1 ⌊3 * L⌋₊,
        ηt k * βt m * w_diff ℓ * apWeightC a q (k * m * ℓ)‖) ≤
      x / (5 * (Real.log x) ^ A) := by
  set L_x : ℝ := Real.log x + 1
  have hLx_pos : 0 < L_x := by dsimp only [L_x]; linarith only [hLx_ge100]
  let T : ℝ := L_x ^ D_cut
  have hTnn : 0 ≤ T := by dsimp only [T]; positivity
  let f := conv3 (dyadicIoc K) (dyadicIoc M) (Finset.Icc 1 ⌊3 * L⌋₊) ηt βt w_diff
  simp_rw [sum_conv3_apWeightC a _ X_ub _ _ _ _ _ _ hprod_le_Xub]
  refine hkillD f (fun n hn => stage1_conv_pt_T hkc hTnn ηt βt w_diff hηt hβt hw_pt hn) ?_
  have hcard_K : (∑ k ∈ dyadicIoc K, ‖ηt k‖) ≤ 2 * K * T :=
    (sum_le_sum hηt).trans ((by rw [sum_const, nsmul_eq_mul] : _ = ((dyadicIoc K).card : ℝ) * T).le.trans
      (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (by unfold dyadicIoc; simp only [Nat.card_Ioc]; omega)).trans
        (Nat.floor_le (by positivity))) hTnn))
  have hcard_M : (∑ m ∈ dyadicIoc M, ‖βt m‖) ≤ 2 * M * T :=
    (sum_le_sum hβt).trans ((by rw [sum_const, nsmul_eq_mul] : _ = ((dyadicIoc M).card : ℝ) * T).le.trans
      (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (by unfold dyadicIoc; simp only [Nat.card_Ioc]; omega)).trans
        (Nat.floor_le (by positivity))) hTnn))
  have hl1 := sum_norm_conv3_le X_ub (dyadicIoc K) (dyadicIoc M) (Finset.Icc 1 ⌊3 * L⌋₊) ηt βt w_diff
  have h2D : L_x ^ D_cut * L_x ^ D_cut = L_x ^ (2 * D_cut) := by rw [← pow_add, two_mul]
  calc (∑ n ∈ Finset.Icc 1 X_ub, ‖f n‖)
      ≤ (2 * K * T) * (2 * M * T) * (14 * Δ_L) :=
        hl1.trans (mul_le_mul (mul_le_mul hcard_K hcard_M (sum_nonneg fun _ _ => norm_nonneg _) (by positivity))
          hw_l1 (sum_nonneg fun _ _ => norm_nonneg _) (by positivity))
    _ = (56 * (K * L * M)) * L_x ^ (2 * D_cut) / L_x ^ C_sm := by
        dsimp only [T]; rw [hΔ_eq, ← h2D]; ring
    _ = (56 * (K * L * M)) / L_x ^ (2 * A_nat + 2 * E_log + 2 * D_cut + 20) := by
        have hpow : L_x ^ C_sm = L_x ^ (2 * D_cut) * L_x ^ (2 * A_nat + 2 * E_log + 2 * D_cut + 20) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow]; field_simp [hLx_pos.ne']
    _ ≤ C_big * x / L_x ^ (2 * A_nat + 2 * E_log + 2 * D_cut + 10) := by
        have hnum : 56 * (K * L * M) ≤ C_big * x :=
          (by linarith only [hc2_le] : 56 * (K * L * M) ≤ (56 * c₂) * x).trans
            (mul_le_mul_of_nonneg_right hCbig_56 hxpos.le)
        exact div_le_div₀ ((by positivity : 0 ≤ 56 * (K * L * M)).trans hnum) hnum (by positivity)
          (pow_le_pow_right₀ (by linarith only [hLx_ge100]) (by omega))

set_option maxHeartbeats 2100000 in
private lemma stage1_boundary_l1_le (strict : Bool) {L₁ L₂ : ℕ} {x L A_L B_L Δ_L : ℝ}
    (hΔ_ge1 : 1 ≤ Δ_L) (hlong : (L₁ : ℝ) + 12 * Δ_L ≤ (L₂ : ℝ))
    (hA_eq : A_L = (L₁ : ℝ) + 5 * Δ_L) (hB_eq : B_L = (L₂ : ℝ) - 5 * Δ_L) :
    let w_rough (ℓ : ℕ) : ℂ := if ℓ ∈ Finset.Icc L₁ L₂ ∧ roughEdge strict (z0Param x) ℓ then 1 else 0
    let w_sm (ℓ : ℕ) : ℂ := if roughEdge strict (z0Param x) ℓ then TripleDivisor.trapBumpC A_L B_L Δ_L (ℓ : ℝ) else 0
    (∑ ℓ ∈ Finset.Icc 1 ⌊3 * L⌋₊, ‖w_rough ℓ - w_sm ℓ‖) ≤ 14 * Δ_L := by
  intro w_rough w_sm
  have hΔ_pos : 0 < Δ_L := by linarith only [hΔ_ge1]
  have hAB : A_L ≤ B_L := by linarith only [hA_eq, hB_eq, hlong, hΔ_pos]
  let S_bd := (Finset.Icc L₁ (Nat.ceil A_L)) ∪ (Finset.Icc ⌊B_L⌋₊ L₂)
  have hzero : ∀ ℓ ∈ Finset.Icc 1 ⌊3 * L⌋₊, ℓ ∉ S_bd → ‖w_rough ℓ - w_sm ℓ‖ = 0 := by
    intro ℓ _ hnot
    have hnot1 : ¬ (L₁ ≤ ℓ ∧ ℓ ≤ Nat.ceil A_L) := fun h => hnot (mem_union_left _ (mem_Icc.mpr h))
    have hnot2 : ¬ (⌊B_L⌋₊ ≤ ℓ ∧ ℓ ≤ L₂) := fun h => hnot (mem_union_right _ (mem_Icc.mpr h))
    dsimp only [w_rough, w_sm]
    by_cases hrg : roughEdge strict (z0Param x) ℓ
    · by_cases hlt : ℓ < L₁
      · have hle_z : (ℓ : ℝ) ≤ A_L - 3 * Δ_L := by
          have : (ℓ : ℝ) ≤ (L₁ : ℝ) := by exact_mod_cast hlt.le
          linarith only [this, hA_eq, hΔ_pos]
        have htb := TripleDivisor.trapBump_eq_zero_of_le hAB hΔ_pos hle_z
        have hnotI : ℓ ∉ Finset.Icc L₁ L₂ := by simp only [mem_Icc]; omega
        simp [hrg, hnotI, TripleDivisor.trapBumpC, htb]
      · by_cases hgt : L₂ < ℓ
        · have hge_z : B_L + 3 * Δ_L ≤ (ℓ : ℝ) := by
            have : (L₂ : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hgt.le
            linarith only [this, hB_eq, hΔ_pos]
          have htb := TripleDivisor.trapBump_eq_zero_of_ge hAB hΔ_pos hge_z
          have hnotI : ℓ ∉ Finset.Icc L₁ L₂ := by simp only [mem_Icc]; omega
          simp [hrg, hnotI, TripleDivisor.trapBumpC, htb]
        · have hmemI : ℓ ∈ Finset.Icc L₁ L₂ := mem_Icc.mpr ⟨by omega, by omega⟩
          have hA : A_L ≤ (ℓ : ℝ) := (Nat.le_ceil A_L).trans (by exact_mod_cast (show Nat.ceil A_L ≤ ℓ by omega))
          have hB : (ℓ : ℝ) ≤ B_L := by
            have hltB : ℓ < ⌊B_L⌋₊ := by omega
            have hBnn : 0 ≤ B_L := by linarith only [hB_eq, hlong, hΔ_pos, (Nat.cast_nonneg L₁ : (0 : ℝ) ≤ (L₁ : ℝ))]
            exact (Nat.cast_le.mpr hltB.le).trans (Nat.floor_le hBnn)
          have htb := TripleDivisor.trapBump_eq_one hΔ_pos hA hB
          simp [hrg, hmemI, TripleDivisor.trapBumpC, htb]
    · simp [hrg]
  have hsum_le : (∑ ℓ ∈ Finset.Icc 1 ⌊3 * L⌋₊, ‖w_rough ℓ - w_sm ℓ‖) ≤ (S_bd.card : ℝ) := by
    calc (∑ ℓ ∈ Finset.Icc 1 ⌊3 * L⌋₊, ‖w_rough ℓ - w_sm ℓ‖)
        ≤ ∑ ℓ ∈ Finset.Icc 1 ⌊3 * L⌋₊, if ℓ ∈ S_bd then (1 : ℝ) else 0 := by
          refine sum_le_sum fun ℓ hℓ => ?_
          by_cases hmem : ℓ ∈ S_bd
          · simp only [hmem, ↓reduceIte]
            dsimp only [w_rough, w_sm]
            by_cases hrg : roughEdge strict (z0Param x) ℓ
            · by_cases hI : ℓ ∈ Finset.Icc L₁ L₂
              · simp only [hI, hrg, and_self, ↓reduceIte, TripleDivisor.trapBumpC]
                rw [show (1 : ℂ) - (TripleDivisor.trapBump A_L B_L Δ_L (ℓ : ℝ) : ℂ) =
                    ((1 - TripleDivisor.trapBump A_L B_L Δ_L (ℓ : ℝ) : ℝ) : ℂ) by push_cast; ring,
                  Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (TripleDivisor.trapBump_le_one hAB hΔ_pos _))]
                linarith only [TripleDivisor.trapBump_nonneg hAB hΔ_pos (ℓ : ℝ)]
              · simp only [hI, false_and, ↓reduceIte, hrg, zero_sub, norm_neg]
                exact norm_trapBumpC_le_one hAB hΔ_pos _
            · simp [hrg]
          · simp only [hmem, ↓reduceIte, hzero ℓ hℓ hmem, le_refl]
      _ = (((Finset.Icc 1 ⌊3 * L⌋₊).filter (fun ℓ => ℓ ∈ S_bd)).card : ℝ) := by
          rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      _ ≤ (S_bd.card : ℝ) := by exact_mod_cast card_le_card (fun ℓ hℓ => (mem_filter.mp hℓ).2)
  have hcard_S : (S_bd.card : ℝ) ≤ 14 * Δ_L := by
    have hc1 : ((Finset.Icc L₁ (Nat.ceil A_L)).card : ℝ) ≤ 7 * Δ_L := by
      by_cases hle : L₁ ≤ Nat.ceil A_L
      · rw [Nat.card_Icc, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
        have hcl : (Nat.ceil A_L : ℝ) < A_L + 1 := Nat.ceil_lt_add_one (by rw [hA_eq]; positivity)
        linarith only [hcl, hA_eq, hΔ_ge1]
      · have : (Finset.Icc L₁ (Nat.ceil A_L)).card = 0 := by rw [Nat.card_Icc]; omega
        rw [this, Nat.cast_zero]; positivity
    have hc2 : ((Finset.Icc ⌊B_L⌋₊ L₂).card : ℝ) ≤ 7 * Δ_L := by
      by_cases hle : ⌊B_L⌋₊ ≤ L₂
      · rw [Nat.card_Icc, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
        have hfl : B_L - 1 < (⌊B_L⌋₊ : ℝ) := by linarith only [Nat.lt_floor_add_one B_L]
        linarith only [hfl, hB_eq, hΔ_ge1]
      · have : (Finset.Icc ⌊B_L⌋₊ L₂).card = 0 := by rw [Nat.card_Icc]; omega
        rw [this, Nat.cast_zero]; positivity
    have hunion : (S_bd.card : ℝ) ≤ ((Finset.Icc L₁ (Nat.ceil A_L)).card : ℝ) + ((Finset.Icc ⌊B_L⌋₊ L₂).card : ℝ) := by
      exact_mod_cast card_union_le _ _
    linarith only [hunion, hc1, hc2]
  exact hsum_le.trans hcard_S

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma stage1_brun_err_le (strict : Bool) (a : ℤ) {k_c E_log A_nat D_cut C_sm X_ub : ℕ}
    {A c₂ C_b C_big x Q K L M A_L B_L Δ_L : ℝ}
    (hkc : 3 ≤ k_c) (hCsm_eq : C_sm = 2 * A_nat + 2 * E_log + 4 * D_cut + 20)
    (hxpos : 0 < x) (hlogx_ge100 : 100 ≤ Real.log x) (hCsm_le_logx : (C_sm : ℝ) ≤ Real.log x)
    (hc₂ : 0 < c₂) (hCb_pos : 0 < C_b)
    (hKpos : 0 < K) (hLpos : 0 < L) (hMpos : 0 < M)
    (hAB : A_L ≤ B_L) (hΔ_pos : 0 < Δ_L)
    (hc2_le : K * L * M ≤ c₂ * x) (hCbig_100 : 100 * c₂ * (1 + C_b) ≤ C_big)
    (hprod_le_Xub : ∀ k ∈ dyadicIoc K, ∀ m ∈ dyadicIoc M, ∀ ℓ ∈ Finset.Icc 1 ⌊3 * L⌋₊,
      1 ≤ k * m * ℓ ∧ k * m * ℓ ≤ X_ub)
    (hkillD : ∀ (f : ℕ → ℂ),
      (∀ n ∈ Finset.Icc 1 X_ub, ‖f n‖ ≤ (2 * ((Real.log x + 1) ^ D_cut) ^ 2) * (n.divisors.card : ℝ) ^ k_c) →
      (∑ n ∈ Finset.Icc 1 X_ub, ‖f n‖) ≤ C_big * x / (Real.log x + 1) ^ (2 * A_nat + 2 * E_log + 2 * D_cut + 10) →
      (∑ q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs),
        ‖∑ n ∈ Finset.Icc 1 X_ub, f n * apWeightC a q n‖) ≤ x / (5 * (Real.log x) ^ A))
    (ηt βt : ℕ → ℂ)
    (hηt : ∀ k ∈ dyadicIoc K, ‖ηt k‖ ≤ (Real.log x + 1) ^ D_cut)
    (hβt : ∀ m ∈ dyadicIoc M, ‖βt m‖ ≤ (Real.log x + 1) ^ D_cut)
    (lamP lamM : ℕ → ℝ)
    (hsuppP : ∀ d, lamP d ≠ 0 → 1 ≤ d ∧ (d : ℝ) ≤ y0Param x)
    (hsuppM : ∀ d, lamM d ≠ 0 → 1 ≤ d ∧ (d : ℝ) ≤ y0Param x)
    (hbd_lam : ∀ d, |lamP d| ≤ 1 ∧ |lamM d| ≤ 1)
    (hdiff_nn : ∀ d, 0 ≤ lamP d - lamM d)
    (hrough_eq : ∀ n, 1 ≤ n → roughEdge strict (z0Param x) n →
      (∑ d ∈ n.divisors, lamP d) = 1 ∧ (∑ d ∈ n.divisors, lamM d) = 1)
    (hnrough_bd : ∀ n, 1 ≤ n → ¬ roughEdge strict (z0Param x) n →
      (∑ d ∈ n.divisors, lamM d) ≤ 0 ∧ 0 ≤ ∑ d ∈ n.divisors, lamP d)
    (hbrun_sum : (∑ d ∈ Finset.Icc 1 ⌊y0Param x⌋₊, (lamP d - lamM d) / (d : ℝ)) ≤
      C_b / (Real.log x) ^ (C_sm : ℝ)) :
    let w_sm (ℓ : ℕ) : ℂ := if roughEdge strict (z0Param x) ℓ then TripleDivisor.trapBumpC A_L B_L Δ_L (ℓ : ℝ) else 0
    let w_brun (ℓ : ℕ) : ℂ := TripleDivisor.trapBumpC A_L B_L Δ_L (ℓ : ℝ) * ((∑ d ∈ ℓ.divisors, lamP d : ℝ) : ℂ)
    (∑ q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs),
      ‖∑ k ∈ dyadicIoc K, ∑ m ∈ dyadicIoc M, ∑ ℓ ∈ Finset.Icc 1 ⌊3 * L⌋₊,
        ηt k * βt m * (w_sm ℓ - w_brun ℓ) * apWeightC a q (k * m * ℓ)‖) ≤
      x / (5 * (Real.log x) ^ A) := by
  intro w_sm w_brun
  set L_x : ℝ := Real.log x + 1
  have hlogx_pos : 0 < Real.log x := by linarith only [hlogx_ge100]
  have hLx_ge100 : 100 ≤ L_x := by dsimp only [L_x]; linarith only [hlogx_ge100]
  let T : ℝ := L_x ^ D_cut
  have hTnn : 0 ≤ T := by dsimp only [T]; positivity
  let f := conv3 (dyadicIoc K) (dyadicIoc M) (Finset.Icc 1 ⌊3 * L⌋₊) ηt βt (fun ℓ => w_sm ℓ - w_brun ℓ)
  simp_rw [sum_conv3_apWeightC a _ X_ub _ _ _ _ _ _ hprod_le_Xub]
  have hw_pt : ∀ ℓ ∈ Finset.Icc 1 ⌊3 * L⌋₊, ‖w_sm ℓ - w_brun ℓ‖ ≤ 2 * (ℓ.divisors.card : ℝ) ^ 1 := by
    intro ℓ hℓ
    have htau1 : (1 : ℝ) ≤ (ℓ.divisors.card : ℝ) := by
      exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd ℓ, by have := (mem_Icc.mp hℓ).1; omega⟩⟩)
    have h1 : ‖w_sm ℓ‖ ≤ 1 := by
      dsimp only [w_sm]; split_ifs; exact norm_trapBumpC_le_one hAB hΔ_pos _; simp
    have h2 : ‖w_brun ℓ‖ ≤ (ℓ.divisors.card : ℝ) := by
      dsimp only [w_brun]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hsum_le : |∑ d ∈ ℓ.divisors, lamP d| ≤ (ℓ.divisors.card : ℝ) :=
        (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun d _ => (hbd_lam d).1).trans_eq (by simp))
      exact (mul_le_mul (norm_trapBumpC_le_one hAB hΔ_pos _) hsum_le (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    rw [pow_one]
    exact (norm_sub_le _ _).trans (by linarith only [h1, h2, htau1])
  refine hkillD f (fun n hn => stage1_conv_pt_T hkc hTnn ηt βt _ hηt hβt hw_pt hn) ?_
  have hcard_K : (∑ k ∈ dyadicIoc K, ‖ηt k‖) ≤ 2 * K * T :=
    (sum_le_sum hηt).trans ((by rw [sum_const, nsmul_eq_mul] : _ = ((dyadicIoc K).card : ℝ) * T).le.trans
      (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (by unfold dyadicIoc; simp only [Nat.card_Ioc]; omega)).trans
        (Nat.floor_le (by positivity))) hTnn))
  have hcard_M : (∑ m ∈ dyadicIoc M, ‖βt m‖) ≤ 2 * M * T :=
    (sum_le_sum hβt).trans ((by rw [sum_const, nsmul_eq_mul] : _ = ((dyadicIoc M).card : ℝ) * T).le.trans
      (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (by unfold dyadicIoc; simp only [Nat.card_Ioc]; omega)).trans
        (Nat.floor_le (by positivity))) hTnn))
  have hwb_l1 : (∑ ℓ ∈ Finset.Icc 1 ⌊3 * L⌋₊, ‖w_sm ℓ - w_brun ℓ‖) ≤
      3 * L * C_b / (Real.log x) ^ (C_sm : ℝ) := by
    have hpt (ℓ : ℕ) (hℓ : ℓ ∈ Finset.Icc 1 ⌊3 * L⌋₊) :
        ‖w_sm ℓ - w_brun ℓ‖ ≤ ∑ d ∈ ℓ.divisors, (lamP d - lamM d) := by
      have hℓ1 : 1 ≤ ℓ := (mem_Icc.mp hℓ).1
      dsimp only [w_sm, w_brun]
      by_cases hrg : roughEdge strict (z0Param x) ℓ
      · simp only [hrg, ↓reduceIte, (hrough_eq ℓ hℓ1 hrg).1, Complex.ofReal_one, mul_one, sub_self, norm_zero]
        exact sum_nonneg fun d _ => hdiff_nn d
      · simp only [hrg, ↓reduceIte, zero_sub, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hnn := (hnrough_bd ℓ hℓ1 hrg).2
        have hleM := (hnrough_bd ℓ hℓ1 hrg).1
        rw [abs_of_nonneg hnn]
        have hdiff : ∑ d ∈ ℓ.divisors, lamP d ≤ ∑ d ∈ ℓ.divisors, (lamP d - lamM d) := by
          rw [sum_sub_distrib]; linarith only [hleM]
        exact (mul_le_mul (norm_trapBumpC_le_one hAB hΔ_pos _) hdiff hnn zero_le_one).trans_eq (one_mul _)
    have hswap : (∑ ℓ ∈ Finset.Icc 1 ⌊3 * L⌋₊, ∑ d ∈ ℓ.divisors, (lamP d - lamM d)) =
        ∑ d ∈ Finset.Icc 1 ⌊y0Param x⌋₊, (lamP d - lamM d) * ((⌊3 * L⌋₊ / d : ℕ) : ℝ) := by
      have h1 : (∑ ℓ ∈ Finset.Icc 1 ⌊3 * L⌋₊, ∑ d ∈ ℓ.divisors, (lamP d - lamM d)) =
          ∑ ℓ ∈ Finset.Icc 1 ⌊3 * L⌋₊, ∑ d ∈ Finset.Icc 1 ⌊y0Param x⌋₊,
            if d ∣ ℓ then lamP d - lamM d else 0 := by
        refine sum_congr rfl fun ℓ hℓ => ?_
        have hℓ1 : 1 ≤ ℓ := (mem_Icc.mp hℓ).1
        rw [← sum_filter]
        refine (sum_subset_zero_on_sdiff (fun d hd => Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2, by omega⟩) ?_ (fun _ _ => rfl)).symm
        intro d hd
        obtain ⟨hd_div, hd_not⟩ := mem_sdiff.mp hd
        by_contra hne
        have hne' : lamP d ≠ 0 ∨ lamM d ≠ 0 := by
          by_contra h; push Not at h; exact hne (by linarith only [h.1, h.2])
        have hrange : 1 ≤ d ∧ (d : ℝ) ≤ y0Param x := by rcases hne' with hP | hM; exact hsuppP d hP; exact hsuppM d hM
        exact hd_not (mem_filter.mpr ⟨mem_Icc.mpr ⟨hrange.1, Nat.le_floor hrange.2⟩, (Nat.mem_divisors.mp hd_div).1⟩)
      rw [h1, sum_comm]
      refine sum_congr rfl fun d hd => ?_
      have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      congr 1
      have hcard : ((Finset.Icc 1 ⌊3 * L⌋₊).filter (fun ℓ => d ∣ ℓ)).card = ⌊3 * L⌋₊ / d := by
        have hbij : (Finset.Icc 1 ⌊3 * L⌋₊).filter (fun ℓ => d ∣ ℓ) =
            (Finset.Icc 1 (⌊3 * L⌋₊ / d)).image (fun m => d * m) := by
          ext ℓ; simp only [mem_filter, mem_Icc, mem_image]
          constructor
          · rintro ⟨⟨h1, hhi⟩, ⟨m, rfl⟩⟩
            refine ⟨m, ⟨Nat.pos_of_ne_zero (fun hz => by rw [hz, mul_zero] at h1; omega),
              (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hhi)⟩, rfl⟩
          · rintro ⟨m, ⟨hm1, hmhi⟩, rfl⟩
            exact ⟨⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)),
              (Nat.mul_le_mul_left d hmhi).trans (Nat.mul_div_le _ _)⟩, dvd_mul_right d m⟩
        rw [hbij, card_image_of_injective _ (fun u v h => Nat.eq_of_mul_eq_mul_left (by omega) h),
          Nat.card_Icc, Nat.add_sub_cancel]
      exact_mod_cast hcard
    calc (∑ ℓ ∈ Finset.Icc 1 ⌊3 * L⌋₊, ‖w_sm ℓ - w_brun ℓ‖)
        ≤ ∑ ℓ ∈ Finset.Icc 1 ⌊3 * L⌋₊, ∑ d ∈ ℓ.divisors, (lamP d - lamM d) := sum_le_sum hpt
      _ = ∑ d ∈ Finset.Icc 1 ⌊y0Param x⌋₊, (lamP d - lamM d) * ((⌊3 * L⌋₊ / d : ℕ) : ℝ) := hswap
      _ ≤ ∑ d ∈ Finset.Icc 1 ⌊y0Param x⌋₊, (lamP d - lamM d) * (3 * L / (d : ℝ)) := by
          refine sum_le_sum fun d hd => mul_le_mul_of_nonneg_left ?_ (hdiff_nn d)
          have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (mem_Icc.mp hd).1
          rw [le_div_iff₀ hdpos]
          have h1 : ((⌊3 * L⌋₊ / d * d : ℕ) : ℝ) ≤ ((⌊3 * L⌋₊ : ℕ) : ℝ) := by exact_mod_cast Nat.div_mul_le_self _ _
          push_cast at h1; exact h1.trans (Nat.floor_le (by positivity))
      _ = (3 * L) * ∑ d ∈ Finset.Icc 1 ⌊y0Param x⌋₊, (lamP d - lamM d) / (d : ℝ) := by
          rw [mul_sum]; refine sum_congr rfl fun _ _ => by ring
      _ ≤ (3 * L) * (C_b / (Real.log x) ^ (C_sm : ℝ)) := mul_le_mul_of_nonneg_left hbrun_sum (by positivity)
      _ = 3 * L * C_b / (Real.log x) ^ (C_sm : ℝ) := by ring
  have hratio_le : L_x ^ (2 * A_nat + 2 * E_log + 2 * D_cut + 10) * L_x ^ (2 * D_cut) ≤
      4 * (Real.log x) ^ C_sm := by
    have hpow_lhs : L_x ^ (2 * A_nat + 2 * E_log + 2 * D_cut + 10) * L_x ^ (2 * D_cut) =
        L_x ^ (2 * A_nat + 2 * E_log + 4 * D_cut + 10) := by rw [← pow_add]; congr 1; omega
    rw [hpow_lhs]
    have h1 : (L_x / Real.log x) ^ (2 * A_nat + 2 * E_log + 4 * D_cut + 10) ≤ Real.exp ((C_sm : ℝ) / Real.log x) := by
      have hbase : L_x / Real.log x ≤ Real.exp (1 / Real.log x) := by
        have heq : L_x / Real.log x = 1 / Real.log x + 1 := by dsimp only [L_x]; field_simp [hlogx_pos.ne']; ring
        rw [heq]; exact Real.add_one_le_exp _
      calc (L_x / Real.log x) ^ (2 * A_nat + 2 * E_log + 4 * D_cut + 10)
          ≤ (Real.exp (1 / Real.log x)) ^ (2 * A_nat + 2 * E_log + 4 * D_cut + 10) :=
            pow_le_pow_left₀ (by positivity) hbase _
        _ = Real.exp (((2 * A_nat + 2 * E_log + 4 * D_cut + 10 : ℕ) : ℝ) / Real.log x) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp ((C_sm : ℝ) / Real.log x) := by
            refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ hlogx_pos.le)
            exact_mod_cast (show 2 * A_nat + 2 * E_log + 4 * D_cut + 10 ≤ C_sm by omega)
    have hexp1 : Real.exp ((C_sm : ℝ) / Real.log x) ≤ 4 := by
      have hd : (C_sm : ℝ) / Real.log x ≤ 1 := (div_le_one hlogx_pos).mpr hCsm_le_logx
      exact (Real.exp_le_exp.mpr hd).trans (by linarith only [Real.exp_one_lt_d9])
    have h2 : L_x ^ (2 * A_nat + 2 * E_log + 4 * D_cut + 10) ≤
        4 * (Real.log x) ^ (2 * A_nat + 2 * E_log + 4 * D_cut + 10) := by
      have := (div_pow L_x (Real.log x) (2 * A_nat + 2 * E_log + 4 * D_cut + 10)).symm ▸ (h1.trans hexp1)
      exact (div_le_iff₀ (by positivity)).mp this
    have h3 : (Real.log x) ^ (2 * A_nat + 2 * E_log + 4 * D_cut + 10) ≤ (Real.log x) ^ C_sm :=
      pow_le_pow_right₀ (by linarith only [hlogx_ge100]) (by omega)
    linarith only [h2, h3]
  have hl1 := sum_norm_conv3_le X_ub (dyadicIoc K) (dyadicIoc M) (Finset.Icc 1 ⌊3 * L⌋₊) ηt βt (fun ℓ => w_sm ℓ - w_brun ℓ)
  have h2D : L_x ^ D_cut * L_x ^ D_cut = L_x ^ (2 * D_cut) := by rw [← pow_add, two_mul]
  calc (∑ n ∈ Finset.Icc 1 X_ub, ‖f n‖)
      ≤ (2 * K * T) * (2 * M * T) * (3 * L * C_b / (Real.log x) ^ (C_sm : ℝ)) :=
        hl1.trans (mul_le_mul (mul_le_mul hcard_K hcard_M (sum_nonneg fun _ _ => norm_nonneg _) (by positivity))
          hwb_l1 (sum_nonneg fun _ _ => norm_nonneg _) (by positivity))
    _ = (12 * (K * L * M) * C_b) * L_x ^ (2 * D_cut) / (Real.log x) ^ C_sm := by
        dsimp only [T]; rw [Real.rpow_natCast, ← h2D]; ring
    _ ≤ (48 * c₂ * C_b) * x / L_x ^ (2 * A_nat + 2 * E_log + 2 * D_cut + 10) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hklm : 12 * (K * L * M) * C_b ≤ 12 * c₂ * C_b * x := by
          have : (0 : ℝ) ≤ 12 * C_b := by positivity
          nlinarith only [hc2_le, this]
        calc 12 * (K * L * M) * C_b * L_x ^ (2 * D_cut) * L_x ^ (2 * A_nat + 2 * E_log + 2 * D_cut + 10)
            ≤ (12 * c₂ * C_b * x) * (4 * (Real.log x) ^ C_sm) := by
              rw [mul_assoc (12 * (K * L * M) * C_b), mul_comm (L_x ^ (2 * D_cut))]
              exact mul_le_mul hklm hratio_le (by positivity) (by positivity)
          _ = 48 * c₂ * C_b * x * (Real.log x) ^ C_sm := by ring
    _ ≤ C_big * x / L_x ^ (2 * A_nat + 2 * E_log + 2 * D_cut + 10) := by
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hxpos.le) (by positivity)
        nlinarith only [hCbig_100, hc₂, hCb_pos]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma stage1_smooth_brun_combine (strict : Bool) (a : ℤ) {k_c E_log A_nat D_cut C_sm X_ub L₁ L₂ : ℕ}
    {ε A c₂ C_b C_big x Q K L M Δ_L : ℝ}
    (hkc : 3 ≤ k_c) (hCsm_eq : C_sm = 2 * A_nat + 2 * E_log + 4 * D_cut + 20)
    (_hε : 0 < ε) (hc₂ : 0 < c₂) (hCb_pos : 0 < C_b)
    (hxpos : 0 < x) (hlogx_ge100 : 100 ≤ Real.log x) (hCsm_le_logx : (C_sm : ℝ) ≤ Real.log x)
    (hKpos : 0 < K) (hLpos : 0 < L) (hMpos : 0 < M)
    (hc2_le : K * L * M ≤ c₂ * x) (hCbig_ge100 : 100 ≤ C_big) (hCbig_100 : 100 * c₂ * (1 + C_b) ≤ C_big)
    (hΔ_eq : Δ_L = L / (Real.log x + 1) ^ C_sm) (hΔ_ge1 : 1 ≤ Δ_L)
    (hlogA_le : (Real.log x) ^ A ≤ (Real.log x + 1) ^ A_nat)
    (hxl2_nat : (Real.log x + 1) ^ (2 * D_cut + A_nat) ≤ x ^ (ε / 100))
    (hxc1' : C_big ≤ x ^ (ε / 200)) (hxy0' : y0Param x ≤ x ^ (ε / 100))
    (hprod_le_Xub : ∀ k ∈ dyadicIoc K, ∀ m ∈ dyadicIoc M, ∀ ℓ ∈ Finset.Icc 1 ⌊3 * L⌋₊,
      1 ≤ k * m * ℓ ∧ k * m * ℓ ≤ X_ub)
    (hkillD : ∀ (f : ℕ → ℂ),
      (∀ n ∈ Finset.Icc 1 X_ub, ‖f n‖ ≤ (2 * ((Real.log x + 1) ^ D_cut) ^ 2) * (n.divisors.card : ℝ) ^ k_c) →
      (∑ n ∈ Finset.Icc 1 X_ub, ‖f n‖) ≤ C_big * x / (Real.log x + 1) ^ (2 * A_nat + 2 * E_log + 2 * D_cut + 10) →
      (∑ q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs),
        ‖∑ n ∈ Finset.Icc 1 X_ub, f n * apWeightC a q n‖) ≤ x / (5 * (Real.log x) ^ A))
    (ηt βt : ℕ → ℂ)
    (hηt_bd : ∀ k ∈ dyadicIoc K, ‖ηt k‖ ≤ (Real.log x + 1) ^ D_cut)
    (hβt_bd : ∀ m ∈ dyadicIoc M, ‖βt m‖ ≤ (Real.log x + 1) ^ D_cut)
    (lamP lamM : ℕ → ℝ)
    (hsuppP : ∀ d, lamP d ≠ 0 → 1 ≤ d ∧ (d : ℝ) ≤ y0Param x)
    (hsuppM : ∀ d, lamM d ≠ 0 → 1 ≤ d ∧ (d : ℝ) ≤ y0Param x)
    (hbd_lam : ∀ d, |lamP d| ≤ 1 ∧ |lamM d| ≤ 1)
    (hdiff_nn : ∀ d, 0 ≤ lamP d - lamM d)
    (hrough_eq : ∀ n, 1 ≤ n → roughEdge strict (z0Param x) n →
      (∑ d ∈ n.divisors, lamP d) = 1 ∧ (∑ d ∈ n.divisors, lamM d) = 1)
    (hnrough_bd : ∀ n, 1 ≤ n → ¬ roughEdge strict (z0Param x) n →
      (∑ d ∈ n.divisors, lamM d) ≤ 0 ∧ 0 ≤ ∑ d ∈ n.divisors, lamP d)
    (hbrun_sum : (∑ d ∈ Finset.Icc 1 ⌊y0Param x⌋₊, (lamP d - lamM d) / (d : ℝ)) ≤
      C_b / (Real.log x) ^ (C_sm : ℝ))
    (hmain : ∀ (d : ℕ) (ηt βt : ℕ → ℂ) (A_L B_L Δ_L : ℝ),
      1 ≤ d → d ≤ ⌊y0Param x⌋₊ →
      (∀ k ∈ dyadicIoc K, ‖ηt k‖ ≤ (Real.log x + 1) ^ D_cut) →
      (∀ m ∈ dyadicIoc M, ‖βt m‖ ≤ (Real.log x + 1) ^ D_cut) →
      Δ_L = L / (Real.log x + 1) ^ C_sm →
      (L₁ : ℝ) + 12 * Δ_L ≤ (L₂ : ℝ) →
      A_L = (L₁ : ℝ) + 5 * Δ_L →
      B_L = (L₂ : ℝ) - 5 * Δ_L →
      (∑ q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs),
        ‖smoothTruncSum a q d (⌊3 * L⌋₊ / d) K M (A_L / (d : ℝ)) (B_L / (d : ℝ)) (Δ_L / (d : ℝ)) ηt βt‖) ≤
        x ^ (1 - ε / 40)) :
    let w_rough (ℓ : ℕ) : ℂ := if ℓ ∈ Finset.Icc L₁ L₂ ∧ roughEdge strict (z0Param x) ℓ then 1 else 0
    (∑ q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs),
      ‖∑ k ∈ dyadicIoc K, ∑ m ∈ dyadicIoc M, ∑ ℓ ∈ Finset.Icc 1 ⌊3 * L⌋₊,
        ηt k * βt m * w_rough ℓ * apWeightC a q (k * m * ℓ)‖) ≤
      3 * (x / (5 * (Real.log x) ^ A)) := by
  intro w_rough
  let QF := (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs)
  set L_x : ℝ := Real.log x + 1
  have hlogx_pos : 0 < Real.log x := by linarith only [hlogx_ge100]
  have hLx_ge100 : 100 ≤ L_x := by dsimp only [L_x]; linarith only [hlogx_ge100]
  have hΔ_pos : 0 < Δ_L := lt_of_lt_of_le zero_lt_one hΔ_ge1
  have hCbig_56 : 56 * c₂ ≤ C_big := by nlinarith only [hCbig_100, hc₂, hCb_pos]
  by_cases hshort : (L₂ : ℝ) < (L₁ : ℝ) + 12 * Δ_L
  · have hcard_sh : (∑ ℓ ∈ Finset.Icc 1 ⌊3 * L⌋₊, ‖w_rough ℓ‖) ≤ 14 * Δ_L := by
      have h1 : (∑ ℓ ∈ Finset.Icc 1 ⌊3 * L⌋₊, ‖w_rough ℓ‖) ≤ ((Finset.Icc L₁ L₂).card : ℝ) := by
        have hle : (∑ ℓ ∈ Finset.Icc 1 ⌊3 * L⌋₊, ‖w_rough ℓ‖) ≤
            ∑ ℓ ∈ Finset.Icc 1 ⌊3 * L⌋₊, if ℓ ∈ Finset.Icc L₁ L₂ then (1 : ℝ) else 0 := by
          refine sum_le_sum fun ℓ _ => ?_
          by_cases hI : ℓ ∈ Finset.Icc L₁ L₂
          · dsimp only [w_rough]; simp only [hI, true_and, ↓reduceIte]; split_ifs <;> simp
          · dsimp only [w_rough]; simp only [hI, false_and, ↓reduceIte, norm_zero, le_refl]
        refine hle.trans ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast card_le_card (fun ℓ hℓ => (mem_filter.mp hℓ).2)
      have h2 : ((Finset.Icc L₁ L₂).card : ℝ) ≤ 14 * Δ_L := by
        by_cases hle12 : L₁ ≤ L₂
        · rw [Nat.card_Icc, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
          linarith only [hshort, hΔ_ge1]
        · have : (Finset.Icc L₁ L₂).card = 0 := by rw [Nat.card_Icc]; omega
          rw [this, Nat.cast_zero]; positivity
      exact h1.trans h2
    have herr_short := stage1_smooth_err_le a hkc hCsm_eq hxpos hLx_ge100
      hKpos hLpos hMpos hc2_le hCbig_56 hΔ_eq hprod_le_Xub hkillD ηt βt hηt_bd hβt_bd w_rough
      (fun ℓ hℓ => by
        have htau1 : (1 : ℝ) ≤ (ℓ.divisors.card : ℝ) := by
          exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd ℓ, by have := (mem_Icc.mp hℓ).1; omega⟩⟩)
        dsimp only [w_rough]
        split_ifs
        · simp; linarith only [htau1]
        · simp) hcard_sh
    have hpos_div : 0 ≤ x / (5 * (Real.log x) ^ A) := by positivity
    linarith only [herr_short, hpos_div]
  · have hlong : (L₁ : ℝ) + 12 * Δ_L ≤ (L₂ : ℝ) := le_of_not_gt hshort
    let A_L : ℝ := (L₁ : ℝ) + 5 * Δ_L
    let B_L : ℝ := (L₂ : ℝ) - 5 * Δ_L
    have hAB : A_L ≤ B_L := by dsimp only [A_L, B_L]; linarith only [hlong, hΔ_pos]
    let w_sm (ℓ : ℕ) : ℂ :=
      if roughEdge strict (z0Param x) ℓ then TripleDivisor.trapBumpC A_L B_L Δ_L (ℓ : ℝ) else 0
    have hw_sm_pt : ∀ ℓ ∈ Finset.Icc 1 ⌊3 * L⌋₊, ‖w_rough ℓ - w_sm ℓ‖ ≤ 2 * (ℓ.divisors.card : ℝ) ^ 1 := fun ℓ hℓ => by
      have htau1 : (1 : ℝ) ≤ (ℓ.divisors.card : ℝ) := by
        exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd ℓ, by have := (mem_Icc.mp hℓ).1; omega⟩⟩)
      have h1 : ‖w_rough ℓ‖ ≤ 1 := by dsimp only [w_rough]; split_ifs <;> simp
      have h2 : ‖w_sm ℓ‖ ≤ 1 := by dsimp only [w_sm]; split_ifs; exact norm_trapBumpC_le_one hAB hΔ_pos _; simp
      have h3 := (norm_sub_le (w_rough ℓ) (w_sm ℓ)).trans (add_le_add h1 h2)
      rw [pow_one]; linarith only [h3, htau1]
    have herr_sm := stage1_smooth_err_le a hkc hCsm_eq hxpos hLx_ge100
      hKpos hLpos hMpos hc2_le hCbig_56 hΔ_eq hprod_le_Xub hkillD ηt βt hηt_bd hβt_bd
      (fun ℓ => w_rough ℓ - w_sm ℓ) hw_sm_pt
      (stage1_boundary_l1_le strict hΔ_ge1 hlong rfl rfl)
    let w_brun (ℓ : ℕ) : ℂ := TripleDivisor.trapBumpC A_L B_L Δ_L (ℓ : ℝ) * ((∑ d ∈ ℓ.divisors, lamP d : ℝ) : ℂ)
    have herr_brun := stage1_brun_err_le strict a hkc hCsm_eq hxpos hlogx_ge100 hCsm_le_logx
      hc₂ hCb_pos hKpos hLpos hMpos hAB hΔ_pos hc2_le hCbig_100 hprod_le_Xub hkillD ηt βt hηt_bd hβt_bd
      lamP lamM hsuppP hsuppM hbd_lam hdiff_nn hrough_eq hnrough_bd hbrun_sum
    have hmain_brun :
        (∑ q ∈ QF, ‖∑ k ∈ dyadicIoc K, ∑ m ∈ dyadicIoc M, ∑ ℓ ∈ Finset.Icc 1 ⌊3 * L⌋₊,
          ηt k * βt m * w_brun ℓ * apWeightC a q (k * m * ℓ)‖) ≤ x / (5 * (Real.log x) ^ A) := by
      have hswap_q (q : ℕ) :
          (∑ k ∈ dyadicIoc K, ∑ m ∈ dyadicIoc M, ∑ ℓ ∈ Finset.Icc 1 ⌊3 * L⌋₊,
            ηt k * βt m * w_brun ℓ * apWeightC a q (k * m * ℓ)) =
          ∑ d ∈ Finset.Icc 1 ⌊y0Param x⌋₊, (lamP d : ℂ) *
            smoothTruncSum a q d (⌊3 * L⌋₊ / d) K M (A_L / (d : ℝ)) (B_L / (d : ℝ)) (Δ_L / (d : ℝ)) ηt βt :=
        brun_swap_smoothTruncSum a q ⌊3 * L⌋₊ ⌊y0Param x⌋₊ K M A_L B_L Δ_L hΔ_pos ηt βt lamP
          (fun d hd => ⟨(hsuppP d hd).1, Nat.le_floor (hsuppP d hd).2⟩)
      simp_rw [hswap_q]
      have htri_d :
          (∑ q ∈ QF, ‖∑ d ∈ Finset.Icc 1 ⌊y0Param x⌋₊, (lamP d : ℂ) *
            smoothTruncSum a q d (⌊3 * L⌋₊ / d) K M (A_L / (d : ℝ)) (B_L / (d : ℝ)) (Δ_L / (d : ℝ)) ηt βt‖) ≤
          ∑ d ∈ Finset.Icc 1 ⌊y0Param x⌋₊, ∑ q ∈ QF,
            ‖smoothTruncSum a q d (⌊3 * L⌋₊ / d) K M (A_L / (d : ℝ)) (B_L / (d : ℝ)) (Δ_L / (d : ℝ)) ηt βt‖ := by
        calc _ ≤ ∑ q ∈ QF, ∑ d ∈ Finset.Icc 1 ⌊y0Param x⌋₊,
              ‖(lamP d : ℂ) * smoothTruncSum a q d (⌊3 * L⌋₊ / d) K M (A_L / (d : ℝ)) (B_L / (d : ℝ)) (Δ_L / (d : ℝ)) ηt βt‖ :=
              sum_le_sum fun _ _ => norm_sum_le _ _
          _ ≤ ∑ q ∈ QF, ∑ d ∈ Finset.Icc 1 ⌊y0Param x⌋₊,
              ‖smoothTruncSum a q d (⌊3 * L⌋₊ / d) K M (A_L / (d : ℝ)) (B_L / (d : ℝ)) (Δ_L / (d : ℝ)) ηt βt‖ := by
              refine sum_le_sum fun _ _ => sum_le_sum fun d _ => ?_
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              exact mul_le_of_le_one_left (norm_nonneg _) (hbd_lam d).1
          _ = _ := sum_comm
      have hcard_y0 : ((Finset.Icc 1 ⌊y0Param x⌋₊).card : ℝ) ≤ x ^ (ε / 100) := by
        rw [Nat.card_Icc, Nat.add_sub_cancel]
        exact (Nat.floor_le (by unfold y0Param; positivity)).trans hxy0'
      have hA_pow : 5 * (Real.log x) ^ A ≤ x ^ (3 * ε / 200) := by
        have h1 : (Real.log x) ^ A ≤ L_x ^ (2 * D_cut + A_nat) :=
          hlogA_le.trans (pow_le_pow_right₀ (by linarith only [hLx_ge100]) (by omega))
        have h5 : (5 : ℝ) ≤ C_big := by linarith only [hCbig_ge100]
        calc 5 * (Real.log x) ^ A ≤ C_big * L_x ^ (2 * D_cut + A_nat) :=
              mul_le_mul h5 h1 (by positivity) (by linarith only [hCbig_ge100])
          _ ≤ x ^ (ε / 200) * x ^ (ε / 100) := mul_le_mul hxc1' hxl2_nat (by positivity) (by positivity)
          _ = x ^ (3 * ε / 200) := by rw [← Real.rpow_add hxpos]; congr 1; ring
      calc _ ≤ ∑ d ∈ Finset.Icc 1 ⌊y0Param x⌋₊, x ^ (1 - ε / 40) :=
            htri_d.trans (sum_le_sum fun d hd =>
              hmain d ηt βt A_L B_L Δ_L (mem_Icc.mp hd).1 (mem_Icc.mp hd).2 hηt_bd hβt_bd hΔ_eq hlong rfl rfl)
        _ = ((Finset.Icc 1 ⌊y0Param x⌋₊).card : ℝ) * x ^ (1 - ε / 40) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ x ^ (ε / 100) * x ^ (1 - ε / 40) :=
            mul_le_mul_of_nonneg_right hcard_y0 (Real.rpow_nonneg hxpos.le _)
        _ = x ^ (1 - 3 * ε / 200) := by rw [← Real.rpow_add hxpos]; congr 1; ring
        _ = x / x ^ (3 * ε / 200) := by rw [Real.rpow_sub hxpos, Real.rpow_one]
        _ ≤ x / (5 * (Real.log x) ^ A) := div_le_div_of_nonneg_left hxpos.le (by positivity) hA_pow
    have hstep (q : ℕ) :
        ‖∑ k ∈ dyadicIoc K, ∑ m ∈ dyadicIoc M, ∑ ℓ ∈ Finset.Icc 1 ⌊3 * L⌋₊,
          ηt k * βt m * w_rough ℓ * apWeightC a q (k * m * ℓ)‖ ≤
        ‖∑ k ∈ dyadicIoc K, ∑ m ∈ dyadicIoc M, ∑ ℓ ∈ Finset.Icc 1 ⌊3 * L⌋₊,
          ηt k * βt m * (w_rough ℓ - w_sm ℓ) * apWeightC a q (k * m * ℓ)‖ +
        ‖∑ k ∈ dyadicIoc K, ∑ m ∈ dyadicIoc M, ∑ ℓ ∈ Finset.Icc 1 ⌊3 * L⌋₊,
          ηt k * βt m * (w_sm ℓ - w_brun ℓ) * apWeightC a q (k * m * ℓ)‖ +
        ‖∑ k ∈ dyadicIoc K, ∑ m ∈ dyadicIoc M, ∑ ℓ ∈ Finset.Icc 1 ⌊3 * L⌋₊,
          ηt k * βt m * w_brun ℓ * apWeightC a q (k * m * ℓ)‖ := by
      have hdecomp :
          (∑ k ∈ dyadicIoc K, ∑ m ∈ dyadicIoc M, ∑ ℓ ∈ Finset.Icc 1 ⌊3 * L⌋₊,
            ηt k * βt m * w_rough ℓ * apWeightC a q (k * m * ℓ)) =
          (∑ k ∈ dyadicIoc K, ∑ m ∈ dyadicIoc M, ∑ ℓ ∈ Finset.Icc 1 ⌊3 * L⌋₊,
            ηt k * βt m * (w_rough ℓ - w_sm ℓ) * apWeightC a q (k * m * ℓ)) +
          (∑ k ∈ dyadicIoc K, ∑ m ∈ dyadicIoc M, ∑ ℓ ∈ Finset.Icc 1 ⌊3 * L⌋₊,
            ηt k * βt m * (w_sm ℓ - w_brun ℓ) * apWeightC a q (k * m * ℓ)) +
          (∑ k ∈ dyadicIoc K, ∑ m ∈ dyadicIoc M, ∑ ℓ ∈ Finset.Icc 1 ⌊3 * L⌋₊,
            ηt k * βt m * w_brun ℓ * apWeightC a q (k * m * ℓ)) := by
        simp only [← sum_add_distrib]
        refine sum_congr rfl fun k _ => sum_congr rfl fun m _ => sum_congr rfl fun ℓ _ => by ring
      rw [hdecomp]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have hsum :
        (∑ q ∈ QF, ‖∑ k ∈ dyadicIoc K, ∑ m ∈ dyadicIoc M, ∑ ℓ ∈ Finset.Icc 1 ⌊3 * L⌋₊,
          ηt k * βt m * w_rough ℓ * apWeightC a q (k * m * ℓ)‖) ≤
        (∑ q ∈ QF, ‖∑ k ∈ dyadicIoc K, ∑ m ∈ dyadicIoc M, ∑ ℓ ∈ Finset.Icc 1 ⌊3 * L⌋₊,
          ηt k * βt m * (w_rough ℓ - w_sm ℓ) * apWeightC a q (k * m * ℓ)‖) +
        (∑ q ∈ QF, ‖∑ k ∈ dyadicIoc K, ∑ m ∈ dyadicIoc M, ∑ ℓ ∈ Finset.Icc 1 ⌊3 * L⌋₊,
          ηt k * βt m * (w_sm ℓ - w_brun ℓ) * apWeightC a q (k * m * ℓ)‖) +
        (∑ q ∈ QF, ‖∑ k ∈ dyadicIoc K, ∑ m ∈ dyadicIoc M, ∑ ℓ ∈ Finset.Icc 1 ⌊3 * L⌋₊,
          ηt k * βt m * w_brun ℓ * apWeightC a q (k * m * ℓ)‖) :=
      (sum_le_sum fun q _ => hstep q).trans_eq (by simp only [sum_add_distrib])
    change (∑ q ∈ QF, _) ≤ _
    linarith only [hsum, herr_sm, herr_brun, hmain_brun]

def stage1Kc (B₀ : ℝ) : ℕ := 2 * Nat.ceil B₀ + 3
def stage1Elog (B₀ : ℝ) : ℕ := 2 ^ (4 * stage1Kc B₀) + 2 ^ 8 + 10
def stage1Anat (A : ℝ) : ℕ := Nat.ceil A + 1
def stage1Dcut (A B₀ : ℝ) : ℕ :=
  2 * stage1Anat A + 2 * stage1Elog B₀ + 2 ^ (2 * Nat.ceil B₀) + 2 ^ Nat.ceil B₀ + 20
def stage1Csm (A B₀ : ℝ) : ℕ :=
  2 * stage1Anat A + 2 * stage1Elog B₀ + 4 * stage1Dcut A B₀ + 20

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem tripleSmooth_reduce_to_smoothTrunc (strict : Bool) (a : ℤ) (_ha : a ≠ 0)
    (ε A B₀ c₁ c₂ : ℝ) (hε : 0 < ε) (_hε1 : ε ≤ 1 / 1000) (hA : 0 < A) (_hB₀ : 0 ≤ B₀)
    (hc₁ : 0 < c₁) (hc12 : c₁ ≤ c₂) :
    ∃ x₀ : ℝ, 16 ≤ x₀ ∧
      ∀ (x Q K L M : ℝ), x₀ ≤ x → 1 ≤ Q →
        c₁ * x ≤ K * L * M → K * L * M ≤ c₂ * x →
        1 / 2 ≤ K → x ^ ε ≤ L → 1 / 2 ≤ M →
        Q ≤ c₂ * x ^ (1 - 2 * ε) →
        ∀ (η β : ℕ → ℂ), DivisorBounded B₀ η → DivisorBounded B₀ β →
          ∀ (L₁ L₂ : ℕ), ⌊L⌋₊ ≤ L₁ → L₂ ≤ ⌊2 * L⌋₊ →
            (∀ (d : ℕ) (ηt βt : ℕ → ℂ) (A_L B_L Δ_L : ℝ),
              1 ≤ d → d ≤ ⌊y0Param x⌋₊ →
              (∀ k ∈ dyadicIoc K, ‖ηt k‖ ≤ (Real.log x + 1) ^ stage1Dcut A B₀) →
              (∀ m ∈ dyadicIoc M, ‖βt m‖ ≤ (Real.log x + 1) ^ stage1Dcut A B₀) →
              Δ_L = L / (Real.log x + 1) ^ stage1Csm A B₀ →
              (L₁ : ℝ) + 12 * Δ_L ≤ (L₂ : ℝ) →
              A_L = (L₁ : ℝ) + 5 * Δ_L →
              B_L = (L₂ : ℝ) - 5 * Δ_L →
              (∑ q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs),
                ‖smoothTruncSum a q d (⌊3 * L⌋₊ / d) K M (A_L / (d : ℝ)) (B_L / (d : ℝ)) (Δ_L / (d : ℝ)) ηt βt‖) ≤
                x ^ (1 - ε / 40)) →
            (∑ q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs),
              ‖edgeDisc strict a q x K M L₁ L₂ η β‖) ≤
              x / (Real.log x) ^ A := by
  set b₀ : ℕ := Nat.ceil B₀
  set k_c : ℕ := stage1Kc B₀
  set E_log : ℕ := stage1Elog B₀
  set A_nat : ℕ := stage1Anat A
  set D_cut : ℕ := stage1Dcut A B₀
  set C_sm : ℕ := stage1Csm A B₀
  have hkc_eq : k_c = 2 * b₀ + 3 := rfl
  have hElog_eq : E_log = 2 ^ (4 * k_c) + 2 ^ 8 + 10 := rfl
  have hAnat_eq : A_nat = Nat.ceil A + 1 := rfl
  have hDcut_eq : D_cut = 2 * A_nat + 2 * E_log + 2 ^ (2 * b₀) + 2 ^ b₀ + 20 := rfl
  have hCsm_eq : C_sm = 2 * A_nat + 2 * E_log + 4 * D_cut + 20 := rfl
  have hAb_pos : (0 : ℝ) < (C_sm : ℝ) := by exact_mod_cast (show 0 < C_sm by rw [hCsm_eq]; omega)
  obtain ⟨x_b, _hxb16, C_b, hCb_pos, hbrun⟩ := TripleDivisor.brun_fundamental_lemma_edge strict (C_sm : ℝ) hAb_pos
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc12
  obtain ⟨x_l1, _, hxl1⟩ := eventually_log_add_one_rpow_le (C_sm : ℝ) (by positivity) (by positivity : 0 < ε / 4)
  obtain ⟨x_l2, _, hxl2⟩ := eventually_log_add_one_rpow_le ((2 * D_cut + E_log + A_nat + 10 : ℕ) : ℝ)
    (by positivity) (by positivity : 0 < ε / 100)
  obtain ⟨x_y0, _, hxy0⟩ := eventually_y0Param_le_rpow (by positivity : 0 < ε / 100)

  let P2_big : ℝ := (2 : ℝ) ^ (2 ^ (4 * k_c)) * ((2 : ℝ) ^ 128 * (2 : ℝ) ^ 128) *
    (2 : ℝ) ^ (2 ^ (2 * b₀) + 2 ^ b₀) * (2 : ℝ) ^ 30
  have hP2_ge1 : 1 ≤ P2_big := by
    dsimp only [P2_big]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 ^ (4 * k_c)) := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ 128 * (2 : ℝ) ^ 128 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
    have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 ^ (2 * b₀) + 2 ^ b₀) := one_le_pow₀ (by norm_num)
    have h4 : (1 : ℝ) ≤ (2 : ℝ) ^ 30 := one_le_pow₀ (by norm_num)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3) h4
  let C_big : ℝ := 10000 * (1 + c₂) * (1 + C_b) * (1 + ((a.natAbs.divisors.card : ℝ) ^ k_c)) *
    (1 + (a.natAbs : ℝ)) * P2_big
  obtain ⟨x_c1, _, hxc1⟩ := eventually_const_le_rpow C_big (by positivity : 0 < ε / 200)
  obtain ⟨x_c2, _, hxc2⟩ := eventually_const_le_rpow (1000 * (1 + c₂ + (a.natAbs : ℝ))) (by positivity : 0 < ε / 4)
  let x_l0 : ℝ := Real.exp (100 + 10 * (1 + Real.log (24 * c₂ + 2 + (a.natAbs : ℝ)) + 1) + 200 * (C_big + 1) + 10 * (C_sm : ℝ))
  let x₀ : ℝ := max (max (max x_b x_l1) (max x_l2 x_y0)) (max (max x_c1 x_c2) (max 1000 x_l0))
  have hx₀16 : 16 ≤ x₀ := le_trans (by norm_num : (16 : ℝ) ≤ 1000)
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

  have h1c2 : (1 : ℝ) ≤ 1 + c₂ := by linarith only [hc₂]
  have h1Cb : (1 : ℝ) ≤ 1 + C_b := by linarith only [hCb_pos]
  have h1tau : (1 : ℝ) ≤ 1 + (a.natAbs.divisors.card : ℝ) ^ k_c := by
    have hnn : (0 : ℝ) ≤ (a.natAbs.divisors.card : ℝ) ^ k_c := by positivity
    linarith only [hnn]
  have h1a : (1 : ℝ) ≤ 1 + (a.natAbs : ℝ) := by
    have hnn : (0 : ℝ) ≤ (a.natAbs : ℝ) := Nat.cast_nonneg _
    linarith only [hnn]
  have hCbig_ge100 : 100 ≤ C_big := by
    dsimp only [C_big]
    have hprod : (1 : ℝ) ≤ (1 + c₂) * (1 + C_b) * (1 + (a.natAbs.divisors.card : ℝ) ^ k_c) * (1 + (a.natAbs : ℝ)) * P2_big :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1c2 h1Cb) h1tau) h1a) hP2_ge1
    nlinarith only [hprod]
  have hCbig_ge1 : 1 ≤ C_big := by linarith only [hCbig_ge100]
  have hCbig_tau : 60 * c₂ * (a.natAbs.divisors.card : ℝ) ^ k_c ≤ C_big := by
    dsimp only [C_big]
    have hrest : (1 : ℝ) ≤ (1 + C_b) * (1 + (a.natAbs : ℝ)) * P2_big :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1Cb h1a) hP2_ge1
    have hcore : 60 * c₂ * (a.natAbs.divisors.card : ℝ) ^ k_c ≤
        10000 * (1 + c₂) * (1 + (a.natAbs.divisors.card : ℝ) ^ k_c) := by
      have hd_nn : (0 : ℝ) ≤ (a.natAbs.divisors.card : ℝ) ^ k_c := by positivity
      have h1 : 60 * c₂ ≤ 10000 * (1 + c₂) := by linarith only [hc₂]
      have h2 : (a.natAbs.divisors.card : ℝ) ^ k_c ≤ 1 + (a.natAbs.divisors.card : ℝ) ^ k_c := by linarith only
      exact mul_le_mul h1 h2 hd_nn (by positivity)
    calc 60 * c₂ * (a.natAbs.divisors.card : ℝ) ^ k_c
        ≤ (10000 * (1 + c₂) * (1 + (a.natAbs.divisors.card : ℝ) ^ k_c)) *
            ((1 + C_b) * (1 + (a.natAbs : ℝ)) * P2_big) :=
          hcore.trans (le_mul_of_one_le_right (by positivity) hrest)
      _ = _ := by ring
  have hCbig_M : 14 * c₂ + (a.natAbs : ℝ) ≤ C_big := by
    dsimp only [C_big]
    have hrest : (1 : ℝ) ≤ (1 + C_b) * (1 + (a.natAbs.divisors.card : ℝ) ^ k_c) * P2_big :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1Cb h1tau) hP2_ge1
    have hcore : 14 * c₂ + (a.natAbs : ℝ) ≤ 10000 * (1 + c₂) * (1 + (a.natAbs : ℝ)) := by
      have ha_nn : (0 : ℝ) ≤ (a.natAbs : ℝ) := Nat.cast_nonneg _
      nlinarith only [hc₂, ha_nn]
    calc 14 * c₂ + (a.natAbs : ℝ)
        ≤ (10000 * (1 + c₂) * (1 + (a.natAbs : ℝ))) *
            ((1 + C_b) * (1 + (a.natAbs.divisors.card : ℝ) ^ k_c) * P2_big) :=
          hcore.trans (le_mul_of_one_le_right (by positivity) hrest)
      _ = _ := by ring
  have hCbig_2pow : (2 : ℝ) ^ (2 ^ (4 * k_c) + 2 ^ 8) ≤ C_big := by
    have h256 : (2 : ℝ) ^ (2 ^ 8) = (2 : ℝ) ^ 128 * (2 : ℝ) ^ 128 := by
      rw [← pow_add]; rfl
    have hle_P2 : (2 : ℝ) ^ (2 ^ (4 * k_c) + 2 ^ 8) ≤ P2_big := by
      dsimp only [P2_big]; rw [pow_add, h256]
      have hrest : (1 : ℝ) ≤ (2 : ℝ) ^ (2 ^ (2 * b₀) + 2 ^ b₀) * (2 : ℝ) ^ 30 :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
      calc (2 : ℝ) ^ (2 ^ (4 * k_c)) * ((2 : ℝ) ^ 128 * (2 : ℝ) ^ 128)
          ≤ ((2 : ℝ) ^ (2 ^ (4 * k_c)) * ((2 : ℝ) ^ 128 * (2 : ℝ) ^ 128)) *
              ((2 : ℝ) ^ (2 ^ (2 * b₀) + 2 ^ b₀) * (2 : ℝ) ^ 30) :=
            le_mul_of_one_le_right (by positivity) hrest
        _ = _ := by ring
    have hpre : (1 : ℝ) ≤ 10000 * (1 + c₂) * (1 + C_b) * (1 + (a.natAbs.divisors.card : ℝ) ^ k_c) * (1 + (a.natAbs : ℝ)) := by
      have hprod := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le h1c2 h1Cb) h1tau) h1a
      nlinarith only [hprod]
    dsimp only [C_big]
    exact hle_P2.trans (le_mul_of_one_le_left (by positivity) hpre)
  have hCbig_12 : 12 * c₂ * (2 : ℝ) ^ (2 ^ (2 * b₀) + 2 ^ b₀) ≤ C_big := by
    dsimp only [C_big]
    have hpre : (1 : ℝ) ≤ (1 + C_b) * (1 + (a.natAbs.divisors.card : ℝ) ^ k_c) * (1 + (a.natAbs : ℝ)) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1Cb h1tau) h1a
    have hP2_sub : (2 : ℝ) ^ (2 ^ (2 * b₀) + 2 ^ b₀) ≤ P2_big := by
      dsimp only [P2_big]
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 ^ (4 * k_c)) * ((2 : ℝ) ^ 128 * (2 : ℝ) ^ 128) :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
          (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num)))
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ 30 := one_le_pow₀ (by norm_num)
      calc (2 : ℝ) ^ (2 ^ (2 * b₀) + 2 ^ b₀)
          ≤ ((2 : ℝ) ^ (2 ^ (4 * k_c)) * ((2 : ℝ) ^ 128 * (2 : ℝ) ^ 128)) *
              (2 : ℝ) ^ (2 ^ (2 * b₀) + 2 ^ b₀) :=
            le_mul_of_one_le_left (by positivity) h1
        _ ≤ ((2 : ℝ) ^ (2 ^ (4 * k_c)) * ((2 : ℝ) ^ 128 * (2 : ℝ) ^ 128)) *
              (2 : ℝ) ^ (2 ^ (2 * b₀) + 2 ^ b₀) * (2 : ℝ) ^ 30 :=
            le_mul_of_one_le_right (by positivity) h2
        _ = _ := by ring
    have h12 : 12 * c₂ ≤ 10000 * (1 + c₂) := by linarith only [hc₂]
    calc 12 * c₂ * (2 : ℝ) ^ (2 ^ (2 * b₀) + 2 ^ b₀)
        ≤ (10000 * (1 + c₂)) * P2_big := mul_le_mul h12 hP2_sub (by positivity) (by positivity)
      _ ≤ (10000 * (1 + c₂) * P2_big) * ((1 + C_b) * (1 + (a.natAbs.divisors.card : ℝ) ^ k_c) * (1 + (a.natAbs : ℝ))) :=
          le_mul_of_one_le_right (by positivity) hpre
      _ = _ := by ring
  have hCbig_100 : 100 * c₂ * (1 + C_b) ≤ C_big := by
    dsimp only [C_big]
    have hrest : (1 : ℝ) ≤ (1 + (a.natAbs.divisors.card : ℝ) ^ k_c) * (1 + (a.natAbs : ℝ)) * P2_big :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1tau h1a) hP2_ge1
    have hcore : 100 * c₂ * (1 + C_b) ≤ 10000 * (1 + c₂) * (1 + C_b) :=
      mul_le_mul_of_nonneg_right (by linarith only [hc₂]) (by linarith only [hCb_pos])
    calc 100 * c₂ * (1 + C_b)
        ≤ (10000 * (1 + c₂) * (1 + C_b)) * ((1 + (a.natAbs.divisors.card : ℝ) ^ k_c) * (1 + (a.natAbs : ℝ)) * P2_big) :=
          hcore.trans (le_mul_of_one_le_right (by positivity) hrest)
      _ = _ := by ring
  refine ⟨x₀, hx₀16, ?_⟩
  intro x Q K L M hx hQ _hc1_le hc2_le hK hL hM hQ_ub η β hη hβ L₁ L₂ hL1 hL2 hmain
  have hxb : x_b ≤ x := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hx
  have hxl1' : (Real.log x + 1) ^ (C_sm : ℝ) ≤ x ^ (ε / 4) :=
    hxl1 x ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hx)
  have hxl2' : (Real.log x + 1) ^ ((2 * D_cut + E_log + A_nat + 10 : ℕ) : ℝ) ≤ x ^ (ε / 100) :=
    hxl2 x ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hx)
  have hxy0' : y0Param x ≤ x ^ (ε / 100) :=
    hxy0 x ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hx)
  have hxc1' : C_big ≤ x ^ (ε / 200) :=
    hxc1 x ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hx)
  have hxc2' : 1000 * (1 + c₂ + (a.natAbs : ℝ)) ≤ x ^ (ε / 4) :=
    hxc2 x ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hx)
  have hx1000 : 1000 ≤ x := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hx
  have hxl0 : x_l0 ≤ x := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hx
  have hxpos : 0 < x := by linarith only [hx1000]
  have hlogx_ge : 100 + 10 * (1 + Real.log (24 * c₂ + 2 + (a.natAbs : ℝ)) + 1) + 200 * (C_big + 1) + 10 * (C_sm : ℝ) ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hxl0; rwa [Real.log_exp] at this
  have hlog24_nn : 0 ≤ Real.log (24 * c₂ + 2 + (a.natAbs : ℝ)) :=
    Real.log_nonneg (by have : (0 : ℝ) ≤ (a.natAbs : ℝ) := Nat.cast_nonneg _; linarith only [hc₂, this])
  have hlogx_ge100 : 100 ≤ Real.log x := by
    have hCsm_nn : (0 : ℝ) ≤ (C_sm : ℝ) := Nat.cast_nonneg _
    linarith only [hlogx_ge, hlog24_nn, hCbig_ge1, hCsm_nn]
  have hlogx_pos : 0 < Real.log x := by linarith only [hlogx_ge100]
  set L_x : ℝ := Real.log x + 1
  have hLx_ge100 : 100 ≤ L_x := by dsimp only [L_x]; linarith only [hlogx_ge100]
  have hLx_pos : 0 < L_x := by linarith only [hLx_ge100]
  have h200C_le_Lx : 200 * C_big ≤ L_x := by
    have hCsm_nn : (0 : ℝ) ≤ (C_sm : ℝ) := Nat.cast_nonneg _
    dsimp only [L_x]; linarith only [hlogx_ge, hlog24_nn, hCbig_ge1, hCsm_nn]
  have hCsm_le_logx : (C_sm : ℝ) ≤ Real.log x := by
    have hCsm_nn : (0 : ℝ) ≤ (C_sm : ℝ) := Nat.cast_nonneg _
    linarith only [hlogx_ge, hlog24_nn, hCbig_ge1, hCsm_nn]
  have hlogA_le : (Real.log x) ^ A ≤ L_x ^ A_nat := by
    have h1 : (Real.log x) ^ A ≤ (Real.log x) ^ (A_nat : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogx_ge100])
        (by rw [hAnat_eq]; push_cast; linarith only [Nat.le_ceil A])
    rw [Real.rpow_natCast] at h1
    exact h1.trans (pow_le_pow_left₀ hlogx_pos.le (by dsimp only [L_x]; linarith only) A_nat)

  have hKpos : 0 < K := by linarith only [hK]
  have hLpos : 0 < L := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos ε) hL
  have hMpos : 0 < M := by linarith only [hM]
  have hxeps_ge : 1000 * (1 + c₂ + (a.natAbs : ℝ)) ≤ x ^ ε :=
    hxc2'.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx1000]) (by linarith only [hε]))
  have hKhalf := hK
  have hL_ge100 : 100 ≤ L := by have : (0 : ℝ) ≤ (a.natAbs : ℝ) := Nat.cast_nonneg _; linarith only [hxeps_ge, hL, hc₂, this]
  have hMhalf := hM

  let X_ub : ℕ := ⌊12 * c₂ * x⌋₊ + 1
  have hXub1 : 1 ≤ X_ub := by dsimp only [X_ub]; omega
  have hXub_le : (X_ub : ℝ) ≤ 13 * c₂ * x := by
    have hfl : ((⌊12 * c₂ * x⌋₊ : ℕ) : ℝ) ≤ 12 * c₂ * x := Nat.floor_le (by positivity)
    have hKL1 : (2 : ℝ) ≤ K * L := by nlinarith only [hKhalf, hL_ge100]
    have h1le : (1 : ℝ) ≤ c₂ * x := le_trans (by nlinarith only [hKL1, hMhalf]) hc2_le
    dsimp only [X_ub]; push_cast; linarith only [hfl, h1le]
  have hprod_le_Xub : ∀ k ∈ dyadicIoc K, ∀ m ∈ dyadicIoc M, ∀ ℓ ∈ Finset.Icc 1 ⌊3 * L⌋₊,
      1 ≤ k * m * ℓ ∧ k * m * ℓ ≤ X_ub := by
    intro k hk m hm ℓ hℓ
    have hk1 : 1 ≤ k := by have := (mem_Ioc.mp hk).1; omega
    have hm1 : 1 ≤ m := by have := (mem_Ioc.mp hm).1; omega
    have hℓ1 : 1 ≤ ℓ := (mem_Icc.mp hℓ).1
    refine ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), ?_⟩
    have hkR : (k : ℝ) ≤ 2 * K := (Nat.cast_le.mpr (mem_Ioc.mp hk).2).trans (Nat.floor_le (by positivity))
    have hmR : (m : ℝ) ≤ 2 * M := (Nat.cast_le.mpr (mem_Ioc.mp hm).2).trans (Nat.floor_le (by positivity))
    have hℓR : (ℓ : ℝ) ≤ 3 * L := (Nat.cast_le.mpr (mem_Icc.mp hℓ).2).trans (Nat.floor_le (by positivity))
    have hmulR : ((k * m * ℓ : ℕ) : ℝ) ≤ 12 * c₂ * x := by
      push_cast
      calc (k : ℝ) * (m : ℝ) * (ℓ : ℝ) ≤ (2 * K) * (2 * M) * (3 * L) :=
            mul_le_mul (mul_le_mul hkR hmR (Nat.cast_nonneg _) (by positivity)) hℓR (Nat.cast_nonneg _) (by positivity)
        _ = 12 * (K * L * M) := by ring
        _ ≤ 12 * c₂ * x := by linarith only [hc2_le]
    exact (Nat.le_floor hmulR).trans (by dsimp only [X_ub]; omega)
  have hL12_sub : Finset.Icc L₁ L₂ ⊆ Finset.Icc 1 ⌊3 * L⌋₊ := fun ℓ hℓ => by
    obtain ⟨h1, h2⟩ := mem_Icc.mp hℓ
    have hLfl : 1 ≤ ⌊L⌋₊ := Nat.le_floor (by rw [Nat.cast_one]; linarith only [hL_ge100])
    have h23 : ⌊2 * L⌋₊ ≤ ⌊3 * L⌋₊ := Nat.floor_mono (by linarith only [hLpos])
    exact mem_Icc.mpr ⟨by omega, h2.trans (hL2.trans h23)⟩

  have hM_le : ((X_ub + a.natAbs : ℕ) : ℝ) ≤ (14 * c₂ + (a.natAbs : ℝ)) * x := by
    have h1 : (a.natAbs : ℝ) ≤ (a.natAbs : ℝ) * x := le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith only [hx1000])
    push_cast; linarith only [hXub_le, h1, hc₂, hx1000]
  have hlogM_le : Real.log ((X_ub + a.natAbs : ℕ) : ℝ) + 1 ≤ 2 * L_x := by
    have h1 := Real.log_le_log (by exact_mod_cast (show 0 < X_ub + a.natAbs by omega)) hM_le
    rw [Real.log_mul (by positivity) hxpos.ne'] at h1
    have h2 := Real.log_le_log (by positivity : (0 : ℝ) < 14 * c₂ + (a.natAbs : ℝ)) (by linarith only [hc₂] :
      14 * c₂ + (a.natAbs : ℝ) ≤ 24 * c₂ + 2 + (a.natAbs : ℝ))
    have hCsm_nn : (0 : ℝ) ≤ (C_sm : ℝ) := Nat.cast_nonneg _
    dsimp only [L_x]; linarith only [h1, h2, hlogx_ge, hlog24_nn, hCbig_ge1, hCsm_nn]
  have hlog2Q_le : Real.log (2 * Q) + 1 ≤ 2 * L_x := by
    have hx1 : x ^ (1 - 2 * ε) ≤ x :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx1000]) (by linarith only [hε])).trans_eq (Real.rpow_one x)
    have hQ2x : 2 * Q ≤ (24 * c₂ + 2 + (a.natAbs : ℝ)) * x := by
      have ha_nn : (0 : ℝ) ≤ (a.natAbs : ℝ) := Nat.cast_nonneg _
      nlinarith only [hQ_ub, hx1, hc₂, hx1000, ha_nn]
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < 2 * Q) hQ2x
    rw [Real.log_mul (by positivity) hxpos.ne'] at h1
    have hCsm_nn : (0 : ℝ) ≤ (C_sm : ℝ) := Nat.cast_nonneg _
    dsimp only [L_x]; linarith only [h1, hlogx_ge, hlog24_nn, hCbig_ge1, hCsm_nn]
  have hlog2K_le : Real.log (2 * K) + 1 ≤ 2 * L_x := by
    have hLM1 : (1 : ℝ) ≤ L * M := by nlinarith only [hL_ge100, hMhalf]
    have hKx : K ≤ c₂ * x := by nlinarith only [hc2_le, hLM1, hKpos]
    have hK2x : 2 * K ≤ (24 * c₂ + 2 + (a.natAbs : ℝ)) * x := by
      have ha_nn : (0 : ℝ) ≤ (a.natAbs : ℝ) := Nat.cast_nonneg _
      nlinarith only [hKx, hc₂, hx1000, ha_nn]
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < 2 * K) hK2x
    rw [Real.log_mul (by positivity) hxpos.ne'] at h1
    have hCsm_nn : (0 : ℝ) ≤ (C_sm : ℝ) := Nat.cast_nonneg _
    dsimp only [L_x]; linarith only [h1, hlogx_ge, hlog24_nn, hCbig_ge1, hCsm_nn]
  have hlog2M_le : Real.log (2 * M) + 1 ≤ 2 * L_x := by
    have hKL1 : (1 : ℝ) ≤ K * L := by nlinarith only [hKhalf, hL_ge100]
    have hMx : M ≤ c₂ * x := by nlinarith only [hc2_le, hKL1, hMpos]
    have hM2x : 2 * M ≤ (24 * c₂ + 2 + (a.natAbs : ℝ)) * x := by
      have ha_nn : (0 : ℝ) ≤ (a.natAbs : ℝ) := Nat.cast_nonneg _
      nlinarith only [hMx, hc₂, hx1000, ha_nn]
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < 2 * M) hM2x
    rw [Real.log_mul (by positivity) hxpos.ne'] at h1
    have hCsm_nn : (0 : ℝ) ≤ (C_sm : ℝ) := Nat.cast_nonneg _
    dsimp only [L_x]; linarith only [h1, hlogx_ge, hlog24_nn, hCbig_ge1, hCsm_nn]
  have hxl2_nat : L_x ^ (2 * D_cut + A_nat) ≤ x ^ (ε / 100) :=
    (pow_le_pow_right₀ (n := 2 * D_cut + E_log + A_nat + 10) (by linarith only [hLx_ge100]) (by omega)).trans
      (by simpa only [Real.rpow_natCast] using hxl2')
  have hkill0 : ∀ (f : ℕ → ℂ),
      (∀ n ∈ Finset.Icc 1 X_ub, ‖f n‖ ≤ 1 * (n.divisors.card : ℝ) ^ k_c) →
      (∑ n ∈ Finset.Icc 1 X_ub, ‖f n‖) ≤ C_big * x / L_x ^ (2 * A_nat + 2 * E_log + 2 * 0 + 10) →
      (∑ q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs),
        ‖∑ n ∈ Finset.Icc 1 X_ub, f n * apWeightC a q n‖) ≤ x / (5 * (Real.log x) ^ A) := fun f hpt hl1 =>
    ap_l1_kill_helper a hε hA hc₂ hXub1 hx1000 hQ hQ_ub (by rw [hElog_eq]) (Nat.zero_le D_cut)
      hCbig_ge1 hCbig_tau hCbig_M hCbig_2pow hM_le hlogM_le hlog2Q_le h200C_le_Lx hlogA_le
      hxl2_nat hxc1' f zero_le_one (by norm_num) hpt hl1
  have hkillD : ∀ (f : ℕ → ℂ),
      (∀ n ∈ Finset.Icc 1 X_ub, ‖f n‖ ≤ (2 * (L_x ^ D_cut) ^ 2) * (n.divisors.card : ℝ) ^ k_c) →
      (∑ n ∈ Finset.Icc 1 X_ub, ‖f n‖) ≤ C_big * x / L_x ^ (2 * A_nat + 2 * E_log + 2 * D_cut + 10) →
      (∑ q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs),
        ‖∑ n ∈ Finset.Icc 1 X_ub, f n * apWeightC a q n‖) ≤ x / (5 * (Real.log x) ^ A) := fun f hpt hl1 =>
    ap_l1_kill_helper a hε hA hc₂ hXub1 hx1000 hQ hQ_ub (by rw [hElog_eq]) le_rfl
      hCbig_ge1 hCbig_tau hCbig_M hCbig_2pow hM_le hlogM_le hlog2Q_le h200C_le_Lx hlogA_le
      hxl2_nat hxc1' f (by positivity) (le_of_eq (by rw [← pow_mul, mul_comm D_cut 2])) hpt hl1

  have hη_b0 : ∀ k ∈ dyadicIoc K, ‖η k‖ ≤ (k.divisors.card : ℝ) ^ b₀ := fun k hk => by
    have hk1 : 1 ≤ k := by have := (mem_Ioc.mp hk).1; omega
    have htau1 : (1 : ℝ) ≤ (k.divisors.card : ℝ) := by
      exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd k, by omega⟩⟩)
    exact (hη k hk1).trans ((Real.rpow_le_rpow_of_exponent_le htau1 (Nat.le_ceil B₀)).trans_eq (Real.rpow_natCast _ _))
  have hβ_b0 : ∀ m ∈ dyadicIoc M, ‖β m‖ ≤ (m.divisors.card : ℝ) ^ b₀ := fun m hm => by
    have hm1 : 1 ≤ m := by have := (mem_Ioc.mp hm).1; omega
    have htau1 : (1 : ℝ) ≤ (m.divisors.card : ℝ) := by
      exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd m, by omega⟩⟩)
    exact (hβ m hm1).trans ((Real.rpow_le_rpow_of_exponent_le htau1 (Nat.le_ceil B₀)).trans_eq (Real.rpow_natCast _ _))

  let QF := (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs)
  let T : ℝ := L_x ^ D_cut
  have hTpos : 0 < T := by dsimp only [T]; positivity
  let ηt : ℕ → ℂ := truncSeq T η
  let βt : ℕ → ℂ := truncSeq T β
  let w_rough (ℓ : ℕ) : ℂ := if ℓ ∈ Finset.Icc L₁ L₂ ∧ roughEdge strict (z0Param x) ℓ then 1 else 0
  have hηt_bd : ∀ k ∈ dyadicIoc K, ‖ηt k‖ ≤ T := fun k _ => norm_truncSeq_le hTpos.le η k
  have hβt_bd : ∀ m ∈ dyadicIoc M, ‖βt m‖ ≤ T := fun m _ => norm_truncSeq_le hTpos.le β m
  have htri1 := stage1_trunc_step_le strict a (by rw [hkc_eq]; omega) hDcut_eq hxpos hLx_ge100
    hKhalf hL_ge100 hMhalf hc2_le hCbig_12 hlog2K_le hlog2M_le hL12_sub hprod_le_Xub hkill0 η β hη_b0 hβ_b0

  let Δ_L : ℝ := L / L_x ^ C_sm
  have hΔ_ge1 : 1 ≤ Δ_L := by
    dsimp only [Δ_L]; rw [one_le_div (by positivity)]
    have h1 : L_x ^ C_sm ≤ x ^ (ε / 4) := by simpa only [Real.rpow_natCast] using hxl1'
    have h2 : x ^ (ε / 4) ≤ x ^ ε := Real.rpow_le_rpow_of_exponent_le (by linarith only [hx1000]) (by linarith only [hε])
    exact h1.trans (h2.trans hL)
  obtain ⟨lamP, lamM, hsuppP, hsuppM, hbd_lam, hdiff_nn, hrough_eq, hnrough_bd, hbrun_sum⟩ := hbrun x hxb
  have htri2 := stage1_smooth_brun_combine strict a (by rw [hkc_eq]; omega) hCsm_eq hε hc₂ hCb_pos
    hxpos hlogx_ge100 hCsm_le_logx hKpos hLpos hMpos hc2_le hCbig_ge100 hCbig_100 rfl hΔ_ge1
    hlogA_le hxl2_nat hxc1' hxy0' hprod_le_Xub hkillD ηt βt hηt_bd hβt_bd
    lamP lamM hsuppP hsuppM hbd_lam hdiff_nn hrough_eq hnrough_bd hbrun_sum hmain
  have h5 : 2 * (x / (5 * (Real.log x) ^ A)) + 3 * (x / (5 * (Real.log x) ^ A)) = x / (Real.log x) ^ A := by ring
  dsimp only at htri1 htri2
  linarith only [htri1, htri2, h5]

set_option maxHeartbeats 400000 in
lemma apWeightC_mul_eq_zero_of_not_coprime {a : ℤ} {q u ℓ : ℕ}
    (hqa : Nat.Coprime q a.natAbs) (hnu : ¬ Nat.Coprime u q) :
    apWeightC a q (u * ℓ) = 0 := by
  unfold apWeightC apWeightR
  have hncop : ¬ Nat.Coprime (u * ℓ) q := fun h => hnu (Nat.coprime_mul_iff_left.mp h).1
  have hndvd : ¬ ((q : ℤ) ∣ ((u * ℓ : ℕ) : ℤ) - a) := by
    intro hdvd
    let g := Nat.gcd u q
    have hg_ne1 : g ≠ 1 := hnu
    have hgu : g ∣ u := Nat.gcd_dvd_left u q
    have hgq : g ∣ q := Nat.gcd_dvd_right u q
    have hgul : (g : ℤ) ∣ ((u * ℓ : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr (hgu.trans (dvd_mul_right u ℓ))
    have hgsub : (g : ℤ) ∣ ((u * ℓ : ℕ) : ℤ) - a := (Int.natCast_dvd_natCast.mpr hgq).trans hdvd
    have hgaZ : (g : ℤ) ∣ a := by
      have := dvd_sub hgul hgsub; rwa [sub_sub_cancel] at this
    have hga : g ∣ a.natAbs := Int.natCast_dvd.mp hgaZ
    exact hg_ne1 (Nat.dvd_one.mp (hqa.gcd_eq_one ▸ Nat.dvd_gcd hgq hga))
  simp only [hncop, hndvd, ↓reduceIte, sub_self, Complex.ofReal_zero]

set_option maxHeartbeats 700000 in
lemma dvd_mul_sub_iff_mod_eq {a : ℤ} {q u ℓ : ℕ} (hq : 1 ≤ q) (huq : Nat.Coprime u q) :
    let : NeZero q := ⟨by omega⟩
    let r₀ : ℕ := ((a : ZMod q) * (u : ZMod q)⁻¹).val
    (((q : ℤ) ∣ ((u * ℓ : ℕ) : ℤ) - a) ↔ ℓ % q = r₀) ∧ r₀ < q := by
  let : NeZero q := ⟨by omega⟩
  set r₀ : ℕ := ((a : ZMod q) * (u : ZMod q)⁻¹).val
  have hr₀ : r₀ < q := ZMod.val_lt _
  refine ⟨?_, hr₀⟩
  have hu_unit : IsUnit (u : ZMod q) := (ZMod.isUnit_iff_coprime u q).mpr huq
  have h1 : ((q : ℤ) ∣ ((u * ℓ : ℕ) : ℤ) - a) ↔ (((u * ℓ : ℕ) : ℤ) : ZMod q) = (a : ZMod q) := by
    rw [eq_comm, ZMod.intCast_eq_intCast_iff_dvd_sub]
  rw [h1, Int.cast_natCast, Nat.cast_mul]
  have h2 : (u : ZMod q) * (ℓ : ZMod q) = (a : ZMod q) ↔ (ℓ : ZMod q) = (a : ZMod q) * (u : ZMod q)⁻¹ := by
    constructor
    · intro h
      calc (ℓ : ZMod q) = ((u : ZMod q) * (ℓ : ZMod q)) * (u : ZMod q)⁻¹ := by
            rw [mul_comm (u : ZMod q), mul_assoc, ZMod.mul_inv_of_unit _ hu_unit, mul_one]
        _ = (a : ZMod q) * (u : ZMod q)⁻¹ := by rw [h]
    · intro h
      calc (u : ZMod q) * (ℓ : ZMod q) = (u : ZMod q) * ((a : ZMod q) * (u : ZMod q)⁻¹) := by rw [h]
        _ = (a : ZMod q) * ((u : ZMod q) * (u : ZMod q)⁻¹) := by ring
        _ = (a : ZMod q) := by rw [ZMod.mul_inv_of_unit _ hu_unit, mul_one]
  rw [h2, ← ZMod.natCast_zmod_val ((a : ZMod q) * (u : ZMod q)⁻¹), ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt hr₀]

end
end MaynardReduction.TripleSmooth
