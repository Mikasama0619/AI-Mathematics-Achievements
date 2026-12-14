import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleCenter
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleBDH

/-
Section 18. Resolve the remaining quadratic term: remove the small-gap
and noncoprime rows, apply the private Poisson estimate on the good rows,
identify the discrepancy variance on each full level and sum it by the
convolution BDH theorem. Adapted from TripleRoughDispersionPart3 of Goldbach
commit 10ed3398bc0117481174ea2782e043bb1e15d31a by Meredith2328.
-/
namespace MaynardReduction.TripleDispersion
open Finset Filter Complex
open TripleBDH (SiegelWalfiszAt trilinear_conv_bdh)
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma count_cong_gap_le {s n₁ : ℕ} {Δ : ℝ} (hs : 1 ≤ s) (hΔ : 0 ≤ Δ) (I : Finset ℕ) :
    ((I.filter (fun n₂ : ℕ => ((s : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ |(n₁ : ℝ) - (n₂ : ℝ)| < Δ)).card : ℝ) ≤
      2 * Δ / (s : ℝ) + 1 := by
  set K : ℕ := ⌊Δ / (s : ℝ)⌋₊
  have hspos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hsub : I.filter (fun n₂ : ℕ => ((s : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ |(n₁ : ℝ) - (n₂ : ℝ)| < Δ) ⊆
      (Finset.Icc (-(K : ℤ)) (K : ℤ)).image (fun k : ℤ => ((n₁ : ℤ) - k * (s : ℤ)).toNat) := by
    intro n₂ hn₂
    obtain ⟨_, hdvd, hgap⟩ := Finset.mem_filter.mp hn₂
    obtain ⟨k, hk⟩ := hdvd
    have hk_abs : |(k : ℝ)| < Δ / (s : ℝ) := by
      have h1 : (n₁ : ℝ) - (n₂ : ℝ) = (s : ℝ) * (k : ℝ) := by exact_mod_cast hk
      rw [h1, abs_mul, abs_of_pos hspos] at hgap
      exact (lt_div_iff₀ hspos).mpr (by linarith)
    have hk_le : k.natAbs ≤ K := by
      apply Nat.le_floor
      have : (k.natAbs : ℝ) = |(k : ℝ)| := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
      linarith
    refine Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    have h2 : (n₁ : ℤ) - k * (s : ℤ) = (n₂ : ℤ) := by linarith
    rw [h2]; exact Int.toNat_natCast n₂
  have hcard : (Finset.Icc (-(K : ℤ)) (K : ℤ)).card = 2 * K + 1 := by
    rw [Int.card_Icc]; omega
  calc ((I.filter _).card : ℝ)
      ≤ ((Finset.Icc (-(K : ℤ)) (K : ℤ)).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
    _ = 2 * (K : ℝ) + 1 := by rw [hcard]; push_cast; ring
    _ ≤ 2 * (Δ / (s : ℝ)) + 1 := by linarith [Nat.floor_le (div_nonneg hΔ hspos.le)]
    _ = 2 * Δ / (s : ℝ) + 1 := by ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma count_cong_not_coprime_le {s n₁ : ℕ} {z KL : ℝ} (hs : 1 ≤ s) (hz : 0 < z) (hKL : 1 ≤ KL)
    (hrough : IsRoughGt z n₁) (hns : Nat.Coprime n₁ s) (hn1 : n₁ ∈ Finset.Ioc ⌊KL⌋₊ ⌊4 * KL⌋₊) :
    (((Finset.Ioc ⌊KL⌋₊ ⌊4 * KL⌋₊).filter (fun n₂ : ℕ => ((s : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ ¬ Nat.Coprime n₁ n₂)).card : ℝ) ≤
      (n₁.divisors.card : ℝ) * (8 * KL / (z * (s : ℝ)) + 1) := by
  have hn1_pos : 1 ≤ n₁ := by have := (Finset.mem_Ioc.mp hn1).1; have : 1 ≤ ⌊KL⌋₊ := Nat.le_floor (by norm_cast); omega
  have hspos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  set I := Finset.Ioc ⌊KL⌋₊ ⌊4 * KL⌋₊
  have hsub : I.filter (fun n₂ : ℕ => ((s : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ ¬ Nat.Coprime n₁ n₂) ⊆
      n₁.primeFactors.biUnion (fun p =>
        I.filter (fun n₂ : ℕ => (((p * s : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ))) ∧ |(n₁ : ℝ) - (n₂ : ℝ)| < 4 * KL)) := by
    intro n₂ hn₂
    obtain ⟨hn2I, hsdvd, hncop⟩ := Finset.mem_filter.mp hn₂
    have hgt1 : 1 < Nat.gcd n₁ n₂ := by
      have hpos := Nat.gcd_pos_of_pos_left n₂ hn1_pos
      exact lt_of_le_of_ne hpos (Ne.symm hncop)
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.gcd n₁ n₂ ≠ 1)
    have hpn1 : p ∣ n₁ := hpdvd.trans (Nat.gcd_dvd_left n₁ n₂)
    have hpn2 : p ∣ n₂ := hpdvd.trans (Nat.gcd_dvd_right n₁ n₂)
    have hps_cop : Nat.Coprime p s := hns.coprime_dvd_left hpn1
    have hp_diff : (p : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) := dvd_sub (by exact_mod_cast hpn1) (by exact_mod_cast hpn2)
    have hps_dvd : ((p * s : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) := by
      push_cast
      have hcopZ : IsCoprime (p : ℤ) (s : ℤ) :=
        Int.isCoprime_iff_gcd_eq_one.mpr (by simpa using hps_cop.gcd_eq_one)
      exact hcopZ.mul_dvd hp_diff hsdvd
    have hgap : |(n₁ : ℝ) - (n₂ : ℝ)| < 4 * KL := by
      have hn1_le : (n₁ : ℝ) ≤ 4 * KL := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hn1).2).trans (Nat.floor_le (by positivity))
      have hn2_le : (n₂ : ℝ) ≤ 4 * KL := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hn2I).2).trans (Nat.floor_le (by positivity))
      have hn1_gt : 0 < (n₁ : ℝ) := by exact_mod_cast hn1_pos
      have hn2_gt : 0 < (n₂ : ℝ) := by
        have := (Finset.mem_Ioc.mp hn2I).1; have : 1 ≤ ⌊KL⌋₊ := Nat.le_floor (by norm_cast); exact_mod_cast (by omega : 0 < n₂)
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    exact Finset.mem_biUnion.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpn1, by omega⟩,
      Finset.mem_filter.mpr ⟨hn2I, hps_dvd, hgap⟩⟩
  have hpf_le : (n₁.primeFactors.card : ℝ) ≤ (n₁.divisors.card : ℝ) := by
    exact_mod_cast Finset.card_le_card (fun p hp => Nat.mem_divisors.mpr ⟨Nat.dvd_of_mem_primeFactors hp, by omega⟩)
  calc ((I.filter _).card : ℝ)
      ≤ ∑ p ∈ n₁.primeFactors,
          ((I.filter (fun n₂ : ℕ => (((p * s : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ))) ∧ |(n₁ : ℝ) - (n₂ : ℝ)| < 4 * KL)).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ n₁.primeFactors, (8 * KL / (z * (s : ℝ)) + 1) := by
        apply Finset.sum_le_sum; intro p hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hp_gt : z < (p : ℝ) := hrough p hpp (Nat.dvd_of_mem_primeFactors hp)
        have hcnt := count_cong_gap_le (s := p * s) (n₁ := n₁) (Δ := 4 * KL) (Nat.mul_pos hpp.one_le hs) (by positivity) I
        refine hcnt.trans ?_
        have hps_ge : z * (s : ℝ) ≤ ((p * s : ℕ) : ℝ) := by push_cast; exact mul_le_mul_of_nonneg_right hp_gt.le hspos.le
        have h1 : 2 * (4 * KL) / ((p * s : ℕ) : ℝ) ≤ 8 * KL / (z * (s : ℝ)) :=
          (div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 2 * (4 * KL)) (mul_pos hz hspos) hps_ge).trans_eq (by ring)
        linarith
    _ = (n₁.primeFactors.card : ℝ) * (8 * KL / (z * (s : ℝ)) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n₁.divisors.card : ℝ) * (8 * KL / (z * (s : ℝ)) + 1) := mul_le_mul_of_nonneg_right hpf_le (by positivity)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma dispersion_S3_mt_eq_variance {s : ℕ} (hs : 1 ≤ s) (I : Finset ℕ) (α : ℕ → ℂ) :
    (∑ n₁ ∈ I.filter (fun n => Nat.Coprime n s),
        ∑ n₂ ∈ I.filter (fun n₂ => Nat.Coprime n₂ s ∧ ((s : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ))),
          α n₁ * star (α n₂)) -
      ((1 / (s.totient : ℝ) : ℝ) : ℂ) * ((‖∑ n ∈ I.filter (fun n => Nat.Coprime n s), α n‖ ^ 2 : ℝ) : ℂ) =
    ((∑ b ∈ (Finset.range s).filter (fun b => Nat.Coprime b s),
        ‖∑ n ∈ I, α n * apWeightC (b : ℤ) s n‖ ^ 2 : ℝ) : ℂ) := by
  set Iq := I.filter (fun n => Nat.Coprime n s)
  set B := (Finset.range s).filter (fun b => Nat.Coprime b s)
  let X (b : ℕ) : ℂ := ∑ n ∈ Iq.filter (fun n => n % s = b), α n
  let Y : ℂ := ((1 / (s.totient : ℝ) : ℝ) : ℂ) * ∑ n ∈ Iq, α n
  have hmaps : ∀ n ∈ Iq, n % s ∈ B := by
    intro n hn
    have hcop := (Finset.mem_filter.mp hn).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt n hs), ?_⟩
    rw [Nat.coprime_iff_gcd_eq_one]
    have hrec := Nat.gcd_rec s n; rw [Nat.gcd_comm s n] at hrec
    have := hcop.gcd_eq_one; omega
  have hcardB : (B.card : ℂ) = (s.totient : ℂ) := by
    have : B.card = s.totient := by
      rw [Nat.totient_eq_card_coprime]
      apply congrArg Finset.card; ext b; simp only [B, Finset.mem_filter, Finset.mem_range, Nat.coprime_comm]
    exact_mod_cast this
  have hap : ∀ b ∈ B, (∑ n ∈ I, α n * apWeightC (b : ℤ) s n) = X b - Y := by
    intro b hb
    have hb_lt := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    have hb_cop := (Finset.mem_filter.mp hb).2
    have hsp : ∀ n ∈ I, α n * apWeightC (b : ℤ) s n =
        (if ((s : ℕ) : ℤ) ∣ ((n : ℤ) - (b : ℤ)) then α n else 0) -
          ((1 / (s.totient : ℝ) : ℝ) : ℂ) * (if Nat.Coprime n s then α n else 0) := by
      intro n _; unfold apWeightC apWeightR; split_ifs <;> push_cast <;> ring
    rw [Finset.sum_congr rfl hsp, Finset.sum_sub_distrib, ← Finset.mul_sum]
    congr 1
    · dsimp [X]; rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext n; simp only [Iq, Finset.mem_filter]
      constructor
      · rintro ⟨hnI, hdvd⟩
        have hmod : n % s = b := by
          rw [← Int.modEq_iff_dvd, Int.ModEq] at hdvd
          have hbm : (b : ℤ) % (s : ℤ) = (b : ℤ) := Int.emod_eq_of_lt (by omega) (by exact_mod_cast hb_lt)
          have h1 : ((n % s : ℕ) : ℤ) = (b : ℤ) := by rw [Int.natCast_emod, ← hbm, ← hdvd]
          exact Int.ofNat.inj h1
        have hnc : Nat.Coprime n s := by
          rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hmod]
          have hrec := Nat.gcd_rec s b; rw [Nat.gcd_comm s b] at hrec
          have := hb_cop.gcd_eq_one; omega
        exact ⟨⟨hnI, hnc⟩, hmod⟩
      · rintro ⟨⟨hnI, _⟩, hmod⟩
        refine ⟨hnI, ?_⟩
        rw [← Int.modEq_iff_dvd, Int.ModEq]
        have hbm : (b : ℤ) % (s : ℤ) = (b : ℤ) := Int.emod_eq_of_lt (by omega) (by exact_mod_cast hb_lt)
        rw [hbm, ← hmod, Int.natCast_emod]
    · dsimp [Y]; rw [← Finset.sum_filter]
  have hsumX : (∑ b ∈ B, X b) = ∑ n ∈ Iq, α n := Finset.sum_fiberwise_of_maps_to hmaps α
  have hsumX2 : (∑ b ∈ B, X b * star (X b)) =
      ∑ n₁ ∈ Iq, ∑ n₂ ∈ I.filter (fun n₂ => Nat.Coprime n₂ s ∧ ((s : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ))), α n₁ * star (α n₂) := by
    have hstep : ∀ b ∈ B, X b * star (X b) =
        ∑ n₁ ∈ Iq.filter (fun n => n % s = b),
          ∑ n₂ ∈ I.filter (fun n₂ => Nat.Coprime n₂ s ∧ ((s : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ))), α n₁ * star (α n₂) := by
      intro b _
      dsimp [X]; rw [map_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro n₁ hn₁
      have hn1b : n₁ % s = b := (Finset.mem_filter.mp hn₁).2
      rw [Finset.mul_sum]; refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext n₂; simp only [Iq, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hn2I, hnc⟩, hn2b⟩
        exact ⟨hn2I, hnc, by rw [← Int.modEq_iff_dvd, Int.ModEq, ← Int.natCast_emod, ← Int.natCast_emod, hn1b, hn2b]⟩
      · rintro ⟨hn2I, hnc, hdvd⟩
        rw [← Int.modEq_iff_dvd, Int.ModEq, ← Int.natCast_emod, ← Int.natCast_emod] at hdvd
        have : n₂ % s = n₁ % s := Int.ofNat.inj hdvd
        exact ⟨⟨hn2I, hnc⟩, by omega⟩
    rw [Finset.sum_congr rfl hstep]
    exact Finset.sum_fiberwise_of_maps_to hmaps _
  have hphi_ne : (s.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hs).ne'
  have hnormSq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := fun z => by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]; rfl
  rw [Complex.ofReal_sum]
  calc (∑ n₁ ∈ Iq, ∑ n₂ ∈ I.filter (fun n₂ => Nat.Coprime n₂ s ∧ ((s : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ))), α n₁ * star (α n₂)) -
        ((1 / (s.totient : ℝ) : ℝ) : ℂ) * ((‖∑ n ∈ Iq, α n‖ ^ 2 : ℝ) : ℂ)
      = (∑ b ∈ B, X b * star (X b)) -
          (∑ b ∈ B, X b) * star Y - Y * star (∑ b ∈ B, X b) + (B.card : ℂ) * (Y * star Y) := by
        rw [hsumX2, hsumX, hcardB, hnormSq]
        dsimp only [Y]
        have hst : star (((1 / (s.totient : ℝ) : ℝ) : ℂ) * ∑ n ∈ Iq, α n) =
            ((1 / (s.totient : ℝ) : ℝ) : ℂ) * star (∑ n ∈ Iq, α n) := by
          rw [Complex.star_def, map_mul, Complex.conj_ofReal]
        rw [hst]; push_cast; field_simp [hphi_ne]; ring
    _ = ∑ b ∈ B, (X b - Y) * star (X b - Y) := by
        have hstep : ∀ b ∈ B, (X b - Y) * star (X b - Y) =
            X b * star (X b) - X b * star Y - Y * star (X b) + Y * star Y := fun b _ => by
          rw [star_sub]; ring
        rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          ← Finset.sum_mul, ← Finset.mul_sum, ← star_sum, Finset.sum_const, nsmul_eq_mul]
    _ = ∑ b ∈ B, ((‖∑ n ∈ I, α n * apWeightC (b : ℤ) s n‖ ^ 2 : ℝ) : ℂ) := by
        apply Finset.sum_congr rfl; intro b hb; rw [hap b hb, hnormSq]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma bad_with_m_mn_sum_le
    (a : ℤ) {B₀ x K L M : ℝ} (hB₀ : 1 ≤ B₀) (hx : 16 ≤ x)
    (haKLM : 2 * (a.natAbs : ℝ) + 16 ≤ K * L * M)
    (hK1 : 1 ≤ K) (hL1 : 1 ≤ L) (hM1 : 1 ≤ M) (hKLx : K * L ≤ 2 * x) (hMx : M ≤ 2 * x)
    {α : ℕ → ℂ} (hα : DivisorBounded (2 * B₀ + 1) α) :
    (∑ m ∈ Finset.Icc 1 ⌊4 * M⌋₊, ∑ n₁ ∈ Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊,
        ‖α n₁‖ ^ 2 * (n₁.divisors.card : ℝ) *
          ((Int.natAbs ((m : ℤ) * (n₁ : ℤ) - a)).divisors.card : ℝ)) ≤
      32 * (K * L * M) * (10 * Real.log x) ^ (2 ^ (4 * ⌈2 * B₀ + 1⌉₊ + 2) + 10) := by
  let kB1 : ℕ := ⌈2 * B₀ + 1⌉₊
  let P_exp : ℕ := 2 ^ (4 * kB1 + 2) + 10
  set I := Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊
  have hxpos : 0 < x := by linarith
  have hlogx_gt1 : 1 < Real.log x := by
    have h1 : Real.exp 1 < 16 := by linarith [Real.exp_one_lt_d9]
    simpa using Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1 hx)
  have hKL1 : 1 ≤ K * L := one_le_mul_of_one_le_of_one_le hK1 hL1
  have h4KL1 : 1 ≤ ⌊4 * K * L⌋₊ := Nat.le_floor (by norm_cast; linarith)
  have h4M1 : 1 ≤ ⌊4 * M⌋₊ := Nat.le_floor (by norm_cast; linarith)
  have hsubI : I ⊆ Finset.Icc 1 ⌊4 * K * L⌋₊ := fun n hn => by
    have hfl1 : 1 ≤ ⌊K * L⌋₊ := Nat.le_floor (by norm_cast)
    exact Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hn).1; omega, (Finset.mem_Ioc.mp hn).2⟩
  have hcs : (∑ m ∈ Finset.Icc 1 ⌊4 * M⌋₊, ∑ n₁ ∈ I, (‖α n₁‖ ^ 2 * (n₁.divisors.card : ℝ)) *
        ((Int.natAbs ((m : ℤ) * (n₁ : ℤ) - a)).divisors.card : ℝ)) ^ 2 ≤
      (∑ m ∈ Finset.Icc 1 ⌊4 * M⌋₊, ∑ n₁ ∈ I, (‖α n₁‖ ^ 2 * (n₁.divisors.card : ℝ)) ^ 2) *
        (∑ m ∈ Finset.Icc 1 ⌊4 * M⌋₊, ∑ n₁ ∈ I, ((Int.natAbs ((m : ℤ) * (n₁ : ℤ) - a)).divisors.card : ℝ) ^ 2) := by
    rw [← Finset.sum_product', ← Finset.sum_product', ← Finset.sum_product']
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hlog4KL : Real.log (⌊4 * K * L⌋₊ : ℝ) + 1 ≤ 10 * Real.log x := by
    have h4KLx : (⌊4 * K * L⌋₊ : ℝ) ≤ 8 * x := (Nat.floor_le (by positivity)).trans (by linarith)
    have hlog8 : Real.log 8 ≤ 3 * Real.log x := by
      have h8x : (8 : ℝ) ≤ x ^ (3 : ℕ) :=
        (by norm_num : (8 : ℝ) ≤ 16 ^ 3).trans (pow_le_pow_left₀ (by norm_num) hx 3)
      have := Real.log_le_log (by norm_num) h8x; rw [Real.log_pow] at this; push_cast at this; linarith
    have h1 := Real.log_le_log (by exact_mod_cast h4KL1) h4KLx
    rw [Real.log_mul (by norm_num) hxpos.ne'] at h1; linarith
  have hsq1 : (∑ m ∈ Finset.Icc 1 ⌊4 * M⌋₊, ∑ n₁ ∈ I, (‖α n₁‖ ^ 2 * (n₁.divisors.card : ℝ)) ^ 2) ≤
      16 * (K * L * M) * (10 * Real.log x) ^ (2 ^ (4 * kB1 + 2)) := by
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hcardM : ((⌊4 * M⌋₊ + 1 - 1 : ℕ) : ℝ) ≤ 4 * M := by rw [Nat.add_sub_cancel]; exact Nat.floor_le (by linarith)
    have hα4 : (∑ n₁ ∈ I, (‖α n₁‖ ^ 2 * (n₁.divisors.card : ℝ)) ^ 2) ≤ 4 * K * L * (10 * Real.log x) ^ (2 ^ (4 * kB1 + 2)) := by
      calc _ ≤ ∑ n₁ ∈ Finset.Icc 1 ⌊4 * K * L⌋₊, (n₁.divisors.card : ℝ) ^ (4 * kB1 + 2) :=
            (Finset.sum_le_sum fun n₁ hn₁ => by
              have h1 := (hα n₁ (Finset.mem_Icc.mp (hsubI hn₁)).1).trans
                (divisors_rpow_le_pow_ceil (Finset.mem_Icc.mp (hsubI hn₁)).1 (by linarith))
              have h2 : ‖α n₁‖ ^ 2 * (n₁.divisors.card : ℝ) ≤ (n₁.divisors.card : ℝ) ^ (2 * kB1 + 1) := by
                have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
                rw [← pow_mul, mul_comm kB1 2] at hsq
                rw [pow_succ]; exact mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg _)
              calc (‖α n₁‖ ^ 2 * (n₁.divisors.card : ℝ)) ^ 2 ≤ ((n₁.divisors.card : ℝ) ^ (2 * kB1 + 1)) ^ 2 :=
                    pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) h2 2
                _ = _ := by rw [← pow_mul, show (2 * kB1 + 1) * 2 = 4 * kB1 + 2 by ring]).trans
              (Finset.sum_le_sum_of_subset_of_nonneg hsubI (fun _ _ _ => pow_nonneg (Nat.cast_nonneg _) _))
        _ ≤ (⌊4 * K * L⌋₊ : ℝ) * (Real.log (⌊4 * K * L⌋₊ : ℝ) + 1) ^ (2 ^ (4 * kB1 + 2)) :=
            sum_divisors_pow_le_log (4 * kB1 + 2) h4KL1
        _ ≤ 4 * K * L * (10 * Real.log x) ^ (2 ^ (4 * kB1 + 2)) :=
            mul_le_mul (Nat.floor_le (by linarith))
              (pow_le_pow_left₀ (by have := Real.log_nonneg (by exact_mod_cast h4KL1 : (1 : ℝ) ≤ ⌊4 * K * L⌋₊); linarith) hlog4KL _)
              (pow_nonneg (by have := Real.log_nonneg (by exact_mod_cast h4KL1 : (1 : ℝ) ≤ ⌊4 * K * L⌋₊); linarith) _)
              (by linarith)
    exact (mul_le_mul hcardM hα4 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by linarith)).trans_eq (by ring)
  have hsq2 : (∑ m ∈ Finset.Icc 1 ⌊4 * M⌋₊, ∑ n₁ ∈ I, ((Int.natAbs ((m : ℤ) * (n₁ : ℤ) - a)).divisors.card : ℝ) ^ 2) ≤
      34 * (K * L * M) * (10 * Real.log x) ^ 10 := by
    have hsub2 : (∑ m ∈ Finset.Icc 1 ⌊4 * M⌋₊, ∑ n₁ ∈ I, ((Int.natAbs ((m : ℤ) * (n₁ : ℤ) - a)).divisors.card : ℝ) ^ 2) ≤
        ∑ m ∈ Finset.Icc 1 ⌊4 * M⌋₊, ∑ n₁ ∈ Finset.Icc 1 ⌊4 * K * L⌋₊,
          ((Int.natAbs ((m : ℤ) * (n₁ : ℤ) - a)).divisors.card : ℝ) ^ 2 :=
      Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset_of_nonneg hsubI (fun _ _ _ => sq_nonneg _)
    have hY_le : ((⌊4 * M⌋₊ * ⌊4 * K * L⌋₊ + a.natAbs : ℕ) : ℝ) ≤ 17 * (K * L * M) := by
      push_cast
      have h1 : (⌊4 * M⌋₊ : ℝ) * (⌊4 * K * L⌋₊ : ℝ) ≤ (4 * M) * (4 * K * L) :=
        mul_le_mul (Nat.floor_le (by linarith)) (Nat.floor_le (by linarith)) (Nat.cast_nonneg _) (by linarith)
      linarith
    have hY_x : ((⌊4 * M⌋₊ * ⌊4 * K * L⌋₊ + a.natAbs : ℕ) : ℝ) ≤ 68 * x ^ 2 := by
      have : K * L * M ≤ 4 * x ^ 2 := (mul_le_mul hKLx hMx (by linarith) (by linarith)).trans_eq (by ring)
      linarith
    have hY_1 : (1 : ℝ) ≤ ((⌊4 * M⌋₊ * ⌊4 * K * L⌋₊ + a.natAbs : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ ⌊4 * M⌋₊ * ⌊4 * K * L⌋₊ + a.natAbs by have := Nat.mul_pos h4M1 h4KL1; omega)
    have hlogY : Real.log ((⌊4 * M⌋₊ * ⌊4 * K * L⌋₊ + a.natAbs : ℕ) : ℝ) + 1 ≤ 10 * Real.log x := by
      have h68 : (68 : ℝ) ≤ x ^ (2 : ℕ) :=
        (by norm_num : (68 : ℝ) ≤ 16 ^ 2).trans (pow_le_pow_left₀ (by norm_num) hx 2)
      have h68x : 68 * x ^ 2 ≤ x ^ (4 : ℕ) := by
        have := mul_le_mul_of_nonneg_right h68 (sq_nonneg x); linarith [show x ^ 2 * x ^ 2 = x ^ (4 : ℕ) by ring]
      have h1 := Real.log_le_log (by linarith) (hY_x.trans h68x)
      rw [Real.log_pow, Nat.cast_ofNat] at h1; linarith
    calc _ ≤ 2 * ((⌊4 * M⌋₊ * ⌊4 * K * L⌋₊ + a.natAbs : ℕ) : ℝ) *
            (Real.log ((⌊4 * M⌋₊ * ⌊4 * K * L⌋₊ + a.natAbs : ℕ) : ℝ) + 1) ^ 10 :=
          hsub2.trans (sum_shift_divisors_sq_le a h4M1 h4KL1)
      _ ≤ 2 * (17 * (K * L * M)) * (10 * Real.log x) ^ 10 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hY_le (by norm_num))
            (pow_le_pow_left₀ (by have := Real.log_nonneg hY_1; linarith) hlogY 10)
            (pow_nonneg (by have := Real.log_nonneg hY_1; linarith) 10)
            (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (mul_nonneg (by linarith) (by linarith))))
      _ = 34 * (K * L * M) * (10 * Real.log x) ^ 10 := by ring
  have hsq_all : (∑ m ∈ Finset.Icc 1 ⌊4 * M⌋₊, ∑ n₁ ∈ I, ‖α n₁‖ ^ 2 * (n₁.divisors.card : ℝ) *
        ((Int.natAbs ((m : ℤ) * (n₁ : ℤ) - a)).divisors.card : ℝ)) ^ 2 ≤
      (32 * (K * L * M) * (10 * Real.log x) ^ P_exp) ^ 2 := by
    have hge1 : (1 : ℝ) ≤ (10 * Real.log x) ^ P_exp := one_le_pow₀ (by linarith)
    have hpow2 : (10 * Real.log x) ^ (2 ^ (4 * kB1 + 2)) * (10 * Real.log x) ^ 10 ≤
        ((10 * Real.log x) ^ P_exp) ^ 2 := by
      rw [← pow_add, sq]; exact le_mul_of_one_le_right (pow_nonneg (by linarith) _) hge1
    calc _ ≤ (16 * (K * L * M) * (10 * Real.log x) ^ (2 ^ (4 * kB1 + 2))) *
            (34 * (K * L * M) * (10 * Real.log x) ^ 10) :=
          hcs.trans (mul_le_mul hsq1 hsq2 (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by linarith) (by linarith))) (pow_nonneg (by linarith) _)))
      _ = 544 * (K * L * M) ^ 2 * ((10 * Real.log x) ^ (2 ^ (4 * kB1 + 2)) * (10 * Real.log x) ^ 10) := by ring
      _ ≤ 1024 * (K * L * M) ^ 2 * ((10 * Real.log x) ^ P_exp) ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num : (544 : ℝ) ≤ 1024) (sq_nonneg _)) hpow2
            (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _))
            (mul_nonneg (by norm_num) (sq_nonneg _))
      _ = _ := by ring
  exact (sq_le_sq₀
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
    (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by linarith) (by linarith))) (pow_nonneg (by linarith) _))).mp hsq_all

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma bad_with_m_inner_le
    (a : ℤ) {x Q E K L M Δ : ℝ} (hx : 16 ≤ x)
    (hK1 : 1 ≤ K) (hL1 : 1 ≤ L) (hM1 : 1 ≤ M) (hQ1 : 1 ≤ Q) (hE1 : 1 ≤ E) (hΔ0 : 0 ≤ Δ)
    {α : ℕ → ℂ} (hrough : RoughSupported (z0Param x) α)
    {e q : ℕ} (he : e ∈ sqfreeDyadic E)
    (hq : q ∈ (Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs)) :
    ‖(bumpFun ((q : ℝ) / Q) : ℂ) *
      ∑ n₁ ∈ (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n₁ => Nat.Coprime n₁ (q * e)),
        ∑ n₂ ∈ (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n₂ =>
            Nat.Coprime n₂ (q * e) ∧ ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧
            ¬ (Nat.Coprime n₁ n₂ ∧ Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)|)),
          α n₁ * star (α n₂) *
            ∑ m ∈ (Finset.Icc 1 ⌊4 * M⌋₊).filter (fun m : ℕ => (q : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a)),
              bumpC ((m : ℝ) / M)‖ ≤
    (4 * Δ / (Q * E) + 16 * K * L / (z0Param x * Q * E) + 2) *
      ∑ n₁ ∈ Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊, ‖α n₁‖ ^ 2 * (n₁.divisors.card : ℝ) *
        ∑ _m ∈ (Finset.Icc 1 ⌊4 * M⌋₊).filter (fun m : ℕ => M / 2 < (m : ℝ) ∧ (q : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a)), (1 : ℝ) := by
  have hKL1 : 1 ≤ K * L := one_le_mul_of_one_le_of_one_le hK1 hL1
  have hQpos : 0 < Q := by linarith
  have hEpos : 0 < E := by linarith
  have hMpos : 0 < M := by linarith
  have hz0_ge1 : 1 ≤ z0Param x := z0Param_one_le hx
  have hz0_pos : 0 < z0Param x := by linarith
  set I := Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊
  set Bad : ℕ → ℕ → Prop := fun n₁ n₂ => ¬ (Nat.Coprime n₁ n₂ ∧ Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)|)
  have hBad_symm : ∀ n₁ n₂, Bad n₁ n₂ ↔ Bad n₂ n₁ := fun n₁ n₂ => by
    dsimp [Bad]; rw [Nat.coprime_comm, abs_sub_comm]
  have hm_bd : ∀ n₁ : ℕ, ‖∑ m ∈ (Finset.Icc 1 ⌊4 * M⌋₊).filter (fun m : ℕ => (q : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a)),
        bumpC ((m : ℝ) / M)‖ ≤
      ∑ m ∈ (Finset.Icc 1 ⌊4 * M⌋₊).filter (fun m : ℕ => M / 2 < (m : ℝ) ∧ (q : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a)), (1 : ℝ) := by
    intro n₁
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_filter, Finset.sum_filter]
    apply Finset.sum_le_sum; intro m _
    by_cases hd : (q : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a)
    · by_cases hm : M / 2 < (m : ℝ)
      · simp only [hd, hm, and_self, ↓reduceIte, bumpC, Complex.norm_real,
          Real.norm_of_nonneg (bumpFun_nonneg _)]
        exact bumpFun_le_one _
      · push Not at hm
        have h0 : bumpFun ((m : ℝ) / M) = 0 :=
          bumpFun_eq_zero_of_le ((div_le_iff₀ hMpos).mpr (by linarith))
        have hnot : ¬ (M / 2 < (m : ℝ)) := by linarith
        simp only [hd, hnot, false_and, ↓reduceIte, bumpC, h0, Complex.ofReal_zero, norm_zero, le_rfl]
    · simp only [hd, and_false, ↓reduceIte, le_rfl]
  by_cases hbq : bumpFun ((q : ℝ) / Q) = 0
  · rw [hbq, Complex.ofReal_zero, zero_mul, norm_zero]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => zero_le_one))
  · have hqlo : Q / 2 < (q : ℝ) := by
      by_contra hle; push Not at hle
      exact hbq (bumpFun_eq_zero_of_le ((div_le_iff₀ hQpos).mpr (by linarith)))
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
    have he1 : 1 ≤ e := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp he).1).1; omega
    have he_gt : E < (e : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one E) (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp he).1).1)
    have hqe_lo : Q * E / 2 ≤ ((q * e : ℕ) : ℝ) := by push_cast; nlinarith
    let C_m (n : ℕ) : ℝ := ∑ m ∈ (Finset.Icc 1 ⌊4 * M⌋₊).filter (fun m : ℕ => M / 2 < (m : ℝ) ∧ (q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a)), (1 : ℝ)
    have hCm_eq : ∀ n₁ n₂ : ℕ, ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) → C_m n₁ = C_m n₂ := by
      intro n₁ n₂ hdvd
      have hqd : (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) := (show (q : ℤ) ∣ ((q * e : ℕ) : ℤ) by exact_mod_cast dvd_mul_right q e).trans hdvd
      dsimp [C_m]; refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext m; simp only [Finset.mem_filter]; refine and_congr_right fun _ => and_congr_right fun _ => ?_
      have hdiff : (((m * n₁ : ℕ) : ℤ) - a) - (((m * n₂ : ℕ) : ℤ) - a) = (m : ℤ) * ((n₁ : ℤ) - (n₂ : ℤ)) := by push_cast; ring
      have hqdiff : (q : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) - (((m * n₂ : ℕ) : ℤ) - a) := by rw [hdiff]; exact dvd_mul_of_dvd_right hqd _
      exact ⟨fun h1 => by simpa using dvd_sub h1 hqdiff, fun h2 => by simpa using dvd_add h2 hqdiff⟩
    set Iq := I.filter (fun n => Nat.Coprime n (q * e))
    have htri : ‖(bumpFun ((q : ℝ) / Q) : ℂ) *
          ∑ n₁ ∈ Iq,
            ∑ n₂ ∈ I.filter (fun n₂ => Nat.Coprime n₂ (q * e) ∧ ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Bad n₁ n₂),
              α n₁ * star (α n₂) *
                ∑ m ∈ (Finset.Icc 1 ⌊4 * M⌋₊).filter (fun m : ℕ => (q : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a)),
                  bumpC ((m : ℝ) / M)‖ ≤
        ∑ n₁ ∈ Iq, ∑ n₂ ∈ Iq, if ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Bad n₁ n₂ then
          (‖α n₁‖ ^ 2 / 2 + ‖α n₂‖ ^ 2 / 2) * C_m n₁ else 0 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (bumpFun_nonneg _)]
      refine (mul_le_of_le_one_left (norm_nonneg _) (bumpFun_le_one _)).trans ?_
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n₁ _ => ?_)
      refine (norm_sum_le _ _).trans ?_
      have hfil : I.filter (fun n₂ => Nat.Coprime n₂ (q * e) ∧ ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Bad n₁ n₂) =
          Iq.filter (fun n₂ : ℕ => ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Bad n₁ n₂) := by
        ext n₂; simp only [Iq, Finset.mem_filter]; tauto
      rw [hfil, Finset.sum_filter]
      apply Finset.sum_le_sum; intro n₂ _
      split_ifs with h
      · rw [norm_mul, norm_mul, norm_star]
        have hamgm : ‖α n₁‖ * ‖α n₂‖ ≤ ‖α n₁‖ ^ 2 / 2 + ‖α n₂‖ ^ 2 / 2 := by nlinarith [sq_nonneg (‖α n₁‖ - ‖α n₂‖)]
        exact mul_le_mul hamgm (hm_bd n₁) (norm_nonneg _) (by positivity)
      · exact le_rfl
    have hsymm_eq : (∑ n₁ ∈ Iq, ∑ n₂ ∈ Iq, if ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Bad n₁ n₂ then
          (‖α n₁‖ ^ 2 / 2 + ‖α n₂‖ ^ 2 / 2) * C_m n₁ else 0) =
        ∑ n₁ ∈ Iq, ‖α n₁‖ ^ 2 * C_m n₁ *
          ((Iq.filter (fun n₂ : ℕ => ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Bad n₁ n₂)).card : ℝ) := by
      have hsp : ∀ n₁ ∈ Iq, (∑ n₂ ∈ Iq, if ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Bad n₁ n₂ then
            (‖α n₁‖ ^ 2 / 2 + ‖α n₂‖ ^ 2 / 2) * C_m n₁ else 0) =
          (∑ n₂ ∈ Iq, if ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Bad n₁ n₂ then ‖α n₁‖ ^ 2 / 2 * C_m n₁ else 0) +
          (∑ n₂ ∈ Iq, if ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Bad n₁ n₂ then ‖α n₂‖ ^ 2 / 2 * C_m n₁ else 0) := by
        intro n₁ _; rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro n₂ _; split_ifs <;> ring
      rw [Finset.sum_congr rfl hsp, Finset.sum_add_distrib]
      have hswap : (∑ n₁ ∈ Iq, ∑ n₂ ∈ Iq, if ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Bad n₁ n₂ then ‖α n₂‖ ^ 2 / 2 * C_m n₁ else 0) =
          ∑ n₁ ∈ Iq, ∑ n₂ ∈ Iq, if ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Bad n₁ n₂ then ‖α n₁‖ ^ 2 / 2 * C_m n₁ else 0 := by
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro n₁ _; apply Finset.sum_congr rfl; intro n₂ _
        have hiff : (((q * e : ℕ) : ℤ) ∣ ((n₂ : ℤ) - (n₁ : ℤ)) ∧ Bad n₂ n₁) ↔ (((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Bad n₁ n₂) := by
          rw [hBad_symm n₂ n₁, ← dvd_neg, neg_sub]
        by_cases hcond : ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Bad n₁ n₂
        · have hcond' : ((q * e : ℕ) : ℤ) ∣ ((n₂ : ℤ) - (n₁ : ℤ)) ∧ Bad n₂ n₁ := hiff.mpr hcond
          simp only [eq_true hcond, eq_true hcond', ↓reduceIte, hCm_eq n₂ n₁ hcond'.1]
        · have hcond' : ¬ (((q * e : ℕ) : ℤ) ∣ ((n₂ : ℤ) - (n₁ : ℤ)) ∧ Bad n₂ n₁) := mt hiff.mp hcond
          simp only [eq_false hcond, eq_false hcond', ↓reduceIte]
      rw [hswap, ← two_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro n₁ _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
    refine htri.trans (hsymm_eq.le.trans ?_)
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun n₁ hn₁ => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity))
    by_cases hα0 : α n₁ = 0
    · rw [hα0]; simp
    · have hn1I := (Finset.mem_filter.mp hn₁).1
      have hn1c := (Finset.mem_filter.mp hn₁).2
      have hn1_1 : 1 ≤ n₁ := by have := (Finset.mem_Ioc.mp hn1I).1; have : 1 ≤ ⌊K * L⌋₊ := Nat.le_floor (by norm_cast); omega
      have htau1 : (1 : ℝ) ≤ (n₁.divisors.card : ℝ) := by exact_mod_cast divisors_card_pos_of_pos hn1_1
      have hcnt : ((Iq.filter (fun n₂ : ℕ => ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Bad n₁ n₂)).card : ℝ) ≤
          (4 * Δ / (Q * E) + 16 * K * L / (z0Param x * Q * E) + 2) * (n₁.divisors.card : ℝ) := by
        have hsub : Iq.filter (fun n₂ : ℕ => ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Bad n₁ n₂) ⊆
            I.filter (fun n₂ : ℕ => ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ |(n₁ : ℝ) - (n₂ : ℝ)| < Δ) ∪
            I.filter (fun n₂ : ℕ => ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ ¬ Nat.Coprime n₁ n₂) := by
          intro n₂ hn₂
          obtain ⟨hn2Iq, hdvd, hbad⟩ := Finset.mem_filter.mp hn₂
          have hn2I := (Finset.mem_filter.mp hn2Iq).1
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
          by_cases hc : Nat.Coprime n₁ n₂
          · left; exact ⟨hn2I, hdvd, lt_of_not_ge (fun hge => hbad ⟨hc, hge⟩)⟩
          · right; exact ⟨hn2I, hdvd, hc⟩
        have h1 := count_cong_gap_le (s := q * e) (n₁ := n₁) (Nat.mul_pos hq1 he1) hΔ0 I
        have h4eq : 4 * (K * L) = 4 * K * L := by ring
        have h2 := count_cong_not_coprime_le (s := q * e) (KL := K * L) (Nat.mul_pos hq1 he1) hz0_pos hKL1
          (hrough n₁ hα0) hn1c (by dsimp only [I] at hn1I; rwa [h4eq])
        rw [h4eq] at h2
        change ((I.filter (fun n₂ : ℕ => ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ ¬ Nat.Coprime n₁ n₂)).card : ℝ) ≤ _ at h2
        have h1' : 2 * Δ / ((q * e : ℕ) : ℝ) + 1 ≤ 4 * Δ / (Q * E) + 1 := by
          have := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * Δ) (by positivity) hqe_lo
          linarith [show 2 * Δ / (Q * E / 2) = 4 * Δ / (Q * E) by ring]
        have h2' : 8 * (K * L) / (z0Param x * ((q * e : ℕ) : ℝ)) + 1 ≤ 16 * K * L / (z0Param x * Q * E) + 1 := by
          have hden : z0Param x * (Q * E / 2) ≤ z0Param x * ((q * e : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hqe_lo hz0_pos.le
          have := div_le_div_of_nonneg_left (by positivity : 0 ≤ 8 * (K * L)) (by positivity) hden
          linarith [show 8 * (K * L) / (z0Param x * (Q * E / 2)) = 16 * K * L / (z0Param x * Q * E) by ring]
        have hcard_u : ((Iq.filter (fun n₂ : ℕ => ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Bad n₁ n₂)).card : ℝ) ≤
            (4 * Δ / (Q * E) + 1) + (n₁.divisors.card : ℝ) * (16 * K * L / (z0Param x * Q * E) + 1) := by
          have hu : (Iq.filter (fun n₂ : ℕ => ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Bad n₁ n₂)).card ≤
              (I.filter (fun n₂ : ℕ => ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ |(n₁ : ℝ) - (n₂ : ℝ)| < Δ)).card +
              (I.filter (fun n₂ : ℕ => ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ ¬ Nat.Coprime n₁ n₂)).card :=
            (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          have huR : ((Iq.filter (fun n₂ : ℕ => ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Bad n₁ n₂)).card : ℝ) ≤
              ((I.filter (fun n₂ : ℕ => ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ |(n₁ : ℝ) - (n₂ : ℝ)| < Δ)).card : ℝ) +
              ((I.filter (fun n₂ : ℕ => ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ ¬ Nat.Coprime n₁ n₂)).card : ℝ) := by
            exact_mod_cast hu
          have h2b := h2.trans (mul_le_mul_of_nonneg_left h2' (Nat.cast_nonneg _))
          linarith
        have h1tau : 4 * Δ / (Q * E) + 1 ≤ (4 * Δ / (Q * E) + 1) * (n₁.divisors.card : ℝ) :=
          le_mul_of_one_le_right (by positivity) htau1
        linarith
      calc ‖α n₁‖ ^ 2 * C_m n₁ * ((Iq.filter _).card : ℝ)
          ≤ ‖α n₁‖ ^ 2 * C_m n₁ * ((4 * Δ / (Q * E) + 16 * K * L / (z0Param x * Q * E) + 2) * (n₁.divisors.card : ℝ)) :=
            mul_le_mul_of_nonneg_left hcnt (by positivity)
        _ = (4 * Δ / (Q * E) + 16 * K * L / (z0Param x * Q * E) + 2) * (‖α n₁‖ ^ 2 * (n₁.divisors.card : ℝ) * C_m n₁) := by ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma dispersion_S3_bad_with_m
    (a : ℤ) (A B₀ : ℝ) (hA : 0 < A) (hB₀ : 1 ≤ B₀) :
    ∃ C C_log C_Δ : ℝ, 0 < C ∧ 0 < C_log ∧ 0 < C_Δ ∧
      ∀ (x Q E K L M Δ : ℝ) (α : ℕ → ℂ),
        16 ≤ x → 2 * (a.natAbs : ℝ) + 16 ≤ K * L * M →
        1 ≤ K → 1 ≤ L → 1 ≤ M → K * L ≤ 2 * x → M ≤ 2 * x →
        1 ≤ Q → Q ≤ x → 1 ≤ E → E ≤ x →
        6 * Q * E ≤ K * L / (Real.log x) ^ C_log →
        0 ≤ Δ → Δ ≤ K * L / (Real.log x) ^ C_Δ →
        DivisorBounded (2 * B₀ + 1) α →
        RoughSupported (z0Param x) α →
        ‖∑ e ∈ sqfreeDyadic E,
          ∑ q ∈ (Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs),
            (bumpFun ((q : ℝ) / Q) : ℂ) *
              ∑ n₁ ∈ (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n₁ => Nat.Coprime n₁ (q * e)),
                ∑ n₂ ∈ (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n₂ =>
                    Nat.Coprime n₂ (q * e) ∧ ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧
                    ¬ (Nat.Coprime n₁ n₂ ∧ Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)|)),
                  α n₁ * star (α n₂) *
                    ∑ m ∈ (Finset.Icc 1 ⌊4 * M⌋₊).filter (fun m => (q : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a)),
                      bumpC ((m : ℝ) / M)‖ ≤
          C * M * (K * L) ^ 2 / (Q * (Real.log x) ^ A) := by
  let kB1 : ℕ := ⌈2 * B₀ + 1⌉₊
  let P_exp : ℕ := 2 ^ (4 * kB1 + 2) + 10
  let C_log : ℝ := A + (P_exp : ℝ) + 2
  let C_Δ : ℝ := A + (P_exp : ℝ) + 2
  obtain ⟨C_z, hCz, hz⟩ := log_pow_le_z0_sqrt (B := A + (P_exp : ℝ)) (by positivity)
  refine ⟨10 ^ 6 * (10 : ℝ) ^ P_exp * max 1 C_z, C_log, C_Δ, by positivity, by positivity, by positivity, ?_⟩
  intro x Q E K L M Δ α hx haKLM hK1 hL1 hM1 hKLx hMx hQ1 hQx hE1 hEx hQE hΔ0 hΔ_le hα hrough
  have hx1 : 1 < x := by linarith
  have hxpos : 0 < x := by linarith
  have hlogx_gt1 : 1 < Real.log x := by
    have h1 : Real.exp 1 < 16 := by linarith [Real.exp_one_lt_d9]
    simpa using Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1 hx)
  have hKL1 : 1 ≤ K * L := by nlinarith
  have hQpos : 0 < Q := by linarith
  have hEpos : 0 < E := by linarith
  have hMpos : 0 < M := by linarith
  have hz0_ge1 : 1 ≤ z0Param x := z0Param_one_le hx
  have hz0_pos : 0 < z0Param x := by linarith
  have h4KL1 : 1 ≤ ⌊4 * K * L⌋₊ := Nat.le_floor (by norm_cast; linarith)
  have h4M1 : 1 ≤ ⌊4 * M⌋₊ := Nat.le_floor (by norm_cast; linarith)
  set I := Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊
  set Qset := (Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs)
  set Bad : ℕ → ℕ → Prop := fun n₁ n₂ => ¬ (Nat.Coprime n₁ n₂ ∧ Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)|)
  have hinner_symm : ∀ e ∈ sqfreeDyadic E, ∀ q ∈ Qset,
      ‖(bumpFun ((q : ℝ) / Q) : ℂ) *
        ∑ n₁ ∈ I.filter (fun n₁ => Nat.Coprime n₁ (q * e)),
          ∑ n₂ ∈ I.filter (fun n₂ => Nat.Coprime n₂ (q * e) ∧ ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Bad n₁ n₂),
            α n₁ * star (α n₂) *
              ∑ m ∈ (Finset.Icc 1 ⌊4 * M⌋₊).filter (fun m : ℕ => (q : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a)),
                bumpC ((m : ℝ) / M)‖ ≤
      (4 * Δ / (Q * E) + 16 * K * L / (z0Param x * Q * E) + 2) *
        ∑ n₁ ∈ I, ‖α n₁‖ ^ 2 * (n₁.divisors.card : ℝ) *
          ∑ m ∈ (Finset.Icc 1 ⌊4 * M⌋₊).filter (fun m : ℕ => M / 2 < (m : ℝ) ∧ (q : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a)), (1 : ℝ) :=
    fun _e he _q hq => bad_with_m_inner_le a hx hK1 hL1 hM1 hQ1 hE1 hΔ0 hrough he hq

  have hsum_q : (∑ q ∈ Qset, ∑ n₁ ∈ I, ‖α n₁‖ ^ 2 * (n₁.divisors.card : ℝ) *
        ∑ m ∈ (Finset.Icc 1 ⌊4 * M⌋₊).filter (fun m : ℕ => M / 2 < (m : ℝ) ∧ (q : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a)), (1 : ℝ)) ≤
      ∑ m ∈ Finset.Icc 1 ⌊4 * M⌋₊, ∑ n₁ ∈ I, ‖α n₁‖ ^ 2 * (n₁.divisors.card : ℝ) *
        ((Int.natAbs ((m : ℤ) * (n₁ : ℤ) - a)).divisors.card : ℝ) := by
    have hsw : (∑ q ∈ Qset, ∑ n₁ ∈ I, ‖α n₁‖ ^ 2 * (n₁.divisors.card : ℝ) *
          ∑ m ∈ (Finset.Icc 1 ⌊4 * M⌋₊).filter (fun m : ℕ => M / 2 < (m : ℝ) ∧ (q : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a)), (1 : ℝ)) =
        ∑ m ∈ Finset.Icc 1 ⌊4 * M⌋₊, ∑ n₁ ∈ I, ‖α n₁‖ ^ 2 * (n₁.divisors.card : ℝ) *
          ∑ q ∈ Qset, if M / 2 < (m : ℝ) ∧ (q : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) then (1 : ℝ) else 0 := by
      rw [Finset.sum_comm]
      have h1 : ∀ n₁ ∈ I, (∑ q ∈ Qset, ‖α n₁‖ ^ 2 * (n₁.divisors.card : ℝ) *
            ∑ m ∈ (Finset.Icc 1 ⌊4 * M⌋₊).filter (fun m : ℕ => M / 2 < (m : ℝ) ∧ (q : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a)), (1 : ℝ)) =
          ∑ m ∈ Finset.Icc 1 ⌊4 * M⌋₊, ‖α n₁‖ ^ 2 * (n₁.divisors.card : ℝ) *
            ∑ q ∈ Qset, if M / 2 < (m : ℝ) ∧ (q : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) then (1 : ℝ) else 0 := by
        intro n₁ _
        have hstep : ∀ q ∈ Qset,
            ‖α n₁‖ ^ 2 * (n₁.divisors.card : ℝ) *
              ∑ m ∈ (Finset.Icc 1 ⌊4 * M⌋₊).filter (fun m : ℕ => M / 2 < (m : ℝ) ∧ (q : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a)), (1 : ℝ) =
            ∑ m ∈ Finset.Icc 1 ⌊4 * M⌋₊,
              if M / 2 < (m : ℝ) ∧ (q : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) then ‖α n₁‖ ^ 2 * (n₁.divisors.card : ℝ) else 0 := fun q _ => by
          rw [Finset.sum_filter, Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _; split_ifs <;> ring
        rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
        apply Finset.sum_congr rfl; intro m _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro q _; split_ifs <;> ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    rw [hsw]
    apply Finset.sum_le_sum; intro m _; apply Finset.sum_le_sum; intro n₁ hn₁
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    by_cases hm_gt : M / 2 < (m : ℝ)
    · have hn1_gt : K * L < (n₁ : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast (Finset.mem_Ioc.mp hn₁).1)
      have hmn_gt : (a.natAbs : ℝ) < (m : ℝ) * (n₁ : ℝ) := by nlinarith
      have hne0 : Int.natAbs ((m : ℤ) * (n₁ : ℤ) - a) ≠ 0 := by
        have h1 : (a.natAbs : ℤ) < (m : ℤ) * (n₁ : ℤ) := by exact_mod_cast hmn_gt
        have h2 : a ≤ (a.natAbs : ℤ) := Int.le_natAbs
        omega
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hsub : Qset.filter (fun q : ℕ => M / 2 < (m : ℝ) ∧ (q : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a)) ⊆
          (Int.natAbs ((m : ℤ) * (n₁ : ℤ) - a)).divisors := by
        intro q hq; have hdvd : (q : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) := (Finset.mem_filter.mp hq).2.2; push_cast at hdvd
        exact Nat.mem_divisors.mpr ⟨Int.natCast_dvd.mp hdvd, hne0⟩
      exact_mod_cast Finset.card_le_card hsub
    · simp only [hm_gt, false_and, ↓reduceIte, Finset.sum_const_zero]; positivity

  have hmn_bd : (∑ m ∈ Finset.Icc 1 ⌊4 * M⌋₊, ∑ n₁ ∈ I, ‖α n₁‖ ^ 2 * (n₁.divisors.card : ℝ) *
        ((Int.natAbs ((m : ℤ) * (n₁ : ℤ) - a)).divisors.card : ℝ)) ≤
      32 * (K * L * M) * (10 * Real.log x) ^ P_exp :=
    bad_with_m_mn_sum_le a hB₀ hx haKLM hK1 hL1 hM1 hKLx hMx hα
  have hcard_e : ((sqfreeDyadic E).card : ℝ) ≤ 2 * E := by
    have h1 : (sqfreeDyadic E).card ≤ ⌊2 * E⌋₊ := (Finset.card_filter_le _ _).trans ((Nat.card_Ioc _ _).le.trans (Nat.sub_le _ _))
    exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by positivity))
  have hpref : (2 * E) * (4 * Δ / (Q * E) + 16 * K * L / (z0Param x * Q * E) + 2) * (10 * Real.log x) ^ P_exp ≤
      (41 * (10 : ℝ) ^ P_exp * max 1 C_z) * (K * L) / (Q * (Real.log x) ^ A) := by
    have hC1 : 1 ≤ max 1 C_z := le_max_left 1 C_z
    have hCz_le : C_z ≤ max 1 C_z := le_max_right 1 C_z
    have ht1 : (8 * Δ / Q) * (10 * Real.log x) ^ P_exp ≤ (8 * (10 : ℝ) ^ P_exp) * (K * L) / (Q * (Real.log x) ^ A) := by
      have hlog_le : (Real.log x) ^ P_exp / (Real.log x) ^ C_Δ ≤ 1 / (Real.log x) ^ A := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← Real.rpow_natCast (Real.log x) P_exp,
          ← Real.rpow_add (by linarith)]
        exact Real.rpow_le_rpow_of_exponent_le hlogx_gt1.le (by dsimp [C_Δ]; linarith)
      calc (8 * Δ / Q) * (10 * Real.log x) ^ P_exp
          = 8 * (10 : ℝ) ^ P_exp * (Δ / Q) * (Real.log x) ^ P_exp := by rw [mul_pow]; ring
        _ ≤ 8 * (10 : ℝ) ^ P_exp * ((K * L / (Real.log x) ^ C_Δ) / Q) * (Real.log x) ^ P_exp :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hΔ_le hQpos.le) (by positivity)) (by positivity)
        _ = (8 * (10 : ℝ) ^ P_exp * (K * L) / Q) * ((Real.log x) ^ P_exp / (Real.log x) ^ C_Δ) := by ring
        _ ≤ (8 * (10 : ℝ) ^ P_exp * (K * L) / Q) * (1 / (Real.log x) ^ A) := mul_le_mul_of_nonneg_left hlog_le (by positivity)
        _ = _ := by ring
    have ht2 : (32 * (K * L) / (z0Param x * Q)) * (10 * Real.log x) ^ P_exp ≤
        (32 * (10 : ℝ) ^ P_exp * max 1 C_z) * (K * L) / (Q * (Real.log x) ^ A) := by
      have hsqrt : Real.sqrt (z0Param x) ≤ z0Param x := by
        have hs1 : (1 : ℝ) ≤ Real.sqrt (z0Param x) := by
          simpa [Real.sqrt_one] using Real.sqrt_le_sqrt hz0_ge1
        calc Real.sqrt (z0Param x) = Real.sqrt (z0Param x) * 1 := (mul_one _).symm
          _ ≤ Real.sqrt (z0Param x) * Real.sqrt (z0Param x) :=
            mul_le_mul_of_nonneg_left hs1 (Real.sqrt_nonneg _)
          _ = z0Param x := Real.mul_self_sqrt hz0_pos.le
      have hz_bd : (Real.log x) ^ P_exp / z0Param x ≤ C_z / (Real.log x) ^ A := by
        rw [div_le_div_iff₀ hz0_pos (by positivity)]
        have h1 := hz x hx
        rw [Real.rpow_add (by linarith : 0 < Real.log x), Real.rpow_natCast] at h1
        calc (Real.log x) ^ P_exp * (Real.log x) ^ A = (Real.log x) ^ A * (Real.log x) ^ P_exp := mul_comm _ _
          _ ≤ C_z * Real.sqrt (z0Param x) := h1
          _ ≤ C_z * z0Param x := mul_le_mul_of_nonneg_left hsqrt hCz.le
      calc (32 * (K * L) / (z0Param x * Q)) * (10 * Real.log x) ^ P_exp
          = (32 * (10 : ℝ) ^ P_exp * (K * L) / Q) * ((Real.log x) ^ P_exp / z0Param x) := by rw [mul_pow]; ring
        _ ≤ (32 * (10 : ℝ) ^ P_exp * (K * L) / Q) * (C_z / (Real.log x) ^ A) := mul_le_mul_of_nonneg_left hz_bd (by positivity)
        _ ≤ (32 * (10 : ℝ) ^ P_exp * (K * L) / Q) * (max 1 C_z / (Real.log x) ^ A) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hCz_le (by positivity)) (by positivity)
        _ = _ := by ring
    have ht3 : (4 * E) * (10 * Real.log x) ^ P_exp ≤ ((10 : ℝ) ^ P_exp) * (K * L) / (Q * (Real.log x) ^ A) := by
      have hE_le : 4 * E ≤ (K * L) / (Q * (Real.log x) ^ C_log) := by
        rw [le_div_iff₀ (by positivity)]
        have h1 : 6 * Q * E * (Real.log x) ^ C_log ≤ K * L := (le_div_iff₀ (by positivity)).mp hQE
        have h2 : 0 ≤ Q * E * (Real.log x) ^ C_log := by positivity
        linarith
      have hlog_le : (Real.log x) ^ P_exp / (Real.log x) ^ C_log ≤ 1 / (Real.log x) ^ A := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← Real.rpow_natCast (Real.log x) P_exp,
          ← Real.rpow_add (by linarith)]
        exact Real.rpow_le_rpow_of_exponent_le hlogx_gt1.le (by dsimp [C_log]; linarith)
      calc (4 * E) * (10 * Real.log x) ^ P_exp
          ≤ ((K * L) / (Q * (Real.log x) ^ C_log)) * ((10 : ℝ) ^ P_exp * (Real.log x) ^ P_exp) := by
            rw [mul_pow]; exact mul_le_mul_of_nonneg_right hE_le (by positivity)
        _ = ((10 : ℝ) ^ P_exp * (K * L) / Q) * ((Real.log x) ^ P_exp / (Real.log x) ^ C_log) := by ring
        _ ≤ ((10 : ℝ) ^ P_exp * (K * L) / Q) * (1 / (Real.log x) ^ A) := mul_le_mul_of_nonneg_left hlog_le (by positivity)
        _ = _ := by ring
    have hexp : (2 * E) * (4 * Δ / (Q * E) + 16 * K * L / (z0Param x * Q * E) + 2) * (10 * Real.log x) ^ P_exp =
        (8 * Δ / Q) * (10 * Real.log x) ^ P_exp + (32 * (K * L) / (z0Param x * Q)) * (10 * Real.log x) ^ P_exp +
        (4 * E) * (10 * Real.log x) ^ P_exp := by field_simp [hEpos.ne']; ring
    rw [hexp]
    have hnn : 0 ≤ (10 : ℝ) ^ P_exp * (K * L) / (Q * (Real.log x) ^ A) := by positivity
    have h1m : 8 * (10 : ℝ) ^ P_exp * (K * L) / (Q * (Real.log x) ^ A) ≤
        8 * (10 : ℝ) ^ P_exp * max 1 C_z * (K * L) / (Q * (Real.log x) ^ A) := by
      calc 8 * (10 : ℝ) ^ P_exp * (K * L) / (Q * (Real.log x) ^ A)
          = (8 * (10 : ℝ) ^ P_exp * (K * L) / (Q * (Real.log x) ^ A)) * 1 := (mul_one _).symm
        _ ≤ (8 * (10 : ℝ) ^ P_exp * (K * L) / (Q * (Real.log x) ^ A)) * max 1 C_z :=
            mul_le_mul_of_nonneg_left hC1 (by linarith [show 8 * (10 : ℝ) ^ P_exp * (K * L) / (Q * (Real.log x) ^ A) = 8 * ((10 : ℝ) ^ P_exp * (K * L) / (Q * (Real.log x) ^ A)) by ring])
        _ = 8 * (10 : ℝ) ^ P_exp * max 1 C_z * (K * L) / (Q * (Real.log x) ^ A) := by ring
    have h3m : (10 : ℝ) ^ P_exp * (K * L) / (Q * (Real.log x) ^ A) ≤
        (10 : ℝ) ^ P_exp * max 1 C_z * (K * L) / (Q * (Real.log x) ^ A) := by
      calc (10 : ℝ) ^ P_exp * (K * L) / (Q * (Real.log x) ^ A)
          = ((10 : ℝ) ^ P_exp * (K * L) / (Q * (Real.log x) ^ A)) * 1 := (mul_one _).symm
        _ ≤ ((10 : ℝ) ^ P_exp * (K * L) / (Q * (Real.log x) ^ A)) * max 1 C_z := mul_le_mul_of_nonneg_left hC1 hnn
        _ = (10 : ℝ) ^ P_exp * max 1 C_z * (K * L) / (Q * (Real.log x) ^ A) := by ring
    calc (8 * Δ / Q) * (10 * Real.log x) ^ P_exp + (32 * (K * L) / (z0Param x * Q)) * (10 * Real.log x) ^ P_exp +
            (4 * E) * (10 * Real.log x) ^ P_exp
        ≤ 8 * (10 : ℝ) ^ P_exp * max 1 C_z * (K * L) / (Q * (Real.log x) ^ A) +
            (32 * (10 : ℝ) ^ P_exp * max 1 C_z) * (K * L) / (Q * (Real.log x) ^ A) +
            (10 : ℝ) ^ P_exp * max 1 C_z * (K * L) / (Q * (Real.log x) ^ A) := add_le_add (add_le_add (ht1.trans h1m) ht2) (ht3.trans h3m)

      _ = (41 * (10 : ℝ) ^ P_exp * max 1 C_z) * (K * L) / (Q * (Real.log x) ^ A) := by ring
  calc ‖∑ e ∈ sqfreeDyadic E, ∑ q ∈ Qset, _‖
      ≤ ∑ e ∈ sqfreeDyadic E, ∑ q ∈ Qset,
          (4 * Δ / (Q * E) + 16 * K * L / (z0Param x * Q * E) + 2) *
            ∑ n₁ ∈ I, ‖α n₁‖ ^ 2 * (n₁.divisors.card : ℝ) *
              ∑ m ∈ (Finset.Icc 1 ⌊4 * M⌋₊).filter (fun m : ℕ => M / 2 < (m : ℝ) ∧ (q : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a)), (1 : ℝ) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun e he => (norm_sum_le _ _).trans (Finset.sum_le_sum fun q hq => hinner_symm e he q hq))
    _ = ((sqfreeDyadic E).card : ℝ) * (4 * Δ / (Q * E) + 16 * K * L / (z0Param x * Q * E) + 2) *
          ∑ q ∈ Qset, ∑ n₁ ∈ I, ‖α n₁‖ ^ 2 * (n₁.divisors.card : ℝ) *
            ∑ m ∈ (Finset.Icc 1 ⌊4 * M⌋₊).filter (fun m : ℕ => M / 2 < (m : ℝ) ∧ (q : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a)), (1 : ℝ) := by
        simp_rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (2 * E) * (4 * Δ / (Q * E) + 16 * K * L / (z0Param x * Q * E) + 2) * (32 * (K * L * M) * (10 * Real.log x) ^ P_exp) :=
        mul_le_mul
          (mul_le_mul_of_nonneg_right hcard_e
            (add_nonneg (add_nonneg (div_nonneg (mul_nonneg (by norm_num) hΔ0) (mul_nonneg hQpos.le hEpos.le))
              (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith))
                (mul_nonneg (mul_nonneg hz0_pos.le hQpos.le) hEpos.le))) (by norm_num)))
          (hsum_q.trans hmn_bd)
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            mul_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ => zero_le_one))
          (mul_nonneg (by linarith)
            (add_nonneg (add_nonneg (div_nonneg (mul_nonneg (by norm_num) hΔ0) (mul_nonneg hQpos.le hEpos.le))
              (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith))
                (mul_nonneg (mul_nonneg hz0_pos.le hQpos.le) hEpos.le))) (by norm_num)))
    _ = 32 * (K * L * M) * ((2 * E) * (4 * Δ / (Q * E) + 16 * K * L / (z0Param x * Q * E) + 2) * (10 * Real.log x) ^ P_exp) := by ring
    _ ≤ 32 * (K * L * M) * ((41 * (10 : ℝ) ^ P_exp * max 1 C_z) * (K * L) / (Q * (Real.log x) ^ A)) :=
        mul_le_mul_of_nonneg_left hpref (mul_nonneg (by norm_num) (mul_nonneg (by linarith) hMpos.le))
    _ ≤ 10 ^ 6 * (10 : ℝ) ^ P_exp * max 1 C_z * M * (K * L) ^ 2 / (Q * (Real.log x) ^ A) := by
        have hnn : 0 ≤ (10 : ℝ) ^ P_exp * max 1 C_z * M * (K * L) ^ 2 / (Q * (Real.log x) ^ A) :=
          div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) (zero_le_one.trans (le_max_left 1 C_z))) hMpos.le) (sq_nonneg _))
            (mul_nonneg hQpos.le (Real.rpow_nonneg (by linarith) A))
        linarith [show 32 * (K * L * M) * ((41 * (10 : ℝ) ^ P_exp * max 1 C_z) * (K * L) / (Q * (Real.log x) ^ A)) =
            1312 * ((10 : ℝ) ^ P_exp * max 1 C_z * M * (K * L) ^ 2 / (Q * (Real.log x) ^ A)) by ring,
          show 10 ^ 6 * (10 : ℝ) ^ P_exp * max 1 C_z * M * (K * L) ^ 2 / (Q * (Real.log x) ^ A) =
            10 ^ 6 * ((10 : ℝ) ^ P_exp * max 1 C_z * M * (K * L) ^ 2 / (Q * (Real.log x) ^ A)) by ring]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma dispersion_S3_bad_mt
    (a : ℤ) (A B₀ : ℝ) (hA : 0 < A) (hB₀ : 1 ≤ B₀) :
    ∃ C C_log C_Δ : ℝ, 0 < C ∧ 0 < C_log ∧ 0 < C_Δ ∧
      ∀ (x Q E K L M Δ : ℝ) (α : ℕ → ℂ),
        16 ≤ x → 1 ≤ K → 1 ≤ L → 1 ≤ M → K * L ≤ 2 * x →
        1 ≤ Q → Q ≤ x → 1 ≤ E → E ≤ x →
        6 * Q * E ≤ K * L / (Real.log x) ^ C_log →
        0 ≤ Δ → Δ ≤ K * L / (Real.log x) ^ C_Δ →
        DivisorBounded (2 * B₀ + 1) α →
        RoughSupported (z0Param x) α →
        ‖((M : ℝ) : ℂ) * bumpHat 0 *
          ∑ e ∈ sqfreeDyadic E,
            ∑ q ∈ (Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs),
              ((bumpFun ((q : ℝ) / Q) / (q : ℝ) : ℝ) : ℂ) *
                ∑ n₁ ∈ (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n₁ => Nat.Coprime n₁ (q * e)),
                  ∑ n₂ ∈ (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n₂ =>
                      Nat.Coprime n₂ (q * e) ∧ ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧
                      ¬ (Nat.Coprime n₁ n₂ ∧ Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)|)),
                    α n₁ * star (α n₂)‖ ≤
          C * M * (K * L) ^ 2 / (Q * (Real.log x) ^ A) := by
  let kB1 : ℕ := ⌈2 * B₀ + 1⌉₊
  let P_exp : ℕ := 2 ^ (2 * kB1 + 1)
  let C_log : ℝ := A + (P_exp : ℝ) + 2
  let C_Δ : ℝ := A + (P_exp : ℝ) + 2
  obtain ⟨C_z, hCz, hz⟩ := log_pow_le_z0_sqrt (B := A + (P_exp : ℝ)) (by positivity)
  let M_bh : ℝ := max 1 ‖bumpHat 0‖
  refine ⟨10 ^ 5 * M_bh * (5 : ℝ) ^ P_exp * max 1 C_z, C_log, C_Δ, by positivity, by positivity, by positivity, ?_⟩
  intro x Q E K L M Δ α hx hK1 hL1 hM1 hKLx hQ1 hQx hE1 hEx hQE hΔ0 hΔ_le hα hrough
  have hx1 : 1 < x := by linarith
  have hxpos : 0 < x := by linarith
  have hlogx_gt1 : 1 < Real.log x := by
    have h1 : Real.exp 1 < 16 := by linarith [Real.exp_one_lt_d9]
    simpa using Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1 hx)
  have hKL1 : 1 ≤ K * L := by nlinarith
  have hQpos : 0 < Q := by linarith
  have hEpos : 0 < E := by linarith
  have hMpos : 0 < M := by linarith
  have hz0_ge1 : 1 ≤ z0Param x := z0Param_one_le hx
  have hz0_pos : 0 < z0Param x := by linarith
  have h4KL1 : 1 ≤ ⌊4 * K * L⌋₊ := Nat.le_floor (by norm_cast; linarith)
  set I := Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊
  set Qset := (Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs)
  set Bad : ℕ → ℕ → Prop := fun n₁ n₂ => ¬ (Nat.Coprime n₁ n₂ ∧ Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)|)
  have hBad_symm : ∀ n₁ n₂, Bad n₁ n₂ ↔ Bad n₂ n₁ := fun n₁ n₂ => by
    dsimp [Bad]; rw [Nat.coprime_comm, abs_sub_comm]
  have hinner : ∀ e ∈ sqfreeDyadic E, ∀ q ∈ Qset,
      ‖((bumpFun ((q : ℝ) / Q) / (q : ℝ) : ℝ) : ℂ) *
        ∑ n₁ ∈ I.filter (fun n₁ => Nat.Coprime n₁ (q * e)),
          ∑ n₂ ∈ I.filter (fun n₂ => Nat.Coprime n₂ (q * e) ∧ ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Bad n₁ n₂),
            α n₁ * star (α n₂)‖ ≤
      (2 / Q) * (4 * Δ / (Q * E) + 16 * K * L / (z0Param x * Q * E) + 2) *
        ∑ n₁ ∈ I, ‖α n₁‖ ^ 2 * (n₁.divisors.card : ℝ) := by
    intro e he q hq
    by_cases hbq : bumpFun ((q : ℝ) / Q) = 0
    · rw [hbq, zero_div, Complex.ofReal_zero, zero_mul, norm_zero]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
    · have hqlo : Q / 2 < (q : ℝ) := by
        by_contra hle; push Not at hle
        exact hbq (bumpFun_eq_zero_of_le ((div_le_iff₀ hQpos).mpr (by linarith)))
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
      have he1 : 1 ≤ e := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp he).1).1; omega
      have he_gt : E < (e : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one E) (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp he).1).1)
      have hqe_lo : Q * E / 2 ≤ ((q * e : ℕ) : ℝ) := by push_cast; nlinarith
      have hbfq : bumpFun ((q : ℝ) / Q) / (q : ℝ) ≤ 2 / Q :=
        (div_le_div₀ zero_le_one (bumpFun_le_one _) (by positivity) hqlo.le).trans_eq (by ring)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (bumpFun_nonneg _) (Nat.cast_nonneg _)),
        mul_assoc (2 / Q)]
      refine mul_le_mul hbfq ?_ (norm_nonneg _) (by positivity)
      set Iq := I.filter (fun n => Nat.Coprime n (q * e))
      have htri : ‖∑ n₁ ∈ Iq, ∑ n₂ ∈ I.filter (fun n₂ => Nat.Coprime n₂ (q * e) ∧ ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Bad n₁ n₂),
            α n₁ * star (α n₂)‖ ≤
          ∑ n₁ ∈ Iq, ‖α n₁‖ ^ 2 * ((Iq.filter (fun n₂ : ℕ => ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Bad n₁ n₂)).card : ℝ) := by
        have h1 : ‖∑ n₁ ∈ Iq, ∑ n₂ ∈ I.filter (fun n₂ => Nat.Coprime n₂ (q * e) ∧ ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Bad n₁ n₂),
              α n₁ * star (α n₂)‖ ≤
            ∑ n₁ ∈ Iq, ∑ n₂ ∈ Iq, if ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Bad n₁ n₂ then
              (‖α n₁‖ ^ 2 / 2 + ‖α n₂‖ ^ 2 / 2) else 0 := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n₁ _ => (norm_sum_le _ _).trans ?_)
          have hfil : I.filter (fun n₂ => Nat.Coprime n₂ (q * e) ∧ ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Bad n₁ n₂) =
              Iq.filter (fun n₂ : ℕ => ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Bad n₁ n₂) := by
            ext n₂; simp only [Iq, Finset.mem_filter]; tauto
          rw [hfil, Finset.sum_filter]; apply Finset.sum_le_sum; intro n₂ _
          split_ifs with h
          · rw [norm_mul, norm_star]; nlinarith [sq_nonneg (‖α n₁‖ - ‖α n₂‖)]
          · exact le_rfl
        refine h1.trans_eq ?_
        have hsp : ∀ n₁ ∈ Iq, (∑ n₂ ∈ Iq, if ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Bad n₁ n₂ then
              (‖α n₁‖ ^ 2 / 2 + ‖α n₂‖ ^ 2 / 2) else 0) =
            (∑ n₂ ∈ Iq, if ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Bad n₁ n₂ then ‖α n₁‖ ^ 2 / 2 else 0) +
            (∑ n₂ ∈ Iq, if ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Bad n₁ n₂ then ‖α n₂‖ ^ 2 / 2 else 0) := by
          intro n₁ _; rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro n₂ _; split_ifs <;> ring
        rw [Finset.sum_congr rfl hsp, Finset.sum_add_distrib]
        have hsw : (∑ n₁ ∈ Iq, ∑ n₂ ∈ Iq, if ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Bad n₁ n₂ then ‖α n₂‖ ^ 2 / 2 else 0) =
            ∑ n₁ ∈ Iq, ∑ n₂ ∈ Iq, if ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Bad n₁ n₂ then ‖α n₁‖ ^ 2 / 2 else 0 := by
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro n₁ _; apply Finset.sum_congr rfl; intro n₂ _
          have hiff : (((q * e : ℕ) : ℤ) ∣ ((n₂ : ℤ) - (n₁ : ℤ)) ∧ Bad n₂ n₁) ↔ (((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Bad n₁ n₂) := by
            rw [hBad_symm n₂ n₁, ← dvd_neg, neg_sub]
          simp only [hiff]
        rw [hsw, ← two_mul, Finset.mul_sum]; apply Finset.sum_congr rfl; intro n₁ _
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
      refine htri.trans ?_
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun n₁ hn₁ => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity))
      by_cases hα0 : α n₁ = 0
      · rw [hα0]; simp
      · have hn1I := (Finset.mem_filter.mp hn₁).1
        have hn1c := (Finset.mem_filter.mp hn₁).2
        have hn1_1 : 1 ≤ n₁ := by have := (Finset.mem_Ioc.mp hn1I).1; have : 1 ≤ ⌊K * L⌋₊ := Nat.le_floor (by norm_cast); omega
        have htau1 : (1 : ℝ) ≤ (n₁.divisors.card : ℝ) := by exact_mod_cast divisors_card_pos_of_pos hn1_1
        have hsub : Iq.filter (fun n₂ : ℕ => ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Bad n₁ n₂) ⊆
            I.filter (fun n₂ : ℕ => ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ |(n₁ : ℝ) - (n₂ : ℝ)| < Δ) ∪
            I.filter (fun n₂ : ℕ => ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ ¬ Nat.Coprime n₁ n₂) := by
          intro n₂ hn₂
          obtain ⟨hn2Iq, hdvd, hbad⟩ := Finset.mem_filter.mp hn₂
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
          by_cases hc : Nat.Coprime n₁ n₂
          · left; exact ⟨(Finset.mem_filter.mp hn2Iq).1, hdvd, lt_of_not_ge (fun hge => hbad ⟨hc, hge⟩)⟩
          · right; exact ⟨(Finset.mem_filter.mp hn2Iq).1, hdvd, hc⟩
        have h1 := count_cong_gap_le (s := q * e) (n₁ := n₁) (Nat.mul_pos hq1 he1) hΔ0 I
        have h4eq : 4 * (K * L) = 4 * K * L := by ring
        have h2 := count_cong_not_coprime_le (s := q * e) (KL := K * L) (Nat.mul_pos hq1 he1) hz0_pos hKL1
          (hrough n₁ hα0) hn1c (by dsimp only [I] at hn1I; rwa [h4eq])
        rw [h4eq] at h2
        change ((I.filter (fun n₂ : ℕ => ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ ¬ Nat.Coprime n₁ n₂)).card : ℝ) ≤ _ at h2
        have h1' : 2 * Δ / ((q * e : ℕ) : ℝ) + 1 ≤ 4 * Δ / (Q * E) + 1 := by
          have := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * Δ) (by positivity) hqe_lo
          linarith [show 2 * Δ / (Q * E / 2) = 4 * Δ / (Q * E) by ring]
        have h2' : 8 * (K * L) / (z0Param x * ((q * e : ℕ) : ℝ)) + 1 ≤ 16 * K * L / (z0Param x * Q * E) + 1 := by
          have hden : z0Param x * (Q * E / 2) ≤ z0Param x * ((q * e : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hqe_lo hz0_pos.le
          have := div_le_div_of_nonneg_left (by positivity : 0 ≤ 8 * (K * L)) (by positivity) hden
          linarith [show 8 * (K * L) / (z0Param x * (Q * E / 2)) = 16 * K * L / (z0Param x * Q * E) by ring]
        have hu : ((Iq.filter (fun n₂ : ℕ => ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Bad n₁ n₂)).card : ℝ) ≤
            (4 * Δ / (Q * E) + 16 * K * L / (z0Param x * Q * E) + 2) * (n₁.divisors.card : ℝ) := by
          have huN := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          have huR : ((Iq.filter (fun n₂ : ℕ => ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Bad n₁ n₂)).card : ℝ) ≤
              ((I.filter (fun n₂ : ℕ => ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ |(n₁ : ℝ) - (n₂ : ℝ)| < Δ)).card : ℝ) +
              ((I.filter (fun n₂ : ℕ => ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ ¬ Nat.Coprime n₁ n₂)).card : ℝ) := by
            exact_mod_cast huN
          have h2b := h2.trans (mul_le_mul_of_nonneg_left h2' (Nat.cast_nonneg _))
          have h1t : 4 * Δ / (Q * E) + 1 ≤ (4 * Δ / (Q * E) + 1) * (n₁.divisors.card : ℝ) :=
            le_mul_of_one_le_right (by positivity) htau1
          linarith
        exact (mul_le_mul_of_nonneg_left hu (sq_nonneg _)).trans_eq (by ring)
  have hα_sum : (∑ n₁ ∈ I, ‖α n₁‖ ^ 2 * (n₁.divisors.card : ℝ)) ≤ 4 * K * L * (5 * Real.log x) ^ P_exp := by
    have hsubI : I ⊆ Finset.Icc 1 ⌊4 * K * L⌋₊ := fun n hn => by
      have hfl1 : 1 ≤ ⌊K * L⌋₊ := Nat.le_floor (by norm_cast)
      exact Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hn).1; omega, (Finset.mem_Ioc.mp hn).2⟩
    have hlog4KL : Real.log (⌊4 * K * L⌋₊ : ℝ) + 1 ≤ 5 * Real.log x := by
      have h4KLx : (⌊4 * K * L⌋₊ : ℝ) ≤ 8 * x := (Nat.floor_le (by positivity)).trans (by linarith)
      have hlog8 : Real.log 8 ≤ 3 * Real.log x := by
        have h8x : (8 : ℝ) ≤ x ^ (3 : ℕ) :=
          (by norm_num : (8 : ℝ) ≤ 16 ^ 3).trans (pow_le_pow_left₀ (by norm_num) hx 3)
        have := Real.log_le_log (by norm_num) h8x; rw [Real.log_pow] at this; push_cast at this; linarith
      have h1 := Real.log_le_log (by exact_mod_cast h4KL1) h4KLx
      rw [Real.log_mul (by norm_num) hxpos.ne'] at h1; linarith
    calc _ ≤ ∑ n₁ ∈ Finset.Icc 1 ⌊4 * K * L⌋₊, (n₁.divisors.card : ℝ) ^ (2 * kB1 + 1) :=
          (Finset.sum_le_sum fun n₁ hn₁ => by
            have h1 := (hα n₁ (Finset.mem_Icc.mp (hsubI hn₁)).1).trans
              (divisors_rpow_le_pow_ceil (Finset.mem_Icc.mp (hsubI hn₁)).1 (by linarith))
            have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
            rw [← pow_mul, mul_comm kB1 2] at hsq
            rw [pow_succ]; exact mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg _)).trans
            (Finset.sum_le_sum_of_subset_of_nonneg hsubI (fun _ _ _ => by positivity))
      _ ≤ (⌊4 * K * L⌋₊ : ℝ) * (Real.log (⌊4 * K * L⌋₊ : ℝ) + 1) ^ P_exp := sum_divisors_pow_le_log (2 * kB1 + 1) h4KL1
      _ ≤ 4 * K * L * (5 * Real.log x) ^ P_exp :=
          mul_le_mul (Nat.floor_le (by positivity))
            (pow_le_pow_left₀ (by have := Real.log_nonneg (by exact_mod_cast h4KL1 : (1 : ℝ) ≤ ⌊4 * K * L⌋₊); linarith) hlog4KL _)
            (by positivity) (by positivity)
  have hcard_e : ((sqfreeDyadic E).card : ℝ) ≤ 2 * E := by
    have h1 : (sqfreeDyadic E).card ≤ ⌊2 * E⌋₊ := (Finset.card_filter_le _ _).trans ((Nat.card_Ioc _ _).le.trans (Nat.sub_le _ _))
    exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by positivity))
  have hcard_q : (Qset.card : ℝ) ≤ 3 * Q := by
    have h1 : Qset.card ≤ ⌊3 * Q⌋₊ := (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
    exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by positivity))
  have hpref : (2 * E) * (4 * Δ / (Q * E) + 16 * K * L / (z0Param x * Q * E) + 2) * (5 * Real.log x) ^ P_exp ≤
      (41 * (5 : ℝ) ^ P_exp * max 1 C_z) * (K * L) / (Q * (Real.log x) ^ A) := by
    have hC1 : 1 ≤ max 1 C_z := le_max_left 1 C_z
    have hCz_le : C_z ≤ max 1 C_z := le_max_right 1 C_z
    have ht1 : (8 * Δ / Q) * (5 * Real.log x) ^ P_exp ≤ (8 * (5 : ℝ) ^ P_exp * max 1 C_z) * (K * L) / (Q * (Real.log x) ^ A) := by
      have hlog_le : (Real.log x) ^ P_exp / (Real.log x) ^ C_Δ ≤ 1 / (Real.log x) ^ A := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← Real.rpow_natCast (Real.log x) P_exp,
          ← Real.rpow_add (by linarith)]
        exact Real.rpow_le_rpow_of_exponent_le hlogx_gt1.le (by dsimp [C_Δ]; linarith)
      calc (8 * Δ / Q) * (5 * Real.log x) ^ P_exp
          ≤ (8 * (5 : ℝ) ^ P_exp * (K * L) / Q) * ((Real.log x) ^ P_exp / (Real.log x) ^ C_Δ) := by
            rw [mul_pow]
            calc (8 * Δ / Q) * ((5 : ℝ) ^ P_exp * (Real.log x) ^ P_exp)
                ≤ (8 * (K * L / (Real.log x) ^ C_Δ) / Q) * ((5 : ℝ) ^ P_exp * (Real.log x) ^ P_exp) :=
                  mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hΔ_le (by norm_num)) hQpos.le) (by positivity)
              _ = _ := by ring
        _ ≤ (8 * (5 : ℝ) ^ P_exp * (K * L) / Q) * (1 / (Real.log x) ^ A) := mul_le_mul_of_nonneg_left hlog_le (by positivity)
        _ ≤ (8 * (5 : ℝ) ^ P_exp * (K * L) / Q) * (max 1 C_z / (Real.log x) ^ A) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hC1 (by positivity)) (by positivity)
        _ = _ := by ring
    have ht2 : (32 * (K * L) / (z0Param x * Q)) * (5 * Real.log x) ^ P_exp ≤
        (32 * (5 : ℝ) ^ P_exp * max 1 C_z) * (K * L) / (Q * (Real.log x) ^ A) := by
      have hsqrt : Real.sqrt (z0Param x) ≤ z0Param x := by
        have hs1 : (1 : ℝ) ≤ Real.sqrt (z0Param x) := by
          simpa [Real.sqrt_one] using Real.sqrt_le_sqrt hz0_ge1
        calc Real.sqrt (z0Param x) = Real.sqrt (z0Param x) * 1 := (mul_one _).symm
          _ ≤ Real.sqrt (z0Param x) * Real.sqrt (z0Param x) :=
            mul_le_mul_of_nonneg_left hs1 (Real.sqrt_nonneg _)
          _ = z0Param x := Real.mul_self_sqrt hz0_pos.le
      have hz_bd : (Real.log x) ^ P_exp / z0Param x ≤ max 1 C_z / (Real.log x) ^ A := by
        rw [div_le_div_iff₀ hz0_pos (by positivity)]
        have h1 := hz x hx; rw [Real.rpow_add (by linarith : 0 < Real.log x), Real.rpow_natCast] at h1
        calc (Real.log x) ^ P_exp * (Real.log x) ^ A = (Real.log x) ^ A * (Real.log x) ^ P_exp := mul_comm _ _
          _ ≤ C_z * Real.sqrt (z0Param x) := h1
          _ ≤ max 1 C_z * z0Param x := mul_le_mul hCz_le hsqrt (Real.sqrt_nonneg _) (by positivity)
      calc (32 * (K * L) / (z0Param x * Q)) * (5 * Real.log x) ^ P_exp
          = (32 * (5 : ℝ) ^ P_exp * (K * L) / Q) * ((Real.log x) ^ P_exp / z0Param x) := by rw [mul_pow]; ring
        _ ≤ (32 * (5 : ℝ) ^ P_exp * (K * L) / Q) * (max 1 C_z / (Real.log x) ^ A) := mul_le_mul_of_nonneg_left hz_bd (by positivity)
        _ = _ := by ring
    have ht3 : (4 * E) * (5 * Real.log x) ^ P_exp ≤ ((5 : ℝ) ^ P_exp * max 1 C_z) * (K * L) / (Q * (Real.log x) ^ A) := by
      have hE_le : 4 * E ≤ (K * L) / (Q * (Real.log x) ^ C_log) := by
        rw [le_div_iff₀ (by positivity)]
        have h1 : 6 * Q * E * (Real.log x) ^ C_log ≤ K * L := (le_div_iff₀ (by positivity)).mp hQE
        linarith [show 0 ≤ Q * E * (Real.log x) ^ C_log by positivity]
      have hlog_le : (Real.log x) ^ P_exp / (Real.log x) ^ C_log ≤ 1 / (Real.log x) ^ A := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← Real.rpow_natCast (Real.log x) P_exp,
          ← Real.rpow_add (by linarith)]
        exact Real.rpow_le_rpow_of_exponent_le hlogx_gt1.le (by dsimp [C_log]; linarith)
      calc (4 * E) * (5 * Real.log x) ^ P_exp
          ≤ ((K * L) / (Q * (Real.log x) ^ C_log)) * ((5 : ℝ) ^ P_exp * (Real.log x) ^ P_exp) := by
            rw [mul_pow]; exact mul_le_mul_of_nonneg_right hE_le (by positivity)
        _ = ((5 : ℝ) ^ P_exp * (K * L) / Q) * ((Real.log x) ^ P_exp / (Real.log x) ^ C_log) := by ring
        _ ≤ ((5 : ℝ) ^ P_exp * (K * L) / Q) * (max 1 C_z / (Real.log x) ^ A) :=
            mul_le_mul_of_nonneg_left (hlog_le.trans (div_le_div_of_nonneg_right hC1 (by positivity))) (by positivity)
        _ = _ := by ring
    have hexp : (2 * E) * (4 * Δ / (Q * E) + 16 * K * L / (z0Param x * Q * E) + 2) * (5 * Real.log x) ^ P_exp =
        (8 * Δ / Q) * (5 * Real.log x) ^ P_exp + (32 * (K * L) / (z0Param x * Q)) * (5 * Real.log x) ^ P_exp +
        (4 * E) * (5 * Real.log x) ^ P_exp := by field_simp [hEpos.ne']; ring
    rw [hexp]
    calc (8 * Δ / Q) * (5 * Real.log x) ^ P_exp + (32 * (K * L) / (z0Param x * Q)) * (5 * Real.log x) ^ P_exp +
            (4 * E) * (5 * Real.log x) ^ P_exp
        ≤ (8 * (5 : ℝ) ^ P_exp * max 1 C_z) * (K * L) / (Q * (Real.log x) ^ A) +
            (32 * (5 : ℝ) ^ P_exp * max 1 C_z) * (K * L) / (Q * (Real.log x) ^ A) +
            ((5 : ℝ) ^ P_exp * max 1 C_z) * (K * L) / (Q * (Real.log x) ^ A) := add_le_add (add_le_add ht1 ht2) ht3

      _ = (41 * (5 : ℝ) ^ P_exp * max 1 C_z) * (K * L) / (Q * (Real.log x) ^ A) := by ring
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hMpos.le]
  calc M * ‖bumpHat 0‖ * ‖∑ e ∈ sqfreeDyadic E, ∑ q ∈ Qset, _‖
      ≤ M * M_bh * (((sqfreeDyadic E).card : ℝ) * (Qset.card : ℝ) *
          ((2 / Q) * (4 * Δ / (Q * E) + 16 * K * L / (z0Param x * Q * E) + 2) *
            ∑ n₁ ∈ I, ‖α n₁‖ ^ 2 * (n₁.divisors.card : ℝ))) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left (le_max_right 1 _) hMpos.le) ?_ (norm_nonneg _) (by positivity)
        refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun e he =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun q hq => hinner e he q hq))).trans_eq ?_
        simp only [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ M * M_bh * ((2 * E) * (3 * Q) * ((2 / Q) * (4 * Δ / (Q * E) + 16 * K * L / (z0Param x * Q * E) + 2) *
          (4 * K * L * (5 * Real.log x) ^ P_exp))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul (mul_le_mul hcard_e hcard_q (Nat.cast_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_left hα_sum (by positivity))
          (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)) (by positivity)
    _ = 24 * M_bh * (M * K * L) * ((2 * E) * (4 * Δ / (Q * E) + 16 * K * L / (z0Param x * Q * E) + 2) * (5 * Real.log x) ^ P_exp) := by
        field_simp [hQpos.ne']; ring
    _ ≤ 24 * M_bh * (M * K * L) * ((41 * (5 : ℝ) ^ P_exp * max 1 C_z) * (K * L) / (Q * (Real.log x) ^ A)) :=
        mul_le_mul_of_nonneg_left hpref (by positivity)
    _ ≤ 10 ^ 5 * M_bh * (5 : ℝ) ^ P_exp * max 1 C_z * M * (K * L) ^ 2 / (Q * (Real.log x) ^ A) := by
        have hnn : 0 ≤ M_bh * (5 : ℝ) ^ P_exp * max 1 C_z * M * (K * L) ^ 2 / (Q * (Real.log x) ^ A) := by positivity
        linarith [show 24 * M_bh * (M * K * L) * ((41 * (5 : ℝ) ^ P_exp * max 1 C_z) * (K * L) / (Q * (Real.log x) ^ A)) =
            984 * (M_bh * (5 : ℝ) ^ P_exp * max 1 C_z * M * (K * L) ^ 2 / (Q * (Real.log x) ^ A)) by ring,
          show 10 ^ 5 * M_bh * (5 : ℝ) ^ P_exp * max 1 C_z * M * (K * L) ^ 2 / (Q * (Real.log x) ^ A) =
            10 ^ 5 * (M_bh * (5 : ℝ) ^ P_exp * max 1 C_z * M * (K * L) ^ 2 / (Q * (Real.log x) ^ A)) by ring]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma dispersion_S3_good_poisson
    (a : ℤ) (ε A B₀ : ℝ) (hε : 0 < ε) (_hA : 0 < A) (hB₀ : 1 ≤ B₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x Q E K L M Δ : ℝ) (H₂ : ℕ) (α : ℕ → ℂ),
        16 ≤ x → x ^ ε ≤ K → x ^ ε ≤ L → x ^ ε ≤ M → K * L ≤ 2 * x →
        1 ≤ Q → Q ≤ x → 1 ≤ E → E ≤ x →
        (Q / M) * x ^ (ε / 100) - 1 ≤ (H₂ : ℝ) →
        DivisorBounded (2 * B₀ + 1) α →
        ‖(∑ e ∈ sqfreeDyadic E,
            ∑ q ∈ (Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs),
              (bumpFun ((q : ℝ) / Q) : ℂ) *
                ∑ n₁ ∈ (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n₁ => Nat.Coprime n₁ (q * e)),
                  ∑ n₂ ∈ (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n₂ =>
                      Nat.Coprime n₂ (q * e) ∧ ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧
                      (Nat.Coprime n₁ n₂ ∧ Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)|)),
                    α n₁ * star (α n₂) *
                      ∑ m ∈ (Finset.Icc 1 ⌊4 * M⌋₊).filter (fun m => (q : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a)),
                        bumpC ((m : ℝ) / M)) -
          (((M : ℝ) : ℂ) * bumpHat 0 *
            ∑ e ∈ sqfreeDyadic E,
              ∑ q ∈ (Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs),
                ((bumpFun ((q : ℝ) / Q) / (q : ℝ) : ℝ) : ℂ) *
                  ∑ n₁ ∈ (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n₁ => Nat.Coprime n₁ (q * e)),
                    ∑ n₂ ∈ (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n₂ =>
                        Nat.Coprime n₂ (q * e) ∧ ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧
                        (Nat.Coprime n₁ n₂ ∧ Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)|)),
                      α n₁ * star (α n₂)) -
          ((M : ℝ) : ℂ) * tripleE2 a Q E M K L Δ H₂ α‖ ≤
          C * M * (K * L) ^ 2 / (Q * (Real.log x) ^ A) := by
  obtain ⟨C_p, hCp, hpois⟩ := poisson_ap_uniform hε
  let kB1 : ℕ := ⌈2 * B₀ + 1⌉₊
  obtain ⟨C_lm, hClm, hlm⟩ := log_pow_le_rpow_const (δ := (1 : ℝ)) zero_lt_one (2 * 2 ^ kB1 + ⌈A⌉₊ + 2)
  refine ⟨10000 * C_p * C_lm, by positivity, ?_⟩
  intro x Q E K L M Δ H₂ α hx hK hL hM hKLx hQ1 hQx hE1 hEx hH2 hα
  have hx1 : 1 < x := by linarith
  have hxpos : 0 < x := by linarith
  have hlogx_gt1 : 1 < Real.log x := by
    have h1 : Real.exp 1 < 16 := by linarith [Real.exp_one_lt_d9]
    simpa using Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1 hx)
  have hK1 : 1 ≤ K := (Real.one_le_rpow hx1.le hε.le).trans hK
  have hL1 : 1 ≤ L := (Real.one_le_rpow hx1.le hε.le).trans hL
  have hM1 : 1 ≤ M := (Real.one_le_rpow hx1.le hε.le).trans hM
  have hKL1 : 1 ≤ K * L := one_le_mul_of_one_le_of_one_le hK1 hL1
  have hQpos : 0 < Q := by linarith
  have hMpos : 0 < M := by linarith
  have h4M_ge : 3 * M ≤ (⌊4 * M⌋₊ : ℝ) := by have := Nat.lt_floor_add_one (4 * M); linarith
  have h4KL1 : 1 ≤ ⌊4 * K * L⌋₊ := Nat.le_floor (by norm_cast; linarith)
  set I := Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊
  set Qset := (Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs)
  set Hset := (Finset.Icc (-(H₂ : ℤ)) (H₂ : ℤ)).erase 0
  let Good (n₁ n₂ : ℕ) : Prop := Nat.Coprime n₁ n₂ ∧ Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)|
  have hdiff_eq :
      (∑ e ∈ sqfreeDyadic E, ∑ q ∈ Qset, (bumpFun ((q : ℝ) / Q) : ℂ) *
          ∑ n₁ ∈ I.filter (fun n₁ => Nat.Coprime n₁ (q * e)),
            ∑ n₂ ∈ I.filter (fun n₂ => Nat.Coprime n₂ (q * e) ∧ ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Good n₁ n₂),
              α n₁ * star (α n₂) *
                ∑ m ∈ (Finset.Icc 1 ⌊4 * M⌋₊).filter (fun m => (q : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a)),
                  bumpC ((m : ℝ) / M)) -
      (((M : ℝ) : ℂ) * bumpHat 0 *
        ∑ e ∈ sqfreeDyadic E, ∑ q ∈ Qset, ((bumpFun ((q : ℝ) / Q) / (q : ℝ) : ℝ) : ℂ) *
          ∑ n₁ ∈ I.filter (fun n₁ => Nat.Coprime n₁ (q * e)),
            ∑ n₂ ∈ I.filter (fun n₂ => Nat.Coprime n₂ (q * e) ∧ ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Good n₁ n₂),
              α n₁ * star (α n₂)) -
      ((M : ℝ) : ℂ) * tripleE2 a Q E M K L Δ H₂ α =
      ∑ e ∈ sqfreeDyadic E, ∑ q ∈ Qset, (bumpFun ((q : ℝ) / Q) : ℂ) *
        ∑ n₁ ∈ I.filter (fun n₁ => Nat.Coprime n₁ (q * e)),
          ∑ n₂ ∈ I.filter (fun n₂ => Nat.Coprime n₂ (q * e) ∧ ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Good n₁ n₂),
            α n₁ * star (α n₂) *
              ((∑ m ∈ (Finset.Icc 1 ⌊4 * M⌋₊).filter (fun m => (q : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a)),
                  bumpC ((m : ℝ) / M)) -
                ((M / (q : ℝ) : ℝ) : ℂ) *
                  (bumpHat 0 +
                    ∑ h ∈ Hset, bumpHat ((h : ℝ) * M / (q : ℝ)) *
                      SwitchSqrt.eC (((a : ℝ) * (h : ℝ) * ((((n₁ : ZMod q)⁻¹).val : ℕ) : ℝ)) / (q : ℝ)))) := by
    unfold tripleE2
    change _ - _ - ((M : ℝ) : ℂ) *
        (∑ e ∈ sqfreeDyadic E, ∑ q ∈ Qset, ((bumpFun ((q : ℝ) / Q) / (q : ℝ) : ℝ) : ℂ) *
          ∑ n₁ ∈ I.filter (fun n₁ => Nat.Coprime n₁ (q * e)),
            ∑ n₂ ∈ I.filter (fun n₂ => Nat.Coprime n₂ (q * e) ∧ Nat.Coprime n₁ n₂ ∧
                ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)|),
              α n₁ * star (α n₂) *
                ∑ h ∈ Hset, bumpHat ((h : ℝ) * M / (q : ℝ)) *
                  SwitchSqrt.eC (((a : ℝ) * (h : ℝ) * ((((n₁ : ZMod q)⁻¹).val : ℕ) : ℝ)) / (q : ℝ))) = _
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro e _
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro q _
    have hfil_n2 : ∀ n₁, I.filter (fun n₂ => Nat.Coprime n₂ (q * e) ∧ Nat.Coprime n₁ n₂ ∧
          ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)|) =
        I.filter (fun n₂ => Nat.Coprime n₂ (q * e) ∧ ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Good n₁ n₂) := by
      intro n₁; ext n₂; simp only [Good, Finset.mem_filter]; tauto
    simp_rw [hfil_n2]
    have hmul_pull : ∀ (c₁ c₂ c₃ c₄ : ℂ) (s : Finset ℕ) (f₁ f₂ f₃ f₄ : ℕ → ℂ),
        (∀ x ∈ s, c₁ * f₁ x - c₂ * f₂ x - c₃ * f₃ x = c₄ * f₄ x) →
        c₁ * (∑ x ∈ s, f₁ x) - c₂ * (∑ x ∈ s, f₂ x) - c₃ * (∑ x ∈ s, f₃ x) = c₄ * (∑ x ∈ s, f₄ x) := by
      intro c₁ c₂ c₃ c₄ s f₁ f₂ f₃ f₄ h
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl h
    rw [← mul_assoc (((M : ℝ) : ℂ) * bumpHat 0), ← mul_assoc ((M : ℝ) : ℂ)]
    refine hmul_pull _ _ _ _ _ _ _ _ _ fun n₁ _ => ?_
    refine hmul_pull _ _ _ _ _ _ _ _ _ fun n₂ _ => ?_
    push_cast; ring
  change ‖_ - _ - _‖ ≤ _
  rw [hdiff_eq]
  have hlog4KL : Real.log (⌊4 * K * L⌋₊ : ℝ) + 1 ≤ 5 * Real.log x := by
    have h4KLx : (⌊4 * K * L⌋₊ : ℝ) ≤ 8 * x := (Nat.floor_le (by linarith)).trans (by linarith)
    have hlog8 : Real.log 8 ≤ 3 * Real.log x := by
      have h8x : (8 : ℝ) ≤ x ^ (3 : ℕ) :=
        (by norm_num : (8 : ℝ) ≤ 16 ^ 3).trans (pow_le_pow_left₀ (by norm_num) hx 3)
      have := Real.log_le_log (by norm_num) h8x; rw [Real.log_pow] at this; push_cast at this; linarith
    have h1 := Real.log_le_log (by exact_mod_cast h4KL1) h4KLx
    rw [Real.log_mul (by norm_num) hxpos.ne'] at h1; linarith
  have halpha_l1 : (∑ n ∈ I, ‖α n‖) ≤ 4 * K * L * (5 * Real.log x) ^ (2 ^ kB1) := by
    have hsub : I ⊆ Finset.Icc 1 ⌊4 * K * L⌋₊ := fun n hn => by
      have hfl1 : 1 ≤ ⌊K * L⌋₊ := Nat.le_floor (by norm_cast)
      exact Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hn).1; omega, (Finset.mem_Ioc.mp hn).2⟩
    calc _ ≤ ∑ n ∈ Finset.Icc 1 ⌊4 * K * L⌋₊, (n.divisors.card : ℝ) ^ kB1 :=
          (Finset.sum_le_sum fun n hn => (hα n (Finset.mem_Icc.mp (hsub hn)).1).trans
            (divisors_rpow_le_pow_ceil (Finset.mem_Icc.mp (hsub hn)).1 (by linarith))).trans
            (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => pow_nonneg (Nat.cast_nonneg _) _))
      _ ≤ (⌊4 * K * L⌋₊ : ℝ) * (Real.log (⌊4 * K * L⌋₊ : ℝ) + 1) ^ (2 ^ kB1) := sum_divisors_pow_le_log kB1 h4KL1
      _ ≤ 4 * K * L * (5 * Real.log x) ^ (2 ^ kB1) :=
          mul_le_mul (Nat.floor_le (by linarith))
            (pow_le_pow_left₀ (by have := Real.log_nonneg (by exact_mod_cast h4KL1 : (1 : ℝ) ≤ ⌊4 * K * L⌋₊); linarith) hlog4KL _)
            (pow_nonneg (by have := Real.log_nonneg (by exact_mod_cast h4KL1 : (1 : ℝ) ≤ ⌊4 * K * L⌋₊); linarith) _)
            (by linarith)
  have hpois_err : ∀ q ∈ Qset, ∀ n₁ : ℕ, Nat.Coprime n₁ q →
      ‖(∑ m ∈ (Finset.Icc 1 ⌊4 * M⌋₊).filter (fun m => (q : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a)),
          bumpC ((m : ℝ) / M)) -
        ((M / (q : ℝ) : ℝ) : ℂ) *
          (bumpHat 0 +
            ∑ h ∈ Hset, bumpHat ((h : ℝ) * M / (q : ℝ)) *
              SwitchSqrt.eC (((a : ℝ) * (h : ℝ) * ((((n₁ : ZMod q)⁻¹).val : ℕ) : ℝ)) / (q : ℝ)))‖ ≤
        C_p * x ^ (-(20 : ℝ)) := by
    intro q hq n₁ hnq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
    have hq3Q : (q : ℝ) ≤ 3 * Q := (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2).trans (Nat.floor_le (by linarith))
    let : NeZero q := ⟨by omega⟩
    set a₁ : ℤ := a * ((((n₁ : ZMod q)⁻¹).val : ℕ) : ℤ)
    have hfil : (Finset.Icc 1 ⌊4 * M⌋₊).filter (fun m : ℕ => (q : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a)) =
        (Finset.Icc 1 ⌊4 * M⌋₊).filter (fun m : ℕ => (q : ℤ) ∣ ((m : ℤ) - a₁)) := by
      ext m; simp only [Finset.mem_filter]; exact and_congr_right fun _ => dvd_mul_sub_iff_sub_mul_inv hnq
    have heC_eq : ∀ h : ℤ, ((a : ℝ) * (h : ℝ) * ((((n₁ : ZMod q)⁻¹).val : ℕ) : ℝ)) / (q : ℝ) =
        ((h : ℝ) * (a₁ : ℝ)) / (q : ℝ) := fun h => by dsimp [a₁]; push_cast; ring
    rw [hfil]; simp_rw [heC_eq]
    exact hpois hx1.le hQx hM1 h4M_ge hq1 hq3Q hH2 a₁
  have hcard_e : ((sqfreeDyadic E).card : ℝ) ≤ 2 * x := by
    have h1 : (sqfreeDyadic E).card ≤ ⌊2 * E⌋₊ := (Finset.card_filter_le _ _).trans ((Nat.card_Ioc _ _).le.trans (Nat.sub_le _ _))
    exact (Nat.cast_le.mpr h1).trans ((Nat.floor_le (by linarith)).trans (by linarith))
  have hcard_q : (Qset.card : ℝ) ≤ 3 * x := by
    have h1 : Qset.card ≤ ⌊3 * Q⌋₊ := (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
    exact (Nat.cast_le.mpr h1).trans ((Nat.floor_le (by linarith)).trans (by linarith))
  have hsum_bd : ‖∑ e ∈ sqfreeDyadic E, ∑ q ∈ Qset, (bumpFun ((q : ℝ) / Q) : ℂ) *
        ∑ n₁ ∈ I.filter (fun n₁ => Nat.Coprime n₁ (q * e)),
          ∑ n₂ ∈ I.filter (fun n₂ => Nat.Coprime n₂ (q * e) ∧ ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Good n₁ n₂),
            α n₁ * star (α n₂) *
              ((∑ m ∈ (Finset.Icc 1 ⌊4 * M⌋₊).filter (fun m => (q : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a)),
                  bumpC ((m : ℝ) / M)) -
                ((M / (q : ℝ) : ℝ) : ℂ) *
                  (bumpHat 0 +
                    ∑ h ∈ Hset, bumpHat ((h : ℝ) * M / (q : ℝ)) *
                      SwitchSqrt.eC (((a : ℝ) * (h : ℝ) * ((((n₁ : ZMod q)⁻¹).val : ℕ) : ℝ)) / (q : ℝ))))‖ ≤
      (2 * x) * (3 * x) * (16 * (K * L) ^ 2 * (5 * Real.log x) ^ (2 * 2 ^ kB1)) * (C_p * x ^ (-(20 : ℝ))) := by
    calc _ ≤ ∑ e ∈ sqfreeDyadic E, ∑ q ∈ Qset,
            (16 * (K * L) ^ 2 * (5 * Real.log x) ^ (2 * 2 ^ kB1)) * (C_p * x ^ (-(20 : ℝ))) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun q hq => ?_))
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (bumpFun_nonneg _)]
          refine (mul_le_of_le_one_left (norm_nonneg _) (bumpFun_le_one _)).trans ?_
          calc _ ≤ ∑ n₁ ∈ I.filter (fun n₁ => Nat.Coprime n₁ (q * e)),
                  ∑ n₂ ∈ I.filter (fun n₂ => Nat.Coprime n₂ (q * e) ∧ ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Good n₁ n₂),
                    ‖α n₁‖ * ‖α n₂‖ * (C_p * x ^ (-(20 : ℝ))) :=
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun n₁ hn₁ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun n₂ _ => by
                  rw [norm_mul, norm_mul, norm_star]
                  exact mul_le_mul_of_nonneg_left
                    (hpois_err q hq n₁ (Nat.coprime_mul_iff_right.mp (Finset.mem_filter.mp hn₁).2).1)
                    (mul_nonneg (norm_nonneg _) (norm_nonneg _))))
            _ ≤ (∑ n₁ ∈ I, ‖α n₁‖) * (∑ n₂ ∈ I, ‖α n₂‖) * (C_p * x ^ (-(20 : ℝ))) := by
                have hle1 : (∑ n₁ ∈ I.filter (fun n₁ => Nat.Coprime n₁ (q * e)),
                      ∑ n₂ ∈ I.filter (fun n₂ => Nat.Coprime n₂ (q * e) ∧ ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Good n₁ n₂),
                        ‖α n₁‖ * ‖α n₂‖ * (C_p * x ^ (-(20 : ℝ)))) ≤
                    ∑ n₁ ∈ I, ∑ n₂ ∈ I, ‖α n₁‖ * ‖α n₂‖ * (C_p * x ^ (-(20 : ℝ))) :=
                  (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)).trans
                    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Finset.sum_nonneg fun _ _ => by positivity))
                refine hle1.trans_eq ?_
                calc ∑ n₁ ∈ I, ∑ n₂ ∈ I, ‖α n₁‖ * ‖α n₂‖ * (C_p * x ^ (-(20 : ℝ)))
                    = ∑ n₁ ∈ I, (‖α n₁‖ * (C_p * x ^ (-(20 : ℝ)))) * ∑ n₂ ∈ I, ‖α n₂‖ := by
                      apply Finset.sum_congr rfl; intro n₁ _; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro n₂ _; ring
                  _ = (∑ n₁ ∈ I, ‖α n₁‖ * (C_p * x ^ (-(20 : ℝ)))) * ∑ n₂ ∈ I, ‖α n₂‖ := (Finset.sum_mul _ _ _).symm
                  _ = _ := by rw [← Finset.sum_mul]; ring
            _ ≤ (4 * K * L * (5 * Real.log x) ^ (2 ^ kB1)) * (4 * K * L * (5 * Real.log x) ^ (2 ^ kB1)) *
                  (C_p * x ^ (-(20 : ℝ))) :=
                mul_le_mul_of_nonneg_right (mul_le_mul halpha_l1 halpha_l1 (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)) (by positivity)
            _ = _ := by
                have hpow : (5 * Real.log x) ^ (2 ^ kB1) * (5 * Real.log x) ^ (2 ^ kB1) = (5 * Real.log x) ^ (2 * 2 ^ kB1) := by
                  rw [← pow_add, ← two_mul]
                linear_combination (16 * (K * L) ^ 2 * (C_p * x ^ (-(20 : ℝ)))) * hpow
      _ = ((sqfreeDyadic E).card : ℝ) * (Qset.card : ℝ) *
            (16 * (K * L) ^ 2 * (5 * Real.log x) ^ (2 * 2 ^ kB1)) * (C_p * x ^ (-(20 : ℝ))) := by
          simp only [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul hcard_e hcard_q (Nat.cast_nonneg _) (by linarith)) (by positivity)) (by positivity)
  refine hsum_bd.trans ?_
  have hlog_pow : (5 * Real.log x) ^ (2 * 2 ^ kB1) * (Real.log x) ^ A ≤ C_lm * x := by
    have hlogA : (Real.log x) ^ A ≤ (5 * Real.log x) ^ ⌈A⌉₊ := by
      calc (Real.log x) ^ A ≤ (Real.log x) ^ (⌈A⌉₊ : ℝ) := Real.rpow_le_rpow_of_exponent_le hlogx_gt1.le (Nat.le_ceil A)
        _ = (Real.log x) ^ ⌈A⌉₊ := Real.rpow_natCast _ _
        _ ≤ (5 * Real.log x) ^ ⌈A⌉₊ := pow_le_pow_left₀ (by linarith) (by linarith) _
    have hge1 : (1 : ℝ) ≤ (5 * Real.log x) ^ 2 := one_le_pow₀ (by linarith)
    calc (5 * Real.log x) ^ (2 * 2 ^ kB1) * (Real.log x) ^ A
        ≤ (5 * Real.log x) ^ (2 * 2 ^ kB1) * (5 * Real.log x) ^ ⌈A⌉₊ * (5 * Real.log x) ^ 2 :=
          (mul_le_mul_of_nonneg_left hlogA (by positivity)).trans (le_mul_of_one_le_right (by positivity) hge1)
      _ = (5 * Real.log x) ^ (2 * 2 ^ kB1 + ⌈A⌉₊ + 2) := by rw [← pow_add, ← pow_add]
      _ ≤ C_lm * x ^ (1 : ℝ) := hlm x hx
      _ = C_lm * x := by rw [Real.rpow_one]
  have hx_pow : x ^ (4 : ℕ) * x ^ (-(20 : ℝ)) ≤ 1 := by
    rw [← Real.rpow_natCast x 4, ← Real.rpow_add hxpos]
    exact (Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num)).trans_eq (Real.rpow_zero x)
  rw [le_div_iff₀ (by positivity)]
  calc ((2 * x) * (3 * x) * (16 * (K * L) ^ 2 * (5 * Real.log x) ^ (2 * 2 ^ kB1)) *
          (C_p * x ^ (-(20 : ℝ)))) * (Q * (Real.log x) ^ A)
      = 96 * C_p * (K * L) ^ 2 * Q * x ^ 2 * x ^ (-(20 : ℝ)) *
          ((5 * Real.log x) ^ (2 * 2 ^ kB1) * (Real.log x) ^ A) := by ring
    _ ≤ 96 * C_p * (K * L) ^ 2 * x * x ^ 2 * x ^ (-(20 : ℝ)) * (C_lm * x) := by gcongr
    _ = (96 * C_p * C_lm * (K * L) ^ 2) * (x ^ (4 : ℕ) * x ^ (-(20 : ℝ))) := by ring
    _ ≤ (96 * C_p * C_lm * (K * L) ^ 2) * 1 := mul_le_mul_of_nonneg_left hx_pow (by positivity)
    _ ≤ 10000 * C_p * C_lm * M * (K * L) ^ 2 := by
        have hnn : 0 ≤ C_p * C_lm * (K * L) ^ 2 := by positivity
        have h96 : 96 * (C_p * C_lm * (K * L) ^ 2) ≤ 10000 * (C_p * C_lm * (K * L) ^ 2) * M := by
          calc 96 * (C_p * C_lm * (K * L) ^ 2)
              ≤ 10000 * (C_p * C_lm * (K * L) ^ 2) := by linarith
            _ ≤ _ := le_mul_of_one_le_right (by linarith) hM1
        linarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma dispersion_S3_sub_SMT
    (a : ℤ) (ε A B₀ : ℝ) (C_SW : ℝ → ℝ)
    (hε : 0 < ε) (hA : 0 < A) (hB₀ : 1 ≤ B₀) :
    ∃ C C_log C_Δ : ℝ, 0 < C ∧ 0 < C_log ∧ 0 < C_Δ ∧
      ∀ (x Q E K L M Δ : ℝ) (H₂ : ℕ) (η lam : ℕ → ℂ),
        16 ≤ x → 2 * (a.natAbs : ℝ) + 16 ≤ K * L * M →
        x ^ ε ≤ K → x ^ ε ≤ L → x ^ ε ≤ M →
        K * L ≤ 2 * x → M ≤ 2 * x →
        1 ≤ Q → Q ≤ x → 1 ≤ E → E ≤ x →
        6 * Q * E ≤ K * L / (Real.log x) ^ C_log →
        0 ≤ Δ → Δ ≤ K * L / (Real.log x) ^ C_Δ →
        (Q / M) * x ^ (ε / 100) - 1 ≤ (H₂ : ℝ) →
        DivisorBounded B₀ η → DivisorBounded B₀ lam →
        RoughSupported (z0Param x) η → RoughSupported (z0Param x) lam →
        SiegelWalfiszAt B₀ C_SW K η →
        ‖tripleS3 a Q E M K L (convSeq K L η lam) -
          tripleSMT a Q E M K L (convSeq K L η lam) -
          ((M : ℝ) : ℂ) * tripleE2 a Q E M K L Δ H₂ (convSeq K L η lam)‖ ≤
          C * M * (K * L) ^ 2 / (Q * (Real.log x) ^ A) := by
  obtain ⟨C_b1, C_log1, C_Δ1, hCb1, hClog1, hCΔ1, hbad1⟩ := dispersion_S3_bad_with_m a A B₀ hA hB₀
  obtain ⟨C_b2, C_log2, C_Δ2, hCb2, hClog2, hCΔ2, hbad2⟩ := dispersion_S3_bad_mt a A B₀ hA hB₀
  obtain ⟨C_bdh, C_log3, hCbdh, hClog3, hbdh⟩ := trilinear_conv_bdh ε A B₀ C_SW hε hA hB₀
  obtain ⟨C_g4, hCg4, hgood4⟩ := dispersion_S3_good_poisson a ε A B₀ hε hA hB₀
  let M_bh : ℝ := max 1 ‖bumpHat 0‖
  let C_log : ℝ := max C_log3 (max C_log1 C_log2)
  let C_Δ : ℝ := max C_Δ1 C_Δ2
  let C_tot : ℝ := C_b1 + C_b2 + 2 * M_bh * C_bdh + C_g4
  refine ⟨C_tot, C_log, C_Δ, by positivity, by positivity, by positivity, ?_⟩
  intro x Q E K L M Δ H₂ η lam hx haKLM hK hL hM hKLx hMx hQ1 hQx hE1 hEx hQE hΔ0 hΔ_le hH2 hη hlam hηr hlamr hsw
  have hx1 : 1 < x := by linarith
  have hxpos : 0 < x := by linarith
  have hlogx_gt1 : 1 < Real.log x := by
    have h1 : Real.exp 1 < 16 := by linarith [Real.exp_one_lt_d9]
    simpa using Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1 hx)
  have hK1 : 1 ≤ K := (Real.one_le_rpow hx1.le hε.le).trans hK
  have hL1 : 1 ≤ L := (Real.one_le_rpow hx1.le hε.le).trans hL
  have hM1 : 1 ≤ M := (Real.one_le_rpow hx1.le hε.le).trans hM
  have hKL1 : 1 ≤ K * L := by nlinarith
  have hQpos : 0 < Q := by linarith
  have hMpos : 0 < M := by linarith
  have h4M_ge : 3 * M ≤ (⌊4 * M⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (4 * M)]
  have h4KL1 : 1 ≤ ⌊4 * K * L⌋₊ := Nat.le_floor (by norm_cast; linarith)
  set α : ℕ → ℂ := convSeq K L η lam
  have hα : DivisorBounded (2 * B₀ + 1) α := convSeq_divisorBounded hK1 hL1 (by linarith) hη hlam
  have hrough : RoughSupported (z0Param x) α := convSeq_roughSupported hηr hlamr
  set I := Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊
  set Qset := (Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs)
  set Hset := (Finset.Icc (-(H₂ : ℤ)) (H₂ : ℤ)).erase 0
  set Good : ℕ → ℕ → Prop := fun n₁ n₂ => Nat.Coprime n₁ n₂ ∧ Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)|

  let S3_bad : ℂ := ∑ e ∈ sqfreeDyadic E, ∑ q ∈ Qset, (bumpFun ((q : ℝ) / Q) : ℂ) *
    ∑ n₁ ∈ I.filter (fun n₁ => Nat.Coprime n₁ (q * e)),
      ∑ n₂ ∈ I.filter (fun n₂ => Nat.Coprime n₂ (q * e) ∧ ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ ¬ Good n₁ n₂),
        α n₁ * star (α n₂) * ∑ m ∈ (Finset.Icc 1 ⌊4 * M⌋₊).filter (fun m => (q : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a)),
          bumpC ((m : ℝ) / M)
  let S3_good : ℂ := ∑ e ∈ sqfreeDyadic E, ∑ q ∈ Qset, (bumpFun ((q : ℝ) / Q) : ℂ) *
    ∑ n₁ ∈ I.filter (fun n₁ => Nat.Coprime n₁ (q * e)),
      ∑ n₂ ∈ I.filter (fun n₂ => Nat.Coprime n₂ (q * e) ∧ ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Good n₁ n₂),
        α n₁ * star (α n₂) * ∑ m ∈ (Finset.Icc 1 ⌊4 * M⌋₊).filter (fun m => (q : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a)),
          bumpC ((m : ℝ) / M)
  let S3_full_MT : ℂ := ((M : ℝ) : ℂ) * bumpHat 0 *
    ∑ e ∈ sqfreeDyadic E, ∑ q ∈ Qset, ((bumpFun ((q : ℝ) / Q) / (q : ℝ) : ℝ) : ℂ) *
      ∑ n₁ ∈ I.filter (fun n₁ => Nat.Coprime n₁ (q * e)),
        ∑ n₂ ∈ I.filter (fun n₂ => Nat.Coprime n₂ (q * e) ∧ ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ))),
          α n₁ * star (α n₂)
  let S3_good_MT : ℂ := ((M : ℝ) : ℂ) * bumpHat 0 *
    ∑ e ∈ sqfreeDyadic E, ∑ q ∈ Qset, ((bumpFun ((q : ℝ) / Q) / (q : ℝ) : ℝ) : ℂ) *
      ∑ n₁ ∈ I.filter (fun n₁ => Nat.Coprime n₁ (q * e)),
        ∑ n₂ ∈ I.filter (fun n₂ => Nat.Coprime n₂ (q * e) ∧ ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Good n₁ n₂),
          α n₁ * star (α n₂)
  let S3_bad_MT : ℂ := ((M : ℝ) : ℂ) * bumpHat 0 *
    ∑ e ∈ sqfreeDyadic E, ∑ q ∈ Qset, ((bumpFun ((q : ℝ) / Q) / (q : ℝ) : ℝ) : ℂ) *
      ∑ n₁ ∈ I.filter (fun n₁ => Nat.Coprime n₁ (q * e)),
        ∑ n₂ ∈ I.filter (fun n₂ => Nat.Coprime n₂ (q * e) ∧ ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ ¬ Good n₁ n₂),
          α n₁ * star (α n₂)
  have hS3_split : tripleS3 a Q E M K L α = S3_good + S3_bad := by
    unfold tripleS3; dsimp only [S3_good, S3_bad]
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro e _
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro q _
    rw [← mul_add, ← Finset.sum_add_distrib]; congr 1
    apply Finset.sum_congr rfl; intro n₁ _
    have hsp := Finset.sum_filter_add_sum_filter_not
      (I.filter (fun n₂ => Nat.Coprime n₂ (q * e) ∧ ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ))))
      (fun n₂ => Good n₁ n₂)
      (fun n₂ => α n₁ * star (α n₂) * ∑ m ∈ (Finset.Icc 1 ⌊4 * M⌋₊).filter (fun m => (q : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a)), bumpC ((m : ℝ) / M))
    change (∑ n₂ ∈ I.filter (fun n₂ => Nat.Coprime n₂ (q * e) ∧ ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ))),
        α n₁ * star (α n₂) * ∑ m ∈ (Finset.Icc 1 ⌊4 * M⌋₊).filter (fun m => (q : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a)), bumpC ((m : ℝ) / M)) = _
    rw [← hsp]; congr 1 <;> (refine Finset.sum_congr ?_ (fun _ _ => rfl); ext n₂; simp only [Finset.mem_filter]; tauto)
  have hMT_split : S3_full_MT = S3_good_MT + S3_bad_MT := by
    dsimp only [S3_full_MT, S3_good_MT, S3_bad_MT]
    rw [← mul_add]
    refine congrArg (((M : ℝ) : ℂ) * bumpHat 0 * ·) ?_
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro e _
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro q _
    rw [← mul_add, ← Finset.sum_add_distrib]
    refine congrArg (((bumpFun ((q : ℝ) / Q) / (q : ℝ) : ℝ) : ℂ) * ·) ?_
    apply Finset.sum_congr rfl; intro n₁ _
    have hsp := Finset.sum_filter_add_sum_filter_not
      (I.filter (fun n₂ => Nat.Coprime n₂ (q * e) ∧ ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ))))
      (fun n₂ => Good n₁ n₂) (fun n₂ => α n₁ * star (α n₂))
    rw [← hsp]; congr 1 <;> (refine Finset.sum_congr ?_ (fun _ _ => rfl); ext n₂; simp only [Finset.mem_filter]; tauto)
  have hdecomp : tripleS3 a Q E M K L α - tripleSMT a Q E M K L α - ((M : ℝ) : ℂ) * tripleE2 a Q E M K L Δ H₂ α =
      S3_bad + (S3_good - S3_good_MT - ((M : ℝ) : ℂ) * tripleE2 a Q E M K L Δ H₂ α) - S3_bad_MT +
        (S3_full_MT - tripleSMT a Q E M K L α) := by rw [hS3_split, hMT_split]; ring

  have hQE1 : 6 * Q * E ≤ K * L / (Real.log x) ^ C_log1 :=
    hQE.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (Real.rpow_le_rpow_of_exponent_le hlogx_gt1.le ((le_max_left _ _).trans (le_max_right _ _))))
  have hQE2 : 6 * Q * E ≤ K * L / (Real.log x) ^ C_log2 :=
    hQE.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (Real.rpow_le_rpow_of_exponent_le hlogx_gt1.le ((le_max_right _ _).trans (le_max_right _ _))))
  have hQE3 : 6 * Q * E ≤ K * L / (Real.log x) ^ C_log3 :=
    hQE.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (Real.rpow_le_rpow_of_exponent_le hlogx_gt1.le (le_max_left _ _)))
  have hΔ1 : Δ ≤ K * L / (Real.log x) ^ C_Δ1 :=
    hΔ_le.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (Real.rpow_le_rpow_of_exponent_le hlogx_gt1.le (le_max_left _ _)))
  have hΔ2 : Δ ≤ K * L / (Real.log x) ^ C_Δ2 :=
    hΔ_le.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (Real.rpow_le_rpow_of_exponent_le hlogx_gt1.le (le_max_right _ _)))
  have hB1 : ‖S3_bad‖ ≤ C_b1 * M * (K * L) ^ 2 / (Q * (Real.log x) ^ A) :=
    hbad1 x Q E K L M Δ α hx haKLM hK1 hL1 hM1 hKLx hMx hQ1 hQx hE1 hEx hQE1 hΔ0 hΔ1 hα hrough

  have hB2 : ‖S3_bad_MT‖ ≤ C_b2 * M * (K * L) ^ 2 / (Q * (Real.log x) ^ A) :=
    hbad2 x Q E K L M Δ α hx hK1 hL1 hM1 hKLx hQ1 hQx hE1 hEx hQE2 hΔ0 hΔ2 hα hrough

  have hB3 : ‖S3_full_MT - tripleSMT a Q E M K L α‖ ≤ 2 * M_bh * C_bdh * M * (K * L) ^ 2 / (Q * (Real.log x) ^ A) := by
    let V (s : ℕ) : ℝ := ∑ b ∈ (Finset.range s).filter (fun b => Nat.Coprime b s), ‖∑ n ∈ I, α n * apWeightC (b : ℤ) s n‖ ^ 2
    have hV_nn : ∀ s, 0 ≤ V s := fun s => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hdiff_id : S3_full_MT - tripleSMT a Q E M K L α =
        ((M : ℝ) : ℂ) * bumpHat 0 *
          ∑ e ∈ sqfreeDyadic E, ∑ q ∈ Qset,
            ((bumpFun ((q : ℝ) / Q) / (q : ℝ) * V (q * e) : ℝ) : ℂ) := by
      dsimp only [S3_full_MT]; unfold tripleSMT
      rw [← mul_sub]; congr 1
      rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro e he
      have he1 : 1 ≤ e := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp he).1).1; omega
      rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro q hq
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
      have hvar := dispersion_S3_mt_eq_variance (Nat.mul_pos hq1 he1) I α
      have hrew : ((bumpFun ((q : ℝ) / Q) / ((q : ℝ) * ((q * e).totient : ℝ)) : ℝ) : ℂ) =
          ((bumpFun ((q : ℝ) / Q) / (q : ℝ) : ℝ) : ℂ) * ((1 / ((q * e).totient : ℝ) : ℝ) : ℂ) := by
        push_cast; ring
      dsimp only [I] at hvar
      dsimp only [I, V]
      rw [hrew, mul_assoc ((bumpFun ((q : ℝ) / Q) / (q : ℝ) : ℝ) : ℂ), ← mul_sub, hvar, ← Complex.ofReal_mul]
    rw [hdiff_id, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hMpos.le]
    have hsum_le : ‖∑ e ∈ sqfreeDyadic E, ∑ q ∈ Qset, ((bumpFun ((q : ℝ) / Q) / (q : ℝ) * V (q * e) : ℝ) : ℂ)‖ ≤
        (2 / Q) * ∑ s ∈ Finset.Icc 1 ⌊6 * Q * E⌋₊, (s.divisors.card : ℝ) * V s := by
      have h1 : ‖∑ e ∈ sqfreeDyadic E, ∑ q ∈ Qset, ((bumpFun ((q : ℝ) / Q) / (q : ℝ) * V (q * e) : ℝ) : ℂ)‖ ≤
          (2 / Q) * ∑ e ∈ sqfreeDyadic E, ∑ q ∈ Qset, V (q * e) := by
        rw [Finset.mul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => ?_)
        rw [Finset.mul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
        by_cases hbq : bumpFun ((q : ℝ) / Q) = 0
        · rw [hbq]; simp; exact mul_nonneg (by positivity) (hV_nn _)
        · have hqlo : Q / 2 < (q : ℝ) := by
            by_contra hle; push Not at hle
            exact hbq (bumpFun_eq_zero_of_le ((div_le_iff₀ hQpos).mpr (by linarith)))
          rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (div_nonneg (bumpFun_nonneg _) (Nat.cast_nonneg _)) (hV_nn _))]
          have hbfq : bumpFun ((q : ℝ) / Q) / (q : ℝ) ≤ 2 / Q :=
            (div_le_div₀ zero_le_one (bumpFun_le_one _) (by positivity) hqlo.le).trans_eq (by ring)
          exact mul_le_mul_of_nonneg_right hbfq (hV_nn _)
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [← Finset.sum_product']
      have hmaps : ∀ p ∈ sqfreeDyadic E ×ˢ Qset, p.2 * p.1 ∈ Finset.Icc 1 ⌊6 * Q * E⌋₊ := by
        intro p hp
        obtain ⟨he, hq⟩ := Finset.mem_product.mp hp
        have he1 : 1 ≤ p.1 := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp he).1).1; omega
        have he2 : (p.1 : ℝ) ≤ 2 * E := (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp he).1).2).trans (Nat.floor_le (by positivity))
        have hq1 : 1 ≤ p.2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
        have hq3 : (p.2 : ℝ) ≤ 3 * Q := (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2).trans (Nat.floor_le (by positivity))
        refine Finset.mem_Icc.mpr ⟨Nat.mul_pos hq1 he1, Nat.le_floor ?_⟩
        push_cast; nlinarith
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      apply Finset.sum_le_sum; intro s hs
      have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
      have hconst : (∑ p ∈ (sqfreeDyadic E ×ˢ Qset).filter (fun p => p.2 * p.1 = s), V (p.2 * p.1)) =
          (((sqfreeDyadic E ×ˢ Qset).filter (fun p => p.2 * p.1 = s)).card : ℝ) * V s := by
        rw [Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2]), Finset.sum_const, nsmul_eq_mul]
      rw [hconst]
      refine mul_le_mul_of_nonneg_right ?_ (hV_nn s)
      have hinj : ((sqfreeDyadic E ×ˢ Qset).filter (fun p => p.2 * p.1 = s)).card ≤ s.divisors.card := by
        refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
        · intro p hp
          have hmul : p.2 * p.1 = s := (Finset.mem_filter.mp hp).2
          exact Nat.mem_divisors.mpr ⟨⟨p.2, by rw [mul_comm, hmul]⟩, by omega⟩
        · intro p₁ hp₁ p₂ hp₂ heq
          have h1 : p₁.2 * p₁.1 = s := (Finset.mem_filter.mp hp₁).2
          have h2 : p₂.2 * p₂.1 = s := (Finset.mem_filter.mp hp₂).2
          have hp1pos : 0 < p₁.1 := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).1).1).1; omega
          have h2eq : p₁.2 = p₂.2 := Nat.mul_right_cancel hp1pos (by rw [h1, ← h2, heq])
          exact Prod.ext heq h2eq
      exact_mod_cast hinj
    have h6QE1 : 1 ≤ ⌊6 * Q * E⌋₊ := Nat.le_floor (by
      have hQE1 : 1 ≤ Q * E := one_le_mul_of_one_le_of_one_le hQ1 hE1
      norm_cast; linarith)
    have h6QE_le : (⌊6 * Q * E⌋₊ : ℝ) ≤ K * L / (Real.log x) ^ C_log3 :=
      (Nat.floor_le (by positivity)).trans hQE3
    have hbdh_bd := hbdh x K L hx hK hL hKLx ⌊6 * Q * E⌋₊ h6QE1 h6QE_le η lam hη hlam hsw
    calc M * ‖bumpHat 0‖ * ‖∑ e ∈ sqfreeDyadic E, ∑ q ∈ Qset, ((bumpFun ((q : ℝ) / Q) / (q : ℝ) * V (q * e) : ℝ) : ℂ)‖
        ≤ M * M_bh * ((2 / Q) * (C_bdh * (K * L) ^ 2 / (Real.log x) ^ A)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (le_max_right 1 _) hMpos.le)
            (hsum_le.trans (mul_le_mul_of_nonneg_left hbdh_bd (by positivity))) (norm_nonneg _) (by positivity)
      _ = 2 * M_bh * C_bdh * M * (K * L) ^ 2 / (Q * (Real.log x) ^ A) := by ring

  have hB4 : ‖S3_good - S3_good_MT - ((M : ℝ) : ℂ) * tripleE2 a Q E M K L Δ H₂ α‖ ≤
      C_g4 * M * (K * L) ^ 2 / (Q * (Real.log x) ^ A) :=
    hgood4 x Q E K L M Δ H₂ α hx hK hL hM hKLx hQ1 hQx hE1 hEx hH2 hα
  rw [hdecomp]
  have htri : ‖S3_bad + (S3_good - S3_good_MT - ((M : ℝ) : ℂ) * tripleE2 a Q E M K L Δ H₂ α) - S3_bad_MT +
        (S3_full_MT - tripleSMT a Q E M K L α)‖ ≤
      ‖S3_bad‖ + ‖S3_good - S3_good_MT - ((M : ℝ) : ℂ) * tripleE2 a Q E M K L Δ H₂ α‖ +
        ‖S3_bad_MT‖ + ‖S3_full_MT - tripleSMT a Q E M K L α‖ := by
    have h1 := norm_add_le (S3_bad + (S3_good - S3_good_MT - ((M : ℝ) : ℂ) * tripleE2 a Q E M K L Δ H₂ α) - S3_bad_MT)
      (S3_full_MT - tripleSMT a Q E M K L α)
    have h2 := norm_sub_le (S3_bad + (S3_good - S3_good_MT - ((M : ℝ) : ℂ) * tripleE2 a Q E M K L Δ H₂ α)) S3_bad_MT
    have h3 := norm_add_le S3_bad (S3_good - S3_good_MT - ((M : ℝ) : ℂ) * tripleE2 a Q E M K L Δ H₂ α)
    linarith
  calc _ ≤ C_b1 * M * (K * L) ^ 2 / (Q * (Real.log x) ^ A) +
          C_g4 * M * (K * L) ^ 2 / (Q * (Real.log x) ^ A) +
          C_b2 * M * (K * L) ^ 2 / (Q * (Real.log x) ^ A) +
          2 * M_bh * C_bdh * M * (K * L) ^ 2 / (Q * (Real.log x) ^ A) := by linarith
    _ = C_tot * M * (K * L) ^ 2 / (Q * (Real.log x) ^ A) := by dsimp [C_tot]; ring

end
end MaynardReduction.TripleDispersion
