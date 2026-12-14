import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleLifts
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleSingle
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.UnitAbel
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PacketPoisson

/-
Section 18. Center both dispersion columns for the private smooth weight.
The finite Poisson formula is a consequence of the existing apPacket_cut,
and the mean over units uses the existing centeredUnit Abel estimate.
The shifted-divisor and rough-support arguments are adapted from
TripleRoughDispersionPart1 and Part2 of Goldbach commit
10ed3398bc0117481174ea2782e043bb1e15d31a by Meredith2328.
-/

namespace MaynardReduction.TripleDispersion
open Finset Filter
open scoped BigOperators Topology Classical ComplexConjugate

noncomputable section

theorem natural_packet {M : ℝ} {N : ℕ} (hM : 0 < M) (hn : 3 * M ≤ (N : ℝ))
    (d : ℕ) (a : ℤ) :
    (∑ m ∈ (Finset.Icc 1 N).filter (fun m : ℕ => (d : ℤ) ∣ (m : ℤ) - a),
      bumpC ((m : ℝ) / M)) = FactorRow.apPacket M d a := by
  let S := (Finset.Icc 1 N).filter (fun m : ℕ => (d : ℤ) ∣ (m : ℤ) - a)
  let T : Finset ℕ := S.filter (fun m : ℕ => (m : ℤ) ∈ FactorRow.smoothBox M)
  have hsub : T ⊆ S := Finset.filter_subset _ _
  change (∑ m ∈ S, bumpC ((m : ℝ) / M)) = _
  rw [← Finset.sum_subset hsub]
  · unfold FactorRow.apPacket
    refine Finset.sum_bij (fun (m : ℕ) _ => (m : ℤ)) ?_ ?_ ?_ ?_
    · intro m hm
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).2,
        (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2⟩
    · intro m _ n _ h
      exact Int.ofNat.inj h
    · intro m hm
      obtain ⟨hb, hd⟩ := Finset.mem_filter.mp hm
      have hp := FactorRow.box_pos hM hb
      have h₁ : m ≤ (N : ℤ) := by
        have h₂ : (m : ℝ) ≤ N := by linarith only [hM, hn, (FactorRow.box_mem.mp hb).2]
        exact_mod_cast h₂
      have hcast : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hp.le
      refine ⟨m.toNat, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, ?_⟩, hcast⟩
      · rwa [hcast]
      · rwa [hcast]
    · intro m _
      rw [Int.cast_natCast]
      rfl
  · intro m hm hh
    by_contra h
    have hb : FactorRow.bump ((m : ℝ) / M) ≠ 0 :=
      fun h' => h (by rw [bumpC, bumpFun, h', Complex.ofReal_zero])
    obtain ⟨hl,hu⟩ := FactorRow.bump_support hb
    apply hh
    refine Finset.mem_filter.mpr ⟨hm, FactorRow.box_mem.mpr ?_⟩
    rw [Int.cast_natCast]
    constructor <;> linarith only [(lt_div_iff₀ hM).mp hl, (div_lt_iff₀ hM).mp hu]

theorem packet_zero_split (d H : ℕ) (a : ℤ) (M : ℝ) :
    (∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
      FactorRow.packetMode (M / (d : ℝ)) ((a : ℝ) / (d : ℝ)) h) =
      ((M / (d : ℝ) : ℝ) : ℂ) *
        (bumpHat 0 +
          ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).erase 0,
            bumpHat ((h : ℝ) * M / (d : ℝ)) *
              SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (d : ℝ))) := by
  let F := Finset.Icc (-(H : ℤ)) (H : ℤ)
  have hz : (0 : ℤ) ∈ F := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [← Finset.add_sum_erase F _ hz, mul_add, Finset.mul_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · simp [FactorRow.packetMode, FactorRow.circle, bumpHat]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [FactorRow.packetMode, ← mul_div_assoc, ← mul_div_assoc, mul_assoc]
  rfl

set_option maxHeartbeats 900000 in
theorem poisson_ap_uniform {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x Q M : ℝ} {H N d : ℕ}, 1 ≤ x → Q ≤ x →
      1 ≤ M → 3 * M ≤ (N : ℝ) → 1 ≤ d → (d : ℝ) ≤ 3 * Q →
      (Q / M) * x ^ (ε / 100) - 1 ≤ (H : ℝ) → ∀ a : ℤ,
        ‖(∑ m ∈ (Finset.Icc 1 N).filter (fun m : ℕ => (d : ℤ) ∣ ((m : ℤ) - a)),
            bumpC ((m : ℝ) / M)) -
          ((M / (d : ℝ) : ℝ) : ℂ) *
            (bumpHat 0 +
              ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).erase 0,
                bumpHat ((h : ℝ) * M / (d : ℝ)) *
                  SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (d : ℝ)))‖ ≤
          C * x ^ (-(20 : ℝ)) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (21 / (ε / 100))
  obtain ⟨A, ha, h⟩ := FactorRow.apPacket_cut k
  refine ⟨A * 3 ^ k * 3, by positivity, ?_⟩
  intro x Q M H N d hx hqx hm hn hd hqd hh a
  have hx' := zero_lt_one.trans_le hx
  have hm' := zero_lt_one.trans_le hm
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  let V := x ^ (ε / 100)
  have hv : 0 < V := Real.rpow_pos_of_pos hx' (ε / 100)
  have hcut : V / 3 ≤ ((H : ℝ) + 1) * (M / ((d : ℤ) : ℝ)) := by
    have hden : Q * V ≤ ((H : ℝ) + 1) * M := by
      have hle : (Q / M) * V ≤ (H : ℝ) + 1 := (sub_le_iff_le_add.mp hh)
      exact le_trans (le_of_eq (by field_simp : Q * V = Q / M * V * M))
        (mul_le_mul_of_nonneg_right hle hm'.le)
    rw [Int.cast_natCast, ← mul_div_assoc, div_le_div_iff₀ (by norm_num) hd']
    linarith only [hden, mul_le_mul_of_nonneg_left hqd hv.le]
  have hmode := h (H := H) hm' (by exact_mod_cast hd : 0 < (d : ℤ))
    (by exact div_pos hv (by norm_num) : 0 < V / 3) hcut a
  rw [Int.cast_natCast, packet_zero_split] at hmode
  rw [natural_packet hm' hn]
  refine hmode.trans ?_
  have hk' : 21 ≤ ε / 100 * (k : ℝ) := by
    rw [mul_comm]
    exact ((div_lt_iff₀ (by positivity)).mp hk).le
  have hpow : x ^ (21 : ℝ) ≤ V ^ k := by
    unfold V
    rw [← Real.rpow_mul_natCast hx'.le]
    exact Real.rpow_le_rpow_of_exponent_le hx hk'
  have hdM : (d : ℝ) / M ≤ 3 * x :=
    (div_le_self hd'.le hm).trans (by linarith only [hqd,hqx])
  calc
    _ = A * 3 ^ k * ((d : ℝ) / M) / V ^ k := by
      rw [div_pow]
      field_simp
    _ ≤ A * 3 ^ k * (3 * x) / x ^ (21 : ℝ) := by
      exact div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left hdM (by positivity)) (by positivity) hpow
    _ = (A * 3 ^ k * 3) * x ^ (-(20 : ℝ)) := by
      rw [show -(20 : ℝ) = 1 - 21 by norm_num, Real.rpow_sub hx', Real.rpow_one]
      ring

theorem unit_packet_zero :
    ∃ C : ℝ, 0 < C ∧ ∀ {M : ℝ} {N : ℕ}, 1 ≤ M → 3 * M ≤ (N : ℝ) →
      ‖(∑ n ∈ Finset.Icc 1 N, bumpC ((n : ℝ) / M)) - (M : ℂ) * bumpHat 0‖ ≤ C := by
  obtain ⟨C, hc, h⟩ := FactorRow.apPacket_cut 0
  refine ⟨C, hc, ?_⟩
  intro M N hm hn
  have hm' := zero_lt_one.trans_le hm
  have hp := h (H := 0) (X := 1) hm' (by norm_num : (0 : ℤ) < 1)
    zero_lt_one (by simpa using hm) 0
  have hl := natural_packet hm' hn 1 0
  simp only [Nat.cast_one, one_dvd, Finset.filter_true] at hl
  rw [hl]
  have hp' : ‖FactorRow.apPacket M 1 0 - (M : ℂ) * bumpHat 0‖ ≤ C / M := by
    simpa [FactorRow.packetMode, FactorRow.circle, bumpHat] using hp
  exact hp'.trans (div_le_self hc.le hm)

theorem shift_samples (N : ℕ) (f : ℕ → ℂ) :
    (∑ n ∈ Finset.Icc 1 N, f n) = ∑ j ∈ Finset.range N, f (j + 1) := by
  symm
  refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_Icc.mpr ⟨by omega, Finset.mem_range.mp hj⟩
  · intro i _ j _ hij
    omega
  · intro n hn
    obtain ⟨hi,hu⟩ := Finset.mem_Icc.mp hn
    exact ⟨n - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro _ _
    rfl

set_option maxHeartbeats 750000 in
theorem trivial_completion_bump :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ), 1 ≤ q → ∀ (M : ℝ), 1 ≤ M →
      ∀ (N : ℕ), 3 * M ≤ (N : ℝ) → (N : ℝ) ≤ 4 * M →
        ‖(∑ m ∈ (Finset.Icc 1 N).filter (fun m : ℕ => Nat.Coprime m q),
            bumpC ((m : ℝ) / M)) -
          ((((q.totient : ℝ) / (q : ℝ)) * M : ℝ) : ℂ) * bumpHat 0‖ ≤
          C * (q.divisors.card : ℝ) := by
  obtain ⟨A, ha, h⟩ := FactorRow.unit_smooth_error
  obtain ⟨B, hb, hmass⟩ := unit_packet_zero
  refine ⟨A + B, add_pos ha hb, ?_⟩
  intro q hq M hm N hn hu
  let _ : NeZero q := ⟨by omega⟩
  let v : ℂ := (q.totient : ℂ) / (q : ℂ)
  let S := ∑ n ∈ Finset.Icc 1 N, bumpC ((n : ℝ) / M)
  let P := ∑ m ∈ (Finset.Icc 1 N).filter (fun m : ℕ => Nat.Coprime m q),
    bumpC ((m : ℝ) / M)
  have hv : ‖v‖ ≤ 1 := by
    rw [show v = (((q.totient : ℝ) / (q : ℝ) : ℝ) : ℂ) by simp [v],
      Complex.norm_real, Real.norm_of_nonneg (by positivity), div_le_one (by exact_mod_cast hq)]
    exact_mod_cast Nat.totient_le q
  have hs : ‖P - v * S‖ ≤ A * (q.divisors.card : ℝ) := by
    have hu' := h (m := q) (zero_lt_one.trans_le hm) (by linarith only [hn,hm]) hu
    simp only [FactorRow.centeredUnit, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum] at hu'
    unfold P S
    rw [Finset.sum_filter, shift_samples, shift_samples]
    simpa only [v, FactorRow.unitFlag, ite_mul, one_mul, zero_mul, bumpC, bumpFun,
      Nat.cast_add, Nat.cast_one] using hu'
  have hp : ((((q.totient : ℝ) / (q : ℝ)) * M : ℝ) : ℂ) * bumpHat 0 =
      v * ((M : ℂ) * bumpHat 0) := by
    simp [v, mul_assoc]
  rw [hp]
  have hd : (1 : ℝ) ≤ q.divisors.card := by exact_mod_cast divisors_card_pos_of_pos hq
  calc
    _ = ‖(P - v * S) + v * (S - (M : ℂ) * bumpHat 0)‖ := by
      change ‖P - _‖ = _
      ring_nf
    _ ≤ ‖P - v * S‖ + ‖v‖ * ‖S - (M : ℂ) * bumpHat 0‖ := by
      rw [← norm_mul]
      exact norm_add_le _ _
    _ ≤ A * (q.divisors.card : ℝ) + 1 * B :=
      (add_le_add hs (mul_le_mul hv (hmass hm hn) (norm_nonneg _) zero_le_one))
    _ ≤ _ := by rw [add_mul, one_mul]; exact add_le_add le_rfl (le_mul_of_one_le_right hb.le hd)

open Complex

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma z0Param_one_le {x : ℝ} (hx : 16 ≤ x) : 1 ≤ z0Param x := by
  have hx1 : 1 < x := by linarith
  have hlogx_gt2 : 2 < Real.log x := by
    have h1 : Real.exp 2 < 16 := by
      have he3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have h2 : (Real.exp 1) ^ 2 = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
      have hsq : (Real.exp 1) ^ 2 < 9 := by nlinarith [Real.exp_pos 1]
      linarith
    simpa using Real.log_lt_log (Real.exp_pos 2) (lt_of_lt_of_le h1 hx)
  have hu_pos : 0 < Real.log (Real.log x) := Real.log_pos (by linarith)
  unfold z0Param
  exact Real.one_le_rpow hx1.le (by positivity)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma log_pow_le_z0_sqrt {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 16 ≤ x → (Real.log x) ^ B ≤ C * Real.sqrt (z0Param x) := by
  let U₀ : ℝ := max 1 (240 * B + 10)
  have hU0_pos : 0 < U₀ := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  let C : ℝ := max 1 ((Real.exp U₀) ^ B)
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left 1 _), ?_⟩
  intro x hx
  have hx1 : 1 < x := by linarith
  have hlogx_gt2 : 2 < Real.log x := by
    have h1 : Real.exp 2 < 16 := by
      have he3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have h2 : (Real.exp 1) ^ 2 = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
      have hsq : (Real.exp 1) ^ 2 < 9 := by nlinarith [Real.exp_pos 1]
      linarith
    simpa using Real.log_lt_log (Real.exp_pos 2) (lt_of_lt_of_le h1 hx)
  have hlogx_pos : 0 < Real.log x := by linarith
  set u : ℝ := Real.log (Real.log x)
  have hu_pos : 0 < u := Real.log_pos (by linarith)
  have hz0_ge1 : 1 ≤ z0Param x := z0Param_one_le hx
  by_cases hu_big : U₀ ≤ u
  · have hu1 : 1 ≤ u := (le_max_left 1 _).trans hu_big
    have hu_B : 240 * B + 10 ≤ u := (le_max_right 1 _).trans hu_big
    have hexp_ge : u ^ 5 / 120 ≤ Real.log x := by
      have hsum := Real.sum_le_exp_of_nonneg hu_pos.le 6
      have hterm : u ^ 5 / (Nat.factorial 5 : ℝ) ≤ ∑ i ∈ Finset.range 6, u ^ i / (Nat.factorial i : ℝ) :=
        Finset.single_le_sum (f := fun i => u ^ i / (Nat.factorial i : ℝ))
          (fun i _ => by positivity) (Finset.mem_range.mpr (by decide : 5 < 6))
      have hfac : (Nat.factorial 5 : ℝ) = 120 := by norm_num
      have hexpu : Real.exp u = Real.log x := Real.exp_log hlogx_pos
      linarith [hterm, hsum]
    have hlog_z0 : 2 * B * u ≤ Real.log (z0Param x) := by
      unfold z0Param
      rw [Real.log_rpow (by linarith : 0 < x), one_div_mul_eq_div, le_div_iff₀ (by positivity)]
      have h1 : (2 * B * u) * u ^ 3 = (2 * B) * u ^ 4 := by ring
      rw [h1]
      have h2 : (2 * B) * u ^ 4 * 120 ≤ u ^ 5 := by
        have h3 : (240 * B) * u ^ 4 ≤ u * u ^ 4 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have h4 : u * u ^ 4 = u ^ 5 := by ring
        linarith
      linarith
    have hsqrt_eq : Real.sqrt (z0Param x) = Real.exp ((1 / 2 : ℝ) * Real.log (z0Param x)) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by linarith : 0 < z0Param x), mul_comm]
    have hpow_eq : (Real.log x) ^ B = Real.exp (B * u) := by
      rw [Real.rpow_def_of_pos hlogx_pos, mul_comm]
    have hle1 : (Real.log x) ^ B ≤ Real.sqrt (z0Param x) := by
      rw [hpow_eq, hsqrt_eq]
      exact Real.exp_le_exp.mpr (by linarith)
    exact hle1.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) (le_max_left 1 _))
  · push Not at hu_big
    have hlog_le : Real.log x ≤ Real.exp U₀ := by
      have := Real.exp_le_exp.mpr hu_big.le
      rwa [Real.exp_log hlogx_pos] at this
    have hpow_le : (Real.log x) ^ B ≤ C :=
      (Real.rpow_le_rpow hlogx_pos.le hlog_le hB.le).trans (le_max_right 1 _)
    have hsqrt1 : 1 ≤ Real.sqrt (z0Param x) := by simpa using Real.sqrt_le_sqrt hz0_ge1
    exact hpow_le.trans (le_mul_of_one_le_right (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)).le hsqrt1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma sum_shift_divisors_sq_le (a : ℤ) {M_max N_max : ℕ} (hM : 1 ≤ M_max) (hN : 1 ≤ N_max) :
    (∑ m ∈ Finset.Icc 1 M_max, ∑ n ∈ Finset.Icc 1 N_max,
        ((Int.natAbs ((m : ℤ) * (n : ℤ) - a)).divisors.card : ℝ) ^ 2) ≤
      2 * ((M_max * N_max + a.natAbs : ℕ) : ℝ) *
        (Real.log ((M_max * N_max + a.natAbs : ℕ) : ℝ) + 1) ^ 10 := by
  set X : ℕ := M_max * N_max
  set Y : ℕ := X + a.natAbs
  have hX1 : 1 ≤ X := Nat.mul_pos hM hN
  have hY1 : 1 ≤ Y := by omega
  have hXY : X ≤ Y := by omega
  have hgroup : (∑ m ∈ Finset.Icc 1 M_max, ∑ n ∈ Finset.Icc 1 N_max,
        ((Int.natAbs ((m : ℤ) * (n : ℤ) - a)).divisors.card : ℝ) ^ 2) ≤
      ∑ k ∈ Finset.Icc 1 X, (k.divisors.card : ℝ) * ((Int.natAbs ((k : ℤ) - a)).divisors.card : ℝ) ^ 2 := by
    rw [← Finset.sum_product']
    have hmaps : ∀ p ∈ Finset.Icc 1 M_max ×ˢ Finset.Icc 1 N_max, p.1 * p.2 ∈ Finset.Icc 1 X := by
      intro p hp
      obtain ⟨hm, hn⟩ := Finset.mem_product.mp hp
      exact Finset.mem_Icc.mpr ⟨Nat.mul_pos (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hn).1,
        Nat.mul_le_mul (Finset.mem_Icc.mp hm).2 (Finset.mem_Icc.mp hn).2⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    apply Finset.sum_le_sum; intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hconst : (∑ p ∈ (Finset.Icc 1 M_max ×ˢ Finset.Icc 1 N_max).filter (fun p => p.1 * p.2 = k),
          ((Int.natAbs ((p.1 : ℤ) * (p.2 : ℤ) - a)).divisors.card : ℝ) ^ 2) =
        (((Finset.Icc 1 M_max ×ˢ Finset.Icc 1 N_max).filter (fun p => p.1 * p.2 = k)).card : ℝ) *
          ((Int.natAbs ((k : ℤ) - a)).divisors.card : ℝ) ^ 2 := by
      have hcongr : ∀ p ∈ (Finset.Icc 1 M_max ×ˢ Finset.Icc 1 N_max).filter (fun p => p.1 * p.2 = k),
          ((Int.natAbs ((p.1 : ℤ) * (p.2 : ℤ) - a)).divisors.card : ℝ) ^ 2 =
            ((Int.natAbs ((k : ℤ) - a)).divisors.card : ℝ) ^ 2 := by
        intro p hp
        have hmul : p.1 * p.2 = k := (Finset.mem_filter.mp hp).2
        have hmulZ : (p.1 : ℤ) * (p.2 : ℤ) = (k : ℤ) := by exact_mod_cast hmul
        rw [hmulZ]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hinj : ((Finset.Icc 1 M_max ×ˢ Finset.Icc 1 N_max).filter (fun p => p.1 * p.2 = k)).card ≤ k.divisors.card := by
      refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
      · intro p hp
        have hmul : p.1 * p.2 = k := (Finset.mem_filter.mp hp).2
        exact Nat.mem_divisors.mpr ⟨⟨p.2, hmul.symm⟩, by omega⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1 : p₁.1 * p₁.2 = k := (Finset.mem_filter.mp hp₁).2
        have h2 : p₂.1 * p₂.2 = k := (Finset.mem_filter.mp hp₂).2
        have hp1pos : 0 < p₁.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).1).1
        have h2eq : p₁.2 = p₂.2 := Nat.mul_left_cancel hp1pos (by rw [h1, ← h2, heq])
        exact Prod.ext heq h2eq
    exact_mod_cast hinj
  have hcs : (∑ k ∈ Finset.Icc 1 X, (k.divisors.card : ℝ) * ((Int.natAbs ((k : ℤ) - a)).divisors.card : ℝ) ^ 2) ^ 2 ≤
      (∑ k ∈ Finset.Icc 1 X, (k.divisors.card : ℝ) ^ 2) *
        (∑ k ∈ Finset.Icc 1 X, ((Int.natAbs ((k : ℤ) - a)).divisors.card : ℝ) ^ 4) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 X)
      (fun k => (k.divisors.card : ℝ)) (fun k => ((Int.natAbs ((k : ℤ) - a)).divisors.card : ℝ) ^ 2)
    simpa only [← pow_mul] using h1
  have hsum1 : (∑ k ∈ Finset.Icc 1 X, (k.divisors.card : ℝ) ^ 2) ≤ (Y : ℝ) * (Real.log (Y : ℝ) + 1) ^ 4 := by
    have h1 := sum_divisors_pow_le_log 2 hX1
    have hlogXY : Real.log (X : ℝ) + 1 ≤ Real.log (Y : ℝ) + 1 := add_le_add (Real.log_le_log (by exact_mod_cast (by omega : 0 < X)) (by exact_mod_cast hXY)) le_rfl

    exact h1.trans (mul_le_mul (by exact_mod_cast hXY)
      (pow_le_pow_left₀ (by have : (0 : ℝ) ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX1); linarith) hlogXY 4)
      (by positivity) (Nat.cast_nonneg _))
  have hsum2 : (∑ k ∈ Finset.Icc 1 X, ((Int.natAbs ((k : ℤ) - a)).divisors.card : ℝ) ^ 4) ≤
      2 * (Y : ℝ) * (Real.log (Y : ℝ) + 1) ^ 16 := by
    have hfib : (∑ k ∈ Finset.Icc 1 X, ((Int.natAbs ((k : ℤ) - a)).divisors.card : ℝ) ^ 4) ≤
        2 * ∑ t ∈ Finset.Icc 1 Y, (t.divisors.card : ℝ) ^ 4 := by
      have hdrop0 : (∑ k ∈ Finset.Icc 1 X, ((Int.natAbs ((k : ℤ) - a)).divisors.card : ℝ) ^ 4) =
          ∑ k ∈ (Finset.Icc 1 X).filter (fun k : ℕ => Int.natAbs ((k : ℤ) - a) ≠ 0),
            ((Int.natAbs ((k : ℤ) - a)).divisors.card : ℝ) ^ 4 := by
        rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro k _
        by_cases h0 : Int.natAbs ((k : ℤ) - a) = 0
        · simp [h0]
        · simp [h0]
      rw [hdrop0]
      have hmaps : ∀ k ∈ (Finset.Icc 1 X).filter (fun k : ℕ => Int.natAbs ((k : ℤ) - a) ≠ 0),
          Int.natAbs ((k : ℤ) - a) ∈ Finset.Icc 1 Y := by
        intro k hk
        obtain ⟨hkI, hne0⟩ := Finset.mem_filter.mp hk
        have hkX : k ≤ X := (Finset.mem_Icc.mp hkI).2
        have hleY : Int.natAbs ((k : ℤ) - a) ≤ Y := by
          have h1 : Int.natAbs ((k : ℤ) - a) ≤ k + a.natAbs := by
            have := Int.natAbs_sub_le (k : ℤ) a; simpa using this
          omega
        exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hne0, hleY⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
      apply Finset.sum_le_sum; intro t ht
      have hcard2 : (((Finset.Icc 1 X).filter (fun k : ℕ => Int.natAbs ((k : ℤ) - a) ≠ 0)).filter
          (fun k : ℕ => Int.natAbs ((k : ℤ) - a) = t)).card ≤ 2 := by
        have hsub : (((Finset.Icc 1 X).filter (fun k : ℕ => Int.natAbs ((k : ℤ) - a) ≠ 0)).filter
            (fun k : ℕ => Int.natAbs ((k : ℤ) - a) = t)) ⊆ {(a + (t : ℤ)).toNat, (a - (t : ℤ)).toNat} := by
          intro k hk
          have heq : Int.natAbs ((k : ℤ) - a) = t := (Finset.mem_filter.mp hk).2
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases Int.natAbs_eq ((k : ℤ) - a) with hpos | hneg
          · left; have hkZ : (k : ℤ) = a + (t : ℤ) := by omega
            omega
          · right; have hkZ : (k : ℤ) = a - (t : ℤ) := by omega
            omega
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
      have hcongr : (∑ k ∈ ((Finset.Icc 1 X).filter (fun k : ℕ => Int.natAbs ((k : ℤ) - a) ≠ 0)).filter
            (fun k : ℕ => Int.natAbs ((k : ℤ) - a) = t),
            ((Int.natAbs ((k : ℤ) - a)).divisors.card : ℝ) ^ 4) =
          ((((Finset.Icc 1 X).filter (fun k : ℕ => Int.natAbs ((k : ℤ) - a) ≠ 0)).filter
            (fun k : ℕ => Int.natAbs ((k : ℤ) - a) = t)).card : ℝ) * (t.divisors.card : ℝ) ^ 4 := by
        rw [Finset.sum_congr rfl (fun k hk => by rw [(Finset.mem_filter.mp hk).2]), Finset.sum_const, nsmul_eq_mul]
      rw [hcongr]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard2) (by positivity)
    exact hfib.trans ((mul_le_mul_of_nonneg_left (sum_divisors_pow_le_log 4 hY1) (by norm_num)).trans_eq (by ring))
  have hsq : (∑ k ∈ Finset.Icc 1 X, (k.divisors.card : ℝ) * ((Int.natAbs ((k : ℤ) - a)).divisors.card : ℝ) ^ 2) ^ 2 ≤
      (2 * (Y : ℝ) * (Real.log (Y : ℝ) + 1) ^ 10) ^ 2 := by
    calc _ ≤ ((Y : ℝ) * (Real.log (Y : ℝ) + 1) ^ 4) * (2 * (Y : ℝ) * (Real.log (Y : ℝ) + 1) ^ 16) :=
          hcs.trans (mul_le_mul hsum1 hsum2 (Finset.sum_nonneg fun _ _ => by positivity) (by positivity))
      _ = 2 * (Y : ℝ) ^ 2 * (Real.log (Y : ℝ) + 1) ^ 20 := by ring
      _ ≤ 4 * (Y : ℝ) ^ 2 * (Real.log (Y : ℝ) + 1) ^ 20 := by
          have hnn : 0 ≤ (Y : ℝ) ^ 2 * (Real.log (Y : ℝ) + 1) ^ 20 := by
            have : (0 : ℝ) ≤ Real.log (Y : ℝ) := Real.log_nonneg (by exact_mod_cast hY1); positivity
          linarith
      _ = (2 * (Y : ℝ) * (Real.log (Y : ℝ) + 1) ^ 10) ^ 2 := by ring
  have hYlog : 0 ≤ Real.log (Y : ℝ) + 1 := by
    have : (0 : ℝ) ≤ Real.log (Y : ℝ) := Real.log_nonneg (by exact_mod_cast hY1); linarith
  have hle : (∑ k ∈ Finset.Icc 1 X, (k.divisors.card : ℝ) * ((Int.natAbs ((k : ℤ) - a)).divisors.card : ℝ) ^ 2) ≤
      2 * (Y : ℝ) * (Real.log (Y : ℝ) + 1) ^ 10 := by
    nlinarith [Finset.sum_nonneg (s := Finset.Icc 1 X)
      (f := fun k => (k.divisors.card : ℝ) * ((Int.natAbs ((k : ℤ) - a)).divisors.card : ℝ) ^ 2)
      (fun _ _ => by positivity),
      show 0 ≤ 2 * (Y : ℝ) * (Real.log (Y : ℝ) + 1) ^ 10 by positivity]
  exact hgroup.trans hle

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma inv_totient_le_divisors_div {n : ℕ} (hn : 1 ≤ n) :
    (1 : ℝ) / (n.totient : ℝ) ≤ (n.divisors.card : ℝ) / (n : ℝ) := by
  have h1 := totient_inv_mul_expand hn le_rfl
  simp only [mul_one, Nat.totient_one, Nat.cast_one, div_one, one_mul] at h1
  have hsum : (∑ d ∈ n.divisors.filter (fun d => Squarefree d ∧ Nat.Coprime d 1), (1 : ℝ) / (d.totient : ℝ)) ≤
      (n.divisors.card : ℝ) := by
    calc _ ≤ ∑ _d ∈ n.divisors.filter (fun d => Squarefree d ∧ Nat.Coprime d 1), (1 : ℝ) := by
          apply Finset.sum_le_sum; intro d hd
          have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1) hn
          have hphi1 : (1 : ℝ) ≤ (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd1
          exact div_le_one_of_le₀ hphi1 (by positivity)
      _ = (((n.divisors.filter (fun d => Squarefree d ∧ Nat.Coprime d 1)).card : ℕ) : ℝ) := by simp
      _ ≤ (n.divisors.card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hle : (n : ℝ) / (n.totient : ℝ) ≤ (n.divisors.card : ℝ) := h1.le.trans hsum
  calc (1 : ℝ) / (n.totient : ℝ) = ((n : ℝ) / (n.totient : ℝ)) / (n : ℝ) := by field_simp
    _ ≤ (n.divisors.card : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right hle hnpos.le

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma log_pow_le_rpow_const {δ : ℝ} (hδ : 0 < δ) (P : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 16 ≤ x → (5 * Real.log x) ^ P ≤ C * x ^ δ := by
  cases P with
  | zero =>
    refine ⟨1, zero_lt_one, fun x hx => ?_⟩
    have h1 : (1 : ℝ) ≤ x ^ δ := Real.one_le_rpow (by linarith) hδ.le
    simpa using h1
  | succ m =>
    set P : ℕ := m + 1
    have hPpos : (0 : ℝ) < (P : ℝ) := by positivity
    let η : ℝ := δ / (P : ℝ)
    have hη : 0 < η := div_pos hδ hPpos
    refine ⟨(5 / η) ^ P, by positivity, fun x hx => ?_⟩
    have hxpos : 0 < x := by linarith
    have h1 := Real.add_one_le_exp (η * Real.log x)
    rw [show Real.exp (η * Real.log x) = x ^ η by rw [Real.rpow_def_of_pos hxpos, mul_comm]] at h1
    have h2 : 5 * Real.log x ≤ (5 / η) * x ^ η := by
      have : η * Real.log x ≤ x ^ η := by linarith
      calc 5 * Real.log x = (5 / η) * (η * Real.log x) := by field_simp
        _ ≤ (5 / η) * x ^ η := mul_le_mul_of_nonneg_left this (by positivity)
    calc (5 * Real.log x) ^ P ≤ ((5 / η) * x ^ η) ^ P :=
          pow_le_pow_left₀ (by have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ x); positivity) h2 P
      _ = (5 / η) ^ P * (x ^ η) ^ P := mul_pow _ _ _
      _ = (5 / η) ^ P * x ^ δ := by
          rw [← Real.rpow_natCast (x ^ η) P, ← Real.rpow_mul hxpos.le]
          congr 2; dsimp [η]; field_simp

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma trilinearDisc_eq_convSeq {a : ℤ} {q : ℕ} {K L M : ℝ}
    (hK : 1 ≤ K) (hL : 1 ≤ L) (η lam β : ℕ → ℂ) :
    trilinearDisc a q K L M η lam β =
      ∑ m ∈ dyadicIoc M, β m *
        ∑ n ∈ Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊,
          convSeq K L η lam n * apWeightC a q (m * n) := by
  unfold trilinearDisc
  have h1 : (∑ m ∈ dyadicIoc M, β m *
        ∑ n ∈ Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊, convSeq K L η lam n * apWeightC a q (m * n)) =
      ∑ m ∈ dyadicIoc M, ∑ k ∈ dyadicIoc K, ∑ ℓ ∈ dyadicIoc L,
        η k * lam ℓ * β m * apWeightC a q (k * ℓ * m) := by
    apply Finset.sum_congr rfl; intro m _
    rw [convSeq_sum_eq (zero_le_one.trans hK) (zero_le_one.trans hL) η lam (fun n => apWeightC a q (m * n)), Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro ℓ _
    rw [show m * (k * ℓ) = k * ℓ * m by ring]; ring
  rw [h1]
  symm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro k _
  rw [Finset.sum_comm]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma dvd_mul_sub_iff_sub_mul_inv {a : ℤ} {q m n : ℕ} [NeZero q]
    (hnq : Nat.Coprime n q) :
    ((q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a)) ↔
      ((q : ℤ) ∣ ((m : ℤ) - a * ((((n : ZMod q)⁻¹).val : ℕ) : ℤ))) := by
  have hu : IsUnit (n : ZMod q) := (ZMod.isUnit_iff_coprime n q).mpr hnq
  have hval : (((((n : ZMod q)⁻¹).val : ℕ) : ZMod q)) = (n : ZMod q)⁻¹ := ZMod.natCast_zmod_val _
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [sub_eq_zero, sub_eq_zero, hval]
  constructor
  · intro h
    calc (m : ZMod q) = (m : ZMod q) * ((n : ZMod q) * (n : ZMod q)⁻¹) := by
          rw [ZMod.mul_inv_of_unit _ hu, mul_one]
      _ = ((m : ZMod q) * (n : ZMod q)) * (n : ZMod q)⁻¹ := (mul_assoc _ _ _).symm
      _ = (a : ZMod q) * (n : ZMod q)⁻¹ := by rw [h]
  · intro h
    calc (m : ZMod q) * (n : ZMod q) = (a : ZMod q) * ((n : ZMod q)⁻¹ * (n : ZMod q)) := by
          rw [h, mul_assoc]
      _ = (a : ZMod q) * 1 := by rw [mul_comm (n : ZMod q)⁻¹, ZMod.mul_inv_of_unit _ hu]
      _ = (a : ZMod q) := mul_one _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma dispersion_S1_sub_SMT
    (a : ℤ) (ε A B₀ : ℝ) (hε : 0 < ε) (_hA : 0 < A) (hB₀ : 1 ≤ B₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x Q E K L M : ℝ) (α : ℕ → ℂ),
        16 ≤ x → x ^ ε ≤ K → x ^ ε ≤ L → x ^ ε ≤ M → K * L ≤ 2 * x →
        1 ≤ Q → Q ≤ x → 1 ≤ E → E ≤ x →
        DivisorBounded (2 * B₀ + 1) α →
        ‖tripleS1 a Q E M K L α - tripleSMT a Q E M K L α‖ ≤
          C * M * (K * L) ^ 2 / (Q * (Real.log x) ^ A) := by
  obtain ⟨C_tc, hCtc, htc⟩ := trivial_completion_bump
  let kB1 : ℕ := ⌈2 * B₀ + 1⌉₊
  let P_exp : ℕ := 2 * 2 ^ kB1 + 10 + ⌈A⌉₊
  obtain ⟨C_lm, hClm, hlm⟩ := log_pow_le_rpow_const hε P_exp
  refine ⟨10000 * C_tc * C_lm, by positivity, ?_⟩
  intro x Q E K L M α hx hK hL hM hKLx hQ1 hQx hE1 hEx hα
  have hx1 : 1 < x := by linarith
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
  have h3Q1 : 1 ≤ ⌊3 * Q⌋₊ := Nat.le_floor (by norm_cast; linarith)
  have h2E1 : 1 ≤ ⌊2 * E⌋₊ := Nat.le_floor (by norm_cast; linarith)
  have hlog_bd : ∀ Y : ℕ, 1 ≤ Y → (Y : ℝ) ≤ 8 * x → Real.log (Y : ℝ) + 1 ≤ 5 * Real.log x := by
    intro Y hY1 hYx
    have hlog8 : Real.log 8 ≤ 3 * Real.log x := by
      have h8x : (8 : ℝ) ≤ x ^ (3 : ℕ) :=
        (by norm_num : (8 : ℝ) ≤ 16 ^ 3).trans (pow_le_pow_left₀ (by norm_num) hx 3)
      have := Real.log_le_log (by norm_num) h8x
      rw [Real.log_pow] at this; push_cast at this; linarith
    have h1 := Real.log_le_log (by exact_mod_cast hY1) hYx
    rw [Real.log_mul (by norm_num) (by linarith : x ≠ 0)] at h1
    linarith
  set I : Finset ℕ := Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊
  have halpha_l1 : ∀ (q e : ℕ),
      ‖∑ n ∈ I.filter (fun n => Nat.Coprime n (q * e)), α n‖ ≤ 4 * K * L * (5 * Real.log x) ^ (2 ^ kB1) := by
    intro q e
    have hsub : I.filter (fun n => Nat.Coprime n (q * e)) ⊆ Finset.Icc 1 ⌊4 * K * L⌋₊ := fun n hn => by
      have h1 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1
      have hfl1 : 1 ≤ ⌊K * L⌋₊ := Nat.le_floor (by norm_cast)
      exact Finset.mem_Icc.mpr ⟨by omega, h1.2⟩
    calc _ ≤ ∑ n ∈ I.filter (fun n => Nat.Coprime n (q * e)), ‖α n‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 ⌊4 * K * L⌋₊, (n.divisors.card : ℝ) ^ kB1 :=
          (Finset.sum_le_sum fun n hn => (hα n (Finset.mem_Icc.mp (hsub hn)).1).trans
            (divisors_rpow_le_pow_ceil (Finset.mem_Icc.mp (hsub hn)).1 (by linarith))).trans
            (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
      _ ≤ (⌊4 * K * L⌋₊ : ℝ) * (Real.log (⌊4 * K * L⌋₊ : ℝ) + 1) ^ (2 ^ kB1) := sum_divisors_pow_le_log kB1 h4KL1
      _ ≤ 4 * K * L * (5 * Real.log x) ^ (2 ^ kB1) :=
          mul_le_mul (Nat.floor_le (by positivity))
            (pow_le_pow_left₀ (by have := Real.log_nonneg (by exact_mod_cast h4KL1 : (1 : ℝ) ≤ ⌊4 * K * L⌋₊); linarith)
              (hlog_bd _ h4KL1 ((Nat.floor_le (by positivity)).trans (by linarith))) _) (by positivity) (by positivity)
  have hdiff_eq : tripleS1 a Q E M K L α - tripleSMT a Q E M K L α =
      ∑ e ∈ sqfreeDyadic E,
        ∑ q ∈ (Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs),
          ((bumpFun ((q : ℝ) / Q) / ((q.totient : ℝ) * ((q * e).totient : ℝ)) : ℝ) : ℂ) *
            (((‖∑ n ∈ I.filter (fun n => Nat.Coprime n (q * e)), α n‖ ^ 2 : ℝ) : ℂ)) *
            ((∑ m ∈ (Finset.Icc 1 ⌊4 * M⌋₊).filter (fun m => Nat.Coprime m q), bumpC ((m : ℝ) / M)) -
              ((((q.totient : ℝ) / (q : ℝ)) * M : ℝ) : ℂ) * bumpHat 0) := by
    unfold tripleS1 tripleSMT
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro e he
    have he1 : 1 ≤ e := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp he).1).1; omega
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
    have hphi_q : (q.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq1).ne'
    have hphi_qe : ((q * e).totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (Nat.mul_pos hq1 he1)).ne'
    have hq_ne : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    dsimp only [I]
    push_cast
    field_simp [hphi_q, hphi_qe, hq_ne]
  rw [hdiff_eq]
  have hterm_bd : ∀ e ∈ sqfreeDyadic E, ∀ q ∈ (Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs),
      ‖((bumpFun ((q : ℝ) / Q) / ((q.totient : ℝ) * ((q * e).totient : ℝ)) : ℝ) : ℂ) *
          (((‖∑ n ∈ I.filter (fun n => Nat.Coprime n (q * e)), α n‖ ^ 2 : ℝ) : ℂ)) *
          ((∑ m ∈ (Finset.Icc 1 ⌊4 * M⌋₊).filter (fun m => Nat.Coprime m q), bumpC ((m : ℝ) / M)) -
            ((((q.totient : ℝ) / (q : ℝ)) * M : ℝ) : ℂ) * bumpHat 0)‖ ≤
        (C_tc * 64 * (K * L) ^ 2 * (5 * Real.log x) ^ (2 * 2 ^ kB1) / (Q ^ 2 * E)) *
          ((e.divisors.card : ℝ) * ((q.divisors.card : ℝ) ^ 3)) := by
    intro e he q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
    have he1 : 1 ≤ e := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp he).1).1; omega
    have he_gt : E < (e : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp he).1).1)
    by_cases hbq : bumpFun ((q : ℝ) / Q) = 0
    · rw [hbq]; simp; positivity
    · have hqlo : Q / 2 < (q : ℝ) := by
        by_contra hle; push Not at hle
        exact hbq (bumpFun_eq_zero_of_le ((div_le_iff₀ hQpos).mpr (by linarith)))
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg (bumpFun_nonneg _) (by positivity)),
        Real.norm_of_nonneg (sq_nonneg _)]
      have htc_q := htc q hq1 M hM1 ⌊4 * M⌋₊ h4M_ge (Nat.floor_le (by positivity))
      have halpha_sq : ‖∑ n ∈ I.filter (fun n => Nat.Coprime n (q * e)), α n‖ ^ 2 ≤
          16 * (K * L) ^ 2 * (5 * Real.log x) ^ (2 * 2 ^ kB1) := by
        calc _ ≤ (4 * K * L * (5 * Real.log x) ^ (2 ^ kB1)) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (halpha_l1 q e) 2
          _ = 16 * (K * L) ^ 2 * (5 * Real.log x) ^ (2 * 2 ^ kB1) := by rw [mul_pow, mul_pow, ← pow_mul]; ring
      have hphi_inv : bumpFun ((q : ℝ) / Q) / ((q.totient : ℝ) * ((q * e).totient : ℝ)) ≤
          4 * ((q.divisors.card : ℝ) ^ 2) * (e.divisors.card : ℝ) / (Q ^ 2 * E) := by
        have hinv1 := inv_totient_le_divisors_div hq1
        have hinv2 := inv_totient_le_divisors_div (Nat.mul_pos hq1 he1)
        have hmul_div : ((q * e).divisors.card : ℝ) ≤ (q.divisors.card : ℝ) * (e.divisors.card : ℝ) := by
          exact_mod_cast card_divisors_mul_le hq1 he1
        have hqe_lo : Q ^ 2 * E / 4 ≤ (q : ℝ) * ((q * e : ℕ) : ℝ) := by
          have hqsq : Q ^ 2 / 4 ≤ (q : ℝ) * (q : ℝ) := by nlinarith
          push_cast; rw [← mul_assoc]
          exact (mul_le_mul hqsq he_gt.le (by positivity) (by positivity)).trans_eq' (by ring)
        calc bumpFun ((q : ℝ) / Q) / ((q.totient : ℝ) * ((q * e).totient : ℝ))
            ≤ 1 * ((1 / (q.totient : ℝ)) * (1 / ((q * e).totient : ℝ))) := by
              rw [one_mul, one_div_mul_one_div]
              exact div_le_div_of_nonneg_right (bumpFun_le_one _) (by positivity)
          _ ≤ ((q.divisors.card : ℝ) / (q : ℝ)) * (((q * e).divisors.card : ℝ) / ((q * e : ℕ) : ℝ)) := by
              rw [one_mul]; exact mul_le_mul hinv1 hinv2 (by positivity) (by positivity)
          _ ≤ ((q.divisors.card : ℝ) / (q : ℝ)) * (((q.divisors.card : ℝ) * (e.divisors.card : ℝ)) / ((q * e : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hmul_div (by positivity)) (by positivity)
          _ = ((q.divisors.card : ℝ) ^ 2 * (e.divisors.card : ℝ)) / ((q : ℝ) * ((q * e : ℕ) : ℝ)) := by ring
          _ ≤ ((q.divisors.card : ℝ) ^ 2 * (e.divisors.card : ℝ)) / (Q ^ 2 * E / 4) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hqe_lo
          _ = 4 * ((q.divisors.card : ℝ) ^ 2) * (e.divisors.card : ℝ) / (Q ^ 2 * E) := by ring
      calc _ ≤ (4 * ((q.divisors.card : ℝ) ^ 2) * (e.divisors.card : ℝ) / (Q ^ 2 * E)) *
              (16 * (K * L) ^ 2 * (5 * Real.log x) ^ (2 * 2 ^ kB1)) * (C_tc * (q.divisors.card : ℝ)) :=
            mul_le_mul (mul_le_mul hphi_inv halpha_sq (sq_nonneg _) (by positivity)) htc_q (norm_nonneg _) (by positivity)
        _ = _ := by ring
  have hsum_e : (∑ e ∈ sqfreeDyadic E, (e.divisors.card : ℝ)) ≤ 2 * E * (5 * Real.log x) ^ 2 := by
    have hsub : sqfreeDyadic E ⊆ Finset.Icc 1 ⌊2 * E⌋₊ := fun e he => by
      have h1 := Finset.mem_Ioc.mp (Finset.mem_filter.mp he).1
      exact Finset.mem_Icc.mpr ⟨by omega, h1.2⟩
    calc _ ≤ ∑ e ∈ Finset.Icc 1 ⌊2 * E⌋₊, (e.divisors.card : ℝ) ^ 1 := by
          simpa using Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ (⌊2 * E⌋₊ : ℝ) * (Real.log (⌊2 * E⌋₊ : ℝ) + 1) ^ (2 ^ 1) := sum_divisors_pow_le_log 1 h2E1
      _ ≤ 2 * E * (5 * Real.log x) ^ 2 := by
          simpa using mul_le_mul (Nat.floor_le (by positivity))
            (pow_le_pow_left₀ (by have := Real.log_nonneg (by exact_mod_cast h2E1 : (1 : ℝ) ≤ ⌊2 * E⌋₊); linarith)
              (hlog_bd _ h2E1 ((Nat.floor_le (by positivity)).trans (by linarith))) 2) (by positivity) (by positivity)
  have hsum_q : (∑ q ∈ (Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs), ((q.divisors.card : ℝ) ^ 3)) ≤
      3 * Q * (5 * Real.log x) ^ 8 := by
    calc _ ≤ ∑ q ∈ Finset.Icc 1 ⌊3 * Q⌋₊, ((q.divisors.card : ℝ) ^ 3) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      _ ≤ (⌊3 * Q⌋₊ : ℝ) * (Real.log (⌊3 * Q⌋₊ : ℝ) + 1) ^ (2 ^ 3) := sum_divisors_pow_le_log 3 h3Q1
      _ ≤ 3 * Q * (5 * Real.log x) ^ 8 := by
          simpa using mul_le_mul (Nat.floor_le (by positivity))
            (pow_le_pow_left₀ (by have := Real.log_nonneg (by exact_mod_cast h3Q1 : (1 : ℝ) ≤ ⌊3 * Q⌋₊); linarith)
              (hlog_bd _ h3Q1 ((Nat.floor_le (by positivity)).trans (by linarith))) 8) (by positivity) (by positivity)
  have hlog_save : (5 * Real.log x) ^ (2 * 2 ^ kB1 + 10) ≤ C_lm * M / (Real.log x) ^ A := by
    have hlogA : (Real.log x) ^ A ≤ (5 * Real.log x) ^ ⌈A⌉₊ := by
      calc (Real.log x) ^ A ≤ (Real.log x) ^ (⌈A⌉₊ : ℝ) := Real.rpow_le_rpow_of_exponent_le hlogx_gt1.le (Nat.le_ceil A)
        _ = (Real.log x) ^ ⌈A⌉₊ := Real.rpow_natCast _ _
        _ ≤ (5 * Real.log x) ^ ⌈A⌉₊ := pow_le_pow_left₀ (by linarith) (by linarith) _
    rw [le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) A)]
    calc (5 * Real.log x) ^ (2 * 2 ^ kB1 + 10) * (Real.log x) ^ A
        ≤ (5 * Real.log x) ^ (2 * 2 ^ kB1 + 10) * (5 * Real.log x) ^ ⌈A⌉₊ :=
          mul_le_mul_of_nonneg_left hlogA (by positivity)
      _ = (5 * Real.log x) ^ P_exp := by rw [← pow_add]
      _ ≤ C_lm * x ^ ε := hlm x hx
      _ ≤ C_lm * M := mul_le_mul_of_nonneg_left hM hClm.le
  calc ‖∑ e ∈ sqfreeDyadic E, ∑ q ∈ (Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs), _‖
      ≤ ∑ e ∈ sqfreeDyadic E, ∑ q ∈ (Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs),
          (C_tc * 64 * (K * L) ^ 2 * (5 * Real.log x) ^ (2 * 2 ^ kB1) / (Q ^ 2 * E)) *
            ((e.divisors.card : ℝ) * ((q.divisors.card : ℝ) ^ 3)) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun e he =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun q hq => hterm_bd e he q hq))
    _ = (C_tc * 64 * (K * L) ^ 2 * (5 * Real.log x) ^ (2 * 2 ^ kB1) / (Q ^ 2 * E)) *
          (∑ e ∈ sqfreeDyadic E, (e.divisors.card : ℝ)) *
          (∑ q ∈ (Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs), ((q.divisors.card : ℝ) ^ 3)) := by
        calc ∑ e ∈ sqfreeDyadic E, ∑ q ∈ (Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs),
              (C_tc * 64 * (K * L) ^ 2 * (5 * Real.log x) ^ (2 * 2 ^ kB1) / (Q ^ 2 * E)) *
                ((e.divisors.card : ℝ) * ((q.divisors.card : ℝ) ^ 3))
            = ∑ e ∈ sqfreeDyadic E,
                ((C_tc * 64 * (K * L) ^ 2 * (5 * Real.log x) ^ (2 * 2 ^ kB1) / (Q ^ 2 * E)) * (e.divisors.card : ℝ)) *
                  ∑ q ∈ (Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs), ((q.divisors.card : ℝ) ^ 3) := by
              apply Finset.sum_congr rfl; intro e _
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro q _; ring
          _ = (∑ e ∈ sqfreeDyadic E,
                (C_tc * 64 * (K * L) ^ 2 * (5 * Real.log x) ^ (2 * 2 ^ kB1) / (Q ^ 2 * E)) * (e.divisors.card : ℝ)) *
                (∑ q ∈ (Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs), ((q.divisors.card : ℝ) ^ 3)) :=
              (Finset.sum_mul _ _ _).symm
          _ = _ := by rw [← Finset.mul_sum]
    _ ≤ (C_tc * 64 * (K * L) ^ 2 * (5 * Real.log x) ^ (2 * 2 ^ kB1) / (Q ^ 2 * E)) *
          (2 * E * (5 * Real.log x) ^ 2) * (3 * Q * (5 * Real.log x) ^ 8) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsum_e (by positivity)) hsum_q (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    _ = (384 * C_tc) * ((K * L) ^ 2 / Q) * (5 * Real.log x) ^ (2 * 2 ^ kB1 + 10) := by
        have hEne : E ≠ 0 := by linarith
        have hQne : Q ≠ 0 := hQpos.ne'
        rw [show 2 * 2 ^ kB1 + 10 = 2 * 2 ^ kB1 + 2 + 8 by ring, pow_add, pow_add]; field_simp [hEne, hQne]; ring
    _ ≤ (384 * C_tc) * ((K * L) ^ 2 / Q) * (C_lm * M / (Real.log x) ^ A) :=
        mul_le_mul_of_nonneg_left hlog_save (by positivity)
    _ ≤ 10000 * C_tc * C_lm * M * (K * L) ^ 2 / (Q * (Real.log x) ^ A) := by
        have hnn : 0 ≤ C_tc * C_lm * M * (K * L) ^ 2 / (Q * (Real.log x) ^ A) := by positivity
        have hrew : (384 * C_tc) * ((K * L) ^ 2 / Q) * (C_lm * M / (Real.log x) ^ A) =
            384 * (C_tc * C_lm * M * (K * L) ^ 2 / (Q * (Real.log x) ^ A)) := by ring
        have hrew2 : 10000 * C_tc * C_lm * M * (K * L) ^ 2 / (Q * (Real.log x) ^ A) =
            10000 * (C_tc * C_lm * M * (K * L) ^ 2 / (Q * (Real.log x) ^ A)) := by ring
        linarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma dispersion_S2_sub_SMT
    (a : ℤ) (ε A B₀ : ℝ) (hε : 0 < ε) (_hA : 0 < A) (hB₀ : 1 ≤ B₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x Q E K L M : ℝ) (H₁ : ℕ) (α : ℕ → ℂ),
        16 ≤ x → x ^ ε ≤ K → x ^ ε ≤ L → x ^ ε ≤ M → K * L ≤ 2 * x →
        1 ≤ Q → Q ≤ x → 1 ≤ E → E ≤ x →
        (Q / M) * x ^ (ε / 100) - 1 ≤ (H₁ : ℝ) →
        DivisorBounded (2 * B₀ + 1) α →
        ‖tripleS2 a Q E M K L α - tripleSMT a Q E M K L α - ((M : ℝ) : ℂ) * tripleE1 a Q E M K L H₁ α‖ ≤
          C * M * (K * L) ^ 2 / (Q * (Real.log x) ^ A) := by
  obtain ⟨C_p, hCp, hpois⟩ := poisson_ap_uniform hε
  let kB1 : ℕ := ⌈2 * B₀ + 1⌉₊
  obtain ⟨C_lm, hClm, hlm⟩ := log_pow_le_rpow_const (δ := (1 : ℝ)) zero_lt_one (2 * 2 ^ kB1 + ⌈A⌉₊ + 2)
  refine ⟨10000 * C_p * C_lm, by positivity, ?_⟩
  intro x Q E K L M H₁ α hx hK hL hM hKLx hQ1 hQx hE1 hEx hH1 hα
  have hx1 : 1 < x := by linarith
  have hxpos : 0 < x := by linarith
  have hlogx_gt1 : 1 < Real.log x := by
    have h1 : Real.exp 1 < 16 := by linarith [Real.exp_one_lt_d9]
    simpa using Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1 hx)
  have hK1 : 1 ≤ K := (Real.one_le_rpow hx1.le hε.le).trans hK
  have hL1 : 1 ≤ L := (Real.one_le_rpow hx1.le hε.le).trans hL
  have hM1 : 1 ≤ M := (Real.one_le_rpow hx1.le hε.le).trans hM
  have hKL1 : 1 ≤ K * L := by nlinarith
  have hMpos : 0 < M := by linarith
  have hQpos : 0 < Q := by linarith
  have h4M_ge : 3 * M ≤ (⌊4 * M⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (4 * M)]
  have h4KL1 : 1 ≤ ⌊4 * K * L⌋₊ := Nat.le_floor (by norm_cast; linarith)
  have hlog4KL : Real.log (⌊4 * K * L⌋₊ : ℝ) + 1 ≤ 5 * Real.log x := by
    have h4KLx : (⌊4 * K * L⌋₊ : ℝ) ≤ 8 * x := (Nat.floor_le (by positivity)).trans (by linarith)
    have hlog8 : Real.log 8 ≤ 3 * Real.log x := by
      have h8x : (8 : ℝ) ≤ x ^ (3 : ℕ) :=
        (by norm_num : (8 : ℝ) ≤ 16 ^ 3).trans (pow_le_pow_left₀ (by norm_num) hx 3)
      have := Real.log_le_log (by norm_num) h8x
      rw [Real.log_pow] at this; push_cast at this; linarith
    have h1 := Real.log_le_log (by exact_mod_cast h4KL1) h4KLx
    rw [Real.log_mul (by norm_num) hxpos.ne'] at h1; linarith
  set I : Finset ℕ := Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊
  set Hset : Finset ℤ := (Finset.Icc (-(H₁ : ℤ)) (H₁ : ℤ)).erase 0
  have halpha_l1 : ∀ (q e : ℕ),
      (∑ n ∈ I.filter (fun n => Nat.Coprime n (q * e)), ‖α n‖) ≤ 4 * K * L * (5 * Real.log x) ^ (2 ^ kB1) := by
    intro q e
    have hsub : I.filter (fun n => Nat.Coprime n (q * e)) ⊆ Finset.Icc 1 ⌊4 * K * L⌋₊ := fun n hn => by
      have h1 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1
      have hfl1 : 1 ≤ ⌊K * L⌋₊ := Nat.le_floor (by norm_cast)
      exact Finset.mem_Icc.mpr ⟨by omega, h1.2⟩
    calc _ ≤ ∑ n ∈ Finset.Icc 1 ⌊4 * K * L⌋₊, (n.divisors.card : ℝ) ^ kB1 :=
          (Finset.sum_le_sum fun n hn => (hα n (Finset.mem_Icc.mp (hsub hn)).1).trans
            (divisors_rpow_le_pow_ceil (Finset.mem_Icc.mp (hsub hn)).1 (by linarith))).trans
            (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
      _ ≤ (⌊4 * K * L⌋₊ : ℝ) * (Real.log (⌊4 * K * L⌋₊ : ℝ) + 1) ^ (2 ^ kB1) := sum_divisors_pow_le_log kB1 h4KL1
      _ ≤ 4 * K * L * (5 * Real.log x) ^ (2 ^ kB1) :=
          mul_le_mul (Nat.floor_le (by positivity))
            (pow_le_pow_left₀ (by have := Real.log_nonneg (by exact_mod_cast h4KL1 : (1 : ℝ) ≤ ⌊4 * K * L⌋₊); linarith) hlog4KL _)
            (by positivity) (by positivity)
  have hdiff_eq : tripleS2 a Q E M K L α - tripleSMT a Q E M K L α - ((M : ℝ) : ℂ) * tripleE1 a Q E M K L H₁ α =
      ∑ e ∈ sqfreeDyadic E,
        ∑ q ∈ (Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs),
          ((bumpFun ((q : ℝ) / Q) / ((q * e).totient : ℝ) : ℝ) : ℂ) *
            (∑ n₂ ∈ I.filter (fun n₂ => Nat.Coprime n₂ (q * e)), star (α n₂)) *
            (∑ n₁ ∈ I.filter (fun n₁ => Nat.Coprime n₁ (q * e)),
              α n₁ *
                ((∑ m ∈ (Finset.Icc 1 ⌊4 * M⌋₊).filter (fun m => (q : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a)),
                    bumpC ((m : ℝ) / M)) -
                  ((M / (q : ℝ) : ℝ) : ℂ) *
                    (bumpHat 0 +
                      ∑ h ∈ Hset,
                        bumpHat ((h : ℝ) * M / (q : ℝ)) *
                          SwitchSqrt.eC (((a : ℝ) * (h : ℝ) * ((((n₁ : ZMod q)⁻¹).val : ℕ) : ℝ)) / (q : ℝ))))) := by
    unfold tripleS2 tripleSMT tripleE1
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro e _
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro q _
    set Iq := I.filter (fun n => Nat.Coprime n (q * e))
    have hnormSq : (((‖∑ n ∈ Iq, α n‖ ^ 2 : ℝ) : ℂ)) = (∑ n₂ ∈ Iq, star (α n₂)) * (∑ n₁ ∈ Iq, α n₁) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, map_sum]; rfl
    rw [hnormSq]
    have hinner :
        (∑ n₁ ∈ Iq, α n₁ *
          ((∑ m ∈ (Finset.Icc 1 ⌊4 * M⌋₊).filter (fun m => (q : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a)), bumpC ((m : ℝ) / M)) -
            ((M / (q : ℝ) : ℝ) : ℂ) *
              (bumpHat 0 +
                ∑ h ∈ Hset, bumpHat ((h : ℝ) * M / (q : ℝ)) *
                  SwitchSqrt.eC (((a : ℝ) * (h : ℝ) * ((((n₁ : ZMod q)⁻¹).val : ℕ) : ℝ)) / (q : ℝ))))) =
        (∑ n₁ ∈ Iq, α n₁ * ∑ m ∈ (Finset.Icc 1 ⌊4 * M⌋₊).filter (fun m => (q : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a)), bumpC ((m : ℝ) / M)) -
        ((M / (q : ℝ) : ℝ) : ℂ) * bumpHat 0 * (∑ n₁ ∈ Iq, α n₁) -
        ((M / (q : ℝ) : ℝ) : ℂ) * (∑ n₁ ∈ Iq, α n₁ * ∑ h ∈ Hset, bumpHat ((h : ℝ) * M / (q : ℝ)) *
          SwitchSqrt.eC (((a : ℝ) * (h : ℝ) * ((((n₁ : ZMod q)⁻¹).val : ℕ) : ℝ)) / (q : ℝ))) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro n₁ _; ring
    rw [hinner]; push_cast; ring
  rw [hdiff_eq]
  have hpois_err : ∀ q ∈ (Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs),
      ∀ n₁ : ℕ, Nat.Coprime n₁ q →
        ‖(∑ m ∈ (Finset.Icc 1 ⌊4 * M⌋₊).filter (fun m => (q : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a)),
            bumpC ((m : ℝ) / M)) -
          ((M / (q : ℝ) : ℝ) : ℂ) *
            (bumpHat 0 +
              ∑ h ∈ Hset,
                bumpHat ((h : ℝ) * M / (q : ℝ)) *
                  SwitchSqrt.eC (((a : ℝ) * (h : ℝ) * ((((n₁ : ZMod q)⁻¹).val : ℕ) : ℝ)) / (q : ℝ)))‖ ≤
          C_p * x ^ (-(20 : ℝ)) := by
    intro q hq n₁ hnq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
    have hq3Q : (q : ℝ) ≤ 3 * Q := (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2).trans (Nat.floor_le (by positivity))
    let : NeZero q := ⟨by omega⟩
    set a₁ : ℤ := a * ((((n₁ : ZMod q)⁻¹).val : ℕ) : ℤ)
    have hfil : (Finset.Icc 1 ⌊4 * M⌋₊).filter (fun m : ℕ => (q : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a)) =
        (Finset.Icc 1 ⌊4 * M⌋₊).filter (fun m : ℕ => (q : ℤ) ∣ ((m : ℤ) - a₁)) := by
      ext m; simp only [Finset.mem_filter]; exact and_congr_right fun _ => dvd_mul_sub_iff_sub_mul_inv hnq
    have heC_eq : ∀ h : ℤ, ((a : ℝ) * (h : ℝ) * ((((n₁ : ZMod q)⁻¹).val : ℕ) : ℝ)) / (q : ℝ) =
        ((h : ℝ) * (a₁ : ℝ)) / (q : ℝ) := fun h => by dsimp [a₁]; push_cast; ring
    rw [hfil]
    simp_rw [heC_eq]
    exact hpois hx1.le hQx hM1 h4M_ge hq1 hq3Q hH1 a₁
  have hsum_bd : ‖∑ e ∈ sqfreeDyadic E,
        ∑ q ∈ (Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs),
          ((bumpFun ((q : ℝ) / Q) / ((q * e).totient : ℝ) : ℝ) : ℂ) *
            (∑ n₂ ∈ I.filter (fun n₂ => Nat.Coprime n₂ (q * e)), star (α n₂)) *
            (∑ n₁ ∈ I.filter (fun n₁ => Nat.Coprime n₁ (q * e)),
              α n₁ *
                ((∑ m ∈ (Finset.Icc 1 ⌊4 * M⌋₊).filter (fun m => (q : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a)),
                    bumpC ((m : ℝ) / M)) -
                  ((M / (q : ℝ) : ℝ) : ℂ) *
                    (bumpHat 0 +
                      ∑ h ∈ Hset,
                        bumpHat ((h : ℝ) * M / (q : ℝ)) *
                          SwitchSqrt.eC (((a : ℝ) * (h : ℝ) * ((((n₁ : ZMod q)⁻¹).val : ℕ) : ℝ)) / (q : ℝ)))))‖ ≤
      (2 * x) * (3 * x) * (16 * (K * L) ^ 2 * (5 * Real.log x) ^ (2 * 2 ^ kB1)) *
        (C_p * x ^ (-(20 : ℝ))) := by
    have hcard_e : ((sqfreeDyadic E).card : ℝ) ≤ 2 * x := by
      have h1 : (sqfreeDyadic E).card ≤ ⌊2 * E⌋₊ := (Finset.card_filter_le _ _).trans ((Nat.card_Ioc _ _).le.trans (Nat.sub_le _ _))
      exact (Nat.cast_le.mpr h1).trans ((Nat.floor_le (by positivity)).trans (by linarith))
    have hcard_q : (((Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs)).card : ℝ) ≤ 3 * x := by
      have h1 : ((Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs)).card ≤ ⌊3 * Q⌋₊ :=
        (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
      exact (Nat.cast_le.mpr h1).trans ((Nat.floor_le (by positivity)).trans (by linarith))
    have hterm_eq_le : ∀ e ∈ sqfreeDyadic E, ∀ q ∈ (Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs),
        ‖((bumpFun ((q : ℝ) / Q) / ((q * e).totient : ℝ) : ℝ) : ℂ) *
            (∑ n₂ ∈ I.filter (fun n₂ => Nat.Coprime n₂ (q * e)), star (α n₂)) *
            (∑ n₁ ∈ I.filter (fun n₁ => Nat.Coprime n₁ (q * e)),
              α n₁ *
                ((∑ m ∈ (Finset.Icc 1 ⌊4 * M⌋₊).filter (fun m => (q : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a)),
                    bumpC ((m : ℝ) / M)) -
                  ((M / (q : ℝ) : ℝ) : ℂ) *
                    (bumpHat 0 +
                      ∑ h ∈ Hset,
                        bumpHat ((h : ℝ) * M / (q : ℝ)) *
                          SwitchSqrt.eC (((a : ℝ) * (h : ℝ) * ((((n₁ : ZMod q)⁻¹).val : ℕ) : ℝ)) / (q : ℝ)))))‖ ≤
        (16 * (K * L) ^ 2 * (5 * Real.log x) ^ (2 * 2 ^ kB1)) * (C_p * x ^ (-(20 : ℝ))) := by
      intro e he q hq
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
      have he1 : 1 ≤ e := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp he).1).1; omega
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (bumpFun_nonneg _) (by positivity))]
      have hbf_le1 : bumpFun ((q : ℝ) / Q) / ((q * e).totient : ℝ) ≤ 1 := by
        have hphi1 : (1 : ℝ) ≤ ((q * e).totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos hq1 he1)
        exact (div_le_self (bumpFun_nonneg _) hphi1).trans (bumpFun_le_one _)
      have hn2_bd : ‖∑ n₂ ∈ I.filter (fun n₂ => Nat.Coprime n₂ (q * e)), star (α n₂)‖ ≤ 4 * K * L * (5 * Real.log x) ^ (2 ^ kB1) :=
        ((norm_sum_le _ _).trans (by simpa only [norm_star] using le_rfl)).trans (halpha_l1 q e)
      have hn1_bd : ‖∑ n₁ ∈ I.filter (fun n₁ => Nat.Coprime n₁ (q * e)),
            α n₁ *
              ((∑ m ∈ (Finset.Icc 1 ⌊4 * M⌋₊).filter (fun m => (q : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a)),
                  bumpC ((m : ℝ) / M)) -
                ((M / (q : ℝ) : ℝ) : ℂ) *
                  (bumpHat 0 +
                    ∑ h ∈ Hset,
                      bumpHat ((h : ℝ) * M / (q : ℝ)) *
                        SwitchSqrt.eC (((a : ℝ) * (h : ℝ) * ((((n₁ : ZMod q)⁻¹).val : ℕ) : ℝ)) / (q : ℝ))))‖ ≤
          (4 * K * L * (5 * Real.log x) ^ (2 ^ kB1)) * (C_p * x ^ (-(20 : ℝ))) := by
        calc _ ≤ ∑ n₁ ∈ I.filter (fun n₁ => Nat.Coprime n₁ (q * e)),
                ‖α n₁‖ * (C_p * x ^ (-(20 : ℝ))) :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun n₁ hn₁ => by
                rw [norm_mul]
                exact mul_le_mul_of_nonneg_left
                  (hpois_err q hq n₁ (Nat.coprime_mul_iff_right.mp (Finset.mem_filter.mp hn₁).2).1) (norm_nonneg _))
          _ = (∑ n₁ ∈ I.filter (fun n₁ => Nat.Coprime n₁ (q * e)), ‖α n₁‖) * (C_p * x ^ (-(20 : ℝ))) := by
              rw [← Finset.sum_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right (halpha_l1 q e) (by positivity)
      calc _ ≤ 1 * (4 * K * L * (5 * Real.log x) ^ (2 ^ kB1)) *
              ((4 * K * L * (5 * Real.log x) ^ (2 ^ kB1)) * (C_p * x ^ (-(20 : ℝ)))) :=
            mul_le_mul (mul_le_mul hbf_le1 hn2_bd (norm_nonneg _) zero_le_one) hn1_bd (norm_nonneg _) (by positivity)
        _ = _ := by
            have hpow : (5 * Real.log x) ^ (2 ^ kB1) * (5 * Real.log x) ^ (2 ^ kB1) = (5 * Real.log x) ^ (2 * 2 ^ kB1) := by
              rw [← pow_add, ← two_mul]
            linear_combination (16 * (K * L) ^ 2 * (C_p * x ^ (-(20 : ℝ)))) * hpow
    calc _ ≤ ∑ e ∈ sqfreeDyadic E, ∑ q ∈ (Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs),
            (16 * (K * L) ^ 2 * (5 * Real.log x) ^ (2 * 2 ^ kB1)) * (C_p * x ^ (-(20 : ℝ))) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun e he =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun q hq => hterm_eq_le e he q hq))
      _ = ((sqfreeDyadic E).card : ℝ) * (((Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs)).card : ℝ) *
            (16 * (K * L) ^ 2 * (5 * Real.log x) ^ (2 * 2 ^ kB1)) * (C_p * x ^ (-(20 : ℝ))) := by
          simp only [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul hcard_e hcard_q (Nat.cast_nonneg _) (by positivity)) (by positivity)) (by positivity)
  refine hsum_bd.trans ?_
  have hlog_pow : (5 * Real.log x) ^ (2 * 2 ^ kB1) * (Real.log x) ^ A ≤ C_lm * x := by
    have hlogA : (Real.log x) ^ A ≤ (5 * Real.log x) ^ ⌈A⌉₊ := by
      calc (Real.log x) ^ A ≤ (Real.log x) ^ (⌈A⌉₊ : ℝ) := Real.rpow_le_rpow_of_exponent_le hlogx_gt1.le (Nat.le_ceil A)
        _ = (Real.log x) ^ ⌈A⌉₊ := Real.rpow_natCast _ _
        _ ≤ (5 * Real.log x) ^ ⌈A⌉₊ := pow_le_pow_left₀ (by linarith) (by linarith) _
    have hge1 : (1 : ℝ) ≤ (5 * Real.log x) ^ 2 := by nlinarith
    calc (5 * Real.log x) ^ (2 * 2 ^ kB1) * (Real.log x) ^ A
        ≤ (5 * Real.log x) ^ (2 * 2 ^ kB1) * (5 * Real.log x) ^ ⌈A⌉₊ * (5 * Real.log x) ^ 2 := by
          have h1 := mul_le_mul_of_nonneg_left hlogA (show 0 ≤ (5 * Real.log x) ^ (2 * 2 ^ kB1) by positivity)
          exact h1.trans (le_mul_of_one_le_right (by positivity) hge1)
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
    _ ≤ 96 * C_p * (K * L) ^ 2 * x * x ^ 2 * x ^ (-(20 : ℝ)) * (C_lm * x) := by
        gcongr
    _ = (96 * C_p * C_lm * (K * L) ^ 2) * (x ^ (4 : ℕ) * x ^ (-(20 : ℝ))) := by ring
    _ ≤ (96 * C_p * C_lm * (K * L) ^ 2) * 1 := mul_le_mul_of_nonneg_left hx_pow (by positivity)
    _ ≤ 10000 * C_p * C_lm * M * (K * L) ^ 2 := by
        have hnn : 0 ≤ C_p * C_lm * (K * L) ^ 2 := by positivity
        nlinarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma dispersion_drop_coprime_e
    (a : ℤ) (A B₀ : ℝ) (hA : 0 < A) (hB₀ : 1 ≤ B₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x Q E K L M : ℝ) (α β : ℕ → ℂ),
        16 ≤ x → (a.natAbs : ℝ) + 16 ≤ K * L * M →
        1 ≤ K → 1 ≤ L → 1 ≤ M → K * L ≤ 2 * x → M ≤ 2 * x →
        1 ≤ Q → Q ≤ x → 1 ≤ E → E ≤ x →
        DivisorBounded (2 * B₀ + 1) α →
        DivisorBounded B₀ β →
        RoughSupported (z0Param x) α →
        (1 / ((sqfreeDyadic E).card : ℝ)) *
          ∑ e ∈ sqfreeDyadic E,
            ∑ q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs),
              ‖∑ m ∈ dyadicIoc M, β m *
                  ∑ n ∈ (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n => ¬ Nat.Coprime n e),
                    α n * apWeightC a q (m * n)‖ ≤
          C * (K * L * M) / (Real.log x) ^ A := by
  let kB : ℕ := ⌈B₀⌉₊
  let kB1 : ℕ := ⌈2 * B₀ + 1⌉₊
  let P_exp : ℕ := 2 ^ (2 * kB) + 2 ^ (2 * kB1 + 2) + 2 ^ kB + 2 ^ (kB1 + 1) + 20
  obtain ⟨C_z, hCz, hz⟩ := log_pow_le_z0_sqrt (B := A + (P_exp : ℝ)) (by positivity)
  refine ⟨10 ^ 6 * (10 : ℝ) ^ P_exp * C_z, by positivity, ?_⟩
  intro x Q E K L M α β hx haKLM hK1 hL1 hM1 hKLx hMx hQ1 hQx hE1 hEx hα hβ hrough
  have hx1 : 1 < x := by linarith
  have hxpos : 0 < x := by linarith
  have hlogx_gt1 : 1 < Real.log x := by
    have h1 : Real.exp 1 < 16 := by linarith [Real.exp_one_lt_d9]
    simpa using Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1 hx)
  have hKL1 : 1 ≤ K * L := by nlinarith
  have hz0_ge1 : 1 ≤ z0Param x := z0Param_one_le hx
  have hz0_pos : 0 < z0Param x := by linarith
  have hcardE_ge : E / 200 ≤ ((sqfreeDyadic E).card : ℝ) := sqfreeDyadic_card_ge hE1
  have hcardE_pos : 0 < ((sqfreeDyadic E).card : ℝ) := by linarith
  have h4KL1 : 1 ≤ ⌊4 * K * L⌋₊ := Nat.le_floor (by norm_cast; linarith)
  have h2M1 : 1 ≤ ⌊2 * M⌋₊ := Nat.le_floor (by norm_cast; linarith)
  have h2Q1 : 1 ≤ ⌊2 * Q⌋₊ := Nat.le_floor (by norm_cast; linarith)
  have hlog_bd : ∀ Y : ℕ, 1 ≤ Y → (Y : ℝ) ≤ 8 * x → Real.log (Y : ℝ) + 1 ≤ 5 * Real.log x := by
    intro Y hY1 hYx
    have hlog8 : Real.log 8 ≤ 3 * Real.log x := by
      have h8x : (8 : ℝ) ≤ x ^ (3 : ℕ) :=
        (by norm_num : (8 : ℝ) ≤ 16 ^ 3).trans (pow_le_pow_left₀ (by norm_num) hx 3)
      have := Real.log_le_log (by norm_num) h8x
      rw [Real.log_pow] at this; push_cast at this; linarith
    have h1 := Real.log_le_log (by exact_mod_cast hY1) hYx
    rw [Real.log_mul (by norm_num) hxpos.ne'] at h1; linarith
  set I : Finset ℕ := Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊
  set Qset : Finset ℕ := (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs)

  have hbad_e : ∀ n ∈ I, α n ≠ 0 →
      (((sqfreeDyadic E).filter (fun e => ¬ Nat.Coprime n e)).card : ℝ) ≤
        (n.divisors.card : ℝ) * (2 * E / z0Param x) := by
    intro n hn hne
    have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; have : 1 ≤ ⌊K * L⌋₊ := Nat.le_floor (by norm_cast); omega
    have hsub : (sqfreeDyadic E).filter (fun e => ¬ Nat.Coprime n e) ⊆
        n.primeFactors.biUnion (fun p => (Finset.Icc 1 ⌊2 * E⌋₊).filter (fun e => p ∣ e)) := by
      intro e he
      obtain ⟨heE, hncop⟩ := Finset.mem_filter.mp he
      have hne1 : Nat.gcd n e ≠ 1 := hncop
      have hpos : 0 < Nat.gcd n e := Nat.gcd_pos_of_pos_left e (by omega)
      have hgt1 : 1 < Nat.gcd n e := by omega
      obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.gcd n e ≠ 1)
      refine Finset.mem_biUnion.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpdvd.trans (Nat.gcd_dvd_left n e), by omega⟩, ?_⟩
      have heI := Finset.mem_Ioc.mp (Finset.mem_filter.mp heE).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, heI.2⟩, hpdvd.trans (Nat.gcd_dvd_right n e)⟩
    have hcard_p : ∀ p ∈ n.primeFactors,
        (((Finset.Icc 1 ⌊2 * E⌋₊).filter (fun e => p ∣ e)).card : ℝ) ≤ 2 * E / z0Param x := by
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpn := Nat.dvd_of_mem_primeFactors hp
      have hp_gt : z0Param x < (p : ℝ) := hrough n hne p hpp hpn
      have hp1 : 1 ≤ p := hpp.one_le
      have hsub_p : (Finset.Icc 1 ⌊2 * E⌋₊).filter (fun e => p ∣ e) ⊆
          (Finset.Icc 1 (⌊2 * E⌋₊ / p)).image (fun j => p * j) := by
        intro e he
        obtain ⟨heI, hpe⟩ := Finset.mem_filter.mp he
        exact Finset.mem_image.mpr ⟨e / p, Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp heI).1 hpe) hp1,
          Nat.div_le_div_right (Finset.mem_Icc.mp heI).2⟩, Nat.mul_div_cancel' hpe⟩
      have hc : ((Finset.Icc 1 ⌊2 * E⌋₊).filter (fun e => p ∣ e)).card ≤ ⌊2 * E⌋₊ / p :=
        (Finset.card_le_card hsub_p).trans (Finset.card_image_le.trans (by simp [Nat.card_Icc]))
      calc (((Finset.Icc 1 ⌊2 * E⌋₊).filter (fun e => p ∣ e)).card : ℝ)
          ≤ ((⌊2 * E⌋₊ / p : ℕ) : ℝ) := by exact_mod_cast hc
        _ ≤ (⌊2 * E⌋₊ : ℝ) / (p : ℝ) := by
            rw [le_div_iff₀ (by exact_mod_cast hp1 : (0 : ℝ) < (p : ℝ))]
            exact_mod_cast Nat.div_mul_le_self ⌊2 * E⌋₊ p
        _ ≤ (2 * E) / z0Param x := div_le_div₀ (by positivity) (Nat.floor_le (by positivity)) hz0_pos hp_gt.le
    have hpf_le : (n.primeFactors.card : ℝ) ≤ (n.divisors.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (fun p hp => Nat.mem_divisors.mpr ⟨Nat.dvd_of_mem_primeFactors hp, by omega⟩)
    calc (((sqfreeDyadic E).filter (fun e => ¬ Nat.Coprime n e)).card : ℝ)
        ≤ (((n.primeFactors.biUnion (fun p => (Finset.Icc 1 ⌊2 * E⌋₊).filter (fun e => p ∣ e))).card : ℕ) : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ ∑ p ∈ n.primeFactors, (((Finset.Icc 1 ⌊2 * E⌋₊).filter (fun e => p ∣ e)).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ n.primeFactors, (2 * E / z0Param x) := Finset.sum_le_sum hcard_p
      _ = (n.primeFactors.card : ℝ) * (2 * E / z0Param x) := by simp
      _ ≤ (n.divisors.card : ℝ) * (2 * E / z0Param x) := mul_le_mul_of_nonneg_right hpf_le (by positivity)

  have htri : (∑ e ∈ sqfreeDyadic E, ∑ q ∈ Qset,
        ‖∑ m ∈ dyadicIoc M, β m * ∑ n ∈ I.filter (fun n => ¬ Nat.Coprime n e), α n * apWeightC a q (m * n)‖) ≤
      (2 * E / z0Param x) *
        ((∑ m ∈ dyadicIoc M, ∑ n ∈ I, ‖β m‖ * ‖α n‖ * (n.divisors.card : ℝ) * ((Int.natAbs ((m : ℤ) * (n : ℤ) - a)).divisors.card : ℝ)) +
         (∑ q ∈ Qset, (1 : ℝ) / (q.totient : ℝ)) *
           (∑ m ∈ dyadicIoc M, ‖β m‖) * (∑ n ∈ I, ‖α n‖ * (n.divisors.card : ℝ))) := by
    have hq_ap : ∀ m ∈ dyadicIoc M, ∀ n ∈ I,
        (∑ q ∈ Qset, ‖apWeightC a q (m * n)‖) ≤
          ((Int.natAbs ((m : ℤ) * (n : ℤ) - a)).divisors.card : ℝ) + ∑ q ∈ Qset, (1 : ℝ) / (q.totient : ℝ) := by
      intro m hm n hn
      have hm_gt : M < (m : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one M) (by exact_mod_cast (Finset.mem_Ioc.mp hm).1)
      have hn_gt : K * L < (n : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one (K * L)) (by exact_mod_cast (Finset.mem_Ioc.mp hn).1)
      have hmn_gt : (a.natAbs : ℝ) < (m : ℝ) * (n : ℝ) := by nlinarith
      have hdiff_ne : Int.natAbs ((m : ℤ) * (n : ℤ) - a) ≠ 0 := by
        have h1 : (a.natAbs : ℤ) < (m : ℤ) * (n : ℤ) := by exact_mod_cast hmn_gt
        have h2 : a ≤ (a.natAbs : ℤ) := Int.le_natAbs
        omega
      have hpt : ∀ q ∈ Qset, ‖apWeightC a q (m * n)‖ ≤
          (if (q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a) then (1 : ℝ) else 0) + 1 / (q.totient : ℝ) := by
        intro q hq
        unfold apWeightC apWeightR
        rw [Complex.norm_real, Real.norm_eq_abs]
        have h1 : 0 ≤ (if (q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a) then (1 : ℝ) else 0) := by split_ifs <;> norm_num
        have h2 : 0 ≤ (if Nat.Coprime (m * n) q then (1 : ℝ) / (q.totient : ℝ) else 0) := by split_ifs <;> positivity
        have h3 : (if Nat.Coprime (m * n) q then (1 : ℝ) / (q.totient : ℝ) else 0) ≤ 1 / (q.totient : ℝ) := by
          split_ifs
          · exact le_rfl
          · positivity
        have habs := abs_sub (if (q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a) then (1 : ℝ) else 0)
          (if Nat.Coprime (m * n) q then (1 : ℝ) / (q.totient : ℝ) else 0)
        rw [abs_of_nonneg h1, abs_of_nonneg h2] at habs
        linarith
      have hdiv_cnt : (∑ q ∈ Qset, if (q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a) then (1 : ℝ) else 0) ≤
          ((Int.natAbs ((m : ℤ) * (n : ℤ) - a)).divisors.card : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hsub : Qset.filter (fun q : ℕ => (q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a)) ⊆
            (Int.natAbs ((m : ℤ) * (n : ℤ) - a)).divisors := by
          intro q hq
          have hdvd : (q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a) := (Finset.mem_filter.mp hq).2
          push_cast at hdvd
          exact Nat.mem_divisors.mpr ⟨Int.natCast_dvd.mp hdvd, hdiff_ne⟩
        exact_mod_cast Finset.card_le_card hsub
      calc (∑ q ∈ Qset, ‖apWeightC a q (m * n)‖)
          ≤ ∑ q ∈ Qset, ((if (q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a) then (1 : ℝ) else 0) + 1 / (q.totient : ℝ)) :=
            Finset.sum_le_sum hpt
        _ = (∑ q ∈ Qset, if (q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a) then (1 : ℝ) else 0) + ∑ q ∈ Qset, 1 / (q.totient : ℝ) :=
            Finset.sum_add_distrib
        _ ≤ _ := add_le_add hdiv_cnt le_rfl
    have hstep1 : (∑ e ∈ sqfreeDyadic E, ∑ q ∈ Qset,
          ‖∑ m ∈ dyadicIoc M, β m * ∑ n ∈ I.filter (fun n => ¬ Nat.Coprime n e), α n * apWeightC a q (m * n)‖) ≤
        ∑ m ∈ dyadicIoc M, ∑ n ∈ I,
          (((sqfreeDyadic E).filter (fun e => ¬ Nat.Coprime n e)).card : ℝ) *
            (‖β m‖ * ‖α n‖ * ∑ q ∈ Qset, ‖apWeightC a q (m * n)‖) := by
      have h1 : ∀ e ∈ sqfreeDyadic E, ∀ q ∈ Qset,
          ‖∑ m ∈ dyadicIoc M, β m * ∑ n ∈ I.filter (fun n => ¬ Nat.Coprime n e), α n * apWeightC a q (m * n)‖ ≤
            ∑ m ∈ dyadicIoc M, ∑ n ∈ I, if ¬ Nat.Coprime n e then ‖β m‖ * ‖α n‖ * ‖apWeightC a q (m * n)‖ else 0 := by
        intro e _ q _
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
        rw [norm_mul]
        refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)).trans ?_
        rw [Finset.sum_filter, Finset.mul_sum]
        apply Finset.sum_le_sum; intro n _
        by_cases hnc : ¬ Nat.Coprime n e
        · simp only [eq_true hnc, ↓reduceIte, norm_mul, mul_assoc]; exact le_rfl
        · simp only [eq_false hnc, ↓reduceIte, mul_zero]; exact le_rfl
      calc _ ≤ ∑ e ∈ sqfreeDyadic E, ∑ q ∈ Qset, ∑ m ∈ dyadicIoc M, ∑ n ∈ I,
              if ¬ Nat.Coprime n e then ‖β m‖ * ‖α n‖ * ‖apWeightC a q (m * n)‖ else 0 :=
            Finset.sum_le_sum fun e he => Finset.sum_le_sum fun q hq => h1 e he q hq
        _ = ∑ m ∈ dyadicIoc M, ∑ n ∈ I,
              (∑ e ∈ sqfreeDyadic E, if ¬ Nat.Coprime n e then (1 : ℝ) else 0) *
                (‖β m‖ * ‖α n‖ * ∑ q ∈ Qset, ‖apWeightC a q (m * n)‖) := by
            rw [Finset.sum_comm]
            have hswap_e : ∀ q ∈ Qset, (∑ e ∈ sqfreeDyadic E, ∑ m ∈ dyadicIoc M, ∑ n ∈ I,
                  if ¬ Nat.Coprime n e then ‖β m‖ * ‖α n‖ * ‖apWeightC a q (m * n)‖ else 0) =
                ∑ m ∈ dyadicIoc M, ∑ n ∈ I, (∑ e ∈ sqfreeDyadic E, if ¬ Nat.Coprime n e then (1 : ℝ) else 0) *
                  (‖β m‖ * ‖α n‖ * ‖apWeightC a q (m * n)‖) := by
              intro q _
              rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro m _
              rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro n _
              rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro e _; split_ifs <;> ring
            rw [Finset.sum_congr rfl hswap_e, Finset.sum_comm]
            apply Finset.sum_congr rfl; intro m _
            rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro n _
            rw [← Finset.mul_sum, ← Finset.mul_sum]
        _ = _ := by
            apply Finset.sum_congr rfl; intro m _; apply Finset.sum_congr rfl; intro n _
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    refine hstep1.trans ?_
    calc _ ≤ ∑ m ∈ dyadicIoc M, ∑ n ∈ I,
            ((n.divisors.card : ℝ) * (2 * E / z0Param x)) *
              (‖β m‖ * ‖α n‖ * (((Int.natAbs ((m : ℤ) * (n : ℤ) - a)).divisors.card : ℝ) + ∑ q ∈ Qset, (1 : ℝ) / (q.totient : ℝ))) := by
          apply Finset.sum_le_sum; intro m hm; apply Finset.sum_le_sum; intro n hn
          by_cases hα0 : α n = 0
          · rw [hα0]; simp
          · exact mul_le_mul (hbad_e n hn hα0)
              (mul_le_mul_of_nonneg_left (hq_ap m hm n hn) (by positivity))
              (by positivity) (by positivity)
      _ = (2 * E / z0Param x) *
            ((∑ m ∈ dyadicIoc M, ∑ n ∈ I, ‖β m‖ * ‖α n‖ * (n.divisors.card : ℝ) * ((Int.natAbs ((m : ℤ) * (n : ℤ) - a)).divisors.card : ℝ)) +
             (∑ q ∈ Qset, (1 : ℝ) / (q.totient : ℝ)) *
               (∑ m ∈ dyadicIoc M, ‖β m‖) * (∑ n ∈ I, ‖α n‖ * (n.divisors.card : ℝ))) := by
          have h1 : ∀ m ∈ dyadicIoc M, ∀ n ∈ I,
              ((n.divisors.card : ℝ) * (2 * E / z0Param x)) *
                (‖β m‖ * ‖α n‖ * (((Int.natAbs ((m : ℤ) * (n : ℤ) - a)).divisors.card : ℝ) + ∑ q ∈ Qset, (1 : ℝ) / (q.totient : ℝ))) =
              (2 * E / z0Param x) * (‖β m‖ * ‖α n‖ * (n.divisors.card : ℝ) * ((Int.natAbs ((m : ℤ) * (n : ℤ) - a)).divisors.card : ℝ)) +
              (2 * E / z0Param x) * (∑ q ∈ Qset, (1 : ℝ) / (q.totient : ℝ)) * (‖β m‖ * (‖α n‖ * (n.divisors.card : ℝ))) := fun _ _ _ _ => by ring
          rw [Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => h1 m hm n hn]
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [← Finset.sum_mul]; ring

  have hQ_tot : (∑ q ∈ Qset, (1 : ℝ) / (q.totient : ℝ)) ≤ 2 * (5 * Real.log x) ^ 2 := by
    have hsub : Qset ⊆ Finset.Icc 1 ⌊2 * Q⌋₊ := fun q hq => by
      have h1 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1
      have hfl1 : 1 ≤ ⌊Q⌋₊ := Nat.le_floor (by norm_cast)
      exact Finset.mem_Icc.mpr ⟨by omega, h1.2⟩
    calc _ ≤ ∑ q ∈ Qset, (q.divisors.card : ℝ) / Q := by
          apply Finset.sum_le_sum; intro q hq
          have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (hsub hq)).1
          have hqgt : Q < (q : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one Q) (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1)
          exact (inv_totient_le_divisors_div hq1).trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith) hqgt.le)
      _ = (1 / Q) * ∑ q ∈ Qset, (q.divisors.card : ℝ) := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro _ _; ring
      _ ≤ (1 / Q) * ∑ q ∈ Finset.Icc 1 ⌊2 * Q⌋₊, (q.divisors.card : ℝ) ^ 1 :=
          mul_le_mul_of_nonneg_left (by simpa using Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)) (by positivity)
      _ ≤ (1 / Q) * ((⌊2 * Q⌋₊ : ℝ) * (Real.log (⌊2 * Q⌋₊ : ℝ) + 1) ^ (2 ^ 1)) :=
          mul_le_mul_of_nonneg_left (sum_divisors_pow_le_log 1 h2Q1) (by positivity)
      _ ≤ (1 / Q) * (2 * Q * (5 * Real.log x) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          simpa using mul_le_mul (Nat.floor_le (by positivity))
            (pow_le_pow_left₀ (by have := Real.log_nonneg (by exact_mod_cast h2Q1 : (1 : ℝ) ≤ ⌊2 * Q⌋₊); linarith)
              (hlog_bd _ h2Q1 ((Nat.floor_le (by positivity)).trans (by linarith))) 2) (by positivity) (by positivity)
      _ = 2 * (5 * Real.log x) ^ 2 := by field_simp [show Q ≠ 0 by linarith]
  have hβ_l1 : (∑ m ∈ dyadicIoc M, ‖β m‖) ≤ 2 * M * (5 * Real.log x) ^ (2 ^ kB) := by
    have hsub : dyadicIoc M ⊆ Finset.Icc 1 ⌊2 * M⌋₊ := fun m hm => by
      have hfl1 : 1 ≤ ⌊M⌋₊ := Nat.le_floor (by norm_cast)
      exact Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hm).1; omega, (Finset.mem_Ioc.mp hm).2⟩
    calc _ ≤ ∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊, (m.divisors.card : ℝ) ^ kB :=
          (Finset.sum_le_sum fun m hm => (hβ m (Finset.mem_Icc.mp (hsub hm)).1).trans
            (divisors_rpow_le_pow_ceil (Finset.mem_Icc.mp (hsub hm)).1 (by linarith))).trans
            (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
      _ ≤ (⌊2 * M⌋₊ : ℝ) * (Real.log (⌊2 * M⌋₊ : ℝ) + 1) ^ (2 ^ kB) := sum_divisors_pow_le_log kB h2M1
      _ ≤ 2 * M * (5 * Real.log x) ^ (2 ^ kB) :=
          mul_le_mul (Nat.floor_le (by positivity))
            (pow_le_pow_left₀ (by have := Real.log_nonneg (by exact_mod_cast h2M1 : (1 : ℝ) ≤ ⌊2 * M⌋₊); linarith)
              (hlog_bd _ h2M1 ((Nat.floor_le (by positivity)).trans (by linarith))) _) (by positivity) (by positivity)
  have hα_l1 : (∑ n ∈ I, ‖α n‖ * (n.divisors.card : ℝ)) ≤ 4 * K * L * (5 * Real.log x) ^ (2 ^ (kB1 + 1)) := by
    have hsub : I ⊆ Finset.Icc 1 ⌊4 * K * L⌋₊ := fun n hn => by
      have hfl1 : 1 ≤ ⌊K * L⌋₊ := Nat.le_floor (by norm_cast)
      exact Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hn).1; omega, (Finset.mem_Ioc.mp hn).2⟩
    calc _ ≤ ∑ n ∈ Finset.Icc 1 ⌊4 * K * L⌋₊, (n.divisors.card : ℝ) ^ (kB1 + 1) :=
          (Finset.sum_le_sum fun n hn => by
            have h1 := (hα n (Finset.mem_Icc.mp (hsub hn)).1).trans
              (divisors_rpow_le_pow_ceil (Finset.mem_Icc.mp (hsub hn)).1 (by linarith))
            rw [pow_succ]; exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)).trans
            (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
      _ ≤ (⌊4 * K * L⌋₊ : ℝ) * (Real.log (⌊4 * K * L⌋₊ : ℝ) + 1) ^ (2 ^ (kB1 + 1)) := sum_divisors_pow_le_log (kB1 + 1) h4KL1
      _ ≤ 4 * K * L * (5 * Real.log x) ^ (2 ^ (kB1 + 1)) :=
          mul_le_mul (Nat.floor_le (by positivity))
            (pow_le_pow_left₀ (by have := Real.log_nonneg (by exact_mod_cast h4KL1 : (1 : ℝ) ≤ ⌊4 * K * L⌋₊); linarith)
              (hlog_bd _ h4KL1 ((Nat.floor_le (by positivity)).trans (by linarith))) _) (by positivity) (by positivity)
  have hpart1 : (∑ m ∈ dyadicIoc M, ∑ n ∈ I, ‖β m‖ * ‖α n‖ * (n.divisors.card : ℝ) * ((Int.natAbs ((m : ℤ) * (n : ℤ) - a)).divisors.card : ℝ)) ≤
      16 * (K * L * M) * (10 * Real.log x) ^ (2 ^ (2 * kB) + 2 ^ (2 * kB1 + 2) + 10) := by
    have hsubM : dyadicIoc M ⊆ Finset.Icc 1 ⌊2 * M⌋₊ := fun m hm => by
      have hfl1 : 1 ≤ ⌊M⌋₊ := Nat.le_floor (by norm_cast)
      exact Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hm).1; omega, (Finset.mem_Ioc.mp hm).2⟩
    have hsubI : I ⊆ Finset.Icc 1 ⌊4 * K * L⌋₊ := fun n hn => by
      have hfl1 : 1 ≤ ⌊K * L⌋₊ := Nat.le_floor (by norm_cast)
      exact Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hn).1; omega, (Finset.mem_Ioc.mp hn).2⟩
    have hcs : (∑ m ∈ dyadicIoc M, ∑ n ∈ I, (‖β m‖ * ‖α n‖ * (n.divisors.card : ℝ)) * ((Int.natAbs ((m : ℤ) * (n : ℤ) - a)).divisors.card : ℝ)) ^ 2 ≤
        (∑ m ∈ dyadicIoc M, ∑ n ∈ I, (‖β m‖ * ‖α n‖ * (n.divisors.card : ℝ)) ^ 2) *
          (∑ m ∈ dyadicIoc M, ∑ n ∈ I, ((Int.natAbs ((m : ℤ) * (n : ℤ) - a)).divisors.card : ℝ) ^ 2) := by
      rw [← Finset.sum_product', ← Finset.sum_product', ← Finset.sum_product']
      exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have hsq1 : (∑ m ∈ dyadicIoc M, ∑ n ∈ I, (‖β m‖ * ‖α n‖ * (n.divisors.card : ℝ)) ^ 2) ≤
        8 * (K * L * M) * (5 * Real.log x) ^ (2 ^ (2 * kB) + 2 ^ (2 * kB1 + 2)) := by
      have hfac : (∑ m ∈ dyadicIoc M, ∑ n ∈ I, (‖β m‖ * ‖α n‖ * (n.divisors.card : ℝ)) ^ 2) =
          (∑ m ∈ dyadicIoc M, ‖β m‖ ^ 2) * (∑ n ∈ I, (‖α n‖ * (n.divisors.card : ℝ)) ^ 2) := by
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro m _; rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro n _; ring
      rw [hfac]
      have hβ2 : (∑ m ∈ dyadicIoc M, ‖β m‖ ^ 2) ≤ 2 * M * (5 * Real.log x) ^ (2 ^ (2 * kB)) := by
        calc _ ≤ ∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊, (m.divisors.card : ℝ) ^ (2 * kB) :=
              (Finset.sum_le_sum fun m hm => by
                have h1 := (hβ m (Finset.mem_Icc.mp (hsubM hm)).1).trans
                  (divisors_rpow_le_pow_ceil (Finset.mem_Icc.mp (hsubM hm)).1 (by linarith))
                calc ‖β m‖ ^ 2 ≤ ((m.divisors.card : ℝ) ^ kB) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
                  _ = _ := by rw [← pow_mul, mul_comm kB 2]).trans
                (Finset.sum_le_sum_of_subset_of_nonneg hsubM (fun _ _ _ => by positivity))
          _ ≤ (⌊2 * M⌋₊ : ℝ) * (Real.log (⌊2 * M⌋₊ : ℝ) + 1) ^ (2 ^ (2 * kB)) := sum_divisors_pow_le_log (2 * kB) h2M1
          _ ≤ 2 * M * (5 * Real.log x) ^ (2 ^ (2 * kB)) :=
              mul_le_mul (Nat.floor_le (by positivity))
                (pow_le_pow_left₀ (by have := Real.log_nonneg (by exact_mod_cast h2M1 : (1 : ℝ) ≤ ⌊2 * M⌋₊); linarith)
                  (hlog_bd _ h2M1 ((Nat.floor_le (by positivity)).trans (by linarith))) _) (by positivity) (by positivity)
      have hα2 : (∑ n ∈ I, (‖α n‖ * (n.divisors.card : ℝ)) ^ 2) ≤ 4 * K * L * (5 * Real.log x) ^ (2 ^ (2 * kB1 + 2)) := by
        calc _ ≤ ∑ n ∈ Finset.Icc 1 ⌊4 * K * L⌋₊, (n.divisors.card : ℝ) ^ (2 * kB1 + 2) :=
              (Finset.sum_le_sum fun n hn => by
                have h1 := (hα n (Finset.mem_Icc.mp (hsubI hn)).1).trans
                  (divisors_rpow_le_pow_ceil (Finset.mem_Icc.mp (hsubI hn)).1 (by linarith))
                have h2 : ‖α n‖ * (n.divisors.card : ℝ) ≤ (n.divisors.card : ℝ) ^ (kB1 + 1) := by
                  rw [pow_succ]; exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
                calc (‖α n‖ * (n.divisors.card : ℝ)) ^ 2 ≤ ((n.divisors.card : ℝ) ^ (kB1 + 1)) ^ 2 :=
                      pow_le_pow_left₀ (by positivity) h2 2
                  _ = _ := by rw [← pow_mul, show (kB1 + 1) * 2 = 2 * kB1 + 2 by ring]).trans
                (Finset.sum_le_sum_of_subset_of_nonneg hsubI (fun _ _ _ => by positivity))
          _ ≤ (⌊4 * K * L⌋₊ : ℝ) * (Real.log (⌊4 * K * L⌋₊ : ℝ) + 1) ^ (2 ^ (2 * kB1 + 2)) :=
              sum_divisors_pow_le_log (2 * kB1 + 2) h4KL1
          _ ≤ 4 * K * L * (5 * Real.log x) ^ (2 ^ (2 * kB1 + 2)) :=
              mul_le_mul (Nat.floor_le (by positivity))
                (pow_le_pow_left₀ (by have := Real.log_nonneg (by exact_mod_cast h4KL1 : (1 : ℝ) ≤ ⌊4 * K * L⌋₊); linarith)
                  (hlog_bd _ h4KL1 ((Nat.floor_le (by positivity)).trans (by linarith))) _) (by positivity) (by positivity)
      calc _ ≤ (2 * M * (5 * Real.log x) ^ (2 ^ (2 * kB))) * (4 * K * L * (5 * Real.log x) ^ (2 ^ (2 * kB1 + 2))) :=
            mul_le_mul hβ2 hα2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        _ = 8 * (K * L * M) * (5 * Real.log x) ^ (2 ^ (2 * kB) + 2 ^ (2 * kB1 + 2)) := by rw [pow_add]; ring
    have hsq2 : (∑ m ∈ dyadicIoc M, ∑ n ∈ I, ((Int.natAbs ((m : ℤ) * (n : ℤ) - a)).divisors.card : ℝ) ^ 2) ≤
        18 * (K * L * M) * (10 * Real.log x) ^ 10 := by
      have hsub2 : (∑ m ∈ dyadicIoc M, ∑ n ∈ I, ((Int.natAbs ((m : ℤ) * (n : ℤ) - a)).divisors.card : ℝ) ^ 2) ≤
          ∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊, ∑ n ∈ Finset.Icc 1 ⌊4 * K * L⌋₊,
            ((Int.natAbs ((m : ℤ) * (n : ℤ) - a)).divisors.card : ℝ) ^ 2 :=
        (Finset.sum_le_sum fun m _ => Finset.sum_le_sum_of_subset_of_nonneg hsubI (fun _ _ _ => sq_nonneg _)).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsubM (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
      have hY_le : ((⌊2 * M⌋₊ * ⌊4 * K * L⌋₊ + a.natAbs : ℕ) : ℝ) ≤ 9 * (K * L * M) := by
        push_cast
        have h1 : (⌊2 * M⌋₊ : ℝ) * (⌊4 * K * L⌋₊ : ℝ) ≤ (2 * M) * (4 * K * L) :=
          mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity)) (Nat.cast_nonneg _) (by positivity)
        linarith
      have hY_x : ((⌊2 * M⌋₊ * ⌊4 * K * L⌋₊ + a.natAbs : ℕ) : ℝ) ≤ 36 * x ^ 2 := by
        have : K * L * M ≤ 4 * x ^ 2 := (mul_le_mul hKLx hMx (by linarith) (by linarith)).trans_eq (by ring)
        linarith
      have hY_1 : (1 : ℝ) ≤ ((⌊2 * M⌋₊ * ⌊4 * K * L⌋₊ + a.natAbs : ℕ) : ℝ) := by
        exact_mod_cast (show 1 ≤ ⌊2 * M⌋₊ * ⌊4 * K * L⌋₊ + a.natAbs by have := Nat.mul_pos h2M1 h4KL1; omega)
      have hlogY : Real.log ((⌊2 * M⌋₊ * ⌊4 * K * L⌋₊ + a.natAbs : ℕ) : ℝ) + 1 ≤ 10 * Real.log x := by
        have h36 : (36 : ℝ) ≤ x ^ (2 : ℕ) :=
          (by norm_num : (36 : ℝ) ≤ 16 ^ 2).trans (pow_le_pow_left₀ (by norm_num) hx 2)
        have h36x : 36 * x ^ 2 ≤ x ^ (4 : ℕ) := by
          have := mul_le_mul_of_nonneg_right h36 (sq_nonneg x); linarith [show x ^ 2 * x ^ 2 = x ^ (4 : ℕ) by ring]
        have h1 := Real.log_le_log (by linarith) (hY_x.trans h36x)
        rw [Real.log_pow, Nat.cast_ofNat] at h1; linarith
      calc _ ≤ 2 * ((⌊2 * M⌋₊ * ⌊4 * K * L⌋₊ + a.natAbs : ℕ) : ℝ) *
              (Real.log ((⌊2 * M⌋₊ * ⌊4 * K * L⌋₊ + a.natAbs : ℕ) : ℝ) + 1) ^ 10 :=
            hsub2.trans (sum_shift_divisors_sq_le a h2M1 h4KL1)
        _ ≤ 2 * (9 * (K * L * M)) * (10 * Real.log x) ^ 10 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hY_le (by norm_num))
              (pow_le_pow_left₀ (by have := Real.log_nonneg hY_1; linarith) hlogY 10) (by positivity) (by positivity)
        _ = 18 * (K * L * M) * (10 * Real.log x) ^ 10 := by ring
    have hsq_all : (∑ m ∈ dyadicIoc M, ∑ n ∈ I, ‖β m‖ * ‖α n‖ * (n.divisors.card : ℝ) * ((Int.natAbs ((m : ℤ) * (n : ℤ) - a)).divisors.card : ℝ)) ^ 2 ≤
        (16 * (K * L * M) * (10 * Real.log x) ^ (2 ^ (2 * kB) + 2 ^ (2 * kB1 + 2) + 10)) ^ 2 := by
      have h510 : (5 * Real.log x) ^ (2 ^ (2 * kB) + 2 ^ (2 * kB1 + 2)) ≤ (10 * Real.log x) ^ (2 ^ (2 * kB) + 2 ^ (2 * kB1 + 2)) :=
        pow_le_pow_left₀ (by positivity) (by linarith) _
      have hge1 : (1 : ℝ) ≤ (10 * Real.log x) ^ (2 ^ (2 * kB) + 2 ^ (2 * kB1 + 2) + 10) :=
        one_le_pow₀ (by linarith)
      have hpow2 : (10 * Real.log x) ^ (2 ^ (2 * kB) + 2 ^ (2 * kB1 + 2)) * (10 * Real.log x) ^ 10 ≤
          ((10 * Real.log x) ^ (2 ^ (2 * kB) + 2 ^ (2 * kB1 + 2) + 10)) ^ 2 := by
        rw [← pow_add, sq]; exact le_mul_of_one_le_right (by positivity) hge1
      calc _ ≤ (8 * (K * L * M) * (5 * Real.log x) ^ (2 ^ (2 * kB) + 2 ^ (2 * kB1 + 2))) *
              (18 * (K * L * M) * (10 * Real.log x) ^ 10) :=
            hcs.trans (mul_le_mul hsq1 hsq2 (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
        _ ≤ (8 * (K * L * M) * (10 * Real.log x) ^ (2 ^ (2 * kB) + 2 ^ (2 * kB1 + 2))) *
              (18 * (K * L * M) * (10 * Real.log x) ^ 10) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h510 (by positivity)) (by positivity)
        _ = 144 * (K * L * M) ^ 2 * ((10 * Real.log x) ^ (2 ^ (2 * kB) + 2 ^ (2 * kB1 + 2)) * (10 * Real.log x) ^ 10) := by ring
        _ ≤ 256 * (K * L * M) ^ 2 * ((10 * Real.log x) ^ (2 ^ (2 * kB) + 2 ^ (2 * kB1 + 2) + 10)) ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num : (144 : ℝ) ≤ 256) (sq_nonneg _)) hpow2 (by positivity) (by positivity)
        _ = _ := by ring
    exact (sq_le_sq₀
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
      (show 0 ≤ 16 * (K * L * M) * (10 * Real.log x) ^ (2 ^ (2 * kB) + 2 ^ (2 * kB1 + 2) + 10) by positivity)).mp hsq_all
  have hpart2 : (∑ q ∈ Qset, (1 : ℝ) / (q.totient : ℝ)) * (∑ m ∈ dyadicIoc M, ‖β m‖) * (∑ n ∈ I, ‖α n‖ * (n.divisors.card : ℝ)) ≤
      16 * (K * L * M) * (10 * Real.log x) ^ (2 ^ kB + 2 ^ (kB1 + 1) + 2) := by
    have h1 := mul_le_mul (mul_le_mul hQ_tot hβ_l1 (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity))
      hα_l1 (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    have h510 : (5 * Real.log x) ^ (2 ^ kB + 2 ^ (kB1 + 1) + 2) ≤ (10 * Real.log x) ^ (2 ^ kB + 2 ^ (kB1 + 1) + 2) :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    calc _ ≤ (2 * (5 * Real.log x) ^ 2) * (2 * M * (5 * Real.log x) ^ (2 ^ kB)) * (4 * K * L * (5 * Real.log x) ^ (2 ^ (kB1 + 1))) := h1
      _ = 16 * (K * L * M) * (5 * Real.log x) ^ (2 ^ kB + 2 ^ (kB1 + 1) + 2) := by rw [pow_add, pow_add]; ring
      _ ≤ 16 * (K * L * M) * (10 * Real.log x) ^ (2 ^ kB + 2 ^ (kB1 + 1) + 2) := mul_le_mul_of_nonneg_left h510 (by positivity)
  have hpow_comb : (10 * Real.log x) ^ (2 ^ (2 * kB) + 2 ^ (2 * kB1 + 2) + 10) +
      (10 * Real.log x) ^ (2 ^ kB + 2 ^ (kB1 + 1) + 2) ≤ 2 * (10 * Real.log x) ^ P_exp := by
    have hge1 : 1 ≤ 10 * Real.log x := by linarith
    have hP1 : 2 ^ (2 * kB) + 2 ^ (2 * kB1 + 2) + 10 ≤ P_exp := by
      change 2 ^ (2 * kB) + 2 ^ (2 * kB1 + 2) + 10 ≤
        2 ^ (2 * kB) + 2 ^ (2 * kB1 + 2) + 2 ^ kB + 2 ^ (kB1 + 1) + 20
      exact Nat.add_le_add (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (by decide)
    have hP2 : 2 ^ kB + 2 ^ (kB1 + 1) + 2 ≤ P_exp := by
      change 2 ^ kB + 2 ^ (kB1 + 1) + 2 ≤
        2 ^ (2 * kB) + 2 ^ (2 * kB1 + 2) + 2 ^ kB + 2 ^ (kB1 + 1) + 20
      have hle : 2 ^ kB + 2 ^ (kB1 + 1) ≤
          2 ^ (2 * kB) + 2 ^ (2 * kB1 + 2) + 2 ^ kB + 2 ^ (kB1 + 1) := by
        rw [add_assoc (2 ^ (2 * kB) + 2 ^ (2 * kB1 + 2))]
        exact Nat.le_add_left _ _
      exact Nat.add_le_add hle (by decide)
    have h1 := pow_le_pow_right₀ hge1 hP1
    have h2 := pow_le_pow_right₀ hge1 hP2
    linarith
  have hE_ratio : (1 / ((sqfreeDyadic E).card : ℝ)) * (2 * E / z0Param x) ≤ 400 / Real.sqrt (z0Param x) := by
    have h1 : E / ((sqfreeDyadic E).card : ℝ) ≤ 200 := by rw [div_le_iff₀ hcardE_pos]; linarith
    have hsqrt : Real.sqrt (z0Param x) ≤ z0Param x := by
      have hs1 : (1 : ℝ) ≤ Real.sqrt (z0Param x) := by
        simpa [Real.sqrt_one] using Real.sqrt_le_sqrt hz0_ge1
      calc Real.sqrt (z0Param x) = Real.sqrt (z0Param x) * 1 := (mul_one _).symm
        _ ≤ Real.sqrt (z0Param x) * Real.sqrt (z0Param x) :=
          mul_le_mul_of_nonneg_left hs1 (Real.sqrt_nonneg _)
        _ = z0Param x := Real.mul_self_sqrt hz0_pos.le
    calc (1 / ((sqfreeDyadic E).card : ℝ)) * (2 * E / z0Param x)
        = 2 * (E / ((sqfreeDyadic E).card : ℝ)) / z0Param x := by ring
      _ ≤ 2 * 200 / Real.sqrt (z0Param x) := div_le_div₀ (by norm_num) (by linarith) (Real.sqrt_pos.mpr hz0_pos) hsqrt
      _ = 400 / Real.sqrt (z0Param x) := by ring
  have hz_save : (10 * Real.log x) ^ P_exp / Real.sqrt (z0Param x) ≤ (10 : ℝ) ^ P_exp * C_z / (Real.log x) ^ A := by
    rw [mul_pow, div_le_div_iff₀ (Real.sqrt_pos.mpr hz0_pos) (Real.rpow_pos_of_pos (by linarith) A)]
    have h1 := hz x hx
    rw [Real.rpow_add (by linarith : 0 < Real.log x), Real.rpow_natCast] at h1
    calc (10 : ℝ) ^ P_exp * (Real.log x) ^ P_exp * (Real.log x) ^ A
        = (10 : ℝ) ^ P_exp * ((Real.log x) ^ A * (Real.log x) ^ P_exp) := by ring
      _ ≤ (10 : ℝ) ^ P_exp * (C_z * Real.sqrt (z0Param x)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (10 : ℝ) ^ P_exp * C_z * Real.sqrt (z0Param x) := by ring
  calc (1 / ((sqfreeDyadic E).card : ℝ)) *
        ∑ e ∈ sqfreeDyadic E, ∑ q ∈ Qset,
          ‖∑ m ∈ dyadicIoc M, β m * ∑ n ∈ I.filter (fun n => ¬ Nat.Coprime n e), α n * apWeightC a q (m * n)‖
      ≤ (1 / ((sqfreeDyadic E).card : ℝ)) * ((2 * E / z0Param x) *
          (16 * (K * L * M) * (10 * Real.log x) ^ (2 ^ (2 * kB) + 2 ^ (2 * kB1 + 2) + 10) +
           16 * (K * L * M) * (10 * Real.log x) ^ (2 ^ kB + 2 ^ (kB1 + 1) + 2))) :=
        mul_le_mul_of_nonneg_left (htri.trans (mul_le_mul_of_nonneg_left (add_le_add hpart1 hpart2) (by positivity))) (by positivity)
    _ ≤ (400 / Real.sqrt (z0Param x)) * (32 * (K * L * M) * (10 * Real.log x) ^ P_exp) := by
        rw [← mul_assoc]
        refine mul_le_mul hE_ratio ?_ (by positivity) (by positivity)
        have : 16 * (K * L * M) * ((10 * Real.log x) ^ (2 ^ (2 * kB) + 2 ^ (2 * kB1 + 2) + 10) +
            (10 * Real.log x) ^ (2 ^ kB + 2 ^ (kB1 + 1) + 2)) ≤ 16 * (K * L * M) * (2 * (10 * Real.log x) ^ P_exp) :=
          mul_le_mul_of_nonneg_left hpow_comb (by positivity)
        linarith
    _ = 12800 * (K * L * M) * ((10 * Real.log x) ^ P_exp / Real.sqrt (z0Param x)) := by ring
    _ ≤ 12800 * (K * L * M) * ((10 : ℝ) ^ P_exp * C_z / (Real.log x) ^ A) := mul_le_mul_of_nonneg_left hz_save (by positivity)
    _ ≤ 10 ^ 6 * (10 : ℝ) ^ P_exp * C_z * (K * L * M) / (Real.log x) ^ A := by
        have hnn : 0 ≤ (10 : ℝ) ^ P_exp * C_z * (K * L * M) / (Real.log x) ^ A := by positivity
        have hrew : 12800 * (K * L * M) * ((10 : ℝ) ^ P_exp * C_z / (Real.log x) ^ A) =
            12800 * ((10 : ℝ) ^ P_exp * C_z * (K * L * M) / (Real.log x) ^ A) := by ring
        have hrew2 : 10 ^ 6 * (10 : ℝ) ^ P_exp * C_z * (K * L * M) / (Real.log x) ^ A =
            10 ^ 6 * ((10 : ℝ) ^ P_exp * C_z * (K * L * M) / (Real.log x) ^ A) := by ring
        linarith

end
end MaynardReduction.TripleDispersion
