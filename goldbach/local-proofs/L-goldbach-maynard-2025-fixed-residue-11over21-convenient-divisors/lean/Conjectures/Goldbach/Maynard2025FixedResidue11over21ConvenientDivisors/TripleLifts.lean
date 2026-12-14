import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TriplePrice
import Conjectures.TwinPrimes.SwitchThroughSquareRoot.Common

/-
Section 18. Restore the physical trilinear dispersion interface, using our
own smooth weight in both Poisson columns. The shapes of the two sums and
the target range are from TripleRoughBDH and TripleRoughBFI in Goldbach commit
10ed3398bc0117481174ea2782e043bb1e15d31a (Meredith2328). The Fourier
transform here is that of FactorRow.bump, not of SwitchSqrt.smoothBump.
-/

namespace MaynardReduction.TripleDispersion

open Finset Filter
open TripleCRT TripleSpectrum TripleSpectrum.Rate
open scoped BigOperators Classical FourierTransform SchwartzMap ContDiff

noncomputable section

def dyadicIoc (Y : ℝ) := Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊
def sqfreeDyadic (E : ℝ) := (dyadicIoc E).filter Squarefree
def outerIoc (K L : ℝ) := Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊
def convSeq (K L : ℝ) (η lam : ℕ → ℂ) :=
  convolution (dyadicIoc K) (dyadicIoc L) η lam

def DivisorBounded (B : ℝ) (f : ℕ → ℂ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ (n.divisors.card : ℝ) ^ B

abbrev bumpFun := FactorRow.bump
abbrev bumpHat := FactorRow.packetHat

theorem bumpFun_nonneg (y : ℝ) : 0 ≤ bumpFun y := (FactorRow.bump_bounds y).1
theorem bumpFun_le_one (y : ℝ) : bumpFun y ≤ 1 := (FactorRow.bump_bounds y).2

theorem bumpFun_eq_zero_of_le {y : ℝ} (hy : y ≤ 1 / 2) : bumpFun y = 0 := by
  by_contra hn
  linarith only [hy, (FactorRow.bump_support hn).1]

theorem bumpFun_eq_zero_of_ge {y : ℝ} (hy : 5 / 2 ≤ y) : bumpFun y = 0 := by
  by_contra hn
  linarith only [hy, (FactorRow.bump_support hn).2]

theorem bumpHat_fourier :
    bumpHat = fun ξ : ℝ => (𝓕 (FactorRow.packetSchwartz (s := 1) (by norm_num)) : 𝓢(ℝ,ℂ)) ξ := by
  funext ξ
  rw [FactorRow.packetSchwartz_fourier, Complex.ofReal_one, mul_one, one_mul]

theorem bumpHat_deriv_bounds :
    ∃ M : ℝ, 0 < M ∧ ContDiff ℝ 2 bumpHat ∧
      (∀ ξ : ℝ, ‖bumpHat ξ‖ ≤ M) ∧ (∀ ξ : ℝ, ‖deriv bumpHat ξ‖ ≤ M) := by
  rw [bumpHat_fourier]
  let f : 𝓢(ℝ,ℂ) := 𝓕 (FactorRow.packetSchwartz (s := 1) (by norm_num))
  obtain ⟨C₀, hC₀, h₀⟩ := f.decay 0 0
  obtain ⟨C₁, hC₁, h₁⟩ := f.decay 0 1
  refine ⟨max C₀ C₁, by positivity, f.smooth 2, ?_, ?_⟩
  · intro ξ
    have h := h₀ ξ
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h
    exact h.trans (le_max_left _ _)
  · intro ξ
    have h := h₁ ξ
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      iteratedDeriv_one] at h
    exact h.trans (le_max_right _ _)

theorem bumpFun_deriv_bounds :
    ∃ M : ℝ, 0 < M ∧ ContDiff ℝ 2 bumpFun ∧ (∀ y : ℝ, |deriv bumpFun y| ≤ M) := by
  have hd : ContDiff ℝ ∞ (deriv bumpFun) :=
    ContDiff.deriv' (by simpa using FactorRow.bump_smooth)
  obtain ⟨C, hC⟩ := FactorRow.bump_compact.deriv.exists_bound_of_continuous hd.continuous
  exact ⟨max 1 C, by positivity, FactorRow.bump_smooth.of_le (by simp),
    fun y => by rw [← Real.norm_eq_abs]; exact (hC y).trans (le_max_right _ _)⟩

theorem divisors_card_pos_of_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ n.divisors.card :=
  Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, Nat.ne_of_gt hn⟩⟩

theorem divisors_rpow_le_rpow {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ^ B ≤ C * (n : ℝ) ^ ε := by
  rcases hB.eq_or_lt with he | hb
  · subst B
    refine ⟨1, by norm_num, fun n hn => ?_⟩
    rw [Real.rpow_zero, one_mul]
    exact Real.one_le_rpow (by exact_mod_cast hn) hε.le
  obtain ⟨C, hc, h⟩ := FactorRow.divisor_bound (ε / B) (div_pos hε hb)
  refine ⟨C ^ B, Real.rpow_pos_of_pos hc _, fun n hn => ?_⟩
  refine (Real.rpow_le_rpow (Nat.cast_nonneg _) (h n hn) hb.le).trans_eq ?_
  rw [Real.mul_rpow hc.le (by positivity), ← Real.rpow_mul (Nat.cast_nonneg _),
    div_mul_cancel₀ _ hb.ne']

theorem divisor_window {B ε : ℝ} (hB : 1 ≤ B) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ n : ℕ, (n : ℝ) ≤ x ^ 16 →
      (n.divisors.card : ℝ) ^ B ≤ x ^ ε := by
  have hb := zero_lt_one.trans_le hB
  filter_upwards [tau_packet (div_pos hε hb), eventually_gt_atTop (0 : ℝ)] with x h hx
  intro n hn
  obtain ⟨D, hd, hD, hτ⟩ := h
  have h₁ : (1 : ℝ) ≤ D := by exact_mod_cast hd
  have hv := (Nat.cast_le.mpr (hτ n hn) : (n.divisors.card : ℝ) ≤ D).trans
    ((le_self_pow₀ h₁ (by decide : (10 : ℕ) ≠ 0)).trans hD)
  refine (Real.rpow_le_rpow (Nat.cast_nonneg _) hv hb.le).trans_eq ?_
  rw [← Real.rpow_mul hx.le, div_mul_cancel₀ _ hb.ne']

theorem dyadic_bounds {Y : ℝ} (hy : 0 < Y) {d : ℕ} (hd : d ∈ dyadicIoc Y) :
    Y < (d : ℝ) ∧ (d : ℝ) ≤ 2 * Y := by
  obtain ⟨h, h'⟩ := Finset.mem_Ioc.mp hd
  exact ⟨(Nat.floor_lt hy.le).mp h, (Nat.cast_le.mpr h').trans (Nat.floor_le (by positivity))⟩

theorem outer_bounds {K L : ℝ} (hk : 0 < K) (hl : 0 < L)
    {c : ℕ} (hc : c ∈ outerIoc K L) : K * L ≤ (c : ℝ) ∧ (c : ℝ) ≤ 4 * (K * L) := by
  obtain ⟨h, h'⟩ := Finset.mem_Ioc.mp hc
  refine ⟨((Nat.floor_lt (mul_pos hk hl).le).mp h).le, ?_⟩
  rw [← mul_assoc]
  exact (Nat.cast_le.mpr h').trans (Nat.floor_le (by positivity))

theorem product_mem {K L : ℝ} (hk : 0 < K) (hl : 0 < L)
    (d : ℕ) (hd : d ∈ dyadicIoc K) (n : ℕ) (hn : n ∈ dyadicIoc L) :
    d * n ∈ outerIoc K L := by
  obtain ⟨hd₁, hd₂⟩ := dyadic_bounds hk hd
  obtain ⟨hn₁, hn₂⟩ := dyadic_bounds hl hn
  refine Finset.mem_Ioc.mpr ⟨(Nat.floor_lt (mul_pos hk hl).le).mpr ?_, Nat.le_floor ?_⟩
  · rw [Nat.cast_mul]
    exact (mul_lt_mul_of_pos_right hd₁ hl).trans (mul_lt_mul_of_pos_left hn₁ (hk.trans hd₁))
  · rw [Nat.cast_mul]
    exact (mul_le_mul hd₂ hn₂ (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)

def tripleE1 (a : ℤ) (Q E M K L : ℝ) (H₁ : ℕ) (α : ℕ → ℂ) : ℂ :=
  ∑ e ∈ sqfreeDyadic E,
    ∑ q ∈ (Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs),
      ((bumpFun ((q : ℝ) / Q) / ((q : ℝ) * ((q * e).totient : ℝ)) : ℝ) : ℂ) *
        (∑ n₂ ∈ (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n₂ => Nat.Coprime n₂ (q * e)),
            star (α n₂)) *
        (∑ n₁ ∈ (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n₁ => Nat.Coprime n₁ (q * e)),
            α n₁ *
              ∑ h ∈ (Finset.Icc (-(H₁ : ℤ)) (H₁ : ℤ)).erase 0,
                bumpHat ((h : ℝ) * M / (q : ℝ)) *
                  SwitchSqrt.eC (((a : ℝ) * (h : ℝ) * ((((n₁ : ZMod q)⁻¹).val : ℕ) : ℝ)) / (q : ℝ)))

def tripleE2 (a : ℤ) (Q E M K L Δ : ℝ) (H₂ : ℕ) (α : ℕ → ℂ) : ℂ :=
  ∑ e ∈ sqfreeDyadic E,
    ∑ q ∈ (Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs),
      ((bumpFun ((q : ℝ) / Q) / (q : ℝ) : ℝ) : ℂ) *
        ∑ n₁ ∈ (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n₁ => Nat.Coprime n₁ (q * e)),
          ∑ n₂ ∈ (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n₂ =>
              Nat.Coprime n₂ (q * e) ∧ Nat.Coprime n₁ n₂ ∧
              ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧
              Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)|),
            α n₁ * star (α n₂) *
              ∑ h ∈ (Finset.Icc (-(H₂ : ℤ)) (H₂ : ℤ)).erase 0,
                bumpHat ((h : ℝ) * M / (q : ℝ)) *
                  SwitchSqrt.eC (((a : ℝ) * (h : ℝ) * ((((n₁ : ZMod q)⁻¹).val : ℕ) : ℝ)) / (q : ℝ))

def rowPhase (a : ℤ) (q c : ℕ) (M : ℝ) (h : ℤ) :=
  bumpHat ((h : ℝ) * M / (q : ℝ)) *
    SwitchSqrt.eC (((a : ℝ) * (h : ℝ) * ((((c : ZMod q)⁻¹).val : ℕ) : ℝ)) / (q : ℝ))

theorem phase_identity (a h : ℤ) (q c : ℕ) :
    SwitchSqrt.eC (((a : ℝ) * (h : ℝ) * ((((c : ZMod q)⁻¹).val : ℕ) : ℝ)) / (q : ℝ)) =
      FactorRow.exponential (a * h) c q := by
  unfold SwitchSqrt.eC FactorRow.exponential
  rw [Int.cast_mul, Int.cast_natCast]
  congr 3
  ring

def singleCell (Q M Δ : ℝ) (a : ℤ) (H : ℕ) (α : ℕ → ℂ) (e q c b : ℕ) :=
  if Δ ≤ |(c : ℝ) - b| ∧ Live c q 1 e b then
    ((bumpFun ((q : ℝ) / Q) / (q : ℝ) : ℝ) : ℂ) *
      (α c * star (α b) * ∑ h ∈ Pricing.fullBand H, rowPhase a q c M h)
  else 0

theorem weighted_box (C : Finset ℕ) (Q M Δ : ℝ) (a : ℤ) (H : ℕ) (α : ℕ → ℂ) (e q : ℕ) :
    ((bumpFun ((q : ℝ) / Q) / (q : ℝ) : ℝ) : ℂ) *
      (∑ c ∈ C.filter (fun c => c.Coprime (q * e)),
        ∑ b ∈ C.filter (fun b => b.Coprime (q * e) ∧ c.Coprime b ∧
          ((q * e : ℕ) : ℤ) ∣ ((c : ℤ) - b) ∧ Δ ≤ |(c : ℝ) - b|),
          α c * star (α b) * ∑ h ∈ Pricing.fullBand H, rowPhase a q c M h) =
    ∑ c ∈ C, ∑ b ∈ C, singleCell Q M Δ a H α e q c b := by
  rw [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : c.Coprime (q * e)
  · rw [ite_eq_left hc, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have he : (b.Coprime (q * e) ∧ c.Coprime b ∧ ((q * e : ℕ) : ℤ) ∣ ((c : ℤ) - b) ∧
        Δ ≤ |(c : ℝ) - b|) ↔ Δ ≤ |(c : ℝ) - b| ∧ Live c q 1 e b := by
      simp only [Live, one_mul, Nat.modEq_iff_dvd]
      tauto
    simp only [singleCell, he, mul_ite, mul_zero]
  · simp [hc, singleCell, Live]

theorem row_exchange {Q : ℝ} (hQ : 0 < Q) (M Δ : ℝ) (a : ℤ) (H : ℕ)
    (α : ℕ → ℂ) (e c b : ℕ) :
    (∑ q ∈ (Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs),
      singleCell Q M Δ a H α e q c b) =
    star (α b) * (if Δ ≤ |(c : ℝ) - b| then
      α c * TripleCRT.coefficient Q M a (Pricing.fullBand H) (fun _ => 1) c b e else 0) := by
  by_cases h : Δ ≤ |(c : ℝ) - b|
  · have hf : (Finset.Icc 1 ⌊3 * Q⌋₊).filter
        (fun q : ℕ => q.Coprime a.natAbs ∧ Live c q 1 e b) =
        ((Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs)).filter
          (fun q => Live c q 1 e b) := by rw [Finset.filter_filter]
    simp only [singleCell, h, true_and, ↓reduceIte, TripleCRT.coefficient, originalQ, one_mul, hf]
    rw [Finset.sum_comm, Finset.sum_filter (p := fun q => Live c q 1 e b)]
    simp only [Finset.mul_sum, mul_ite, mul_zero]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hl : Live c q 1 e b
    · simp only [hl, ↓reduceIte]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [arch_at_q hQ, hat_eq_packetHat, rowPhase, phase_identity, beta,
        Complex.ofReal_div, Complex.ofReal_natCast]
      unfold bumpFun bumpHat
      ring
    · simp [hl]
  · simp [h, singleCell]

theorem tripleE2_eq {Q : ℝ} (hQ : 0 < Q) (E M K L Δ : ℝ) (a : ℤ) (H : ℕ) (α : ℕ → ℂ) :
    tripleE2 a Q E M K L Δ H α =
      originalE2 (outerIoc K L) (sqfreeDyadic E) (Pricing.fullBand H)
        Q M Δ a α (fun _ => 1) := by
  change (∑ e ∈ sqfreeDyadic E,
    ∑ q ∈ (Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs),
      ((bumpFun ((q : ℝ) / Q) / (q : ℝ) : ℝ) : ℂ) *
        ∑ c ∈ (outerIoc K L).filter (fun c => c.Coprime (q * e)),
          ∑ b ∈ (outerIoc K L).filter (fun b => b.Coprime (q * e) ∧ c.Coprime b ∧
            ((q * e : ℕ) : ℤ) ∣ ((c : ℤ) - b) ∧ Δ ≤ |(c : ℝ) - b|),
            α c * star (α b) * ∑ j ∈ Pricing.fullBand H, rowPhase a q c M j) = _
  simp_rw [weighted_box]
  conv_lhs =>
    arg 2
    ext e
    rw [Finset.sum_comm]
    arg 2
    ext c
    rw [Finset.sum_comm]
  rw [Finset.sum_comm, originalE2]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ => row_exchange hQ M Δ a H α e c b

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem triple_bfi_e2
    (a : ℤ) (ha : a ≠ 0) (ε B₀ c₁ c₂ : ℝ)
    (hε : 0 < ε) (hε_le : ε ≤ 1 / 1000) (hB₀ : 1 ≤ B₀) (hc₁ : 0 < c₁) (_hc₁₂ : c₁ ≤ c₂) :
    ∃ X₀ C : ℝ, 16 ≤ X₀ ∧ 0 < C ∧
      ∀ (x Q E K L M Δ : ℝ) (H₂ : ℕ) (η lam : ℕ → ℂ),
        X₀ ≤ x →
        c₁ * x ≤ K * L * M → K * L * M ≤ c₂ * x →
        x ^ ε ≤ K → x ^ ε ≤ L → x ^ ε ≤ M →
        x ^ ((1 : ℝ) / 2 - ε / 2) ≤ Q → Q ≤ x ^ ((11 : ℝ) / 21) →
        Q * x ^ ε ≤ K * L →
        L ≤ K →
        ((K * L ≤ x ^ ((4 : ℝ) / 7 - ε) ∧ K ≤ (K * L) ^ ((3 : ℝ) / 4)) ∨
         (x ^ ((1 : ℝ) / 7) ≤ L ∧ K ≤ x ^ ((3 : ℝ) / 7 + ε) ∧
          K * L ≤ x ^ ((3 : ℝ) / 5 + ε) ∧ K * L ^ 4 ≤ x ^ ((26 : ℝ) / 21 + 2 * ε))) →
        E = max 1 (K ^ 2 * L / x ^ (1 - ε / 2)) →
        K * L / x ^ (ε / 100) ≤ Δ → Δ ≤ K * L / 2 →
        (Q / M) * x ^ (ε / 100) - 1 ≤ (H₂ : ℝ) → (H₂ : ℝ) ≤ (Q / M) * x ^ (ε / 100) →
        DivisorBounded B₀ η → DivisorBounded B₀ lam →
        ‖tripleE2 a Q E M K L Δ H₂ (convSeq K L η lam)‖ ≤
          C * (K * L) ^ 2 / (Q * x ^ (ε / 10)) := by
  obtain ⟨C, hc, h⟩ := Pricing.hard_e2_uniform ha hε hc₁
  obtain ⟨y, hy⟩ := eventually_atTop.mp
    (h.and (divisor_window hB₀ (by positivity : 0 < ε / 500)))
  refine ⟨max 16 y, C, le_max_left _ _, hc, ?_⟩
  intro x Q E K L M Δ H η lam hx hs _ hK hL hM hQ₁ hQ₂ hsize hord hregion he hΔ _ hlo hhi hη hlam
  have hx₁ : 16 ≤ x := (le_max_left _ _).trans hx
  have hxx : 1 < x := by linarith only [hx₁]
  have hxp := zero_lt_one.trans hxx
  obtain ⟨hmain, hwindow⟩ := hy x ((le_max_right _ _).trans hx)
  have hq := (Real.rpow_pos_of_pos hxp _).trans_le hQ₁
  have hk := (Real.rpow_pos_of_pos hxp _).trans_le hK
  have hl := (Real.rpow_pos_of_pos hxp _).trans_le hL
  have hm := (Real.rpow_pos_of_pos hxp _).trans_le hM
  have he' : 0 < E := by rw [he]; positivity
  let q := Real.logb x Q
  let k := Real.logb x K
  let l := Real.logb x L
  let e := max 0 (2 * k + l - (1 - ε / 2))
  have eq : Q = x ^ q := log_power hxx hq
  have ek : K = x ^ k := log_power hxx hk
  have el : L = x ^ l := log_power hxx hl
  have ekl : K * L = x ^ (k + l) := by rw [ek, el, Real.rpow_add hxp]
  have ee : E = x ^ e := by
    have hmon : Monotone (fun t : ℝ => x ^ t) :=
      fun _ _ h' => Real.rpow_le_rpow_of_exponent_le hxx.le h'
    unfold e
    rw [hmon.map_max]
    change E = max (x ^ (0 : ℝ)) (x ^ (2 * k + l - (1 - ε / 2)))
    rw [Real.rpow_zero, Real.rpow_sub hxp, Real.rpow_add hxp, two_mul,
      Real.rpow_add hxp, ← ek, ← el, ← sq]
    exact he
  have qlo : 1 / 2 - ε / 2 ≤ q :=
    (Real.rpow_le_rpow_left_iff hxx).mp (hQ₁.trans_eq eq)
  have qhi : q ≤ 11 / 21 :=
    (Real.rpow_le_rpow_left_iff hxx).mp (eq.symm.trans_le hQ₂)
  have order : l ≤ k :=
    (Real.rpow_le_rpow_left_iff hxx).mp (el.symm.trans_le (hord.trans_eq ek))
  have prod : q + ε ≤ k + l := by
    rw [← Real.rpow_le_rpow_left_iff hxx, Real.rpow_add hxp, ← eq, ← ekl]
    exact hsize
  have hr : Range ε q k l e (q + k + l - 1 + ε / 50) := by
    refine ⟨hε, hε_le, qlo, qhi, order, prod, rfl, by linarith only [qlo, prod, hε], le_rfl, ?_⟩
    rcases hregion with ⟨h₁, h₂⟩ | ⟨h₁, h₂, h₃, h₄⟩
    · left
      refine ⟨(Real.rpow_le_rpow_left_iff hxx).mp (ekl.symm.trans_le h₁), ?_⟩
      rw [ekl, ← Real.rpow_mul hxp.le, mul_comm (k + l)] at h₂
      exact (Real.rpow_le_rpow_left_iff hxx).mp (ek.symm.trans_le h₂)
    · right
      refine ⟨(Real.rpow_le_rpow_left_iff hxx).mp (h₁.trans_eq el),
        (Real.rpow_le_rpow_left_iff hxx).mp (ek.symm.trans_le h₂),
        (Real.rpow_le_rpow_left_iff hxx).mp (ekl.symm.trans_le h₃), ?_⟩
      have h₅ : K * L ^ 4 = x ^ (k + 4 * l) := by
        rw [ek, el, Real.rpow_add hxp, ← Real.rpow_mul_natCast hxp.le]
        push_cast
        ring_nf
      exact (Real.rpow_le_rpow_left_iff hxx).mp (h₅.symm.trans_le h₄)
  have hK' : K ≤ x := ek.trans_le
    ((Real.rpow_le_rpow_of_exponent_le hxx.le
      (by linarith only [hr.long,hr.product_hi,hε_le] : k ≤ 1)).trans_eq (Real.rpow_one _))
  have coeff {V : ℝ} (hv : 0 < V) (hvx : V ≤ x) {f : ℕ → ℂ} (hf : DivisorBounded B₀ f) :
      ∀ n ∈ dyadicIoc V, ‖f n‖ ≤ x ^ (ε / 500) := by
    intro n hn
    have hh := dyadic_bounds hv hn
    refine (hf n (Nat.cast_pos.mp (hv.trans hh.1))).trans (hwindow n ?_)
    calc
      _ ≤ 2 * V := hh.2
      _ ≤ x ^ 2 := by nlinarith only [hvx,hx₁]
      _ ≤ x ^ 16 := pow_le_pow_right₀ hxx.le (by decide)
  let b : Cell := ⟨1, E, L, 1, 1, K * L, K, 1, zero_lt_one, he', hl,
    zero_lt_one, zero_lt_one, mul_pos hk hl, hk, zero_le_one⟩
  rw [tripleE2_eq hq]
  refine hmain (b := b) (C := outerIoc K L) (D := dyadicIoc K) (E := sqfreeDyadic E)
    (N := dyadicIoc L) (η := η) (lam := lam) hr eq ek el ee rfl hm ?_ hΔ hlo hhi
    (fun _ hc' => outer_bounds hk hl hc') ?_ ?_ ?_ (product_mem hk hl)
    (coeff hk hK' hη) (coeff hl (hord.trans hK') hlam)
  · exact hs.trans_eq (by change K * L * M = M * K * L; ring)
  · intro d hd
    have hd' := dyadic_bounds hk hd
    change K ≤ (d : ℝ) ∧ (d : ℝ) ≤ 4 * K
    exact ⟨hd'.1.le, by linarith only [hk,hd'.2]⟩
  · intro i hi
    have hi' := dyadic_bounds he' (Finset.mem_filter.mp hi).1
    exact ⟨hi'.1.le, hi'.2⟩
  · intro n hn
    have hn' := dyadic_bounds hl hn
    exact ⟨hn'.1.le, hn'.2⟩

end
end MaynardReduction.TripleDispersion

/-
Section 18. Lift the progression discrepancy up to q times e and expand its
weighted square before introducing any absolute values. Keep the trilinear
convolution as an actual sum over d and n.
The divisor moments, squarefree count and unit-lift identities are adapted
from PrepLemmas, DispersionPrep2Part1, TripleRoughBDHPart1 and the finite
part of TripleRoughDispersionPart2 in Goldbach 10ed3398bc0117481174ea2782e043bb1e15d31a
by Meredith2328. Use the Mathlib totient and divisor product
inequalities, and Common for the elementary harmonic estimate.
-/
namespace MaynardReduction.TripleDispersion
open Finset Filter
open scoped BigOperators Topology Classical ComplexConjugate

noncomputable section

def bumpC (x : ℝ) : ℂ := bumpFun x

theorem bumpFun_eq_one {x : ℝ} (hx : 1 ≤ x) (hy : x ≤ 2) : bumpFun x = 1 :=
  FactorRow.bump_unit hx hy

theorem harmonic_le_log_add_one {X : ℕ} (hx : 1 ≤ X) :
    (∑ m ∈ Icc 1 X, (1 : ℝ) / (m : ℝ)) ≤ Real.log (X : ℝ) + 1 :=
  SwitchSqrt.sum_inv_Icc_le_log_add_one _ hx

def z0Param (x : ℝ) : ℝ :=
  x ^ ((1 : ℝ) / (Real.log (Real.log x)) ^ 3)

def IsRoughGt (z : ℝ) (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → z < (p : ℝ)

def RoughSupported (z : ℝ) (f : ℕ → ℂ) : Prop :=
  ∀ n : ℕ, f n ≠ 0 → IsRoughGt z n

def apWeightR (a : ℤ) (q n : ℕ) : ℝ :=
  (if ((q : ℤ) ∣ ((n : ℤ) - a)) then (1 : ℝ) else 0) -
    (if Nat.Coprime n q then (1 : ℝ) / (Nat.totient q : ℝ) else 0)

def apWeightC (a : ℤ) (q n : ℕ) : ℂ :=
  (apWeightR a q n : ℂ)

def trilinearDisc (a : ℤ) (q : ℕ) (K L M : ℝ) (η lam β : ℕ → ℂ) : ℂ :=
  ∑ k ∈ dyadicIoc K, ∑ ℓ ∈ dyadicIoc L, ∑ m ∈ dyadicIoc M,
    η k * lam ℓ * β m * apWeightC a q (k * ℓ * m)

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 8192 in
lemma totient_mul_ge (a b : ℕ) : a.totient * b.totient ≤ (a * b).totient :=
  Nat.totient_super_multiplicative _ _

lemma card_divisors_mul_le {a b : ℕ} (_ha : 1 ≤ a) (_hb : 1 ≤ b) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  rw [Nat.divisors_mul]
  exact Finset.card_mul_le

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 8192 in
lemma sum_divisors_pow_div_le (k : ℕ) :
    ∀ X : ℕ, 1 ≤ X →
      (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ k) / (n : ℝ)) ≤
        (∑ m ∈ Finset.Icc 1 X, (1 : ℝ) / (m : ℝ)) ^ (2 ^ k) := by
  induction k with
  | zero =>
    intro X _
    simp
  | succ k ih =>
    intro X hX
    have hHnn : 0 ≤ ∑ m ∈ Finset.Icc 1 X, (1 : ℝ) / (m : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity

    have hExpand :
        (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ (k + 1)) / (n : ℝ)) =
        ∑ d ∈ Finset.Icc 1 X,
          ∑ m ∈ Finset.Icc 1 (X / d), (((d * m).divisors.card : ℝ) ^ k) / ((d * m : ℕ) : ℝ) := by
      have h1 : ∀ n ∈ Finset.Icc 1 X,
          ((n.divisors.card : ℝ) ^ (k + 1)) / (n : ℝ) =
            ∑ d ∈ n.divisors, ((n.divisors.card : ℝ) ^ k) / (n : ℝ) := by
        intro n _
        rw [pow_succ', Finset.sum_const, nsmul_eq_mul, mul_div_assoc]
      rw [Finset.sum_congr rfl h1]

      have hSwap :
          (∑ n ∈ Finset.Icc 1 X, ∑ d ∈ n.divisors, ((n.divisors.card : ℝ) ^ k) / (n : ℝ)) =
          ∑ n ∈ Finset.Icc 1 X, ∑ d ∈ Finset.Icc 1 X,
            if d ∣ n then ((n.divisors.card : ℝ) ^ k) / (n : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun n hn => ?_
        obtain ⟨hn1, hnX⟩ := Finset.mem_Icc.mp hn
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext d
        simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨hdvd, _⟩
          exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd (by omega), (Nat.le_of_dvd (by omega) hdvd).trans hnX⟩, hdvd⟩
        · rintro ⟨_, hdvd⟩
          exact ⟨hdvd, by omega⟩
      rw [hSwap, Finset.sum_comm]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdPos : 0 < d := (Finset.mem_Icc.mp hd).1
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun n _ => n / d) ?_ ?_ ?_ ?_
      · intro n hn
        obtain ⟨hnI, hdvd⟩ := Finset.mem_filter.mp hn
        obtain ⟨hn1, hnX⟩ := Finset.mem_Icc.mp hnI
        have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
        have hm1 : 1 ≤ n / d := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hmul; omega
        exact Finset.mem_Icc.mpr ⟨hm1, Nat.div_le_div_right hnX⟩
      · intro a ha b hb hab
        have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp ha).2
        have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hb).2
        rw [← h1, ← h2, hab]
      · intro m hm
        obtain ⟨hm1, hmLe⟩ := Finset.mem_Icc.mp hm
        have hdmLe : d * m ≤ X := (Nat.mul_le_mul_left d hmLe).trans (Nat.mul_div_le X d)
        have hdm1 : 1 ≤ d * m := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
        exact ⟨d * m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hdm1, hdmLe⟩, dvd_mul_right d m⟩,
          Nat.mul_div_cancel_left m hdPos⟩
      · intro n hn
        have hmul := Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2
        rw [hmul]
    rw [hExpand]
    calc
      (∑ d ∈ Finset.Icc 1 X,
          ∑ m ∈ Finset.Icc 1 (X / d), (((d * m).divisors.card : ℝ) ^ k) / ((d * m : ℕ) : ℝ))
          ≤ ∑ d ∈ Finset.Icc 1 X,
              (((d.divisors.card : ℝ) ^ k) / (d : ℝ)) *
                (∑ m ∈ Finset.Icc 1 (X / d), ((m.divisors.card : ℝ) ^ k) / (m : ℝ)) := by
            refine Finset.sum_le_sum fun d hd => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun m hm => ?_
            have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
            have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
            have hSub := card_divisors_mul_le hd1 hm1
            have hPow : ((d * m).divisors.card : ℝ) ^ k ≤
                (d.divisors.card : ℝ) ^ k * (m.divisors.card : ℝ) ^ k := by
              rw [← mul_pow]
              exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hSub) k
            have hcast : ((d * m : ℕ) : ℝ) = (d : ℝ) * (m : ℝ) := by push_cast; rfl
            rw [hcast, div_mul_div_comm]
            exact div_le_div_of_nonneg_right hPow (by positivity)
      _ ≤ ∑ d ∈ Finset.Icc 1 X,
            (((d.divisors.card : ℝ) ^ k) / (d : ℝ)) *
              (∑ m ∈ Finset.Icc 1 X, ((m.divisors.card : ℝ) ^ k) / (m : ℝ)) := by
            refine Finset.sum_le_sum fun d hd => ?_
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.Icc_subset_Icc_right (Nat.div_le_self X d)) (fun _ _ _ => by positivity)
      _ = (∑ d ∈ Finset.Icc 1 X, ((d.divisors.card : ℝ) ^ k) / (d : ℝ)) ^ 2 := by
            rw [← Finset.sum_mul, sq]
      _ ≤ ((∑ m ∈ Finset.Icc 1 X, (1 : ℝ) / (m : ℝ)) ^ (2 ^ k)) ^ 2 :=
            pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) (ih X hX) 2
      _ = (∑ m ∈ Finset.Icc 1 X, (1 : ℝ) / (m : ℝ)) ^ (2 ^ (k + 1)) := by
            rw [← pow_mul, pow_succ]

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 8192 in
lemma sum_divisors_pow_le (k : ℕ) :
    ∀ X : ℕ, 1 ≤ X →
      (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ k)) ≤
        (X : ℝ) * (∑ m ∈ Finset.Icc 1 X, (1 : ℝ) / (m : ℝ)) ^ (2 ^ k) := by

  intro X hx
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_divisors_pow_div_le k X hx) (Nat.cast_nonneg X))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn => ?_
  obtain ⟨hi,hl⟩ := Finset.mem_Icc.mp hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hi
  rw [← mul_div_assoc, le_div_iff₀ hn', mul_comm _ (n : ℝ)]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) (by positivity)
lemma sum_divisors_pow_le_log (k : ℕ) {X : ℕ} (hX : 1 ≤ X) :
    (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ k)) ≤
      (X : ℝ) * (Real.log (X : ℝ) + 1) ^ (2 ^ k) := by
  have h1 := sum_divisors_pow_le k X hX
  have h2 := harmonic_le_log_add_one hX
  exact h1.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) h2 (2 ^ k)) (Nat.cast_nonneg X))

lemma pow_moment_log (k X : ℕ) (hx : 1 ≤ X) :
    (∑ n ∈ Icc 1 X, (n.divisors.card : ℝ) ^ k / (n : ℝ)) ≤
      (1 + Real.log (X : ℝ)) ^ (2 ^ k) := by
  rw [add_comm]
  exact (sum_divisors_pow_div_le k X hx).trans
    (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity)
      (harmonic_le_log_add_one hx) _)

lemma sum_divisors_pow_div_totient_le (k X : ℕ) (hx : 1 ≤ X) :
    (∑ n ∈ Icc 1 X, (n.divisors.card : ℝ) ^ k / (n.totient : ℝ)) ≤
      2 * (1 + Real.log (X : ℝ)) ^ (2 ^ k + 1) := by
  have hp : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hx)
  calc
    _ ≤ ∑ n ∈ Icc 1 X, (2 * (1 + Real.log (X : ℝ))) * ((n.divisors.card : ℝ) ^ k / (n : ℝ)) := by
      refine Finset.sum_le_sum fun n hn => ?_
      obtain ⟨hi, hl⟩ := Finset.mem_Icc.mp hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hi
      have h : (n : ℝ) / (n.totient : ℝ) ≤ 2 * (1 + Real.log (X : ℝ)) := by
        linarith only [SwitchSqrt.div_totient_le_two_log_add_one n hi,
          Real.log_le_log hn' (Nat.cast_le.mpr hl)]
      have hphi : (0 : ℝ) < (n.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hi
      refine le_trans ?_ (mul_le_mul_of_nonneg_right h (by positivity))
      exact le_of_eq (by field_simp)
    _ ≤ 2 * (1 + Real.log (X : ℝ)) * (1 + Real.log (X : ℝ)) ^ (2 ^ k) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (pow_moment_log k X hx) (by positivity)
    _ = _ := by rw [pow_succ]; ring

open Complex

lemma divisors_rpow_le_pow_ceil {n : ℕ} (hn : 1 ≤ n) {B : ℝ} (_hB : 0 ≤ B) :
    ((n.divisors.card : ℝ) ^ B) ≤ ((n.divisors.card : ℝ) ^ ⌈B⌉₊) := by
  have h1 : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by exact_mod_cast divisors_card_pos_of_pos hn
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le h1 (Nat.le_ceil B)

lemma sum_divisors_rpow_le {B : ℝ} (hB : 0 ≤ B) {X : ℕ} (hX : 1 ≤ X) :
    (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ B)) ≤
      (X : ℝ) * (Real.log (X : ℝ) + 1) ^ (2 ^ ⌈B⌉₊) := by
  calc (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ B))
      ≤ ∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ ⌈B⌉₊) := by
        apply Finset.sum_le_sum
        intro n hn
        exact divisors_rpow_le_pow_ceil (Finset.mem_Icc.mp hn).1 hB
    _ ≤ (X : ℝ) * (Real.log (X : ℝ) + 1) ^ (2 ^ ⌈B⌉₊) :=
        sum_divisors_pow_le_log ⌈B⌉₊ hX

lemma sum_divisors_rpow_div_le {B : ℝ} (hB : 0 ≤ B) {X : ℕ} (hX : 1 ≤ X) :
    (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ B) / (n : ℝ)) ≤
      (1 + Real.log (X : ℝ)) ^ (2 ^ ⌈B⌉₊) := by
  calc (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ B) / (n : ℝ))
      ≤ ∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ ⌈B⌉₊) / (n : ℝ) := by
        apply Finset.sum_le_sum
        intro n hn
        exact div_le_div_of_nonneg_right (divisors_rpow_le_pow_ceil (Finset.mem_Icc.mp hn).1 hB)
          (Nat.cast_nonneg _)
    _ ≤ (1 + Real.log (X : ℝ)) ^ (2 ^ ⌈B⌉₊) :=
        pow_moment_log ⌈B⌉₊ X hX

lemma sum_divisors_rpow_div_totient_le {B : ℝ} (hB : 0 ≤ B) {X : ℕ} (hX : 1 ≤ X) :
    (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ B) / (n.totient : ℝ)) ≤
      2 * (1 + Real.log (X : ℝ)) ^ (2 ^ ⌈B⌉₊ + 1) := by
  calc (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ B) / (n.totient : ℝ))
      ≤ ∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ ⌈B⌉₊) / (n.totient : ℝ) := by
        apply Finset.sum_le_sum
        intro n hn
        exact div_le_div_of_nonneg_right (divisors_rpow_le_pow_ceil (Finset.mem_Icc.mp hn).1 hB)
          (Nat.cast_nonneg _)
    _ ≤ 2 * (1 + Real.log (X : ℝ)) ^ (2 ^ ⌈B⌉₊ + 1) :=
        sum_divisors_pow_div_totient_le ⌈B⌉₊ X hX

lemma mul_mem_Ioc_four {K L : ℝ} {k ℓ : ℕ} (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hk : k ∈ dyadicIoc K) (hℓ : ℓ ∈ dyadicIoc L) :
    k * ℓ ∈ Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊ := by
  have hk' := Finset.mem_Ioc.mp hk
  have hℓ' := Finset.mem_Ioc.mp hℓ
  have hk_gt : K < (k : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one K) (by exact_mod_cast Nat.lt_iff_add_one_le.mp hk'.1)
  have hℓ_gt : L < (ℓ : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one L) (by exact_mod_cast Nat.lt_iff_add_one_le.mp hℓ'.1)
  have hk_le : (k : ℝ) ≤ 2 * K := (Nat.cast_le.mpr hk'.2).trans (Nat.floor_le (by linarith))
  have hℓ_le : (ℓ : ℝ) ≤ 2 * L := (Nat.cast_le.mpr hℓ'.2).trans (Nat.floor_le (by linarith))
  refine Finset.mem_Ioc.mpr ⟨?_, ?_⟩
  · have hkl : K * L < ((k * ℓ : ℕ) : ℝ) := by push_cast; nlinarith
    have hfl : (⌊K * L⌋₊ : ℝ) ≤ K * L := Nat.floor_le (mul_nonneg hK hL)
    exact_mod_cast (lt_of_le_of_lt hfl hkl)
  · apply Nat.le_floor; push_cast; nlinarith

lemma convSeq_eq_zero_of_not_mem {K L : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L)
    (η lam : ℕ → ℂ) {n : ℕ} (hn : n ∉ Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊) :
    convSeq K L η lam n = 0 := by
  unfold convSeq TripleCRT.convolution
  apply Finset.sum_eq_zero; intro k hk
  apply Finset.sum_eq_zero; intro ℓ hℓ
  have hne : k * ℓ ≠ n := fun h => hn (h ▸ mul_mem_Ioc_four hK hL hk hℓ)
  simp [hne]

lemma convSeq_sum_eq {K L : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L)
    (η lam : ℕ → ℂ) (f : ℕ → ℂ) :
    (∑ n ∈ Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊, convSeq K L η lam n * f n) =
      ∑ k ∈ dyadicIoc K, ∑ ℓ ∈ dyadicIoc L, η k * lam ℓ * f (k * ℓ) := by
  unfold convSeq TripleCRT.convolution
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro k hk
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro ℓ hℓ
  have hmem := mul_mem_Ioc_four hK hL hk hℓ
  rw [Finset.sum_eq_single (k * ℓ)]
  · simp
  · intro n _ hne; simp [hne.symm]
  · intro hnot; exact False.elim (hnot hmem)

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 8192 in
lemma convSeq_divisorBounded {K L B₀ : ℝ} (hK : 1 ≤ K) (_hL : 1 ≤ L) (hB₀ : 0 ≤ B₀)
    {η lam : ℕ → ℂ} (hη : DivisorBounded B₀ η) (hlam : DivisorBounded B₀ lam) :
    DivisorBounded (2 * B₀ + 1) (convSeq K L η lam) := by
  intro n hn1
  have hn0 : n ≠ 0 := by omega
  have htau1 : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by exact_mod_cast divisors_card_pos_of_pos hn1
  have hrew : convSeq K L η lam n =
      ∑ k ∈ n.divisors, if k ∈ dyadicIoc K ∧ n / k ∈ dyadicIoc L then η k * lam (n / k) else 0 := by
    unfold convSeq TripleCRT.convolution
    have hinner : ∀ k ∈ dyadicIoc K,
        (∑ ℓ ∈ dyadicIoc L, if k * ℓ = n then η k * lam ℓ else 0) =
          if k ∣ n ∧ n / k ∈ dyadicIoc L then η k * lam (n / k) else 0 := by
      intro k hk
      have hk1 : 1 ≤ k := by
        have := (Finset.mem_Ioc.mp hk).1
        have hfl : 1 ≤ ⌊K⌋₊ := Nat.le_floor (by norm_cast)
        omega
      by_cases hcond : k ∣ n ∧ n / k ∈ dyadicIoc L
      · simp only [hcond.1, hcond.2, and_self, ↓reduceIte]
        rw [Finset.sum_eq_single (n / k)]
        · simp only [Nat.mul_div_cancel' hcond.1, ↓reduceIte]
        · intro ℓ _ hne
          have hnm : k * ℓ ≠ n := fun hmul =>
            hne (Nat.mul_left_cancel (by omega : 0 < k) (hmul.trans (Nat.mul_div_cancel' hcond.1).symm))
          simp only [hnm, ↓reduceIte]
        · intro hnot; exact False.elim (hnot hcond.2)
      · simp only [hcond, ↓reduceIte]
        apply Finset.sum_eq_zero; intro ℓ hℓ
        have hnm : k * ℓ ≠ n := fun hmul => by
          apply hcond
          refine ⟨⟨ℓ, hmul.symm⟩, ?_⟩
          rwa [← hmul, Nat.mul_div_cancel_left ℓ (by omega : 0 < k)]
        simp only [hnm, ↓reduceIte]
    rw [Finset.sum_congr rfl hinner]
    have h1 : (∑ k ∈ dyadicIoc K, if k ∣ n ∧ n / k ∈ dyadicIoc L then η k * lam (n / k) else 0) =
        ∑ k ∈ dyadicIoc K ∩ n.divisors, if n / k ∈ dyadicIoc L then η k * lam (n / k) else 0 := by
      rw [← Finset.sum_subset Finset.inter_subset_left]
      · apply Finset.sum_congr rfl; intro k hk
        have hdvd : k ∣ n := (Nat.mem_divisors.mp (Finset.mem_inter.mp hk).2).1
        simp only [hdvd, true_and]
      · intro k hk hnot
        have hnd : ¬ (k ∣ n) := fun hd => hnot (Finset.mem_inter.mpr ⟨hk, Nat.mem_divisors.mpr ⟨hd, hn0⟩⟩)
        simp only [hnd, false_and, ↓reduceIte]
    have h2 : (∑ k ∈ n.divisors, if k ∈ dyadicIoc K ∧ n / k ∈ dyadicIoc L then η k * lam (n / k) else 0) =
        ∑ k ∈ dyadicIoc K ∩ n.divisors, if n / k ∈ dyadicIoc L then η k * lam (n / k) else 0 := by
      rw [← Finset.sum_subset Finset.inter_subset_right]
      · apply Finset.sum_congr rfl; intro k hk
        have hkK : k ∈ dyadicIoc K := (Finset.mem_inter.mp hk).1
        simp only [hkK, true_and]
      · intro k hk hnot
        have hnk : k ∉ dyadicIoc K := fun hK' => hnot (Finset.mem_inter.mpr ⟨hK', hk⟩)
        simp only [hnk, false_and, ↓reduceIte]
    rw [h1, h2]
  rw [hrew]
  calc ‖∑ k ∈ n.divisors, if k ∈ dyadicIoc K ∧ n / k ∈ dyadicIoc L then η k * lam (n / k) else 0‖
      ≤ ∑ k ∈ n.divisors, ‖if k ∈ dyadicIoc K ∧ n / k ∈ dyadicIoc L then η k * lam (n / k) else 0‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _k ∈ n.divisors, ((n.divisors.card : ℝ) ^ (2 * B₀)) := by
        apply Finset.sum_le_sum; intro k hk
        split_ifs
        · have hdvd : k ∣ n := (Nat.mem_divisors.mp hk).1
          have hk1 : 1 ≤ k := Nat.pos_of_dvd_of_pos hdvd (by omega)
          have hnk1 : 1 ≤ n / k := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hk1
          have hsub1 : k.divisors ⊆ n.divisors := Nat.divisors_subset_of_dvd hn0 hdvd
          have hsub2 : (n / k).divisors ⊆ n.divisors := Nat.divisors_subset_of_dvd hn0 (Nat.div_dvd_of_dvd hdvd)
          have h1 : ‖η k‖ ≤ (n.divisors.card : ℝ) ^ B₀ :=
            (hη k hk1).trans (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (Finset.card_le_card hsub1)) hB₀)
          have h2 : ‖lam (n / k)‖ ≤ (n.divisors.card : ℝ) ^ B₀ :=
            (hlam (n / k) hnk1).trans (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (Finset.card_le_card hsub2)) hB₀)
          rw [norm_mul]
          calc ‖η k‖ * ‖lam (n / k)‖
              ≤ (n.divisors.card : ℝ) ^ B₀ * (n.divisors.card : ℝ) ^ B₀ :=
                mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
            _ = (n.divisors.card : ℝ) ^ (2 * B₀) := by
                rw [← Real.rpow_add (by linarith : (0 : ℝ) < (n.divisors.card : ℝ)), two_mul]
        · rw [norm_zero]; positivity
    _ = (n.divisors.card : ℝ) * (n.divisors.card : ℝ) ^ (2 * B₀) := by simp
    _ = (n.divisors.card : ℝ) ^ (2 * B₀ + 1) := by
        rw [Real.rpow_add_one (by linarith : (n.divisors.card : ℝ) ≠ 0), mul_comm]

lemma convSeq_roughSupported {K L z : ℝ} {η lam : ℕ → ℂ}
    (hη : RoughSupported z η) (hlam : RoughSupported z lam) :
    RoughSupported z (convSeq K L η lam) := by
  intro n hne p hp hpn
  have hex : ∃ k ∈ dyadicIoc K, ∃ ℓ ∈ dyadicIoc L, k * ℓ = n ∧ η k ≠ 0 ∧ lam ℓ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    unfold convSeq TripleCRT.convolution
    apply Finset.sum_eq_zero; intro k hk
    apply Finset.sum_eq_zero; intro ℓ hℓ
    split_ifs with hmul
    · have h0 := hall k hk ℓ hℓ hmul
      by_cases h1 : η k = 0
      · simp [h1]
      · simp [h0 h1]
    · rfl
  obtain ⟨k, _, ℓ, _, rfl, hηk, hlamℓ⟩ := hex
  rcases hp.dvd_mul.mp hpn with hpk | hpℓ
  · exact hη k hηk p hp hpk
  · exact hlam ℓ hlamℓ p hp hpℓ

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 8192 in
lemma sqfreeDyadic_card_ge {E : ℝ} (hE : 1 ≤ E) :
    E / 200 ≤ ((sqfreeDyadic E).card : ℝ) := by
  by_cases hE200 : E < 200
  · have hfl1 : 1 ≤ ⌊E⌋₊ := Nat.le_floor (by norm_cast)
    obtain ⟨p, hp, hgt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul ⌊E⌋₊ (by omega)
    have hmem : p ∈ sqfreeDyadic E := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hgt, hle.trans ?_⟩, hp.squarefree⟩
      apply Nat.le_floor
      have := Nat.floor_le (by linarith : 0 ≤ E)
      push_cast; linarith
    have hcard1 : 1 ≤ (sqfreeDyadic E).card := Finset.card_pos.mpr ⟨p, hmem⟩
    have h1 : (1 : ℝ) ≤ ((sqfreeDyadic E).card : ℝ) := by exact_mod_cast hcard1
    linarith
  · push Not at hE200
    set a := ⌊E⌋₊
    set b := ⌊2 * E⌋₊
    set S := Nat.sqrt b
    have ha_le : (a : ℝ) ≤ E := Nat.floor_le (by linarith)
    have ha_gt : E - 1 < (a : ℝ) := by linarith [Nat.lt_floor_add_one E]
    have hb_le : (b : ℝ) ≤ 2 * E := Nat.floor_le (by linarith)
    have hb_gt : 2 * E - 1 < (b : ℝ) := by linarith [Nat.lt_floor_add_one (2 * E)]
    have hab : a ≤ b := Nat.floor_mono (by linarith)
    have hba_ge : E - 1 ≤ ((b - a : ℕ) : ℝ) := by rw [Nat.cast_sub hab]; linarith
    have hba_le : ((b - a : ℕ) : ℝ) ≤ E + 1 := by rw [Nat.cast_sub hab]; linarith
    have hS_sq : S * S ≤ b := Nat.sqrt_le b
    have hS_le : (S : ℝ) ≤ E / 10 := by
      have h1 : ((S : ℝ)) ^ 2 ≤ 2 * E := by
        have : ((S * S : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast hS_sq
        push_cast at this; nlinarith
      nlinarith
    have hcard_mul : ∀ m : ℕ, 1 ≤ m →
        (((Finset.Ioc a b).filter (fun n => m ∣ n)).card : ℝ) ≤
          ((b - a : ℕ) : ℝ) / (m : ℝ) + 1 := by
      intro m hm
      have hsub : (Finset.Ioc a b).filter (fun n => m ∣ n) ⊆
          (Finset.Ioc (a / m) (b / m)).image (fun j => m * j) := by
        intro n hn
        obtain ⟨hnI, hdvd⟩ := Finset.mem_filter.mp hn
        obtain ⟨hgt, hle⟩ := Finset.mem_Ioc.mp hnI
        refine Finset.mem_image.mpr ⟨n / m, Finset.mem_Ioc.mpr ⟨?_, Nat.div_le_div_right hle⟩,
          Nat.mul_div_cancel' hdvd⟩
        by_contra hle'
        push Not at hle'
        have : n ≤ a := calc
          n = m * (n / m) := (Nat.mul_div_cancel' hdvd).symm
          _ ≤ m * (a / m) := Nat.mul_le_mul_left m hle'
          _ ≤ a := Nat.mul_div_le a m
        omega
      have hc1 : ((Finset.Ioc a b).filter (fun n => m ∣ n)).card ≤ b / m - a / m := by
        calc _ ≤ ((Finset.Ioc (a / m) (b / m)).image (fun j => m * j)).card := Finset.card_le_card hsub
          _ ≤ (Finset.Ioc (a / m) (b / m)).card := Finset.card_image_le
          _ = b / m - a / m := Nat.card_Ioc _ _
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hdiv_le : (b / m : ℕ) * m ≤ b := Nat.div_mul_le_self b m
      have hdiv_gt : a < (a / m + 1) * m := by
        have := Nat.div_add_mod a m
        have := Nat.mod_lt a (by omega : 0 < m)
        nlinarith
      have hsub_le : a / m ≤ b / m := Nat.div_le_div_right hab
      have hreal : ((b / m - a / m : ℕ) : ℝ) ≤ ((b - a : ℕ) : ℝ) / (m : ℝ) + 1 := by
        rw [Nat.cast_sub hsub_le, Nat.cast_sub hab]
        have h1 : ((b / m : ℕ) : ℝ) * (m : ℝ) ≤ (b : ℝ) := by exact_mod_cast hdiv_le
        have h2 : (a : ℝ) < (((a / m : ℕ) : ℝ) + 1) * (m : ℝ) := by exact_mod_cast hdiv_gt
        have h3 : ((b / m : ℕ) : ℝ) - ((a / m : ℕ) : ℝ) - 1 ≤ ((b : ℝ) - (a : ℝ)) / (m : ℝ) := by
          rw [le_div_iff₀ hmpos]; nlinarith
        linarith
      exact (Nat.cast_le.mpr hc1).trans hreal
    have hnon_cov : (dyadicIoc E).filter (fun n => ¬ Squarefree n) ⊆
        (Finset.Icc 2 S).biUnion (fun k => (Finset.Ioc a b).filter (fun n => k * k ∣ n)) := by
      intro n hn
      obtain ⟨hnI, hnsf⟩ := Finset.mem_filter.mp hn
      have hn1 : 1 ≤ n := by
        have := (Finset.mem_Ioc.mp hnI).1
        have : 1 ≤ a := Nat.le_floor (by norm_cast)
        omega
      have hsq : ∃ k : ℕ, 2 ≤ k ∧ k * k ∣ n := by
        by_contra hall
        push Not at hall
        apply hnsf
        intro d hd
        by_contra hnu
        have hd2 : 2 ≤ d := by
          rcases Nat.eq_zero_or_pos d with rfl | hdpos
          · simp at hd; omega
          · by_contra hdlt
            have : d = 1 := by omega
            subst this; exact hnu isUnit_one
        exact hall d hd2 hd
      obtain ⟨k, hk2, hkdvd⟩ := hsq
      have hkle : k ≤ S := Nat.le_sqrt.mpr ((Nat.le_of_dvd (by omega) hkdvd).trans (Finset.mem_Ioc.mp hnI).2)
      exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk2, hkle⟩,
        Finset.mem_filter.mpr ⟨hnI, hkdvd⟩⟩
    have hnon_card : (((dyadicIoc E).filter (fun n => ¬ Squarefree n)).card : ℝ) ≤
        ((b - a : ℕ) : ℝ) * (25 / 36 : ℝ) + (S : ℝ) := by
      have h1 : (((dyadicIoc E).filter (fun n => ¬ Squarefree n)).card : ℝ) ≤
          ∑ k ∈ Finset.Icc 2 S, (((Finset.Ioc a b).filter (fun n => k * k ∣ n)).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hnon_cov).trans Finset.card_biUnion_le
      have h2 : (∑ k ∈ Finset.Icc 2 S, (((Finset.Ioc a b).filter (fun n => k * k ∣ n)).card : ℝ)) ≤
          ∑ k ∈ Finset.Icc 2 S, (((b - a : ℕ) : ℝ) / ((k * k : ℕ) : ℝ) + 1) := by
        apply Finset.sum_le_sum; intro k hk
        have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
        exact hcard_mul (k * k) (by nlinarith)
      have hsum_inv : (∑ k ∈ Finset.Icc 2 S, (1 : ℝ) / ((k * k : ℕ) : ℝ)) ≤ 25 / 36 := by
        have hS4 : 4 ≤ S := Nat.le_sqrt.mpr (by
          have : 400 ≤ b := Nat.le_floor (by norm_cast; linarith)
          omega)
        have hsplit : Finset.Icc 2 S = {2, 3} ∪ Finset.Icc 4 S := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          omega
        rw [hsplit, Finset.sum_union (by
          rw [Finset.disjoint_left]; intro k hk1 hk2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk1
          have := (Finset.mem_Icc.mp hk2).1; omega)]
        have h23 : (∑ k ∈ ({2, 3} : Finset ℕ), (1 : ℝ) / ((k * k : ℕ) : ℝ)) = 1 / 4 + 1 / 9 := by
          rw [Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)]; norm_num
        have h4S : (∑ k ∈ Finset.Icc 4 S, (1 : ℝ) / ((k * k : ℕ) : ℝ)) ≤ 1 / 3 := by
          have htele : ∀ n : ℕ, 3 ≤ n →
              (∑ k ∈ Finset.Icc 4 n, ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ))) =
                1 / 3 - 1 / (n : ℝ) := by
            intro n hn
            induction n, hn using Nat.le_induction with
            | base => norm_num
            | succ m hm ih =>
              have hIcc : Finset.Icc 4 (m + 1) = insert (m + 1) (Finset.Icc 4 m) := by
                ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              have hnotmem : m + 1 ∉ Finset.Icc 4 m := by simp
              rw [hIcc, Finset.sum_insert hnotmem, ih]
              simp only [Nat.add_sub_cancel]; ring
          have hstep : (∑ k ∈ Finset.Icc 4 S, (1 : ℝ) / ((k * k : ℕ) : ℝ)) ≤
              ∑ k ∈ Finset.Icc 4 S, ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) := by
            apply Finset.sum_le_sum; intro k hk
            have hk4 : 4 ≤ k := (Finset.mem_Icc.mp hk).1
            have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
            have hkm1_eq : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
            have hkm1 : (0 : ℝ) < (k : ℝ) - 1 := by
              have : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
              linarith
            rw [hkm1_eq]
            have hsub_id : (1 : ℝ) / ((k : ℝ) - 1) - 1 / (k : ℝ) = 1 / (((k : ℝ) - 1) * (k : ℝ)) := by
              field_simp; ring
            rw [hsub_id]
            push_cast
            exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
          have hS_nn : (0 : ℝ) ≤ 1 / (S : ℝ) := by positivity
          linarith [hstep, htele S (by omega)]
        rw [h23]; linarith
      calc (((dyadicIoc E).filter (fun n => ¬ Squarefree n)).card : ℝ)
          ≤ ∑ k ∈ Finset.Icc 2 S, (((b - a : ℕ) : ℝ) / ((k * k : ℕ) : ℝ) + 1) := h1.trans h2
        _ = ((b - a : ℕ) : ℝ) * (∑ k ∈ Finset.Icc 2 S, (1 : ℝ) / ((k * k : ℕ) : ℝ)) +
              ((Finset.Icc 2 S).card : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
            simp only [div_eq_mul_inv, one_mul, Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ ((b - a : ℕ) : ℝ) * (25 / 36 : ℝ) + (S : ℝ) := by
            have hcardS : ((Finset.Icc 2 S).card : ℝ) ≤ (S : ℝ) := by
              rw [Nat.card_Icc]; exact_mod_cast (by omega : S + 1 - 2 ≤ S)
            exact add_le_add (mul_le_mul_of_nonneg_left hsum_inv (Nat.cast_nonneg _)) hcardS
    have htot : (sqfreeDyadic E).card + ((dyadicIoc E).filter (fun n => ¬ Squarefree n)).card = b - a := by
      unfold sqfreeDyadic
      have hsum1 := Finset.sum_filter_add_sum_filter_not (dyadicIoc E) Squarefree (fun _ => (1 : ℕ))
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum1
      exact hsum1.trans (Nat.card_Ioc a b)
    have htotR : ((sqfreeDyadic E).card : ℝ) =
        ((b - a : ℕ) : ℝ) - (((dyadicIoc E).filter (fun n => ¬ Squarefree n)).card : ℝ) := by
      have : ((sqfreeDyadic E).card : ℝ) + (((dyadicIoc E).filter (fun n => ¬ Squarefree n)).card : ℝ) =
          ((b - a : ℕ) : ℝ) := by exact_mod_cast htot
      linarith
    linarith
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 8192 in
lemma card_residue_lifts {q e c : ℕ} (hq : 1 ≤ q) (he : 1 ≤ e) (hc : Nat.Coprime c q) :
    ((Finset.range (q * e)).filter (fun b => b % q = c % q ∧ Nat.Coprime b (q * e))).card =
      (q * e).totient / q.totient := by
  let : NeZero q := ⟨by omega⟩
  let : NeZero (q * e) := ⟨by positivity⟩
  set φ := ZMod.unitsMap (dvd_mul_right q e)
  have hsurj : Function.Surjective φ := ZMod.unitsMap_surjective (dvd_mul_right q e)
  have huc : IsUnit (c : ZMod q) := (ZMod.isUnit_iff_coprime c q).mpr hc
  obtain ⟨u_c, huc_eq⟩ := huc
  have hφ_val : ∀ u : (ZMod (q * e))ˣ, ((φ u : (ZMod q)ˣ) : ZMod q) =
      ZMod.castHom (dvd_mul_right q e) (ZMod q) (u : ZMod (q * e)) := fun _ => rfl
  have hbij_card : ((Finset.range (q * e)).filter (fun b => b % q = c % q ∧ Nat.Coprime b (q * e))).card =
      (Finset.univ.filter (fun u : (ZMod (q * e))ˣ => φ u = u_c)).card := by
    refine Finset.card_bij (fun b hb => ((ZMod.isUnit_iff_coprime b (q * e)).mpr (Finset.mem_filter.mp hb).2.2).unit) ?_ ?_ ?_
    · intro b hb
      obtain ⟨_, hmod, _⟩ := Finset.mem_filter.mp hb
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      ext
      rw [hφ_val, IsUnit.unit_spec, map_natCast, huc_eq]
      exact (ZMod.natCast_eq_natCast_iff' b c q).mpr hmod
    · intro b₁ hb₁ b₂ hb₂ heq
      have h1 : b₁ < q * e := Finset.mem_range.mp (Finset.mem_filter.mp hb₁).1
      have h2 : b₂ < q * e := Finset.mem_range.mp (Finset.mem_filter.mp hb₂).1
      have hval : (b₁ : ZMod (q * e)) = (b₂ : ZMod (q * e)) := by
        have := congrArg Units.val heq
        simpa only [IsUnit.unit_spec] using this
      have hmeq : b₁ % (q * e) = b₂ % (q * e) := (ZMod.natCast_eq_natCast_iff' b₁ b₂ (q * e)).mp hval
      rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmeq
    · intro u hu
      have hφu : φ u = u_c := (Finset.mem_filter.mp hu).2
      set b : ℕ := (u : ZMod (q * e)).val
      have hb_lt : b < q * e := ZMod.val_lt _
      have hb_cast : (b : ZMod (q * e)) = (u : ZMod (q * e)) := ZMod.natCast_zmod_val _
      have hb_cop : Nat.Coprime b (q * e) := (ZMod.isUnit_iff_coprime b (q * e)).mp (hb_cast ▸ u.isUnit)
      have hb_mod : b % q = c % q := by
        have hq_cast : (b : ZMod q) = (c : ZMod q) := by
          have h1 := congrArg Units.val hφu
          rw [hφ_val, huc_eq] at h1
          rw [← hb_cast, map_natCast] at h1
          exact h1
        exact (ZMod.natCast_eq_natCast_iff' b c q).mp hq_cast
      refine ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb_lt, hb_mod, hb_cop⟩, ?_⟩
      ext; simp only [IsUnit.unit_spec, hb_cast]
  rw [hbij_card]

  have hfib_eq : ∀ v : (ZMod q)ˣ,
      (Finset.univ.filter (fun u : (ZMod (q * e))ˣ => φ u = v)).card =
        (Finset.univ.filter (fun u : (ZMod (q * e))ˣ => φ u = 1)).card := by
    intro v
    obtain ⟨u₀, hu₀⟩ := hsurj v
    refine Finset.card_bij (fun u _ => u₀⁻¹ * u) ?_ ?_ ?_
    · intro u hu
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [map_mul, map_inv, hu₀, (Finset.mem_filter.mp hu).2, inv_mul_cancel]
    · intro u₁ _ u₂ _ h; exact mul_left_cancel h
    · intro u hu
      refine ⟨u₀ * u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      rw [map_mul, hu₀, (Finset.mem_filter.mp hu).2, mul_one]
  have hpart : Fintype.card (ZMod (q * e))ˣ =
      Fintype.card (ZMod q)ˣ * (Finset.univ.filter (fun u : (ZMod (q * e))ˣ => φ u = 1)).card := by
    have hsum := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (ZMod (q * e))ˣ))
      (t := (Finset.univ : Finset (ZMod q)ˣ)) (f := φ) (fun _ _ => Finset.mem_univ _)
    simp only [Finset.card_univ] at hsum
    rw [hsum]
    have hcongr : (∑ v : (ZMod q)ˣ, (Finset.univ.filter (fun u : (ZMod (q * e))ˣ => φ u = v)).card) =
        ∑ _v : (ZMod q)ˣ, (Finset.univ.filter (fun u : (ZMod (q * e))ˣ => φ u = 1)).card :=
      Finset.sum_congr rfl fun v _ => hfib_eq v
    rw [hcongr, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [ZMod.card_units_eq_totient, ZMod.card_units_eq_totient] at hpart
  rw [hfib_eq u_c, hpart, Nat.mul_div_cancel_left _ (Nat.totient_pos.mpr hq)]

private lemma isUnit_intCast_zmod {a : ℤ} {q : ℕ} (hqa : Nat.Coprime q a.natAbs) :
    IsUnit (a : ZMod q) := by
  have h1 : IsUnit ((a.natAbs : ℕ) : ZMod q) := (ZMod.isUnit_iff_coprime a.natAbs q).mpr hqa.symm
  rcases Int.natAbs_eq a with hpos | hneg
  · rw [hpos]; simpa using h1
  · rw [hneg]; simpa using h1.neg

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 8192 in
lemma apWeightC_eq_sum_lifts {a : ℤ} {q e m n : ℕ} (hq : 1 ≤ q) (he : 1 ≤ e)
    (hqa : Nat.Coprime q a.natAbs) (hne : Nat.Coprime n e) :
    apWeightC a q (m * n) =
      if Nat.Coprime m q then
        let c : ℕ := ((a * ((m : ZMod q)⁻¹ : ZMod q)).val)
        ∑ b ∈ (Finset.range (q * e)).filter (fun b => b % q = c % q ∧ Nat.Coprime b (q * e)),
          ((if ((q * e : ℕ) : ℤ) ∣ ((n : ℤ) - (b : ℤ)) then (1 : ℂ) else 0) -
            (if Nat.Coprime n (q * e) then ((1 / ((q * e).totient : ℝ) : ℝ) : ℂ) else 0))
      else 0 := by
  by_cases hmq : Nat.Coprime m q
  · simp only [eq_true hmq, ↓reduceIte]
    let : NeZero q := ⟨by omega⟩
    set c : ℕ := ((a * ((m : ZMod q)⁻¹ : ZMod q)).val)
    have hc_cast : (c : ZMod q) = (a : ZMod q) * (m : ZMod q)⁻¹ := ZMod.natCast_zmod_val _
    have hcop_a : IsUnit (a : ZMod q) := isUnit_intCast_zmod hqa
    have hcop_m : IsUnit (m : ZMod q) := (ZMod.isUnit_iff_coprime m q).mpr hmq
    have hc_cop : Nat.Coprime c q := by
      refine (ZMod.isUnit_iff_coprime c q).mp ?_
      rw [hc_cast]
      have hinv : IsUnit ((m : ZMod q)⁻¹) := by
        obtain ⟨u, hu⟩ := hcop_m
        refine ⟨u⁻¹, ?_⟩
        rw [← hu]; simp
      exact hcop_a.mul hinv
    set B := (Finset.range (q * e)).filter (fun b => b % q = c % q ∧ Nat.Coprime b (q * e))
    have hcardB : B.card = (q * e).totient / q.totient := card_residue_lifts hq he hc_cop
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcardB]
    have htot_dvd : q.totient ∣ (q * e).totient := Nat.totient_dvd_of_dvd (dvd_mul_right q e)
    have hphi_q_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
    have hphi_qe_pos : (0 : ℝ) < ((q * e).totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos hq he)
    have hterm2 : (((q * e).totient / q.totient : ℕ) : ℂ) *
          (if Nat.Coprime n (q * e) then ((1 / ((q * e).totient : ℝ) : ℝ) : ℂ) else 0) =
        (if Nat.Coprime (m * n) q then ((1 / (q.totient : ℝ) : ℝ) : ℂ) else 0) := by
      have hcop_iff : Nat.Coprime n (q * e) ↔ Nat.Coprime (m * n) q := by
        rw [Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_left]
        exact ⟨fun ⟨h1, _⟩ => ⟨hmq, h1⟩, fun ⟨_, h1⟩ => ⟨h1, hne⟩⟩
      simp only [hcop_iff]
      by_cases hmnq : Nat.Coprime (m * n) q
      · simp only [eq_true hmnq, ↓reduceIte]
        have hmul : q.totient * ((q * e).totient / q.totient) = (q * e).totient := Nat.mul_div_cancel' htot_dvd
        have hR : (((q * e).totient / q.totient : ℕ) : ℝ) * (1 / ((q * e).totient : ℝ)) = 1 / (q.totient : ℝ) := by
          have hmulR : (q.totient : ℝ) * (((q * e).totient / q.totient : ℕ) : ℝ) = ((q * e).totient : ℝ) := by
            exact_mod_cast hmul
          field_simp [hphi_q_pos.ne', hphi_qe_pos.ne']; linarith
        exact_mod_cast hR
      · simp only [eq_false hmnq, ↓reduceIte, mul_zero]
    have hterm1 : (∑ b ∈ B, if ((q * e : ℕ) : ℤ) ∣ ((n : ℤ) - (b : ℤ)) then (1 : ℂ) else 0) =
        if (q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a) then (1 : ℂ) else 0 := by
      have hdvd_iff : (q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a) ↔ n % q = c % q := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [sub_eq_zero]
        constructor
        · intro h
          have hn_eq : (n : ZMod q) = (c : ZMod q) := by
            rw [hc_cast, ← h, mul_comm (m : ZMod q) (n : ZMod q), mul_assoc,
              ZMod.mul_inv_of_unit _ hcop_m, mul_one]
          exact (ZMod.natCast_eq_natCast_iff' n c q).mp hn_eq
        · intro hmod
          have hn_eq : (n : ZMod q) = (c : ZMod q) := (ZMod.natCast_eq_natCast_iff' n c q).mpr hmod
          rw [hn_eq, hc_cast, ← mul_assoc, mul_comm (m : ZMod q) (a : ZMod q), mul_assoc,
            ZMod.mul_inv_of_unit _ hcop_m, mul_one]
      simp only [hdvd_iff]
      by_cases hmod : n % q = c % q
      · simp only [hmod, ↓reduceIte]
        have hnq : Nat.Coprime n q := by
          rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hmod]
          have hrec := Nat.gcd_rec q c; rw [Nat.gcd_comm q c] at hrec
          have := hc_cop.gcd_eq_one; omega
        have hnqe : Nat.Coprime n (q * e) := hnq.mul_right hne
        have hb0_mem : n % (q * e) ∈ B := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt n (Nat.mul_pos hq he)), ?_, ?_⟩
          · rw [Nat.mod_mod_of_dvd n (dvd_mul_right q e)]; exact hmod
          · rw [Nat.coprime_iff_gcd_eq_one]
            have hrec := Nat.gcd_rec (q * e) n; rw [Nat.gcd_comm (q * e) n] at hrec
            have := hnqe.gcd_eq_one; omega
        rw [Finset.sum_eq_single (n % (q * e))]
        · have hd : ((q * e : ℕ) : ℤ) ∣ ((n : ℤ) - ((n % (q * e) : ℕ) : ℤ)) := by
            rw [← Int.modEq_iff_dvd, Int.ModEq]
            have hlt := Nat.mod_lt n (Nat.mul_pos hq he)
            rw [Int.natCast_emod, Int.emod_eq_of_lt (by omega) (by exact_mod_cast hlt)]
          simp only [hd, ↓reduceIte]
        · intro b hb hne_b
          have hnd : ¬ (((q * e : ℕ) : ℤ) ∣ ((n : ℤ) - (b : ℤ))) := fun hd => by
            apply hne_b
            have hb_lt := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
            rw [← Int.modEq_iff_dvd, Int.ModEq] at hd
            have hb_mod : (b : ℤ) % ((q * e : ℕ) : ℤ) = (b : ℤ) :=
              Int.emod_eq_of_lt (by omega) (by exact_mod_cast hb_lt)
            have h1 : ((n % (q * e) : ℕ) : ℤ) = (b : ℤ) := by rw [Int.natCast_emod, ← hb_mod, ← hd]
            exact (Int.ofNat.inj h1).symm
          simp only [hnd, ↓reduceIte]
        · intro hnot; exact False.elim (hnot hb0_mem)
      · simp only [hmod, ↓reduceIte]
        apply Finset.sum_eq_zero; intro b hb
        have hnd : ¬ (((q * e : ℕ) : ℤ) ∣ ((n : ℤ) - (b : ℤ))) := fun hd => by
          apply hmod
          have hqd : (q : ℤ) ∣ ((n : ℤ) - (b : ℤ)) := (show (q : ℤ) ∣ ((q * e : ℕ) : ℤ) by
            exact_mod_cast dvd_mul_right q e).trans hd
          have hmeq : n % q = b % q := (ZMod.natCast_eq_natCast_iff' n b q).mp (by
            have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hqd
            push_cast at this; exact sub_eq_zero.mp this)
          exact hmeq.trans (Finset.mem_filter.mp hb).2.1
        simp only [hnd, ↓reduceIte]
    rw [hterm1, hterm2]
    unfold apWeightC apWeightR
    split_ifs <;> push_cast <;> ring
  · simp only [eq_false hmq, ↓reduceIte]
    unfold apWeightC apWeightR
    have hnot_cop : ¬ Nat.Coprime (m * n) q := fun h => hmq (Nat.coprime_mul_iff_left.mp h).1
    have hnot_dvd : ¬ ((q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a)) := fun hd => by
      apply hmq
      refine Nat.coprime_of_dvd fun p hp hpm hpq => ?_
      have hpa : (p : ℤ) ∣ a := by
        have h1 : (p : ℤ) ∣ (((m * n : ℕ) : ℤ) - a) := (by exact_mod_cast hpq : (p : ℤ) ∣ (q : ℤ)).trans hd
        have h2 : (p : ℤ) ∣ ((m * n : ℕ) : ℤ) := by exact_mod_cast hpm.trans (dvd_mul_right m n)
        have h3 := dvd_sub h2 h1
        simpa using h3
      have hpaN : p ∣ a.natAbs := Int.natCast_dvd.mp hpa
      have := Nat.dvd_gcd hpq hpaN
      rw [hqa.gcd_eq_one] at this
      exact hp.not_dvd_one this
    simp only [eq_false hnot_cop, hnot_dvd, ↓reduceIte, sub_self, Complex.ofReal_zero]

def tripleSMT (a : ℤ) (Q E M K L : ℝ) (α : ℕ → ℂ) : ℂ :=
  ((M : ℝ) : ℂ) * bumpHat 0 *
    ∑ e ∈ sqfreeDyadic E,
      ∑ q ∈ (Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs),
        ((bumpFun ((q : ℝ) / Q) / ((q : ℝ) * ((q * e).totient : ℝ)) : ℝ) : ℂ) *
          (((‖∑ n ∈ (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n => Nat.Coprime n (q * e)), α n‖ ^ 2 : ℝ) : ℂ))

def tripleS1 (a : ℤ) (Q E M K L : ℝ) (α : ℕ → ℂ) : ℂ :=
  ∑ e ∈ sqfreeDyadic E,
    ∑ q ∈ (Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs),
      ((bumpFun ((q : ℝ) / Q) / ((q.totient : ℝ) * ((q * e).totient : ℝ)) : ℝ) : ℂ) *
        (((‖∑ n ∈ (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n => Nat.Coprime n (q * e)), α n‖ ^ 2 : ℝ) : ℂ)) *
        (∑ m ∈ (Finset.Icc 1 ⌊4 * M⌋₊).filter (fun m => Nat.Coprime m q), bumpC ((m : ℝ) / M))

def tripleS2 (a : ℤ) (Q E M K L : ℝ) (α : ℕ → ℂ) : ℂ :=
  ∑ e ∈ sqfreeDyadic E,
    ∑ q ∈ (Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs),
      ((bumpFun ((q : ℝ) / Q) / ((q * e).totient : ℝ) : ℝ) : ℂ) *
        (∑ n₂ ∈ (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n₂ => Nat.Coprime n₂ (q * e)), star (α n₂)) *
        (∑ n₁ ∈ (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n₁ => Nat.Coprime n₁ (q * e)),
          α n₁ * ∑ m ∈ (Finset.Icc 1 ⌊4 * M⌋₊).filter (fun m => (q : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a)),
            bumpC ((m : ℝ) / M))

def tripleS3 (a : ℤ) (Q E M K L : ℝ) (α : ℕ → ℂ) : ℂ :=
  ∑ e ∈ sqfreeDyadic E,
    ∑ q ∈ (Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs),
      (bumpFun ((q : ℝ) / Q) : ℂ) *
        ∑ n₁ ∈ (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n₁ => Nat.Coprime n₁ (q * e)),
          ∑ n₂ ∈ (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n₂ =>
              Nat.Coprime n₂ (q * e) ∧ ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ))),
            α n₁ * star (α n₂) *
              ∑ m ∈ (Finset.Icc 1 ⌊4 * M⌋₊).filter (fun m => (q : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a)),
                bumpC ((m : ℝ) / M)

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 8192 in
lemma smoothed_dispersion_eq_re (a : ℤ) (Q E M K L : ℝ) (α : ℕ → ℂ) :
    (∑ e ∈ sqfreeDyadic E,
      ∑ q ∈ (Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs),
        bumpFun ((q : ℝ) / Q) *
          ∑ m ∈ (Finset.Icc 1 ⌊4 * M⌋₊).filter (fun m => Nat.Coprime m q),
            bumpFun ((m : ℝ) / M) *
              let c : ℕ := ((a * ((m : ZMod q)⁻¹ : ZMod q)).val)
              ∑ b ∈ (Finset.range (q * e)).filter (fun b => b % q = c % q ∧ Nat.Coprime b (q * e)),
                ‖∑ n ∈ (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n => Nat.Coprime n e),
                    α n * ((if ((q * e : ℕ) : ℤ) ∣ ((n : ℤ) - (b : ℤ)) then (1 : ℂ) else 0) -
                      (if Nat.Coprime n (q * e) then ((1 / ((q * e).totient : ℝ) : ℝ) : ℂ) else 0))‖ ^ 2) =
      (tripleS1 a Q E M K L α - 2 * tripleS2 a Q E M K L α + tripleS3 a Q E M K L α).re := by

  set I := Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊
  have hre : (tripleS1 a Q E M K L α - 2 * tripleS2 a Q E M K L α + tripleS3 a Q E M K L α).re =
      (tripleS1 a Q E M K L α).re - 2 * (tripleS2 a Q E M K L α).re + (tripleS3 a Q E M K L α).re := by
    simp
  rw [hre]
  unfold tripleS1 tripleS2 tripleS3
  simp only [Complex.re_sum]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro e he
  have he1 : 1 ≤ e := by
    have hgt := (Finset.mem_Ioc.mp (Finset.mem_filter.mp he).1).1; omega
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro q hq
  have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
  have hqa : Nat.Coprime q a.natAbs := (Finset.mem_filter.mp hq).2
  let : NeZero q := ⟨by omega⟩
  set Iq := I.filter (fun n => Nat.Coprime n (q * e))
  set Y : ℂ := ((1 / ((q * e).totient : ℝ) : ℝ) : ℂ) * ∑ n ∈ Iq, α n
  have hinner_eq :
      (∑ m ∈ (Finset.Icc 1 ⌊4 * M⌋₊).filter (fun m => Nat.Coprime m q),
          bumpFun ((m : ℝ) / M) *
            let c : ℕ := ((a * ((m : ZMod q)⁻¹ : ZMod q)).val)
            ∑ b ∈ (Finset.range (q * e)).filter (fun b => b % q = c % q ∧ Nat.Coprime b (q * e)),
              ‖∑ n ∈ I.filter (fun n => Nat.Coprime n e),
                  α n * ((if ((q * e : ℕ) : ℤ) ∣ ((n : ℤ) - (b : ℤ)) then (1 : ℂ) else 0) -
                    (if Nat.Coprime n (q * e) then ((1 / ((q * e).totient : ℝ) : ℝ) : ℂ) else 0))‖ ^ 2) =
      ((1 / ((q.totient : ℝ) * ((q * e).totient : ℝ))) * ‖∑ n ∈ Iq, α n‖ ^ 2 *
          (∑ m ∈ (Finset.Icc 1 ⌊4 * M⌋₊).filter (fun m => Nat.Coprime m q), bumpC ((m : ℝ) / M))).re -
      2 * (((1 / ((q * e).totient : ℝ) : ℝ) : ℂ) * (∑ n₂ ∈ Iq, star (α n₂)) *
          (∑ n₁ ∈ Iq, α n₁ * ∑ m ∈ (Finset.Icc 1 ⌊4 * M⌋₊).filter (fun m => (q : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a)),
            bumpC ((m : ℝ) / M))).re +
      (∑ n₁ ∈ Iq, ∑ n₂ ∈ I.filter (fun n₂ => Nat.Coprime n₂ (q * e) ∧ ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ))),
          α n₁ * star (α n₂) *
            ∑ m ∈ (Finset.Icc 1 ⌊4 * M⌋₊).filter (fun m => (q : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a)),
              bumpC ((m : ℝ) / M)).re := by
    have hsplit_m : ∀ m ∈ (Finset.Icc 1 ⌊4 * M⌋₊).filter (fun m => Nat.Coprime m q),
        let c : ℕ := ((a * ((m : ZMod q)⁻¹ : ZMod q)).val)
        (∑ b ∈ (Finset.range (q * e)).filter (fun b => b % q = c % q ∧ Nat.Coprime b (q * e)),
          ‖∑ n ∈ I.filter (fun n => Nat.Coprime n e),
              α n * ((if ((q * e : ℕ) : ℤ) ∣ ((n : ℤ) - (b : ℤ)) then (1 : ℂ) else 0) -
                (if Nat.Coprime n (q * e) then ((1 / ((q * e).totient : ℝ) : ℝ) : ℂ) else 0))‖ ^ 2) =
        (1 / ((q.totient : ℝ) * ((q * e).totient : ℝ))) * ‖∑ n ∈ Iq, α n‖ ^ 2 -
        2 * (((1 / ((q * e).totient : ℝ) : ℝ) : ℂ) * (∑ n₂ ∈ Iq, star (α n₂)) *
            ∑ n₁ ∈ Iq.filter (fun n₁ : ℕ => (q : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a)), α n₁).re +
        (∑ n₁ ∈ Iq.filter (fun n₁ : ℕ => (q : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a)),
          ∑ n₂ ∈ Iq.filter (fun n₂ : ℕ => ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ))),
            α n₁ * star (α n₂)).re := by
      intro m hm
      have hmq : Nat.Coprime m q := (Finset.mem_filter.mp hm).2
      set c : ℕ := ((a * ((m : ZMod q)⁻¹ : ZMod q)).val)
      set Bm := (Finset.range (q * e)).filter (fun b => b % q = c % q ∧ Nat.Coprime b (q * e))
      have hcop_m : IsUnit (m : ZMod q) := (ZMod.isUnit_iff_coprime m q).mpr hmq
      have hc_cast : (c : ZMod q) = (a : ZMod q) * (m : ZMod q)⁻¹ := ZMod.natCast_zmod_val _
      have hc_cop : Nat.Coprime c q := by
        have hcop_a : IsUnit (a : ZMod q) := isUnit_intCast_zmod hqa
        refine (ZMod.isUnit_iff_coprime c q).mp ?_
        rw [hc_cast]; obtain ⟨u, hu⟩ := hcop_m; exact hcop_a.mul ⟨u⁻¹, by rw [← hu]; simp⟩
      have hcardBm : Bm.card = (q * e).totient / q.totient := card_residue_lifts hq1 he1 hc_cop
      have hdvd_iff : ∀ n : ℕ, (q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a) ↔ n % q = c % q := by
        intro n
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [sub_eq_zero]
        constructor
        · intro h
          have hn_eq : (n : ZMod q) = (c : ZMod q) := by
            rw [hc_cast, ← h, mul_comm (m : ZMod q) (n : ZMod q), mul_assoc, ZMod.mul_inv_of_unit _ hcop_m, mul_one]
          exact (ZMod.natCast_eq_natCast_iff' n c q).mp hn_eq
        · intro hmod
          have hn_eq : (n : ZMod q) = (c : ZMod q) := (ZMod.natCast_eq_natCast_iff' n c q).mpr hmod
          rw [hn_eq, hc_cast, ← mul_assoc, mul_comm (m : ZMod q) (a : ZMod q), mul_assoc,
            ZMod.mul_inv_of_unit _ hcop_m, mul_one]
      let X (b : ℕ) : ℂ := ∑ n ∈ Iq.filter (fun n : ℕ => ((q * e : ℕ) : ℤ) ∣ ((n : ℤ) - (b : ℤ))), α n
      have hdiff_eq : ∀ b ∈ Bm,
          (∑ n ∈ I.filter (fun n => Nat.Coprime n e),
              α n * ((if ((q * e : ℕ) : ℤ) ∣ ((n : ℤ) - (b : ℤ)) then (1 : ℂ) else 0) -
                (if Nat.Coprime n (q * e) then ((1 / ((q * e).totient : ℝ) : ℝ) : ℂ) else 0))) =
          X b - Y := by
        intro b hb
        have hb_cop : Nat.Coprime b (q * e) := (Finset.mem_filter.mp hb).2.2
        have hsp : ∀ n ∈ I.filter (fun n => Nat.Coprime n e),
            α n * ((if ((q * e : ℕ) : ℤ) ∣ ((n : ℤ) - (b : ℤ)) then (1 : ℂ) else 0) -
              (if Nat.Coprime n (q * e) then ((1 / ((q * e).totient : ℝ) : ℝ) : ℂ) else 0)) =
            (if ((q * e : ℕ) : ℤ) ∣ ((n : ℤ) - (b : ℤ)) then α n else 0) -
              ((1 / ((q * e).totient : ℝ) : ℝ) : ℂ) * (if Nat.Coprime n (q * e) then α n else 0) := by
          intro n _; split_ifs <;> ring
        rw [Finset.sum_congr rfl hsp, Finset.sum_sub_distrib, ← Finset.mul_sum]
        congr 1
        · dsimp [X]
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext n; simp only [Iq, Finset.mem_filter]
          constructor
          · rintro ⟨⟨hnI, _⟩, hdvd⟩
            have hncop : Nat.Coprime n (q * e) := by
              have hmeq : n % (q * e) = b % (q * e) := (ZMod.natCast_eq_natCast_iff' n b (q * e)).mp (by
                have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
                push_cast at this; exact sub_eq_zero.mp this)
              rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hmeq]
              have hrec := Nat.gcd_rec (q * e) b; rw [Nat.gcd_comm (q * e) b] at hrec
              have := hb_cop.gcd_eq_one; omega
            exact ⟨⟨hnI, hncop⟩, hdvd⟩
          · rintro ⟨⟨hnI, hncop⟩, hdvd⟩
            exact ⟨⟨hnI, hncop.coprime_mul_left_right⟩, hdvd⟩
        · dsimp [Y]; congr 1
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext n; simp only [Iq, Finset.mem_filter]
          exact ⟨fun ⟨⟨hnI, _⟩, h⟩ => ⟨hnI, h⟩, fun ⟨hnI, h⟩ => ⟨⟨hnI, h.coprime_mul_left_right⟩, h⟩⟩
      have hexp : ∀ b ∈ Bm, ‖X b - Y‖ ^ 2 = ‖Y‖ ^ 2 - 2 * (star Y * X b).re + (X b * star (X b)).re := by
        intro b _
        have h1 := Complex.normSq_sub (X b) Y
        have h2 : (X b * starRingEnd ℂ Y).re = (star Y * X b).re := by rw [Complex.star_def, mul_comm]
        have h3 : (X b * star (X b)).re = ‖X b‖ ^ 2 := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
        rw [← Complex.normSq_eq_norm_sq (X b - Y), ← Complex.normSq_eq_norm_sq Y, h3,
          ← Complex.normSq_eq_norm_sq (X b)]
        linarith [h1, h2]
      have hmaps_n : ∀ n ∈ Iq.filter (fun n : ℕ => (q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a)), n % (q * e) ∈ Bm := by
        intro n hn
        obtain ⟨hnIq, hqdvd⟩ := Finset.mem_filter.mp hn
        have hncop := (Finset.mem_filter.mp hnIq).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt n (Nat.mul_pos hq1 he1)), ?_, ?_⟩
        · rw [Nat.mod_mod_of_dvd n (dvd_mul_right q e)]; exact (hdvd_iff n).mp hqdvd
        · rw [Nat.coprime_iff_gcd_eq_one]
          have hrec := Nat.gcd_rec (q * e) n; rw [Nat.gcd_comm (q * e) n] at hrec
          have := hncop.gcd_eq_one; omega
      have hX_fib : ∀ b ∈ Bm, X b =
          ∑ n ∈ (Iq.filter (fun n : ℕ => (q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a))).filter (fun n => n % (q * e) = b), α n := by
        intro b hb
        have hb_lt := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
        have hbq := (Finset.mem_filter.mp hb).2.1
        dsimp [X]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext n; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hnIq, hdvd⟩
          have hmod : n % (q * e) = b := by
            rw [← Int.modEq_iff_dvd, Int.ModEq] at hdvd
            have hb_mod : (b : ℤ) % ((q * e : ℕ) : ℤ) = (b : ℤ) :=
              Int.emod_eq_of_lt (by omega) (by exact_mod_cast hb_lt)
            have h1 : ((n % (q * e) : ℕ) : ℤ) = (b : ℤ) := by
              rw [Int.natCast_emod, ← hb_mod]; push_cast at hdvd ⊢; exact hdvd.symm
            exact Int.ofNat.inj h1
          have hqmod : n % q = c % q := by rw [← Nat.mod_mod_of_dvd n (dvd_mul_right q e), hmod, hbq]
          exact ⟨⟨hnIq, (hdvd_iff n).mpr hqmod⟩, hmod⟩
        · rintro ⟨⟨hnIq, _⟩, hmod⟩
          refine ⟨hnIq, ?_⟩
          rw [← Int.modEq_iff_dvd, Int.ModEq]
          have hb_mod : (b : ℤ) % ((q * e : ℕ) : ℤ) = (b : ℤ) :=
            Int.emod_eq_of_lt (by omega) (by exact_mod_cast hb_lt)
          have h1 : (b : ℤ) % ((q * e : ℕ) : ℤ) = (n : ℤ) % ((q * e : ℕ) : ℤ) := by
            rw [hb_mod, ← hmod, Int.natCast_emod]
          push_cast at h1 ⊢; exact h1
      have hsumX : (∑ b ∈ Bm, X b) = ∑ n ∈ Iq.filter (fun n : ℕ => (q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a)), α n := by
        rw [Finset.sum_congr rfl hX_fib]
        exact Finset.sum_fiberwise_of_maps_to hmaps_n α
      have hsumX2 : (∑ b ∈ Bm, X b * star (X b)) =
          ∑ n₁ ∈ Iq.filter (fun n₁ : ℕ => (q : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a)),
            ∑ n₂ ∈ Iq.filter (fun n₂ : ℕ => ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ))), α n₁ * star (α n₂) := by
        have hstep0 : (∑ b ∈ Bm, X b * star (X b)) =
            ∑ b ∈ Bm, (∑ n₁ ∈ (Iq.filter (fun n : ℕ => (q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a))).filter (fun n => n % (q * e) = b), α n₁) *
              star (∑ n₂ ∈ (Iq.filter (fun n : ℕ => (q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a))).filter (fun n => n % (q * e) = b), α n₂) :=
          Finset.sum_congr rfl fun b hb => by rw [hX_fib b hb]
        rw [hstep0]
        have hstep1 : ∀ b ∈ Bm,
            (∑ n₁ ∈ (Iq.filter (fun n : ℕ => (q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a))).filter (fun n => n % (q * e) = b), α n₁) *
            star (∑ n₂ ∈ (Iq.filter (fun n : ℕ => (q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a))).filter (fun n => n % (q * e) = b), α n₂) =
            ∑ n₁ ∈ (Iq.filter (fun n : ℕ => (q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a))).filter (fun n => n % (q * e) = b),
              ∑ n₂ ∈ Iq.filter (fun n₂ : ℕ => ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ))), α n₁ * star (α n₂) := by
          intro b hb
          rw [star_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro n₁ hn₁
          rw [Finset.mul_sum]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          have hn1b : n₁ % (q * e) = b := (Finset.mem_filter.mp hn₁).2
          have hbq := (Finset.mem_filter.mp hb).2.1
          ext n₂; simp only [Finset.mem_filter]
          constructor
          · rintro ⟨⟨hn2Iq, _⟩, hn2b⟩
            refine ⟨hn2Iq, ?_⟩
            rw [← Int.modEq_iff_dvd, Int.ModEq, ← Int.natCast_emod, ← Int.natCast_emod, hn1b, hn2b]
          · rintro ⟨hn2Iq, hdvd⟩
            have hn2b : n₂ % (q * e) = b := by
              rw [← Int.modEq_iff_dvd, Int.ModEq, ← Int.natCast_emod, ← Int.natCast_emod] at hdvd
              have : n₂ % (q * e) = n₁ % (q * e) := Int.ofNat.inj hdvd
              omega
            have hqmod : n₂ % q = c % q := by rw [← Nat.mod_mod_of_dvd n₂ (dvd_mul_right q e), hn2b, hbq]
            exact ⟨⟨hn2Iq, (hdvd_iff n₂).mpr hqmod⟩, hn2b⟩
        rw [Finset.sum_congr rfl hstep1]
        exact Finset.sum_fiberwise_of_maps_to hmaps_n _
      change (∑ b ∈ Bm, ‖∑ n ∈ I.filter (fun n => Nat.Coprime n e),
              α n * ((if ((q * e : ℕ) : ℤ) ∣ ((n : ℤ) - (b : ℤ)) then (1 : ℂ) else 0) -
                (if Nat.Coprime n (q * e) then ((1 / ((q * e).totient : ℝ) : ℝ) : ℂ) else 0))‖ ^ 2) = _
      have hbm_rew : (∑ b ∈ Bm, ‖∑ n ∈ I.filter (fun n => Nat.Coprime n e),
              α n * ((if ((q * e : ℕ) : ℤ) ∣ ((n : ℤ) - (b : ℤ)) then (1 : ℂ) else 0) -
                (if Nat.Coprime n (q * e) then ((1 / ((q * e).totient : ℝ) : ℝ) : ℂ) else 0))‖ ^ 2) =
          ∑ b ∈ Bm, (‖Y‖ ^ 2 - 2 * (star Y * X b).re + (X b * star (X b)).re) :=
        Finset.sum_congr rfl fun b hb => by rw [hdiff_eq b hb, hexp b hb]
      rw [hbm_rew]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcardBm,
          ← Finset.mul_sum, ← Complex.re_sum, ← Finset.mul_sum, hsumX, ← Complex.re_sum, hsumX2]
      have htermY : (((q * e).totient / q.totient : ℕ) : ℝ) * ‖Y‖ ^ 2 =
          (1 / ((q.totient : ℝ) * ((q * e).totient : ℝ))) * ‖∑ n ∈ Iq, α n‖ ^ 2 := by
        have hphi_q : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
        have hphi_qe : (0 : ℝ) < ((q * e).totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos hq1 he1)
        have hmul : (q.totient : ℝ) * (((q * e).totient / q.totient : ℕ) : ℝ) = ((q * e).totient : ℝ) := by
          exact_mod_cast Nat.mul_div_cancel' (Nat.totient_dvd_of_dvd (dvd_mul_right q e))
        dsimp [Y]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow]
        field_simp [hphi_q.ne', hphi_qe.ne']
        nlinarith
      have hstarY : star Y = ((1 / ((q * e).totient : ℝ) : ℝ) : ℂ) * ∑ n₂ ∈ Iq, star (α n₂) := by
        dsimp only [Y]; rw [Complex.star_def, map_mul, Complex.conj_ofReal, map_sum]
      rw [htermY, hstarY]

    rw [Finset.sum_congr rfl (fun m hm => by rw [hsplit_m m hm])]
    simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hM1 : (∑ m ∈ (Finset.Icc 1 ⌊4 * M⌋₊).filter (fun m => Nat.Coprime m q),
          bumpFun ((m : ℝ) / M) * ((1 / ((q.totient : ℝ) * ((q * e).totient : ℝ))) * ‖∑ n ∈ Iq, α n‖ ^ 2)) =
        ((1 / ((q.totient : ℝ) * ((q * e).totient : ℝ))) * ‖∑ n ∈ Iq, α n‖ ^ 2 *
          ∑ m ∈ (Finset.Icc 1 ⌊4 * M⌋₊).filter (fun m => Nat.Coprime m q), bumpC ((m : ℝ) / M)).re := by
      rw [← Finset.sum_mul, mul_comm]
      have hcast : ∀ z : ℝ, ((z : ℂ) * (∑ m ∈ (Finset.Icc 1 ⌊4 * M⌋₊).filter (fun m => Nat.Coprime m q), bumpC ((m : ℝ) / M))).re =
          z * ∑ m ∈ (Finset.Icc 1 ⌊4 * M⌋₊).filter (fun m => Nat.Coprime m q), bumpFun ((m : ℝ) / M) := by
        intro z
        have h1 : (z : ℂ) * (∑ m ∈ (Finset.Icc 1 ⌊4 * M⌋₊).filter (fun m => Nat.Coprime m q), bumpC ((m : ℝ) / M)) =
            ((z * ∑ m ∈ (Finset.Icc 1 ⌊4 * M⌋₊).filter (fun m => Nat.Coprime m q), bumpFun ((m : ℝ) / M) : ℝ) : ℂ) := by
          simp [bumpC, Complex.ofReal_sum]
        rw [h1, Complex.ofReal_re]
      have h2 := hcast ((1 / ((q.totient : ℝ) * ((q * e).totient : ℝ))) * ‖∑ n ∈ Iq, α n‖ ^ 2)
      rw [← h2]; congr 1; push_cast; rfl
    have hM2 : (∑ m ∈ (Finset.Icc 1 ⌊4 * M⌋₊).filter (fun m => Nat.Coprime m q),
          bumpFun ((m : ℝ) / M) *
            (2 * (((1 / ((q * e).totient : ℝ) : ℝ) : ℂ) * (∑ n₂ ∈ Iq, star (α n₂)) *
              ∑ n₁ ∈ Iq.filter (fun n₁ : ℕ => (q : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a)), α n₁).re)) =
        2 * (((1 / ((q * e).totient : ℝ) : ℝ) : ℂ) * (∑ n₂ ∈ Iq, star (α n₂)) *
            ∑ n₁ ∈ Iq, α n₁ * ∑ m ∈ (Finset.Icc 1 ⌊4 * M⌋₊).filter (fun m => (q : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a)),
              bumpC ((m : ℝ) / M)).re := by
      have hswap : (∑ m ∈ (Finset.Icc 1 ⌊4 * M⌋₊).filter (fun m => Nat.Coprime m q),
            bumpC ((m : ℝ) / M) * ∑ n₁ ∈ Iq.filter (fun n₁ : ℕ => (q : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a)), α n₁) =
          ∑ n₁ ∈ Iq, α n₁ * ∑ m ∈ (Finset.Icc 1 ⌊4 * M⌋₊).filter (fun m => (q : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a)),
            bumpC ((m : ℝ) / M) := by
        have h1 : ∀ m ∈ Finset.Icc 1 ⌊4 * M⌋₊, ∀ n₁ ∈ Iq,
            (q : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) → Nat.Coprime m q := by
          intro m _ n₁ _ hd
          refine Nat.coprime_of_dvd fun p hp hpm hpq => ?_
          have hpa : (p : ℤ) ∣ a := by
            have h1 := (by exact_mod_cast hpq : (p : ℤ) ∣ (q : ℤ)).trans hd
            have h2 : (p : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) := by exact_mod_cast hpm.trans (dvd_mul_right m n₁)
            simpa using dvd_sub h2 h1
          have := Nat.dvd_gcd hpq (Int.natCast_dvd.mp hpa)
          rw [hqa.gcd_eq_one] at this; exact hp.not_dvd_one this
        calc _ = ∑ m ∈ (Finset.Icc 1 ⌊4 * M⌋₊).filter (fun m => Nat.Coprime m q),
                ∑ n₁ ∈ Iq, if (q : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) then bumpC ((m : ℝ) / M) * α n₁ else 0 := by
              apply Finset.sum_congr rfl; intro m _; rw [Finset.sum_filter, Finset.mul_sum]
              apply Finset.sum_congr rfl; intro n₁ _; split_ifs <;> simp
          _ = ∑ n₁ ∈ Iq, ∑ m ∈ (Finset.Icc 1 ⌊4 * M⌋₊).filter (fun m => Nat.Coprime m q),
                if (q : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) then α n₁ * bumpC ((m : ℝ) / M) else 0 := by
              rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro n₁ _
              apply Finset.sum_congr rfl; intro m _; split_ifs <;> ring
          _ = ∑ n₁ ∈ Iq, α n₁ * ∑ m ∈ ((Finset.Icc 1 ⌊4 * M⌋₊).filter (fun m => Nat.Coprime m q)).filter
                (fun m => (q : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a)), bumpC ((m : ℝ) / M) := by
              apply Finset.sum_congr rfl; intro n₁ _; rw [← Finset.sum_filter, ← Finset.mul_sum]
          _ = _ := by
              apply Finset.sum_congr rfl; intro n₁ hn₁; congr 1
              refine Finset.sum_congr ?_ (fun _ _ => rfl)
              ext m; simp only [Finset.mem_filter]
              exact ⟨fun ⟨⟨hmI, _⟩, hd⟩ => ⟨hmI, hd⟩, fun ⟨hmI, hd⟩ => ⟨⟨hmI, h1 m hmI n₁ hn₁ hd⟩, hd⟩⟩
      have hre_m : ∀ (c : ℂ) (s : Finset ℕ) (f : ℕ → ℂ), (c * ∑ m ∈ s, f m).re = ∑ m ∈ s, (c * f m).re :=
        fun c s f => by rw [Finset.mul_sum, Complex.re_sum]
      rw [← hswap, hre_m]
      conv_rhs => rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro m _
      have hre_r : ∀ (r : ℝ) (z : ℂ), ((r : ℂ) * z).re = r * z.re := fun r z => by simp
      have hrew : ((1 / ((q * e).totient : ℝ) : ℝ) : ℂ) * (∑ n₂ ∈ Iq, star (α n₂)) *
            (bumpC ((m : ℝ) / M) * ∑ n₁ ∈ Iq.filter (fun n₁ : ℕ => (q : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a)), α n₁) =
          (bumpFun ((m : ℝ) / M) : ℂ) *
            (((1 / ((q * e).totient : ℝ) : ℝ) : ℂ) * (∑ n₂ ∈ Iq, star (α n₂)) *
              ∑ n₁ ∈ Iq.filter (fun n₁ : ℕ => (q : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a)), α n₁) := by
        unfold bumpC; ring
      rw [hrew, hre_r]; ring
    have hM3 : (∑ m ∈ (Finset.Icc 1 ⌊4 * M⌋₊).filter (fun m => Nat.Coprime m q),
          bumpFun ((m : ℝ) / M) *
            (∑ n₁ ∈ Iq.filter (fun n₁ : ℕ => (q : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a)),
              ∑ n₂ ∈ Iq.filter (fun n₂ : ℕ => ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ))), α n₁ * star (α n₂)).re) =
        (∑ n₁ ∈ Iq, ∑ n₂ ∈ I.filter (fun n₂ => Nat.Coprime n₂ (q * e) ∧ ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ))),
          α n₁ * star (α n₂) *
            ∑ m ∈ (Finset.Icc 1 ⌊4 * M⌋₊).filter (fun m => (q : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a)),
              bumpC ((m : ℝ) / M)).re := by
      have hswap3 : (∑ m ∈ (Finset.Icc 1 ⌊4 * M⌋₊).filter (fun m => Nat.Coprime m q),
            bumpC ((m : ℝ) / M) *
              ∑ n₁ ∈ Iq.filter (fun n₁ : ℕ => (q : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a)),
                ∑ n₂ ∈ Iq.filter (fun n₂ : ℕ => ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ))), α n₁ * star (α n₂)) =
          ∑ n₁ ∈ Iq, ∑ n₂ ∈ I.filter (fun n₂ => Nat.Coprime n₂ (q * e) ∧ ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ))),
            α n₁ * star (α n₂) *
              ∑ m ∈ (Finset.Icc 1 ⌊4 * M⌋₊).filter (fun m => (q : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a)),
                bumpC ((m : ℝ) / M) := by
        have h1 : ∀ m ∈ Finset.Icc 1 ⌊4 * M⌋₊, ∀ n₁ ∈ Iq,
            (q : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) → Nat.Coprime m q := by
          intro m _ n₁ _ hd
          refine Nat.coprime_of_dvd fun p hp hpm hpq => ?_
          have hpa : (p : ℤ) ∣ a := by
            have h1 := (by exact_mod_cast hpq : (p : ℤ) ∣ (q : ℤ)).trans hd
            have h2 : (p : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) := by exact_mod_cast hpm.trans (dvd_mul_right m n₁)
            simpa using dvd_sub h2 h1
          have := Nat.dvd_gcd hpq (Int.natCast_dvd.mp hpa)
          rw [hqa.gcd_eq_one] at this; exact hp.not_dvd_one this
        calc _ = ∑ m ∈ (Finset.Icc 1 ⌊4 * M⌋₊).filter (fun m => Nat.Coprime m q),
                ∑ n₁ ∈ Iq, if (q : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) then
                  bumpC ((m : ℝ) / M) *
                    ∑ n₂ ∈ Iq.filter (fun n₂ : ℕ => ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ))), α n₁ * star (α n₂) else 0 := by
              apply Finset.sum_congr rfl; intro m _; rw [Finset.sum_filter, Finset.mul_sum]
              apply Finset.sum_congr rfl; intro n₁ _; split_ifs <;> simp
          _ = ∑ n₁ ∈ Iq, (∑ m ∈ ((Finset.Icc 1 ⌊4 * M⌋₊).filter (fun m => Nat.Coprime m q)).filter
                (fun m => (q : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a)), bumpC ((m : ℝ) / M)) *
                (∑ n₂ ∈ Iq.filter (fun n₂ : ℕ => ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ))), α n₁ * star (α n₂)) := by
              rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro n₁ _
              rw [← Finset.sum_filter, Finset.sum_mul]
          _ = _ := by
              apply Finset.sum_congr rfl; intro n₁ hn₁
              have hfil_m : ((Finset.Icc 1 ⌊4 * M⌋₊).filter (fun m => Nat.Coprime m q)).filter
                  (fun m => (q : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a)) =
                  (Finset.Icc 1 ⌊4 * M⌋₊).filter (fun m => (q : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a)) := by
                ext m; simp only [Finset.mem_filter]
                exact ⟨fun ⟨⟨hmI, _⟩, hd⟩ => ⟨hmI, hd⟩, fun ⟨hmI, hd⟩ => ⟨⟨hmI, h1 m hmI n₁ hn₁ hd⟩, hd⟩⟩
              have hfil_n2 : Iq.filter (fun n₂ : ℕ => ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ))) =
                  I.filter (fun n₂ => Nat.Coprime n₂ (q * e) ∧ ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ))) := by
                ext n₂; simp only [Iq, Finset.mem_filter]; tauto
              rw [hfil_m, hfil_n2, mul_comm, Finset.sum_mul]
      rw [← hswap3, Complex.re_sum]
      apply Finset.sum_congr rfl; intro m _
      unfold bumpC; simp
    rw [hM1, hM2, hM3]
  rw [hinner_eq]
  have hbf_re : ∀ z : ℂ, ((bumpFun ((q : ℝ) / Q) : ℂ) * z).re =
      bumpFun ((q : ℝ) / Q) * z.re := fun z => by simp
  have h1 : (((bumpFun ((q : ℝ) / Q) / ((q.totient : ℝ) * ((q * e).totient : ℝ)) : ℝ) : ℂ) *
        ((‖∑ n ∈ Iq, α n‖ ^ 2 : ℝ) : ℂ) *
        ∑ m ∈ (Finset.Icc 1 ⌊4 * M⌋₊).filter (fun m => Nat.Coprime m q), bumpC ((m : ℝ) / M)).re =
      bumpFun ((q : ℝ) / Q) *
        ((1 / ((q.totient : ℝ) * ((q * e).totient : ℝ))) * ‖∑ n ∈ Iq, α n‖ ^ 2 *
          ∑ m ∈ (Finset.Icc 1 ⌊4 * M⌋₊).filter (fun m => Nat.Coprime m q), bumpC ((m : ℝ) / M)).re := by
    rw [← hbf_re]; congr 1; push_cast; ring
  have h2 : (((bumpFun ((q : ℝ) / Q) / ((q * e).totient : ℝ) : ℝ) : ℂ) *
        (∑ n₂ ∈ Iq, star (α n₂)) *
        ∑ n₁ ∈ Iq, α n₁ * ∑ m ∈ (Finset.Icc 1 ⌊4 * M⌋₊).filter (fun m => (q : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a)),
          bumpC ((m : ℝ) / M)).re =
      bumpFun ((q : ℝ) / Q) *
        (((1 / ((q * e).totient : ℝ) : ℝ) : ℂ) * (∑ n₂ ∈ Iq, star (α n₂)) *
          ∑ n₁ ∈ Iq, α n₁ * ∑ m ∈ (Finset.Icc 1 ⌊4 * M⌋₊).filter (fun m => (q : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a)),
            bumpC ((m : ℝ) / M)).re := by
    rw [← hbf_re]; congr 1; push_cast; ring
  rw [h1, h2, hbf_re]; ring

end
end MaynardReduction.TripleDispersion
