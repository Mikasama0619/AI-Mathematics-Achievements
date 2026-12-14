import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.RoughWindows

/- Common hard inputs for the Type II and three-prime branches.
The weighted scale inequalities, finite Vaughan identity, divisor
aggregates and dyadic decompositions are adapted from SmallTypeIIPart1,
SmallTypeIIPart2, PsiFromPrimes, TypeIIPrepPart1, PrepLemmas and PrepLemmas2
of Meredith2328, Goldbach 10ed3398bc0117481174ea2782e043bb1e15d31a.
The totient debit here instead uses the private harmonic divisor moment
directly, and the z0 window is supplied by the all-residue prime proof. -/
namespace MaynardReduction.TypePrep
open Finset Filter TripleBoxes TripleDispersion TripleBDH RoughWindows
open scoped BigOperators Classical
noncomputable section

lemma z0Param_eventually_ge_log_rpow (B : ℝ) :
    ∀ᶠ x : ℝ in atTop, (Real.log (2*x))^B ≤ z0Param x := by
  let A := max B 2
  have ha : 1 < A := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  obtain ⟨_,_,h⟩ := window_eventually A ha
  filter_upwards [h] with x hx
  have h₁ := hx.hx
  have h₂ := log_floor_bound (by linarith : 16 ≤ 2*x)
  have h₃ := Real.rpow_le_rpow_of_exponent_le h₂
    (by unfold A; linarith [le_max_left B 2] : B ≤ A+2)
  apply h₃.trans
  apply le_trans _ hx.cost
  exact Real.rpow_le_rpow (by linarith) (Real.log_le_log (by linarith) (by linarith)) (by linarith)

def z1Param (x ε : ℝ) : ℝ := x ^ ((1 : ℝ) / 7 + 5 * internalEps ε)

def y1Param (x ε Q₁ Q₂ : ℝ) : ℝ :=
  x ^ (1 - 20 * internalEps ε) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8)

lemma internalEps_props {ε : ℝ} (hε : 0 < ε) :
    0 < internalEps ε ∧ internalEps ε ≤ (1 : ℝ) / 10000 ∧ 100 * internalEps ε ≤ ε := by
  dsimp [internalEps]
  refine ⟨lt_min (by linarith) (by norm_num), min_le_right _ _, ?_⟩
  have h := min_le_left (ε / 100) ((1 : ℝ) / 10000)
  linarith

private lemma rpow_weighted_mul_lt {x Q₁ Q₂ a₁ b₁ c₁ a₂ b₂ c₂ w₁ w₂ : ℝ}
    (hxPos : 0 < x) (hQ1 : 0 < Q₁) (hQ2 : 0 < Q₂)
    (hw1 : 0 < w₁) (hw2 : 0 < w₂)
    (h1 : Q₁ ^ a₁ * Q₂ ^ b₁ < x ^ c₁)
    (h2 : Q₁ ^ a₂ * Q₂ ^ b₂ < x ^ c₂) :
    Q₁ ^ (a₁ * w₁ + a₂ * w₂) * Q₂ ^ (b₁ * w₁ + b₂ * w₂) < x ^ (c₁ * w₁ + c₂ * w₂) := by
  have h1p : (Q₁ ^ a₁ * Q₂ ^ b₁) ^ w₁ < (x ^ c₁) ^ w₁ :=
    Real.rpow_lt_rpow (by positivity) h1 hw1
  have h2p : (Q₁ ^ a₂ * Q₂ ^ b₂) ^ w₂ < (x ^ c₂) ^ w₂ :=
    Real.rpow_lt_rpow (by positivity) h2 hw2
  have hProd := mul_lt_mul'' h1p h2p (by positivity) (by positivity)
  have hL : (Q₁ ^ a₁ * Q₂ ^ b₁) ^ w₁ * (Q₁ ^ a₂ * Q₂ ^ b₂) ^ w₂ =
      Q₁ ^ (a₁ * w₁ + a₂ * w₂) * Q₂ ^ (b₁ * w₁ + b₂ * w₂) := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hQ1.le, ← Real.rpow_mul hQ2.le,
      ← Real.rpow_mul hQ1.le, ← Real.rpow_mul hQ2.le]
    calc
      Q₁ ^ (a₁ * w₁) * Q₂ ^ (b₁ * w₁) * (Q₁ ^ (a₂ * w₂) * Q₂ ^ (b₂ * w₂))
          = (Q₁ ^ (a₁ * w₁) * Q₁ ^ (a₂ * w₂)) * (Q₂ ^ (b₁ * w₁) * Q₂ ^ (b₂ * w₂)) := by ring
      _ = Q₁ ^ (a₁ * w₁ + a₂ * w₂) * Q₂ ^ (b₁ * w₁ + b₂ * w₂) := by
        rw [← Real.rpow_add hQ1, ← Real.rpow_add hQ2]
  have hR : (x ^ c₁) ^ w₁ * (x ^ c₂) ^ w₂ = x ^ (c₁ * w₁ + c₂ * w₂) := by
    rw [← Real.rpow_mul hxPos.le, ← Real.rpow_mul hxPos.le, ← Real.rpow_add hxPos]
  rwa [hL, hR] at hProd

set_option maxHeartbeats 1000000 in
lemma maynardModuliRegion_smallTypeII_bounds {x ε Q₁ Q₂ : ℝ}
    (hx16 : 16 ≤ x) (hReg : MaynardModuliRegion x ε Q₁ Q₂) :
    Q₁ * Q₂ < x ^ ((11 : ℝ) / 21 - (200 / 21) * ε) ∧
    Q₁ ^ 23 * Q₂ ^ 31 < x ^ ((271 : ℝ) / 17 - (22600 / 17) * ε) ∧
    Q₁ ^ 3 * Q₂ ^ 2 < x ^ ((19 : ℝ) / 17 - (700 / 17) * ε) ∧
    Q₁ ^ 3 * Q₂ ^ 4 < x ^ ((35 : ℝ) / 17 - (2900 / 17) * ε) ∧
    Q₁ ^ 7 * Q₂ ^ 4 < x ^ ((7 : ℝ) / 3 - (175 / 3) * ε) := by
  obtain ⟨hQ1, hQ2, hC1, hC2, hC3⟩ := hReg
  have hxPos : 0 < x := by linarith
  have hQ1Pos : 0 < Q₁ := by linarith
  have hQ2Pos : 0 < Q₂ := by linarith
  have hC1' : Q₁ ^ (1 : ℝ) * Q₂ ^ (2 : ℝ) < x ^ (1 - 100 * ε) := by
    simpa [Real.rpow_one, Real.rpow_two] using hC1
  have hC2' : Q₁ ^ (12 : ℝ) * Q₂ ^ (7 : ℝ) < x ^ (4 - 100 * ε) := by
    simpa only [← Real.rpow_natCast, Nat.cast_ofNat] using hC2
  have hC3' : Q₁ ^ (20 : ℝ) * Q₂ ^ (19 : ℝ) < x ^ (10 - 100 * ε) := by
    simpa only [← Real.rpow_natCast, Nat.cast_ofNat] using hC3
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  ·
    have h := rpow_weighted_mul_lt hxPos hQ1Pos hQ2Pos
      (by norm_num : (0 : ℝ) < 1 / 21) (by norm_num : (0 : ℝ) < 1 / 21) hC1' hC3'
    convert h using 1
    · rw [show (1 : ℝ) * (1 / 21) + 20 * (1 / 21) = 1 by norm_num,
        show (2 : ℝ) * (1 / 21) + 19 * (1 / 21) = 1 by norm_num, Real.rpow_one, Real.rpow_one]
    · congr 1; ring
  ·
    have h := rpow_weighted_mul_lt hxPos hQ1Pos hQ2Pos
      (by norm_num : (0 : ℝ) < 15 / 17) (by norm_num : (0 : ℝ) < 211 / 17) hC2' hC1'
    convert h using 1
    · rw [show (12 : ℝ) * (15 / 17) + 1 * (211 / 17) = ((23 : ℕ) : ℝ) by norm_num,
        show (7 : ℝ) * (15 / 17) + 2 * (211 / 17) = ((31 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, Real.rpow_natCast]
    · congr 1; ring
  ·
    have h := rpow_weighted_mul_lt hxPos hQ1Pos hQ2Pos
      (by norm_num : (0 : ℝ) < 4 / 17) (by norm_num : (0 : ℝ) < 3 / 17) hC2' hC1'
    convert h using 1
    · rw [show (12 : ℝ) * (4 / 17) + 1 * (3 / 17) = ((3 : ℕ) : ℝ) by norm_num,
        show (7 : ℝ) * (4 / 17) + 2 * (3 / 17) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, Real.rpow_natCast]
    · congr 1; ring
  ·
    have h := rpow_weighted_mul_lt hxPos hQ1Pos hQ2Pos
      (by norm_num : (0 : ℝ) < 2 / 17) (by norm_num : (0 : ℝ) < 27 / 17) hC2' hC1'
    convert h using 1
    · rw [show (12 : ℝ) * (2 / 17) + 1 * (27 / 17) = ((3 : ℕ) : ℝ) by norm_num,
        show (7 : ℝ) * (2 / 17) + 2 * (27 / 17) = ((4 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, Real.rpow_natCast]
    · congr 1; ring
  ·
    have hPow := Real.rpow_lt_rpow (by positivity) hC2' (by norm_num : (0 : ℝ) < 7 / 12)
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hQ1Pos.le,
      ← Real.rpow_mul hQ2Pos.le, ← Real.rpow_mul hxPos.le] at hPow
    have hE1 : (12 : ℝ) * ((7 : ℝ) / 12) = ((7 : ℕ) : ℝ) := by norm_num
    have hE2 : (7 : ℝ) * ((7 : ℝ) / 12) = (49 : ℝ) / 12 := by norm_num
    have hE3 : (4 - 100 * ε) * ((7 : ℝ) / 12) = (7 : ℝ) / 3 - (175 / 3) * ε := by ring
    rw [hE1, hE2, hE3, Real.rpow_natCast] at hPow
    have hQ2le : Q₂ ^ (4 : ℕ) ≤ Q₂ ^ ((49 : ℝ) / 12) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hQ2 (by norm_num)
    exact (mul_le_mul_of_nonneg_left hQ2le (by positivity)).trans_lt hPow

lemma dyadicIoc_half_eq_singleton : dyadicIoc ((1 : ℝ) / 2) = {1} := by
  dsimp [dyadicIoc]
  have h1 : ⌊(1 : ℝ) / 2⌋₊ = 0 := Nat.floor_eq_zero.mpr (by norm_num)
  have h2 : ⌊2 * ((1 : ℝ) / 2)⌋₊ = 1 := by norm_num
  rw [h1, h2]
  ext n; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega

lemma maynardModuliRegion_bounds {x ε Q₁ Q₂ : ℝ} (hx : 3 ≤ x) (hε : 0 < ε)
    (hReg : MaynardModuliRegion x ε Q₁ Q₂) :
    ε < (1 : ℝ) / 100 ∧
    Q₁ * Q₂ < x ^ ((11 : ℝ) / 21) ∧
    Q₁ < x ^ ((1 : ℝ) / 2 - 25 * ε) ∧
    Q₂ < x ^ ((1 : ℝ) / 2 - 25 * ε) ∧
    Q₁ ≤ x ∧ Q₂ ≤ x := by
  obtain ⟨hQ1, hQ2, hC1, hC2, hC3⟩ := hReg
  have hxPos : 0 < x := by linarith
  have hxGt1 : 1 < x := by linarith
  have hEpsLt : ε < (1 : ℝ) / 100 := by
    by_contra hge
    have hExp : 1 - 100 * ε ≤ 0 := by linarith
    have hPow : x ^ (1 - 100 * ε) ≤ 1 := by
      calc x ^ (1 - 100 * ε) ≤ x ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hxGt1.le hExp
        _ = 1 := Real.rpow_zero x
    have hOneLe : 1 ≤ Q₁ * Q₂ ^ 2 := by nlinarith
    linarith
  have hProd : Q₁ * Q₂ < x ^ ((11 : ℝ) / 21) := by
    have h21 : (Q₁ * Q₂) ^ 21 < (x ^ ((11 : ℝ) / 21)) ^ 21 := by
      have hMul : (Q₁ * Q₂) ^ 21 = (Q₁ * Q₂ ^ 2) * (Q₁ ^ 20 * Q₂ ^ 19) := by ring
      have hRhs : (x ^ ((11 : ℝ) / 21)) ^ 21 = x ^ (11 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hxPos.le]; norm_num
      rw [hMul, hRhs]
      calc
        (Q₁ * Q₂ ^ 2) * (Q₁ ^ 20 * Q₂ ^ 19)
            < x ^ (1 - 100 * ε) * x ^ (10 - 100 * ε) :=
          mul_lt_mul'' hC1 hC3 (by positivity) (by positivity)
        _ = x ^ (11 - 200 * ε) := by rw [← Real.rpow_add hxPos]; congr 1; ring
        _ ≤ x ^ (11 : ℝ) := Real.rpow_le_rpow_of_exponent_le hxGt1.le (by linarith)
    exact lt_of_pow_lt_pow_left₀ 21 (Real.rpow_nonneg hxPos.le _) h21
  have hQ2lt : Q₂ < x ^ ((1 : ℝ) / 2 - 25 * ε) := by
    have hSq : Q₂ ^ 2 < (x ^ ((1 : ℝ) / 2 - 25 * ε)) ^ 2 := by
      have hRhs : (x ^ ((1 : ℝ) / 2 - 25 * ε)) ^ 2 = x ^ (1 - 50 * ε) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hxPos.le]; congr 1; ring
      rw [hRhs]
      calc
        Q₂ ^ 2 ≤ Q₁ * Q₂ ^ 2 := by nlinarith
        _ < x ^ (1 - 100 * ε) := hC1
        _ ≤ x ^ (1 - 50 * ε) := Real.rpow_le_rpow_of_exponent_le hxGt1.le (by linarith)
    exact lt_of_pow_lt_pow_left₀ 2 (Real.rpow_nonneg hxPos.le _) hSq
  have hQ1lt : Q₁ < x ^ ((1 : ℝ) / 2 - 25 * ε) := by
    have h12 : Q₁ ^ 12 < (x ^ ((1 : ℝ) / 2 - 25 * ε)) ^ 12 := by
      have hRhs : (x ^ ((1 : ℝ) / 2 - 25 * ε)) ^ 12 = x ^ (6 - 300 * ε) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hxPos.le]; congr 1; ring
      rw [hRhs]
      have hQ2p : (1 : ℝ) ≤ Q₂ ^ 7 := one_le_pow₀ hQ2
      calc
        Q₁ ^ 12 ≤ Q₁ ^ 12 * Q₂ ^ 7 := by nlinarith [pow_nonneg (show 0 ≤ Q₁ by linarith) 12]
        _ < x ^ (4 - 100 * ε) := hC2
        _ ≤ x ^ (6 - 300 * ε) := Real.rpow_le_rpow_of_exponent_le hxGt1.le (by linarith)
    exact lt_of_pow_lt_pow_left₀ 12 (Real.rpow_nonneg hxPos.le _) h12
  have hPowLeX : x ^ ((1 : ℝ) / 2 - 25 * ε) ≤ x := by
    simpa using Real.rpow_le_rpow_of_exponent_le hxGt1.le (show (1 : ℝ) / 2 - 25 * ε ≤ 1 by linarith)
  exact ⟨hEpsLt, hProd, hQ1lt, hQ2lt, hQ1lt.le.trans hPowLeX, hQ2lt.le.trans hPowLeX⟩

lemma maynardModuliRegion_mono {x ε Q₁ Q₂ Q₁' Q₂' : ℝ}
    (hReg : MaynardModuliRegion x ε Q₁ Q₂)
    (h1lo : 1 ≤ Q₁') (h1hi : Q₁' ≤ Q₁) (h2lo : 1 ≤ Q₂') (h2hi : Q₂' ≤ Q₂) :
    MaynardModuliRegion x ε Q₁' Q₂' := by
  obtain ⟨_, _, hC1, hC2, hC3⟩ := hReg
  refine ⟨h1lo, h2lo, ?_, ?_, ?_⟩
  · exact (mul_le_mul h1hi (pow_le_pow_left₀ (by linarith) h2hi 2) (by positivity) (by linarith)).trans_lt hC1
  · exact (mul_le_mul (pow_le_pow_left₀ (by linarith) h1hi 12) (pow_le_pow_left₀ (by linarith) h2hi 7)
      (by positivity) (by positivity)).trans_lt hC2
  · exact (mul_le_mul (pow_le_pow_left₀ (by linarith) h1hi 20) (pow_le_pow_left₀ (by linarith) h2hi 19)
      (by positivity) (by positivity)).trans_lt hC3

lemma maynardModuliRegion_scale_down {x y ε B Q₁ Q₂ : ℝ}
    (hx16 : 16 ≤ x) (hε : 0 < ε) (hB : 0 < B)
    (hReg : MaynardModuliRegion x ε Q₁ Q₂)
    (hLogPow : (Real.log x) ^ (10 * B) ≤ x ^ (50 * ε))
    (hyLo : x / (Real.log x) ^ B ≤ y) :
    MaynardModuliRegion y (ε / 2) Q₁ Q₂ := by
  have hEpsLt : ε < (1 : ℝ) / 100 := (maynardModuliRegion_bounds (by linarith) hε hReg).1
  obtain ⟨hQ1, hQ2, hC1, hC2, hC3⟩ := hReg
  have hxPos : 0 < x := by linarith
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogGe1 : 1 ≤ Real.log x := by
    have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h2 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  have hStep : ∀ c : ℝ, 1 ≤ c → c ≤ 10 → x ^ (c - 100 * ε) ≤ y ^ (c - 100 * (ε / 2)) := by
    intro c hc1 hc10
    have hcExpPos : 0 ≤ c - 50 * ε := by linarith
    have hcExpLe10 : c - 50 * ε ≤ 10 := by linarith
    have hDen : ((Real.log x) ^ B) ^ (c - 50 * ε) ≤ x ^ (50 * ε) := by
      rw [← Real.rpow_mul hlogPos.le]
      exact (Real.rpow_le_rpow_of_exponent_le hlogGe1 (by nlinarith)).trans hLogPow
    have hEqL : x ^ (c - 100 * ε) = x ^ (c - 50 * ε) / x ^ (50 * ε) := by
      rw [← Real.rpow_sub hxPos]; congr 1; ring
    have hEqR : (x / (Real.log x) ^ B) ^ (c - 50 * ε) =
        x ^ (c - 50 * ε) / ((Real.log x) ^ B) ^ (c - 50 * ε) :=
      Real.div_rpow hxPos.le (Real.rpow_nonneg hlogPos.le B) _
    have hCe : c - 100 * (ε / 2) = c - 50 * ε := by ring
    rw [hCe, hEqL]
    calc
      x ^ (c - 50 * ε) / x ^ (50 * ε)
          ≤ x ^ (c - 50 * ε) / ((Real.log x) ^ B) ^ (c - 50 * ε) :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg hxPos.le _) (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hlogPos B) _) hDen
      _ = (x / (Real.log x) ^ B) ^ (c - 50 * ε) := hEqR.symm
      _ ≤ y ^ (c - 50 * ε) := Real.rpow_le_rpow (by positivity) hyLo hcExpPos
  exact ⟨hQ1, hQ2, hC1.trans_le (hStep 1 (by norm_num) (by norm_num)),
    hC2.trans_le (hStep 4 (by norm_num) (by norm_num)),
    hC3.trans_le (hStep 10 (by norm_num) (by norm_num))⟩

def moebiusTrunc (y : ℕ) : ArithmeticFunction ℝ where
  toFun n := if n ≤ y then (ArithmeticFunction.moebius n : ℝ) else 0
  map_zero' := by simp

def z2Param (x ε : ℝ) : ℝ :=
  x ^ ((3 : ℝ) / 7 + 3 * internalEps ε)

def z3Param (x ε : ℝ) : ℝ :=
  x ^ ((4 : ℝ) / 7 - 3 * internalEps ε)

private lemma abel_sum_Icc_eq {ι : Type*} [Fintype ι] {L U : ℕ} (hLU : L ≤ U)
    (c : ℕ → ℝ) (g : ℕ → ℂ) :
    (∑ n ∈ Finset.Icc L U, (c n : ℂ) * g n) =
      (c U : ℂ) * (∑ n ∈ Finset.Icc L U, g n) +
      ∑ v ∈ Finset.Ico L U, ((c v - c (v + 1) : ℝ) : ℂ) * (∑ n ∈ Finset.Icc L v, g n) := by
  induction U, hLU using Nat.le_induction with
  | base =>
    rw [Finset.Ico_self, Finset.sum_empty, add_zero, Finset.Icc_self, Finset.sum_singleton, Finset.sum_singleton]
  | succ k hLk ih =>
    have hSplit1 : Finset.Icc L (k + 1) = insert (k + 1) (Finset.Icc L k) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hNotIn : k + 1 ∉ Finset.Icc L k := by simp
    have hSplit2 : Finset.Ico L (k + 1) = insert k (Finset.Ico L k) := by
      ext v; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hNotIn2 : k ∉ Finset.Ico L k := by simp
    rw [hSplit1, Finset.sum_insert hNotIn, Finset.sum_insert hNotIn, ih, hSplit2, Finset.sum_insert hNotIn2]
    push_cast; ring

lemma abel_sum_decreasing_norm_le {ι : Type*} (S : Finset ι) {L U : ℕ} {B : ℝ}
    {c : ℕ → ℝ} {g : ι → ℕ → ℂ}
    (_hB : 0 ≤ B)
    (hcNn : ∀ n ∈ Finset.Icc L U, 0 ≤ c n)
    (hcDec : ∀ v ∈ Finset.Icc L (U - 1), c (v + 1) ≤ c v)
    (hPref : ∀ v ∈ Finset.Icc L U, (∑ q ∈ S, ‖∑ n ∈ Finset.Icc L v, g q n‖) ≤ B) :
    (∑ q ∈ S, ‖∑ n ∈ Finset.Icc L U, (c n : ℂ) * g q n‖) ≤
      (if L ≤ U then c L else 0) * B := by
  by_cases hLU : L ≤ U
  · simp only [hLU, ↓reduceIte]
    have hcDec' : ∀ v ∈ Finset.Ico L U, c (v + 1) ≤ c v := fun v hv =>
      hcDec v (Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hv).1, by have := (Finset.mem_Ico.mp hv).2; omega⟩)
    have hPt : ∀ q ∈ S,
        ‖∑ n ∈ Finset.Icc L U, (c n : ℂ) * g q n‖ ≤
        c U * ‖∑ n ∈ Finset.Icc L U, g q n‖ +
        ∑ v ∈ Finset.Ico L U, (c v - c (v + 1)) * ‖∑ n ∈ Finset.Icc L v, g q n‖ := by
      intro q _
      rw [abel_sum_Icc_eq (ι := Unit) hLU c (g q)]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hcNn U (Finset.mem_Icc.mpr ⟨hLU, le_rfl⟩))]
      · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v hv => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hcDec' v hv))]
    have hTel : c U + ∑ v ∈ Finset.Ico L U, (c v - c (v + 1)) = c L := by
      clear hcNn hcDec hcDec' hPref hPt
      induction U, hLU using Nat.le_induction with
      | base => rw [Finset.Ico_self, Finset.sum_empty, add_zero]
      | succ k hLk ih =>
        have hSp : Finset.Ico L (k + 1) = insert k (Finset.Ico L k) := by
          ext v; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hNot : k ∉ Finset.Ico L k := by simp
        rw [hSp, Finset.sum_insert hNot]; linarith
    calc
      (∑ q ∈ S, ‖∑ n ∈ Finset.Icc L U, (c n : ℂ) * g q n‖)
          ≤ ∑ q ∈ S, (c U * ‖∑ n ∈ Finset.Icc L U, g q n‖ +
              ∑ v ∈ Finset.Ico L U, (c v - c (v + 1)) * ‖∑ n ∈ Finset.Icc L v, g q n‖) :=
        Finset.sum_le_sum hPt
      _ = c U * (∑ q ∈ S, ‖∑ n ∈ Finset.Icc L U, g q n‖) +
          ∑ v ∈ Finset.Ico L U, (c v - c (v + 1)) * (∑ q ∈ S, ‖∑ n ∈ Finset.Icc L v, g q n‖) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
        congr 1; exact Finset.sum_congr rfl fun v _ => (Finset.mul_sum _ _ _).symm
      _ ≤ c U * B + ∑ v ∈ Finset.Ico L U, (c v - c (v + 1)) * B := add_le_add (mul_le_mul_of_nonneg_left (hPref U (Finset.mem_Icc.mpr ⟨hLU, le_rfl⟩))

          (hcNn U (Finset.mem_Icc.mpr ⟨hLU, le_rfl⟩)))
          (Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left
            (hPref v (Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hv).1, (Finset.mem_Ico.mp hv).2.le⟩))
            (sub_nonneg.mpr (hcDec' v hv)))
      _ = (c U + ∑ v ∈ Finset.Ico L U, (c v - c (v + 1))) * B := by rw [← Finset.sum_mul, add_mul]
      _ = c L * B := by rw [hTel]
  · simp only [hLU, ↓reduceIte, zero_mul]
    rw [Finset.Icc_eq_empty hLU]; simp

lemma abel_sum_increasing_norm_le {ι : Type*} (S : Finset ι) {L U : ℕ} {B : ℝ}
    {c : ℕ → ℝ} {g : ι → ℕ → ℂ}
    (hB : 0 ≤ B)
    (hcNn : ∀ n ∈ Finset.Icc L U, 0 ≤ c n)
    (hcInc : ∀ v ∈ Finset.Icc L (U - 1), c v ≤ c (v + 1))
    (hPref : ∀ v ∈ Finset.Icc L U, (∑ q ∈ S, ‖∑ n ∈ Finset.Icc L v, g q n‖) ≤ B) :
    (∑ q ∈ S, ‖∑ n ∈ Finset.Icc L U, (c n : ℂ) * g q n‖) ≤
      (if L ≤ U then 2 * c U else 0) * B := by
  by_cases hLU : L ≤ U
  · simp only [hLU, ↓reduceIte]
    have hcInc' : ∀ v ∈ Finset.Ico L U, c v ≤ c (v + 1) := fun v hv =>
      hcInc v (Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hv).1, by have := (Finset.mem_Ico.mp hv).2; omega⟩)
    have hPt : ∀ q ∈ S,
        ‖∑ n ∈ Finset.Icc L U, (c n : ℂ) * g q n‖ ≤
        c U * ‖∑ n ∈ Finset.Icc L U, g q n‖ +
        ∑ v ∈ Finset.Ico L U, (c (v + 1) - c v) * ‖∑ n ∈ Finset.Icc L v, g q n‖ := by
      intro q _
      rw [abel_sum_Icc_eq (ι := Unit) hLU c (g q)]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hcNn U (Finset.mem_Icc.mpr ⟨hLU, le_rfl⟩))]
      · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v hv => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hcInc' v hv))]
    have hTel : c U + ∑ v ∈ Finset.Ico L U, (c (v + 1) - c v) ≤ 2 * c U := by
      have hEq : ∑ v ∈ Finset.Ico L U, (c (v + 1) - c v) = c U - c L := by
        clear hcNn hcInc hcInc' hPref hPt
        induction U, hLU using Nat.le_induction with
        | base => rw [Finset.Ico_self, Finset.sum_empty, sub_self]
        | succ k hLk ih =>
          have hSp : Finset.Ico L (k + 1) = insert k (Finset.Ico L k) := by
            ext v; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          have hNot : k ∉ Finset.Ico L k := by simp
          rw [hSp, Finset.sum_insert hNot]; linarith
      linarith [hcNn L (Finset.mem_Icc.mpr ⟨le_rfl, hLU⟩)]
    calc
      (∑ q ∈ S, ‖∑ n ∈ Finset.Icc L U, (c n : ℂ) * g q n‖)
          ≤ ∑ q ∈ S, (c U * ‖∑ n ∈ Finset.Icc L U, g q n‖ +
              ∑ v ∈ Finset.Ico L U, (c (v + 1) - c v) * ‖∑ n ∈ Finset.Icc L v, g q n‖) :=
        Finset.sum_le_sum hPt
      _ = c U * (∑ q ∈ S, ‖∑ n ∈ Finset.Icc L U, g q n‖) +
          ∑ v ∈ Finset.Ico L U, (c (v + 1) - c v) * (∑ q ∈ S, ‖∑ n ∈ Finset.Icc L v, g q n‖) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
        congr 1; exact Finset.sum_congr rfl fun v _ => (Finset.mul_sum _ _ _).symm
      _ ≤ c U * B + ∑ v ∈ Finset.Ico L U, (c (v + 1) - c v) * B := add_le_add (mul_le_mul_of_nonneg_left (hPref U (Finset.mem_Icc.mpr ⟨hLU, le_rfl⟩))

          (hcNn U (Finset.mem_Icc.mpr ⟨hLU, le_rfl⟩)))
          (Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left
            (hPref v (Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hv).1, (Finset.mem_Ico.mp hv).2.le⟩))
            (sub_nonneg.mpr (hcInc' v hv)))
      _ = (c U + ∑ v ∈ Finset.Ico L U, (c (v + 1) - c v)) * B := by rw [← Finset.sum_mul, add_mul]
      _ ≤ (2 * c U) * B := mul_le_mul_of_nonneg_right hTel hB
  · simp only [hLU, ↓reduceIte, zero_mul]
    rw [Finset.Icc_eq_empty hLU]; simp

lemma card_nonprime_prime_powers_Icc_le (N : ℕ) :
    ((Finset.Icc 1 N).filter (fun n : ℕ => ¬ n.Prime ∧ ArithmeticFunction.vonMangoldt n ≠ 0)).card ≤
      Nat.sqrt N * (Nat.log 2 N + 1) := by
  let S := (Finset.Icc 1 N).filter (fun n : ℕ => ¬ n.Prime ∧ ArithmeticFunction.vonMangoldt n ≠ 0)
  have hSub : S ⊆ ((Finset.Icc 1 (Nat.sqrt N)) ×ˢ (Finset.Icc 2 (Nat.log 2 N + 2))).image (fun pk => pk.1 ^ pk.2) := by
    intro n hn
    obtain ⟨hnI, hNotPr, hLamNe⟩ := Finset.mem_filter.mp hn
    have hnLe : n ≤ N := (Finset.mem_Icc.mp hnI).2
    have hPP : IsPrimePow n := by
      by_contra hNotPP
      exact hLamNe (ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hNotPP)
    obtain ⟨p, k, hpPr, hkPos, rfl⟩ := hPP
    have hpNat : p.Prime := Nat.prime_iff.mpr hpPr
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      subst hk1; simp at hNotPr; exact hNotPr hpNat
    have hpSq : p * p ≤ N := (show p * p ≤ p ^ k by
      calc p * p = p ^ 2 := (sq p).symm
        _ ≤ p ^ k := Nat.pow_le_pow_right hpNat.pos hk2).trans hnLe
    have hpSqrt : p ≤ Nat.sqrt N := Nat.le_sqrt.mpr hpSq
    have hkLog : k ≤ Nat.log 2 N + 2 := by
      have h2k : 2 ^ k ≤ N := (Nat.pow_le_pow_left hpNat.two_le k).trans hnLe
      have hN1 : 1 ≤ N := by
        have := (Finset.mem_Icc.mp hnI).1; omega
      have h1 : k ≤ Nat.log 2 N := (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr h2k
      omega
    exact Finset.mem_image.mpr ⟨(p, k), Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hpNat.pos, hpSqrt⟩, Finset.mem_Icc.mpr ⟨hk2, hkLog⟩⟩, rfl⟩
  calc
    S.card ≤ (((Finset.Icc 1 (Nat.sqrt N)) ×ˢ (Finset.Icc 2 (Nat.log 2 N + 2))).image (fun pk => pk.1 ^ pk.2)).card :=
      Finset.card_le_card hSub
    _ ≤ ((Finset.Icc 1 (Nat.sqrt N)) ×ˢ (Finset.Icc 2 (Nat.log 2 N + 2))).card := Finset.card_image_le
    _ = Nat.sqrt N * (Nat.log 2 N + 1) := by
      rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc,
        show Nat.sqrt N + 1 - 1 = Nat.sqrt N by omega,
        show Nat.log 2 N + 2 + 1 - 2 = Nat.log 2 N + 1 by omega]

lemma isRoughGt_mul_iff {z : ℝ} {a b : ℕ} :
    IsRoughGt z (a * b) ↔ IsRoughGt z a ∧ IsRoughGt z b := by
  constructor
  · intro h
    exact ⟨fun p hp hpa => h p hp (hpa.trans (dvd_mul_right a b)),
           fun p hp hpb => h p hp (hpb.trans (dvd_mul_left b a))⟩
  · rintro ⟨ha, hb⟩ p hp hpab
    rcases hp.dvd_mul.mp hpab with hpa | hpb
    · exact ha p hp hpa
    · exact hb p hp hpb

set_option maxHeartbeats 1800000 in
theorem rough_vaughan_identity (z : ℝ) (U V n : ℕ) (hVn : V < n) :
    (if IsRoughGt z n then ArithmeticFunction.vonMangoldt n else 0) =
      (∑ d ∈ (Finset.Icc 1 U).filter (fun d => d ∣ n),
        (if IsRoughGt z d then (ArithmeticFunction.moebius d : ℝ) else 0) *
          (if IsRoughGt z (n / d) then Real.log ((n / d : ℕ) : ℝ) else 0)) -
      (∑ r ∈ (Finset.Icc 1 (U * V)).filter (fun r => r ∣ n),
        (∑ d ∈ (Finset.Icc 1 U).filter (fun d => d ∣ r ∧ r / d ≤ V),
          (if IsRoughGt z d then (ArithmeticFunction.moebius d : ℝ) else 0) *
            (if IsRoughGt z (r / d) then ArithmeticFunction.vonMangoldt (r / d) else 0)) *
          (if IsRoughGt z (n / r) then (1 : ℝ) else 0)) +
      (∑ d ∈ (Finset.Icc (U + 1) n).filter (fun d => d ∣ n),
        ∑ k ∈ (Finset.Icc (V + 1) (n / d)).filter (fun k => k ∣ (n / d)),
          (if IsRoughGt z d then (ArithmeticFunction.moebius d : ℝ) else 0) *
            (if IsRoughGt z k then ArithmeticFunction.vonMangoldt k else 0) *
            (if IsRoughGt z ((n / d) / k) then (1 : ℝ) else 0)) := by
  have hn1 : 1 ≤ n := by omega
  have hn0 : n ≠ 0 := by omega

  let μU : ArithmeticFunction ℝ := moebiusTrunc U
  let μGt : ArithmeticFunction ℝ := (ArithmeticFunction.moebius : ArithmeticFunction ℝ) - μU
  let ΛV : ArithmeticFunction ℝ := ⟨fun k => if k ≤ V then ArithmeticFunction.vonMangoldt k else 0, by simp⟩
  let ΛGt : ArithmeticFunction ℝ := ArithmeticFunction.vonMangoldt - ΛV
  have hRing : ΛGt =
      μU * ArithmeticFunction.log - μU * ΛV * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) +
      μGt * ΛGt * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) := by
    have h1 : (ArithmeticFunction.moebius : ArithmeticFunction ℝ) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) = 1 := by
      rw [mul_comm]; exact ArithmeticFunction.coe_zeta_mul_coe_moebius
    have h2 : ArithmeticFunction.vonMangoldt * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) = ArithmeticFunction.log :=
      ArithmeticFunction.vonMangoldt_mul_zeta
    calc
      ΛGt = 1 * ΛGt := (one_mul _).symm
      _ = ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) * ΛGt := by rw [h1]
      _ = (μU + μGt) * ΛGt * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) := by dsimp [μGt]; ring
      _ = μU * (ArithmeticFunction.vonMangoldt * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) -
            μU * ΛV * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) +
            μGt * ΛGt * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) := by dsimp [ΛGt]; ring
      _ = _ := by rw [h2]
  have hAtN := congrArg (fun f : ArithmeticFunction ℝ => f n) hRing
  have hLHS : ΛGt n = ArithmeticFunction.vonMangoldt n := by
    change ArithmeticFunction.vonMangoldt n - (if n ≤ V then ArithmeticFunction.vonMangoldt n else 0) = _
    have : ¬ n ≤ V := by omega
    simp only [this, ↓reduceIte, sub_zero]

  have hAntidiag : ∀ (f g : ArithmeticFunction ℝ),
      (f * g) n = ∑ d ∈ (Finset.Icc 1 n).filter (fun d => d ∣ n), f d * g (n / d) := by
    intro f g
    rw [ArithmeticFunction.mul_apply]
    have hMap : n.divisorsAntidiagonal = ((Finset.Icc 1 n).filter (fun d => d ∣ n)).image (fun d => (d, n / d)) := by
      ext ⟨a, b⟩
      simp only [Nat.mem_divisorsAntidiagonal, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hab, _⟩
        have ha1 : 1 ≤ a := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hab; omega
        have haLe : a ≤ n := Nat.le_of_dvd (by omega) ⟨b, hab.symm⟩
        exact ⟨a, ⟨⟨ha1, haLe⟩, ⟨b, hab.symm⟩⟩, Prod.ext rfl (by rw [← hab, Nat.mul_div_cancel_left b (by omega)])⟩
      · rintro ⟨d, ⟨⟨hd1, _⟩, hdn⟩, hEq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        exact ⟨Nat.mul_div_cancel' hdn, hn0⟩
    rw [hMap, Finset.sum_image (fun a _ b _ h => congrArg Prod.fst h)]
  have hT1 : (μU * ArithmeticFunction.log) n =
      ∑ d ∈ (Finset.Icc 1 U).filter (fun d => d ∣ n), (ArithmeticFunction.moebius d : ℝ) * Real.log ((n / d : ℕ) : ℝ) := by
    rw [hAntidiag]
    have hEq : (∑ d ∈ (Finset.Icc 1 n).filter (fun d => d ∣ n), μU d * ArithmeticFunction.log (n / d)) =
        ∑ d ∈ (Finset.Icc 1 (min n U)).filter (fun d => d ∣ n),
          (ArithmeticFunction.moebius d : ℝ) * Real.log ((n / d : ℕ) : ℝ) := by
      have hSub1 : (Finset.Icc 1 (min n U)).filter (fun d => d ∣ n) ⊆ (Finset.Icc 1 n).filter (fun d => d ∣ n) := fun d hd => by
        obtain ⟨hI, hdn⟩ := Finset.mem_filter.mp hd
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1, (Finset.mem_Icc.mp hI).2.trans (min_le_left _ _)⟩, hdn⟩
      rw [← Finset.sum_subset hSub1 (fun d hd hdNot => by
        obtain ⟨hI, hdn⟩ := Finset.mem_filter.mp hd
        have hdGt : ¬ d ≤ U := fun h => hdNot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1, le_min (Finset.mem_Icc.mp hI).2 h⟩, hdn⟩)
        simp only [μU, moebiusTrunc, ArithmeticFunction.coe_mk, hdGt, ↓reduceIte, zero_mul])]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdU : d ≤ U := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2.trans (min_le_right _ _)
      simp only [μU, moebiusTrunc, ArithmeticFunction.coe_mk, hdU, ↓reduceIte, ArithmeticFunction.log_apply]
    rw [hEq]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext d; simp only [Finset.mem_filter, Finset.mem_Icc, le_min_iff]
    constructor
    · rintro ⟨⟨h1, _, h3⟩, h4⟩; exact ⟨⟨h1, h3⟩, h4⟩
    · rintro ⟨⟨h1, h3⟩, h4⟩; exact ⟨⟨h1, Nat.le_of_dvd (by omega) h4, h3⟩, h4⟩
  have hT2 : (μU * ΛV * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n =
      ∑ r ∈ (Finset.Icc 1 (U * V)).filter (fun r => r ∣ n),
        (∑ d ∈ (Finset.Icc 1 U).filter (fun d => d ∣ r ∧ r / d ≤ V),
          (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt (r / d)) := by
    rw [hAntidiag]
    have hZeta : ∀ r ∈ (Finset.Icc 1 n).filter (fun r => r ∣ n),
        ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) (n / r)) = 1 := fun r hr => by
      have hrn := (Finset.mem_filter.mp hr).2
      have hpos : n / r ≠ 0 := fun h0 => by have := Nat.mul_div_cancel' hrn; rw [h0, mul_zero] at this; omega
      simp [ArithmeticFunction.zeta_apply, hpos]
    have hInner : ∀ r : ℕ, 1 ≤ r →
        (μU * ΛV) r =
        ∑ d ∈ (Finset.Icc 1 U).filter (fun d => d ∣ r ∧ r / d ≤ V),
          (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt (r / d) := by
      intro r hr1
      rw [ArithmeticFunction.mul_apply]
      have hMap : r.divisorsAntidiagonal = ((Finset.Icc 1 r).filter (fun d => d ∣ r)).image (fun d => (d, r / d)) := by
        ext ⟨a, b⟩
        simp only [Nat.mem_divisorsAntidiagonal, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨hab, _⟩
          have ha1 : 1 ≤ a := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hab; omega
          exact ⟨a, ⟨⟨ha1, Nat.le_of_dvd (by omega) ⟨b, hab.symm⟩⟩, ⟨b, hab.symm⟩⟩,
            Prod.ext rfl (by rw [← hab, Nat.mul_div_cancel_left b (by omega)])⟩
        · rintro ⟨d, ⟨⟨hd1, _⟩, hdr⟩, hEq⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
          exact ⟨Nat.mul_div_cancel' hdr, by omega⟩
      rw [hMap, Finset.sum_image (fun a _ b _ h => congrArg Prod.fst h)]
      have hSub2 : (Finset.Icc 1 U).filter (fun d => d ∣ r ∧ r / d ≤ V) ⊆ (Finset.Icc 1 r).filter (fun d => d ∣ r) := fun d hd => by
        obtain ⟨hI, hdr, _⟩ := Finset.mem_filter.mp hd
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1, Nat.le_of_dvd (by omega) hdr⟩, hdr⟩
      rw [← Finset.sum_subset hSub2 (fun d hd hdNot => by
        obtain ⟨hI, hdr⟩ := Finset.mem_filter.mp hd
        by_cases hBoth : d ≤ U ∧ r / d ≤ V
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1, hBoth.1⟩, hdr, hBoth.2⟩) hdNot
        · simp only [μU, moebiusTrunc, ΛV, ArithmeticFunction.coe_mk]
          by_cases hdU : d ≤ U
          · have hNotV : ¬ r / d ≤ V := fun h => hBoth ⟨hdU, h⟩
            simp only [hdU, hNotV, ↓reduceIte, mul_zero]
          · simp only [hdU, ↓reduceIte, zero_mul])]
      refine Finset.sum_congr rfl fun d hd => ?_
      obtain ⟨hI, _, hrdV⟩ := Finset.mem_filter.mp hd
      simp only [μU, moebiusTrunc, ΛV, ArithmeticFunction.coe_mk, (Finset.mem_Icc.mp hI).2, hrdV, ↓reduceIte]
    have hVanish : ∀ r : ℕ, 1 ≤ r → U * V < r → (μU * ΛV) r = 0 := fun r hr1 hGt => by
      rw [hInner r hr1]
      refine Finset.sum_eq_zero fun d hd => ?_
      exfalso
      obtain ⟨hI, hdr, hrdV⟩ := Finset.mem_filter.mp hd
      have h1 : d * (r / d) ≤ U * V := Nat.mul_le_mul (Finset.mem_Icc.mp hI).2 hrdV
      rw [Nat.mul_div_cancel' hdr] at h1; omega
    have hSub : (Finset.Icc 1 (U * V)).filter (fun r => r ∣ n) ⊆ (Finset.Icc 1 n).filter (fun r => r ∣ n) := fun r hr => by
      obtain ⟨hI, hrn⟩ := Finset.mem_filter.mp hr
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1, Nat.le_of_dvd (by omega) hrn⟩, hrn⟩
    rw [← Finset.sum_subset hSub (fun r hr hrNot => by
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
      have hrGt : U * V < r := by
        by_contra hle; push Not at hle
        exact hrNot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr1, hle⟩, (Finset.mem_filter.mp hr).2⟩)
      rw [hVanish r hr1 hrGt, zero_mul])]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [hZeta r (hSub hr), mul_one, hInner r (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1]
  have hT3 : (μGt * ΛGt * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n =
      ∑ d ∈ (Finset.Icc (U + 1) n).filter (fun d => d ∣ n),
        ∑ k ∈ (Finset.Icc (V + 1) (n / d)).filter (fun k => k ∣ (n / d)),
          (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt k := by
    rw [mul_assoc, hAntidiag]
    have hμGt : ∀ d : ℕ, μGt d = if U < d then (ArithmeticFunction.moebius d : ℝ) else 0 := fun d => by
      change (ArithmeticFunction.moebius d : ℝ) - (if d ≤ U then (ArithmeticFunction.moebius d : ℝ) else 0) = _
      by_cases h : d ≤ U
      · have hnot : ¬ U < d := by omega
        simp only [h, hnot, ↓reduceIte, sub_self]
      · have hgt : U < d := by omega
        simp only [h, hgt, ↓reduceIte, sub_zero]
    have hΛGt : ∀ k : ℕ, ΛGt k = if V < k then ArithmeticFunction.vonMangoldt k else 0 := fun k => by
      change ArithmeticFunction.vonMangoldt k - (if k ≤ V then ArithmeticFunction.vonMangoldt k else 0) = _
      by_cases h : k ≤ V
      · have hnot : ¬ V < k := by omega
        simp only [h, hnot, ↓reduceIte, sub_self]
      · have hgt : V < k := by omega
        simp only [h, hgt, ↓reduceIte, sub_zero]
    have hInner : ∀ m : ℕ, 1 ≤ m →
        (ΛGt * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) m =
        ∑ k ∈ (Finset.Icc (V + 1) m).filter (fun k => k ∣ m), ArithmeticFunction.vonMangoldt k := by
      intro m hm1
      rw [ArithmeticFunction.mul_apply]
      have hMap : m.divisorsAntidiagonal = ((Finset.Icc 1 m).filter (fun k => k ∣ m)).image (fun k => (k, m / k)) := by
        ext ⟨a, b⟩
        simp only [Nat.mem_divisorsAntidiagonal, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨hab, _⟩
          have ha1 : 1 ≤ a := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hab; omega
          exact ⟨a, ⟨⟨ha1, Nat.le_of_dvd (by omega) ⟨b, hab.symm⟩⟩, ⟨b, hab.symm⟩⟩,
            Prod.ext rfl (by rw [← hab, Nat.mul_div_cancel_left b (by omega)])⟩
        · rintro ⟨k, ⟨⟨hk1, _⟩, hkm⟩, hEq⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
          exact ⟨Nat.mul_div_cancel' hkm, by omega⟩
      rw [hMap, Finset.sum_image (fun a _ b _ h => congrArg Prod.fst h)]
      have hSub3 : (Finset.Icc (V + 1) m).filter (fun k => k ∣ m) ⊆ (Finset.Icc 1 m).filter (fun k => k ∣ m) := fun k hk => by
        obtain ⟨hI, hkm⟩ := Finset.mem_filter.mp hk
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hI).1; omega, (Finset.mem_Icc.mp hI).2⟩, hkm⟩
      rw [← Finset.sum_subset hSub3 (fun k hk hkNot => by
        obtain ⟨hI, hkm⟩ := Finset.mem_filter.mp hk
        have hkNotGt : ¬ V < k := fun h => hkNot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hI).2⟩, hkm⟩)
        rw [hΛGt k]; simp only [hkNotGt, ↓reduceIte, zero_mul])]
      refine Finset.sum_congr rfl fun k hk => ?_
      obtain ⟨hI, hkm⟩ := Finset.mem_filter.mp hk
      have hmk0 : m / k ≠ 0 := fun h0 => by have := Nat.mul_div_cancel' hkm; rw [h0, mul_zero] at this; omega
      have hkGt : V < k := by have := (Finset.mem_Icc.mp hI).1; omega
      rw [hΛGt k]; simp [hkGt, ArithmeticFunction.zeta_apply, hmk0]
    have hSub : (Finset.Icc (U + 1) n).filter (fun d => d ∣ n) ⊆ (Finset.Icc 1 n).filter (fun d => d ∣ n) := fun d hd => by
      obtain ⟨hI, hdn⟩ := Finset.mem_filter.mp hd
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hI).1; omega, (Finset.mem_Icc.mp hI).2⟩, hdn⟩
    rw [← Finset.sum_subset hSub (fun d hd hdNot => by
      obtain ⟨hI, hdn⟩ := Finset.mem_filter.mp hd
      have hdNotGt : ¬ U < d := fun h => hdNot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hI).2⟩, hdn⟩)
      rw [hμGt d]; simp only [hdNotGt, ↓reduceIte, zero_mul])]
    refine Finset.sum_congr rfl fun d hd => ?_
    obtain ⟨hI, hdn⟩ := Finset.mem_filter.mp hd
    have hdGt : U < d := by have := (Finset.mem_Icc.mp hI).1; omega
    have hnd1 : 1 ≤ n / d := Nat.pos_of_ne_zero fun h0 => by have := Nat.mul_div_cancel' hdn; rw [h0, mul_zero] at this; omega
    rw [hμGt d]; simp only [hdGt, ↓reduceIte, hInner (n / d) hnd1, Finset.mul_sum]
  have hBase : ArithmeticFunction.vonMangoldt n =
      (∑ d ∈ (Finset.Icc 1 U).filter (fun d => d ∣ n), (ArithmeticFunction.moebius d : ℝ) * Real.log ((n / d : ℕ) : ℝ)) -
      (∑ r ∈ (Finset.Icc 1 (U * V)).filter (fun r => r ∣ n),
        ∑ d ∈ (Finset.Icc 1 U).filter (fun d => d ∣ r ∧ r / d ≤ V),
          (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt (r / d)) +
      (∑ d ∈ (Finset.Icc (U + 1) n).filter (fun d => d ∣ n),
        ∑ k ∈ (Finset.Icc (V + 1) (n / d)).filter (fun k => k ∣ (n / d)),
          (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt k) := by
    have hEval : ΛGt n =
        (μU * ArithmeticFunction.log) n - (μU * ΛV * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n +
        (μGt * ΛGt * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n := hAtN
    rwa [hLHS, hT1, hT2, hT3] at hEval

  by_cases hRn : IsRoughGt z n
  · simp only [hRn, ↓reduceIte]
    have hDvdR : ∀ m : ℕ, m ∣ n → IsRoughGt z m := fun m hmn p hp hpm => hRn p hp (hpm.trans hmn)
    have hR1 : (∑ d ∈ (Finset.Icc 1 U).filter (fun d => d ∣ n),
          (if IsRoughGt z d then (ArithmeticFunction.moebius d : ℝ) else 0) *
            (if IsRoughGt z (n / d) then Real.log ((n / d : ℕ) : ℝ) else 0)) =
        ∑ d ∈ (Finset.Icc 1 U).filter (fun d => d ∣ n), (ArithmeticFunction.moebius d : ℝ) * Real.log ((n / d : ℕ) : ℝ) :=
      Finset.sum_congr rfl fun d hd => by
        have hdn := (Finset.mem_filter.mp hd).2
        simp only [hDvdR d hdn, hDvdR (n / d) (Nat.div_dvd_of_dvd hdn), ↓reduceIte]
    have hR2 : (∑ r ∈ (Finset.Icc 1 (U * V)).filter (fun r => r ∣ n),
          (∑ d ∈ (Finset.Icc 1 U).filter (fun d => d ∣ r ∧ r / d ≤ V),
            (if IsRoughGt z d then (ArithmeticFunction.moebius d : ℝ) else 0) *
              (if IsRoughGt z (r / d) then ArithmeticFunction.vonMangoldt (r / d) else 0)) *
            (if IsRoughGt z (n / r) then (1 : ℝ) else 0)) =
        ∑ r ∈ (Finset.Icc 1 (U * V)).filter (fun r => r ∣ n),
          ∑ d ∈ (Finset.Icc 1 U).filter (fun d => d ∣ r ∧ r / d ≤ V),
            (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt (r / d) :=
      Finset.sum_congr rfl fun r hr => by
        have hrn := (Finset.mem_filter.mp hr).2
        simp only [hDvdR (n / r) (Nat.div_dvd_of_dvd hrn), ↓reduceIte, mul_one]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hdr := (Finset.mem_filter.mp hd).2.1
        simp only [hDvdR d (hdr.trans hrn), hDvdR (r / d) ((Nat.div_dvd_of_dvd hdr).trans hrn), ↓reduceIte]
    have hR3 : (∑ d ∈ (Finset.Icc (U + 1) n).filter (fun d => d ∣ n),
          ∑ k ∈ (Finset.Icc (V + 1) (n / d)).filter (fun k => k ∣ (n / d)),
            (if IsRoughGt z d then (ArithmeticFunction.moebius d : ℝ) else 0) *
              (if IsRoughGt z k then ArithmeticFunction.vonMangoldt k else 0) *
              (if IsRoughGt z ((n / d) / k) then (1 : ℝ) else 0)) =
        ∑ d ∈ (Finset.Icc (U + 1) n).filter (fun d => d ∣ n),
          ∑ k ∈ (Finset.Icc (V + 1) (n / d)).filter (fun k => k ∣ (n / d)),
            (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt k :=
      Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun k hk => by
        have hdn := (Finset.mem_filter.mp hd).2
        have hknd := (Finset.mem_filter.mp hk).2
        have hndDvd : n / d ∣ n := Nat.div_dvd_of_dvd hdn
        simp only [hDvdR d hdn, hDvdR k (hknd.trans hndDvd),
          hDvdR ((n / d) / k) ((Nat.div_dvd_of_dvd hknd).trans hndDvd), ↓reduceIte, mul_one]
    rw [hR1, hR2, hR3]; exact hBase
  · simp only [hRn, ↓reduceIte]
    have hZ1 : (∑ d ∈ (Finset.Icc 1 U).filter (fun d => d ∣ n),
          (if IsRoughGt z d then (ArithmeticFunction.moebius d : ℝ) else 0) *
            (if IsRoughGt z (n / d) then Real.log ((n / d : ℕ) : ℝ) else 0)) = 0 :=
      Finset.sum_eq_zero fun d hd => by
        have hdn := (Finset.mem_filter.mp hd).2
        by_cases h1 : IsRoughGt z d
        · have h2 : ¬ IsRoughGt z (n / d) := fun h =>
            hRn (Nat.mul_div_cancel' hdn ▸ isRoughGt_mul_iff.mpr ⟨h1, h⟩)
          simp only [h1, h2, ↓reduceIte, mul_zero]
        · simp only [h1, ↓reduceIte, zero_mul]
    have hZ2 : (∑ r ∈ (Finset.Icc 1 (U * V)).filter (fun r => r ∣ n),
          (∑ d ∈ (Finset.Icc 1 U).filter (fun d => d ∣ r ∧ r / d ≤ V),
            (if IsRoughGt z d then (ArithmeticFunction.moebius d : ℝ) else 0) *
              (if IsRoughGt z (r / d) then ArithmeticFunction.vonMangoldt (r / d) else 0)) *
            (if IsRoughGt z (n / r) then (1 : ℝ) else 0)) = 0 :=
      Finset.sum_eq_zero fun r hr => by
        have hrn := (Finset.mem_filter.mp hr).2
        by_cases hnr : IsRoughGt z (n / r)
        · have hNotR : ¬ IsRoughGt z r := fun h =>
            hRn (Nat.mul_div_cancel' hrn ▸ isRoughGt_mul_iff.mpr ⟨h, hnr⟩)
          have hIn0 : (∑ d ∈ (Finset.Icc 1 U).filter (fun d => d ∣ r ∧ r / d ≤ V),
              (if IsRoughGt z d then (ArithmeticFunction.moebius d : ℝ) else 0) *
                (if IsRoughGt z (r / d) then ArithmeticFunction.vonMangoldt (r / d) else 0)) = 0 :=
            Finset.sum_eq_zero fun d hd => by
              have hdr := (Finset.mem_filter.mp hd).2.1
              by_cases h1 : IsRoughGt z d
              · have h2 : ¬ IsRoughGt z (r / d) := fun h =>
                  hNotR (Nat.mul_div_cancel' hdr ▸ isRoughGt_mul_iff.mpr ⟨h1, h⟩)
                simp only [h1, h2, ↓reduceIte, mul_zero]
              · simp only [h1, ↓reduceIte, zero_mul]
          rw [hIn0, zero_mul]
        · simp only [hnr, ↓reduceIte, mul_zero]
    have hZ3 : (∑ d ∈ (Finset.Icc (U + 1) n).filter (fun d => d ∣ n),
          ∑ k ∈ (Finset.Icc (V + 1) (n / d)).filter (fun k => k ∣ (n / d)),
            (if IsRoughGt z d then (ArithmeticFunction.moebius d : ℝ) else 0) *
              (if IsRoughGt z k then ArithmeticFunction.vonMangoldt k else 0) *
              (if IsRoughGt z ((n / d) / k) then (1 : ℝ) else 0)) = 0 :=
      Finset.sum_eq_zero fun d hd => Finset.sum_eq_zero fun k hk => by
        have hdn := (Finset.mem_filter.mp hd).2
        have hknd := (Finset.mem_filter.mp hk).2
        by_cases h1 : IsRoughGt z d
        · by_cases h2 : IsRoughGt z k
          · have h3 : ¬ IsRoughGt z ((n / d) / k) := fun h => by
              have hnd : IsRoughGt z (n / d) := Nat.mul_div_cancel' hknd ▸ isRoughGt_mul_iff.mpr ⟨h2, h⟩
              exact hRn (Nat.mul_div_cancel' hdn ▸ isRoughGt_mul_iff.mpr ⟨h1, hnd⟩)
            simp only [h1, h2, h3, ↓reduceIte, mul_zero]
          · simp only [h1, h2, ↓reduceIte, mul_zero, zero_mul]
        · simp only [h1, ↓reduceIte, zero_mul]
    rw [hZ1, hZ2, hZ3]; ring

lemma Ioc_pow2_eq_biUnion_dyadicIoc {R : ℝ} (hR : 0 ≤ R) (k : ℕ) :
    Finset.Ioc ⌊R⌋₊ ⌊(2 : ℝ) ^ k * R⌋₊ =
      (Finset.range k).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * R)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.range_add_one, Finset.biUnion_insert, ← ih, Finset.union_comm]
    dsimp [dyadicIoc]
    have hEq2 : 2 * ((2 : ℝ) ^ k * R) = (2 : ℝ) ^ (k + 1) * R := by rw [pow_succ]; ring
    rw [hEq2]
    have h1 : ⌊R⌋₊ ≤ ⌊(2 : ℝ) ^ k * R⌋₊ :=
      Nat.floor_mono (by have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num); nlinarith only [this, hR])
    have h2 : ⌊(2 : ℝ) ^ k * R⌋₊ ≤ ⌊(2 : ℝ) ^ (k + 1) * R⌋₊ :=
      Nat.floor_mono (by
        have : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)
        nlinarith only [this, hR])
    exact (Finset.Ioc_union_Ioc_eq_Ioc h1 h2).symm

lemma pairwiseDisjoint_dyadicIoc_pow2 {R : ℝ} (hR : 0 ≤ R) (k : ℕ) :
    Set.PairwiseDisjoint (↑(Finset.range k) : Set ℕ) (fun j => dyadicIoc ((2 : ℝ) ^ j * R)) := by
  intro i _ j _ hij
  rw [Function.onFun, Finset.disjoint_left]
  intro n hi hj
  dsimp [dyadicIoc] at hi hj
  obtain ⟨hi1, hi2⟩ := Finset.mem_Ioc.mp hi
  obtain ⟨hj1, hj2⟩ := Finset.mem_Ioc.mp hj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hstep : 2 * ((2 : ℝ) ^ i * R) ≤ (2 : ℝ) ^ j * R := by
      have : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hlt
      rw [pow_succ] at this; nlinarith only [this, hR]
    have := Nat.floor_mono hstep; omega
  · have hstep : 2 * ((2 : ℝ) ^ j * R) ≤ (2 : ℝ) ^ i * R := by
      have : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ i := pow_le_pow_right₀ (by norm_num) hgt
      rw [pow_succ] at this; nlinarith only [this, hR]
    have := Nat.floor_mono hstep; omega

lemma subproduct_five_cases {D E P L₀ U₀ : ℝ}
    (hD : D ≤ U₀) (hE : E ≤ U₀) (hP : P ≤ U₀)
    (hProd : L₀ ≤ D * E * P) (hSq : L₀ ^ 2 ≤ U₀) (_hL0 : 0 ≤ L₀) (hD0 : 0 ≤ D) (_hE0 : 0 ≤ E) (hP0 : 0 ≤ P) :
    (L₀ ≤ D ∧ D ≤ U₀) ∨
    (L₀ ≤ E ∧ E ≤ U₀) ∨
    (L₀ ≤ P ∧ P ≤ U₀) ∨
    (L₀ ≤ D * E ∧ D * E ≤ U₀) ∨
    (L₀ ≤ D * E * P ∧ D * E * P ≤ U₀) := by
  by_cases h1 : L₀ ≤ D
  · exact Or.inl ⟨h1, hD⟩
  · by_cases h2 : L₀ ≤ E
    · exact Or.inr (Or.inl ⟨h2, hE⟩)
    · by_cases h3 : L₀ ≤ P
      · exact Or.inr (Or.inr (Or.inl ⟨h3, hP⟩))
      · have hDlt : D < L₀ := lt_of_not_ge h1
        have hElt : E < L₀ := lt_of_not_ge h2
        have hPlt : P < L₀ := lt_of_not_ge h3
        by_cases h4 : L₀ ≤ D * E
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, by nlinarith only [hDlt, hElt, hD0, _hE0, _hL0, hSq]⟩)))
        · have hDElt : D * E < L₀ := lt_of_not_ge h4
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hProd, by nlinarith only [hDElt, hPlt, hD0, _hE0, hP0, _hL0, hSq]⟩)))

lemma restrictedConv_mem_Ioc {A₁ A₂ c₁ c₂ : ℝ} (hA1 : 0 ≤ A₁) (hA2 : 0 ≤ A₂)
    {I₁ I₂ : Finset ℕ}
    (hI1 : I₁ ⊆ Finset.Ioc ⌊A₁⌋₊ ⌊c₁ * A₁⌋₊)
    (hI2 : I₂ ⊆ Finset.Ioc ⌊A₂⌋₊ ⌊c₂ * A₂⌋₊)
    {a b : ℕ} (ha : a ∈ I₁) (hb : b ∈ I₂) :
    a * b ∈ Finset.Ioc ⌊A₁ * A₂⌋₊ ⌊(c₁ * c₂) * (A₁ * A₂)⌋₊ := by
  obtain ⟨ha1, ha2⟩ := Finset.mem_Ioc.mp (hI1 ha)
  obtain ⟨hb1, hb2⟩ := Finset.mem_Ioc.mp (hI2 hb)
  have haGt : A₁ < (a : ℝ) := by
    have : (⌊A₁⌋₊ : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast ha1
    linarith [Nat.lt_floor_add_one A₁]
  have hbGt : A₂ < (b : ℝ) := by
    have : (⌊A₂⌋₊ : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hb1
    linarith [Nat.lt_floor_add_one A₂]
  have haLe : (a : ℝ) ≤ c₁ * A₁ := (Nat.cast_le.mpr ha2).trans (Nat.floor_le (by
    by_contra hlt; push Not at hlt
    have : ⌊c₁ * A₁⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
    omega))
  have hbLe : (b : ℝ) ≤ c₂ * A₂ := (Nat.cast_le.mpr hb2).trans (Nat.floor_le (by
    by_contra hlt; push Not at hlt
    have : ⌊c₂ * A₂⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
    omega))
  refine Finset.mem_Ioc.mpr ⟨?_, ?_⟩
  · exact (Nat.floor_lt (mul_nonneg hA1 hA2)).mpr (by
      rw [Nat.cast_mul]; exact mul_lt_mul'' haGt hbGt hA1 hA2)
  · apply Nat.le_floor
    rw [Nat.cast_mul]
    have h1 := mul_le_mul haLe hbLe (Nat.cast_nonneg b) (by linarith)
    linarith only [h1, show (c₁ * A₁) * (c₂ * A₂) = (c₁ * c₂) * (A₁ * A₂) by ring]

lemma sum_mul_eq_sum_restrictedConv {I₁ I₂ J : Finset ℕ} {f₁ f₂ : ℕ → ℂ} {w : ℕ → ℂ}
    (hJ : ∀ a ∈ I₁, ∀ b ∈ I₂, a * b ∈ J) :
    (∑ a ∈ I₁, ∑ b ∈ I₂, f₁ a * f₂ b * w (a * b)) =
      ∑ r ∈ J, restrictedConv I₁ I₂ f₁ f₂ r * w r := by
  dsimp [restrictedConv]
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  symm
  rw [Finset.sum_comm]
  have hSw : (∑ a ∈ I₁, ∑ r ∈ J, ∑ b ∈ I₂, if a * b = r then f₁ a * f₂ b * w r else 0) =
      ∑ a ∈ I₁, ∑ b ∈ I₂, ∑ r ∈ J, if a * b = r then f₁ a * f₂ b * w r else 0 :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hSw]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  simp only [Finset.sum_ite_eq, hJ a ha b hb, ↓reduceIte]

lemma sum_divisors_pow_le_card_pow {m k : ℕ} (hm : 1 ≤ m) (s : Finset ℕ) :
    (∑ q ∈ s.filter (fun q : ℕ => q ∣ m), ((q.divisors.card : ℝ) ^ k)) ≤
      ((m.divisors.card : ℝ) ^ (k + 1)) := by
  have hm0 : m ≠ 0 := by omega
  have hSub : s.filter (fun q : ℕ => q ∣ m) ⊆ m.divisors := by
    intro q hq
    exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hq).2, hm0⟩
  calc
    (∑ q ∈ s.filter (fun q : ℕ => q ∣ m), ((q.divisors.card : ℝ) ^ k))
        ≤ ∑ q ∈ s.filter (fun q : ℕ => q ∣ m), ((m.divisors.card : ℝ) ^ k) := by
          refine Finset.sum_le_sum fun q hq => ?_
          have hdvd : q ∣ m := (Finset.mem_filter.mp hq).2
          have hDivSub : q.divisors ⊆ m.divisors := Nat.divisors_subset_of_dvd hm0 hdvd
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (Finset.card_le_card hDivSub)) k
    _ = ((s.filter (fun q : ℕ => q ∣ m)).card : ℝ) * ((m.divisors.card : ℝ) ^ k) := by simp
    _ ≤ (m.divisors.card : ℝ) * ((m.divisors.card : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hSub)) (by positivity)
    _ = (m.divisors.card : ℝ) ^ (k + 1) := by rw [pow_succ']

lemma sum_dyadicIoc_tau_pow_div_totient_le (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : ℝ), 1 ≤ Q →
      (∑ q ∈ dyadicIoc Q, ((q.divisors.card : ℝ) ^ k) / (Nat.totient q : ℝ)) ≤
        C * (Real.log (max Q 3)) ^ (2 ^ k + 1) := by
  refine ⟨2 * (3:ℝ)^(2^k+1),by positivity,?_⟩
  intro Q hQ
  have hf : 1 ≤ ⌊2*Q⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hs : dyadicIoc Q ⊆ Icc 1 ⌊2*Q⌋₊ := by
    intro n hn
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hn
    exact mem_Icc.mpr ⟨by omega,h₂⟩
  apply (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans
  apply (sum_divisors_pow_div_totient_le k _ hf).trans
  have hlog : 1 ≤ Real.log (max Q 3) := by
    have he := Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ max Q 3 by
      linarith [Real.exp_one_lt_d9,le_max_right Q 3])
    rwa [Real.log_exp] at he
  have hf' : (1:ℝ) ≤ ⌊2*Q⌋₊ := by exact_mod_cast hf
  have hh := Real.log_le_log (by linarith : (0:ℝ) < ⌊2*Q⌋₊)
    ((Nat.floor_le (by linarith : 0 ≤ 2*Q)).trans
      (show 2*Q ≤ 2*max Q 3 from mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)))
  rw [Real.log_mul (by norm_num) (by linarith [le_max_right Q 3])] at hh
  rw [mul_assoc,←mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (add_nonneg zero_le_one (Real.log_nonneg hf')) (by linarith [Real.log_two_lt_d9]) _) (by norm_num)

lemma norm_apWeightC_le (a : ℤ) (q n : ℕ) :
    ‖apWeightC a q n‖ ≤
      (if ((q : ℤ) ∣ ((n : ℤ) - a)) then (1 : ℝ) else 0) + (1 : ℝ) / (Nat.totient q : ℝ) := by
  exact norm_ap a q n

lemma sum_tau_pow_apC_le (k : ℕ) (a : ℤ) (X : ℕ) (Q : ℝ) (f : ℕ → ℂ) :
    (∑ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
      ((q.divisors.card : ℝ) ^ k) * ‖∑ n ∈ Finset.Icc 1 X, f n * apWeightC a q n‖) ≤
    (∑ n ∈ Finset.Icc 1 X,
      if (n : ℤ) = a then ‖f n‖ * (∑ q ∈ dyadicIoc Q, ((q.divisors.card : ℝ) ^ k))
      else ‖f n‖ * ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ (k + 1))) +
    (∑ q ∈ dyadicIoc Q, ((q.divisors.card : ℝ) ^ k) / (Nat.totient q : ℝ)) *
      (∑ n ∈ Finset.Icc 1 X, ‖f n‖) := by
  have hEachQ : ∀ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
      ((q.divisors.card : ℝ) ^ k) * ‖∑ n ∈ Finset.Icc 1 X, f n * apWeightC a q n‖ ≤
      (∑ n ∈ Finset.Icc 1 X,
        (if ((q : ℤ) ∣ ((n : ℤ) - a)) then ((q.divisors.card : ℝ) ^ k) * ‖f n‖ else 0)) +
      (((q.divisors.card : ℝ) ^ k) / (Nat.totient q : ℝ)) * (∑ n ∈ Finset.Icc 1 X, ‖f n‖) := by
    intro q _
    have htri : ‖∑ n ∈ Finset.Icc 1 X, f n * apWeightC a q n‖ ≤
        (∑ n ∈ Finset.Icc 1 X, if ((q : ℤ) ∣ ((n : ℤ) - a)) then ‖f n‖ else 0) +
        ((1 : ℝ) / (Nat.totient q : ℝ)) * (∑ n ∈ Finset.Icc 1 X, ‖f n‖) := by
      calc
        ‖∑ n ∈ Finset.Icc 1 X, f n * apWeightC a q n‖
            ≤ ∑ n ∈ Finset.Icc 1 X, ‖f n * apWeightC a q n‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.Icc 1 X,
              ((if ((q : ℤ) ∣ ((n : ℤ) - a)) then ‖f n‖ else 0) +
               ((1 : ℝ) / (Nat.totient q : ℝ)) * ‖f n‖) := by
          refine Finset.sum_le_sum fun n _ => ?_
          rw [norm_mul]
          have hle := mul_le_mul_of_nonneg_left (norm_apWeightC_le a q n) (norm_nonneg (f n))
          split_ifs at hle ⊢ <;> linarith
        _ = (∑ n ∈ Finset.Icc 1 X, if ((q : ℤ) ∣ ((n : ℤ) - a)) then ‖f n‖ else 0) +
            ((1 : ℝ) / (Nat.totient q : ℝ)) * (∑ n ∈ Finset.Icc 1 X, ‖f n‖) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
    have hmul := mul_le_mul_of_nonneg_left htri (by positivity : (0 : ℝ) ≤ (q.divisors.card : ℝ) ^ k)
    rw [mul_add, Finset.mul_sum] at hmul
    have h1 : (∑ n ∈ Finset.Icc 1 X,
        ((q.divisors.card : ℝ) ^ k) * (if ((q : ℤ) ∣ ((n : ℤ) - a)) then ‖f n‖ else 0)) =
        ∑ n ∈ Finset.Icc 1 X,
          if ((q : ℤ) ∣ ((n : ℤ) - a)) then ((q.divisors.card : ℝ) ^ k) * ‖f n‖ else 0 := by
      refine Finset.sum_congr rfl fun n _ => ?_
      split_ifs <;> ring
    have h2 : ((q.divisors.card : ℝ) ^ k) * (((1 : ℝ) / (Nat.totient q : ℝ)) * (∑ n ∈ Finset.Icc 1 X, ‖f n‖)) =
        (((q.divisors.card : ℝ) ^ k) / (Nat.totient q : ℝ)) * (∑ n ∈ Finset.Icc 1 X, ‖f n‖) := by ring
    linarith [hmul, h1, h2]
  have hSum := (Finset.sum_le_sum hEachQ)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at hSum
  have hPart1 :
      (∑ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
        ∑ n ∈ Finset.Icc 1 X,
          if ((q : ℤ) ∣ ((n : ℤ) - a)) then ((q.divisors.card : ℝ) ^ k) * ‖f n‖ else 0) ≤
      ∑ n ∈ Finset.Icc 1 X,
        if (n : ℤ) = a then ‖f n‖ * (∑ q ∈ dyadicIoc Q, ((q.divisors.card : ℝ) ^ k))
        else ‖f n‖ * ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ (k + 1)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun n _ => ?_
    by_cases hna : (n : ℤ) = a
    · simp only [hna, ite_true]
      calc
        (∑ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
            if ((q : ℤ) ∣ (a - a)) then ((q.divisors.card : ℝ) ^ k) * ‖f n‖ else 0)
            ≤ ∑ q ∈ dyadicIoc Q, ((q.divisors.card : ℝ) ^ k) * ‖f n‖ := by
          refine (Finset.sum_le_sum fun q _ => ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity))
          split_ifs
          · exact le_refl _
          · positivity
        _ = ‖f n‖ * (∑ q ∈ dyadicIoc Q, ((q.divisors.card : ℝ) ^ k)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => mul_comm _ _
    · simp only [hna, ite_false]
      let m : ℕ := ((n : ℤ) - a).natAbs
      have hm1 : 1 ≤ m := by dsimp [m]; omega
      have hDvdIff : ∀ q : ℕ, ((q : ℤ) ∣ ((n : ℤ) - a)) ↔ q ∣ m := fun q => Int.natCast_dvd
      calc
        (∑ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
            if ((q : ℤ) ∣ ((n : ℤ) - a)) then ((q.divisors.card : ℝ) ^ k) * ‖f n‖ else 0)
            = ∑ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
                if (q ∣ m) then ((q.divisors.card : ℝ) ^ k) * ‖f n‖ else 0 :=
          Finset.sum_congr rfl fun q _ => by simp only [hDvdIff]
        _ ≤ ∑ q ∈ dyadicIoc Q,
                if (q ∣ m) then ((q.divisors.card : ℝ) ^ k) * ‖f n‖ else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => by split_ifs <;> positivity)
        _ = ‖f n‖ * (∑ q ∈ (dyadicIoc Q).filter (fun q : ℕ => q ∣ m), ((q.divisors.card : ℝ) ^ k)) := by
          rw [← Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ => mul_comm _ _
        _ ≤ ‖f n‖ * ((m.divisors.card : ℝ) ^ (k + 1)) :=
          mul_le_mul_of_nonneg_left (sum_divisors_pow_le_card_pow hm1 (dyadicIoc Q)) (norm_nonneg _)
  have hPart2 :
      (∑ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
        ((q.divisors.card : ℝ) ^ k) / (Nat.totient q : ℝ)) * (∑ n ∈ Finset.Icc 1 X, ‖f n‖) ≤
      (∑ q ∈ dyadicIoc Q, ((q.divisors.card : ℝ) ^ k) / (Nat.totient q : ℝ)) * (∑ n ∈ Finset.Icc 1 X, ‖f n‖) :=
    mul_le_mul_of_nonneg_right
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity))
      (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  linarith [hSum, hPart1, hPart2]

lemma q1q2_sum_le_two_dyadic_single_q (a : ℤ) {Q₁ Q₂ : ℝ} (hQ1 : 1 ≤ Q₁) (hQ2 : 1 ≤ Q₂)
    (g : ℕ → ℝ) (hg0 : ∀ q, 0 ≤ g q) :
    (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q : ℕ => Nat.Coprime q a.natAbs), g (q₁ * q₂)) ≤
    (∑ q ∈ (dyadicIoc (Q₁ * Q₂)).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
      (q.divisors.card : ℝ) * g q) +
    (∑ q ∈ (dyadicIoc (2 * Q₁ * Q₂)).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
      (q.divisors.card : ℝ) * g q) := by
  let S₁ := (dyadicIoc Q₁).filter (fun q : ℕ => Nat.Coprime q a.natAbs)
  let S₂ := (dyadicIoc Q₂).filter (fun q : ℕ => Nat.Coprime q a.natAbs)
  let D₁ := (dyadicIoc (Q₁ * Q₂)).filter (fun q : ℕ => Nat.Coprime q a.natAbs)
  let D₂ := (dyadicIoc (2 * Q₁ * Q₂)).filter (fun q : ℕ => Nat.Coprime q a.natAbs)
  have hMaps : ∀ p ∈ S₁ ×ˢ S₂, p.1 * p.2 ∈ D₁ ∪ D₂ := by
    rintro ⟨q₁, q₂⟩ hp
    obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hp
    obtain ⟨hq1I, hc1⟩ := Finset.mem_filter.mp hq1
    obtain ⟨hq2I, hc2⟩ := Finset.mem_filter.mp hq2
    obtain ⟨hq1Lo, hq1Hi⟩ := Finset.mem_Ioc.mp hq1I
    obtain ⟨hq2Lo, hq2Hi⟩ := Finset.mem_Ioc.mp hq2I
    have hq1Gt : Q₁ < (q₁ : ℝ) := by
      have : (⌊Q₁⌋₊ : ℝ) + 1 ≤ (q₁ : ℝ) := by exact_mod_cast hq1Lo
      linarith [Nat.lt_floor_add_one Q₁]
    have hq2Gt : Q₂ < (q₂ : ℝ) := by
      have : (⌊Q₂⌋₊ : ℝ) + 1 ≤ (q₂ : ℝ) := by exact_mod_cast hq2Lo
      linarith [Nat.lt_floor_add_one Q₂]
    have hq1Le : (q₁ : ℝ) ≤ 2 * Q₁ := (Nat.cast_le.mpr hq1Hi).trans (Nat.floor_le (by positivity))
    have hq2Le : (q₂ : ℝ) ≤ 2 * Q₂ := (Nat.cast_le.mpr hq2Hi).trans (Nat.floor_le (by positivity))
    have hProdGt : Q₁ * Q₂ < ((q₁ * q₂ : ℕ) : ℝ) := by
      rw [Nat.cast_mul]; exact mul_lt_mul'' hq1Gt hq2Gt (by linarith) (by linarith)
    have hProdLe : ((q₁ * q₂ : ℕ) : ℝ) ≤ 4 * Q₁ * Q₂ := by
      rw [Nat.cast_mul]; nlinarith [hq1Le, hq2Le, hQ1, hQ2]
    have hFlGt : ⌊Q₁ * Q₂⌋₊ < q₁ * q₂ := Nat.floor_lt (by positivity) |>.mpr hProdGt
    have hFlHi : q₁ * q₂ ≤ ⌊2 * (2 * Q₁ * Q₂)⌋₊ := Nat.le_floor (by linarith)
    have hcop : Nat.Coprime (q₁ * q₂) a.natAbs := hc1.mul_left hc2
    rw [Finset.mem_union]
    by_cases hmid : q₁ * q₂ ≤ ⌊2 * (Q₁ * Q₂)⌋₊
    · left; exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hFlGt, hmid⟩, hcop⟩
    · right
      have hgt2 : ⌊2 * Q₁ * Q₂⌋₊ < q₁ * q₂ := by
        have hEq : 2 * (Q₁ * Q₂) = 2 * Q₁ * Q₂ := by ring
        rw [hEq] at hmid; omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hgt2, hFlHi⟩, hcop⟩
  have hFib : (∑ q₁ ∈ S₁, ∑ q₂ ∈ S₂, g (q₁ * q₂)) =
      ∑ q ∈ D₁ ∪ D₂, (((S₁ ×ˢ S₂).filter (fun p => p.1 * p.2 = q)).card : ℝ) * g q := by
    rw [← Finset.sum_product']
    rw [← Finset.sum_fiberwise_of_maps_to hMaps (f := fun p : ℕ × ℕ => g (p.1 * p.2))]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hConst : ∀ p ∈ (S₁ ×ˢ S₂).filter (fun p => p.1 * p.2 = q), g (p.1 * p.2) = g q := by
      intro p hp; rw [(Finset.mem_filter.mp hp).2]
    rw [Finset.sum_congr rfl hConst, Finset.sum_const, nsmul_eq_mul]
  have hCardFib : ∀ q ∈ D₁ ∪ D₂,
      (((S₁ ×ˢ S₂).filter (fun p => p.1 * p.2 = q)).card : ℝ) ≤ (q.divisors.card : ℝ) := by
    intro q hq
    have hq0 : q ≠ 0 := by
      rcases Finset.mem_union.mp hq with h1 | h2
      · have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h1).1).1; omega
      · have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1; omega
    have hInj : Set.InjOn (fun p : ℕ × ℕ => p.1) (((S₁ ×ˢ S₂).filter (fun p => p.1 * p.2 = q)) : Set (ℕ × ℕ)) := by
      rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 ha
      dsimp only at ha
      have he1 : a₁ * b₁ = q := (Finset.mem_filter.mp h1).2
      have he2 : a₂ * b₂ = q := (Finset.mem_filter.mp h2).2
      subst ha
      have ha0 : a₁ ≠ 0 := fun h => by rw [h, zero_mul] at he1; exact hq0 he1.symm
      exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero ha0) (he1.trans he2.symm))
    have hSub : ((S₁ ×ˢ S₂).filter (fun p => p.1 * p.2 = q)).image Prod.fst ⊆ q.divisors := by
      intro d hd
      obtain ⟨⟨a₁, b₁⟩, hp, rfl⟩ := Finset.mem_image.mp hd
      have he : a₁ * b₁ = q := (Finset.mem_filter.mp hp).2
      exact Nat.mem_divisors.mpr ⟨⟨b₁, he.symm⟩, hq0⟩
    have hc : ((S₁ ×ˢ S₂).filter (fun p => p.1 * p.2 = q)).card ≤ q.divisors.card := by
      rw [← Finset.card_image_of_injOn hInj]
      exact Finset.card_le_card hSub
    exact_mod_cast hc
  have hDisj : Disjoint D₁ D₂ := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    have hi1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h1).1).2
    have lo2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
    have hEq : 2 * (Q₁ * Q₂) = 2 * Q₁ * Q₂ := by ring
    rw [hEq] at hi1; omega
  rw [hFib]
  calc
    (∑ q ∈ D₁ ∪ D₂, (((S₁ ×ˢ S₂).filter (fun p => p.1 * p.2 = q)).card : ℝ) * g q)
        ≤ ∑ q ∈ D₁ ∪ D₂, (q.divisors.card : ℝ) * g q :=
      Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_right (hCardFib q hq) (hg0 q)
    _ = (∑ q ∈ D₁, (q.divisors.card : ℝ) * g q) + (∑ q ∈ D₂, (q.divisors.card : ℝ) * g q) :=
      Finset.sum_union hDisj

lemma sum_tau_mul_le_sqrt (S : Finset ℕ) (g : ℕ → ℝ) (hg0 : ∀ q ∈ S, 0 ≤ g q) :
    (∑ q ∈ S, (q.divisors.card : ℝ) * g q) ≤
      Real.sqrt (∑ q ∈ S, ((q.divisors.card : ℝ) ^ 2) * g q) * Real.sqrt (∑ q ∈ S, g q) := by
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun q => (q.divisors.card : ℝ) * Real.sqrt (g q))
    (fun q => Real.sqrt (g q))
  have hL : (∑ q ∈ S, (q.divisors.card : ℝ) * Real.sqrt (g q) * Real.sqrt (g q)) =
      ∑ q ∈ S, (q.divisors.card : ℝ) * g q := by
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [mul_assoc, Real.mul_self_sqrt (hg0 q hq)]
  have hR1 : (∑ q ∈ S, ((q.divisors.card : ℝ) * Real.sqrt (g q)) ^ 2) =
      ∑ q ∈ S, ((q.divisors.card : ℝ) ^ 2) * g q := by
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [mul_pow, Real.sq_sqrt (hg0 q hq)]
  have hR2 : (∑ q ∈ S, (Real.sqrt (g q)) ^ 2) = ∑ q ∈ S, g q :=
    Finset.sum_congr rfl fun q hq => Real.sq_sqrt (hg0 q hq)
  rw [hL, hR1, hR2] at hCS
  have hSumNn : 0 ≤ ∑ q ∈ S, (q.divisors.card : ℝ) * g q :=
    Finset.sum_nonneg fun q hq => mul_nonneg (Nat.cast_nonneg _) (hg0 q hq)
  have h1Nn : 0 ≤ ∑ q ∈ S, ((q.divisors.card : ℝ) ^ 2) * g q :=
    Finset.sum_nonneg fun q hq => mul_nonneg (by positivity) (hg0 q hq)
  rw [← Real.sqrt_mul h1Nn]
  exact Real.le_sqrt_of_sq_le hCS

set_option maxHeartbeats 1800000 in
lemma smallSets_tuple_apC_le {ι : Type*} (k B₀ r : ℕ) (a : ℤ) (X : ℕ) (_hX : 3 ≤ X)
    (Q : ℝ) (All Bad : Finset ι) (hBad : Bad ⊆ All)
    (prod : ι → ℕ) (hProd : ∀ t ∈ All, 1 ≤ prod t ∧ prod t ≤ X)
    (α : ι → ℂ) (hα : ∀ t ∈ All, ‖α t‖ ≤ ((prod t).divisors.card : ℝ) ^ B₀)
    (hFib : ∀ n ∈ Finset.Icc 1 X, (All.filter (fun t => prod t = n)).card ≤ n.divisors.card ^ r) :
    (∑ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
      ((q.divisors.card : ℝ) ^ k) * ‖∑ t ∈ Bad, α t * apWeightC a q (prod t)‖) ≤
    (if 1 ≤ a ∧ a.natAbs ≤ X then
        ((a.natAbs.divisors.card : ℝ) ^ (B₀ + r)) * (∑ q ∈ dyadicIoc Q, ((q.divisors.card : ℝ) ^ k))
      else 0) +
    Real.sqrt (Bad.card : ℝ) *
      (Real.sqrt (Real.sqrt (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ (4 * B₀ + 2 * r)))) *
       Real.sqrt (Real.sqrt (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
         ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ (4 * (k + 1))))) +
       (∑ q ∈ dyadicIoc Q, ((q.divisors.card : ℝ) ^ k) / (Nat.totient q : ℝ)) *
         Real.sqrt (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ (2 * B₀ + r)))) := by

  let f : ℕ → ℂ := fun n => ∑ t ∈ Bad.filter (fun t => prod t = n), α t
  have hPush : ∀ q : ℕ, (∑ t ∈ Bad, α t * apWeightC a q (prod t)) =
      ∑ n ∈ Finset.Icc 1 X, f n * apWeightC a q n := by
    intro q
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.Icc 1 X) (g := prod)
      (fun t ht => Finset.mem_Icc.mpr (hProd t (hBad ht)))]
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp [f]; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).2]
  simp_rw [hPush]
  refine (sum_tau_pow_apC_le k a X Q f).trans ?_

  have hFnLe : ∀ n : ℕ, ‖f n‖ ≤ ∑ t ∈ Bad.filter (fun t => prod t = n), ‖α t‖ :=
    fun n => norm_sum_le _ _

  have hFirstSplit :
      (∑ n ∈ Finset.Icc 1 X,
        if (n : ℤ) = a then ‖f n‖ * (∑ q ∈ dyadicIoc Q, ((q.divisors.card : ℝ) ^ k))
        else ‖f n‖ * ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ (k + 1))) ≤
      (if 1 ≤ a ∧ a.natAbs ≤ X then
          ((a.natAbs.divisors.card : ℝ) ^ (B₀ + r)) * (∑ q ∈ dyadicIoc Q, ((q.divisors.card : ℝ) ^ k))
        else 0) +
      (∑ t ∈ Bad.filter (fun t => (prod t : ℤ) ≠ a),
        ‖α t‖ * ((((prod t : ℤ) - a).natAbs.divisors.card : ℝ) ^ (k + 1))) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 X) (fun n : ℕ => (n : ℤ) = a)]
    refine add_le_add ?_ ?_
    · by_cases haIn : 1 ≤ a ∧ a.natAbs ≤ X
      · simp only [haIn, and_self, ite_true]
        have hFiltEq : (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) = a) = {a.natAbs} := by
          ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]; omega
        rw [hFiltEq, Finset.sum_singleton]
        have haEq : (a.natAbs : ℤ) = a := by omega
        simp only [haEq, ite_true]
        refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => by positivity)
        have haMem : a.natAbs ∈ Finset.Icc 1 X := Finset.mem_Icc.mpr ⟨by omega, haIn.2⟩
        calc
          ‖f a.natAbs‖ ≤ ∑ t ∈ Bad.filter (fun t => prod t = a.natAbs), ‖α t‖ := hFnLe a.natAbs
          _ ≤ ∑ _t ∈ Bad.filter (fun t => prod t = a.natAbs), ((a.natAbs.divisors.card : ℝ) ^ B₀) := by
            refine Finset.sum_le_sum fun t ht => ?_
            have h1 := hα t (hBad (Finset.mem_filter.mp ht).1)
            rwa [(Finset.mem_filter.mp ht).2] at h1
          _ = ((Bad.filter (fun t => prod t = a.natAbs)).card : ℝ) * ((a.natAbs.divisors.card : ℝ) ^ B₀) := by simp
          _ ≤ ((All.filter (fun t => prod t = a.natAbs)).card : ℝ) * ((a.natAbs.divisors.card : ℝ) ^ B₀) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ hBad))) (by positivity)
          _ ≤ ((a.natAbs.divisors.card : ℝ) ^ r) * ((a.natAbs.divisors.card : ℝ) ^ B₀) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hFib a.natAbs haMem) (by positivity)
          _ = (a.natAbs.divisors.card : ℝ) ^ (B₀ + r) := by rw [pow_add, mul_comm]
      · simp only [haIn, ite_false]
        have hEmpty : (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) = a) = ∅ := by
          ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
        rw [hEmpty]; simp
    · have hPull : (∑ t ∈ Bad.filter (fun t => (prod t : ℤ) ≠ a),
          ‖α t‖ * ((((prod t : ℤ) - a).natAbs.divisors.card : ℝ) ^ (k + 1))) =
        ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => ¬ (n : ℤ) = a),
          (∑ t ∈ Bad.filter (fun t => prod t = n), ‖α t‖) *
            ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ (k + 1)) := by
        rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.Icc 1 X).filter (fun n : ℕ => ¬ (n : ℤ) = a))
          (g := prod) (fun t ht => Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr (hProd t (hBad (Finset.mem_filter.mp ht).1)), (Finset.mem_filter.mp ht).2⟩)]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hna : ¬ (n : ℤ) = a := (Finset.mem_filter.mp hn).2
        have hFilt : (Bad.filter (fun t => (prod t : ℤ) ≠ a)).filter (fun t => prod t = n) =
            Bad.filter (fun t => prod t = n) := by
          ext t; simp only [Finset.mem_filter]; constructor
          · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by rw [h2]; exact hna⟩, h2⟩
        rw [hFilt, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).2]
      rw [hPull]
      refine Finset.sum_le_sum fun n hn => ?_
      have hna : ¬ (n : ℤ) = a := (Finset.mem_filter.mp hn).2
      simp only [hna, ite_false]
      exact mul_le_mul_of_nonneg_right (hFnLe n) (by positivity)

  have hCS1 : (∑ t ∈ Bad.filter (fun t => (prod t : ℤ) ≠ a),
        ‖α t‖ * ((((prod t : ℤ) - a).natAbs.divisors.card : ℝ) ^ (k + 1))) ≤
      Real.sqrt (Bad.card : ℝ) *
        (Real.sqrt (Real.sqrt (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ (4 * B₀ + 2 * r)))) *
         Real.sqrt (Real.sqrt (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
           ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ (4 * (k + 1)))))) := by
    let BadNe := Bad.filter (fun t => (prod t : ℤ) ≠ a)
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq BadNe (fun _ => (1 : ℝ))
      (fun t => ‖α t‖ * ((((prod t : ℤ) - a).natAbs.divisors.card : ℝ) ^ (k + 1)))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    have hSumSq :
        (∑ t ∈ BadNe, (‖α t‖ * ((((prod t : ℤ) - a).natAbs.divisors.card : ℝ) ^ (k + 1))) ^ 2) ≤
        ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
          ((n.divisors.card : ℝ) ^ (2 * B₀ + r)) *
            ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ (2 * (k + 1))) := by
      have hFib2 :
          (∑ t ∈ BadNe, (‖α t‖ * ((((prod t : ℤ) - a).natAbs.divisors.card : ℝ) ^ (k + 1))) ^ 2) =
          ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
            ∑ t ∈ BadNe.filter (fun t => prod t = n),
              (‖α t‖ * ((((prod t : ℤ) - a).natAbs.divisors.card : ℝ) ^ (k + 1))) ^ 2 :=
        (Finset.sum_fiberwise_of_maps_to (t := (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a))
          (g := prod) (fun t ht => Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr (hProd t (hBad (Finset.mem_filter.mp ht).1)), (Finset.mem_filter.mp ht).2⟩)
          (fun t => (‖α t‖ * ((((prod t : ℤ) - a).natAbs.divisors.card : ℝ) ^ (k + 1))) ^ 2)).symm
      rw [hFib2]
      refine Finset.sum_le_sum fun n hn => ?_
      have hnI := (Finset.mem_filter.mp hn).1
      calc
        (∑ t ∈ BadNe.filter (fun t => prod t = n),
            (‖α t‖ * ((((prod t : ℤ) - a).natAbs.divisors.card : ℝ) ^ (k + 1))) ^ 2)
            ≤ ∑ _t ∈ BadNe.filter (fun t => prod t = n),
                (((n.divisors.card : ℝ) ^ (2 * B₀)) * ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ (2 * (k + 1)))) := by
          refine Finset.sum_le_sum fun t ht => ?_
          have hpt : prod t = n := (Finset.mem_filter.mp ht).2
          have htAll : t ∈ All := hBad (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
          rw [mul_pow, ← pow_mul, hpt]
          have hnorm : ‖α t‖ ^ 2 ≤ (n.divisors.card : ℝ) ^ (2 * B₀) := by
            have := pow_le_pow_left₀ (norm_nonneg _) (hpt ▸ hα t htAll) 2
            rwa [← pow_mul, mul_comm B₀ 2] at this
          rw [mul_comm (k + 1) 2]
          exact mul_le_mul_of_nonneg_right hnorm (by positivity)
        _ = ((BadNe.filter (fun t => prod t = n)).card : ℝ) *
              (((n.divisors.card : ℝ) ^ (2 * B₀)) * ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ (2 * (k + 1)))) := by simp
        _ ≤ ((All.filter (fun t => prod t = n)).card : ℝ) *
              (((n.divisors.card : ℝ) ^ (2 * B₀)) * ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ (2 * (k + 1)))) := by
          refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card ?_)) (by positivity)
          intro t ht
          exact Finset.mem_filter.mpr ⟨hBad (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1, (Finset.mem_filter.mp ht).2⟩
        _ ≤ ((n.divisors.card : ℝ) ^ r) *
              (((n.divisors.card : ℝ) ^ (2 * B₀)) * ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ (2 * (k + 1)))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hFib n hnI) (by positivity)
        _ = ((n.divisors.card : ℝ) ^ (2 * B₀ + r)) *
              ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ (2 * (k + 1))) := by
          rw [pow_add]; ring
    have hCS2 := Finset.sum_mul_sq_le_sq_mul_sq ((Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a))
      (fun n => (n.divisors.card : ℝ) ^ (2 * B₀ + r))
      (fun n => (((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ (2 * (k + 1)))
    have hA1 : (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
          ((n.divisors.card : ℝ) ^ (2 * B₀ + r)) ^ 2) ≤
        ∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ (4 * B₀ + 2 * r)) := by
      calc
        _ = ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
              ((n.divisors.card : ℝ) ^ (4 * B₀ + 2 * r)) := by
          refine Finset.sum_congr rfl fun n _ => by rw [← pow_mul]; congr 1; ring
        _ ≤ ∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ (4 * B₀ + 2 * r)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
    have hA2 : (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
          ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ (2 * (k + 1))) ^ 2) =
        ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
          ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ (4 * (k + 1))) := by
      refine Finset.sum_congr rfl fun n _ => by rw [← pow_mul]; congr 1; ring
    have hSqrtMid :
        (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
          ((n.divisors.card : ℝ) ^ (2 * B₀ + r)) *
            ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ (2 * (k + 1)))) ≤
        Real.sqrt (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ (4 * B₀ + 2 * r))) *
        Real.sqrt (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
          ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ (4 * (k + 1)))) := by
      rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => by positivity)]
      refine Real.le_sqrt_of_sq_le (hCS2.trans ?_)
      rw [hA2]
      exact mul_le_mul_of_nonneg_right hA1 (Finset.sum_nonneg fun _ _ => by positivity)
    have hBadCard : (BadNe.card : ℝ) ≤ (Bad.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
    have hComb : (∑ t ∈ BadNe, ‖α t‖ * ((((prod t : ℤ) - a).natAbs.divisors.card : ℝ) ^ (k + 1))) ^ 2 ≤
        (Bad.card : ℝ) *
          (Real.sqrt (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ (4 * B₀ + 2 * r))) *
           Real.sqrt (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
             ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ (4 * (k + 1))))) :=
      h1.trans (mul_le_mul hBadCard (hSumSq.trans hSqrtMid)
        (Finset.sum_nonneg fun _ _ => by positivity) (Nat.cast_nonneg _))
    have hFin := Real.le_sqrt_of_sq_le hComb
    rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_mul (Real.sqrt_nonneg _)] at hFin
    exact hFin

  have hCS3 : (∑ n ∈ Finset.Icc 1 X, ‖f n‖) ≤
      Real.sqrt (Bad.card : ℝ) *
        Real.sqrt (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ (2 * B₀ + r))) := by
    have hL : (∑ n ∈ Finset.Icc 1 X, ‖f n‖) ≤ ∑ t ∈ Bad, ‖α t‖ := by
      calc
        (∑ n ∈ Finset.Icc 1 X, ‖f n‖)
            ≤ ∑ n ∈ Finset.Icc 1 X, ∑ t ∈ Bad.filter (fun t => prod t = n), ‖α t‖ :=
          Finset.sum_le_sum fun n _ => hFnLe n
        _ = ∑ t ∈ Bad, ‖α t‖ :=
          Finset.sum_fiberwise_of_maps_to (t := Finset.Icc 1 X) (g := prod)
            (fun t ht => Finset.mem_Icc.mpr (hProd t (hBad ht))) (fun t => ‖α t‖)
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Bad (fun _ => (1 : ℝ)) (fun t => ‖α t‖)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    have hSq : (∑ t ∈ Bad, ‖α t‖ ^ 2) ≤ ∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ (2 * B₀ + r)) := by
      rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.Icc 1 X) (g := prod)
        (fun t ht => Finset.mem_Icc.mpr (hProd t (hBad ht)))]
      refine Finset.sum_le_sum fun n hn => ?_
      calc
        (∑ t ∈ Bad.filter (fun t => prod t = n), ‖α t‖ ^ 2)
            ≤ ∑ _t ∈ Bad.filter (fun t => prod t = n), ((n.divisors.card : ℝ) ^ (2 * B₀)) := by
          refine Finset.sum_le_sum fun t ht => ?_
          have hpt : prod t = n := (Finset.mem_filter.mp ht).2
          have := pow_le_pow_left₀ (norm_nonneg _) (hpt ▸ hα t (hBad (Finset.mem_filter.mp ht).1)) 2
          rwa [← pow_mul, mul_comm B₀ 2] at this
        _ = ((Bad.filter (fun t => prod t = n)).card : ℝ) * ((n.divisors.card : ℝ) ^ (2 * B₀)) := by simp
        _ ≤ ((All.filter (fun t => prod t = n)).card : ℝ) * ((n.divisors.card : ℝ) ^ (2 * B₀)) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ hBad))) (by positivity)
        _ ≤ ((n.divisors.card : ℝ) ^ r) * ((n.divisors.card : ℝ) ^ (2 * B₀)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hFib n hn) (by positivity)
        _ = (n.divisors.card : ℝ) ^ (2 * B₀ + r) := by rw [pow_add, mul_comm]
    have hFin := Real.le_sqrt_of_sq_le (h1.trans (mul_le_mul_of_nonneg_left hSq (Nat.cast_nonneg _)))
    rw [Real.sqrt_mul (Nat.cast_nonneg _)] at hFin
    exact hL.trans hFin
  have hPhiNn : 0 ≤ ∑ q ∈ dyadicIoc Q, ((q.divisors.card : ℝ) ^ k) / (Nat.totient q : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hTerm2 := mul_le_mul_of_nonneg_left hCS3 hPhiNn
  linarith [hFirstSplit, hCS1, hTerm2]

end
end MaynardReduction.TypePrep
