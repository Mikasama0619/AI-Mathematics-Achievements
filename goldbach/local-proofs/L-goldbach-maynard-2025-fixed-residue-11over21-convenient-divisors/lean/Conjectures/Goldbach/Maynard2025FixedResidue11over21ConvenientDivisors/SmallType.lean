import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.SmallEngine

/- Five-factor Type II with the two possible boundary conventions.
Adapted finite combinatorics from Meredith2328, Goldbach commit
10ed3398bc0117481174ea2782e043bb1e15d31a, SmallTypeIIPart1,
SmallTypeIIPart2 and SmallTypeII. The local proof uses private AP
weights, the unconditional rough SW windows and the private two-scale
dispersion statements. -/
namespace MaynardReduction.TypePrep
open Finset Filter TripleBoxes TripleDispersion TripleBDH RoughWindows
open scoped BigOperators Classical
noncomputable section

private lemma restrictedConv_comm (I₁ I₂ : Finset ℕ) (f₁ f₂ : ℕ → ℂ) :
    restrictedConv I₁ I₂ f₁ f₂ = restrictedConv I₂ I₁ f₂ f₁ := by
  funext r
  dsimp [restrictedConv]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  rw [Nat.mul_comm a b, mul_comm (f₁ a) (f₂ b)]

private lemma sum_three_eq_sum_restrictedConv
    {I₁ I₂ I₃ J₂₃ J₁₂₃ : Finset ℕ} {f₁ f₂ f₃ : ℕ → ℂ} {w : ℕ → ℂ}
    (hJ23 : ∀ b ∈ I₂, ∀ c ∈ I₃, b * c ∈ J₂₃)
    (hJ123 : ∀ a ∈ I₁, ∀ b ∈ I₂, ∀ c ∈ I₃, a * (b * c) ∈ J₁₂₃) :
    (∑ a ∈ I₁, ∑ b ∈ I₂, ∑ c ∈ I₃, f₁ a * f₂ b * f₃ c * w (a * b * c)) =
      ∑ r ∈ J₁₂₃, restrictedConv I₁ J₂₃ f₁ (restrictedConv I₂ I₃ f₂ f₃) r * w r := by
  have hL :
      (∑ a ∈ I₁, ∑ b ∈ I₂, ∑ c ∈ I₃, f₁ a * f₂ b * f₃ c * w (a * b * c)) =
      ∑ a ∈ I₁, ∑ u ∈ J₂₃, f₁ a * restrictedConv I₂ I₃ f₂ f₃ u * w (a * u) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    have h1 := sum_mul_eq_sum_restrictedConv (I₁ := I₂) (I₂ := I₃) (J := J₂₃)
      (f₁ := f₂) (f₂ := f₃) (w := fun u => f₁ a * w (a * u)) hJ23
    calc
      (∑ b ∈ I₂, ∑ c ∈ I₃, f₁ a * f₂ b * f₃ c * w (a * b * c))
          = ∑ b ∈ I₂, ∑ c ∈ I₃, f₂ b * f₃ c * (f₁ a * w (a * (b * c))) := by
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
        rw [Nat.mul_assoc]; ring
      _ = ∑ u ∈ J₂₃, restrictedConv I₂ I₃ f₂ f₃ u * (f₁ a * w (a * u)) := h1
      _ = ∑ u ∈ J₂₃, f₁ a * restrictedConv I₂ I₃ f₂ f₃ u * w (a * u) := by
        refine Finset.sum_congr rfl fun u _ => by ring
  rw [hL]

  dsimp [restrictedConv]
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  symm
  rw [Finset.sum_comm]
  have hSw :
      (∑ a ∈ I₁, ∑ r ∈ J₁₂₃, ∑ u ∈ J₂₃,
          if a * u = r then f₁ a * (∑ b ∈ I₂, ∑ c ∈ I₃, if b * c = u then f₂ b * f₃ c else 0) * w r else 0) =
      ∑ a ∈ I₁, ∑ u ∈ J₂₃, ∑ r ∈ J₁₂₃,
          if a * u = r then f₁ a * (∑ b ∈ I₂, ∑ c ∈ I₃, if b * c = u then f₂ b * f₃ c else 0) * w r else 0 :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hSw]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun u _ => ?_
  by_cases hMem : a * u ∈ J₁₂₃
  · simp only [Finset.sum_ite_eq, hMem, ↓reduceIte]
  · simp only [Finset.sum_ite_eq, hMem, ↓reduceIte]
    have hZero : (∑ b ∈ I₂, ∑ c ∈ I₃, if b * c = u then f₂ b * f₃ c else 0) = 0 := by
      refine Finset.sum_eq_zero fun b hb => Finset.sum_eq_zero fun c hc => ?_
      split_ifs with hbc
      · exfalso; exact hMem (hbc ▸ hJ123 a ha b hb c hc)
      · rfl
    rw [hZero, mul_zero, zero_mul]

private lemma sum_four_eq_sum_restrictedConv
    {I₁ I₂ I₃ I₄ J₁₂ J₃₄ J₁₂₃₄ : Finset ℕ} {f₁ f₂ f₃ f₄ : ℕ → ℂ} {w : ℕ → ℂ}
    (hJ12 : ∀ a ∈ I₁, ∀ b ∈ I₂, a * b ∈ J₁₂)
    (hJ34 : ∀ c ∈ I₃, ∀ d ∈ I₄, c * d ∈ J₃₄)
    (hJ1234 : ∀ u ∈ J₁₂, ∀ v ∈ J₃₄, u * v ∈ J₁₂₃₄) :
    (∑ a ∈ I₁, ∑ b ∈ I₂, ∑ c ∈ I₃, ∑ d ∈ I₄, f₁ a * f₂ b * f₃ c * f₄ d * w (a * b * c * d)) =
      ∑ s ∈ J₁₂₃₄,
        restrictedConv J₁₂ J₃₄ (restrictedConv I₁ I₂ f₁ f₂) (restrictedConv I₃ I₄ f₃ f₄) s * w s := by
  have h1 :
      (∑ a ∈ I₁, ∑ b ∈ I₂, ∑ c ∈ I₃, ∑ d ∈ I₄, f₁ a * f₂ b * f₃ c * f₄ d * w (a * b * c * d)) =
      ∑ a ∈ I₁, ∑ b ∈ I₂, ∑ v ∈ J₃₄, f₁ a * f₂ b * restrictedConv I₃ I₄ f₃ f₄ v * w (a * b * v) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hIn := sum_mul_eq_sum_restrictedConv (I₁ := I₃) (I₂ := I₄) (J := J₃₄)
      (f₁ := f₃) (f₂ := f₄) (w := fun v => f₁ a * f₂ b * w (a * b * v)) hJ34
    calc
      (∑ c ∈ I₃, ∑ d ∈ I₄, f₁ a * f₂ b * f₃ c * f₄ d * w (a * b * c * d))
          = ∑ c ∈ I₃, ∑ d ∈ I₄, f₃ c * f₄ d * (f₁ a * f₂ b * w (a * b * (c * d))) := by
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
        rw [Nat.mul_assoc (a * b) c d]; ring
      _ = ∑ v ∈ J₃₄, restrictedConv I₃ I₄ f₃ f₄ v * (f₁ a * f₂ b * w (a * b * v)) := hIn
      _ = ∑ v ∈ J₃₄, f₁ a * f₂ b * restrictedConv I₃ I₄ f₃ f₄ v * w (a * b * v) := by
        refine Finset.sum_congr rfl fun v _ => by ring
  rw [h1]
  have h2 :
      (∑ a ∈ I₁, ∑ b ∈ I₂, ∑ v ∈ J₃₄, f₁ a * f₂ b * restrictedConv I₃ I₄ f₃ f₄ v * w (a * b * v)) =
      ∑ v ∈ J₃₄, ∑ a ∈ I₁, ∑ b ∈ I₂, f₁ a * f₂ b * (restrictedConv I₃ I₄ f₃ f₄ v * w (a * b * v)) := by
    calc
      _ = ∑ a ∈ I₁, ∑ v ∈ J₃₄, ∑ b ∈ I₂, f₁ a * f₂ b * (restrictedConv I₃ I₄ f₃ f₄ v * w (a * b * v)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun b _ => by ring
      _ = _ := Finset.sum_comm
  rw [h2]
  have h3 :
      (∑ v ∈ J₃₄, ∑ a ∈ I₁, ∑ b ∈ I₂, f₁ a * f₂ b * (restrictedConv I₃ I₄ f₃ f₄ v * w (a * b * v))) =
      ∑ u ∈ J₁₂, ∑ v ∈ J₃₄, restrictedConv I₁ I₂ f₁ f₂ u * restrictedConv I₃ I₄ f₃ f₄ v * w (u * v) := by
    have hStep : ∀ v ∈ J₃₄,
        (∑ a ∈ I₁, ∑ b ∈ I₂, f₁ a * f₂ b * (restrictedConv I₃ I₄ f₃ f₄ v * w (a * b * v))) =
        ∑ u ∈ J₁₂, restrictedConv I₁ I₂ f₁ f₂ u * restrictedConv I₃ I₄ f₃ f₄ v * w (u * v) := fun v _ => by
      have hIn := sum_mul_eq_sum_restrictedConv (I₁ := I₁) (I₂ := I₂) (J := J₁₂)
        (f₁ := f₁) (f₂ := f₂) (w := fun u => restrictedConv I₃ I₄ f₃ f₄ v * w (u * v)) hJ12
      exact hIn.trans (Finset.sum_congr rfl fun u _ => by ring)
    rw [Finset.sum_congr rfl hStep, Finset.sum_comm]
  rw [h3]
  exact sum_mul_eq_sum_restrictedConv hJ1234

private lemma divisorBounded_mono {B₁ B₂ : ℝ} {f : ℕ → ℂ} (hB : B₁ ≤ B₂) (hf : DivisorBounded B₁ f) :
    DivisorBounded B₂ f := fun n hn => by
  have hd1 : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩⟩)
  exact (hf n hn).trans (Real.rpow_le_rpow_of_exponent_le hd1 hB)

private lemma siegelWalfiszAt_mono {B₁ B₂ : ℝ} {C₁ C₂ : ℝ → ℝ} {N : ℝ} {f : ℕ → ℂ}
    (hB : B₁ ≤ B₂) (hC : ∀ A, 1 < A → 0 ≤ C₁ A ∧ C₁ A ≤ C₂ A) (hN : 1 ≤ N)
    (h : SiegelWalfiszSubintervalAt B₁ C₁ N f) :
    SiegelWalfiszAt B₂ C₂ N f := by
  have h1 := siegelWalfiszAt_of_subinterval (siegelWalfiszSubinterval_mono_B0 hB (fun A hA => (hC A hA).1) hN h)
  intro A hA d q hd hq b hcop
  exact (h1 A hA d q hd hq b hcop).trans
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hC A hA).2 (by linarith)) (by positivity))
      (Real.rpow_nonneg (Real.log_nonneg hN) A))

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 4600 in
private lemma vBounds_single_factor_le
    {a : ℤ} {ε A B₀ c₁ c₂ C_st x A₁ A₂ A₃ A₄ A₅ Q₁ Q₂ : ℝ}
    {L₁ U₁ L₂ U₂ L₃ U₃ L₄ U₄ L₅ U₅ : ℕ}
    {C_SW C_SW_all : ℝ → ℝ} {f₁ f₂ f₃ f₄ f₅ : ℕ → ℂ}
    (hx16 : 16 ≤ x) (hB0 : 1 ≤ B₀)
    (hA1pos : 0 ≤ A₁) (hA2pos : 0 ≤ A₂) (hA3pos : 0 ≤ A₃) (hA4pos : 0 ≤ A₄) (hA5pos : 0 ≤ A₅)
    (hProdLo : c₁ * x ≤ A₁ * A₂ * A₃ * A₄ * A₅) (hProdHi : A₁ * A₂ * A₃ * A₄ * A₅ ≤ c₂ * x)
    (hA1Lo : x ^ (1 - 25 * internalEps ε) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8) ≤ A₁)
    (hA1Hi : A₁ ≤ z1Param x ε) (hNT1 : 1 ≤ A₂ * A₃ * A₄ * A₅)
    (hL1 : ⌊A₁⌋₊ < L₁) (hU1 : U₁ ≤ ⌊2 * A₁⌋₊)
    (hL2 : ⌊A₂⌋₊ < L₂) (hU2 : U₂ ≤ ⌊2 * A₂⌋₊)
    (hL3 : ⌊A₃⌋₊ < L₃) (hU3 : U₃ ≤ ⌊2 * A₃⌋₊)
    (hL4 : ⌊A₄⌋₊ < L₄) (hU4 : U₄ ≤ ⌊2 * A₄⌋₊)
    (hL5 : ⌊A₅⌋₊ < L₅) (hU5 : U₅ ≤ ⌊2 * A₅⌋₊)
    (hA1ge1 : 1 ≤ A₁)
    (hCSW : ∀ A', 1 < A' → 0 ≤ C_SW A' ∧ C_SW A' ≤ C_SW_all A')
    (hDiv1 : DivisorBounded B₀ f₁) (hDiv2 : DivisorBounded B₀ f₂) (hDiv3 : DivisorBounded B₀ f₃)
    (hDiv4 : DivisorBounded B₀ f₄) (hDiv5 : DivisorBounded B₀ f₅)
    (hRough1 : RoughSupported (z0Param x) f₁)
    (hSW1 : SiegelWalfiszSubintervalAt B₀ C_SW A₁ f₁)
    (hSmallII : ∀ (N' M' : ℝ) (α β : ℕ → ℂ), 1 ≤ M' → c₁ * x ≤ N' * M' → N' * M' ≤ 32 * c₂ * x →
      x ^ (1 - 25 * internalEps ε) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8) ≤ N' →
      N' ≤ 8 * z1Param x ε →
      DivisorBounded (4 * B₀ + 3) α → DivisorBounded (4 * B₀ + 3) β →
      RoughSupported (z0Param x) α →
      SiegelWalfiszAt (4 * B₀ + 3) C_SW_all N' α →
      ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖bilinearDisc a (q₁ * q₂) M' N' α β‖ ≤
        C_st * x / (Real.log x) ^ A) :
    ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
        ‖∑ u₁ ∈ Finset.Icc L₁ U₁, ∑ u₂ ∈ Finset.Icc L₂ U₂, ∑ u₃ ∈ Finset.Icc L₃ U₃,
          ∑ u₄ ∈ Finset.Icc L₄ U₄, ∑ u₅ ∈ Finset.Icc L₅ U₅,
            f₁ u₁ * f₂ u₂ * f₃ u₃ * f₄ u₄ * f₅ u₅ *
              apWeightC a (q₁ * q₂) (u₁ * u₂ * u₃ * u₄ * u₅)‖ ≤
      12 * C_st * x / (Real.log x) ^ A := by
  let I₁ := Finset.Icc L₁ U₁
  let I₂ := Finset.Icc L₂ U₂
  let I₃ := Finset.Icc L₃ U₃
  let I₄ := Finset.Icc L₄ U₄
  let I₅ := Finset.Icc L₅ U₅
  let J₂₃ := Finset.Ioc ⌊A₂ * A₃⌋₊ ⌊4 * (A₂ * A₃)⌋₊
  let J₄₅ := Finset.Ioc ⌊A₄ * A₅⌋₊ ⌊4 * (A₄ * A₅)⌋₊
  let J₂₃₄₅ := Finset.Ioc ⌊A₂ * A₃ * A₄ * A₅⌋₊ ⌊(2 : ℝ) ^ 4 * (A₂ * A₃ * A₄ * A₅)⌋₊
  let f_S : ℕ → ℂ := fun r => if r ∈ I₁ then f₁ r else 0
  let f_T : ℕ → ℂ := restrictedConv J₂₃ J₄₅ (restrictedConv I₂ I₃ f₂ f₃) (restrictedConv I₄ I₅ f₄ f₅)
  have hSubI : ∀ {A_s : ℝ} {L U : ℕ}, ⌊A_s⌋₊ < L → U ≤ ⌊2 * A_s⌋₊ → Finset.Icc L U ⊆ dyadicIoc A_s :=
    fun hL hU u hu => Finset.mem_Ioc.mpr ⟨lt_of_lt_of_le hL (Finset.mem_Icc.mp hu).1, (Finset.mem_Icc.mp hu).2.trans hU⟩
  have h1I : ∀ {A_s : ℝ} {L U : ℕ}, ⌊A_s⌋₊ < L → ∀ u ∈ Finset.Icc L U, 1 ≤ u :=
    fun hL u hu => by have := (Finset.mem_Icc.mp hu).1; omega
  have hJ23Mem : ∀ u₂ ∈ I₂, ∀ u₃ ∈ I₃, u₂ * u₃ ∈ J₂₃ := fun u₂ hu2 u₃ hu3 => by
    have := restrictedConv_mem_Ioc hA2pos hA3pos (hSubI hL2 hU2) (hSubI hL3 hU3) hu2 hu3
    simpa only [show (2 : ℝ) * 2 = 4 by norm_num] using this
  have hJ45Mem : ∀ u₄ ∈ I₄, ∀ u₅ ∈ I₅, u₄ * u₅ ∈ J₄₅ := fun u₄ hu4 u₅ hu5 => by
    have := restrictedConv_mem_Ioc hA4pos hA5pos (hSubI hL4 hU4) (hSubI hL5 hU5) hu4 hu5
    simpa only [show (2 : ℝ) * 2 = 4 by norm_num] using this
  have hJ2345Mem : ∀ u ∈ J₂₃, ∀ v ∈ J₄₅, u * v ∈ J₂₃₄₅ := fun u hu v hv => by
    have := restrictedConv_mem_Ioc (mul_nonneg hA2pos hA3pos) (mul_nonneg hA4pos hA5pos)
      (Subset.refl J₂₃) (Subset.refl J₄₅) hu hv
    simpa only [show (4 : ℝ) * 4 = (2 : ℝ) ^ 4 by norm_num,
      show (A₂ * A₃) * (A₄ * A₅) = A₂ * A₃ * A₄ * A₅ by ring] using this
  have hSumEq : ∀ q : ℕ,
      (∑ u₁ ∈ I₁, ∑ u₂ ∈ I₂, ∑ u₃ ∈ I₃, ∑ u₄ ∈ I₄, ∑ u₅ ∈ I₅,
        f₁ u₁ * f₂ u₂ * f₃ u₃ * f₄ u₄ * f₅ u₅ * apWeightC a q (u₁ * u₂ * u₃ * u₄ * u₅)) =
      ∑ r ∈ Finset.Ioc ⌊A₁⌋₊ ⌊(2 : ℝ) ^ 1 * A₁⌋₊, ∑ s ∈ J₂₃₄₅, f_S r * f_T s * apWeightC a q (r * s) := by
    intro q
    have hIn : ∀ u₁ ∈ I₁,
        (∑ u₂ ∈ I₂, ∑ u₃ ∈ I₃, ∑ u₄ ∈ I₄, ∑ u₅ ∈ I₅,
          f₁ u₁ * f₂ u₂ * f₃ u₃ * f₄ u₄ * f₅ u₅ * apWeightC a q (u₁ * u₂ * u₃ * u₄ * u₅)) =
        ∑ s ∈ J₂₃₄₅, f₁ u₁ * f_T s * apWeightC a q (u₁ * s) := fun u₁ _ => by
      have h4 := sum_four_eq_sum_restrictedConv (f₁ := f₂) (f₂ := f₃) (f₃ := f₄) (f₄ := f₅)
        (w := fun s => f₁ u₁ * apWeightC a q (u₁ * s)) hJ23Mem hJ45Mem hJ2345Mem
      calc
        (∑ u₂ ∈ I₂, ∑ u₃ ∈ I₃, ∑ u₄ ∈ I₄, ∑ u₅ ∈ I₅,
            f₁ u₁ * f₂ u₂ * f₃ u₃ * f₄ u₄ * f₅ u₅ * apWeightC a q (u₁ * u₂ * u₃ * u₄ * u₅))
            = ∑ u₂ ∈ I₂, ∑ u₃ ∈ I₃, ∑ u₄ ∈ I₄, ∑ u₅ ∈ I₅,
                f₂ u₂ * f₃ u₃ * f₄ u₄ * f₅ u₅ * (f₁ u₁ * apWeightC a q (u₁ * (u₂ * u₃ * u₄ * u₅))) := by
          refine Finset.sum_congr rfl fun u₂ _ => Finset.sum_congr rfl fun u₃ _ =>
            Finset.sum_congr rfl fun u₄ _ => Finset.sum_congr rfl fun u₅ _ => ?_
          rw [show u₁ * u₂ * u₃ * u₄ * u₅ = u₁ * (u₂ * u₃ * u₄ * u₅) by ring]; ring
        _ = ∑ s ∈ J₂₃₄₅, f_T s * (f₁ u₁ * apWeightC a q (u₁ * s)) := h4
        _ = ∑ s ∈ J₂₃₄₅, f₁ u₁ * f_T s * apWeightC a q (u₁ * s) := Finset.sum_congr rfl fun s _ => by ring
    rw [Finset.sum_congr rfl hIn]
    have hSub1 : I₁ ⊆ Finset.Ioc ⌊A₁⌋₊ ⌊(2 : ℝ) ^ 1 * A₁⌋₊ := by
      simpa only [dyadicIoc, pow_one] using hSubI hL1 hU1
    symm
    rw [← Finset.sum_subset hSub1]
    · refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun s _ => by simp only [f_S, hr, ↓reduceIte]
    · intro r _ hrNot
      refine Finset.sum_eq_zero fun s _ => by simp only [f_S, hrNot, ↓reduceIte, zero_mul]
  have hDivS : DivisorBounded (4 * B₀ + 3) f_S := divisorBounded_mono (B₁ := B₀) (by linarith) fun n hn => by
    dsimp [f_S]; split_ifs
    · exact hDiv1 n hn
    · simp only [norm_zero]; positivity
  have hDivT : DivisorBounded (4 * B₀ + 3) f_T := by
    have h23 := divisorBounded_restrictedConv (I₁ := I₂) (I₂ := I₃) (by linarith) (by linarith) (h1I hL2) (h1I hL3) hDiv2 hDiv3
    have h45 := divisorBounded_restrictedConv (I₁ := I₄) (I₂ := I₅) (by linarith) (by linarith) (h1I hL4) (h1I hL5) hDiv4 hDiv5
    have h1J23 : ∀ u ∈ J₂₃, 1 ≤ u := fun u hu => by have := (Finset.mem_Ioc.mp hu).1; omega
    have h1J45 : ∀ v ∈ J₄₅, 1 ≤ v := fun v hv => by have := (Finset.mem_Ioc.mp hv).1; omega
    have hTot := divisorBounded_restrictedConv (I₁ := J₂₃) (I₂ := J₄₅) (by linarith) (by linarith) h1J23 h1J45 h23 h45
    simpa only [show B₀ + B₀ + 1 + (B₀ + B₀ + 1) + 1 = 4 * B₀ + 3 by ring] using hTot
  have hRoughS : RoughSupported (z0Param x) f_S := fun n hne => by
    dsimp [f_S] at hne; split_ifs at hne with h
    · exact hRough1 n hne
    · exact absurd rfl hne
  have hSWS : ∀ j ∈ Finset.range 1, SiegelWalfiszAt (4 * B₀ + 3) C_SW_all ((2 : ℝ) ^ j * A₁) f_S := by
    intro j hj
    have hj0 : j = 0 := by have := Finset.mem_range.mp hj; omega
    subst hj0; simp only [pow_zero, one_mul]
    exact siegelWalfiszAt_mono (by linarith) hCSW hA1ge1 (siegelWalfiszSubinterval_restrict_Icc hSW1 L₁ U₁)
  dsimp only [I₁, I₂, I₃, I₄, I₅] at hSumEq
  simp_rw [hSumEq]
  exact h5SmallTypeII_bilinear_dyadic_split_smallTypeII (a := a) (ε := ε) (A := A) (B₀ := 4 * B₀ + 3)
    (c₁ := c₁) (c₂ := c₂) (C_st := C_st) (x := x) (N_S := A₁) (N_T := A₂ * A₃ * A₄ * A₅)
    (Q₁ := Q₁) (Q₂ := Q₂) (k_S := 1) (k_T := 4) (C_SW := C_SW_all) (f_S := f_S) (f_T := f_T)
    hx16 le_rfl (by norm_num) (by norm_num) le_rfl hA1pos hNT1
    (by linarith only [hProdLo, show A₁ * (A₂ * A₃ * A₄ * A₅) = A₁ * A₂ * A₃ * A₄ * A₅ by ring])
    (by linarith only [hProdHi, show A₁ * (A₂ * A₃ * A₄ * A₅) = A₁ * A₂ * A₃ * A₄ * A₅ by ring])
    hA1Lo (by linarith only [hA1Hi, show (0 : ℝ) ≤ z1Param x ε by dsimp [z1Param]; positivity]) hSWS
    (fun N' M' hM' hLo hHi hNlo hNhi hSW => hSmallII N' M' f_S f_T hM' hLo hHi hNlo hNhi hDivS hDivT hRoughS hSW)

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 4600 in
private lemma vBounds_two_factor_le
    {a : ℤ} {ε A B₀ c₁ c₂ C_st x A₁ A₂ A₃ A₄ A₅ Q₁ Q₂ : ℝ}
    {L₁ U₁ L₂ U₂ L₃ U₃ L₄ U₄ L₅ U₅ : ℕ}
    {C_SW_2 C_SW_all : ℝ → ℝ} {f₁ f₂ f₃ f₄ f₅ : ℕ → ℂ}
    (hx16 : 16 ≤ x) (hB0 : 1 ≤ B₀)
    (hA1pos : 0 ≤ A₁) (hA2pos : 0 ≤ A₂) (hA3pos : 0 ≤ A₃) (hA4pos : 0 ≤ A₄) (hA5pos : 0 ≤ A₅)
    (hProdLo : c₁ * x ≤ A₁ * A₂ * A₃ * A₄ * A₅) (hProdHi : A₁ * A₂ * A₃ * A₄ * A₅ ≤ c₂ * x)
    (hSlo : x ^ (1 - 25 * internalEps ε) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8) ≤ A₁ * A₂)
    (hShi : A₁ * A₂ ≤ z1Param x ε) (hNT1 : 1 ≤ A₃ * A₄ * A₅) (hSge1 : 1 ≤ A₁ * A₂)
    (hL1 : ⌊A₁⌋₊ < L₁) (hU1 : U₁ ≤ ⌊2 * A₁⌋₊)
    (hL2 : ⌊A₂⌋₊ < L₂) (hU2 : U₂ ≤ ⌊2 * A₂⌋₊)
    (hL3 : ⌊A₃⌋₊ < L₃) (hU3 : U₃ ≤ ⌊2 * A₃⌋₊)
    (hL4 : ⌊A₄⌋₊ < L₄) (hU4 : U₄ ≤ ⌊2 * A₄⌋₊)
    (hL5 : ⌊A₅⌋₊ < L₅) (hU5 : U₅ ≤ ⌊2 * A₅⌋₊)
    (hCSW : ∀ A', 1 < A' → 0 ≤ C_SW_2 A' ∧ C_SW_2 A' ≤ C_SW_all A')
    (hDiv1 : DivisorBounded B₀ f₁) (hDiv2 : DivisorBounded B₀ f₂) (hDiv3 : DivisorBounded B₀ f₃)
    (hDiv4 : DivisorBounded B₀ f₄) (hDiv5 : DivisorBounded B₀ f₅)
    (hRough1 : RoughSupported (z0Param x) f₁) (hRough2 : RoughSupported (z0Param x) f₂)
    (hSW12 : ∀ j ∈ Finset.range 2,
      SiegelWalfiszSubintervalAt (2 * B₀ + 1) C_SW_2 ((2 : ℝ) ^ j * (A₁ * A₂))
        (restrictedConv (Finset.Icc L₁ U₁) (Finset.Icc L₂ U₂) f₁ f₂))
    (hSmallII : ∀ (N' M' : ℝ) (α β : ℕ → ℂ), 1 ≤ M' → c₁ * x ≤ N' * M' → N' * M' ≤ 32 * c₂ * x →
      x ^ (1 - 25 * internalEps ε) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8) ≤ N' →
      N' ≤ 8 * z1Param x ε →
      DivisorBounded (4 * B₀ + 3) α → DivisorBounded (4 * B₀ + 3) β →
      RoughSupported (z0Param x) α →
      SiegelWalfiszAt (4 * B₀ + 3) C_SW_all N' α →
      ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖bilinearDisc a (q₁ * q₂) M' N' α β‖ ≤
        C_st * x / (Real.log x) ^ A) :
    ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
        ‖∑ u₁ ∈ Finset.Icc L₁ U₁, ∑ u₂ ∈ Finset.Icc L₂ U₂, ∑ u₃ ∈ Finset.Icc L₃ U₃,
          ∑ u₄ ∈ Finset.Icc L₄ U₄, ∑ u₅ ∈ Finset.Icc L₅ U₅,
            f₁ u₁ * f₂ u₂ * f₃ u₃ * f₄ u₄ * f₅ u₅ *
              apWeightC a (q₁ * q₂) (u₁ * u₂ * u₃ * u₄ * u₅)‖ ≤
      12 * C_st * x / (Real.log x) ^ A := by
  let I₁ := Finset.Icc L₁ U₁
  let I₂ := Finset.Icc L₂ U₂
  let I₃ := Finset.Icc L₃ U₃
  let I₄ := Finset.Icc L₄ U₄
  let I₅ := Finset.Icc L₅ U₅
  let J₁₂ := Finset.Ioc ⌊A₁ * A₂⌋₊ ⌊(2 : ℝ) ^ 2 * (A₁ * A₂)⌋₊
  let J₄₅ := Finset.Ioc ⌊A₄ * A₅⌋₊ ⌊4 * (A₄ * A₅)⌋₊
  let J₃₄₅ := Finset.Ioc ⌊A₃ * A₄ * A₅⌋₊ ⌊(2 : ℝ) ^ 3 * (A₃ * A₄ * A₅)⌋₊
  let f_S : ℕ → ℂ := restrictedConv I₁ I₂ f₁ f₂
  let f_T : ℕ → ℂ := restrictedConv I₃ J₄₅ f₃ (restrictedConv I₄ I₅ f₄ f₅)
  have hSubI : ∀ {A_s : ℝ} {L U : ℕ}, ⌊A_s⌋₊ < L → U ≤ ⌊2 * A_s⌋₊ → Finset.Icc L U ⊆ dyadicIoc A_s :=
    fun hL hU u hu => Finset.mem_Ioc.mpr ⟨lt_of_lt_of_le hL (Finset.mem_Icc.mp hu).1, (Finset.mem_Icc.mp hu).2.trans hU⟩
  have h1I : ∀ {A_s : ℝ} {L U : ℕ}, ⌊A_s⌋₊ < L → ∀ u ∈ Finset.Icc L U, 1 ≤ u :=
    fun hL u hu => by have := (Finset.mem_Icc.mp hu).1; omega
  have hJ12Mem : ∀ u₁ ∈ I₁, ∀ u₂ ∈ I₂, u₁ * u₂ ∈ J₁₂ := fun u₁ hu1 u₂ hu2 => by
    have := restrictedConv_mem_Ioc hA1pos hA2pos (hSubI hL1 hU1) (hSubI hL2 hU2) hu1 hu2
    simpa only [show (2 : ℝ) * 2 = (2 : ℝ) ^ 2 by norm_num] using this
  have hJ45Mem : ∀ u₄ ∈ I₄, ∀ u₅ ∈ I₅, u₄ * u₅ ∈ J₄₅ := fun u₄ hu4 u₅ hu5 => by
    have := restrictedConv_mem_Ioc hA4pos hA5pos (hSubI hL4 hU4) (hSubI hL5 hU5) hu4 hu5
    simpa only [show (2 : ℝ) * 2 = 4 by norm_num] using this
  have hJ345Mem : ∀ u₃ ∈ I₃, ∀ u₄ ∈ I₄, ∀ u₅ ∈ I₅, u₃ * (u₄ * u₅) ∈ J₃₄₅ := fun u₃ hu3 u₄ hu4 u₅ hu5 => by
    have := restrictedConv_mem_Ioc hA3pos (mul_nonneg hA4pos hA5pos) (hSubI hL3 hU3) (Subset.refl J₄₅) hu3 (hJ45Mem u₄ hu4 u₅ hu5)
    simpa only [show (2 : ℝ) * 4 = (2 : ℝ) ^ 3 by norm_num,
      show A₃ * (A₄ * A₅) = A₃ * A₄ * A₅ by ring] using this
  have hSumEq : ∀ q : ℕ,
      (∑ u₁ ∈ I₁, ∑ u₂ ∈ I₂, ∑ u₃ ∈ I₃, ∑ u₄ ∈ I₄, ∑ u₅ ∈ I₅,
        f₁ u₁ * f₂ u₂ * f₃ u₃ * f₄ u₄ * f₅ u₅ * apWeightC a q (u₁ * u₂ * u₃ * u₄ * u₅)) =
      ∑ r ∈ J₁₂, ∑ s ∈ J₃₄₅, f_S r * f_T s * apWeightC a q (r * s) := by
    intro q
    have hIn : ∀ u₁ ∈ I₁, ∀ u₂ ∈ I₂,
        (∑ u₃ ∈ I₃, ∑ u₄ ∈ I₄, ∑ u₅ ∈ I₅,
          f₁ u₁ * f₂ u₂ * f₃ u₃ * f₄ u₄ * f₅ u₅ * apWeightC a q (u₁ * u₂ * u₃ * u₄ * u₅)) =
        ∑ s ∈ J₃₄₅, f₁ u₁ * f₂ u₂ * f_T s * apWeightC a q (u₁ * u₂ * s) := fun u₁ _ u₂ _ => by
      have h3 := sum_three_eq_sum_restrictedConv (f₁ := f₃) (f₂ := f₄) (f₃ := f₅)
        (w := fun s => f₁ u₁ * f₂ u₂ * apWeightC a q (u₁ * u₂ * s)) hJ45Mem hJ345Mem
      calc
        (∑ u₃ ∈ I₃, ∑ u₄ ∈ I₄, ∑ u₅ ∈ I₅,
            f₁ u₁ * f₂ u₂ * f₃ u₃ * f₄ u₄ * f₅ u₅ * apWeightC a q (u₁ * u₂ * u₃ * u₄ * u₅))
            = ∑ u₃ ∈ I₃, ∑ u₄ ∈ I₄, ∑ u₅ ∈ I₅,
                f₃ u₃ * f₄ u₄ * f₅ u₅ * (f₁ u₁ * f₂ u₂ * apWeightC a q (u₁ * u₂ * (u₃ * u₄ * u₅))) := by
          refine Finset.sum_congr rfl fun u₃ _ => Finset.sum_congr rfl fun u₄ _ => Finset.sum_congr rfl fun u₅ _ => ?_
          rw [show u₁ * u₂ * u₃ * u₄ * u₅ = u₁ * u₂ * (u₃ * u₄ * u₅) by ring]; ring
        _ = ∑ s ∈ J₃₄₅, f_T s * (f₁ u₁ * f₂ u₂ * apWeightC a q (u₁ * u₂ * s)) := h3
        _ = ∑ s ∈ J₃₄₅, f₁ u₁ * f₂ u₂ * f_T s * apWeightC a q (u₁ * u₂ * s) := Finset.sum_congr rfl fun s _ => by ring
    rw [Finset.sum_congr rfl fun u₁ hu1 => Finset.sum_congr rfl fun u₂ hu2 => hIn u₁ hu1 u₂ hu2]
    have hSw :
        (∑ u₁ ∈ I₁, ∑ u₂ ∈ I₂, ∑ s ∈ J₃₄₅, f₁ u₁ * f₂ u₂ * f_T s * apWeightC a q (u₁ * u₂ * s)) =
        ∑ s ∈ J₃₄₅, ∑ u₁ ∈ I₁, ∑ u₂ ∈ I₂, f₁ u₁ * f₂ u₂ * (f_T s * apWeightC a q (u₁ * u₂ * s)) := by
      calc
        _ = ∑ u₁ ∈ I₁, ∑ s ∈ J₃₄₅, ∑ u₂ ∈ I₂, f₁ u₁ * f₂ u₂ * (f_T s * apWeightC a q (u₁ * u₂ * s)) := by
          refine Finset.sum_congr rfl fun u₁ _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun u₂ _ => by ring
        _ = _ := Finset.sum_comm
    rw [hSw]
    have hStep : ∀ s ∈ J₃₄₅,
        (∑ u₁ ∈ I₁, ∑ u₂ ∈ I₂, f₁ u₁ * f₂ u₂ * (f_T s * apWeightC a q (u₁ * u₂ * s))) =
        ∑ r ∈ J₁₂, f_S r * f_T s * apWeightC a q (r * s) := fun s _ =>
      (sum_mul_eq_sum_restrictedConv (w := fun r => f_T s * apWeightC a q (r * s)) hJ12Mem).trans
        (Finset.sum_congr rfl fun r _ => by ring)
    rw [Finset.sum_congr rfl hStep, Finset.sum_comm]
  have hDivS : DivisorBounded (4 * B₀ + 3) f_S :=
    divisorBounded_mono (by linarith) (divisorBounded_restrictedConv (I₁ := I₁) (I₂ := I₂) (by linarith) (by linarith) (h1I hL1) (h1I hL2) hDiv1 hDiv2)
  have hDivT : DivisorBounded (4 * B₀ + 3) f_T := by
    have h45 := divisorBounded_restrictedConv (I₁ := I₄) (I₂ := I₅) (by linarith) (by linarith) (h1I hL4) (h1I hL5) hDiv4 hDiv5
    have h1J45 : ∀ v ∈ J₄₅, 1 ≤ v := fun v hv => by have := (Finset.mem_Ioc.mp hv).1; omega
    have h345 := divisorBounded_restrictedConv (I₁ := I₃) (I₂ := J₄₅) (by linarith) (by linarith) (h1I hL3) h1J45 hDiv3 h45
    exact divisorBounded_mono (by linarith) h345
  have hRoughS : RoughSupported (z0Param x) f_S := roughSupported_restrictedConv hRough1 hRough2
  have hSWS : ∀ j ∈ Finset.range 2, SiegelWalfiszAt (4 * B₀ + 3) C_SW_all ((2 : ℝ) ^ j * (A₁ * A₂)) f_S := fun j hj =>
    siegelWalfiszAt_mono (by linarith) hCSW
      (by have : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num); nlinarith only [this, hSge1])
      (hSW12 j hj)
  dsimp only [I₁, I₂, I₃, I₄, I₅] at hSumEq
  simp_rw [hSumEq]
  exact h5SmallTypeII_bilinear_dyadic_split_smallTypeII (a := a) (ε := ε) (A := A) (B₀ := 4 * B₀ + 3)
    (c₁ := c₁) (c₂ := c₂) (C_st := C_st) (x := x) (N_S := A₁ * A₂) (N_T := A₃ * A₄ * A₅)
    (Q₁ := Q₁) (Q₂ := Q₂) (k_S := 2) (k_T := 3) (C_SW := C_SW_all) (f_S := f_S) (f_T := f_T)
    hx16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (mul_nonneg hA1pos hA2pos) hNT1
    (by linarith only [hProdLo, show (A₁ * A₂) * (A₃ * A₄ * A₅) = A₁ * A₂ * A₃ * A₄ * A₅ by ring])
    (by linarith only [hProdHi, show (A₁ * A₂) * (A₃ * A₄ * A₅) = A₁ * A₂ * A₃ * A₄ * A₅ by ring])
    hSlo (by linarith only [hShi, show (0 : ℝ) ≤ z1Param x ε by dsimp [z1Param]; positivity]) hSWS
    (fun N' M' hM' hLo hHi hNlo hNhi hSW => hSmallII N' M' f_S f_T hM' hLo hHi hNlo hNhi hDivS hDivT hRoughS hSW)

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 4600 in
private lemma vBounds_three_factor_le
    {a : ℤ} {ε A B₀ c₁ c₂ C_st x A₁ A₂ A₃ A₄ A₅ Q₁ Q₂ : ℝ}
    {L₁ U₁ L₂ U₂ L₃ U₃ L₄ U₄ L₅ U₅ : ℕ}
    {C_SW_3 C_SW_all : ℝ → ℝ} {f₁ f₂ f₃ f₄ f₅ : ℕ → ℂ}
    (hx16 : 16 ≤ x) (hB0 : 1 ≤ B₀)
    (hA1pos : 0 ≤ A₁) (hA2pos : 0 ≤ A₂) (hA3pos : 0 ≤ A₃) (hA4pos : 0 ≤ A₄) (hA5pos : 0 ≤ A₅)
    (hProdLo : c₁ * x ≤ A₁ * A₂ * A₃ * A₄ * A₅) (hProdHi : A₁ * A₂ * A₃ * A₄ * A₅ ≤ c₂ * x)
    (hSlo : x ^ (1 - 25 * internalEps ε) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8) ≤ A₁ * A₂ * A₃)
    (hShi : A₁ * A₂ * A₃ ≤ z1Param x ε) (hNT1 : 1 ≤ A₄ * A₅) (hSge1 : 1 ≤ A₁ * A₂ * A₃)
    (hL1 : ⌊A₁⌋₊ < L₁) (hU1 : U₁ ≤ ⌊2 * A₁⌋₊)
    (hL2 : ⌊A₂⌋₊ < L₂) (hU2 : U₂ ≤ ⌊2 * A₂⌋₊)
    (hL3 : ⌊A₃⌋₊ < L₃) (hU3 : U₃ ≤ ⌊2 * A₃⌋₊)
    (hL4 : ⌊A₄⌋₊ < L₄) (hU4 : U₄ ≤ ⌊2 * A₄⌋₊)
    (hL5 : ⌊A₅⌋₊ < L₅) (hU5 : U₅ ≤ ⌊2 * A₅⌋₊)
    (hCSW : ∀ A', 1 < A' → 0 ≤ C_SW_3 A' ∧ C_SW_3 A' ≤ C_SW_all A')
    (hDiv1 : DivisorBounded B₀ f₁) (hDiv2 : DivisorBounded B₀ f₂) (hDiv3 : DivisorBounded B₀ f₃)
    (hDiv4 : DivisorBounded B₀ f₄) (hDiv5 : DivisorBounded B₀ f₅)
    (hRough1 : RoughSupported (z0Param x) f₁) (hRough2 : RoughSupported (z0Param x) f₂)
    (hRough3 : RoughSupported (z0Param x) f₃)
    (hSW123 : ∀ j ∈ Finset.range 3,
      SiegelWalfiszSubintervalAt (B₀ + (2 * B₀ + 1) + 1) C_SW_3 ((2 : ℝ) ^ j * (A₁ * A₂ * A₃))
        (restrictedConv (Finset.Icc L₁ U₁) (Finset.Icc 1 ⌊4 * (A₂ * A₃)⌋₊) f₁
          (restrictedConv (Finset.Icc L₂ U₂) (Finset.Icc L₃ U₃) f₂ f₃)))
    (hSmallII : ∀ (N' M' : ℝ) (α β : ℕ → ℂ), 1 ≤ M' → c₁ * x ≤ N' * M' → N' * M' ≤ 32 * c₂ * x →
      x ^ (1 - 25 * internalEps ε) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8) ≤ N' →
      N' ≤ 8 * z1Param x ε →
      DivisorBounded (4 * B₀ + 3) α → DivisorBounded (4 * B₀ + 3) β →
      RoughSupported (z0Param x) α →
      SiegelWalfiszAt (4 * B₀ + 3) C_SW_all N' α →
      ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖bilinearDisc a (q₁ * q₂) M' N' α β‖ ≤
        C_st * x / (Real.log x) ^ A) :
    ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
        ‖∑ u₁ ∈ Finset.Icc L₁ U₁, ∑ u₂ ∈ Finset.Icc L₂ U₂, ∑ u₃ ∈ Finset.Icc L₃ U₃,
          ∑ u₄ ∈ Finset.Icc L₄ U₄, ∑ u₅ ∈ Finset.Icc L₅ U₅,
            f₁ u₁ * f₂ u₂ * f₃ u₃ * f₄ u₄ * f₅ u₅ *
              apWeightC a (q₁ * q₂) (u₁ * u₂ * u₃ * u₄ * u₅)‖ ≤
      12 * C_st * x / (Real.log x) ^ A := by
  let I₁ := Finset.Icc L₁ U₁
  let I₂ := Finset.Icc L₂ U₂
  let I₃ := Finset.Icc L₃ U₃
  let I₄ := Finset.Icc L₄ U₄
  let I₅ := Finset.Icc L₅ U₅
  let J₂₃ := Finset.Icc 1 ⌊4 * (A₂ * A₃)⌋₊
  let J₁₂₃ := Finset.Ioc ⌊A₁ * A₂ * A₃⌋₊ ⌊(2 : ℝ) ^ 3 * (A₁ * A₂ * A₃)⌋₊
  let J₄₅ := Finset.Ioc ⌊A₄ * A₅⌋₊ ⌊(2 : ℝ) ^ 2 * (A₄ * A₅)⌋₊
  let f_S : ℕ → ℂ := restrictedConv I₁ J₂₃ f₁ (restrictedConv I₂ I₃ f₂ f₃)
  let f_T : ℕ → ℂ := restrictedConv I₄ I₅ f₄ f₅
  have hSubI : ∀ {A_s : ℝ} {L U : ℕ}, ⌊A_s⌋₊ < L → U ≤ ⌊2 * A_s⌋₊ → Finset.Icc L U ⊆ dyadicIoc A_s :=
    fun hL hU u hu => Finset.mem_Ioc.mpr ⟨lt_of_lt_of_le hL (Finset.mem_Icc.mp hu).1, (Finset.mem_Icc.mp hu).2.trans hU⟩
  have h1I : ∀ {A_s : ℝ} {L U : ℕ}, ⌊A_s⌋₊ < L → ∀ u ∈ Finset.Icc L U, 1 ≤ u :=
    fun hL u hu => by have := (Finset.mem_Icc.mp hu).1; omega
  have hJ23Mem : ∀ u₂ ∈ I₂, ∀ u₃ ∈ I₃, u₂ * u₃ ∈ J₂₃ := fun u₂ hu2 u₃ hu3 => by
    have h := restrictedConv_mem_Ioc hA2pos hA3pos (hSubI hL2 hU2) (hSubI hL3 hU3) hu2 hu3
    simp only [show (2 : ℝ) * 2 = 4 by norm_num] at h
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp h
    exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
  have hJ123Mem : ∀ u₁ ∈ I₁, ∀ u₂ ∈ I₂, ∀ u₃ ∈ I₃, u₁ * (u₂ * u₃) ∈ J₁₂₃ := fun u₁ hu1 u₂ hu2 u₃ hu3 => by
    have h23 := restrictedConv_mem_Ioc hA2pos hA3pos (hSubI hL2 hU2) (hSubI hL3 hU3) hu2 hu3
    simp only [show (2 : ℝ) * 2 = 4 by norm_num] at h23
    have h := restrictedConv_mem_Ioc hA1pos (mul_nonneg hA2pos hA3pos) (hSubI hL1 hU1)
      (Subset.refl (Finset.Ioc ⌊A₂ * A₃⌋₊ ⌊4 * (A₂ * A₃)⌋₊)) hu1 h23
    simpa only [show (2 : ℝ) * 4 = (2 : ℝ) ^ 3 by norm_num,
      show A₁ * (A₂ * A₃) = A₁ * A₂ * A₃ by ring] using h
  have hJ45Mem : ∀ u₄ ∈ I₄, ∀ u₅ ∈ I₅, u₄ * u₅ ∈ J₄₅ := fun u₄ hu4 u₅ hu5 => by
    have := restrictedConv_mem_Ioc hA4pos hA5pos (hSubI hL4 hU4) (hSubI hL5 hU5) hu4 hu5
    simpa only [show (2 : ℝ) * 2 = (2 : ℝ) ^ 2 by norm_num] using this
  have hSumEq : ∀ q : ℕ,
      (∑ u₁ ∈ I₁, ∑ u₂ ∈ I₂, ∑ u₃ ∈ I₃, ∑ u₄ ∈ I₄, ∑ u₅ ∈ I₅,
        f₁ u₁ * f₂ u₂ * f₃ u₃ * f₄ u₄ * f₅ u₅ * apWeightC a q (u₁ * u₂ * u₃ * u₄ * u₅)) =
      ∑ r ∈ J₁₂₃, ∑ s ∈ J₄₅, f_S r * f_T s * apWeightC a q (r * s) := by
    intro q
    have hIn : ∀ u₁ ∈ I₁, ∀ u₂ ∈ I₂, ∀ u₃ ∈ I₃,
        (∑ u₄ ∈ I₄, ∑ u₅ ∈ I₅,
          f₁ u₁ * f₂ u₂ * f₃ u₃ * f₄ u₄ * f₅ u₅ * apWeightC a q (u₁ * u₂ * u₃ * u₄ * u₅)) =
        ∑ s ∈ J₄₅, f₁ u₁ * f₂ u₂ * f₃ u₃ * f_T s * apWeightC a q (u₁ * u₂ * u₃ * s) := fun u₁ _ u₂ _ u₃ _ => by
      have h2 := sum_mul_eq_sum_restrictedConv (f₁ := f₄) (f₂ := f₅)
        (w := fun s => f₁ u₁ * f₂ u₂ * f₃ u₃ * apWeightC a q (u₁ * u₂ * u₃ * s)) hJ45Mem
      calc
        (∑ u₄ ∈ I₄, ∑ u₅ ∈ I₅,
            f₁ u₁ * f₂ u₂ * f₃ u₃ * f₄ u₄ * f₅ u₅ * apWeightC a q (u₁ * u₂ * u₃ * u₄ * u₅))
            = ∑ u₄ ∈ I₄, ∑ u₅ ∈ I₅,
                f₄ u₄ * f₅ u₅ * (f₁ u₁ * f₂ u₂ * f₃ u₃ * apWeightC a q (u₁ * u₂ * u₃ * (u₄ * u₅))) := by
          refine Finset.sum_congr rfl fun u₄ _ => Finset.sum_congr rfl fun u₅ _ => ?_
          rw [show u₁ * u₂ * u₃ * u₄ * u₅ = u₁ * u₂ * u₃ * (u₄ * u₅) by ring]; ring
        _ = ∑ s ∈ J₄₅, f_T s * (f₁ u₁ * f₂ u₂ * f₃ u₃ * apWeightC a q (u₁ * u₂ * u₃ * s)) := h2
        _ = ∑ s ∈ J₄₅, f₁ u₁ * f₂ u₂ * f₃ u₃ * f_T s * apWeightC a q (u₁ * u₂ * u₃ * s) :=
          Finset.sum_congr rfl fun s _ => by ring
    rw [Finset.sum_congr rfl fun u₁ hu1 => Finset.sum_congr rfl fun u₂ hu2 =>
      Finset.sum_congr rfl fun u₃ hu3 => hIn u₁ hu1 u₂ hu2 u₃ hu3]
    have hSw :
        (∑ u₁ ∈ I₁, ∑ u₂ ∈ I₂, ∑ u₃ ∈ I₃, ∑ s ∈ J₄₅,
            f₁ u₁ * f₂ u₂ * f₃ u₃ * f_T s * apWeightC a q (u₁ * u₂ * u₃ * s)) =
        ∑ s ∈ J₄₅, ∑ u₁ ∈ I₁, ∑ u₂ ∈ I₂, ∑ u₃ ∈ I₃,
            f₁ u₁ * f₂ u₂ * f₃ u₃ * (f_T s * apWeightC a q (u₁ * u₂ * u₃ * s)) := by
      calc
        _ = ∑ u₁ ∈ I₁, ∑ u₂ ∈ I₂, ∑ s ∈ J₄₅, ∑ u₃ ∈ I₃,
              f₁ u₁ * f₂ u₂ * f₃ u₃ * (f_T s * apWeightC a q (u₁ * u₂ * u₃ * s)) := by
          refine Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun u₂ _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun u₃ _ => by ring
        _ = ∑ u₁ ∈ I₁, ∑ s ∈ J₄₅, ∑ u₂ ∈ I₂, ∑ u₃ ∈ I₃,
              f₁ u₁ * f₂ u₂ * f₃ u₃ * (f_T s * apWeightC a q (u₁ * u₂ * u₃ * s)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [hSw]
    have hStep : ∀ s ∈ J₄₅,
        (∑ u₁ ∈ I₁, ∑ u₂ ∈ I₂, ∑ u₃ ∈ I₃, f₁ u₁ * f₂ u₂ * f₃ u₃ * (f_T s * apWeightC a q (u₁ * u₂ * u₃ * s))) =
        ∑ r ∈ J₁₂₃, f_S r * f_T s * apWeightC a q (r * s) := fun s _ =>
      (sum_three_eq_sum_restrictedConv (w := fun r => f_T s * apWeightC a q (r * s)) hJ23Mem hJ123Mem).trans
        (Finset.sum_congr rfl fun r _ => by ring)
    rw [Finset.sum_congr rfl hStep, Finset.sum_comm]
  have hDivS : DivisorBounded (4 * B₀ + 3) f_S := by
    have h23 := divisorBounded_restrictedConv (I₁ := I₂) (I₂ := I₃) (by linarith) (by linarith) (h1I hL2) (h1I hL3) hDiv2 hDiv3
    have h1J23 : ∀ u ∈ J₂₃, 1 ≤ u := fun u hu => (Finset.mem_Icc.mp hu).1
    have h123 := divisorBounded_restrictedConv (I₁ := I₁) (I₂ := J₂₃) (by linarith) (by linarith) (h1I hL1) h1J23 hDiv1 h23
    exact divisorBounded_mono (by linarith) h123
  have hDivT : DivisorBounded (4 * B₀ + 3) f_T :=
    divisorBounded_mono (by linarith) (divisorBounded_restrictedConv (I₁ := I₄) (I₂ := I₅) (by linarith) (by linarith) (h1I hL4) (h1I hL5) hDiv4 hDiv5)
  have hRoughS : RoughSupported (z0Param x) f_S :=
    roughSupported_restrictedConv hRough1 (roughSupported_restrictedConv hRough2 hRough3)
  have hSWS : ∀ j ∈ Finset.range 3, SiegelWalfiszAt (4 * B₀ + 3) C_SW_all ((2 : ℝ) ^ j * (A₁ * A₂ * A₃)) f_S := fun j hj =>
    siegelWalfiszAt_mono (by linarith) hCSW
      (by have : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num); nlinarith only [this, hSge1])
      (hSW123 j hj)
  dsimp only [I₁, I₂, I₃, I₄, I₅] at hSumEq
  simp_rw [hSumEq]
  exact h5SmallTypeII_bilinear_dyadic_split_smallTypeII (a := a) (ε := ε) (A := A) (B₀ := 4 * B₀ + 3)
    (c₁ := c₁) (c₂ := c₂) (C_st := C_st) (x := x) (N_S := A₁ * A₂ * A₃) (N_T := A₄ * A₅)
    (Q₁ := Q₁) (Q₂ := Q₂) (k_S := 3) (k_T := 2) (C_SW := C_SW_all) (f_S := f_S) (f_T := f_T)
    hx16 (by norm_num) le_rfl (by norm_num) (by norm_num) (mul_nonneg (mul_nonneg hA1pos hA2pos) hA3pos) hNT1
    (by linarith only [hProdLo, show (A₁ * A₂ * A₃) * (A₄ * A₅) = A₁ * A₂ * A₃ * A₄ * A₅ by ring])
    (by linarith only [hProdHi, show (A₁ * A₂ * A₃) * (A₄ * A₅) = A₁ * A₂ * A₃ * A₄ * A₅ by ring])
    hSlo (by linarith only [hShi, show (0 : ℝ) ≤ z1Param x ε by dsimp [z1Param]; positivity]) hSWS
    (fun N' M' hM' hLo hHi hNlo hNhi hSW => hSmallII N' M' f_S f_T hM' hLo hHi hNlo hNhi hDivS hDivT hRoughS hSW)

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 4600 in
private lemma vBounds_good_box_case5_le
    {a : ℤ} {ε A B₀ c₁ c₂ C_st x D E P M N Q₁ Q₂ L₀ U₀ : ℝ}
    {L_D U_D L_E U_E L_P U_P L_M U_M L_N U_N : ℕ}
    {C_SW C_SW_3 C_SW_all : ℝ → ℝ} {f_D f_E f_P f_M f_N : ℕ → ℂ}
    (hx16 : 16 ≤ x) (hB0 : 1 ≤ B₀)
    (hDhalf : (1 : ℝ) / 2 ≤ D) (hEhalf : (1 : ℝ) / 2 ≤ E) (hP1 : 1 ≤ P)
    (hMhalf : (1 : ℝ) / 2 ≤ M) (hNhalf : (1 : ℝ) / 2 ≤ N)
    (hDhi : D ≤ U₀) (hEhi : E ≤ U₀) (hPhi : P ≤ U₀)
    (hDEP1 : L₀ ≤ D * E * P) (hDEP2 : D * E * P ≤ U₀)
    (hL0eq : L₀ = x ^ (1 - 25 * internalEps ε) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8))
    (hU0eq : U₀ = z1Param x ε)
    (hProdLo : c₁ * x ≤ D * E * P * M * N) (hProdHi : D * E * P * M * N ≤ c₂ * x)
    (hL0ge100 : x ^ ((1 : ℝ) / 100) ≤ L₀) (hL0ge300 : x ^ ((1 : ℝ) / 300) ≤ L₀)
    (h3le300 : (3 : ℝ) ≤ x ^ ((1 : ℝ) / 300))
    (hU0pos : 0 < U₀) (h4U0sq : 4 * U₀ ^ 2 ≤ 2 * x) (h4U0le2x : 4 * U₀ ≤ 2 * x)
    (hNTge1 : ∀ N_S N_T : ℝ, 0 < N_S → N_S ≤ U₀ → c₁ * x ≤ N_S * N_T → 1 ≤ N_T)
    (hLD : ⌊D⌋₊ < L_D) (hUD : U_D ≤ ⌊2 * D⌋₊)
    (hLE : ⌊E⌋₊ < L_E) (hUE : U_E ≤ ⌊2 * E⌋₊)
    (hLP : ⌊P⌋₊ < L_P) (hUP : U_P ≤ ⌊2 * P⌋₊)
    (hLM : ⌊M⌋₊ < L_M) (hUM : U_M ≤ ⌊2 * M⌋₊)
    (hLN : ⌊N⌋₊ < L_N) (hUN : U_N ≤ ⌊2 * N⌋₊)
    (hDivD : DivisorBounded B₀ f_D) (hDivE : DivisorBounded B₀ f_E) (hDivP : DivisorBounded B₀ f_P)
    (hDivM : DivisorBounded B₀ f_M) (hDivN : DivisorBounded B₀ f_N)
    (hRoughD : RoughSupported (z0Param x) f_D) (hRoughE : RoughSupported (z0Param x) f_E)
    (hRoughP : RoughSupported (z0Param x) f_P)
    (hSWD : x ^ ((1 : ℝ) / 300) ≤ D → 3 ≤ D → D ≤ 2 * x → SiegelWalfiszSubintervalAt B₀ C_SW D f_D)
    (hSWE : x ^ ((1 : ℝ) / 300) ≤ E → 3 ≤ E → E ≤ 2 * x → SiegelWalfiszSubintervalAt B₀ C_SW E f_E)
    (hSWP : x ^ ((1 : ℝ) / 300) ≤ P → 3 ≤ P → P ≤ 2 * x → SiegelWalfiszSubintervalAt B₀ C_SW P f_P)
    (hCSW3 : ∀ A', 1 < A' → 0 ≤ C_SW_3 A' ∧ C_SW_3 A' ≤ C_SW_all A')
    (hConv3 : ∀ (x N₁ M₁ N' : ℝ) (L₁ U₁ L₂ U₂ : ℕ) (f₁ f₂ : ℕ → ℂ),
      16 ≤ x → 3 ≤ N₁ → 1 ≤ M₁ → 3 ≤ N' →
      x ^ ((1 : ℝ) / 300) ≤ N₁ → N₁ ≤ 2 * x → M₁ ≤ 2 * x →
      x ^ ((1 : ℝ) / 300) ≤ N' → N' ≤ 2 * x →
      N₁ * M₁ ≤ 4 * N' →
      ⌊N₁⌋₊ < L₁ → U₁ ≤ ⌊2 * N₁⌋₊ → 1 ≤ L₂ → U₂ ≤ ⌊2 * M₁⌋₊ →
      DivisorBounded B₀ f₁ → DivisorBounded (2 * B₀ + 1) f₂ →
      RoughSupported (z0Param x) f₁ → RoughSupported (z0Param x) f₂ →
      SiegelWalfiszSubintervalAt B₀ C_SW N₁ f₁ →
      SiegelWalfiszSubintervalAt (B₀ + (2 * B₀ + 1) + 1) C_SW_3 N'
        (restrictedConv (Finset.Icc L₁ U₁) (Finset.Icc L₂ U₂) f₁ f₂))
    (hCallII : ∀ (N' M' : ℝ) (α β : ℕ → ℂ), 1 ≤ M' → c₁ * x ≤ N' * M' → N' * M' ≤ 32 * c₂ * x →
      x ^ (1 - 25 * internalEps ε) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8) ≤ N' → N' ≤ 8 * z1Param x ε →
      DivisorBounded (4 * B₀ + 3) α → DivisorBounded (4 * B₀ + 3) β →
      RoughSupported (z0Param x) α → SiegelWalfiszAt (4 * B₀ + 3) C_SW_all N' α →
      ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖bilinearDisc a (q₁ * q₂) M' N' α β‖ ≤
        C_st * x / (Real.log x) ^ A) :
    ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
        ‖∑ d ∈ Finset.Icc L_D U_D, ∑ e ∈ Finset.Icc L_E U_E, ∑ p ∈ Finset.Icc L_P U_P,
          ∑ m ∈ Finset.Icc L_M U_M, ∑ n ∈ Finset.Icc L_N U_N,
            f_D d * f_E e * f_P p * f_M m * f_N n *
              apWeightC a (q₁ * q₂) (d * e * p * m * n)‖ ≤
      12 * C_st * x / (Real.log x) ^ A := by
  have hxPos : 0 < x := by linarith
  have hDEP1' : x ^ (1 - 25 * internalEps ε) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8) ≤ D * E * P := hL0eq ▸ hDEP1
  have hDEP2' : D * E * P ≤ z1Param x ε := hU0eq ▸ hDEP2
  have hMax300 : x ^ ((1 : ℝ) / 300) ≤ D ∨ x ^ ((1 : ℝ) / 300) ≤ E ∨ x ^ ((1 : ℝ) / 300) ≤ P := by
    by_contra hNone; push Not at hNone
    have h1 : D * E * P < x ^ ((1 : ℝ) / 300) * x ^ ((1 : ℝ) / 300) * x ^ ((1 : ℝ) / 300) :=
      mul_lt_mul'' (mul_lt_mul'' hNone.1 hNone.2.1 (by linarith) (by linarith)) hNone.2.2 (by positivity) (by linarith)
    have h2 : x ^ ((1 : ℝ) / 300) * x ^ ((1 : ℝ) / 300) * x ^ ((1 : ℝ) / 300) = x ^ ((1 : ℝ) / 100) := by
      rw [← Real.rpow_add hxPos, ← Real.rpow_add hxPos]; congr 1; norm_num
    linarith only [h1, h2, hL0ge100, hDEP1]
  have hSge1 : 1 ≤ D * E * P := by linarith only [h3le300, hL0ge300, hDEP1]
  have hNT : 1 ≤ M * N := hNTge1 (D * E * P) (M * N) (by positivity) hDEP2
    (by linarith only [hProdLo, show (D * E * P) * (M * N) = D * E * P * M * N by ring])
  have h1I : ∀ {A_s : ℝ} {L U : ℕ}, ⌊A_s⌋₊ < L → ∀ u ∈ Finset.Icc L U, 1 ≤ u :=
    fun hL u hu => by have := (Finset.mem_Icc.mp hu).1; omega
  have hN'props : ∀ j ∈ Finset.range 3,
      x ^ ((1 : ℝ) / 300) ≤ (2 : ℝ) ^ j * (D * E * P) ∧
      3 ≤ (2 : ℝ) ^ j * (D * E * P) ∧
      (2 : ℝ) ^ j * (D * E * P) ≤ 2 * x ∧
      (1 : ℝ) ≤ (2 : ℝ) ^ j := fun j hj => by
    have hj3 : j < 3 := Finset.mem_range.mp hj
    have h2jGe1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have h2jLe4 : (2 : ℝ) ^ j ≤ 4 := (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show j ≤ 2 by omega)).trans_eq (by norm_num)
    have h1 : x ^ ((1 : ℝ) / 300) ≤ (2 : ℝ) ^ j * (D * E * P) :=
      hL0ge300.trans (hDEP1.trans (by nlinarith only [h2jGe1, hSge1]))
    refine ⟨h1, h3le300.trans h1, ?_, h2jGe1⟩
    nlinarith only [h2jLe4, hDEP2, h4U0le2x, hU0pos, hSge1]
  rcases hMax300 with hD300 | hE300 | hP300
  ·
    have hD3 : 3 ≤ D := h3le300.trans hD300
    have hD2x : D ≤ 2 * x := by linarith only [hDhi, h4U0le2x, hU0pos]
    have hM2x : 2 * E * P ≤ 2 * x := by
      have hEP : E * P ≤ U₀ ^ 2 := by nlinarith only [hEhi, hPhi, hEhalf, hP1, hU0pos]
      nlinarith only [hEP, h4U0sq, hU0pos, show 2 * E * P = 2 * (E * P) by ring]
    have hSW3 : ∀ j ∈ Finset.range 3,
        SiegelWalfiszSubintervalAt (B₀ + (2 * B₀ + 1) + 1) C_SW_3 ((2 : ℝ) ^ j * (D * E * P))
          (restrictedConv (Finset.Icc L_D U_D) (Finset.Icc 1 ⌊4 * (E * P)⌋₊) f_D
            (restrictedConv (Finset.Icc L_E U_E) (Finset.Icc L_P U_P) f_E f_P)) := by
      intro j hj
      obtain ⟨hN'300, hN'3, hN'2x, h2jGe1⟩ := hN'props j hj
      have hDivEP : DivisorBounded (2 * B₀ + 1) (restrictedConv (Finset.Icc L_E U_E) (Finset.Icc L_P U_P) f_E f_P) := by
        simpa only [show B₀ + B₀ + 1 = 2 * B₀ + 1 by ring] using
          divisorBounded_restrictedConv (by linarith) (by linarith) (h1I hLE) (h1I hLP) hDivE hDivP
      exact hConv3 x D (2 * E * P) ((2 : ℝ) ^ j * (D * E * P)) L_D U_D 1 ⌊4 * (E * P)⌋₊ f_D
        (restrictedConv (Finset.Icc L_E U_E) (Finset.Icc L_P U_P) f_E f_P)
        hx16 hD3 (by nlinarith only [hEhalf, hP1]) hN'3 hD300 hD2x hM2x hN'300 hN'2x
        (by nlinarith only [h2jGe1, hSge1, show D * (2 * E * P) = 2 * (D * E * P) by ring])
        hLD hUD le_rfl (Nat.floor_mono (by linarith)) hDivD hDivEP hRoughD
        (roughSupported_restrictedConv hRoughE hRoughP) (hSWD hD300 hD3 hD2x)
    exact vBounds_three_factor_le hx16 hB0 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      hProdLo hProdHi hDEP1' hDEP2' hNT hSge1 hLD hUD hLE hUE hLP hUP hLM hUM hLN hUN
      hCSW3 hDivD hDivE hDivP hDivM hDivN hRoughD hRoughE hRoughP hSW3 hCallII
  ·
    have hE3 : 3 ≤ E := h3le300.trans hE300
    have hE2x : E ≤ 2 * x := by linarith only [hEhi, h4U0le2x, hU0pos]
    have hM2x : 2 * D * P ≤ 2 * x := by
      have hDP : D * P ≤ U₀ ^ 2 := by nlinarith only [hDhi, hPhi, hDhalf, hP1, hU0pos]
      nlinarith only [hDP, h4U0sq, hU0pos, show 2 * D * P = 2 * (D * P) by ring]
    have hPerm : ∀ q : ℕ,
        (∑ d ∈ Finset.Icc L_D U_D, ∑ e ∈ Finset.Icc L_E U_E, ∑ p ∈ Finset.Icc L_P U_P,
          ∑ m ∈ Finset.Icc L_M U_M, ∑ n ∈ Finset.Icc L_N U_N,
            f_D d * f_E e * f_P p * f_M m * f_N n * apWeightC a q (d * e * p * m * n)) =
        ∑ e ∈ Finset.Icc L_E U_E, ∑ d ∈ Finset.Icc L_D U_D, ∑ p ∈ Finset.Icc L_P U_P,
          ∑ m ∈ Finset.Icc L_M U_M, ∑ n ∈ Finset.Icc L_N U_N,
            f_E e * f_D d * f_P p * f_M m * f_N n * apWeightC a q (e * d * p * m * n) := fun q => by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun d _ =>
        Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
      rw [show d * e * p * m * n = e * d * p * m * n by ring]; ring
    have hSW3 : ∀ j ∈ Finset.range 3,
        SiegelWalfiszSubintervalAt (B₀ + (2 * B₀ + 1) + 1) C_SW_3 ((2 : ℝ) ^ j * (E * D * P))
          (restrictedConv (Finset.Icc L_E U_E) (Finset.Icc 1 ⌊4 * (D * P)⌋₊) f_E
            (restrictedConv (Finset.Icc L_D U_D) (Finset.Icc L_P U_P) f_D f_P)) := by
      intro j hj
      obtain ⟨hN'300, hN'3, hN'2x, h2jGe1⟩ := hN'props j hj
      have hEqEDP : (2 : ℝ) ^ j * (E * D * P) = (2 : ℝ) ^ j * (D * E * P) := by ring
      rw [hEqEDP]
      have hDivDP : DivisorBounded (2 * B₀ + 1) (restrictedConv (Finset.Icc L_D U_D) (Finset.Icc L_P U_P) f_D f_P) := by
        simpa only [show B₀ + B₀ + 1 = 2 * B₀ + 1 by ring] using
          divisorBounded_restrictedConv (by linarith) (by linarith) (h1I hLD) (h1I hLP) hDivD hDivP
      exact hConv3 x E (2 * D * P) ((2 : ℝ) ^ j * (D * E * P)) L_E U_E 1 ⌊4 * (D * P)⌋₊ f_E
        (restrictedConv (Finset.Icc L_D U_D) (Finset.Icc L_P U_P) f_D f_P)
        hx16 hE3 (by nlinarith only [hDhalf, hP1]) hN'3 hE300 hE2x hM2x hN'300 hN'2x
        (by nlinarith only [h2jGe1, hSge1, show E * (2 * D * P) = 2 * (D * E * P) by ring])
        hLE hUE le_rfl (Nat.floor_mono (by linarith)) hDivE hDivDP hRoughE
        (roughSupported_restrictedConv hRoughD hRoughP) (hSWE hE300 hE3 hE2x)
    simp_rw [hPerm]
    exact vBounds_three_factor_le hx16 hB0 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith only [hProdLo, show E * D * P * M * N = D * E * P * M * N by ring])
      (by linarith only [hProdHi, show E * D * P * M * N = D * E * P * M * N by ring])
      (by linarith only [hDEP1', show E * D * P = D * E * P by ring])
      (by linarith only [hDEP2', show E * D * P = D * E * P by ring])
      hNT (by linarith only [hSge1, show E * D * P = D * E * P by ring])
      hLE hUE hLD hUD hLP hUP hLM hUM hLN hUN
      hCSW3 hDivE hDivD hDivP hDivM hDivN hRoughE hRoughD hRoughP hSW3 hCallII
  ·
    have hP3 : 3 ≤ P := h3le300.trans hP300
    have hP2x : P ≤ 2 * x := by linarith only [hPhi, h4U0le2x, hU0pos]
    have hM2x : 4 * D * E ≤ 2 * x := by
      have hDE : D * E ≤ U₀ ^ 2 := by nlinarith only [hDhi, hEhi, hDhalf, hEhalf, hU0pos]
      nlinarith only [hDE, h4U0sq, hU0pos, show 4 * D * E = 4 * (D * E) by ring]
    have hPerm : ∀ q : ℕ,
        (∑ d ∈ Finset.Icc L_D U_D, ∑ e ∈ Finset.Icc L_E U_E, ∑ p ∈ Finset.Icc L_P U_P,
          ∑ m ∈ Finset.Icc L_M U_M, ∑ n ∈ Finset.Icc L_N U_N,
            f_D d * f_E e * f_P p * f_M m * f_N n * apWeightC a q (d * e * p * m * n)) =
        ∑ p ∈ Finset.Icc L_P U_P, ∑ d ∈ Finset.Icc L_D U_D, ∑ e ∈ Finset.Icc L_E U_E,
          ∑ m ∈ Finset.Icc L_M U_M, ∑ n ∈ Finset.Icc L_N U_N,
            f_P p * f_D d * f_E e * f_M m * f_N n * apWeightC a q (p * d * e * m * n) := fun q => by
      calc
        _ = ∑ d ∈ Finset.Icc L_D U_D, ∑ p ∈ Finset.Icc L_P U_P, ∑ e ∈ Finset.Icc L_E U_E,
              ∑ m ∈ Finset.Icc L_M U_M, ∑ n ∈ Finset.Icc L_N U_N,
                f_P p * f_D d * f_E e * f_M m * f_N n * apWeightC a q (p * d * e * m * n) := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun e _ =>
            Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => by
              rw [show d * e * p * m * n = p * d * e * m * n by ring]; ring
        _ = _ := Finset.sum_comm
    have hSW3 : ∀ j ∈ Finset.range 3,
        SiegelWalfiszSubintervalAt (B₀ + (2 * B₀ + 1) + 1) C_SW_3 ((2 : ℝ) ^ j * (P * D * E))
          (restrictedConv (Finset.Icc L_P U_P) (Finset.Icc 1 ⌊4 * (D * E)⌋₊) f_P
            (restrictedConv (Finset.Icc L_D U_D) (Finset.Icc L_E U_E) f_D f_E)) := by
      intro j hj
      obtain ⟨hN'300, hN'3, hN'2x, h2jGe1⟩ := hN'props j hj
      have hEqPDE : (2 : ℝ) ^ j * (P * D * E) = (2 : ℝ) ^ j * (D * E * P) := by ring
      rw [hEqPDE]
      have hDivDE : DivisorBounded (2 * B₀ + 1) (restrictedConv (Finset.Icc L_D U_D) (Finset.Icc L_E U_E) f_D f_E) := by
        simpa only [show B₀ + B₀ + 1 = 2 * B₀ + 1 by ring] using
          divisorBounded_restrictedConv (by linarith) (by linarith) (h1I hLD) (h1I hLE) hDivD hDivE
      exact hConv3 x P (4 * D * E) ((2 : ℝ) ^ j * (D * E * P)) L_P U_P 1 ⌊4 * (D * E)⌋₊ f_P
        (restrictedConv (Finset.Icc L_D U_D) (Finset.Icc L_E U_E) f_D f_E)
        hx16 hP3 (by nlinarith only [hDhalf, hEhalf]) hN'3 hP300 hP2x hM2x hN'300 hN'2x
        (by nlinarith only [h2jGe1, hSge1, show P * (4 * D * E) = 4 * (D * E * P) by ring])
        hLP hUP le_rfl (Nat.floor_mono (by nlinarith only [hDhalf, hEhalf])) hDivP hDivDE hRoughP
        (roughSupported_restrictedConv hRoughD hRoughE) (hSWP hP300 hP3 hP2x)
    simp_rw [hPerm]
    exact vBounds_three_factor_le hx16 hB0 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith only [hProdLo, show P * D * E * M * N = D * E * P * M * N by ring])
      (by linarith only [hProdHi, show P * D * E * M * N = D * E * P * M * N by ring])
      (by linarith only [hDEP1', show P * D * E = D * E * P by ring])
      (by linarith only [hDEP2', show P * D * E = D * E * P by ring])
      hNT (by linarith only [hSge1, show P * D * E = D * E * P by ring])
      hLP hUP hLD hUD hLE hUE hLM hUM hLN hUN
      hCSW3 hDivP hDivD hDivE hDivM hDivN hRoughP hRoughD hRoughE hSW3 hCallII

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 4600 in
private lemma vBounds_small_x_le
    {a : ℤ} {A B₀ c₂ X₀ x D E P M N Q₁ Q₂ : ℝ}
    {L_D U_D L_E U_E L_P U_P L_M U_M L_N U_N : ℕ}
    {f_D f_E f_P f_M f_N : ℕ → ℂ} (P_cond : ℕ → ℕ → ℕ → Prop)
    (hA : 0 < A) (hc2 : 0 < c₂) (hx16 : 16 ≤ x) (hxLt : x < X₀)
    (hQ1 : 1 ≤ Q₁) (hQ2 : 1 ≤ Q₂) (hQleX : Q₁ * Q₂ ≤ x)
    (hDhalf : (1 : ℝ) / 2 ≤ D) (hEhalf : (1 : ℝ) / 2 ≤ E) (hP1 : 1 ≤ P)
    (hMhalf : (1 : ℝ) / 2 ≤ M) (hNhalf : (1 : ℝ) / 2 ≤ N)
    (hProdHi : D * E * P * M * N ≤ c₂ * x)
    (hLD : ⌊D⌋₊ < L_D) (hUD : U_D ≤ ⌊2 * D⌋₊)
    (hLE : ⌊E⌋₊ < L_E) (hUE : U_E ≤ ⌊2 * E⌋₊)
    (hLP : ⌊P⌋₊ < L_P) (hUP : U_P ≤ ⌊2 * P⌋₊)
    (hLM : ⌊M⌋₊ < L_M) (hUM : U_M ≤ ⌊2 * M⌋₊)
    (hLN : ⌊N⌋₊ < L_N) (hUN : U_N ≤ ⌊2 * N⌋₊)
    (hDivD : DivisorBounded B₀ f_D) (hDivE : DivisorBounded B₀ f_E) (hDivP : DivisorBounded B₀ f_P)
    (hDivM : DivisorBounded B₀ f_M) (hDivN : DivisorBounded B₀ f_N) :
    ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
        ‖∑ d ∈ Finset.Icc L_D U_D, ∑ e ∈ Finset.Icc L_E U_E, ∑ p ∈ Finset.Icc L_P U_P,
          ∑ m ∈ Finset.Icc L_M U_M, ∑ n ∈ Finset.Icc L_N U_N,
            if P_cond p d n
            then f_D d * f_E e * f_P p * f_M m * f_N n * apWeightC a (q₁ * q₂) (d * e * p * m * n) else 0‖ ≤
      (256 * c₂ * X₀ ^ 2 * ((32 * c₂ * X₀ + 1) ^ (5 * ⌈B₀⌉₊)) * (Real.log X₀) ^ A) * x / (Real.log x) ^ A := by
  let k₀ : ℕ := ⌈B₀⌉₊
  have hxPos : 0 < x := by linarith
  have hX0pos : 0 < X₀ := by linarith
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith)
  have hQ1leX : Q₁ ≤ x := (by nlinarith only [hQ1, hQ2] : Q₁ ≤ Q₁ * Q₂).trans hQleX
  have hQ2leX : Q₂ ≤ x := (by nlinarith only [hQ1, hQ2] : Q₂ ≤ Q₁ * Q₂).trans hQleX
  have hCardQ : ∀ Q : ℝ, 1 ≤ Q → Q ≤ x →
      (((dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs)).card : ℝ) ≤ 2 * X₀ := by
    intro Q hQ hQle
    have hSub : (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs) ⊆ Finset.Icc 1 ⌊2 * Q⌋₊ := fun q hq => by
      obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1; exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
    have h1 : (((dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs)).card : ℝ) ≤ 2 * Q :=
      (Nat.cast_le.mpr ((Finset.card_le_card hSub).trans_eq (by simp [Nat.card_Icc]))).trans (Nat.floor_le (by linarith))
    linarith only [h1, hQle, hxLt]
  have hIccCard : ∀ {A_s : ℝ} {L U : ℕ}, 0 ≤ A_s → 1 ≤ L → U ≤ ⌊2 * A_s⌋₊ → ((Finset.Icc L U).card : ℝ) ≤ 2 * A_s :=
    fun hAs hL1 hU => (Nat.cast_le.mpr ((Finset.card_le_card (Finset.Icc_subset_Icc hL1 hU)).trans_eq (by simp [Nat.card_Icc]))).trans
      (Nat.floor_le (by linarith))
  have hFacBd : ∀ {f : ℕ → ℂ} {A_s : ℝ} {u : ℕ}, DivisorBounded B₀ f → 1 ≤ u → (u : ℝ) ≤ 2 * A_s →
      2 * A_s ≤ 32 * c₂ * X₀ → ‖f u‖ ≤ (32 * c₂ * X₀ + 1) ^ k₀ := by
    intro f A_s u hf hu1 huLe h2A
    have hSub : u.divisors ⊆ Finset.Icc 1 u := fun d hd =>
      Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h0 => by
        have := (Nat.mem_divisors.mp hd).1; rw [h0, zero_dvd_iff] at this; omega,
        Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hd).1⟩
    have hTau : (u.divisors.card : ℝ) ≤ 32 * c₂ * X₀ + 1 :=
      ((by exact_mod_cast (Finset.card_le_card hSub).trans_eq (by simp [Nat.card_Icc]) : (u.divisors.card : ℝ) ≤ (u : ℝ))).trans
        (by linarith only [huLe, h2A])
    have hd1 : (1 : ℝ) ≤ (u.divisors.card : ℝ) := by
      exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd u, by omega⟩⟩)
    calc ‖f u‖ ≤ (u.divisors.card : ℝ) ^ B₀ := hf u hu1
      _ ≤ (u.divisors.card : ℝ) ^ (k₀ : ℝ) := Real.rpow_le_rpow_of_exponent_le hd1 (Nat.le_ceil B₀)
      _ = (u.divisors.card : ℝ) ^ k₀ := Real.rpow_natCast _ k₀
      _ ≤ (32 * c₂ * X₀ + 1) ^ k₀ := pow_le_pow_left₀ (Nat.cast_nonneg _) hTau k₀
  have h2D : 2 * D ≤ 32 * c₂ * X₀ := by
    have hEP : (1 : ℝ) / 2 ≤ E * P := by nlinarith only [hEhalf, hP1]
    have hMN : (1 : ℝ) / 4 ≤ M * N := by nlinarith only [hMhalf, hNhalf]
    have h4 : (1 : ℝ) / 16 ≤ (E * P) * (M * N) := by nlinarith only [hEP, hMN]
    have h1 : D ≤ 16 * (D * E * P * M * N) := by
      have h1' : D ≤ 16 * (D * ((E * P) * (M * N))) := by nlinarith only [h4, hDhalf]
      linarith only [h1', show D * ((E * P) * (M * N)) = D * E * P * M * N by ring]
    nlinarith only [h1, hProdHi, hc2, hxLt]
  have h2E : 2 * E ≤ 32 * c₂ * X₀ := by
    have hDP : (1 : ℝ) / 2 ≤ D * P := by nlinarith only [hDhalf, hP1]
    have hMN : (1 : ℝ) / 4 ≤ M * N := by nlinarith only [hMhalf, hNhalf]
    have h4 : (1 : ℝ) / 16 ≤ (D * P) * (M * N) := by nlinarith only [hDP, hMN]
    have h1 : E ≤ 16 * (D * E * P * M * N) := by
      have h1' : E ≤ 16 * (E * ((D * P) * (M * N))) := by nlinarith only [h4, hEhalf]
      linarith only [h1', show E * ((D * P) * (M * N)) = D * E * P * M * N by ring]
    nlinarith only [h1, hProdHi, hc2, hxLt]
  have h2P : 2 * P ≤ 32 * c₂ * X₀ := by
    have hDE : (1 : ℝ) / 4 ≤ D * E := by nlinarith only [hDhalf, hEhalf]
    have hMN : (1 : ℝ) / 4 ≤ M * N := by nlinarith only [hMhalf, hNhalf]
    have h4 : (1 : ℝ) / 16 ≤ (D * E) * (M * N) := by nlinarith only [hDE, hMN]
    have h1 : P ≤ 16 * (D * E * P * M * N) := by
      have h1' : P ≤ 16 * (P * ((D * E) * (M * N))) := by nlinarith only [h4, hP1]
      linarith only [h1', show P * ((D * E) * (M * N)) = D * E * P * M * N by ring]
    nlinarith only [h1, hProdHi, hc2, hxLt]
  have h2M : 2 * M ≤ 32 * c₂ * X₀ := by
    have hDE : (1 : ℝ) / 4 ≤ D * E := by nlinarith only [hDhalf, hEhalf]
    have hPN : (1 : ℝ) / 2 ≤ P * N := by nlinarith only [hP1, hNhalf]
    have h4 : (1 : ℝ) / 16 ≤ (D * E) * (P * N) := by nlinarith only [hDE, hPN]
    have h1 : M ≤ 16 * (D * E * P * M * N) := by
      have h1' : M ≤ 16 * (M * ((D * E) * (P * N))) := by nlinarith only [h4, hMhalf]
      linarith only [h1', show M * ((D * E) * (P * N)) = D * E * P * M * N by ring]
    nlinarith only [h1, hProdHi, hc2, hxLt]
  have h2N : 2 * N ≤ 32 * c₂ * X₀ := by
    have hDE : (1 : ℝ) / 4 ≤ D * E := by nlinarith only [hDhalf, hEhalf]
    have hPM : (1 : ℝ) / 2 ≤ P * M := by nlinarith only [hP1, hMhalf]
    have h4 : (1 : ℝ) / 16 ≤ (D * E) * (P * M) := by nlinarith only [hDE, hPM]
    have h1 : N ≤ 16 * (D * E * P * M * N) := by
      have h1' : N ≤ 16 * (N * ((D * E) * (P * M))) := by nlinarith only [h4, hNhalf]
      linarith only [h1', show N * ((D * E) * (P * M)) = D * E * P * M * N by ring]
    nlinarith only [h1, hProdHi, hc2, hxLt]
  have hEachQ : ∀ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∀ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
        ‖∑ d ∈ Finset.Icc L_D U_D, ∑ e ∈ Finset.Icc L_E U_E, ∑ p ∈ Finset.Icc L_P U_P,
          ∑ m ∈ Finset.Icc L_M U_M, ∑ n ∈ Finset.Icc L_N U_N,
            if P_cond p d n
            then f_D d * f_E e * f_P p * f_M m * f_N n * apWeightC a (q₁ * q₂) (d * e * p * m * n) else 0‖ ≤
        64 * c₂ * x * ((32 * c₂ * X₀ + 1) ^ (5 * k₀)) := by
    intro q₁ hq1 q₂ hq2
    have hq1_1 : 1 ≤ q₁ := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq1).1).1; omega
    have hq2_1 : 1 ≤ q₂ := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq2).1).1; omega
    have hAp2 : ∀ r, ‖apWeightC a (q₁ * q₂) r‖ ≤ 2 := fun r => by
      have hphi1 : (1 : ℝ) ≤ ((q₁ * q₂).totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by nlinarith)
      have h1 := norm_apWeightC_le a (q₁ * q₂) r
      have h2 : (1 : ℝ) / ((q₁ * q₂).totient : ℝ) ≤ 1 := div_le_one_of_le₀ hphi1 (by positivity)
      have h3 : (if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((r : ℤ) - a) then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
      linarith
    have hTerm : ∀ d ∈ Finset.Icc L_D U_D, ∀ e ∈ Finset.Icc L_E U_E, ∀ p ∈ Finset.Icc L_P U_P,
        ∀ m ∈ Finset.Icc L_M U_M, ∀ n ∈ Finset.Icc L_N U_N,
          ‖if P_cond p d n
           then f_D d * f_E e * f_P p * f_M m * f_N n * apWeightC a (q₁ * q₂) (d * e * p * m * n) else 0‖ ≤
          2 * (32 * c₂ * X₀ + 1) ^ (5 * k₀) := by
      intro d hd e he p hp m hm n hn
      split_ifs
      · rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul]
        have h1 := hFacBd hDivD (by have := (Finset.mem_Icc.mp hd).1; omega)
          ((Nat.cast_le.mpr ((Finset.mem_Icc.mp hd).2.trans hUD)).trans (Nat.floor_le (by linarith))) h2D
        have h2 := hFacBd hDivE (by have := (Finset.mem_Icc.mp he).1; omega)
          ((Nat.cast_le.mpr ((Finset.mem_Icc.mp he).2.trans hUE)).trans (Nat.floor_le (by linarith))) h2E
        have h3 := hFacBd hDivP (by have := (Finset.mem_Icc.mp hp).1; omega)
          ((Nat.cast_le.mpr ((Finset.mem_Icc.mp hp).2.trans hUP)).trans (Nat.floor_le (by linarith))) h2P
        have h4 := hFacBd hDivM (by have := (Finset.mem_Icc.mp hm).1; omega)
          ((Nat.cast_le.mpr ((Finset.mem_Icc.mp hm).2.trans hUM)).trans (Nat.floor_le (by linarith))) h2M
        have h5 := hFacBd hDivN (by have := (Finset.mem_Icc.mp hn).1; omega)
          ((Nat.cast_le.mpr ((Finset.mem_Icc.mp hn).2.trans hUN)).trans (Nat.floor_le (by linarith))) h2N
        have h6 := hAp2 (d * e * p * m * n)
        calc
          _ ≤ ((((((32 * c₂ * X₀ + 1) ^ k₀ * (32 * c₂ * X₀ + 1) ^ k₀) * (32 * c₂ * X₀ + 1) ^ k₀) *
                (32 * c₂ * X₀ + 1) ^ k₀) * (32 * c₂ * X₀ + 1) ^ k₀)) * 2 :=
            mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
              h3 (norm_nonneg _) (by positivity)) h4 (norm_nonneg _) (by positivity))
              h5 (norm_nonneg _) (by positivity)) h6 (norm_nonneg _) (by positivity)
          _ = 2 * (32 * c₂ * X₀ + 1) ^ (5 * k₀) := by
              rw [mul_comm _ 2, ← pow_add, ← pow_add, ← pow_add, ← pow_add]; congr 2; omega
      · simp only [norm_zero]; positivity
    calc
      _ ≤ ∑ d ∈ Finset.Icc L_D U_D, ∑ e ∈ Finset.Icc L_E U_E, ∑ p ∈ Finset.Icc L_P U_P,
            ∑ m ∈ Finset.Icc L_M U_M, ∑ n ∈ Finset.Icc L_N U_N, (2 * (32 * c₂ * X₀ + 1) ^ (5 * k₀)) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun e he => (norm_sum_le _ _).trans
            (Finset.sum_le_sum fun p hp => (norm_sum_le _ _).trans
              (Finset.sum_le_sum fun m hm => (norm_sum_le _ _).trans
                (Finset.sum_le_sum fun n hn => hTerm d hd e he p hp m hm n hn)))))
      _ = ((Finset.Icc L_D U_D).card : ℝ) * ((Finset.Icc L_E U_E).card : ℝ) *
          ((Finset.Icc L_P U_P).card : ℝ) * ((Finset.Icc L_M U_M).card : ℝ) *
          ((Finset.Icc L_N U_N).card : ℝ) * (2 * (32 * c₂ * X₀ + 1) ^ (5 * k₀)) := by simp [mul_assoc]
      _ ≤ (2 * D) * (2 * E) * (2 * P) * (2 * M) * (2 * N) * (2 * (32 * c₂ * X₀ + 1) ^ (5 * k₀)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul
          (hIccCard (by linarith) (by omega) hUD) (hIccCard (by linarith) (by omega) hUE) (Nat.cast_nonneg _) (by linarith))
          (hIccCard (by linarith) (by omega) hUP) (Nat.cast_nonneg _) (by positivity))
          (hIccCard (by linarith) (by omega) hUM) (Nat.cast_nonneg _) (by positivity))
          (hIccCard (by linarith) (by omega) hUN) (Nat.cast_nonneg _) (by positivity)
      _ = 64 * (D * E * P * M * N) * (32 * c₂ * X₀ + 1) ^ (5 * k₀) := by ring
      _ ≤ 64 * (c₂ * x) * (32 * c₂ * X₀ + 1) ^ (5 * k₀) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hProdHi (by norm_num)) (by positivity)
      _ = 64 * c₂ * x * (32 * c₂ * X₀ + 1) ^ (5 * k₀) := by ring
  have hLogPow : (Real.log x) ^ A ≤ (Real.log X₀) ^ A :=
    Real.rpow_le_rpow hlogPos.le (Real.log_le_log hxPos hxLt.le) hA.le
  have hSumLe : _ ≤ (2 * X₀) * (2 * X₀) * (64 * c₂ * x * (32 * c₂ * X₀ + 1) ^ (5 * k₀)) :=
    (Finset.sum_le_sum fun q₁ hq1 => Finset.sum_le_sum fun q₂ hq2 => hEachQ q₁ hq1 q₂ hq2).trans (by
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (hCardQ Q₁ hQ1 hQ1leX) (hCardQ Q₂ hQ2 hQ2leX) (Nat.cast_nonneg _) (by positivity))
        (by positivity))
  refine hSumLe.trans ?_
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogPos A)]
  calc
    (2 * X₀) * (2 * X₀) * (64 * c₂ * x * (32 * c₂ * X₀ + 1) ^ (5 * k₀)) * (Real.log x) ^ A
        = 256 * c₂ * X₀ ^ 2 * (32 * c₂ * X₀ + 1) ^ (5 * k₀) * x * (Real.log x) ^ A := by ring
    _ ≤ 256 * c₂ * X₀ ^ 2 * (32 * c₂ * X₀ + 1) ^ (5 * k₀) * x * (Real.log X₀) ^ A :=
      mul_le_mul_of_nonneg_left hLogPow (by positivity)
    _ = (256 * c₂ * X₀ ^ 2 * (32 * c₂ * X₀ + 1) ^ (5 * k₀) * (Real.log X₀) ^ A) * x := by ring

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 4600 in
private lemma vBounds_good_box_le
    (hFouvry : PropFouvryHyp) (hSmallDiv : PropSmallDivisorHyp)
    {a : ℤ} (ha : a ≠ 0) {ε A B₀ c₁ c₂ : ℝ} {C_SW : ℝ → ℝ}
    (hε : 0 < ε) (hA : 0 < A) (hB0 : 1 ≤ B₀) (hc1 : 0 < c₁) (hc12 : c₁ ≤ c₂)
    (hCSW : ∀ A', 1 < A' → 0 < C_SW A') :
    ∃ C_box : ℝ, 0 < C_box ∧
      ∀ (x D E P M N Q₁ Q₂ : ℝ) (L_D U_D L_E U_E L_P U_P L_M U_M L_N U_N : ℕ)
        (f_D f_E f_P f_M f_N : ℕ → ℂ),
        16 ≤ x →
        MaynardModuliRegion x ε Q₁ Q₂ →
        x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂ →
        (1 : ℝ) / 2 ≤ D → (1 : ℝ) / 2 ≤ E → 1 ≤ P → (1 : ℝ) / 2 ≤ M → (1 : ℝ) / 2 ≤ N →
        D ≤ z1Param x ε → E ≤ z1Param x ε → P ≤ z1Param x ε →
        x ^ (1 - 25 * internalEps ε) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8) ≤ D * E * P →
        c₁ * x ≤ D * E * P * M * N → D * E * P * M * N ≤ c₂ * x →
        ⌊D⌋₊ < L_D → U_D ≤ ⌊2 * D⌋₊ →
        ⌊E⌋₊ < L_E → U_E ≤ ⌊2 * E⌋₊ →
        ⌊P⌋₊ < L_P → U_P ≤ ⌊2 * P⌋₊ →
        ⌊M⌋₊ < L_M → U_M ≤ ⌊2 * M⌋₊ →
        ⌊N⌋₊ < L_N → U_N ≤ ⌊2 * N⌋₊ →
        DivisorBounded B₀ f_D → DivisorBounded B₀ f_E → DivisorBounded B₀ f_P →
        DivisorBounded B₀ f_M → DivisorBounded B₀ f_N →
        RoughSupported (z0Param x) f_D → RoughSupported (z0Param x) f_E → RoughSupported (z0Param x) f_P →
        (x ^ ((1 : ℝ) / 300) ≤ D → 3 ≤ D → D ≤ 2 * x → SiegelWalfiszSubintervalAt B₀ C_SW D f_D) →
        (x ^ ((1 : ℝ) / 300) ≤ E → 3 ≤ E → E ≤ 2 * x → SiegelWalfiszSubintervalAt B₀ C_SW E f_E) →
        (x ^ ((1 : ℝ) / 300) ≤ P → 3 ≤ P → P ≤ 2 * x → SiegelWalfiszSubintervalAt B₀ C_SW P f_P) →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ d ∈ Finset.Icc L_D U_D, ∑ e ∈ Finset.Icc L_E U_E, ∑ p ∈ Finset.Icc L_P U_P,
              ∑ m ∈ Finset.Icc L_M U_M, ∑ n ∈ Finset.Icc L_N U_N,
                f_D d * f_E e * f_P p * f_M m * f_N n *
                  apWeightC a (q₁ * q₂) (d * e * p * m * n)‖ ≤
          C_box * x / (Real.log x) ^ A := by
  let ε₁ : ℝ := internalEps ε
  obtain ⟨hε1Pos, hε1Le, _⟩ := internalEps_props hε

  obtain ⟨C_SW_2, hCSW2pos, hConv2⟩ := siegelWalfiszSubinterval_convolve (ε := (1 : ℝ) / 300)
    (B₁ := B₀) (B₂ := B₀) (c₂ := 4) (C_SW₁ := C_SW)
    (by norm_num) (by linarith) (by linarith) (by norm_num) hCSW
  obtain ⟨C_SW_3, hCSW3pos, hConv3⟩ := siegelWalfiszSubinterval_convolve (ε := (1 : ℝ) / 300)
    (B₁ := B₀) (B₂ := 2 * B₀ + 1) (c₂ := 4) (C_SW₁ := C_SW)
    (by norm_num) (by linarith) (by linarith) (by norm_num) hCSW
  let C_SW_all : ℝ → ℝ := fun A' => max (C_SW A') (max (C_SW_2 A') (C_SW_3 A'))
  obtain ⟨C_st, hCstPos, hSmallII⟩ := smallTypeII_of_fouvry_smallDivisor hFouvry hSmallDiv ha
    (ε := ε) (A := A) (B₀ := 4 * B₀ + 3) (c₁ := c₁) (c₂ := 32 * c₂) C_SW_all
    hε hA (by linarith) hc1 (by linarith)
  let X₀ : ℝ := max 16 (max ((3 : ℝ) ^ (300 : ℝ)) ((1 / c₁) ^ 2))
  let k₀ : ℕ := ⌈B₀⌉₊
  let C_big : ℝ := 12 * C_st
  let C_small : ℝ :=
    256 * c₂ * X₀ ^ 2 * ((32 * c₂ * X₀ + 1) ^ (5 * k₀)) * (Real.log X₀) ^ A + 1
  have hCbigPos : 0 < C_big := by dsimp [C_big]; positivity
  refine ⟨max C_big C_small, lt_of_lt_of_le hCbigPos (le_max_left _ _), ?_⟩
  intro x D E P M N Q₁ Q₂ L_D U_D L_E U_E L_P U_P L_M U_M L_N U_N f_D f_E f_P f_M f_N
    hx16 hReg hQlo hDhalf hEhalf hP1 hMhalf hNhalf hDhi hEhi hPhi hDEPlo hProdLo hProdHi
    hLD hUD hLE hUE hLP hUP hLM hUM hLN hUN hDivD hDivE hDivP hDivM hDivN
    hRoughD hRoughE hRoughP hSWD hSWE hSWP
  have hxPos : 0 < x := by linarith
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith)
  have hQ1 := hReg.1
  have hQ2 := hReg.2.1
  have hQprod11 : Q₁ * Q₂ ≤ x ^ ((11 : ℝ) / 21) :=
    (maynardModuliRegion_smallTypeII_bounds hx16 hReg).1.le.trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  have hQleX : Q₁ * Q₂ ≤ x := hQprod11.trans (by
    simpa using Real.rpow_le_rpow_of_exponent_le (by linarith) (show (11 : ℝ) / 21 ≤ 1 by norm_num))
  let L₀ : ℝ := x ^ (1 - 25 * ε₁) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8)
  let U₀ : ℝ := z1Param x ε
  have hU0pos : 0 < U₀ := by dsimp [U₀, z1Param]; positivity
  have hL0ge100 : x ^ ((1 : ℝ) / 100) ≤ L₀ := by
    dsimp [L₀]; rw [le_div_iff₀ (by positivity)]
    have hDen : (Q₁ * Q₂) ^ ((15 : ℝ) / 8) ≤ x ^ ((55 : ℝ) / 56) := by
      have h1 := Real.rpow_le_rpow (by positivity) hQprod11 (by norm_num : (0 : ℝ) ≤ 15 / 8)
      rw [← Real.rpow_mul hxPos.le] at h1
      simpa only [show (11 : ℝ) / 21 * (15 / 8) = 55 / 56 by norm_num] using h1
    calc
      x ^ ((1 : ℝ) / 100) * (Q₁ * Q₂) ^ ((15 : ℝ) / 8)
          ≤ x ^ ((1 : ℝ) / 100) * x ^ ((55 : ℝ) / 56) := mul_le_mul_of_nonneg_left hDen (by positivity)
      _ = x ^ ((1 : ℝ) / 100 + 55 / 56) := (Real.rpow_add hxPos _ _).symm
      _ ≤ x ^ (1 - 25 * ε₁) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith only [hε1Le])
  have hL0ge300 : x ^ ((1 : ℝ) / 300) ≤ L₀ :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans hL0ge100
  have hL0pos : 0 < L₀ := lt_of_lt_of_le (by positivity) hL0ge100
  have hL0sqLeU0 : L₀ ^ 2 ≤ U₀ := by
    have hL0le16 : L₀ ≤ x ^ ((1 : ℝ) / 16) := by
      dsimp [L₀]; rw [div_le_iff₀ (by positivity)]
      have hDen : x ^ ((15 : ℝ) / 16 - 15 * ε₁ / 16) ≤ (Q₁ * Q₂) ^ ((15 : ℝ) / 8) := by
        have h1 := Real.rpow_le_rpow (by positivity) hQlo (by norm_num : (0 : ℝ) ≤ 15 / 8)
        rw [← Real.rpow_mul hxPos.le] at h1
        simpa only [show ((1 : ℝ) / 2 - internalEps ε / 2) * (15 / 8) = 15 / 16 - 15 * ε₁ / 16 by dsimp [ε₁]; ring] using h1
      calc
        x ^ (1 - 25 * ε₁) ≤ x ^ ((1 : ℝ) / 16 + (15 / 16 - 15 * ε₁ / 16)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith only [hε1Pos])
        _ = x ^ ((1 : ℝ) / 16) * x ^ ((15 : ℝ) / 16 - 15 * ε₁ / 16) := Real.rpow_add hxPos _ _
        _ ≤ x ^ ((1 : ℝ) / 16) * (Q₁ * Q₂) ^ ((15 : ℝ) / 8) := mul_le_mul_of_nonneg_left hDen (by positivity)
    calc
      L₀ ^ 2 ≤ (x ^ ((1 : ℝ) / 16)) ^ 2 := pow_le_pow_left₀ hL0pos.le hL0le16 2
      _ = x ^ ((1 : ℝ) / 8) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hxPos.le]; norm_num
      _ ≤ U₀ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith only [hε1Pos])
  by_cases hxBig : X₀ ≤ x
  · have h3le300 : (3 : ℝ) ≤ x ^ ((1 : ℝ) / 300) := by
      have h1 : (3 : ℝ) ^ (300 : ℝ) ≤ x := (le_max_left _ _).trans ((le_max_right 16 _).trans hxBig)
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 300)
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)] at h2
      simpa only [show (300 : ℝ) * ((1 : ℝ) / 300) = 1 by norm_num, Real.rpow_one] using h2
    have h4U0sq : 4 * U₀ ^ 2 ≤ 2 * x := by
      have hU0sq : U₀ ^ 2 ≤ x ^ ((1 : ℝ) / 2) := by
        calc
          U₀ ^ 2 = (x ^ ((1 : ℝ) / 7 + 5 * ε₁)) ^ 2 := rfl
          _ = x ^ ((2 : ℝ) / 7 + 10 * ε₁) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hxPos.le]; congr 1; ring
          _ ≤ x ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith only [hε1Le])
      have hRt : 2 * x ^ ((1 : ℝ) / 2) ≤ x := by
        have h2le : (2 : ℝ) ≤ x ^ ((1 : ℝ) / 2) := by
          have := Real.rpow_le_rpow (by norm_num) hx16 (by norm_num : (0 : ℝ) ≤ 1 / 2)
          have h16 : (16 : ℝ) ^ ((1 : ℝ) / 2) = 4 := by
            rw [show (16 : ℝ) = 4 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
          linarith only [this, h16]
        calc
          2 * x ^ ((1 : ℝ) / 2) ≤ x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right h2le (by positivity)
          _ = x := by rw [← Real.rpow_add hxPos]; norm_num
      linarith only [hU0sq, hRt]
    have h4U0le2x : 4 * U₀ ≤ 2 * x := by
      have hU01 : 1 ≤ U₀ := Real.one_le_rpow (by linarith) (by linarith only [hε1Pos])
      nlinarith only [h4U0sq, hU01]
    have hNTge1 : ∀ N_S N_T : ℝ, 0 < N_S → N_S ≤ U₀ → c₁ * x ≤ N_S * N_T → 1 ≤ N_T := by
      intro N_S N_T hNSpos hNSle hProd
      have h1 : (1 / c₁) ^ 2 ≤ x := (le_max_right _ _).trans ((le_max_right 16 _).trans hxBig)
      have hc1Rt : 1 ≤ c₁ * x ^ ((1 : ℝ) / 2) := by
        have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2
        simp only [show ((2 : ℕ) : ℝ) * ((1 : ℝ) / 2) = 1 by norm_num, Real.rpow_one] at h2
        calc (1 : ℝ) = c₁ * (1 / c₁) := by field_simp [hc1.ne']
          _ ≤ c₁ * x ^ ((1 : ℝ) / 2) := mul_le_mul_of_nonneg_left h2 hc1.le
      have hU0leRt : U₀ ≤ x ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith only [hε1Le])
      have hU0leC : U₀ ≤ c₁ * x := by
        calc
          U₀ ≤ x ^ ((1 : ℝ) / 2) * 1 := by linarith only [hU0leRt]
          _ ≤ x ^ ((1 : ℝ) / 2) * (c₁ * x ^ ((1 : ℝ) / 2)) := mul_le_mul_of_nonneg_left hc1Rt (by positivity)
          _ = c₁ * (x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 2)) := by ring
          _ = c₁ * x := by rw [← Real.rpow_add hxPos]; norm_num
      nlinarith only [hNSle, hProd, hU0leC, hNSpos]
    have hCallII : ∀ (N' M' : ℝ) (α β : ℕ → ℂ), 1 ≤ M' → c₁ * x ≤ N' * M' → N' * M' ≤ 32 * c₂ * x →
        L₀ ≤ N' → N' ≤ 8 * U₀ →
        DivisorBounded (4 * B₀ + 3) α → DivisorBounded (4 * B₀ + 3) β →
        RoughSupported (z0Param x) α → SiegelWalfiszAt (4 * B₀ + 3) C_SW_all N' α →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖bilinearDisc a (q₁ * q₂) M' N' α β‖ ≤
          C_st * x / (Real.log x) ^ A :=
      fun N' M' α β hM' hLo hHi hNlo hNhi hDa hDb hRa hSW =>
        hSmallII x N' M' Q₁ Q₂ hx16 hReg hQlo hM' hLo hHi hNlo hNhi α β hDa hDb hRa hSW
    have hFinBound :
        (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ d ∈ Finset.Icc L_D U_D, ∑ e ∈ Finset.Icc L_E U_E, ∑ p ∈ Finset.Icc L_P U_P,
              ∑ m ∈ Finset.Icc L_M U_M, ∑ n ∈ Finset.Icc L_N U_N,
                f_D d * f_E e * f_P p * f_M m * f_N n *
                  apWeightC a (q₁ * q₂) (d * e * p * m * n)‖) ≤
        12 * C_st * x / (Real.log x) ^ A := by
      rcases subproduct_five_cases hDhi hEhi hPhi hDEPlo hL0sqLeU0 hL0pos.le (by linarith) (by linarith) (by linarith)
        with ⟨hD1, hD2⟩ | ⟨hE1, hE2⟩ | ⟨hP1', hP2⟩ | ⟨hDE1, hDE2⟩ | ⟨hDEP1, hDEP2⟩
      ·
        have hD300 : x ^ ((1 : ℝ) / 300) ≤ D := hL0ge300.trans hD1
        have hD3 : 3 ≤ D := h3le300.trans hD300
        have hD2x : D ≤ 2 * x := by linarith only [hD2, h4U0le2x, hU0pos]
        exact vBounds_single_factor_le hx16 hB0 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
          hProdLo hProdHi hD1 hD2 (hNTge1 D (E * P * M * N) (by linarith) hD2 (by linarith only [hProdLo, show D * (E * P * M * N) = D * E * P * M * N by ring]))
          hLD hUD hLE hUE hLP hUP hLM hUM hLN hUN (by linarith)
          (fun A' hA' => ⟨(hCSW A' hA').le, le_max_left _ _⟩)
          hDivD hDivE hDivP hDivM hDivN hRoughD (hSWD hD300 hD3 hD2x) hCallII
      ·
        have hE300 : x ^ ((1 : ℝ) / 300) ≤ E := hL0ge300.trans hE1
        have hE3 : 3 ≤ E := h3le300.trans hE300
        have hE2x : E ≤ 2 * x := by linarith only [hE2, h4U0le2x, hU0pos]
        have hPerm : ∀ q : ℕ,
            (∑ d ∈ Finset.Icc L_D U_D, ∑ e ∈ Finset.Icc L_E U_E, ∑ p ∈ Finset.Icc L_P U_P,
              ∑ m ∈ Finset.Icc L_M U_M, ∑ n ∈ Finset.Icc L_N U_N,
                f_D d * f_E e * f_P p * f_M m * f_N n * apWeightC a q (d * e * p * m * n)) =
            ∑ e ∈ Finset.Icc L_E U_E, ∑ d ∈ Finset.Icc L_D U_D, ∑ p ∈ Finset.Icc L_P U_P,
              ∑ m ∈ Finset.Icc L_M U_M, ∑ n ∈ Finset.Icc L_N U_N,
                f_E e * f_D d * f_P p * f_M m * f_N n * apWeightC a q (e * d * p * m * n) := fun q => by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun d _ =>
            Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
          rw [show d * e * p * m * n = e * d * p * m * n by ring]; ring
        simp_rw [hPerm]
        exact vBounds_single_factor_le hx16 hB0 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
          (by linarith only [hProdLo, show E * D * P * M * N = D * E * P * M * N by ring])
          (by linarith only [hProdHi, show E * D * P * M * N = D * E * P * M * N by ring])
          hE1 hE2 (hNTge1 E (D * P * M * N) (by linarith) hE2 (by linarith only [hProdLo, show E * (D * P * M * N) = D * E * P * M * N by ring]))
          hLE hUE hLD hUD hLP hUP hLM hUM hLN hUN (by linarith)
          (fun A' hA' => ⟨(hCSW A' hA').le, le_max_left _ _⟩)
          hDivE hDivD hDivP hDivM hDivN hRoughE (hSWE hE300 hE3 hE2x) hCallII
      ·
        have hP300 : x ^ ((1 : ℝ) / 300) ≤ P := hL0ge300.trans hP1'
        have hP3 : 3 ≤ P := h3le300.trans hP300
        have hP2x : P ≤ 2 * x := by linarith only [hP2, h4U0le2x, hU0pos]
        have hPerm : ∀ q : ℕ,
            (∑ d ∈ Finset.Icc L_D U_D, ∑ e ∈ Finset.Icc L_E U_E, ∑ p ∈ Finset.Icc L_P U_P,
              ∑ m ∈ Finset.Icc L_M U_M, ∑ n ∈ Finset.Icc L_N U_N,
                f_D d * f_E e * f_P p * f_M m * f_N n * apWeightC a q (d * e * p * m * n)) =
            ∑ p ∈ Finset.Icc L_P U_P, ∑ d ∈ Finset.Icc L_D U_D, ∑ e ∈ Finset.Icc L_E U_E,
              ∑ m ∈ Finset.Icc L_M U_M, ∑ n ∈ Finset.Icc L_N U_N,
                f_P p * f_D d * f_E e * f_M m * f_N n * apWeightC a q (p * d * e * m * n) := fun q => by
          calc
            _ = ∑ d ∈ Finset.Icc L_D U_D, ∑ p ∈ Finset.Icc L_P U_P, ∑ e ∈ Finset.Icc L_E U_E,
                  ∑ m ∈ Finset.Icc L_M U_M, ∑ n ∈ Finset.Icc L_N U_N,
                    f_P p * f_D d * f_E e * f_M m * f_N n * apWeightC a q (p * d * e * m * n) := by
              refine Finset.sum_congr rfl fun d _ => ?_
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun e _ =>
                Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => by
                  rw [show d * e * p * m * n = p * d * e * m * n by ring]; ring
            _ = _ := Finset.sum_comm
        simp_rw [hPerm]
        exact vBounds_single_factor_le hx16 hB0 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
          (by linarith only [hProdLo, show P * D * E * M * N = D * E * P * M * N by ring])
          (by linarith only [hProdHi, show P * D * E * M * N = D * E * P * M * N by ring])
          hP1' hP2 (hNTge1 P (D * E * M * N) (by linarith) hP2 (by linarith only [hProdLo, show P * (D * E * M * N) = D * E * P * M * N by ring]))
          hLP hUP hLD hUD hLE hUE hLM hUM hLN hUN (by linarith)
          (fun A' hA' => ⟨(hCSW A' hA').le, le_max_left _ _⟩)
          hDivP hDivD hDivE hDivM hDivN hRoughP (hSWP hP300 hP3 hP2x) hCallII
      ·
        have hMax300 : x ^ ((1 : ℝ) / 300) ≤ D ∨ x ^ ((1 : ℝ) / 300) ≤ E := by
          by_contra hNeither; push Not at hNeither
          have h1 : D * E < x ^ ((1 : ℝ) / 300) * x ^ ((1 : ℝ) / 300) :=
            mul_lt_mul'' hNeither.1 hNeither.2 (by linarith) (by linarith)
          have h2 : x ^ ((1 : ℝ) / 300) * x ^ ((1 : ℝ) / 300) ≤ x ^ ((1 : ℝ) / 100) := by
            rw [← Real.rpow_add hxPos]
            exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          linarith only [h1, h2, hL0ge100, hDE1]
        have hSWDE : ∀ j ∈ Finset.range 2,
            SiegelWalfiszSubintervalAt (2 * B₀ + 1) C_SW_2 ((2 : ℝ) ^ j * (D * E))
              (restrictedConv (Finset.Icc L_D U_D) (Finset.Icc L_E U_E) f_D f_E) := by
          intro j hj
          have hj2 : j < 2 := Finset.mem_range.mp hj
          have h2jGe1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
          have h2jLe2 : (2 : ℝ) ^ j ≤ 2 := by
            have : j ≤ 1 := by omega
            exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) this).trans_eq (pow_one 2)
          have hDEpos : 0 ≤ D * E := by nlinarith only [hDhalf, hEhalf]
          have hN'ge300 : x ^ ((1 : ℝ) / 300) ≤ (2 : ℝ) ^ j * (D * E) :=
            hL0ge300.trans (hDE1.trans (by nlinarith only [h2jGe1, hDEpos]))
          have hN'ge3 : 3 ≤ (2 : ℝ) ^ j * (D * E) := h3le300.trans hN'ge300
          have hN'le2x : (2 : ℝ) ^ j * (D * E) ≤ 2 * x := by nlinarith only [h2jLe2, hDE2, h4U0le2x, hU0pos, hDEpos]
          rcases hMax300 with hD300 | hE300
          · have hD3 : 3 ≤ D := h3le300.trans hD300
            have hD2x : D ≤ 2 * x := by linarith only [hDhi, h4U0le2x, hU0pos]
            have h2Ele2x : 2 * E ≤ 2 * x := by linarith only [hEhi, h4U0le2x, hU0pos]
            have h := hConv2 x D (2 * E) ((2 : ℝ) ^ j * (D * E)) L_D U_D L_E U_E f_D f_E
              hx16 hD3 (by linarith) hN'ge3 hD300 hD2x h2Ele2x hN'ge300 hN'le2x
              (by nlinarith only [h2jGe1, hDEpos, show D * (2 * E) = 2 * (D * E) by ring])
              hLD hUD (by omega) (hUE.trans (Nat.floor_mono (by linarith)))
              hDivD hDivE hRoughD hRoughE (hSWD hD300 hD3 hD2x)
            simpa only [show B₀ + B₀ + 1 = 2 * B₀ + 1 by ring] using h
          · have hE3 : 3 ≤ E := h3le300.trans hE300
            have hE2x : E ≤ 2 * x := by linarith only [hEhi, h4U0le2x, hU0pos]
            have h2Dle2x : 2 * D ≤ 2 * x := by linarith only [hDhi, h4U0le2x, hU0pos]
            rw [restrictedConv_comm]
            have h := hConv2 x E (2 * D) ((2 : ℝ) ^ j * (D * E)) L_E U_E L_D U_D f_E f_D
              hx16 hE3 (by linarith) hN'ge3 hE300 hE2x h2Dle2x hN'ge300 hN'le2x
              (by nlinarith only [h2jGe1, hDEpos, show E * (2 * D) = 2 * (D * E) by ring])
              hLE hUE (by omega) (hUD.trans (Nat.floor_mono (by linarith)))
              hDivE hDivD hRoughE hRoughD (hSWE hE300 hE3 hE2x)
            simpa only [show B₀ + B₀ + 1 = 2 * B₀ + 1 by ring] using h
        have hSge1 : 1 ≤ D * E := by linarith only [h3le300, hL0ge300, hDE1]
        exact vBounds_two_factor_le hx16 hB0 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
          hProdLo hProdHi hDE1 hDE2
          (hNTge1 (D * E) (P * M * N) (by positivity) hDE2 (by linarith only [hProdLo, show (D * E) * (P * M * N) = D * E * P * M * N by ring]))
          hSge1 hLD hUD hLE hUE hLP hUP hLM hUM hLN hUN
          (fun A' _ => ⟨(hCSW2pos A').le, (le_max_left _ _).trans (le_max_right _ _)⟩)
          hDivD hDivE hDivP hDivM hDivN hRoughD hRoughE hSWDE hCallII
      ·
        exact vBounds_good_box_case5_le hx16 hB0 hDhalf hEhalf hP1 hMhalf hNhalf hDhi hEhi hPhi
          hDEP1 hDEP2 rfl rfl hProdLo hProdHi hL0ge100 hL0ge300 h3le300 hU0pos h4U0sq h4U0le2x hNTge1
          hLD hUD hLE hUE hLP hUP hLM hUM hLN hUN hDivD hDivE hDivP hDivM hDivN
          hRoughD hRoughE hRoughP hSWD hSWE hSWP
          (fun A' _ => ⟨(hCSW3pos A').le, (le_max_right _ _).trans (le_max_right _ _)⟩)
          hConv3 hCallII
    exact hFinBound.trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hxPos.le) (by positivity))
  ·
    have hSmall := vBounds_small_x_le (a := a) (A := A) (B₀ := B₀) (c₂ := c₂) (X₀ := X₀)
      (f_D := f_D) (f_E := f_E) (f_P := f_P) (f_M := f_M) (f_N := f_N) (fun _ _ _ => True)
      hA (lt_of_lt_of_le hc1 hc12) hx16 (lt_of_not_ge hxBig) hQ1 hQ2 hQleX
      hDhalf hEhalf hP1 hMhalf hNhalf hProdHi hLD hUD hLE hUE hLP hUP hLM hUM hLN hUN
      hDivD hDivE hDivP hDivM hDivN
    simp only [↓reduceIte] at hSmall
    have hCsmLe : 256 * c₂ * X₀ ^ 2 * ((32 * c₂ * X₀ + 1) ^ (5 * k₀)) * (Real.log X₀) ^ A ≤ max C_big C_small := by
      have : C_small ≤ max C_big C_small := le_max_right _ _
      dsimp [C_small] at this; linarith only [this]
    exact hSmall.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCsmLe hxPos.le) (by positivity))

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 4600 in
private lemma vBounds_short_interval_split_eq
    {a : ℤ} {P : ℝ} {L_D U_D L_E U_E L_P U_P L_M U_M L_N U_N J q : ℕ}
    {α β π_p γ ν : ℕ → ℂ} {strictD : Bool}
    (hJge1 : 1 ≤ J) (hLP : ⌊P⌋₊ < L_P) (hUP : U_P ≤ ⌊2 * P⌋₊) :
    let step : ℕ := (⌊2 * P⌋₊ - ⌊P⌋₊) / J + 1
    let P_j : ℕ → ℝ := fun j => ((⌊P⌋₊ + j * step + 1 : ℕ) : ℝ)
    let All := ((Finset.Icc L_D U_D ×ˢ Finset.Icc L_E U_E) ×ˢ Finset.Icc L_P U_P) ×ˢ
      (Finset.Icc L_M U_M ×ˢ Finset.Icc L_N U_N)
    let condD : ℕ → ℕ → Prop := fun p d => if strictD then IsRoughGt (p : ℝ) d else RoughWindows.IsRoughGe (p : ℝ) d
    let Bad_all := All.filter (fun t =>
      let j := (t.1.2 - (⌊P⌋₊ + 1)) / step
      (RoughWindows.IsRoughGe (P_j j) t.1.1.1 ∧ RoughWindows.IsRoughGe (P_j j) t.2.2) ∧
      ¬ (condD t.1.2 t.1.1.1 ∧ RoughWindows.IsRoughGe (t.1.2 : ℝ) t.2.2))
    (∑ d ∈ Finset.Icc L_D U_D, ∑ e ∈ Finset.Icc L_E U_E, ∑ p ∈ Finset.Icc L_P U_P,
      ∑ m ∈ Finset.Icc L_M U_M, ∑ n ∈ Finset.Icc L_N U_N,
        if (if strictD then IsRoughGt (p : ℝ) d else RoughWindows.IsRoughGe (p : ℝ) d) ∧ RoughWindows.IsRoughGe (p : ℝ) n
        then α d * β e * π_p p * γ m * ν n * apWeightC a q (d * e * p * m * n) else 0) =
    (∑ j ∈ Finset.range J,
      ∑ d ∈ Finset.Icc L_D U_D, ∑ e ∈ Finset.Icc L_E U_E,
        ∑ p ∈ Finset.Icc (max L_P (⌊P⌋₊ + j * step + 1)) (min U_P (⌊P⌋₊ + (j + 1) * step)),
          ∑ m ∈ Finset.Icc L_M U_M, ∑ n ∈ Finset.Icc L_N U_N,
            (if RoughWindows.IsRoughGe (P_j j) d then α d else 0) * β e * π_p p * γ m *
              (if RoughWindows.IsRoughGe (P_j j) n then ν n else 0) * apWeightC a q (d * e * p * m * n)) -
    (∑ t ∈ Bad_all,
      α t.1.1.1 * β t.1.1.2 * π_p t.1.2 * γ t.2.1 * ν t.2.2 *
        apWeightC a q (t.1.1.1 * t.1.1.2 * t.1.2 * t.2.1 * t.2.2)) := by
  intro step P_j All condD Bad_all
  let F : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) → ℂ := fun t =>
    α t.1.1.1 * β t.1.1.2 * π_p t.1.2 * γ t.2.1 * ν t.2.2 *
      apWeightC a q (t.1.1.1 * t.1.1.2 * t.1.2 * t.2.1 * t.2.2)
  let Target := All.filter (fun t => condD t.1.2 t.1.1.1 ∧ RoughWindows.IsRoughGe (t.1.2 : ℝ) t.2.2)
  let Good_all := All.filter (fun t =>
    let j := (t.1.2 - (⌊P⌋₊ + 1)) / step
    RoughWindows.IsRoughGe (P_j j) t.1.1.1 ∧ RoughWindows.IsRoughGe (P_j j) t.2.2)
  have hStepPos : 0 < step := Nat.succ_pos _
  have hTargetEq :
      (∑ d ∈ Finset.Icc L_D U_D, ∑ e ∈ Finset.Icc L_E U_E, ∑ p ∈ Finset.Icc L_P U_P,
        ∑ m ∈ Finset.Icc L_M U_M, ∑ n ∈ Finset.Icc L_N U_N,
          if (if strictD then IsRoughGt (p : ℝ) d else RoughWindows.IsRoughGe (p : ℝ) d) ∧ RoughWindows.IsRoughGe (p : ℝ) n
          then α d * β e * π_p p * γ m * ν n * apWeightC a q (d * e * p * m * n) else 0) =
      (∑ t ∈ Good_all, F t) - (∑ t ∈ Bad_all, F t) := by
    have hNest :
        (∑ d ∈ Finset.Icc L_D U_D, ∑ e ∈ Finset.Icc L_E U_E, ∑ p ∈ Finset.Icc L_P U_P,
          ∑ m ∈ Finset.Icc L_M U_M, ∑ n ∈ Finset.Icc L_N U_N,
            if (if strictD then IsRoughGt (p : ℝ) d else RoughWindows.IsRoughGe (p : ℝ) d) ∧ RoughWindows.IsRoughGe (p : ℝ) n
            then α d * β e * π_p p * γ m * ν n * apWeightC a q (d * e * p * m * n) else 0) =
        ∑ t ∈ Target, F t := by
      dsimp [Target, All, F, condD]
      rw [Finset.sum_filter, Finset.sum_product, Finset.sum_product, Finset.sum_product]
      refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ =>
        Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_product]
    rw [hNest]
    have hSub : Target ⊆ Good_all := by
      intro t ht
      obtain ⟨htAll, hC1, hC2⟩ := Finset.mem_filter.mp ht
      have hpLo : ⌊P⌋₊ + 1 ≤ t.1.2 := by
        have := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp htAll).1).2).1; omega
      have hPjLe : P_j ((t.1.2 - (⌊P⌋₊ + 1)) / step) ≤ (t.1.2 : ℝ) := by
        dsimp [P_j]
        have h1 : ((t.1.2 - (⌊P⌋₊ + 1)) / step) * step ≤ t.1.2 - (⌊P⌋₊ + 1) := Nat.div_mul_le_self _ _
        exact_mod_cast (by omega : ⌊P⌋₊ + ((t.1.2 - (⌊P⌋₊ + 1)) / step) * step + 1 ≤ t.1.2)
      refine Finset.mem_filter.mpr ⟨htAll, fun r hr hrd => ?_, fun r hr hrd => hPjLe.trans (hC2 r hr hrd)⟩
      dsimp [condD] at hC1
      cases strictD
      · simp only [Bool.false_eq_true, ↓reduceIte] at hC1; exact hPjLe.trans (hC1 r hr hrd)
      · simp only [↓reduceIte] at hC1; exact hPjLe.trans (hC1 r hr hrd).le
    have hSdiff : Good_all \ Target = Bad_all := by
      ext t
      rw [Finset.mem_sdiff]
      dsimp only [Good_all, Target, Bad_all]
      simp only [Finset.mem_filter]; tauto
    have hAdd := Finset.sum_sdiff hSub (f := F)
    rw [hSdiff] at hAdd
    exact eq_sub_of_add_eq' hAdd
  have hGoodSplit :
      (∑ t ∈ Good_all, F t) =
      ∑ j ∈ Finset.range J,
        ∑ d ∈ Finset.Icc L_D U_D, ∑ e ∈ Finset.Icc L_E U_E,
          ∑ p ∈ Finset.Icc (max L_P (⌊P⌋₊ + j * step + 1)) (min U_P (⌊P⌋₊ + (j + 1) * step)),
            ∑ m ∈ Finset.Icc L_M U_M, ∑ n ∈ Finset.Icc L_N U_N,
              (if RoughWindows.IsRoughGe (P_j j) d then α d else 0) * β e * π_p p * γ m *
                (if RoughWindows.IsRoughGe (P_j j) n then ν n else 0) * apWeightC a q (d * e * p * m * n) := by
    have hPart : Good_all = (Finset.range J).biUnion (fun j =>
        Good_all.filter (fun t => (t.1.2 - (⌊P⌋₊ + 1)) / step = j)) := by
      ext t; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      constructor
      · intro ht
        refine ⟨(t.1.2 - (⌊P⌋₊ + 1)) / step, ?_, ht, rfl⟩
        have hpI := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1).2
        have hpHi : t.1.2 ≤ ⌊2 * P⌋₊ := (Finset.mem_Icc.mp hpI).2.trans hUP
        rw [Nat.div_lt_iff_lt_mul hStepPos]
        have hJstep : ⌊2 * P⌋₊ - ⌊P⌋₊ < J * step := by
          dsimp [step]
          have hdm := Nat.div_add_mod (⌊2 * P⌋₊ - ⌊P⌋₊) J
          have hmod : (⌊2 * P⌋₊ - ⌊P⌋₊) % J < J := Nat.mod_lt _ (by omega)
          nlinarith only [hdm, hmod, hJge1]
        omega
      · rintro ⟨_, _, ht, _⟩; exact ht
    have hDisj : Set.PairwiseDisjoint (↑(Finset.range J) : Set ℕ)
        (fun j => Good_all.filter (fun t => (t.1.2 - (⌊P⌋₊ + 1)) / step = j)) := by
      intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro t hi hj; exact hij ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)
    rw [hPart, Finset.sum_biUnion hDisj]
    refine Finset.sum_congr rfl fun j _ => ?_
    let I_Pj := Finset.Icc (max L_P (⌊P⌋₊ + j * step + 1)) (min U_P (⌊P⌋₊ + (j + 1) * step))
    let All_j := ((Finset.Icc L_D U_D ×ˢ Finset.Icc L_E U_E) ×ˢ I_Pj) ×ˢ
      (Finset.Icc L_M U_M ×ˢ Finset.Icc L_N U_N)
    have hSetEq : Good_all.filter (fun t => (t.1.2 - (⌊P⌋₊ + 1)) / step = j) =
        All_j.filter (fun t => RoughWindows.IsRoughGe (P_j j) t.1.1.1 ∧ RoughWindows.IsRoughGe (P_j j) t.2.2) := by
      ext t
      simp only [Finset.mem_filter, Good_all, All, All_j, I_Pj, Finset.mem_product, Finset.mem_Icc,
        max_le_iff, le_min_iff]
      constructor
      · rintro ⟨⟨⟨⟨⟨hd, he⟩, hp1, hp2⟩, hm, hn⟩, hGeD, hGeN⟩, hjeq⟩
        have hdm := Nat.div_add_mod (t.1.2 - (⌊P⌋₊ + 1)) step
        rw [Nat.mul_comm step] at hdm
        have hmod : (t.1.2 - (⌊P⌋₊ + 1)) % step < step := Nat.mod_lt _ hStepPos
        have hSub : t.1.2 - (⌊P⌋₊ + 1) + (⌊P⌋₊ + 1) = t.1.2 := by omega
        rw [hjeq] at hdm hGeD hGeN
        refine ⟨⟨⟨⟨hd, he⟩, ⟨hp1, by omega⟩, ⟨hp2, by rw [Nat.add_mul, one_mul]; omega⟩⟩, hm, hn⟩, hGeD, hGeN⟩
      · rintro ⟨⟨⟨⟨hd, he⟩, ⟨hp1, hpLo⟩, ⟨hp2, hpHi⟩⟩, hm, hn⟩, hGeD, hGeN⟩
        have hjeq : (t.1.2 - (⌊P⌋₊ + 1)) / step = j := by
          have hlo : j * step ≤ t.1.2 - (⌊P⌋₊ + 1) := by omega
          have hhi : t.1.2 - (⌊P⌋₊ + 1) < (j + 1) * step := by omega
          exact Nat.le_antisymm (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hStepPos).mpr hhi))
            ((Nat.le_div_iff_mul_le hStepPos).mpr hlo)
        refine ⟨⟨⟨⟨⟨hd, he⟩, hp1, hp2⟩, hm, hn⟩, ?_, ?_⟩, hjeq⟩ <;> rwa [hjeq]
    rw [hSetEq, Finset.sum_filter, Finset.sum_product, Finset.sum_product, Finset.sum_product]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ =>
      Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    dsimp [F]
    by_cases hD : RoughWindows.IsRoughGe (P_j j) d <;> by_cases hN : RoughWindows.IsRoughGe (P_j j) n <;> simp [hD, hN]
  rw [hTargetEq, hGoodSplit]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 4600 in
private lemma vBounds_large_x_Pbig_le
    {a : ℤ} {ε A B₀ c₁ c₂ C_bad C_box x D E P M N Q₁ Q₂ : ℝ} {C_SW : ℝ → ℝ}
    {E_J L_D U_D L_E U_E L_P U_P L_M U_M L_N U_N : ℕ}
    {α β π_p γ ν : ℕ → ℂ} {strictD : Bool}
    (hx16 : 16 ≤ x) (hReg : MaynardModuliRegion x ε Q₁ Q₂)
    (hQlo : x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂)
    (h2Q34 : 2 * Q₁ * Q₂ ≤ x ^ ((3 : ℝ) / 4))
    (hDhalf : (1 : ℝ) / 2 ≤ D) (hEhalf : (1 : ℝ) / 2 ≤ E) (hP1 : 1 ≤ P)
    (hMhalf : (1 : ℝ) / 2 ≤ M) (hNhalf : (1 : ℝ) / 2 ≤ N)
    (hDhi : D ≤ z1Param x ε) (hEhi : E ≤ z1Param x ε) (hPhi : P ≤ z1Param x ε)
    (hDEPlo : x ^ (1 - 25 * internalEps ε) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8) ≤ D * E * P)
    (hProdLo : c₁ * x ≤ D * E * P * M * N) (hProdHi : D * E * P * M * N ≤ c₂ * x)
    (hPbig : (2 : ℝ) * (Real.log x) ^ E_J ≤ P)
    (hLD : ⌊D⌋₊ < L_D) (hUD : U_D ≤ ⌊2 * D⌋₊)
    (hLE : ⌊E⌋₊ < L_E) (hUE : U_E ≤ ⌊2 * E⌋₊)
    (hLP : ⌊P⌋₊ < L_P) (hUP : U_P ≤ ⌊2 * P⌋₊)
    (hLM : ⌊M⌋₊ < L_M) (hUM : U_M ≤ ⌊2 * M⌋₊)
    (hLN : ⌊N⌋₊ < L_N) (hUN : U_N ≤ ⌊2 * N⌋₊)
    (hDivα : DivisorBounded B₀ α) (hDivβ : DivisorBounded B₀ β) (hDivπ : DivisorBounded B₀ π_p)
    (hDivγ : DivisorBounded B₀ γ) (hDivν : DivisorBounded B₀ ν)
    (hRoughα : RoughSupported (z0Param x) α) (hRoughβ : RoughSupported (z0Param x) β)
    (hRoughπ : RoughSupported (z0Param x) π_p)
    (hSWα : ∀ P' : ℝ, x ^ ((1 : ℝ) / 300) ≤ D → 3 ≤ D → D ≤ 2 * x →
      SiegelWalfiszSubintervalAt B₀ C_SW D (fun d => if RoughWindows.IsRoughGe P' d then α d else 0))
    (hSWβ : x ^ ((1 : ℝ) / 300) ≤ E → 3 ≤ E → E ≤ 2 * x → SiegelWalfiszSubintervalAt B₀ C_SW E β)
    (hSWπ : x ^ ((1 : ℝ) / 300) ≤ P → 3 ≤ P → P ≤ 2 * x → SiegelWalfiszSubintervalAt B₀ C_SW P π_p)
    (hCboxPos : 0 < C_box)
    (hBad : ∀ (x D E P M N Q₁ Q₂ : ℝ) (L_D U_D L_E U_E L_P U_P L_M U_M L_N U_N : ℕ)
      (α β π_p γ ν : ℕ → ℂ) (strictD : Bool),
      16 ≤ x → 1 ≤ Q₁ → 1 ≤ Q₂ → 2 * Q₁ * Q₂ ≤ x ^ ((3 : ℝ) / 4) →
      (1 : ℝ) / 2 ≤ D → (1 : ℝ) / 2 ≤ E → 1 ≤ P → (1 : ℝ) / 2 ≤ M → (1 : ℝ) / 2 ≤ N →
      D * E * P * M * N ≤ c₂ * x → (2 : ℝ) * (Real.log x) ^ E_J ≤ P →
      ⌊D⌋₊ < L_D → U_D ≤ ⌊2 * D⌋₊ → ⌊E⌋₊ < L_E → U_E ≤ ⌊2 * E⌋₊ →
      ⌊P⌋₊ < L_P → U_P ≤ ⌊2 * P⌋₊ → ⌊M⌋₊ < L_M → U_M ≤ ⌊2 * M⌋₊ →
      ⌊N⌋₊ < L_N → U_N ≤ ⌊2 * N⌋₊ →
      DivisorBounded B₀ α → DivisorBounded B₀ β → DivisorBounded B₀ π_p →
      DivisorBounded B₀ γ → DivisorBounded B₀ ν →
      let J : ℕ := ⌊(Real.log x) ^ E_J⌋₊
      let step : ℕ := (⌊2 * P⌋₊ - ⌊P⌋₊) / J + 1
      let P_j : ℕ → ℝ := fun j => ((⌊P⌋₊ + j * step + 1 : ℕ) : ℝ)
      let condD : ℕ → ℕ → Prop := fun p d => if strictD then IsRoughGt (p : ℝ) d else RoughWindows.IsRoughGe (p : ℝ) d
      let Bad_all := (((Finset.Icc L_D U_D ×ˢ Finset.Icc L_E U_E) ×ˢ Finset.Icc L_P U_P) ×ˢ
        (Finset.Icc L_M U_M ×ˢ Finset.Icc L_N U_N)).filter (fun t =>
          let j := (t.1.2 - (⌊P⌋₊ + 1)) / step
          (RoughWindows.IsRoughGe (P_j j) t.1.1.1 ∧ RoughWindows.IsRoughGe (P_j j) t.2.2) ∧
          ¬ (condD t.1.2 t.1.1.1 ∧ RoughWindows.IsRoughGe (t.1.2 : ℝ) t.2.2))
      ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ t ∈ Bad_all, α t.1.1.1 * β t.1.1.2 * π_p t.1.2 * γ t.2.1 * ν t.2.2 *
              apWeightC a (q₁ * q₂) (t.1.1.1 * t.1.1.2 * t.1.2 * t.2.1 * t.2.2)‖ ≤
        C_bad * x / (Real.log x) ^ A)
    (hBox : ∀ (x D E P M N Q₁ Q₂ : ℝ) (L_D U_D L_E U_E L_P U_P L_M U_M L_N U_N : ℕ)
      (α β π_p γ ν : ℕ → ℂ),
      16 ≤ x → MaynardModuliRegion x ε Q₁ Q₂ →
      x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂ →
      (1 : ℝ) / 2 ≤ D → (1 : ℝ) / 2 ≤ E → 1 ≤ P → (1 : ℝ) / 2 ≤ M → (1 : ℝ) / 2 ≤ N →
      D ≤ z1Param x ε → E ≤ z1Param x ε → P ≤ z1Param x ε →
      x ^ (1 - 25 * internalEps ε) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8) ≤ D * E * P →
      c₁ * x ≤ D * E * P * M * N → D * E * P * M * N ≤ c₂ * x →
      ⌊D⌋₊ < L_D → U_D ≤ ⌊2 * D⌋₊ → ⌊E⌋₊ < L_E → U_E ≤ ⌊2 * E⌋₊ →
      ⌊P⌋₊ < L_P → U_P ≤ ⌊2 * P⌋₊ → ⌊M⌋₊ < L_M → U_M ≤ ⌊2 * M⌋₊ →
      ⌊N⌋₊ < L_N → U_N ≤ ⌊2 * N⌋₊ →
      DivisorBounded B₀ α → DivisorBounded B₀ β → DivisorBounded B₀ π_p →
      DivisorBounded B₀ γ → DivisorBounded B₀ ν →
      RoughSupported (z0Param x) α → RoughSupported (z0Param x) β → RoughSupported (z0Param x) π_p →
      (x ^ ((1 : ℝ) / 300) ≤ D → 3 ≤ D → D ≤ 2 * x → SiegelWalfiszSubintervalAt B₀ C_SW D α) →
      (x ^ ((1 : ℝ) / 300) ≤ E → 3 ≤ E → E ≤ 2 * x → SiegelWalfiszSubintervalAt B₀ C_SW E β) →
      (x ^ ((1 : ℝ) / 300) ≤ P → 3 ≤ P → P ≤ 2 * x → SiegelWalfiszSubintervalAt B₀ C_SW P π_p) →
      ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ d ∈ Finset.Icc L_D U_D, ∑ e ∈ Finset.Icc L_E U_E, ∑ p ∈ Finset.Icc L_P U_P,
            ∑ m ∈ Finset.Icc L_M U_M, ∑ n ∈ Finset.Icc L_N U_N,
              α d * β e * π_p p * γ m * ν n * apWeightC a (q₁ * q₂) (d * e * p * m * n)‖ ≤
        C_box * x / (Real.log x) ^ (A + (E_J : ℝ))) :
    ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
        ‖∑ d ∈ Finset.Icc L_D U_D, ∑ e ∈ Finset.Icc L_E U_E, ∑ p ∈ Finset.Icc L_P U_P,
          ∑ m ∈ Finset.Icc L_M U_M, ∑ n ∈ Finset.Icc L_N U_N,
            if (if strictD then IsRoughGt (p : ℝ) d else RoughWindows.IsRoughGe (p : ℝ) d) ∧ RoughWindows.IsRoughGe (p : ℝ) n
            then α d * β e * π_p p * γ m * ν n * apWeightC a (q₁ * q₂) (d * e * p * m * n) else 0‖ ≤
      (C_bad + C_box) * x / (Real.log x) ^ A := by
  have hxPos : 0 < x := by linarith
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith)
  have hQ1 := hReg.1
  have hQ2 := hReg.2.1
  let condD : ℕ → ℕ → Prop := fun p d => if strictD then IsRoughGt (p : ℝ) d else RoughWindows.IsRoughGe (p : ℝ) d
  let J : ℕ := ⌊(Real.log x) ^ E_J⌋₊
  let step : ℕ := (⌊2 * P⌋₊ - ⌊P⌋₊) / J + 1
  let P_j : ℕ → ℝ := fun j => ((⌊P⌋₊ + j * step + 1 : ℕ) : ℝ)
  let All := ((Finset.Icc L_D U_D ×ˢ Finset.Icc L_E U_E) ×ˢ Finset.Icc L_P U_P) ×ˢ
    (Finset.Icc L_M U_M ×ˢ Finset.Icc L_N U_N)
  let F : ℕ → ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) → ℂ := fun q t =>
    α t.1.1.1 * β t.1.1.2 * π_p t.1.2 * γ t.2.1 * ν t.2.2 *
      apWeightC a q (t.1.1.1 * t.1.1.2 * t.1.2 * t.2.1 * t.2.2)
  let Bad_all := All.filter (fun t =>
    let j := (t.1.2 - (⌊P⌋₊ + 1)) / step
    (RoughWindows.IsRoughGe (P_j j) t.1.1.1 ∧ RoughWindows.IsRoughGe (P_j j) t.2.2) ∧
    ¬ (condD t.1.2 t.1.1.1 ∧ RoughWindows.IsRoughGe (t.1.2 : ℝ) t.2.2))
  have hJge1 : 1 ≤ J := Nat.le_floor (one_le_pow₀ (by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]))
  have hJlePow : (J : ℝ) ≤ (Real.log x) ^ E_J := Nat.floor_le (by positivity)
  let boxSum : ℕ → ℕ → ℂ := fun q j =>
    ∑ d ∈ Finset.Icc L_D U_D, ∑ e ∈ Finset.Icc L_E U_E,
      ∑ p ∈ Finset.Icc (max L_P (⌊P⌋₊ + j * step + 1)) (min U_P (⌊P⌋₊ + (j + 1) * step)),
        ∑ m ∈ Finset.Icc L_M U_M, ∑ n ∈ Finset.Icc L_N U_N,
          (if RoughWindows.IsRoughGe (P_j j) d then α d else 0) * β e * π_p p * γ m *
            (if RoughWindows.IsRoughGe (P_j j) n then ν n else 0) * apWeightC a q (d * e * p * m * n)
  have hSplitEq : ∀ q : ℕ,
      (∑ d ∈ Finset.Icc L_D U_D, ∑ e ∈ Finset.Icc L_E U_E, ∑ p ∈ Finset.Icc L_P U_P,
        ∑ m ∈ Finset.Icc L_M U_M, ∑ n ∈ Finset.Icc L_N U_N,
          if (if strictD then IsRoughGt (p : ℝ) d else RoughWindows.IsRoughGe (p : ℝ) d) ∧ RoughWindows.IsRoughGe (p : ℝ) n
          then α d * β e * π_p p * γ m * ν n * apWeightC a q (d * e * p * m * n) else 0) =
      (∑ j ∈ Finset.range J, boxSum q j) - (∑ t ∈ Bad_all, F q t) := fun q =>
    vBounds_short_interval_split_eq (a := a) (α := α) (β := β) (π_p := π_p) (γ := γ) (ν := ν)
      (strictD := strictD) hJge1 hLP hUP
  have hBadBd := hBad x D E P M N Q₁ Q₂ L_D U_D L_E U_E L_P U_P L_M U_M L_N U_N α β π_p γ ν strictD
    hx16 hQ1 hQ2 h2Q34 hDhalf hEhalf hP1 hMhalf hNhalf hProdHi hPbig
    hLD hUD hLE hUE hLP hUP hLM hUM hLN hUN hDivα hDivβ hDivπ hDivγ hDivν
  have hEachBox : ∀ j ∈ Finset.range J,
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖boxSum (q₁ * q₂) j‖) ≤
      C_box * x / (Real.log x) ^ (A + (E_J : ℝ)) := by
    intro j _
    have hDivD' : DivisorBounded B₀ (fun d => if RoughWindows.IsRoughGe (P_j j) d then α d else 0) := fun d hd => by
      dsimp only; split_ifs
      · exact hDivα d hd
      · rw [norm_zero]; exact Real.rpow_nonneg (Nat.cast_nonneg _) B₀
    have hDivN' : DivisorBounded B₀ (fun n => if RoughWindows.IsRoughGe (P_j j) n then ν n else 0) := fun n hn => by
      dsimp only; split_ifs
      · exact hDivν n hn
      · rw [norm_zero]; exact Real.rpow_nonneg (Nat.cast_nonneg _) B₀
    have hRoughD' : RoughSupported (z0Param x) (fun d => if RoughWindows.IsRoughGe (P_j j) d then α d else 0) := fun d hd => by
      dsimp only at hd; split_ifs at hd
      · exact hRoughα d hd
      · exact absurd rfl hd
    exact hBox x D E P M N Q₁ Q₂ L_D U_D L_E U_E
      (max L_P (⌊P⌋₊ + j * step + 1)) (min U_P (⌊P⌋₊ + (j + 1) * step)) L_M U_M L_N U_N
      (fun d => if RoughWindows.IsRoughGe (P_j j) d then α d else 0) β π_p γ
      (fun n => if RoughWindows.IsRoughGe (P_j j) n then ν n else 0)
      hx16 hReg hQlo hDhalf hEhalf hP1 hMhalf hNhalf hDhi hEhi hPhi hDEPlo hProdLo hProdHi
      hLD hUD hLE hUE (lt_of_lt_of_le hLP (le_max_left _ _)) ((min_le_left _ _).trans hUP)
      hLM hUM hLN hUN hDivD' hDivβ hDivπ hDivγ hDivN' hRoughD' hRoughβ hRoughπ
      (hSWα (P_j j)) hSWβ hSWπ
  have hGoodSum :
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ j ∈ Finset.range J, boxSum (q₁ * q₂) j‖) ≤
      C_box * x / (Real.log x) ^ A := by
    have hTri : ∀ q₁ q₂ : ℕ, ‖∑ j ∈ Finset.range J, boxSum (q₁ * q₂) j‖ ≤
        ∑ j ∈ Finset.range J, ‖boxSum (q₁ * q₂) j‖ := fun _ _ => norm_sum_le _ _
    have hSwap :
        (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ∑ j ∈ Finset.range J, ‖boxSum (q₁ * q₂) j‖) =
        ∑ j ∈ Finset.range J,
          ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
            ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
              ‖boxSum (q₁ * q₂) j‖ := by
      calc
        _ = ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
              ∑ j ∈ Finset.range J, ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
                ‖boxSum (q₁ * q₂) j‖ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    calc
      _ ≤ ∑ j ∈ Finset.range J, (C_box * x / (Real.log x) ^ (A + (E_J : ℝ))) :=
        ((Finset.sum_le_sum fun q₁ _ => Finset.sum_le_sum fun q₂ _ => hTri q₁ q₂).trans_eq hSwap).trans
          (Finset.sum_le_sum hEachBox)
      _ = (J : ℝ) * (C_box * x / (Real.log x) ^ (A + (E_J : ℝ))) := by simp
      _ ≤ (Real.log x) ^ E_J * (C_box * x / (Real.log x) ^ (A + (E_J : ℝ))) :=
        mul_le_mul_of_nonneg_right hJlePow (div_nonneg (mul_nonneg hCboxPos.le hxPos.le) (Real.rpow_nonneg hlogPos.le _))
      _ = C_box * x / (Real.log x) ^ A := by
        rw [Real.rpow_add hlogPos, Real.rpow_natCast]
        field_simp [(Real.rpow_pos_of_pos hlogPos A).ne', (pow_pos hlogPos E_J).ne']
  simp_rw [hSplitEq]
  calc
    _ ≤ (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ j ∈ Finset.range J, boxSum (q₁ * q₂) j‖) +
        (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ t ∈ Bad_all, F (q₁ * q₂) t‖) := by
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun q₁ _ => Finset.sum_le_sum fun q₂ _ => norm_sub_le _ _
    _ ≤ C_box * x / (Real.log x) ^ A + C_bad * x / (Real.log x) ^ A := add_le_add hGoodSum hBadBd
    _ = (C_bad + C_box) * x / (Real.log x) ^ A := by ring

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 4600 in
theorem vBounds_of_smallTypeII
    (hFouvry : PropFouvryHyp) (hSmallDiv : PropSmallDivisorHyp)
    {a : ℤ} (ha : a ≠ 0) {ε A B₀ c₁ c₂ : ℝ} {C_SW : ℝ → ℝ}
    (hε : 0 < ε) (hA : 0 < A) (hB0 : 1 ≤ B₀) (hc1 : 0 < c₁) (hc12 : c₁ ≤ c₂)
    (hCSW : ∀ A', 1 < A' → 0 < C_SW A') :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x D E P M N Q₁ Q₂ : ℝ) (L_D U_D L_E U_E L_P U_P L_M U_M L_N U_N : ℕ)
        (α β π_p γ ν : ℕ → ℂ) (strictD : Bool),
        16 ≤ x →
        MaynardModuliRegion x ε Q₁ Q₂ →
        x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂ →
        (1 : ℝ) / 2 ≤ D → (1 : ℝ) / 2 ≤ E → 1 ≤ P → (1 : ℝ) / 2 ≤ M → (1 : ℝ) / 2 ≤ N →
        D ≤ z1Param x ε → E ≤ z1Param x ε → P ≤ z1Param x ε →
        x ^ (1 - 25 * internalEps ε) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8) ≤ D * E * P →
        c₁ * x ≤ D * E * P * M * N → D * E * P * M * N ≤ c₂ * x →
        ⌊D⌋₊ < L_D → U_D ≤ ⌊2 * D⌋₊ →
        ⌊E⌋₊ < L_E → U_E ≤ ⌊2 * E⌋₊ →
        ⌊P⌋₊ < L_P → U_P ≤ ⌊2 * P⌋₊ →
        ⌊M⌋₊ < L_M → U_M ≤ ⌊2 * M⌋₊ →
        ⌊N⌋₊ < L_N → U_N ≤ ⌊2 * N⌋₊ →
        DivisorBounded B₀ α → DivisorBounded B₀ β → DivisorBounded B₀ π_p →
        DivisorBounded B₀ γ → DivisorBounded B₀ ν →
        RoughSupported (z0Param x) α → RoughSupported (z0Param x) β → RoughSupported (z0Param x) π_p →
        (∀ P' : ℝ, x ^ ((1 : ℝ) / 300) ≤ D → 3 ≤ D → D ≤ 2 * x →
          SiegelWalfiszSubintervalAt B₀ C_SW D (fun d => if RoughWindows.IsRoughGe P' d then α d else 0)) →
        (x ^ ((1 : ℝ) / 300) ≤ E → 3 ≤ E → E ≤ 2 * x → SiegelWalfiszSubintervalAt B₀ C_SW E β) →
        (x ^ ((1 : ℝ) / 300) ≤ P → 3 ≤ P → P ≤ 2 * x → SiegelWalfiszSubintervalAt B₀ C_SW P π_p) →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ d ∈ Finset.Icc L_D U_D, ∑ e ∈ Finset.Icc L_E U_E, ∑ p ∈ Finset.Icc L_P U_P,
              ∑ m ∈ Finset.Icc L_M U_M, ∑ n ∈ Finset.Icc L_N U_N,
                (if (if strictD then IsRoughGt (p : ℝ) d else RoughWindows.IsRoughGe (p : ℝ) d) ∧ RoughWindows.IsRoughGe (p : ℝ) n
                 then α d * β e * π_p p * γ m * ν n * apWeightC a (q₁ * q₂) (d * e * p * m * n) else 0)‖ ≤
          C * x / (Real.log x) ^ A := by
  let k₀ : ℕ := ⌈B₀⌉₊
  obtain ⟨B_s, hBs⟩ : ∃ B_s : ℕ, B_s = 2 ^ (20 * k₀ + 8) + 2 ^ 8 + 10 := ⟨_, rfl⟩
  obtain ⟨E_J, hEJ⟩ : ∃ E_J : ℕ, E_J = 2 * (⌈A⌉₊ + B_s + 2) := ⟨_, rfl⟩
  obtain ⟨C_bad, hCbadPos, hBad⟩ := h5SmallTypeII_vBounds_bad_set_apC_le a B_s E_J hB0 (by linarith) hA hBs hEJ
  obtain ⟨C_box, hCboxPos, hBox⟩ := vBounds_good_box_le hFouvry hSmallDiv ha hε
    (show 0 < A + (E_J : ℝ) by positivity) hB0 hc1 hc12 hCSW

  have hEv : ∀ᶠ x : ℝ in atTop,
      4 * (Real.log x) ^ E_J ≤ z0Param x ∧ (2 : ℝ) ≤ x ^ ((19 : ℝ) / 84) := by
    have hz := z0Param_eventually_ge_log_rpow ((E_J : ℝ) + 2)
    have h2 : ∀ᶠ x : ℝ in atTop, (2 : ℝ) ≤ x ^ ((19 : ℝ) / 84) := by
      filter_upwards [eventually_ge_atTop ((2 : ℝ) ^ ((84 : ℝ) / 19))] with x hx
      have h := Real.rpow_le_rpow (by positivity) hx (by norm_num : (0 : ℝ) ≤ 19 / 84)
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at h
      simpa only [show (84 : ℝ) / 19 * (19 / 84) = 1 by norm_num, Real.rpow_one] using h
    filter_upwards [hz, h2, eventually_ge_atTop (16 : ℝ)] with x hzx hx2 hx16
    refine ⟨?_, hx2⟩
    have hLogGe2 : 2 ≤ Real.log x := by
      have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
      have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
      linarith [Real.log_two_gt_d9]
    have h4le : 4 * (Real.log x) ^ E_J ≤ (Real.log x) ^ ((E_J : ℝ) + 2) := by
      rw [Real.rpow_add (by linarith), Real.rpow_natCast, Real.rpow_two]
      have : (4 : ℝ) ≤ (Real.log x) ^ 2 := by nlinarith only [hLogGe2]
      exact (mul_le_mul_of_nonneg_right this (by positivity)).trans_eq (mul_comm _ _)
    have hLe2x : (Real.log x) ^ ((E_J : ℝ) + 2) ≤ (Real.log (2 * x)) ^ ((E_J : ℝ) + 2) :=
      Real.rpow_le_rpow (by linarith) (Real.log_le_log (by linarith) (by linarith)) (by positivity)
    exact (h4le.trans hLe2x).trans hzx
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.mp hEv
  let X₀ : ℝ := max 32 x₁
  let C_big : ℝ := C_bad + C_box
  let C_small : ℝ :=
    256 * c₂ * X₀ ^ 2 * ((32 * c₂ * X₀ + 1) ^ (5 * k₀)) * (Real.log X₀) ^ A + 1
  have hCbigPos : 0 < C_big := by dsimp [C_big]; linarith
  refine ⟨max C_big C_small, lt_of_lt_of_le hCbigPos (le_max_left _ _), ?_⟩
  intro x D E P M N Q₁ Q₂ L_D U_D L_E U_E L_P U_P L_M U_M L_N U_N α β π_p γ ν strictD
    hx16 hReg hQlo hDhalf hEhalf hP1 hMhalf hNhalf hDhi hEhi hPhi hDEPlo hProdLo hProdHi
    hLD hUD hLE hUE hLP hUP hLM hUM hLN hUN hDivα hDivβ hDivπ hDivγ hDivν
    hRoughα hRoughβ hRoughπ hSWα hSWβ hSWπ
  have hxPos : 0 < x := by linarith
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith)
  have hQ1 := hReg.1
  have hQ2 := hReg.2.1
  have hQprod11 : Q₁ * Q₂ ≤ x ^ ((11 : ℝ) / 21) :=
    (maynardModuliRegion_smallTypeII_bounds hx16 hReg).1.le.trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  let condD : ℕ → ℕ → Prop := fun p d => if strictD then IsRoughGt (p : ℝ) d else RoughWindows.IsRoughGe (p : ℝ) d
  by_cases hxBig : X₀ ≤ x
  · obtain ⟨hZ0pow, hx19⟩ := hx₁ x ((le_max_right 32 x₁).trans hxBig)

    by_cases hPsmall : 2 * P ≤ z0Param x
    · have hZero : ∀ q₁ q₂ : ℕ,
          (∑ d ∈ Finset.Icc L_D U_D, ∑ e ∈ Finset.Icc L_E U_E, ∑ p ∈ Finset.Icc L_P U_P,
            ∑ m ∈ Finset.Icc L_M U_M, ∑ n ∈ Finset.Icc L_N U_N,
              if condD p d ∧ RoughWindows.IsRoughGe (p : ℝ) n
              then α d * β e * π_p p * γ m * ν n * apWeightC a (q₁ * q₂) (d * e * p * m * n) else 0) = 0 := by
        intro q₁ q₂
        refine Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun p hp =>
          Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun n _ => ?_
        have hp2 : 2 ≤ p := by
          have h1 : 1 ≤ ⌊P⌋₊ := Nat.le_floor (by norm_num; linarith)
          have := (Finset.mem_Icc.mp hp).1; omega
        have hpLe : (p : ℝ) ≤ z0Param x :=
          ((Nat.cast_le.mpr ((Finset.mem_Icc.mp hp).2.trans hUP)).trans (Nat.floor_le (by linarith))).trans hPsmall
        have hπ0 : π_p p = 0 := by
          by_contra hne
          have hgt := hRoughπ p hne p.minFac (Nat.minFac_prime (by omega)) (Nat.minFac_dvd p)
          have hmf : (p.minFac : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.minFac_le (by omega)
          linarith only [hgt, hmf, hpLe]
        split_ifs <;> simp [hπ0]
      dsimp only [condD] at hZero
      simp_rw [hZero, norm_zero, Finset.sum_const_zero]
      exact div_nonneg (mul_nonneg (lt_of_lt_of_le hCbigPos (le_max_left _ _)).le hxPos.le) (by positivity)
    ·
      have hPbig : (2 : ℝ) * (Real.log x) ^ E_J ≤ P := by linarith only [hZ0pow, hPsmall]
      have h2Q34 : 2 * Q₁ * Q₂ ≤ x ^ ((3 : ℝ) / 4) := by
        calc
          2 * Q₁ * Q₂ = 2 * (Q₁ * Q₂) := by ring
          _ ≤ x ^ ((19 : ℝ) / 84) * x ^ ((11 : ℝ) / 21) := mul_le_mul hx19 hQprod11 (by positivity) (by positivity)
          _ = x ^ ((3 : ℝ) / 4) := by rw [← Real.rpow_add hxPos]; norm_num
      have hTot := vBounds_large_x_Pbig_le (C_SW := C_SW) (E_J := E_J) (strictD := strictD) hx16 hReg hQlo h2Q34
        hDhalf hEhalf hP1 hMhalf hNhalf hDhi hEhi hPhi hDEPlo hProdLo hProdHi hPbig
        hLD hUD hLE hUE hLP hUP hLM hUM hLN hUN
        hDivα hDivβ hDivπ hDivγ hDivν hRoughα hRoughβ hRoughπ hSWα hSWβ hSWπ
        hCboxPos hBad hBox
      exact hTot.trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C_big C_small) hxPos.le)
          (Real.rpow_nonneg hlogPos.le A))
  ·
    have hQleX : Q₁ * Q₂ ≤ x := hQprod11.trans (by
      simpa using Real.rpow_le_rpow_of_exponent_le (by linarith) (show (11 : ℝ) / 21 ≤ 1 by norm_num))
    have hSmall := vBounds_small_x_le (a := a) (A := A) (B₀ := B₀) (c₂ := c₂) (X₀ := X₀)
      (f_D := α) (f_E := β) (f_P := π_p) (f_M := γ) (f_N := ν)
      (fun p d n => (if strictD then IsRoughGt (p : ℝ) d else RoughWindows.IsRoughGe (p : ℝ) d) ∧ RoughWindows.IsRoughGe (p : ℝ) n)
      hA (lt_of_lt_of_le hc1 hc12) hx16 (lt_of_not_ge hxBig) hQ1 hQ2 hQleX
      hDhalf hEhalf hP1 hMhalf hNhalf hProdHi hLD hUD hLE hUE hLP hUP hLM hUM hLN hUN
      hDivα hDivβ hDivπ hDivγ hDivν
    have hCsmLe : 256 * c₂ * X₀ ^ 2 * ((32 * c₂ * X₀ + 1) ^ (5 * k₀)) * (Real.log X₀) ^ A ≤ max C_big C_small := by
      have : C_small ≤ max C_big C_small := le_max_right _ _
      dsimp [C_small] at this; linarith only [this]
    refine (le_of_eq ?_).trans (hSmall.trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCsmLe hxPos.le) (Real.rpow_nonneg hlogPos.le A)))
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => congrArg norm <|
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          congrArg (fun d => @ite _ _ d _ _) (Subsingleton.elim _ _)

theorem vBounds
    {a : ℤ} (ha : a ≠ 0) {ε A B₀ c₁ c₂ : ℝ} {C_SW : ℝ → ℝ}
    (hε : 0 < ε) (hA : 0 < A) (hB0 : 1 ≤ B₀) (hc1 : 0 < c₁) (hc12 : c₁ ≤ c₂)
    (hCSW : ∀ A', 1 < A' → 0 < C_SW A') :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x D E P M N Q₁ Q₂ : ℝ) (L_D U_D L_E U_E L_P U_P L_M U_M L_N U_N : ℕ)
        (α β π_p γ ν : ℕ → ℂ) (strictD : Bool),
        16 ≤ x →
        MaynardModuliRegion x ε Q₁ Q₂ →
        x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂ →
        (1 : ℝ) / 2 ≤ D → (1 : ℝ) / 2 ≤ E → 1 ≤ P → (1 : ℝ) / 2 ≤ M → (1 : ℝ) / 2 ≤ N →
        D ≤ z1Param x ε → E ≤ z1Param x ε → P ≤ z1Param x ε →
        x ^ (1 - 25 * internalEps ε) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8) ≤ D * E * P →
        c₁ * x ≤ D * E * P * M * N → D * E * P * M * N ≤ c₂ * x →
        ⌊D⌋₊ < L_D → U_D ≤ ⌊2 * D⌋₊ →
        ⌊E⌋₊ < L_E → U_E ≤ ⌊2 * E⌋₊ →
        ⌊P⌋₊ < L_P → U_P ≤ ⌊2 * P⌋₊ →
        ⌊M⌋₊ < L_M → U_M ≤ ⌊2 * M⌋₊ →
        ⌊N⌋₊ < L_N → U_N ≤ ⌊2 * N⌋₊ →
        DivisorBounded B₀ α → DivisorBounded B₀ β → DivisorBounded B₀ π_p →
        DivisorBounded B₀ γ → DivisorBounded B₀ ν →
        RoughSupported (z0Param x) α → RoughSupported (z0Param x) β → RoughSupported (z0Param x) π_p →
        (∀ P' : ℝ, x ^ ((1 : ℝ) / 300) ≤ D → 3 ≤ D → D ≤ 2 * x →
          SiegelWalfiszSubintervalAt B₀ C_SW D (fun d => if RoughWindows.IsRoughGe P' d then α d else 0)) →
        (x ^ ((1 : ℝ) / 300) ≤ E → 3 ≤ E → E ≤ 2 * x → SiegelWalfiszSubintervalAt B₀ C_SW E β) →
        (x ^ ((1 : ℝ) / 300) ≤ P → 3 ≤ P → P ≤ 2 * x → SiegelWalfiszSubintervalAt B₀ C_SW P π_p) →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ d ∈ Finset.Icc L_D U_D, ∑ e ∈ Finset.Icc L_E U_E, ∑ p ∈ Finset.Icc L_P U_P,
              ∑ m ∈ Finset.Icc L_M U_M, ∑ n ∈ Finset.Icc L_N U_N,
                (if (if strictD then IsRoughGt (p : ℝ) d else RoughWindows.IsRoughGe (p : ℝ) d) ∧ RoughWindows.IsRoughGe (p : ℝ) n
                 then α d * β e * π_p p * γ m * ν n * apWeightC a (q₁ * q₂) (d * e * p * m * n) else 0)‖ ≤
          C * x / (Real.log x) ^ A :=
  vBounds_of_smallTypeII propFouvry propSmallDivisor ha hε hA hB0 hc1 hc12 hCSW

end
end MaynardReduction.TypePrep
