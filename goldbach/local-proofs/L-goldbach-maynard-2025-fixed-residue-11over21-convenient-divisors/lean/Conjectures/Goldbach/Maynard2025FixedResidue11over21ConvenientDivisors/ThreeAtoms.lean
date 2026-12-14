import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.ThreeCut
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PrepBuchstab

/- The localized Siegel Walfisz convolution packet and separated V-term leaves.
Finite decompositions adapted from ThreePrimes of Meredith2328,
Goldbach 10ed3398bc0117481174ea2782e043bb1e15d31a, Apache-2.0.
Here the prime and Buchstab leaves use unconditional interval estimates. -/

namespace MaynardReduction.ThreePrimes
open Finset Filter TripleBoxes TripleDispersion TripleBDH RoughWindows TypePrep
open scoped BigOperators Classical
noncomputable section

set_option maxHeartbeats 3000000 in
private lemma restrictedConv_comm_same (I₁ I₂ : Finset ℕ) (α : ℕ → ℂ) :
    restrictedConv I₁ I₂ α α = restrictedConv I₂ I₁ α α := by
  funext n; dsimp [restrictedConv]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  rw [Nat.mul_comm a b, mul_comm (α a) (α b)]

set_option maxHeartbeats 3000000 in
lemma h5ThreePrimes_threePrimes_sw_package :
    ∃ C_SW : ℝ → ℝ, (∀ A', 0 < C_SW A') ∧ ∃ x₀ : ℝ, 16 ≤ x₀ ∧
      ∀ (x : ℝ), x₀ ≤ x →
        let α_b : ℝ → ℕ → ℂ := fun z₁ d => if IsRoughGt (z0Param x) d then (buchstabAlpha (z0Param x) z₁ d : ℂ) else 0
        let one1 : ℕ → ℂ := fun e => if e = 1 then (1 : ℂ) else 0
        (∀ z₁ : ℝ, DivisorBounded 3 (α_b z₁) ∧ RoughSupported (z0Param x) (α_b z₁) ∧
          ∀ (D P' : ℝ), x ^ ((1 : ℝ) / 300) ≤ D → 3 ≤ D → D ≤ 2 * x →
            SiegelWalfiszSubintervalAt 3 C_SW D (fun d => if RoughWindows.IsRoughGe P' d then α_b z₁ d else 0)) ∧
        (∀ L_p U_p : ℕ,
          let π_p : ℕ → ℂ := fun p => if p ∈ Finset.Icc L_p U_p then (if p.Prime ∧ z0Param x < (p : ℝ) then 1 else 0) else 0
          DivisorBounded 3 π_p ∧ RoughSupported (z0Param x) π_p ∧
          ∀ P : ℝ, x ^ ((1 : ℝ) / 300) ≤ P → 3 ≤ P → P ≤ 2 * x → SiegelWalfiszSubintervalAt 3 C_SW P π_p) ∧
        (DivisorBounded 3 one1 ∧ RoughSupported (z0Param x) one1 ∧
          (∀ E : ℝ, x ^ ((1 : ℝ) / 300) ≤ E → 3 ≤ E → E ≤ 2 * x → SiegelWalfiszSubintervalAt 3 C_SW E one1) ∧
          (∀ D P' : ℝ, x ^ ((1 : ℝ) / 300) ≤ D → 3 ≤ D → D ≤ 2 * x →
            SiegelWalfiszSubintervalAt 3 C_SW D (fun d => if RoughWindows.IsRoughGe P' d then one1 d else 0))) ∧
        (∀ (z₁ E₁ E₂ E : ℝ) (A₁ B₁ A₂ B₂ : ℕ),
          1 ≤ E₁ → 1 ≤ E₂ → E₁ ≤ 2 * x → E₂ ≤ 2 * x →
          E₁ * E₂ ≤ E → E ≤ 2 * (E₁ * E₂) →
          ⌊E₁⌋₊ < A₁ → B₁ ≤ ⌊2 * E₁⌋₊ → ⌊E₂⌋₊ < A₂ → B₂ ≤ ⌊2 * E₂⌋₊ →
          let β := restrictedConv (Finset.Icc A₁ B₁) (Finset.Icc A₂ B₂) (α_b z₁) (α_b z₁)
          DivisorBounded 3 β ∧ RoughSupported (z0Param x) β ∧
          (x ^ ((1 : ℝ) / 300) ≤ E → 3 ≤ E → E ≤ 2 * x → SiegelWalfiszSubintervalAt 3 C_SW E β)) := by
  obtain ⟨C_b, hCbPos, hSWb⟩ := siegelWalfiszSubinterval_buchstabAlpha_all_P' (ε := (1 : ℝ) / 700) (by norm_num)
  obtain ⟨C_p, hCpPos, hSWp⟩ := siegelWalfiszSubinterval_prime (ε := (1 : ℝ) / 300) (by norm_num)
  obtain ⟨C_conv, hCconvPos, hSWconv⟩ := siegelWalfiszSubinterval_convolve (ε := (1 : ℝ) / 700) (B₁ := 1) (B₂ := 1) (c₂ := 1)
    (C_SW₁ := C_b) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun A' _ => hCbPos A')
  let C_SW : ℝ → ℝ := fun A' => max (C_b A') (max (C_p A') (C_conv A'))
  have hCSWpos : ∀ A', 0 < C_SW A' := fun A' => lt_of_lt_of_le (hCbPos A') (le_max_left _ _)
  have hEv : ∀ᶠ x : ℝ in atTop, (3 : ℝ) ≤ x ^ ((1 : ℝ) / 700) ∧ (2 : ℝ) ≤ x ^ ((1 : ℝ) / 2100) := by
    have h1 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2100)).eventually_ge_atTop (3 : ℝ)
    filter_upwards [h1, eventually_ge_atTop (16 : ℝ)] with x hx hx16
    exact ⟨hx.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by norm_num)), (by norm_num : (2 : ℝ) ≤ 3).trans hx⟩
  obtain ⟨x_ev, hxEv⟩ := eventually_atTop.mp hEv
  refine ⟨C_SW, hCSWpos, max 16 x_ev, le_max_left _ _, ?_⟩
  intro x hx0 α_b one1
  have hx16 : 16 ≤ x := (le_max_left _ _).trans hx0
  have hxPos : 0 < x := by linarith only [hx16]
  obtain ⟨h3_700, h2_2100⟩ := hxEv x ((le_max_right _ _).trans hx0)
  have hDivAlpha1 : ∀ z₁ : ℝ, DivisorBounded 1 (α_b z₁) := fun z₁ d hd1 => by
    have hdge1 : (1 : ℝ) ≤ (d.divisors.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd d, by omega⟩⟩
    dsimp [α_b]; split_ifs
    · rw [Complex.norm_real, Real.rpow_one]; exact (abs_buchstabAlpha_le_one (z0Param x) z₁ d).trans hdge1
    · rw [norm_zero]; exact Real.rpow_nonneg (Nat.cast_nonneg _) 1
  have hRoughAlpha : ∀ z₁ : ℝ, RoughSupported (z0Param x) (α_b z₁) := fun z₁ d hne => by
    by_contra hnot; exact hne (by dsimp [α_b]; exact ite_eq_right_of_eq_false _ _ (eq_false hnot))
  have hMono : ∀ {B₁ : ℝ} {C₁ : ℝ → ℝ} {N : ℝ} {f : ℕ → ℂ},
      B₁ ≤ 3 → (∀ A', 0 < C₁ A' ∧ C₁ A' ≤ C_SW A') → 3 ≤ N →
      SiegelWalfiszSubintervalAt B₁ C₁ N f → SiegelWalfiszSubintervalAt 3 C_SW N f := by
    intro B₁ C₁ N f hB hC hN3 hSW
    have h1 := siegelWalfiszSubinterval_mono_B0 hB (fun A' _ => (hC A').1.le) (by linarith only [hN3]) hSW
    intro A' hA' L' U' hL' hU' d q hd hq b hcop
    exact (h1 A' hA' L' U' hL' hU' d q hd hq b hcop).trans
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hC A').2 (by linarith only [hN3]))
          (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        (Real.rpow_nonneg (Real.log_nonneg (by linarith only [hN3])) A'))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z₁
    have hDiv3 : DivisorBounded 3 (α_b z₁) := fun d hd1 => by
      have hdge1 : (1 : ℝ) ≤ (d.divisors.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd d, by omega⟩⟩
      exact (hDivAlpha1 z₁ d hd1).trans (Real.rpow_le_rpow_of_exponent_le hdge1 (by norm_num))
    refine ⟨hDiv3, hRoughAlpha z₁, fun D P' hD300 hD3 hD2x => ?_⟩
    have hD700 : x ^ ((1 : ℝ) / 700) ≤ D :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by norm_num)).trans hD300
    have hEq : (fun d => if RoughWindows.IsRoughGe P' d then α_b z₁ d else 0) =
        (fun d => if IsRoughGt (z0Param x) d ∧ RoughWindows.IsRoughGe P' d then (buchstabAlpha (z0Param x) z₁ d : ℂ) else 0) := by
      funext d; dsimp [α_b]; by_cases h1 : IsRoughGt (z0Param x) d <;> by_cases h2 : RoughWindows.IsRoughGe P' d <;> simp [h1, h2]
    rw [hEq]
    exact hMono (by norm_num) (fun A' => ⟨hCbPos A', le_max_left _ _⟩) hD3 (hSWb x D z₁ P' hx16 hD3 hD700 hD2x)
  · intro L_p U_p π_p
    refine ⟨?_, ?_, ?_⟩
    · intro p hp1
      have hdge1 : (1 : ℝ) ≤ (p.divisors.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd p, by omega⟩⟩
      dsimp [π_p]; split_ifs
      · rw [norm_one]; exact Real.one_le_rpow hdge1 (by norm_num)
      · rw [norm_zero]; exact Real.rpow_nonneg (Nat.cast_nonneg _) 3
      · rw [norm_zero]; exact Real.rpow_nonneg (Nat.cast_nonneg _) 3
    · intro p hne
      dsimp [π_p] at hne; split_ifs at hne with hI hPr
      · intro q hq hqp; rw [(Nat.prime_dvd_prime_iff_eq hq hPr.1).mp hqp]; exact hPr.2
      · exact (hne rfl).elim
      · exact (hne rfl).elim
    · intro P hP300 hP3 hP2x
      exact hMono (by norm_num) (fun A' => ⟨hCpPos A', (le_max_left _ _).trans (le_max_right _ _)⟩) hP3
        (siegelWalfiszSubinterval_restrict_Icc (hSWp x P hx16 hP3 hP300 hP2x) L_p U_p)
  · have hDiv1 : DivisorBounded 3 one1 := fun u hu => by
      have hdge1 : (1 : ℝ) ≤ (u.divisors.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd u, by omega⟩⟩
      dsimp [one1]; split_ifs
      · rw [norm_one]; exact Real.one_le_rpow hdge1 (by norm_num)
      · rw [norm_zero]; exact Real.rpow_nonneg (Nat.cast_nonneg _) 3
    have hRough1 : RoughSupported (z0Param x) one1 := fun u hu => by
      have hu1 : u = 1 := by by_contra h; exact hu (by simp only [one1, h, ↓reduceIte])
      subst hu1; intro q hq hq1; exact absurd (Nat.eq_one_of_dvd_one hq1) hq.ne_one
    have hSW1 : ∀ E : ℝ, x ^ ((1 : ℝ) / 300) ≤ E → 3 ≤ E → E ≤ 2 * x → SiegelWalfiszSubintervalAt 3 C_SW E one1 := by
      intro E _ hE3 _ A' _ L' U' hL' _ d q _ _ b _
      have hZero : (∑ n ∈ (Finset.Icc L' U').filter (fun n => Nat.Coprime n d), one1 n * apWeightC b q n) = 0 :=
        Finset.sum_eq_zero fun n hn => by
          have : 1 < n := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1; have : 3 ≤ ⌊E⌋₊ := Nat.le_floor hE3; omega
          simp [one1, show n ≠ 1 by omega]
      rw [hZero, norm_zero]
      exact div_nonneg (mul_nonneg (mul_nonneg (hCSWpos A').le (by linarith only [hE3])) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        (Real.rpow_nonneg (Real.log_nonneg (by linarith only [hE3])) A')
    refine ⟨hDiv1, hRough1, hSW1, fun D P' hD300 hD3 hD2x => ?_⟩
    have hEq : (fun d => if RoughWindows.IsRoughGe P' d then one1 d else 0) = one1 := by
      funext d; dsimp [one1]; by_cases hd1 : d = 1
      · subst hd1
        have hR : RoughWindows.IsRoughGe P' 1 := fun p hp hp1 => absurd (Nat.eq_one_of_dvd_one hp1) hp.ne_one
        simp [hR]
      · simp [hd1]
    rw [hEq]; exact hSW1 D hD300 hD3 hD2x
  · intro z₁ E₁ E₂ E A₁ B₁ A₂ B₂ hE1_1 hE2_1 hE1_2x hE2_2x hElo hEhi hA1 hB1 hA2 hB2 β
    have hA1_1 : 1 ≤ A₁ := by have : 1 ≤ ⌊E₁⌋₊ := Nat.le_floor hE1_1; omega
    have hA2_1 : 1 ≤ A₂ := by have : 1 ≤ ⌊E₂⌋₊ := Nat.le_floor hE2_1; omega
    have hDiv3 : DivisorBounded 3 β := by
      have h := divisorBounded_restrictedConv (I₁ := Finset.Icc A₁ B₁) (I₂ := Finset.Icc A₂ B₂) (B₁ := 1) (B₂ := 1)
        zero_le_one zero_le_one (fun u hu => hA1_1.trans (Finset.mem_Icc.mp hu).1)
        (fun v hv => hA2_1.trans (Finset.mem_Icc.mp hv).1) (hDivAlpha1 z₁) (hDivAlpha1 z₁)
      simpa only [show (1 : ℝ) + 1 + 1 = 3 by norm_num] using h
    have hRoughβ : RoughSupported (z0Param x) β :=
      roughSupported_restrictedConv (hRoughAlpha z₁) (hRoughAlpha z₁)
    refine ⟨hDiv3, hRoughβ, fun hE300 hE3 hE2x => ?_⟩
    have hE700 : x ^ ((1 : ℝ) / 700) ≤ E :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by norm_num)).trans hE300
    have hMax700 : x ^ ((1 : ℝ) / 700) ≤ max E₁ E₂ := by
      by_contra hlt; push Not at hlt
      have h1 : E₁ < x ^ ((1 : ℝ) / 700) := lt_of_le_of_lt (le_max_left _ _) hlt
      have h2 : E₂ < x ^ ((1 : ℝ) / 700) := lt_of_le_of_lt (le_max_right _ _) hlt
      have hProd : 2 * (E₁ * E₂) < x ^ ((1 : ℝ) / 300) := by
        calc 2 * (E₁ * E₂) < x ^ ((1 : ℝ) / 2100) * (x ^ ((1 : ℝ) / 700) * x ^ ((1 : ℝ) / 700)) :=
              mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h2_2100
                (mul_lt_mul'' h1 h2 (by linarith only [hE1_1]) (by linarith only [hE2_1]))
                (by positivity) (by positivity)
          _ = x ^ ((1 : ℝ) / 300) := by rw [← Real.rpow_add hxPos, ← Real.rpow_add hxPos]; congr 1; norm_num
      linarith only [hE300, hEhi, hProd]
    have hSWα0 : ∀ K : ℝ, 3 ≤ K → x ^ ((1 : ℝ) / 700) ≤ K → K ≤ 2 * x →
        SiegelWalfiszSubintervalAt 1 C_b K (α_b z₁) := fun K hK3 hK700 hK2x => by
      have hEq : α_b z₁ = (fun d => if IsRoughGt (z0Param x) d ∧ RoughWindows.IsRoughGe 0 d then (buchstabAlpha (z0Param x) z₁ d : ℂ) else 0) := by
        funext d; dsimp [α_b]; have h0 : RoughWindows.IsRoughGe (0 : ℝ) d := fun p _ _ => Nat.cast_nonneg p
        simp [h0]
      rw [hEq]; exact hSWb x K z₁ 0 hx16 hK3 hK700 hK2x
    by_cases h12 : E₂ ≤ E₁
    · have hE1_700 : x ^ ((1 : ℝ) / 700) ≤ E₁ := (max_eq_left h12) ▸ hMax700
      have hE1_3 : 3 ≤ E₁ := h3_700.trans hE1_700
      have hConv := hSWconv x E₁ E₂ E A₁ B₁ A₂ B₂ (α_b z₁) (α_b z₁) hx16 hE1_3 hE2_1 hE3 hE1_700 hE1_2x hE2_2x
        hE700 hE2x (by linarith only [hElo]) hA1 hB1 hA2_1 hB2 (hDivAlpha1 z₁) (hDivAlpha1 z₁)
        (hRoughAlpha z₁) (hRoughAlpha z₁) (hSWα0 E₁ hE1_3 hE1_700 hE1_2x)
      rw [show (1 : ℝ) + 1 + 1 = 3 by norm_num] at hConv
      exact hMono le_rfl (fun A' => ⟨hCconvPos A', (le_max_right _ _).trans (le_max_right _ _)⟩) hE3 hConv
    · have hE2_700 : x ^ ((1 : ℝ) / 700) ≤ E₂ := (max_eq_right (le_of_not_ge h12)) ▸ hMax700
      have hE2_3 : 3 ≤ E₂ := h3_700.trans hE2_700
      have hConv := hSWconv x E₂ E₁ E A₂ B₂ A₁ B₁ (α_b z₁) (α_b z₁) hx16 hE2_3 hE1_1 hE3 hE2_700 hE2_2x hE1_2x
        hE700 hE2x (by linarith only [hElo, mul_comm E₁ E₂]) hA2 hB2 hA1_1 hB1 (hDivAlpha1 z₁) (hDivAlpha1 z₁)
        (hRoughAlpha z₁) (hRoughAlpha z₁) (hSWα0 E₂ hE2_3 hE2_700 hE2_2x)
      rw [show (1 : ℝ) + 1 + 1 = 3 by norm_num, ← restrictedConv_comm_same] at hConv
      exact hMono le_rfl (fun A' => ⟨hCconvPos A', (le_max_right _ _).trans (le_max_right _ _)⟩) hE3 hConv

set_option maxHeartbeats 3000000 in
lemma h5ThreePrimes_threePrimes_vterm_d1_piece_le
    {a : ℤ} {ε A_dyad c₂ C_vb C_err3 C_err4 x Q₁ Q₂ E_sc M_sc P_k y_k P_sc N_sc : ℝ}
    {L_k U_k C_K3 C_K4 : ℕ}
    {β γ : ℕ → ℂ}
    (hx16 : 16 ≤ x)
    (hEsc : E_sc = (1 : ℝ) / 2 ∨ 1 ≤ E_sc) (hM1 : 1 ≤ M_sc) (hP1 : 1 ≤ P_sc) (hN1 : 1 ≤ N_sc)
    (hEMPkHi : E_sc * M_sc * P_k ≤ c₂ * x) (hPNle : P_sc * N_sc ≤ 2 * P_k)
    (hNlog3 : (Real.log x) ^ C_K3 ≤ max P_sc N_sc) (hNlog4 : (Real.log x) ^ C_K4 ≤ max P_sc N_sc)
    (hDivβ : DivisorBounded 3 β) (hDivγ : DivisorBounded 1 γ)
    (hEhalfBox : E_sc = (1 : ℝ) / 2 → ∀ (M₁ M₂ P₁ P₂ N₁ N₂ : ℕ),
      ⌊M_sc⌋₊ < M₁ → M₂ ≤ ⌊2 * M_sc⌋₊ →
      ⌊P_sc⌋₊ < P₁ → P₂ ≤ ⌊2 * P_sc⌋₊ → ⌊N_sc⌋₊ < N₁ → N₂ ≤ ⌊2 * N_sc⌋₊ →
      ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ m ∈ Finset.Icc M₁ M₂, ∑ p ∈ Finset.Icc P₁ P₂, ∑ n ∈ Finset.Icc N₁ N₂,
            if RoughWindows.IsRoughGe (p : ℝ) n ∧ p ∈ Finset.Icc (⌊y_k⌋₊ + 1) ⌊z1Param x ε⌋₊ ∧ p.Prime ∧ z0Param x < (p : ℝ)
            then β 1 * γ m * apWeightC a (q₁ * q₂) (1 * p * m * n) else 0‖ ≤
        C_vb * x / (Real.log x) ^ (A_dyad + ((3 * C_K3 : ℕ) : ℝ)))
    (hEge1Box : ∀ (E₁ E₂ M₁ M₂ P₁ P₂ N₁ N₂ : ℕ),
      ⌊E_sc⌋₊ < E₁ → E₂ ≤ ⌊2 * E_sc⌋₊ → ⌊M_sc⌋₊ < M₁ → M₂ ≤ ⌊2 * M_sc⌋₊ →
      ⌊P_sc⌋₊ < P₁ → P₂ ≤ ⌊2 * P_sc⌋₊ → ⌊N_sc⌋₊ < N₁ → N₂ ≤ ⌊2 * N_sc⌋₊ →
      ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ e ∈ Finset.Icc E₁ E₂, ∑ m ∈ Finset.Icc M₁ M₂, ∑ p ∈ Finset.Icc P₁ P₂, ∑ n ∈ Finset.Icc N₁ N₂,
            if RoughWindows.IsRoughGe (p : ℝ) n ∧ p ∈ Finset.Icc (⌊y_k⌋₊ + 1) ⌊z1Param x ε⌋₊ ∧ p.Prime ∧ z0Param x < (p : ℝ)
            then β e * γ m * apWeightC a (q₁ * q₂) (e * p * m * n) else 0‖ ≤
        C_vb * x / (Real.log x) ^ (A_dyad + ((4 * C_K4 : ℕ) : ℝ)))
    (hSep3 : ∀ (N : Fin 3 → ℝ) (α : (Fin 3 → ℕ) → ℂ),
      (∀ i, 1 ≤ N i) → (∏ i : Fin 3, N i) ≤ 4 * c₂ * x →
      (Real.log x) ^ C_K3 ≤ max (N 1) (N 2) →
      (∀ n ∈ dyadicBox N, ‖α n‖ ≤ ((∏ i : Fin 3, n i).divisors.card : ℝ) ^ 4) →
      (∀ lo hi : Fin 3 → ℕ, (∀ i, ⌊N i⌋₊ < lo i ∧ hi i ≤ ⌊2 * N i⌋₊) →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ n ∈ Fintype.piFinset (fun i => Finset.Icc (lo i) (hi i)), α n * apWeightC a (q₁ * q₂) (∏ i : Fin 3, n i)‖ ≤
          C_vb * x / (Real.log x) ^ (A_dyad + ((3 * C_K3 : ℕ) : ℝ))) →
      ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ n ∈ dyadicBox N, if n 1 * n 2 ∈ Finset.Icc L_k U_k then α n * apWeightC a (q₁ * q₂) (∏ i : Fin 3, n i) else 0‖ ≤
        (C_err3 + C_vb) * x / (Real.log x) ^ A_dyad)
    (hSep4 : ∀ (N : Fin 4 → ℝ) (α : (Fin 4 → ℕ) → ℂ),
      (∀ i, 1 ≤ N i) → (∏ i : Fin 4, N i) ≤ 2 * c₂ * x →
      (Real.log x) ^ C_K4 ≤ max (N 2) (N 3) →
      (∀ n ∈ dyadicBox N, ‖α n‖ ≤ ((∏ i : Fin 4, n i).divisors.card : ℝ) ^ 4) →
      (∀ lo hi : Fin 4 → ℕ, (∀ i, ⌊N i⌋₊ < lo i ∧ hi i ≤ ⌊2 * N i⌋₊) →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ n ∈ Fintype.piFinset (fun i => Finset.Icc (lo i) (hi i)), α n * apWeightC a (q₁ * q₂) (∏ i : Fin 4, n i)‖ ≤
          C_vb * x / (Real.log x) ^ (A_dyad + ((4 * C_K4 : ℕ) : ℝ))) →
      ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ n ∈ dyadicBox N, if n 2 * n 3 ∈ Finset.Icc L_k U_k then α n * apWeightC a (q₁ * q₂) (∏ i : Fin 4, n i) else 0‖ ≤
        (C_err4 + C_vb) * x / (Real.log x) ^ A_dyad) :
    ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
        ‖∑ e ∈ dyadicIoc E_sc, ∑ m ∈ dyadicIoc M_sc, ∑ p ∈ dyadicIoc P_sc, ∑ n ∈ dyadicIoc N_sc,
          if p * n ∈ Finset.Icc L_k U_k ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧
             p ∈ Finset.Icc (⌊y_k⌋₊ + 1) ⌊z1Param x ε⌋₊ ∧ p.Prime ∧ z0Param x < (p : ℝ)
          then β e * γ m * apWeightC a (q₁ * q₂) (e * p * m * n) else 0‖ ≤
      (max C_err3 C_err4 + C_vb) * x / (Real.log x) ^ A_dyad := by
  have hxPos : 0 < x := by linarith only [hx16]
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
  rcases hEsc with rfl | hE1
  ·
    let N3 : Fin 3 → ℝ := ![M_sc, P_sc, N_sc]
    let α3 : (Fin 3 → ℕ) → ℂ := fun t =>
      if RoughWindows.IsRoughGe (t 1 : ℝ) (t 2) ∧ t 1 ∈ Finset.Icc (⌊y_k⌋₊ + 1) ⌊z1Param x ε⌋₊ ∧ (t 1).Prime ∧ z0Param x < (t 1 : ℝ)
      then β 1 * γ (t 0) else 0
    have hN3_1 : ∀ i : Fin 3, 1 ≤ N3 i := fun i => by fin_cases i <;> assumption
    have hN3prod : (∏ i : Fin 3, N3 i) ≤ 4 * c₂ * x := by
      simp only [Fin.prod_univ_three, N3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have h1 : M_sc * (P_sc * N_sc) ≤ M_sc * (2 * P_k) := mul_le_mul_of_nonneg_left hPNle (by linarith only [hM1])
      linarith only [h1, hEMPkHi, show (1 : ℝ) / 2 * M_sc * P_k * 4 = M_sc * (2 * P_k) by ring]
    have hα3Bd : ∀ t ∈ dyadicBox N3, ‖α3 t‖ ≤ ((∏ i : Fin 3, t i).divisors.card : ℝ) ^ 4 := fun t ht => by
      dsimp only [α3]; split_ifs
      · have ht0 : 1 ≤ t 0 := by have := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp ht 0)).1; omega
        have ht1 : 1 ≤ t 1 := by have := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp ht 1)).1; omega
        have ht2 : 1 ≤ t 2 := by have := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp ht 2)).1; omega
        have hpr0 : ∏ i : Fin 3, t i ≠ 0 := by rw [Fin.prod_univ_three]; positivity
        have hD0 : (t 0).divisors.card ≤ (∏ i : Fin 3, t i).divisors.card :=
          Finset.card_le_card (Nat.divisors_subset_of_dvd hpr0 ⟨t 1 * t 2, by rw [Fin.prod_univ_three]; ring⟩)
        have h1 : ‖β 1‖ ≤ 1 := by simpa using hDivβ 1 le_rfl
        have h2 : ‖γ (t 0)‖ ≤ ((∏ i : Fin 3, t i).divisors.card : ℝ) := by
          have := hDivγ (t 0) ht0; rw [Real.rpow_one] at this; exact this.trans (Nat.cast_le.mpr hD0)
        have hdge1 : (1 : ℝ) ≤ ((∏ i : Fin 3, t i).divisors.card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, hpr0⟩⟩
        rw [norm_mul]
        calc ‖β 1‖ * ‖γ (t 0)‖ ≤ 1 * ((∏ i : Fin 3, t i).divisors.card : ℝ) := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
          _ ≤ ((∏ i : Fin 3, t i).divisors.card : ℝ) ^ 4 := by
              rw [one_mul]; simpa only [pow_one] using pow_le_pow_right₀ hdge1 (show 1 ≤ 4 by norm_num)
      · rw [norm_zero]; exact pow_nonneg (Nat.cast_nonneg _) 4
    let e3 : (ℕ × ℕ) × ℕ ≃ (Fin 3 → ℕ) :=
      { toFun := fun s => ![s.1.1, s.1.2, s.2], invFun := fun t => ((t 0, t 1), t 2),
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl, right_inv := fun t => by ext i; fin_cases i <;> rfl }
    have hSumEq : ∀ q : ℕ,
        (∑ e ∈ dyadicIoc ((1 : ℝ) / 2), ∑ m ∈ dyadicIoc M_sc, ∑ p ∈ dyadicIoc P_sc, ∑ n ∈ dyadicIoc N_sc,
          if p * n ∈ Finset.Icc L_k U_k ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧
             p ∈ Finset.Icc (⌊y_k⌋₊ + 1) ⌊z1Param x ε⌋₊ ∧ p.Prime ∧ z0Param x < (p : ℝ)
          then β e * γ m * apWeightC a q (e * p * m * n) else 0) =
        ∑ t ∈ dyadicBox N3, if t 1 * t 2 ∈ Finset.Icc L_k U_k then α3 t * apWeightC a q (∏ i : Fin 3, t i) else 0 := fun q => by
      rw [dyadicIoc_half_eq_singleton, Finset.sum_singleton, ← Finset.sum_product', ← Finset.sum_product']
      refine Finset.sum_nbij e3.toFun ?_ (fun _ _ _ _ h => e3.injective h) ?_ ?_
      · intro s hs; obtain ⟨hmp, hn⟩ := Finset.mem_product.mp hs; obtain ⟨hm, hp⟩ := Finset.mem_product.mp hmp
        exact Fintype.mem_piFinset.mpr fun i => by fin_cases i <;> assumption
      · intro t ht
        exact ⟨e3.symm t, Finset.mem_product.mpr ⟨Finset.mem_product.mpr
          ⟨Fintype.mem_piFinset.mp ht 0, Fintype.mem_piFinset.mp ht 1⟩, Fintype.mem_piFinset.mp ht 2⟩, e3.apply_symm_apply t⟩
      · intro s _; simp only [e3, α3, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          show 1 * s.1.2 * s.1.1 * s.2 = s.1.1 * s.1.2 * s.2 by ring]
        by_cases h1 : s.1.2 * s.2 ∈ Finset.Icc L_k U_k <;>
          by_cases h2 : RoughWindows.IsRoughGe (s.1.2 : ℝ) s.2 ∧ s.1.2 ∈ Finset.Icc (⌊y_k⌋₊ + 1) ⌊z1Param x ε⌋₊ ∧ s.1.2.Prime ∧ z0Param x < (s.1.2 : ℝ) <;>
          simp [h1, h2]
    simp_rw [hSumEq]
    have hRes := hSep3 N3 α3 hN3_1 hN3prod hNlog3 hα3Bd fun lo hi hLH => by
      have hEqBox : ∀ q : ℕ,
          (∑ t ∈ Fintype.piFinset (fun i => Finset.Icc (lo i) (hi i)), α3 t * apWeightC a q (∏ i : Fin 3, t i)) =
          ∑ m ∈ Finset.Icc (lo 0) (hi 0), ∑ p ∈ Finset.Icc (lo 1) (hi 1), ∑ n ∈ Finset.Icc (lo 2) (hi 2),
            if RoughWindows.IsRoughGe (p : ℝ) n ∧ p ∈ Finset.Icc (⌊y_k⌋₊ + 1) ⌊z1Param x ε⌋₊ ∧ p.Prime ∧ z0Param x < (p : ℝ)
            then β 1 * γ m * apWeightC a q (1 * p * m * n) else 0 := fun q => by
        symm
        rw [← Finset.sum_product', ← Finset.sum_product']
        refine Finset.sum_nbij e3.toFun ?_ (fun _ _ _ _ h => e3.injective h) ?_ ?_
        · intro s hs; obtain ⟨hmp, hn⟩ := Finset.mem_product.mp hs; obtain ⟨hm, hp⟩ := Finset.mem_product.mp hmp
          exact Fintype.mem_piFinset.mpr fun i => by fin_cases i <;> assumption
        · intro t ht
          exact ⟨e3.symm t, Finset.mem_product.mpr ⟨Finset.mem_product.mpr
            ⟨Fintype.mem_piFinset.mp ht 0, Fintype.mem_piFinset.mp ht 1⟩, Fintype.mem_piFinset.mp ht 2⟩, e3.apply_symm_apply t⟩
        · intro s _
          dsimp only [e3, α3]
          simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          rw [show 1 * s.1.2 * s.1.1 * s.2 = s.1.1 * s.1.2 * s.2 by ring]
          by_cases h : RoughWindows.IsRoughGe (s.1.2 : ℝ) s.2 ∧ s.1.2 ∈ Finset.Icc (⌊y_k⌋₊ + 1) ⌊z1Param x ε⌋₊ ∧ s.1.2.Prime ∧ z0Param x < (s.1.2 : ℝ) <;>
            simp [h]
      simp_rw [hEqBox]
      exact hEhalfBox rfl (lo 0) (hi 0) (lo 1) (hi 1) (lo 2) (hi 2) (hLH 0).1 (hLH 0).2 (hLH 1).1 (hLH 1).2 (hLH 2).1 (hLH 2).2
    exact hRes.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (add_le_add (le_max_left _ _) le_rfl) hxPos.le)
      (Real.rpow_nonneg hlogPos.le A_dyad))
  ·
    let N4 : Fin 4 → ℝ := ![E_sc, M_sc, P_sc, N_sc]
    let α4 : (Fin 4 → ℕ) → ℂ := fun t =>
      if RoughWindows.IsRoughGe (t 2 : ℝ) (t 3) ∧ t 2 ∈ Finset.Icc (⌊y_k⌋₊ + 1) ⌊z1Param x ε⌋₊ ∧ (t 2).Prime ∧ z0Param x < (t 2 : ℝ)
      then β (t 0) * γ (t 1) else 0
    have hN4_1 : ∀ i : Fin 4, 1 ≤ N4 i := fun i => by fin_cases i <;> assumption
    have hN4prod : (∏ i : Fin 4, N4 i) ≤ 2 * c₂ * x := by
      simp only [Fin.prod_univ_four, N4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have h1 : E_sc * M_sc * (P_sc * N_sc) ≤ E_sc * M_sc * (2 * P_k) :=
        mul_le_mul_of_nonneg_left hPNle (mul_nonneg (by linarith only [hE1]) (by linarith only [hM1]))
      linarith only [h1, hEMPkHi, show E_sc * M_sc * (2 * P_k) = 2 * (E_sc * M_sc * P_k) by ring]
    have hα4Bd : ∀ t ∈ dyadicBox N4, ‖α4 t‖ ≤ ((∏ i : Fin 4, t i).divisors.card : ℝ) ^ 4 := fun t ht => by
      dsimp only [α4]; split_ifs
      · have ht0 : 1 ≤ t 0 := by have := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp ht 0)).1; omega
        have ht1 : 1 ≤ t 1 := by have := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp ht 1)).1; omega
        have ht2 : 1 ≤ t 2 := by have := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp ht 2)).1; omega
        have ht3 : 1 ≤ t 3 := by have := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp ht 3)).1; omega
        have hpr0 : ∏ i : Fin 4, t i ≠ 0 := by rw [Fin.prod_univ_four]; positivity
        have hD0 : ((t 0).divisors.card : ℝ) ≤ ((∏ i : Fin 4, t i).divisors.card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card (Nat.divisors_subset_of_dvd hpr0 ⟨t 1 * t 2 * t 3, by rw [Fin.prod_univ_four]; ring⟩))
        have hD1 : ((t 1).divisors.card : ℝ) ≤ ((∏ i : Fin 4, t i).divisors.card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card (Nat.divisors_subset_of_dvd hpr0 ⟨t 0 * t 2 * t 3, by rw [Fin.prod_univ_four]; ring⟩))
        have h1 : ‖β (t 0)‖ ≤ ((∏ i : Fin 4, t i).divisors.card : ℝ) ^ (3 : ℕ) := by
          have := (hDivβ (t 0) ht0).trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hD0 (by norm_num))
          rwa [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
        have h2 : ‖γ (t 1)‖ ≤ ((∏ i : Fin 4, t i).divisors.card : ℝ) := by
          have := hDivγ (t 1) ht1; rw [Real.rpow_one] at this; exact this.trans hD1
        rw [norm_mul]
        calc ‖β (t 0)‖ * ‖γ (t 1)‖ ≤ ((∏ i : Fin 4, t i).divisors.card : ℝ) ^ 3 * ((∏ i : Fin 4, t i).divisors.card : ℝ) :=
              mul_le_mul h1 h2 (norm_nonneg _) (pow_nonneg (Nat.cast_nonneg _) 3)
          _ = ((∏ i : Fin 4, t i).divisors.card : ℝ) ^ 4 := by ring
      · rw [norm_zero]; exact pow_nonneg (Nat.cast_nonneg _) 4
    let e4 : ((ℕ × ℕ) × ℕ) × ℕ ≃ (Fin 4 → ℕ) :=
      { toFun := fun s => ![s.1.1.1, s.1.1.2, s.1.2, s.2], invFun := fun t => (((t 0, t 1), t 2), t 3),
        left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl, right_inv := fun t => by ext i; fin_cases i <;> rfl }
    have hSumEq : ∀ q : ℕ,
        (∑ e ∈ dyadicIoc E_sc, ∑ m ∈ dyadicIoc M_sc, ∑ p ∈ dyadicIoc P_sc, ∑ n ∈ dyadicIoc N_sc,
          if p * n ∈ Finset.Icc L_k U_k ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧
             p ∈ Finset.Icc (⌊y_k⌋₊ + 1) ⌊z1Param x ε⌋₊ ∧ p.Prime ∧ z0Param x < (p : ℝ)
          then β e * γ m * apWeightC a q (e * p * m * n) else 0) =
        ∑ t ∈ dyadicBox N4, if t 2 * t 3 ∈ Finset.Icc L_k U_k then α4 t * apWeightC a q (∏ i : Fin 4, t i) else 0 := fun q => by
      rw [← Finset.sum_product', ← Finset.sum_product', ← Finset.sum_product']
      refine Finset.sum_nbij e4.toFun ?_ (fun _ _ _ _ h => e4.injective h) ?_ ?_
      · intro s hs; obtain ⟨hemp, hn⟩ := Finset.mem_product.mp hs; obtain ⟨hem, hp⟩ := Finset.mem_product.mp hemp
        obtain ⟨he, hm⟩ := Finset.mem_product.mp hem
        exact Fintype.mem_piFinset.mpr fun i => by fin_cases i <;> assumption
      · intro t ht
        exact ⟨e4.symm t, Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
          ⟨Fintype.mem_piFinset.mp ht 0, Fintype.mem_piFinset.mp ht 1⟩, Fintype.mem_piFinset.mp ht 2⟩,
          Fintype.mem_piFinset.mp ht 3⟩, e4.apply_symm_apply t⟩
      · intro s _; simp only [e4, α4, Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          show s.1.1.1 * s.1.2 * s.1.1.2 * s.2 = s.1.1.1 * s.1.1.2 * s.1.2 * s.2 by ring]
        by_cases h1 : s.1.2 * s.2 ∈ Finset.Icc L_k U_k <;>
          by_cases h2 : RoughWindows.IsRoughGe (s.1.2 : ℝ) s.2 ∧ s.1.2 ∈ Finset.Icc (⌊y_k⌋₊ + 1) ⌊z1Param x ε⌋₊ ∧ s.1.2.Prime ∧ z0Param x < (s.1.2 : ℝ) <;>
          simp [h1, h2]
    simp_rw [hSumEq]
    have hRes := hSep4 N4 α4 hN4_1 hN4prod hNlog4 hα4Bd fun lo hi hLH => by
      have hEqBox : ∀ q : ℕ,
          (∑ t ∈ Fintype.piFinset (fun i => Finset.Icc (lo i) (hi i)), α4 t * apWeightC a q (∏ i : Fin 4, t i)) =
          ∑ e ∈ Finset.Icc (lo 0) (hi 0), ∑ m ∈ Finset.Icc (lo 1) (hi 1), ∑ p ∈ Finset.Icc (lo 2) (hi 2), ∑ n ∈ Finset.Icc (lo 3) (hi 3),
            if RoughWindows.IsRoughGe (p : ℝ) n ∧ p ∈ Finset.Icc (⌊y_k⌋₊ + 1) ⌊z1Param x ε⌋₊ ∧ p.Prime ∧ z0Param x < (p : ℝ)
            then β e * γ m * apWeightC a q (e * p * m * n) else 0 := fun q => by
        symm
        rw [← Finset.sum_product', ← Finset.sum_product', ← Finset.sum_product']
        refine Finset.sum_nbij e4.toFun ?_ (fun _ _ _ _ h => e4.injective h) ?_ ?_
        · intro s hs; obtain ⟨hemp, hn⟩ := Finset.mem_product.mp hs; obtain ⟨hem, hp⟩ := Finset.mem_product.mp hemp
          obtain ⟨he, hm⟩ := Finset.mem_product.mp hem
          exact Fintype.mem_piFinset.mpr fun i => by fin_cases i <;> assumption
        · intro t ht
          exact ⟨e4.symm t, Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
            ⟨Fintype.mem_piFinset.mp ht 0, Fintype.mem_piFinset.mp ht 1⟩, Fintype.mem_piFinset.mp ht 2⟩,
            Fintype.mem_piFinset.mp ht 3⟩, e4.apply_symm_apply t⟩
        · intro s _
          dsimp only [e4, α4]
          simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          rw [show s.1.1.1 * s.1.2 * s.1.1.2 * s.2 = s.1.1.1 * s.1.1.2 * s.1.2 * s.2 by ring]
          by_cases h : RoughWindows.IsRoughGe (s.1.2 : ℝ) s.2 ∧ s.1.2 ∈ Finset.Icc (⌊y_k⌋₊ + 1) ⌊z1Param x ε⌋₊ ∧ s.1.2.Prime ∧ z0Param x < (s.1.2 : ℝ) <;>
            simp [h]
      simp_rw [hEqBox]
      exact hEge1Box (lo 0) (hi 0) (lo 1) (hi 1) (lo 2) (hi 2) (lo 3) (hi 3)
        (hLH 0).1 (hLH 0).2 (hLH 1).1 (hLH 1).2 (hLH 2).1 (hLH 2).2 (hLH 3).1 (hLH 3).2
    exact hRes.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (add_le_add (le_max_right _ _) le_rfl) hxPos.le)
      (Real.rpow_nonneg hlogPos.le A_dyad))

set_option maxHeartbeats 3000000 in
lemma h5ThreePrimes_threePrimes_vterm_dge2_piece_le
    {a : ℤ} {ε A_dyad c₂ C_vb C_err4 C_err5 x Q₁ Q₂ E_sc M_sc P_k y_k D_sc P_sc N_sc : ℝ}
    {L_k U_k C_K4 C_K5 : ℕ}
    {α_d β γ : ℕ → ℂ}
    (hx16 : 16 ≤ x) (hCK45 : C_K4 ≤ C_K5) (hLk1 : 1 ≤ L_k)
    (hEsc : E_sc = (1 : ℝ) / 2 ∨ 1 ≤ E_sc) (hM1 : 1 ≤ M_sc)
    (hD1 : 1 ≤ D_sc) (hP1 : 1 ≤ P_sc) (hN1 : 1 ≤ N_sc) (_hyPos : 0 < y_k)
    (hEMPkHi : E_sc * M_sc * P_k ≤ c₂ * x) (hDPNle : D_sc * P_sc * N_sc ≤ 2 * P_k)
    (hNlog4 : (Real.log x) ^ C_K4 ≤ max (max D_sc P_sc) N_sc)
    (hNlog5 : (Real.log x) ^ C_K5 ≤ max (max D_sc P_sc) N_sc)
    (hCvbNn : 0 ≤ C_vb) (hCerr4Nn : 0 ≤ C_err4) (_hCerr5Nn : 0 ≤ C_err5)
    (hα1 : ∀ d, ‖α_d d‖ ≤ 1) (hDivβ : DivisorBounded 3 β) (hDivγ : DivisorBounded 1 γ)
    (hVbBox : ∀ (D₁ D₂ E₁ E₂ P₁ P₂ M₁ M₂ N₁ N₂ : ℕ),
      ⌊D_sc⌋₊ < D₁ → D₂ ≤ ⌊2 * D_sc⌋₊ →
      ⌊E_sc⌋₊ < E₁ → E₂ ≤ ⌊2 * E_sc⌋₊ →
      ⌊P_sc⌋₊ < P₁ → P₂ ≤ ⌊2 * P_sc⌋₊ →
      ⌊M_sc⌋₊ < M₁ → M₂ ≤ ⌊2 * M_sc⌋₊ →
      ⌊N_sc⌋₊ < N₁ → N₂ ≤ ⌊2 * N_sc⌋₊ →
      ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ d ∈ Finset.Icc D₁ D₂, ∑ e ∈ Finset.Icc E₁ E₂, ∑ p ∈ Finset.Icc P₁ P₂,
            ∑ m ∈ Finset.Icc M₁ M₂, ∑ n ∈ Finset.Icc N₁ N₂,
              if IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ p ∈ Finset.Icc 1 ⌊z1Param x ε⌋₊ ∧ p.Prime ∧ z0Param x < (p : ℝ)
              then α_d d * β e * γ m * apWeightC a (q₁ * q₂) (d * e * p * m * n) else 0‖ ≤
        C_vb * x / (Real.log x) ^ (A_dyad + ((5 * C_K5 : ℕ) : ℝ)))
    (hSep4 : ∀ (N : Fin 4 → ℝ) (α : (Fin 4 → ℕ) → ℂ),
      (∀ i, 1 ≤ N i) → (∏ i : Fin 4, N i) ≤ 4 * c₂ * x →
      (Real.log x) ^ C_K4 ≤ max (max (N 1) (N 2)) (N 3) →
      (Real.log x) ^ C_K4 ≤ max (N 1) (N 2) →
      (∀ n ∈ dyadicBox N, ‖α n‖ ≤ ((∏ i : Fin 4, n i).divisors.card : ℝ) ^ 4) →
      (∀ lo hi : Fin 4 → ℕ, (∀ i, ⌊N i⌋₊ < lo i ∧ hi i ≤ ⌊2 * N i⌋₊) →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ n ∈ Fintype.piFinset (fun i => Finset.Icc (lo i) (hi i)), α n * apWeightC a (q₁ * q₂) (∏ i : Fin 4, n i)‖ ≤
          C_vb * x / (Real.log x) ^ (A_dyad + ((4 * C_K4 : ℕ) : ℝ))) →
      ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ n ∈ dyadicBox N, if y_k < (n 1 : ℝ) * (n 2 : ℝ) ∧ n 1 * n 2 * n 3 ∈ Finset.Icc L_k U_k
            then α n * apWeightC a (q₁ * q₂) (∏ i : Fin 4, n i) else 0‖ ≤
        (C_err4 + C_vb) * x / (Real.log x) ^ A_dyad)
    (hSep5 : ∀ (N : Fin 5 → ℝ) (α : (Fin 5 → ℕ) → ℂ),
      (∀ i, 1 ≤ N i) → (∏ i : Fin 5, N i) ≤ 2 * c₂ * x →
      (Real.log x) ^ C_K5 ≤ max (max (N 2) (N 3)) (N 4) →
      (Real.log x) ^ C_K5 ≤ max (N 2) (N 3) →
      (∀ n ∈ dyadicBox N, ‖α n‖ ≤ ((∏ i : Fin 5, n i).divisors.card : ℝ) ^ 4) →
      (∀ lo hi : Fin 5 → ℕ, (∀ i, ⌊N i⌋₊ < lo i ∧ hi i ≤ ⌊2 * N i⌋₊) →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ n ∈ Fintype.piFinset (fun i => Finset.Icc (lo i) (hi i)), α n * apWeightC a (q₁ * q₂) (∏ i : Fin 5, n i)‖ ≤
          C_vb * x / (Real.log x) ^ (A_dyad + ((5 * C_K5 : ℕ) : ℝ))) →
      ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ n ∈ dyadicBox N, if y_k < (n 2 : ℝ) * (n 3 : ℝ) ∧ n 2 * n 3 * n 4 ∈ Finset.Icc L_k U_k
            then α n * apWeightC a (q₁ * q₂) (∏ i : Fin 5, n i) else 0‖ ≤
        (C_err5 + C_vb) * x / (Real.log x) ^ A_dyad) :
    ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
        ‖∑ e ∈ dyadicIoc E_sc, ∑ m ∈ dyadicIoc M_sc, ∑ d ∈ dyadicIoc D_sc, ∑ p ∈ dyadicIoc P_sc, ∑ n ∈ dyadicIoc N_sc,
          if y_k < (d : ℝ) * (p : ℝ) ∧ d * p * n ∈ Finset.Icc L_k U_k ∧
             IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ p ∈ Finset.Icc 1 ⌊z1Param x ε⌋₊ ∧ p.Prime ∧ z0Param x < (p : ℝ)
          then α_d d * β e * γ m * apWeightC a (q₁ * q₂) (d * e * p * m * n) else 0‖ ≤
      (max C_err4 C_err5 + 4 * C_vb) * x / (Real.log x) ^ A_dyad := by
  have hxPos : 0 < x := by linarith only [hx16]
  have hlogGe2 : 2 ≤ Real.log x := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  have hlogPos : 0 < Real.log x := by linarith only [hlogGe2]
  by_cases hBigDP : (Real.log x) ^ C_K5 ≤ max D_sc P_sc
  ·
    have hBigDP4 : (Real.log x) ^ C_K4 ≤ max D_sc P_sc :=
      (pow_le_pow_right₀ (by linarith only [hlogGe2]) hCK45).trans hBigDP
    have hVb4 : ∀ (D₁ D₂ E₁ E₂ P₁ P₂ M₁ M₂ N₁ N₂ : ℕ),
        ⌊D_sc⌋₊ < D₁ → D₂ ≤ ⌊2 * D_sc⌋₊ → ⌊E_sc⌋₊ < E₁ → E₂ ≤ ⌊2 * E_sc⌋₊ →
        ⌊P_sc⌋₊ < P₁ → P₂ ≤ ⌊2 * P_sc⌋₊ → ⌊M_sc⌋₊ < M₁ → M₂ ≤ ⌊2 * M_sc⌋₊ →
        ⌊N_sc⌋₊ < N₁ → N₂ ≤ ⌊2 * N_sc⌋₊ →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ d ∈ Finset.Icc D₁ D₂, ∑ e ∈ Finset.Icc E₁ E₂, ∑ p ∈ Finset.Icc P₁ P₂,
              ∑ m ∈ Finset.Icc M₁ M₂, ∑ n ∈ Finset.Icc N₁ N₂,
                if IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ p ∈ Finset.Icc 1 ⌊z1Param x ε⌋₊ ∧ p.Prime ∧ z0Param x < (p : ℝ)
                then α_d d * β e * γ m * apWeightC a (q₁ * q₂) (d * e * p * m * n) else 0‖ ≤
          C_vb * x / (Real.log x) ^ (A_dyad + ((4 * C_K4 : ℕ) : ℝ)) := fun D₁ D₂ E₁ E₂ P₁ P₂ M₁ M₂ N₁ N₂ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
      (hVbBox D₁ D₂ E₁ E₂ P₁ P₂ M₁ M₂ N₁ N₂ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10).trans
        (div_le_div_of_nonneg_left (mul_nonneg hCvbNn hxPos.le) (Real.rpow_pos_of_pos hlogPos _)
          (Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogGe2]) (by
            have : 4 * C_K4 ≤ 5 * C_K5 := by omega
            have : ((4 * C_K4 : ℕ) : ℝ) ≤ ((5 * C_K5 : ℕ) : ℝ) := by exact_mod_cast this
            linarith only [this])))
    rcases hEsc with rfl | hE1
    ·
      let N4 : Fin 4 → ℝ := ![M_sc, D_sc, P_sc, N_sc]
      let α4 : (Fin 4 → ℕ) → ℂ := fun t =>
        if IsRoughGt (t 2 : ℝ) (t 1) ∧ RoughWindows.IsRoughGe (t 2 : ℝ) (t 3) ∧ t 2 ∈ Finset.Icc 1 ⌊z1Param x ε⌋₊ ∧ (t 2).Prime ∧ z0Param x < (t 2 : ℝ)
        then α_d (t 1) * β 1 * γ (t 0) else 0
      have hN4_1 : ∀ i : Fin 4, 1 ≤ N4 i := fun i => by fin_cases i <;> assumption
      have hN4prod : (∏ i : Fin 4, N4 i) ≤ 4 * c₂ * x := by
        simp only [Fin.prod_univ_four, N4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        have h1 : M_sc * (D_sc * P_sc * N_sc) ≤ M_sc * (2 * P_k) := mul_le_mul_of_nonneg_left hDPNle (by linarith only [hM1])
        linarith only [h1, hEMPkHi, show (1 : ℝ) / 2 * M_sc * P_k * 4 = M_sc * (2 * P_k) by ring,
          show M_sc * D_sc * P_sc * N_sc = M_sc * (D_sc * P_sc * N_sc) by ring]
      have hα4Bd : ∀ t ∈ dyadicBox N4, ‖α4 t‖ ≤ ((∏ i : Fin 4, t i).divisors.card : ℝ) ^ 4 := fun t ht => by
        dsimp only [α4]; split_ifs
        · have ht0 : 1 ≤ t 0 := by have := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp ht 0)).1; omega
          have ht1 : 1 ≤ t 1 := by have := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp ht 1)).1; omega
          have ht2 : 1 ≤ t 2 := by have := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp ht 2)).1; omega
          have ht3 : 1 ≤ t 3 := by have := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp ht 3)).1; omega
          have hpr0 : ∏ i : Fin 4, t i ≠ 0 := by rw [Fin.prod_univ_four]; positivity
          have hD0 : ((t 0).divisors.card : ℝ) ≤ ((∏ i : Fin 4, t i).divisors.card : ℝ) :=
            Nat.cast_le.mpr (Finset.card_le_card (Nat.divisors_subset_of_dvd hpr0 ⟨t 1 * t 2 * t 3, by rw [Fin.prod_univ_four]; ring⟩))
          have h1 : ‖β 1‖ ≤ 1 := by simpa using hDivβ 1 le_rfl
          have h2 : ‖γ (t 0)‖ ≤ ((∏ i : Fin 4, t i).divisors.card : ℝ) := by
            have := hDivγ (t 0) ht0; rw [Real.rpow_one] at this; exact this.trans hD0
          have hdge1 : (1 : ℝ) ≤ ((∏ i : Fin 4, t i).divisors.card : ℝ) := by
            exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, hpr0⟩⟩
          rw [norm_mul, norm_mul]
          calc ‖α_d (t 1)‖ * ‖β 1‖ * ‖γ (t 0)‖ ≤ (1 * 1) * ((∏ i : Fin 4, t i).divisors.card : ℝ) :=
                mul_le_mul (mul_le_mul (hα1 _) h1 (norm_nonneg _) zero_le_one) h2 (norm_nonneg _) (by norm_num)
            _ ≤ ((∏ i : Fin 4, t i).divisors.card : ℝ) ^ 4 := by
                rw [one_mul, one_mul]; simpa only [pow_one] using pow_le_pow_right₀ hdge1 (show 1 ≤ 4 by norm_num)
        · rw [norm_zero]; exact pow_nonneg (Nat.cast_nonneg _) 4
      let e4 : ((ℕ × ℕ) × ℕ) × ℕ ≃ (Fin 4 → ℕ) :=
        { toFun := fun s => ![s.1.1.1, s.1.1.2, s.1.2, s.2], invFun := fun t => (((t 0, t 1), t 2), t 3),
          left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl, right_inv := fun t => by ext i; fin_cases i <;> rfl }
      have hSumEq : ∀ q : ℕ,
          (∑ e ∈ dyadicIoc ((1 : ℝ) / 2), ∑ m ∈ dyadicIoc M_sc, ∑ d ∈ dyadicIoc D_sc, ∑ p ∈ dyadicIoc P_sc, ∑ n ∈ dyadicIoc N_sc,
            if y_k < (d : ℝ) * (p : ℝ) ∧ d * p * n ∈ Finset.Icc L_k U_k ∧
               IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ p ∈ Finset.Icc 1 ⌊z1Param x ε⌋₊ ∧ p.Prime ∧ z0Param x < (p : ℝ)
            then α_d d * β e * γ m * apWeightC a q (d * e * p * m * n) else 0) =
          ∑ t ∈ dyadicBox N4, if y_k < (t 1 : ℝ) * (t 2 : ℝ) ∧ t 1 * t 2 * t 3 ∈ Finset.Icc L_k U_k
            then α4 t * apWeightC a q (∏ i : Fin 4, t i) else 0 := fun q => by
        rw [dyadicIoc_half_eq_singleton, Finset.sum_singleton, ← Finset.sum_product', ← Finset.sum_product', ← Finset.sum_product']
        refine Finset.sum_nbij e4.toFun ?_ (fun _ _ _ _ h => e4.injective h) ?_ ?_
        · intro s hs; obtain ⟨hmdp, hn⟩ := Finset.mem_product.mp hs; obtain ⟨hmd, hp⟩ := Finset.mem_product.mp hmdp
          obtain ⟨hm, hd⟩ := Finset.mem_product.mp hmd
          exact Fintype.mem_piFinset.mpr fun i => by fin_cases i <;> assumption
        · intro t ht
          exact ⟨e4.symm t, Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
            ⟨Fintype.mem_piFinset.mp ht 0, Fintype.mem_piFinset.mp ht 1⟩, Fintype.mem_piFinset.mp ht 2⟩,
            Fintype.mem_piFinset.mp ht 3⟩, e4.apply_symm_apply t⟩
        · intro s _
          dsimp only [e4, α4]
          simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          rw [show s.1.1.2 * 1 * s.1.2 * s.1.1.1 * s.2 = s.1.1.1 * s.1.1.2 * s.1.2 * s.2 by ring]
          by_cases h1 : y_k < (s.1.1.2 : ℝ) * (s.1.2 : ℝ) <;>
            by_cases h2 : s.1.1.2 * s.1.2 * s.2 ∈ Finset.Icc L_k U_k <;>
            by_cases h3 : IsRoughGt (s.1.2 : ℝ) s.1.1.2 ∧ RoughWindows.IsRoughGe (s.1.2 : ℝ) s.2 ∧
              s.1.2 ∈ Finset.Icc 1 ⌊z1Param x ε⌋₊ ∧ s.1.2.Prime ∧ z0Param x < (s.1.2 : ℝ) <;>
            simp [h1, h2, h3]
      simp_rw [hSumEq]
      have hRes := hSep4 N4 α4 hN4_1 hN4prod hNlog4 hBigDP4 hα4Bd fun lo hi hLH => by
        have hEqBox : ∀ q : ℕ,
            (∑ t ∈ Fintype.piFinset (fun i => Finset.Icc (lo i) (hi i)), α4 t * apWeightC a q (∏ i : Fin 4, t i)) =
            ∑ d ∈ Finset.Icc (lo 1) (hi 1), ∑ e ∈ Finset.Icc 1 1, ∑ p ∈ Finset.Icc (lo 2) (hi 2),
              ∑ m ∈ Finset.Icc (lo 0) (hi 0), ∑ n ∈ Finset.Icc (lo 3) (hi 3),
                if IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ p ∈ Finset.Icc 1 ⌊z1Param x ε⌋₊ ∧ p.Prime ∧ z0Param x < (p : ℝ)
                then α_d d * β e * γ m * apWeightC a q (d * e * p * m * n) else 0 := fun q => by
          simp_rw [Finset.Icc_self, Finset.sum_singleton]
          have hSw : (∑ d ∈ Finset.Icc (lo 1) (hi 1), ∑ p ∈ Finset.Icc (lo 2) (hi 2),
                ∑ m ∈ Finset.Icc (lo 0) (hi 0), ∑ n ∈ Finset.Icc (lo 3) (hi 3),
                  if IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ p ∈ Finset.Icc 1 ⌊z1Param x ε⌋₊ ∧ p.Prime ∧ z0Param x < (p : ℝ)
                  then α_d d * β 1 * γ m * apWeightC a q (d * 1 * p * m * n) else 0) =
              ∑ m ∈ Finset.Icc (lo 0) (hi 0), ∑ d ∈ Finset.Icc (lo 1) (hi 1),
                ∑ p ∈ Finset.Icc (lo 2) (hi 2), ∑ n ∈ Finset.Icc (lo 3) (hi 3),
                  if IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ p ∈ Finset.Icc 1 ⌊z1Param x ε⌋₊ ∧ p.Prime ∧ z0Param x < (p : ℝ)
                  then α_d d * β 1 * γ m * apWeightC a q (d * 1 * p * m * n) else 0 := by
            calc _ = ∑ d ∈ _, ∑ m ∈ _, ∑ p ∈ _, ∑ n ∈ _, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = _ := Finset.sum_comm
          rw [hSw]; symm
          rw [← Finset.sum_product', ← Finset.sum_product', ← Finset.sum_product']
          refine Finset.sum_nbij e4.toFun ?_ (fun _ _ _ _ h => e4.injective h) ?_ ?_
          · intro s hs; obtain ⟨hmdp, hn⟩ := Finset.mem_product.mp hs; obtain ⟨hmd, hp⟩ := Finset.mem_product.mp hmdp
            obtain ⟨hm, hd⟩ := Finset.mem_product.mp hmd
            exact Fintype.mem_piFinset.mpr fun i => by fin_cases i <;> assumption
          · intro t ht
            exact ⟨e4.symm t, Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
              ⟨Fintype.mem_piFinset.mp ht 0, Fintype.mem_piFinset.mp ht 1⟩, Fintype.mem_piFinset.mp ht 2⟩,
              Fintype.mem_piFinset.mp ht 3⟩, e4.apply_symm_apply t⟩
          · intro s _
            dsimp only [e4, α4]
            simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            rw [show s.1.1.2 * 1 * s.1.2 * s.1.1.1 * s.2 = s.1.1.1 * s.1.1.2 * s.1.2 * s.2 by ring]
            by_cases h : IsRoughGt (s.1.2 : ℝ) s.1.1.2 ∧ RoughWindows.IsRoughGe (s.1.2 : ℝ) s.2 ∧
                s.1.2 ∈ Finset.Icc 1 ⌊z1Param x ε⌋₊ ∧ s.1.2.Prime ∧ z0Param x < (s.1.2 : ℝ) <;>
              simp [h]
        simp_rw [hEqBox]
        exact hVb4 (lo 1) (hi 1) 1 1 (lo 2) (hi 2) (lo 0) (hi 0) (lo 3) (hi 3)
          (hLH 1).1 (hLH 1).2 (by rw [Nat.floor_eq_zero.mpr (by norm_num)]; omega)
          (by rw [show (2 : ℝ) * ((1 : ℝ) / 2) = 1 by norm_num, Nat.floor_one])
          (hLH 2).1 (hLH 2).2 (hLH 0).1 (hLH 0).2 (hLH 3).1 (hLH 3).2
      exact hRes.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by linarith only [le_max_left C_err4 C_err5, hCvbNn]) hxPos.le) (Real.rpow_nonneg hlogPos.le A_dyad))
    ·
      let N5 : Fin 5 → ℝ := ![E_sc, M_sc, D_sc, P_sc, N_sc]
      let α5 : (Fin 5 → ℕ) → ℂ := fun t =>
        if IsRoughGt (t 3 : ℝ) (t 2) ∧ RoughWindows.IsRoughGe (t 3 : ℝ) (t 4) ∧ t 3 ∈ Finset.Icc 1 ⌊z1Param x ε⌋₊ ∧ (t 3).Prime ∧ z0Param x < (t 3 : ℝ)
        then α_d (t 2) * β (t 0) * γ (t 1) else 0
      have hN5_1 : ∀ i : Fin 5, 1 ≤ N5 i := fun i => by fin_cases i <;> assumption
      have hN5prod : (∏ i : Fin 5, N5 i) ≤ 2 * c₂ * x := by
        simp only [Fin.prod_univ_five, N5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        have h1 : E_sc * M_sc * (D_sc * P_sc * N_sc) ≤ E_sc * M_sc * (2 * P_k) :=
          mul_le_mul_of_nonneg_left hDPNle (mul_nonneg (by linarith only [hE1]) (by linarith only [hM1]))
        linarith only [h1, hEMPkHi, show E_sc * M_sc * (2 * P_k) = 2 * (E_sc * M_sc * P_k) by ring,
          show E_sc * M_sc * D_sc * P_sc * N_sc = E_sc * M_sc * (D_sc * P_sc * N_sc) by ring]
      have hα5Bd : ∀ t ∈ dyadicBox N5, ‖α5 t‖ ≤ ((∏ i : Fin 5, t i).divisors.card : ℝ) ^ 4 := fun t ht => by
        dsimp only [α5]; split_ifs
        · have ht0 : 1 ≤ t 0 := by have := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp ht 0)).1; omega
          have ht1 : 1 ≤ t 1 := by have := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp ht 1)).1; omega
          have ht2 : 1 ≤ t 2 := by have := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp ht 2)).1; omega
          have ht3 : 1 ≤ t 3 := by have := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp ht 3)).1; omega
          have ht4 : 1 ≤ t 4 := by have := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp ht 4)).1; omega
          have hpr0 : ∏ i : Fin 5, t i ≠ 0 := by rw [Fin.prod_univ_five]; positivity
          have hD0 : ((t 0).divisors.card : ℝ) ≤ ((∏ i : Fin 5, t i).divisors.card : ℝ) :=
            Nat.cast_le.mpr (Finset.card_le_card (Nat.divisors_subset_of_dvd hpr0 ⟨t 1 * t 2 * t 3 * t 4, by rw [Fin.prod_univ_five]; ring⟩))
          have hD1 : ((t 1).divisors.card : ℝ) ≤ ((∏ i : Fin 5, t i).divisors.card : ℝ) :=
            Nat.cast_le.mpr (Finset.card_le_card (Nat.divisors_subset_of_dvd hpr0 ⟨t 0 * t 2 * t 3 * t 4, by rw [Fin.prod_univ_five]; ring⟩))
          have h1 : ‖β (t 0)‖ ≤ ((∏ i : Fin 5, t i).divisors.card : ℝ) ^ (3 : ℕ) := by
            have := (hDivβ (t 0) ht0).trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hD0 (by norm_num))
            rwa [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
          have h2 : ‖γ (t 1)‖ ≤ ((∏ i : Fin 5, t i).divisors.card : ℝ) := by
            have := hDivγ (t 1) ht1; rw [Real.rpow_one] at this; exact this.trans hD1
          rw [norm_mul, norm_mul]
          calc ‖α_d (t 2)‖ * ‖β (t 0)‖ * ‖γ (t 1)‖
              ≤ (1 * ((∏ i : Fin 5, t i).divisors.card : ℝ) ^ 3) * ((∏ i : Fin 5, t i).divisors.card : ℝ) :=
                mul_le_mul (mul_le_mul (hα1 _) h1 (norm_nonneg _) zero_le_one) h2 (norm_nonneg _) (mul_nonneg zero_le_one (pow_nonneg (Nat.cast_nonneg _) 3))
            _ = ((∏ i : Fin 5, t i).divisors.card : ℝ) ^ 4 := by ring
        · rw [norm_zero]; exact pow_nonneg (Nat.cast_nonneg _) 4
      let e5 : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ ≃ (Fin 5 → ℕ) :=
        { toFun := fun s => ![s.1.1.1.1, s.1.1.1.2, s.1.1.2, s.1.2, s.2],
          invFun := fun t => ((((t 0, t 1), t 2), t 3), t 4),
          left_inv := fun ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩ => rfl, right_inv := fun t => by ext i; fin_cases i <;> rfl }
      have hSumEq : ∀ q : ℕ,
          (∑ e ∈ dyadicIoc E_sc, ∑ m ∈ dyadicIoc M_sc, ∑ d ∈ dyadicIoc D_sc, ∑ p ∈ dyadicIoc P_sc, ∑ n ∈ dyadicIoc N_sc,
            if y_k < (d : ℝ) * (p : ℝ) ∧ d * p * n ∈ Finset.Icc L_k U_k ∧
               IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ p ∈ Finset.Icc 1 ⌊z1Param x ε⌋₊ ∧ p.Prime ∧ z0Param x < (p : ℝ)
            then α_d d * β e * γ m * apWeightC a q (d * e * p * m * n) else 0) =
          ∑ t ∈ dyadicBox N5, if y_k < (t 2 : ℝ) * (t 3 : ℝ) ∧ t 2 * t 3 * t 4 ∈ Finset.Icc L_k U_k
            then α5 t * apWeightC a q (∏ i : Fin 5, t i) else 0 := fun q => by
        rw [← Finset.sum_product', ← Finset.sum_product', ← Finset.sum_product', ← Finset.sum_product']
        refine Finset.sum_nbij e5.toFun ?_ (fun _ _ _ _ h => e5.injective h) ?_ ?_
        · intro s hs; obtain ⟨hemdp, hn⟩ := Finset.mem_product.mp hs; obtain ⟨hemd, hp⟩ := Finset.mem_product.mp hemdp
          obtain ⟨hem, hd⟩ := Finset.mem_product.mp hemd; obtain ⟨he, hm⟩ := Finset.mem_product.mp hem
          exact Fintype.mem_piFinset.mpr fun i => by fin_cases i <;> assumption
        · intro t ht
          exact ⟨e5.symm t, Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
            ⟨Fintype.mem_piFinset.mp ht 0, Fintype.mem_piFinset.mp ht 1⟩, Fintype.mem_piFinset.mp ht 2⟩,
            Fintype.mem_piFinset.mp ht 3⟩, Fintype.mem_piFinset.mp ht 4⟩, e5.apply_symm_apply t⟩
        · intro s _
          dsimp only [e5, α5]
          simp only [Fin.prod_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          rw [show s.1.1.2 * s.1.1.1.1 * s.1.2 * s.1.1.1.2 * s.2 = s.1.1.1.1 * s.1.1.1.2 * s.1.1.2 * s.1.2 * s.2 by ring]
          by_cases h1 : y_k < (s.1.1.2 : ℝ) * (s.1.2 : ℝ) <;>
            by_cases h2 : s.1.1.2 * s.1.2 * s.2 ∈ Finset.Icc L_k U_k <;>
            by_cases h3 : IsRoughGt (s.1.2 : ℝ) s.1.1.2 ∧ RoughWindows.IsRoughGe (s.1.2 : ℝ) s.2 ∧
              s.1.2 ∈ Finset.Icc 1 ⌊z1Param x ε⌋₊ ∧ s.1.2.Prime ∧ z0Param x < (s.1.2 : ℝ) <;>
            simp [h1, h2, h3]
      simp_rw [hSumEq]
      have hRes := hSep5 N5 α5 hN5_1 hN5prod hNlog5 hBigDP hα5Bd fun lo hi hLH => by
        have hEqBox : ∀ q : ℕ,
            (∑ t ∈ Fintype.piFinset (fun i => Finset.Icc (lo i) (hi i)), α5 t * apWeightC a q (∏ i : Fin 5, t i)) =
            ∑ d ∈ Finset.Icc (lo 2) (hi 2), ∑ e ∈ Finset.Icc (lo 0) (hi 0), ∑ p ∈ Finset.Icc (lo 3) (hi 3),
              ∑ m ∈ Finset.Icc (lo 1) (hi 1), ∑ n ∈ Finset.Icc (lo 4) (hi 4),
                if IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ p ∈ Finset.Icc 1 ⌊z1Param x ε⌋₊ ∧ p.Prime ∧ z0Param x < (p : ℝ)
                then α_d d * β e * γ m * apWeightC a q (d * e * p * m * n) else 0 := fun q => by
          have hSw : (∑ d ∈ Finset.Icc (lo 2) (hi 2), ∑ e ∈ Finset.Icc (lo 0) (hi 0), ∑ p ∈ Finset.Icc (lo 3) (hi 3),
                ∑ m ∈ Finset.Icc (lo 1) (hi 1), ∑ n ∈ Finset.Icc (lo 4) (hi 4),
                  if IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ p ∈ Finset.Icc 1 ⌊z1Param x ε⌋₊ ∧ p.Prime ∧ z0Param x < (p : ℝ)
                  then α_d d * β e * γ m * apWeightC a q (d * e * p * m * n) else 0) =
              ∑ e ∈ Finset.Icc (lo 0) (hi 0), ∑ m ∈ Finset.Icc (lo 1) (hi 1), ∑ d ∈ Finset.Icc (lo 2) (hi 2),
                ∑ p ∈ Finset.Icc (lo 3) (hi 3), ∑ n ∈ Finset.Icc (lo 4) (hi 4),
                  if IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ p ∈ Finset.Icc 1 ⌊z1Param x ε⌋₊ ∧ p.Prime ∧ z0Param x < (p : ℝ)
                  then α_d d * β e * γ m * apWeightC a q (d * e * p * m * n) else 0 := by
            calc _ = ∑ e ∈ _, ∑ d ∈ _, ∑ p ∈ _, ∑ m ∈ _, ∑ n ∈ _, _ := Finset.sum_comm
              _ = ∑ e ∈ _, ∑ d ∈ _, ∑ m ∈ _, ∑ p ∈ _, ∑ n ∈ _, _ :=
                    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          rw [hSw]; symm
          rw [← Finset.sum_product', ← Finset.sum_product', ← Finset.sum_product', ← Finset.sum_product']
          refine Finset.sum_nbij e5.toFun ?_ (fun _ _ _ _ h => e5.injective h) ?_ ?_
          · intro s hs; obtain ⟨hemdp, hn⟩ := Finset.mem_product.mp hs; obtain ⟨hemd, hp⟩ := Finset.mem_product.mp hemdp
            obtain ⟨hem, hd⟩ := Finset.mem_product.mp hemd; obtain ⟨he, hm⟩ := Finset.mem_product.mp hem
            exact Fintype.mem_piFinset.mpr fun i => by fin_cases i <;> assumption
          · intro t ht
            exact ⟨e5.symm t, Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
              ⟨Fintype.mem_piFinset.mp ht 0, Fintype.mem_piFinset.mp ht 1⟩, Fintype.mem_piFinset.mp ht 2⟩,
              Fintype.mem_piFinset.mp ht 3⟩, Fintype.mem_piFinset.mp ht 4⟩, e5.apply_symm_apply t⟩
          · intro s _
            dsimp only [e5, α5]
            simp only [Fin.prod_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            rw [show s.1.1.2 * s.1.1.1.1 * s.1.2 * s.1.1.1.2 * s.2 = s.1.1.1.1 * s.1.1.1.2 * s.1.1.2 * s.1.2 * s.2 by ring]
            by_cases h : IsRoughGt (s.1.2 : ℝ) s.1.1.2 ∧ RoughWindows.IsRoughGe (s.1.2 : ℝ) s.2 ∧
                s.1.2 ∈ Finset.Icc 1 ⌊z1Param x ε⌋₊ ∧ s.1.2.Prime ∧ z0Param x < (s.1.2 : ℝ) <;>
              simp [h]
        simp_rw [hEqBox]
        exact hVbBox (lo 2) (hi 2) (lo 0) (hi 0) (lo 3) (hi 3) (lo 1) (hi 1) (lo 4) (hi 4)
          (hLH 2).1 (hLH 2).2 (hLH 0).1 (hLH 0).2 (hLH 3).1 (hLH 3).2 (hLH 1).1 (hLH 1).2 (hLH 4).1 (hLH 4).2
      exact hRes.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by linarith only [le_max_right C_err4 C_err5, hCvbNn]) hxPos.le) (Real.rpow_nonneg hlogPos.le A_dyad))
  ·
    have hDlt : D_sc < (Real.log x) ^ C_K5 := lt_of_le_of_lt (le_max_left _ _) (lt_of_not_ge hBigDP)
    have hPlt : P_sc < (Real.log x) ^ C_K5 := lt_of_le_of_lt (le_max_right _ _) (lt_of_not_ge hBigDP)
    have hPullDP : ∀ q : ℕ,
        (∑ e ∈ dyadicIoc E_sc, ∑ m ∈ dyadicIoc M_sc, ∑ d ∈ dyadicIoc D_sc, ∑ p ∈ dyadicIoc P_sc, ∑ n ∈ dyadicIoc N_sc,
          if y_k < (d : ℝ) * (p : ℝ) ∧ d * p * n ∈ Finset.Icc L_k U_k ∧
             IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ p ∈ Finset.Icc 1 ⌊z1Param x ε⌋₊ ∧ p.Prime ∧ z0Param x < (p : ℝ)
          then α_d d * β e * γ m * apWeightC a q (d * e * p * m * n) else 0) =
        ∑ d ∈ dyadicIoc D_sc, ∑ p ∈ dyadicIoc P_sc,
          if y_k < (d : ℝ) * (p : ℝ) then
            ∑ d' ∈ Finset.Icc d d, ∑ e ∈ Finset.Icc (⌊E_sc⌋₊ + 1) ⌊2 * E_sc⌋₊, ∑ p' ∈ Finset.Icc p p,
              ∑ m ∈ Finset.Icc (⌊M_sc⌋₊ + 1) ⌊2 * M_sc⌋₊,
                ∑ n ∈ Finset.Icc (max (⌊N_sc⌋₊ + 1) ((L_k - 1) / (d * p) + 1)) (min ⌊2 * N_sc⌋₊ (U_k / (d * p))),
                  if IsRoughGt (p' : ℝ) d' ∧ RoughWindows.IsRoughGe (p' : ℝ) n ∧ p' ∈ Finset.Icc 1 ⌊z1Param x ε⌋₊ ∧ p'.Prime ∧ z0Param x < (p' : ℝ)
                  then α_d d' * β e * γ m * apWeightC a q (d' * e * p' * m * n) else 0
          else 0 := fun q => by
      have hSw : (∑ e ∈ dyadicIoc E_sc, ∑ m ∈ dyadicIoc M_sc, ∑ d ∈ dyadicIoc D_sc, ∑ p ∈ dyadicIoc P_sc, ∑ n ∈ dyadicIoc N_sc,
            if y_k < (d : ℝ) * (p : ℝ) ∧ d * p * n ∈ Finset.Icc L_k U_k ∧
               IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ p ∈ Finset.Icc 1 ⌊z1Param x ε⌋₊ ∧ p.Prime ∧ z0Param x < (p : ℝ)
            then α_d d * β e * γ m * apWeightC a q (d * e * p * m * n) else 0) =
          ∑ d ∈ dyadicIoc D_sc, ∑ p ∈ dyadicIoc P_sc, ∑ e ∈ dyadicIoc E_sc, ∑ m ∈ dyadicIoc M_sc, ∑ n ∈ dyadicIoc N_sc,
            if y_k < (d : ℝ) * (p : ℝ) ∧ d * p * n ∈ Finset.Icc L_k U_k ∧
               IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ p ∈ Finset.Icc 1 ⌊z1Param x ε⌋₊ ∧ p.Prime ∧ z0Param x < (p : ℝ)
            then α_d d * β e * γ m * apWeightC a q (d * e * p * m * n) else 0 := by
        calc _ = ∑ e ∈ _, ∑ d ∈ _, ∑ m ∈ _, ∑ p ∈ _, ∑ n ∈ _, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ d ∈ _, ∑ e ∈ _, ∑ m ∈ _, ∑ p ∈ _, ∑ n ∈ _, _ := Finset.sum_comm
          _ = ∑ d ∈ _, ∑ e ∈ _, ∑ p ∈ _, ∑ m ∈ _, ∑ n ∈ _, _ :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [hSw]
      have hIocIcc : ∀ S : ℝ, dyadicIoc S = Finset.Icc (⌊S⌋₊ + 1) ⌊2 * S⌋₊ := fun S => by
        ext u; simp only [dyadicIoc, Finset.mem_Ioc, Finset.mem_Icc]; omega
      refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun p hp => ?_
      have hdpPos : 0 < d * p := Nat.mul_pos (by have := (Finset.mem_Ioc.mp hd).1; omega) (by have := (Finset.mem_Ioc.mp hp).1; omega)
      by_cases hYdp : y_k < (d : ℝ) * (p : ℝ)
      · simp only [hYdp, true_and, ↓reduceIte, Finset.Icc_self, Finset.sum_singleton, hIocIcc E_sc, hIocIcc M_sc]
        refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun m _ => ?_
        have hSubN : Finset.Icc (max (⌊N_sc⌋₊ + 1) ((L_k - 1) / (d * p) + 1)) (min ⌊2 * N_sc⌋₊ (U_k / (d * p))) ⊆ dyadicIoc N_sc := fun n hn => by
          obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
          exact Finset.mem_Ioc.mpr ⟨by omega, h2.trans (min_le_left _ _)⟩
        rw [← Finset.sum_subset hSubN]
        · refine Finset.sum_congr rfl fun n hn => ?_
          obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
          have hLle : L_k ≤ d * p * n := by
            have hlt : (L_k - 1) / (d * p) < n := by omega
            have h1 := (Nat.div_lt_iff_lt_mul hdpPos).mp hlt
            have h2 : n * (d * p) = d * p * n := by ring
            omega
          have hUle : d * p * n ≤ U_k := by
            have := (Nat.le_div_iff_mul_le hdpPos).mp (h2.trans (min_le_right _ _)); linarith only [this, mul_comm (d * p) n]
          simp only [Finset.mem_Icc.mpr ⟨hLle, hUle⟩, true_and]
        · intro n hn hnot
          have hnotI : d * p * n ∉ Finset.Icc L_k U_k := fun hLU => hnot <| Finset.mem_Icc.mpr ⟨
            max_le (by have := (Finset.mem_Ioc.mp hn).1; omega) (by
              have hlt : (L_k - 1) / (d * p) < n := (Nat.div_lt_iff_lt_mul hdpPos).mpr (by
                have h1 := (Finset.mem_Icc.mp hLU).1
                have h2 : n * (d * p) = d * p * n := by ring
                omega)
              omega),
            le_min (Finset.mem_Ioc.mp hn).2 ((Nat.le_div_iff_mul_le hdpPos).mpr (by have := (Finset.mem_Icc.mp hLU).2; linarith only [this, mul_comm (d * p) n]))⟩
          simp only [hnotI, false_and, ↓reduceIte]
      · simp only [hYdp, false_and, ↓reduceIte, Finset.sum_const_zero]
    simp_rw [hPullDP]
    have hEachDP : ∀ d ∈ dyadicIoc D_sc, ∀ p ∈ dyadicIoc P_sc,
        (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖if y_k < (d : ℝ) * (p : ℝ) then
              ∑ d' ∈ Finset.Icc d d, ∑ e ∈ Finset.Icc (⌊E_sc⌋₊ + 1) ⌊2 * E_sc⌋₊, ∑ p' ∈ Finset.Icc p p,
                ∑ m ∈ Finset.Icc (⌊M_sc⌋₊ + 1) ⌊2 * M_sc⌋₊,
                  ∑ n ∈ Finset.Icc (max (⌊N_sc⌋₊ + 1) ((L_k - 1) / (d * p) + 1)) (min ⌊2 * N_sc⌋₊ (U_k / (d * p))),
                    if IsRoughGt (p' : ℝ) d' ∧ RoughWindows.IsRoughGe (p' : ℝ) n ∧ p' ∈ Finset.Icc 1 ⌊z1Param x ε⌋₊ ∧ p'.Prime ∧ z0Param x < (p' : ℝ)
                    then α_d d' * β e * γ m * apWeightC a (q₁ * q₂) (d' * e * p' * m * n) else 0
            else 0‖) ≤ C_vb * x / (Real.log x) ^ (A_dyad + ((5 * C_K5 : ℕ) : ℝ)) := fun d hd p hp => by
      by_cases hYdp : y_k < (d : ℝ) * (p : ℝ)
      · simp only [hYdp, ↓reduceIte]
        exact hVbBox d d (⌊E_sc⌋₊ + 1) ⌊2 * E_sc⌋₊ p p (⌊M_sc⌋₊ + 1) ⌊2 * M_sc⌋₊
          (max (⌊N_sc⌋₊ + 1) ((L_k - 1) / (d * p) + 1)) (min ⌊2 * N_sc⌋₊ (U_k / (d * p)))
          (Finset.mem_Ioc.mp hd).1 (Finset.mem_Ioc.mp hd).2 (Nat.lt_succ_self _) le_rfl
          (Finset.mem_Ioc.mp hp).1 (Finset.mem_Ioc.mp hp).2 (Nat.lt_succ_self _) le_rfl
          (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)) (min_le_left _ _)
      · simp only [hYdp, ↓reduceIte, norm_zero, Finset.sum_const_zero]
        exact div_nonneg (mul_nonneg hCvbNn hxPos.le) (Real.rpow_nonneg hlogPos.le _)
    have hSwap :
        (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ∑ d ∈ dyadicIoc D_sc, ∑ p ∈ dyadicIoc P_sc,
              ‖if y_k < (d : ℝ) * (p : ℝ) then
                ∑ d' ∈ Finset.Icc d d, ∑ e ∈ Finset.Icc (⌊E_sc⌋₊ + 1) ⌊2 * E_sc⌋₊, ∑ p' ∈ Finset.Icc p p,
                  ∑ m ∈ Finset.Icc (⌊M_sc⌋₊ + 1) ⌊2 * M_sc⌋₊,
                    ∑ n ∈ Finset.Icc (max (⌊N_sc⌋₊ + 1) ((L_k - 1) / (d * p) + 1)) (min ⌊2 * N_sc⌋₊ (U_k / (d * p))),
                      if IsRoughGt (p' : ℝ) d' ∧ RoughWindows.IsRoughGe (p' : ℝ) n ∧ p' ∈ Finset.Icc 1 ⌊z1Param x ε⌋₊ ∧ p'.Prime ∧ z0Param x < (p' : ℝ)
                      then α_d d' * β e * γ m * apWeightC a (q₁ * q₂) (d' * e * p' * m * n) else 0
              else 0‖) =
        ∑ d ∈ dyadicIoc D_sc, ∑ p ∈ dyadicIoc P_sc,
          ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
            ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
              ‖if y_k < (d : ℝ) * (p : ℝ) then
                ∑ d' ∈ Finset.Icc d d, ∑ e ∈ Finset.Icc (⌊E_sc⌋₊ + 1) ⌊2 * E_sc⌋₊, ∑ p' ∈ Finset.Icc p p,
                  ∑ m ∈ Finset.Icc (⌊M_sc⌋₊ + 1) ⌊2 * M_sc⌋₊,
                    ∑ n ∈ Finset.Icc (max (⌊N_sc⌋₊ + 1) ((L_k - 1) / (d * p) + 1)) (min ⌊2 * N_sc⌋₊ (U_k / (d * p))),
                      if IsRoughGt (p' : ℝ) d' ∧ RoughWindows.IsRoughGe (p' : ℝ) n ∧ p' ∈ Finset.Icc 1 ⌊z1Param x ε⌋₊ ∧ p'.Prime ∧ z0Param x < (p' : ℝ)
                      then α_d d' * β e * γ m * apWeightC a (q₁ * q₂) (d' * e * p' * m * n) else 0
              else 0‖ := by
      calc _ = ∑ q₁ ∈ _, ∑ d ∈ _, ∑ q₂ ∈ _, ∑ p ∈ _, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ d ∈ _, ∑ q₁ ∈ _, ∑ q₂ ∈ _, ∑ p ∈ _, _ := Finset.sum_comm
        _ = ∑ d ∈ _, ∑ q₁ ∈ _, ∑ p ∈ _, ∑ q₂ ∈ _, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    have hCardD : ((dyadicIoc D_sc).card : ℝ) ≤ 2 * (Real.log x) ^ C_K5 := by
      have hc : (dyadicIoc D_sc).card ≤ ⌊2 * D_sc⌋₊ := by rw [dyadicIoc, Nat.card_Ioc]; omega
      exact ((Nat.cast_le.mpr hc).trans (Nat.floor_le (by linarith only [hD1]))).trans (by linarith only [hDlt])
    have hCardP : ((dyadicIoc P_sc).card : ℝ) ≤ 2 * (Real.log x) ^ C_K5 := by
      have hc : (dyadicIoc P_sc).card ≤ ⌊2 * P_sc⌋₊ := by rw [dyadicIoc, Nat.card_Ioc]; omega
      exact ((Nat.cast_le.mpr hc).trans (Nat.floor_le (by linarith only [hP1]))).trans (by linarith only [hPlt])
    have hPow25 : (Real.log x) ^ (2 * C_K5) ≤ (Real.log x) ^ (5 * C_K5) :=
      pow_le_pow_right₀ (by linarith only [hlogGe2]) (by omega)
    calc _ ≤ ∑ d ∈ dyadicIoc D_sc, ∑ p ∈ dyadicIoc P_sc, (C_vb * x / (Real.log x) ^ (A_dyad + ((5 * C_K5 : ℕ) : ℝ))) :=
          ((Finset.sum_le_sum fun q₁ _ => Finset.sum_le_sum fun q₂ _ =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)).trans_eq hSwap).trans
            (Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun p hp => hEachDP d hd p hp)
      _ = ((dyadicIoc D_sc).card : ℝ) * ((dyadicIoc P_sc).card : ℝ) *
            (C_vb * x / (Real.log x) ^ (A_dyad + ((5 * C_K5 : ℕ) : ℝ))) := by simp [mul_assoc]
      _ ≤ (4 * (Real.log x) ^ (2 * C_K5)) * (C_vb * x / (Real.log x) ^ (A_dyad + ((5 * C_K5 : ℕ) : ℝ))) := by
          refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (mul_nonneg hCvbNn hxPos.le) (Real.rpow_nonneg hlogPos.le _))
          calc ((dyadicIoc D_sc).card : ℝ) * ((dyadicIoc P_sc).card : ℝ)
              ≤ (2 * (Real.log x) ^ C_K5) * (2 * (Real.log x) ^ C_K5) := mul_le_mul hCardD hCardP (Nat.cast_nonneg _) (by positivity)
            _ = 4 * (Real.log x) ^ (2 * C_K5) := by rw [show 2 * C_K5 = C_K5 + C_K5 by omega, pow_add]; ring
      _ ≤ (4 * (Real.log x) ^ (5 * C_K5)) * (C_vb * x / (Real.log x) ^ (A_dyad + ((5 * C_K5 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow25 (by norm_num))
            (div_nonneg (mul_nonneg hCvbNn hxPos.le) (Real.rpow_nonneg hlogPos.le _))
      _ = 4 * C_vb * x / (Real.log x) ^ A_dyad := by
          rw [Real.rpow_add hlogPos, Real.rpow_natCast]
          field_simp [(Real.rpow_pos_of_pos hlogPos A_dyad).ne', (pow_pos hlogPos (5 * C_K5)).ne']
      _ ≤ (max C_err4 C_err5 + 4 * C_vb) * x / (Real.log x) ^ A_dyad :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [le_trans hCerr4Nn (le_max_left C_err4 C_err5)]) hxPos.le)
            (Real.rpow_nonneg hlogPos.le A_dyad)

set_option maxHeartbeats 3000000 in
lemma h5ThreePrimes_threePrimes_vterm_dge2_n1_piece_le
    {a : ℤ} {ε A_dyad c₂ C_vb C_err3 C_err4 x Q₁ Q₂ E_sc M_sc P_k D_sc P_sc : ℝ}
    {L_k U_k C_K3 C_K4 : ℕ}
    {α_d β γ : ℕ → ℂ}
    (hx16 : 16 ≤ x)
    (hEsc : E_sc = (1 : ℝ) / 2 ∨ 1 ≤ E_sc) (hM1 : 1 ≤ M_sc) (hD1 : 1 ≤ D_sc) (hP1 : 1 ≤ P_sc)
    (hEMPkHi : E_sc * M_sc * P_k ≤ c₂ * x) (hDPle : D_sc * P_sc ≤ 2 * P_k)
    (hDPlog3 : (Real.log x) ^ C_K3 ≤ max D_sc P_sc) (hDPlog4 : (Real.log x) ^ C_K4 ≤ max D_sc P_sc)
    (hα1 : ∀ d, ‖α_d d‖ ≤ 1) (hDivβ : DivisorBounded 3 β) (hDivγ : DivisorBounded 1 γ)
    (hEhalfBox : E_sc = (1 : ℝ) / 2 → ∀ (M₁ M₂ D₁ D₂ P₁ P₂ : ℕ),
      ⌊M_sc⌋₊ < M₁ → M₂ ≤ ⌊2 * M_sc⌋₊ →
      ⌊D_sc⌋₊ < D₁ → D₂ ≤ ⌊2 * D_sc⌋₊ → ⌊P_sc⌋₊ < P₁ → P₂ ≤ ⌊2 * P_sc⌋₊ →
      ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ m ∈ Finset.Icc M₁ M₂, ∑ d ∈ Finset.Icc D₁ D₂, ∑ p ∈ Finset.Icc P₁ P₂,
            if IsRoughGt (p : ℝ) d ∧ p ∈ Finset.Icc 1 ⌊z1Param x ε⌋₊ ∧ p.Prime ∧ z0Param x < (p : ℝ)
            then α_d d * β 1 * γ m * apWeightC a (q₁ * q₂) (d * 1 * p * m * 1) else 0‖ ≤
        C_vb * x / (Real.log x) ^ (A_dyad + ((3 * C_K3 : ℕ) : ℝ)))
    (hEge1Box : ∀ (E₁ E₂ M₁ M₂ D₁ D₂ P₁ P₂ : ℕ),
      ⌊E_sc⌋₊ < E₁ → E₂ ≤ ⌊2 * E_sc⌋₊ → ⌊M_sc⌋₊ < M₁ → M₂ ≤ ⌊2 * M_sc⌋₊ →
      ⌊D_sc⌋₊ < D₁ → D₂ ≤ ⌊2 * D_sc⌋₊ → ⌊P_sc⌋₊ < P₁ → P₂ ≤ ⌊2 * P_sc⌋₊ →
      ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ e ∈ Finset.Icc E₁ E₂, ∑ m ∈ Finset.Icc M₁ M₂, ∑ d ∈ Finset.Icc D₁ D₂, ∑ p ∈ Finset.Icc P₁ P₂,
            if IsRoughGt (p : ℝ) d ∧ p ∈ Finset.Icc 1 ⌊z1Param x ε⌋₊ ∧ p.Prime ∧ z0Param x < (p : ℝ)
            then α_d d * β e * γ m * apWeightC a (q₁ * q₂) (d * e * p * m * 1) else 0‖ ≤
        C_vb * x / (Real.log x) ^ (A_dyad + ((4 * C_K4 : ℕ) : ℝ)))
    (hSep3 : ∀ (N : Fin 3 → ℝ) (α : (Fin 3 → ℕ) → ℂ),
      (∀ i, 1 ≤ N i) → (∏ i : Fin 3, N i) ≤ 4 * c₂ * x →
      (Real.log x) ^ C_K3 ≤ max (N 1) (N 2) →
      (∀ n ∈ dyadicBox N, ‖α n‖ ≤ ((∏ i : Fin 3, n i).divisors.card : ℝ) ^ 4) →
      (∀ lo hi : Fin 3 → ℕ, (∀ i, ⌊N i⌋₊ < lo i ∧ hi i ≤ ⌊2 * N i⌋₊) →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ n ∈ Fintype.piFinset (fun i => Finset.Icc (lo i) (hi i)), α n * apWeightC a (q₁ * q₂) (∏ i : Fin 3, n i)‖ ≤
          C_vb * x / (Real.log x) ^ (A_dyad + ((3 * C_K3 : ℕ) : ℝ))) →
      ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ n ∈ dyadicBox N, if n 1 * n 2 ∈ Finset.Icc L_k U_k then α n * apWeightC a (q₁ * q₂) (∏ i : Fin 3, n i) else 0‖ ≤
        (C_err3 + C_vb) * x / (Real.log x) ^ A_dyad)
    (hSep4 : ∀ (N : Fin 4 → ℝ) (α : (Fin 4 → ℕ) → ℂ),
      (∀ i, 1 ≤ N i) → (∏ i : Fin 4, N i) ≤ 2 * c₂ * x →
      (Real.log x) ^ C_K4 ≤ max (N 2) (N 3) →
      (∀ n ∈ dyadicBox N, ‖α n‖ ≤ ((∏ i : Fin 4, n i).divisors.card : ℝ) ^ 4) →
      (∀ lo hi : Fin 4 → ℕ, (∀ i, ⌊N i⌋₊ < lo i ∧ hi i ≤ ⌊2 * N i⌋₊) →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ n ∈ Fintype.piFinset (fun i => Finset.Icc (lo i) (hi i)), α n * apWeightC a (q₁ * q₂) (∏ i : Fin 4, n i)‖ ≤
          C_vb * x / (Real.log x) ^ (A_dyad + ((4 * C_K4 : ℕ) : ℝ))) →
      ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ n ∈ dyadicBox N, if n 2 * n 3 ∈ Finset.Icc L_k U_k then α n * apWeightC a (q₁ * q₂) (∏ i : Fin 4, n i) else 0‖ ≤
        (C_err4 + C_vb) * x / (Real.log x) ^ A_dyad) :
    ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
        ‖∑ e ∈ dyadicIoc E_sc, ∑ m ∈ dyadicIoc M_sc, ∑ d ∈ dyadicIoc D_sc, ∑ p ∈ dyadicIoc P_sc,
          if d * p ∈ Finset.Icc L_k U_k ∧ IsRoughGt (p : ℝ) d ∧
             p ∈ Finset.Icc 1 ⌊z1Param x ε⌋₊ ∧ p.Prime ∧ z0Param x < (p : ℝ)
          then α_d d * β e * γ m * apWeightC a (q₁ * q₂) (d * e * p * m * 1) else 0‖ ≤
      (max C_err3 C_err4 + C_vb) * x / (Real.log x) ^ A_dyad := by
  have hxPos : 0 < x := by linarith only [hx16]
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
  rcases hEsc with rfl | hE1
  · let N3 : Fin 3 → ℝ := ![M_sc, D_sc, P_sc]
    let α3 : (Fin 3 → ℕ) → ℂ := fun t =>
      if IsRoughGt (t 2 : ℝ) (t 1) ∧ t 2 ∈ Finset.Icc 1 ⌊z1Param x ε⌋₊ ∧ (t 2).Prime ∧ z0Param x < (t 2 : ℝ)
      then α_d (t 1) * β 1 * γ (t 0) else 0
    have hN3_1 : ∀ i : Fin 3, 1 ≤ N3 i := fun i => by fin_cases i <;> assumption
    have hN3prod : (∏ i : Fin 3, N3 i) ≤ 4 * c₂ * x := by
      simp only [Fin.prod_univ_three, N3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have h1 : M_sc * (D_sc * P_sc) ≤ M_sc * (2 * P_k) := mul_le_mul_of_nonneg_left hDPle (by linarith only [hM1])
      linarith only [h1, hEMPkHi, show (1 : ℝ) / 2 * M_sc * P_k * 4 = M_sc * (2 * P_k) by ring]
    have hα3Bd : ∀ t ∈ dyadicBox N3, ‖α3 t‖ ≤ ((∏ i : Fin 3, t i).divisors.card : ℝ) ^ 4 := fun t ht => by
      dsimp only [α3]; split_ifs
      · have ht0 : 1 ≤ t 0 := by have := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp ht 0)).1; omega
        have ht1 : 1 ≤ t 1 := by have := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp ht 1)).1; omega
        have ht2 : 1 ≤ t 2 := by have := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp ht 2)).1; omega
        have hpr0 : ∏ i : Fin 3, t i ≠ 0 := by rw [Fin.prod_univ_three]; positivity
        have hD0 : ((t 0).divisors.card : ℝ) ≤ ((∏ i : Fin 3, t i).divisors.card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card (Nat.divisors_subset_of_dvd hpr0 ⟨t 1 * t 2, by rw [Fin.prod_univ_three]; ring⟩))
        have h1 : ‖β 1‖ ≤ 1 := by simpa using hDivβ 1 le_rfl
        have h2 : ‖γ (t 0)‖ ≤ ((∏ i : Fin 3, t i).divisors.card : ℝ) := by
          have := hDivγ (t 0) ht0; rw [Real.rpow_one] at this; exact this.trans hD0
        have hdge1 : (1 : ℝ) ≤ ((∏ i : Fin 3, t i).divisors.card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, hpr0⟩⟩
        rw [norm_mul, norm_mul]
        calc ‖α_d (t 1)‖ * ‖β 1‖ * ‖γ (t 0)‖ ≤ (1 * 1) * ((∏ i : Fin 3, t i).divisors.card : ℝ) :=
              mul_le_mul (mul_le_mul (hα1 _) h1 (norm_nonneg _) zero_le_one) h2 (norm_nonneg _) (by norm_num)
          _ ≤ ((∏ i : Fin 3, t i).divisors.card : ℝ) ^ 4 := by
              rw [one_mul, one_mul]; simpa only [pow_one] using pow_le_pow_right₀ hdge1 (show 1 ≤ 4 by norm_num)
      · rw [norm_zero]; exact pow_nonneg (Nat.cast_nonneg _) 4
    let e3 : (ℕ × ℕ) × ℕ ≃ (Fin 3 → ℕ) :=
      { toFun := fun s => ![s.1.1, s.1.2, s.2], invFun := fun t => ((t 0, t 1), t 2),
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl, right_inv := fun t => by ext i; fin_cases i <;> rfl }
    have hSumEq : ∀ q : ℕ,
        (∑ e ∈ dyadicIoc ((1 : ℝ) / 2), ∑ m ∈ dyadicIoc M_sc, ∑ d ∈ dyadicIoc D_sc, ∑ p ∈ dyadicIoc P_sc,
          if d * p ∈ Finset.Icc L_k U_k ∧ IsRoughGt (p : ℝ) d ∧
             p ∈ Finset.Icc 1 ⌊z1Param x ε⌋₊ ∧ p.Prime ∧ z0Param x < (p : ℝ)
          then α_d d * β e * γ m * apWeightC a q (d * e * p * m * 1) else 0) =
        ∑ t ∈ dyadicBox N3, if t 1 * t 2 ∈ Finset.Icc L_k U_k then α3 t * apWeightC a q (∏ i : Fin 3, t i) else 0 := fun q => by
      rw [dyadicIoc_half_eq_singleton, Finset.sum_singleton, ← Finset.sum_product', ← Finset.sum_product']
      refine Finset.sum_nbij e3.toFun ?_ (fun _ _ _ _ h => e3.injective h) ?_ ?_
      · intro s hs; obtain ⟨hmd, hp⟩ := Finset.mem_product.mp hs; obtain ⟨hm, hd⟩ := Finset.mem_product.mp hmd
        exact Fintype.mem_piFinset.mpr fun i => by fin_cases i <;> assumption
      · intro t ht
        exact ⟨e3.symm t, Finset.mem_product.mpr ⟨Finset.mem_product.mpr
          ⟨Fintype.mem_piFinset.mp ht 0, Fintype.mem_piFinset.mp ht 1⟩, Fintype.mem_piFinset.mp ht 2⟩, e3.apply_symm_apply t⟩
      · intro s _; simp only [e3, α3, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          show s.1.2 * 1 * s.2 * s.1.1 * 1 = s.1.1 * s.1.2 * s.2 by ring]
        by_cases h1 : s.1.2 * s.2 ∈ Finset.Icc L_k U_k <;>
          by_cases h2 : IsRoughGt (s.2 : ℝ) s.1.2 ∧ s.2 ∈ Finset.Icc 1 ⌊z1Param x ε⌋₊ ∧ s.2.Prime ∧ z0Param x < (s.2 : ℝ) <;>
          simp [h1, h2]
    simp_rw [hSumEq]
    have hRes := hSep3 N3 α3 hN3_1 hN3prod hDPlog3 hα3Bd fun lo hi hLH => by
      have hEqBox : ∀ q : ℕ,
          (∑ t ∈ Fintype.piFinset (fun i => Finset.Icc (lo i) (hi i)), α3 t * apWeightC a q (∏ i : Fin 3, t i)) =
          ∑ m ∈ Finset.Icc (lo 0) (hi 0), ∑ d ∈ Finset.Icc (lo 1) (hi 1), ∑ p ∈ Finset.Icc (lo 2) (hi 2),
            if IsRoughGt (p : ℝ) d ∧ p ∈ Finset.Icc 1 ⌊z1Param x ε⌋₊ ∧ p.Prime ∧ z0Param x < (p : ℝ)
            then α_d d * β 1 * γ m * apWeightC a q (d * 1 * p * m * 1) else 0 := fun q => by
        symm
        rw [← Finset.sum_product', ← Finset.sum_product']
        refine Finset.sum_nbij e3.toFun ?_ (fun _ _ _ _ h => e3.injective h) ?_ ?_
        · intro s hs; obtain ⟨hmd, hp⟩ := Finset.mem_product.mp hs; obtain ⟨hm, hd⟩ := Finset.mem_product.mp hmd
          exact Fintype.mem_piFinset.mpr fun i => by fin_cases i <;> assumption
        · intro t ht
          exact ⟨e3.symm t, Finset.mem_product.mpr ⟨Finset.mem_product.mpr
            ⟨Fintype.mem_piFinset.mp ht 0, Fintype.mem_piFinset.mp ht 1⟩, Fintype.mem_piFinset.mp ht 2⟩, e3.apply_symm_apply t⟩
        · intro s _
          dsimp only [e3, α3]
          simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          rw [show s.1.2 * 1 * s.2 * s.1.1 * 1 = s.1.1 * s.1.2 * s.2 by ring]
          by_cases h : IsRoughGt (s.2 : ℝ) s.1.2 ∧ s.2 ∈ Finset.Icc 1 ⌊z1Param x ε⌋₊ ∧ s.2.Prime ∧ z0Param x < (s.2 : ℝ) <;>
            simp [h]
      simp_rw [hEqBox]
      exact hEhalfBox rfl (lo 0) (hi 0) (lo 1) (hi 1) (lo 2) (hi 2) (hLH 0).1 (hLH 0).2 (hLH 1).1 (hLH 1).2 (hLH 2).1 (hLH 2).2
    exact hRes.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (add_le_add (le_max_left _ _) le_rfl) hxPos.le)
      (Real.rpow_nonneg hlogPos.le A_dyad))
  · let N4 : Fin 4 → ℝ := ![E_sc, M_sc, D_sc, P_sc]
    let α4 : (Fin 4 → ℕ) → ℂ := fun t =>
      if IsRoughGt (t 3 : ℝ) (t 2) ∧ t 3 ∈ Finset.Icc 1 ⌊z1Param x ε⌋₊ ∧ (t 3).Prime ∧ z0Param x < (t 3 : ℝ)
      then α_d (t 2) * β (t 0) * γ (t 1) else 0
    have hN4_1 : ∀ i : Fin 4, 1 ≤ N4 i := fun i => by fin_cases i <;> assumption
    have hN4prod : (∏ i : Fin 4, N4 i) ≤ 2 * c₂ * x := by
      simp only [Fin.prod_univ_four, N4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have h1 : E_sc * M_sc * (D_sc * P_sc) ≤ E_sc * M_sc * (2 * P_k) :=
        mul_le_mul_of_nonneg_left hDPle (mul_nonneg (by linarith only [hE1]) (by linarith only [hM1]))
      linarith only [h1, hEMPkHi, show E_sc * M_sc * (2 * P_k) = 2 * (E_sc * M_sc * P_k) by ring]
    have hα4Bd : ∀ t ∈ dyadicBox N4, ‖α4 t‖ ≤ ((∏ i : Fin 4, t i).divisors.card : ℝ) ^ 4 := fun t ht => by
      dsimp only [α4]; split_ifs
      · have ht0 : 1 ≤ t 0 := by have := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp ht 0)).1; omega
        have ht1 : 1 ≤ t 1 := by have := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp ht 1)).1; omega
        have ht2 : 1 ≤ t 2 := by have := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp ht 2)).1; omega
        have ht3 : 1 ≤ t 3 := by have := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp ht 3)).1; omega
        have hpr0 : ∏ i : Fin 4, t i ≠ 0 := by rw [Fin.prod_univ_four]; positivity
        have hD0 : ((t 0).divisors.card : ℝ) ≤ ((∏ i : Fin 4, t i).divisors.card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card (Nat.divisors_subset_of_dvd hpr0 ⟨t 1 * t 2 * t 3, by rw [Fin.prod_univ_four]; ring⟩))
        have hD1 : ((t 1).divisors.card : ℝ) ≤ ((∏ i : Fin 4, t i).divisors.card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card (Nat.divisors_subset_of_dvd hpr0 ⟨t 0 * t 2 * t 3, by rw [Fin.prod_univ_four]; ring⟩))
        have h1 : ‖β (t 0)‖ ≤ ((∏ i : Fin 4, t i).divisors.card : ℝ) ^ (3 : ℕ) := by
          have := (hDivβ (t 0) ht0).trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hD0 (by norm_num))
          rwa [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
        have h2 : ‖γ (t 1)‖ ≤ ((∏ i : Fin 4, t i).divisors.card : ℝ) := by
          have := hDivγ (t 1) ht1; rw [Real.rpow_one] at this; exact this.trans hD1
        rw [norm_mul, norm_mul]
        calc ‖α_d (t 2)‖ * ‖β (t 0)‖ * ‖γ (t 1)‖
            ≤ (1 * ((∏ i : Fin 4, t i).divisors.card : ℝ) ^ 3) * ((∏ i : Fin 4, t i).divisors.card : ℝ) :=
              mul_le_mul (mul_le_mul (hα1 _) h1 (norm_nonneg _) zero_le_one) h2 (norm_nonneg _) (mul_nonneg zero_le_one (pow_nonneg (Nat.cast_nonneg _) 3))
          _ = ((∏ i : Fin 4, t i).divisors.card : ℝ) ^ 4 := by ring
      · rw [norm_zero]; exact pow_nonneg (Nat.cast_nonneg _) 4
    let e4 : ((ℕ × ℕ) × ℕ) × ℕ ≃ (Fin 4 → ℕ) :=
      { toFun := fun s => ![s.1.1.1, s.1.1.2, s.1.2, s.2], invFun := fun t => (((t 0, t 1), t 2), t 3),
        left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl, right_inv := fun t => by ext i; fin_cases i <;> rfl }
    have hSumEq : ∀ q : ℕ,
        (∑ e ∈ dyadicIoc E_sc, ∑ m ∈ dyadicIoc M_sc, ∑ d ∈ dyadicIoc D_sc, ∑ p ∈ dyadicIoc P_sc,
          if d * p ∈ Finset.Icc L_k U_k ∧ IsRoughGt (p : ℝ) d ∧
             p ∈ Finset.Icc 1 ⌊z1Param x ε⌋₊ ∧ p.Prime ∧ z0Param x < (p : ℝ)
          then α_d d * β e * γ m * apWeightC a q (d * e * p * m * 1) else 0) =
        ∑ t ∈ dyadicBox N4, if t 2 * t 3 ∈ Finset.Icc L_k U_k then α4 t * apWeightC a q (∏ i : Fin 4, t i) else 0 := fun q => by
      rw [← Finset.sum_product', ← Finset.sum_product', ← Finset.sum_product']
      refine Finset.sum_nbij e4.toFun ?_ (fun _ _ _ _ h => e4.injective h) ?_ ?_
      · intro s hs; obtain ⟨hemd, hp⟩ := Finset.mem_product.mp hs; obtain ⟨hem, hd⟩ := Finset.mem_product.mp hemd
        obtain ⟨he, hm⟩ := Finset.mem_product.mp hem
        exact Fintype.mem_piFinset.mpr fun i => by fin_cases i <;> assumption
      · intro t ht
        exact ⟨e4.symm t, Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
          ⟨Fintype.mem_piFinset.mp ht 0, Fintype.mem_piFinset.mp ht 1⟩, Fintype.mem_piFinset.mp ht 2⟩,
          Fintype.mem_piFinset.mp ht 3⟩, e4.apply_symm_apply t⟩
      · intro s _; simp only [e4, α4, Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          show s.1.2 * s.1.1.1 * s.2 * s.1.1.2 * 1 = s.1.1.1 * s.1.1.2 * s.1.2 * s.2 by ring]
        by_cases h1 : s.1.2 * s.2 ∈ Finset.Icc L_k U_k <;>
          by_cases h2 : IsRoughGt (s.2 : ℝ) s.1.2 ∧ s.2 ∈ Finset.Icc 1 ⌊z1Param x ε⌋₊ ∧ s.2.Prime ∧ z0Param x < (s.2 : ℝ) <;>
          simp [h1, h2]
    simp_rw [hSumEq]
    have hRes := hSep4 N4 α4 hN4_1 hN4prod hDPlog4 hα4Bd fun lo hi hLH => by
      have hEqBox : ∀ q : ℕ,
          (∑ t ∈ Fintype.piFinset (fun i => Finset.Icc (lo i) (hi i)), α4 t * apWeightC a q (∏ i : Fin 4, t i)) =
          ∑ e ∈ Finset.Icc (lo 0) (hi 0), ∑ m ∈ Finset.Icc (lo 1) (hi 1), ∑ d ∈ Finset.Icc (lo 2) (hi 2), ∑ p ∈ Finset.Icc (lo 3) (hi 3),
            if IsRoughGt (p : ℝ) d ∧ p ∈ Finset.Icc 1 ⌊z1Param x ε⌋₊ ∧ p.Prime ∧ z0Param x < (p : ℝ)
            then α_d d * β e * γ m * apWeightC a q (d * e * p * m * 1) else 0 := fun q => by
        symm
        rw [← Finset.sum_product', ← Finset.sum_product', ← Finset.sum_product']
        refine Finset.sum_nbij e4.toFun ?_ (fun _ _ _ _ h => e4.injective h) ?_ ?_
        · intro s hs; obtain ⟨hemd, hp⟩ := Finset.mem_product.mp hs; obtain ⟨hem, hd⟩ := Finset.mem_product.mp hemd
          obtain ⟨he, hm⟩ := Finset.mem_product.mp hem
          exact Fintype.mem_piFinset.mpr fun i => by fin_cases i <;> assumption
        · intro t ht
          exact ⟨e4.symm t, Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
            ⟨Fintype.mem_piFinset.mp ht 0, Fintype.mem_piFinset.mp ht 1⟩, Fintype.mem_piFinset.mp ht 2⟩,
            Fintype.mem_piFinset.mp ht 3⟩, e4.apply_symm_apply t⟩
        · intro s _
          dsimp only [e4, α4]
          simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          rw [show s.1.2 * s.1.1.1 * s.2 * s.1.1.2 * 1 = s.1.1.1 * s.1.1.2 * s.1.2 * s.2 by ring]
          by_cases h : IsRoughGt (s.2 : ℝ) s.1.2 ∧ s.2 ∈ Finset.Icc 1 ⌊z1Param x ε⌋₊ ∧ s.2.Prime ∧ z0Param x < (s.2 : ℝ) <;>
            simp [h]
      simp_rw [hEqBox]
      exact hEge1Box (lo 0) (hi 0) (lo 1) (hi 1) (lo 2) (hi 2) (lo 3) (hi 3)
        (hLH 0).1 (hLH 0).2 (hLH 1).1 (hLH 1).2 (hLH 2).1 (hLH 2).2 (hLH 3).1 (hLH 3).2
    exact hRes.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (add_le_add (le_max_right _ _) le_rfl) hxPos.le)
      (Real.rpow_nonneg hlogPos.le A_dyad))

set_option maxHeartbeats 3000000 in
lemma h5ThreePrimes_buchstab_Icc_expand {z₂ z₁ y : ℝ} {L U : ℕ} (hz : z₂ ≤ z₁) (hy : 1 ≤ y) (hL : 1 ≤ L) (w : ℕ → ℂ) :
    (∑ m ∈ (Finset.Icc L U).filter (IsRoughGt z₁), w m) =
      (∑ d ∈ Finset.Icc 1 ⌊y⌋₊, ∑ n ∈ (Finset.Icc 1 U).filter (IsRoughGt z₂),
          if d * n ∈ Finset.Icc L U then (buchstabAlpha z₂ z₁ d : ℂ) * w (d * n) else 0) -
      (∑ p ∈ (Finset.Icc 1 ⌊z₁⌋₊).filter (fun p : ℕ => p.Prime ∧ z₂ < (p : ℝ)),
          ∑ d ∈ Finset.Icc 1 ⌊y⌋₊, ∑ n ∈ Finset.Icc 1 U,
            if y < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L U
            then (buchstabAlpha z₂ z₁ d : ℂ) * w (d * p * n) else 0) := by
  have hPoint : ∀ m ∈ Finset.Icc L U,
      (if IsRoughGt z₁ m then w m else 0) =
      (∑ d ∈ m.divisors.filter (fun d : ℕ => (d : ℝ) ≤ y),
        (buchstabAlpha z₂ z₁ d : ℂ) * (if IsRoughGt z₂ (m / d) then w m else 0)) -
      (∑ p ∈ m.primeFactors.filter (fun p : ℕ => z₂ < (p : ℝ) ∧ (p : ℝ) ≤ z₁),
        ∑ d ∈ (m / p).divisors.filter (fun d : ℕ => (d : ℝ) ≤ y ∧ y < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d),
          (buchstabAlpha z₂ z₁ d : ℂ) * (if RoughWindows.IsRoughGe (p : ℝ) (m / (d * p)) then w m else 0)) := fun m hm => by
    have hm1 : 1 ≤ m := hL.trans (Finset.mem_Icc.mp hm).1
    have hR := congrArg (fun r : ℝ => (r : ℂ) * w m) (buchstab_truncation hz hy hm1)
    simp only [Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_mul, sub_mul, Finset.sum_mul] at hR
    have hLhs : ((if IsRoughGt z₁ m then (1 : ℝ) else 0 : ℝ) : ℂ) * w m = if IsRoughGt z₁ m then w m else 0 := by
      split_ifs <;> simp
    rw [hLhs] at hR; rw [hR]
    congr 1
    · refine Finset.sum_congr rfl fun d _ => ?_
      rw [mul_assoc]; congr 1; split_ifs <;> simp
    · refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun d _ => ?_
      rw [mul_assoc]; congr 1; split_ifs <;> simp
  rw [Finset.sum_filter, Finset.sum_congr rfl hPoint, Finset.sum_sub_distrib]
  congr 1
  ·
    have hL1 : (∑ m ∈ Finset.Icc L U, ∑ d ∈ m.divisors.filter (fun d : ℕ => (d : ℝ) ≤ y),
          (buchstabAlpha z₂ z₁ d : ℂ) * (if IsRoughGt z₂ (m / d) then w m else 0)) =
        ∑ m ∈ Finset.Icc L U, ∑ d ∈ Finset.Icc 1 ⌊y⌋₊,
          if d ∣ m ∧ IsRoughGt z₂ (m / d) then (buchstabAlpha z₂ z₁ d : ℂ) * w m else 0 := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm1 : 1 ≤ m := hL.trans (Finset.mem_Icc.mp hm).1
      have hSub : m.divisors.filter (fun d : ℕ => (d : ℝ) ≤ y) ⊆ Finset.Icc 1 ⌊y⌋₊ := fun d hd => by
        obtain ⟨hdDiv, hdy⟩ := Finset.mem_filter.mp hd
        have hd0 : d ≠ 0 := (Nat.mem_divisors.mp hdDiv).1 |> fun h => fun h0 => by rw [h0, zero_dvd_iff] at h; omega
        exact Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor hdy⟩
      rw [← Finset.sum_subset hSub]
      · refine Finset.sum_congr rfl fun d hd => ?_
        have hdvd : d ∣ m := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
        by_cases hR : IsRoughGt z₂ (m / d) <;> simp [hdvd, hR]
      · intro d hd hnot
        have hdLeY : (d : ℝ) ≤ y := (Nat.cast_le.mpr (Finset.mem_Icc.mp hd).2).trans (Nat.floor_le (by linarith only [hy]))
        have hndvd : ¬ d ∣ m := fun hdvd => hnot (Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, by omega⟩, hdLeY⟩)
        simp [hndvd]
    rw [hL1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    symm
    rw [← Finset.sum_filter (s := (Finset.Icc 1 U).filter (IsRoughGt z₂)), ← Finset.sum_filter (s := Finset.Icc L U)]
    refine Finset.sum_nbij (fun n => d * n) ?_ (fun n₁ _ n₂ _ heq => Nat.eq_of_mul_eq_mul_left (by omega) heq) ?_ ?_
    · intro n hn; obtain ⟨hnR, hdn⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_filter.mpr ⟨hdn, ⟨n, rfl⟩, by rw [Nat.mul_div_cancel_left n (by omega)]; exact (Finset.mem_filter.mp hnR).2⟩
    · intro m hm; obtain ⟨hmI, hdvd, hR⟩ := Finset.mem_filter.mp hm
      have hdm : d * (m / d) = m := Nat.mul_div_cancel' hdvd
      have hm1 : 1 ≤ m := hL.trans (Finset.mem_Icc.mp hmI).1
      have hmd1 : 1 ≤ m / d := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hdm; omega
      have hmdU : m / d ≤ U := (Nat.div_le_self m d).trans (Finset.mem_Icc.mp hmI).2
      exact ⟨m / d, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hmd1, hmdU⟩, hR⟩, hdm.symm ▸ hmI⟩, hdm⟩
    · intro _ _; rfl
  ·
    have hL2 : (∑ m ∈ Finset.Icc L U,
          ∑ p ∈ m.primeFactors.filter (fun p : ℕ => z₂ < (p : ℝ) ∧ (p : ℝ) ≤ z₁),
            ∑ d ∈ (m / p).divisors.filter (fun d : ℕ => (d : ℝ) ≤ y ∧ y < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d),
              (buchstabAlpha z₂ z₁ d : ℂ) * (if RoughWindows.IsRoughGe (p : ℝ) (m / (d * p)) then w m else 0)) =
        ∑ m ∈ Finset.Icc L U,
          ∑ p ∈ (Finset.Icc 1 ⌊z₁⌋₊).filter (fun p : ℕ => p.Prime ∧ z₂ < (p : ℝ)),
            ∑ d ∈ Finset.Icc 1 ⌊y⌋₊,
              if d * p ∣ m ∧ y < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) (m / (d * p))
              then (buchstabAlpha z₂ z₁ d : ℂ) * w m else 0 := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm1 : 1 ≤ m := hL.trans (Finset.mem_Icc.mp hm).1
      have hSubP : m.primeFactors.filter (fun p : ℕ => z₂ < (p : ℝ) ∧ (p : ℝ) ≤ z₁) ⊆
          (Finset.Icc 1 ⌊z₁⌋₊).filter (fun p : ℕ => p.Prime ∧ z₂ < (p : ℝ)) := fun p hp => by
        obtain ⟨hpf, hz2, hz1⟩ := Finset.mem_filter.mp hp
        have hpPr := Nat.prime_of_mem_primeFactors hpf
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpPr.one_le, Nat.le_floor hz1⟩, hpPr, hz2⟩
      rw [← Finset.sum_subset hSubP]
      · refine Finset.sum_congr rfl fun p hp => ?_
        obtain ⟨hpf, _, _⟩ := Finset.mem_filter.mp hp
        have hpPr := Nat.prime_of_mem_primeFactors hpf
        have hpDvd := Nat.dvd_of_mem_primeFactors hpf
        have hmp1 : 1 ≤ m / p := Nat.pos_of_ne_zero fun h0 => by have := Nat.mul_div_cancel' hpDvd; rw [h0, mul_zero] at this; omega
        have hSubD : (m / p).divisors.filter (fun d : ℕ => (d : ℝ) ≤ y ∧ y < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d) ⊆
            Finset.Icc 1 ⌊y⌋₊ := fun d hd => by
          obtain ⟨hdDiv, hdy, _, _⟩ := Finset.mem_filter.mp hd
          have hd0 : d ≠ 0 := (Nat.mem_divisors.mp hdDiv).1 |> fun h => fun h0 => by rw [h0, zero_dvd_iff] at h; omega
          exact Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor hdy⟩
        rw [← Finset.sum_subset hSubD]
        · refine Finset.sum_congr rfl fun d hd => ?_
          obtain ⟨hdDiv, _, hyLt, hR⟩ := Finset.mem_filter.mp hd
          have hdpDvd : d * p ∣ m := by
            obtain ⟨k, hk⟩ := (Nat.mem_divisors.mp hdDiv).1
            exact ⟨k, by have := Nat.mul_div_cancel' hpDvd; rw [hk] at this; linarith only [this, show p * (d * k) = d * p * k by ring]⟩
          by_cases hRn : RoughWindows.IsRoughGe (p : ℝ) (m / (d * p)) <;> simp [hdpDvd, hyLt, hR, hRn]
        · intro d hd hnot
          have hdLeY : (d : ℝ) ≤ y := (Nat.cast_le.mpr (Finset.mem_Icc.mp hd).2).trans (Nat.floor_le (by linarith only [hy]))
          split_ifs with hc
          · exfalso
            have hdDvdMp : d ∣ m / p := by
              obtain ⟨k, hk⟩ := hc.1
              refine ⟨k, Nat.eq_of_mul_eq_mul_left hpPr.pos ?_⟩
              rw [Nat.mul_div_cancel' hpDvd, hk]; ring
            exact hnot (Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdDvdMp, by omega⟩, hdLeY, hc.2.1, hc.2.2.1⟩)
          · rfl
      · intro p hp hnot; refine Finset.sum_eq_zero fun d _ => ?_
        obtain ⟨hpI, hpPr, hz2⟩ := Finset.mem_filter.mp hp
        have hpLeZ1 : (p : ℝ) ≤ z₁ := (Nat.cast_le.mpr (Finset.mem_Icc.mp hpI).2).trans (Nat.floor_le (by
          by_contra hlt; push Not at hlt; rw [Nat.floor_eq_zero.mpr (by linarith only [hlt])] at hpI
          have := (Finset.mem_Icc.mp hpI).1; have := (Finset.mem_Icc.mp hpI).2; omega))
        have hnp : ¬ p ∣ m := fun hdvd => hnot (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpPr, hdvd, by omega⟩, hz2, hpLeZ1⟩)
        have hndp : ¬ d * p ∣ m := fun h => hnp (dvd_trans (dvd_mul_left p d) h)
        simp [hndp]
    rw [hL2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hp1 : 1 ≤ p := (Finset.mem_filter.mp hp).2.1.one_le
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hdpPos : 0 < d * p := Nat.mul_pos hd1 hp1
    symm
    rw [← Finset.sum_filter (s := Finset.Icc 1 U), ← Finset.sum_filter (s := Finset.Icc L U)]
    refine Finset.sum_nbij (fun n => d * p * n) ?_ (fun n₁ _ n₂ _ heq => Nat.eq_of_mul_eq_mul_left hdpPos heq) ?_ ?_
    · intro n hn; obtain ⟨_, hyLt, hRd, hRn, hLU⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_filter.mpr ⟨hLU, ⟨n, rfl⟩, hyLt, hRd, by rw [Nat.mul_div_cancel_left n hdpPos]; exact hRn⟩
    · intro m hm; obtain ⟨hmI, hdpDvd, hyLt, hRd, hRn⟩ := Finset.mem_filter.mp hm
      have hdm : d * p * (m / (d * p)) = m := Nat.mul_div_cancel' hdpDvd
      have hm1 : 1 ≤ m := hL.trans (Finset.mem_Icc.mp hmI).1
      have hmd1 : 1 ≤ m / (d * p) := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hdm; omega
      have hmdU : m / (d * p) ≤ U := (Nat.div_le_self m (d * p)).trans (Finset.mem_Icc.mp hmI).2
      exact ⟨m / (d * p), Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hmd1, hmdU⟩, hyLt, hRd, hRn, hdm.symm ▸ hmI⟩, hdm⟩
    · intro _ _; rfl

end
end MaynardReduction.ThreePrimes
