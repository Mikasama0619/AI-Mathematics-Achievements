import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.DecLeaves
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.IntervalBoxes

/- Adapted from Decomposition by Meredith2328,
Goldbach 10ed3398bc0117481174ea2782e043bb1e15d31a, Apache-2.0.
The five remaining prime boxes use the unconditional Type II and
four-prime estimates. The small-modulus interval is estimated by the
sub-half mean-value theorem rather than a pointwise zero hypothesis.
Only the three-prime branch carries the two dispersion inputs and the
strict triple-divisor input. -/

namespace MaynardReduction.Deco
open Finset Filter Topology TripleBoxes TripleDispersion TypePrep RoughWindows
open Sieve TypeBox ThreePrimes
open scoped BigOperators Classical
noncomputable section

private lemma dec_pr2_typeII_S01_bounds {J : ℕ} {x ε : ℝ} {P : Fin J → ℝ} {n₀ : Fin J → ℕ}
    (hε : 0 < ε) (hP : h5Decomposition_DecCutoffProps x ε) (hJ2 : 2 ≤ J)
    (hPz1 : ∀ i : Fin J, z1Param x ε ≤ P i)
    (hCoord : ∀ i : Fin J, P i < (n₀ i : ℝ) ∧ (n₀ i : ℝ) ≤ 2 * P i)
    (hGtZ2 : x ^ ((3 : ℝ) / 7 + (2 : ℝ) / 5 * internalEps ε) < (n₀ ⟨0, by omega⟩ : ℝ) * (n₀ ⟨1, by omega⟩ : ℝ))
    (hLeZ3 : (n₀ ⟨0, by omega⟩ : ℝ) * (n₀ ⟨1, by omega⟩ : ℝ) ≤ x ^ ((4 : ℝ) / 7 - (2 : ℝ) / 5 * internalEps ε)) :
    let ε_lo : ℝ := 10 * internalEps ε
    let i0 : Fin J := ⟨0, by omega⟩
    let i1 : Fin J := ⟨1, by omega⟩
    (∀ i : Fin J, z1Param x ε_lo ≤ P i) ∧
    z2Param x ε_lo ≤ (∏ i ∈ ({i0, i1} : Finset (Fin J)), P i) ∧
    (∏ i ∈ ({i0, i1} : Finset (Fin J)), P i) ≤ z3Param x ε_lo := by
  intro ε_lo i0 i1
  obtain ⟨hε1Pos, _, _⟩ := internalEps_props hε
  have hx1 : 1 ≤ x := by linarith only [hP.hx20]
  have hne : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  have hProdPair : (∏ i ∈ ({i0, i1} : Finset (Fin J)), P i) = P i0 * P i1 := Finset.prod_pair hne
  refine ⟨fun i => (by
      dsimp [z1Param, ε_lo]; rw [h5Decomposition_internalEps_ten_mul hε]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε1Pos]) : z1Param x ε_lo ≤ z1Param x ε).trans (hPz1 i),
    ?_, ?_⟩
  · rw [hProdPair]
    have hP0pos : 0 ≤ P i0 := by linarith only [hP.hz1_ge1, hPz1 i0]
    have h4le : (n₀ i0 : ℝ) * (n₀ i1 : ℝ) ≤ 4 * (P i0 * P i1) := by
      have := mul_le_mul (hCoord i0).2 (hCoord i1).2 (Nat.cast_nonneg _) (by linarith only [hP0pos])
      linarith only [this, show (2 * P i0) * (2 * P i1) = 4 * (P i0 * P i1) by ring]
    linarith only [hP.hfour_z2lo_le_z2, hGtZ2, h4le]
  · rw [hProdPair]
    have hP1pos : 0 ≤ P i1 := by linarith only [hP.hz1_ge1, hPz1 i1]
    have h1 : P i0 * P i1 ≤ (n₀ i0 : ℝ) * (n₀ i1 : ℝ) :=
      mul_le_mul (hCoord i0).1.le (hCoord i1).1.le hP1pos (Nat.cast_nonneg _)
    have h2 : x ^ ((4 : ℝ) / 7 - (2 : ℝ) / 5 * internalEps ε) ≤ z3Param x ε_lo := by
      dsimp [z3Param, ε_lo]; rw [h5Decomposition_internalEps_ten_mul hε]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε1Pos])
    exact (h1.trans hLeZ3).trans h2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma dec_leaf_Case2_J3
    {a : ℤ} (ha : a ≠ 0) {ε A : ℝ} (hε : 0 < ε) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x Q₁ Q₂ : ℝ) (L U : ℕ), h5Decomposition_DecCutoffProps x ε →
        MaynardModuliRegion x ε Q₁ Q₂ →
        x ^ ((1 : ℝ) / 2 - internalEps ε / 20) ≤ Q₁ * Q₂ →
        ⌊x / 2⌋₊ ≤ L → U ≤ ⌊x⌋₊ →
        let z₂ : ℝ := x ^ ((3 : ℝ) / 7 + (2 : ℝ) / 5 * internalEps ε)
        let z₃ : ℝ := x ^ ((4 : ℝ) / 7 - (2 : ℝ) / 5 * internalEps ε)
        let Z₁ : ℕ := ⌊z1Param x ε⌋₊ + 1
        let Z₂ : ℕ := ⌊z₂⌋₊ + 1
        let P_mid := (Finset.Ico Z₁ Z₂).filter Nat.Prime
        let PR := (P_mid ×ˢ P_mid).filter (fun pr => pr.2 < pr.1 ∧ (pr.1 : ℝ) * (pr.2 : ℝ) ^ 2 ≤ x)
        let PR₂ := PR.filter (fun pr => z₂ < (pr.1 : ℝ) * (pr.2 : ℝ) ∧ (pr.1 : ℝ) * (pr.2 : ℝ) ≤ z₃)
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ pr ∈ PR₂, ∑ u ∈ (Finset.Icc pr.2 U).filter Nat.Prime,
                if pr.1 * pr.2 * u ∈ Finset.Icc L U then apWeightC a (q₁ * q₂) (pr.1 * pr.2 * u) else 0‖ ≤
          C * x / (Real.log x) ^ A := by
  let ε_lo : ℝ := 10 * internalEps ε
  obtain ⟨hε1Pos, _, hε1LeEps⟩ := internalEps_props hε
  have hεLoPos : 0 < ε_lo := by dsimp [ε_lo]; positivity
  have hεLoLe : ε_lo ≤ ε := by dsimp [ε_lo]; linarith only [hε1Pos, hε1LeEps]
  obtain ⟨C_box, hCboxPos, hT2⟩ := typeII_prime_box_of_engines ha 3 500
    (ε := ε_lo) (A := A + ((3 : ℕ) : ℝ)) (c₁ := (1 : ℝ) / 256) (c₂ := 1) hεLoPos (by positivity) (by norm_num) (by norm_num)
  refine ⟨(4 : ℝ) ^ 3 * C_box, by positivity, fun x Q₁ Q₂ L U hP hReg hQlo hL hU => ?_⟩
  intro z₂ z₃ Z₁ Z₂ P_mid PR PR₂
  have hx16 : 16 ≤ x := by linarith only [hP.hx20]
  have hxPos : 0 < x := by linarith only [hP.hx20]
  have hLpos : 0 < L := by have : 1 ≤ ⌊x / 2⌋₊ := Nat.le_floor (by linarith only [hP.hx20]); omega
  have hz2Pos : 0 < z₂ := by linarith only [hP.hz2_ge1]
  have hRegLo : MaynardModuliRegion x ε_lo Q₁ Q₂ := h5Decomposition_maynardModuliRegion_mono_eps (by linarith only [hx16]) hεLoLe hReg
  have hQloLo : x ^ ((1 : ℝ) / 2 - internalEps ε_lo / 2) ≤ Q₁ * Q₂ := by
    dsimp [ε_lo]; rw [h5Decomposition_internalEps_ten_mul hε, div_div]; norm_num; exact hQlo
  let z : Fin 3 → ℝ := fun _ => z1Param x ε
  let constraints : List (MonomialConstraint 3) :=
    [h5Decomposition_dcVarLt (0 : Fin 3) (Z₂ : ℝ), h5Decomposition_dcLt (by decide : (1 : Fin 3) ≠ 0),
     h5Decomposition_dcPR2Le (by decide : (0 : Fin 3) ≠ 1) x, h5Decomposition_dcProd2Gt (by decide : (0 : Fin 3) ≠ 1) z₂,
     h5Decomposition_dcProd2Le (by decide : (0 : Fin 3) ≠ 1) z₃, h5Decomposition_dcLe (by decide : (1 : Fin 3) ≠ 2),
     h5Decomposition_dcProdAllGe (by decide : 0 < 3) L, h5Decomposition_dcProdAllLe (by decide : 0 < 3) U]
  have hWsum : (constraints.map MonomialConstraint.sepWidth).sum ≤ 500 := by
    simp only [constraints, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have h1 := h5Decomposition_dcVarLt_sepWidth (0 : Fin 3) (Z₂ : ℝ)
    have h2 := h5Decomposition_dcLt_sepWidth (by decide : (1 : Fin 3) ≠ 0)
    have h3 := h5Decomposition_dcPR2Le_sepWidth (by decide : (0 : Fin 3) ≠ 1) x
    have h4 := h5Decomposition_dcProd2Gt_sepWidth (by decide : (0 : Fin 3) ≠ 1) z₂
    have h5 := h5Decomposition_dcProd2Le_sepWidth (by decide : (0 : Fin 3) ≠ 1) z₃
    have h6 := h5Decomposition_dcLe_sepWidth (by decide : (1 : Fin 3) ≠ 2)
    have h7 := h5Decomposition_dcProdAllGe_sepWidth (by decide : 0 < 3) L
    have h8 := h5Decomposition_dcProdAllLe_sepWidth (by decide : 0 < 3) U
    omega
  have hRewrite : ∀ q : ℕ,
      (∑ pr ∈ PR₂, ∑ u ∈ (Finset.Icc pr.2 U).filter Nat.Prime,
          if pr.1 * pr.2 * u ∈ Finset.Icc L U then apWeightC a q (pr.1 * pr.2 * u) else 0) =
      ∑ n ∈ (Fintype.piFinset fun i : Fin 3 => (Finset.Icc (⌊z i⌋₊ + 1) ⌊x⌋₊).filter Nat.Prime).filter
          (fun n => ∀ c ∈ constraints, c.holds n),
        apWeightC a q (∏ i : Fin 3, n i) := fun q => by
    have hFlat : (∑ pr ∈ PR₂, ∑ u ∈ (Finset.Icc pr.2 U).filter Nat.Prime,
            if pr.1 * pr.2 * u ∈ Finset.Icc L U then apWeightC a q (pr.1 * pr.2 * u) else 0) =
        ∑ t ∈ (PR₂ ×ˢ (Finset.Icc Z₁ ⌊x⌋₊).filter Nat.Prime).filter
          (fun t => t.1.2 ≤ t.2 ∧ t.1.1 * t.1.2 * t.2 ∈ Finset.Icc L U), apWeightC a q (t.1.1 * t.1.2 * t.2) := by
      symm; rw [Finset.sum_filter, Finset.sum_product]; symm
      refine Finset.sum_congr rfl fun pr hpr => ?_
      have hMidP := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hpr).1).1
      have hrZ1 : Z₁ ≤ pr.2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hMidP.2).1).1
      have hpr1 : 1 ≤ pr.1 * pr.2 := Nat.mul_pos (Finset.mem_filter.mp hMidP.1).2.pos (Finset.mem_filter.mp hMidP.2).2.pos
      rw [← Finset.sum_filter, ← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ => rfl
      ext u; simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨⟨hru, huU⟩, huPr⟩, hLU⟩; exact ⟨⟨⟨hrZ1.trans hru, huU.trans hU⟩, huPr⟩, hru, hLU⟩
      · rintro ⟨⟨_, huPr⟩, hru, hL1, hU1⟩; exact ⟨⟨⟨hru, (Nat.le_mul_of_pos_left u hpr1).trans hU1⟩, huPr⟩, hL1, hU1⟩
    rw [hFlat]
    refine Finset.sum_nbij (fun t => ![t.1.1, t.1.2, t.2]) ?_ ?_ ?_ ?_
    · intro t ht
      obtain ⟨htP, hru, hLU⟩ := Finset.mem_filter.mp ht
      obtain ⟨htPR2, htU⟩ := Finset.mem_product.mp htP
      obtain ⟨htPR, hGtZ2, hLeZ3⟩ := Finset.mem_filter.mp htPR2
      obtain ⟨hMidP, hrLtP, hPR2⟩ := Finset.mem_filter.mp htPR
      obtain ⟨hpM, hrM⟩ := Finset.mem_product.mp hMidP
      obtain ⟨hpIco, hpPr⟩ := Finset.mem_filter.mp hpM
      obtain ⟨hrIco, hrPr⟩ := Finset.mem_filter.mp hrM
      obtain ⟨huIcc, huPr⟩ := Finset.mem_filter.mp htU
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => by
          fin_cases i
          · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hpIco).1, (Finset.mem_Ico.mp hpIco).2.le.trans hP.hZ2_le_x⟩, hpPr⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hrIco).1, (Finset.mem_Ico.mp hrIco).2.le.trans hP.hZ2_le_x⟩, hrPr⟩
          · exact Finset.mem_filter.mpr ⟨huIcc, huPr⟩, ?_⟩
      intro c hc; simp only [constraints, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [h5Decomposition_dcVarLt_holds]; exact_mod_cast (Finset.mem_Ico.mp hpIco).2
      · rw [h5Decomposition_dcLt_holds (by decide : (1 : Fin 3) ≠ 0) hpPr.pos]; exact hrLtP
      · rw [h5Decomposition_dcPR2Le_holds (by decide : (0 : Fin 3) ≠ 1) x]; exact hPR2
      · rw [h5Decomposition_dcProd2Gt_holds (by decide : (0 : Fin 3) ≠ 1) hz2Pos hpPr.pos hrPr.pos]; exact hGtZ2
      · rw [h5Decomposition_dcProd2Le_holds (by decide : (0 : Fin 3) ≠ 1) z₃]; exact hLeZ3
      · rw [h5Decomposition_dcLe_holds (by decide : (1 : Fin 3) ≠ 2) huPr.pos]; exact hru
      · rw [h5Decomposition_dcProdAllGe_holds (by decide : 0 < 3) hLpos (fun i => by fin_cases i; exact hpPr.pos; exact hrPr.pos; exact huPr.pos), Fin.prod_univ_three]
        exact (Finset.mem_Icc.mp hLU).1
      · rw [h5Decomposition_dcProdAllLe_holds (by decide : 0 < 3) U, Fin.prod_univ_three]; exact (Finset.mem_Icc.mp hLU).2
    · intro t₁ _ t₂ _ heq; exact Prod.ext (Prod.ext (congrFun heq 0) (congrFun heq 1)) (congrFun heq 2)
    · intro n hn
      obtain ⟨hnPi, hnC⟩ := Finset.mem_filter.mp hn
      have h0 := Finset.mem_filter.mp (Fintype.mem_piFinset.mp hnPi 0)
      have h1 := Finset.mem_filter.mp (Fintype.mem_piFinset.mp hnPi 1)
      have h2 := Finset.mem_filter.mp (Fintype.mem_piFinset.mp hnPi 2)
      have h0LtZ2 : n 0 < Z₂ := by exact_mod_cast (h5Decomposition_dcVarLt_holds (0 : Fin 3) (Z₂ : ℝ) n).mp (hnC _ (by simp only [constraints, List.mem_cons, true_or]))
      have h10 : n 1 < n 0 := (h5Decomposition_dcLt_holds (by decide : (1 : Fin 3) ≠ 0) h0.2.pos).mp (hnC _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
      have hPR2 : (n 0 : ℝ) * (n 1 : ℝ) ^ 2 ≤ x := (h5Decomposition_dcPR2Le_holds (by decide : (0 : Fin 3) ≠ 1) x n).mp (hnC _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
      have hGtZ2 : z₂ < (n 0 : ℝ) * (n 1 : ℝ) := (h5Decomposition_dcProd2Gt_holds (by decide : (0 : Fin 3) ≠ 1) hz2Pos h0.2.pos h1.2.pos).mp (hnC _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
      have hLeZ3 : (n 0 : ℝ) * (n 1 : ℝ) ≤ z₃ := (h5Decomposition_dcProd2Le_holds (by decide : (0 : Fin 3) ≠ 1) z₃ n).mp (hnC _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
      have h12 : n 1 ≤ n 2 := (h5Decomposition_dcLe_holds (by decide : (1 : Fin 3) ≠ 2) h2.2.pos).mp (hnC _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
      have hGeL : L ≤ n 0 * n 1 * n 2 := by
        have := (h5Decomposition_dcProdAllGe_holds (by decide : 0 < 3) hLpos (fun i => by fin_cases i; exact h0.2.pos; exact h1.2.pos; exact h2.2.pos)).mp
          (hnC _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
        rwa [Fin.prod_univ_three] at this
      have hLeU : n 0 * n 1 * n 2 ≤ U := by
        have := (h5Decomposition_dcProdAllLe_holds (by decide : 0 < 3) U n).mp (hnC _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
        rwa [Fin.prod_univ_three] at this
      refine ⟨((n 0, n 1), n 2), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp h0.1).1, h0LtZ2⟩, h0.2⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp h1.1).1, h10.trans h0LtZ2⟩, h1.2⟩⟩, h10, hPR2⟩, hGtZ2, hLeZ3⟩,
         Finset.mem_filter.mpr ⟨h2.1, h2.2⟩⟩, h12, Finset.mem_Icc.mpr ⟨hGeL, hLeU⟩⟩, ?_⟩
      ext i; fin_cases i <;> rfl
    · intro t _; simp [Fin.prod_univ_three]
  simp_rw [hRewrite]
  refine h5Decomposition_dec_prime_tuple_dyadic_le hx16 hCboxPos.le (fun _ => hP.hz1_ge1) ?_ ?_
  · intro k P ⟨n₀, hn0Box, hn0Pr, _, hn0C⟩
    have hPz1 : ∀ i : Fin 3, z1Param x ε ≤ P i := fun i => le_mul_of_one_le_left (by linarith only [hP.hz1_ge1]) (one_le_pow₀ (by norm_num))
    have hP1 : ∀ i : Fin 3, 1 ≤ P i := fun i => hP.hz1_ge1.trans (hPz1 i)
    have hProdL : L ≤ ∏ i : Fin 3, n₀ i :=
      (h5Decomposition_dcProdAllGe_holds (by decide : 0 < 3) hLpos (fun i => (hn0Pr i).pos)).mp (hn0C _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
    have hProdU : (∏ i : Fin 3, n₀ i) ≤ U :=
      (h5Decomposition_dcProdAllLe_holds (by decide : 0 < 3) U n₀).mp (hn0C _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
    obtain ⟨hCoord, hProdLo', hProdHi'⟩ := h5Decomposition_dec_prime_box_prod_bounds hP.hx20 hL hU hP1 hn0Box hProdL hProdU
    have hProdLo : ((1 : ℝ) / 256) * x ≤ ∏ i : Fin 3, P i :=
      (mul_le_mul_of_nonneg_right (by norm_num : ((1 : ℝ) / 256) ≤ 1 / (4 * (2 : ℝ) ^ 3)) hxPos.le).trans hProdLo'
    have hGtZ2 : z₂ < (n₀ 0 : ℝ) * (n₀ 1 : ℝ) := (h5Decomposition_dcProd2Gt_holds (by decide : (0 : Fin 3) ≠ 1) hz2Pos (hn0Pr 0).pos (hn0Pr 1).pos).mp (hn0C _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
    have hLeZ3 : (n₀ 0 : ℝ) * (n₀ 1 : ℝ) ≤ z₃ := (h5Decomposition_dcProd2Le_holds (by decide : (0 : Fin 3) ≠ 1) z₃ n₀).mp (hn0C _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
    obtain ⟨hPz1Lo, hSlo, hShi⟩ := dec_pr2_typeII_S01_bounds hε hP (by omega) hPz1 hCoord hGtZ2 hLeZ3
    exact hT2 x Q₁ Q₂ P constraints {0, 1} hx16 hRegLo hQloLo hPz1Lo hProdLo (by simpa only [one_mul] using hProdHi') hSlo hShi hWsum
  · intro n hnPr hnC i
    have hProdU : (∏ j : Fin 3, n j) ≤ U :=
      (h5Decomposition_dcProdAllLe_holds (by decide : 0 < 3) U n).mp (hnC _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
    have hDvd : n i ∣ ∏ j : Fin 3, n j := Finset.dvd_prod_of_mem n (Finset.mem_univ i)
    exact (Nat.le_of_dvd (Finset.prod_pos fun j _ => (hnPr j).pos) hDvd).trans (hProdU.trans hU)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma dec_leaf_Case2_J4
    {a : ℤ} (ha : a ≠ 0) {ε A : ℝ} (hε : 0 < ε) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x Q₁ Q₂ : ℝ) (L U : ℕ), h5Decomposition_DecCutoffProps x ε →
        MaynardModuliRegion x ε Q₁ Q₂ →
        x ^ ((1 : ℝ) / 2 - internalEps ε / 20) ≤ Q₁ * Q₂ →
        ⌊x / 2⌋₊ ≤ L → U ≤ ⌊x⌋₊ →
        let z₂ : ℝ := x ^ ((3 : ℝ) / 7 + (2 : ℝ) / 5 * internalEps ε)
        let z₃ : ℝ := x ^ ((4 : ℝ) / 7 - (2 : ℝ) / 5 * internalEps ε)
        let Z₁ : ℕ := ⌊z1Param x ε⌋₊ + 1
        let Z₂ : ℕ := ⌊z₂⌋₊ + 1
        let P_mid := (Finset.Ico Z₁ Z₂).filter Nat.Prime
        let PR := (P_mid ×ˢ P_mid).filter (fun pr => pr.2 < pr.1 ∧ (pr.1 : ℝ) * (pr.2 : ℝ) ^ 2 ≤ x)
        let PR₂ := PR.filter (fun pr => z₂ < (pr.1 : ℝ) * (pr.2 : ℝ) ∧ (pr.1 : ℝ) * (pr.2 : ℝ) ≤ z₃)
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ pr ∈ PR₂, ∑ u ∈ (Finset.Icc pr.2 U).filter Nat.Prime, ∑ v ∈ (Finset.Icc u U).filter Nat.Prime,
                if pr.1 * pr.2 * (u * v) ∈ Finset.Icc L U then apWeightC a (q₁ * q₂) (pr.1 * pr.2 * (u * v)) else 0‖ ≤
          C * x / (Real.log x) ^ A := by
  let ε_lo : ℝ := 10 * internalEps ε
  obtain ⟨hε1Pos, _, hε1LeEps⟩ := internalEps_props hε
  have hεLoPos : 0 < ε_lo := by dsimp [ε_lo]; positivity
  have hεLoLe : ε_lo ≤ ε := by dsimp [ε_lo]; linarith only [hε1Pos, hε1LeEps]
  obtain ⟨C_box, hCboxPos, hT2⟩ := typeII_prime_box_of_engines ha 4 500
    (ε := ε_lo) (A := A + ((4 : ℕ) : ℝ)) (c₁ := (1 : ℝ) / 256) (c₂ := 1) hεLoPos (by positivity) (by norm_num) (by norm_num)
  refine ⟨(4 : ℝ) ^ 4 * C_box, by positivity, fun x Q₁ Q₂ L U hP hReg hQlo hL hU => ?_⟩
  intro z₂ z₃ Z₁ Z₂ P_mid PR PR₂
  have hx16 : 16 ≤ x := by linarith only [hP.hx20]
  have hxPos : 0 < x := by linarith only [hP.hx20]
  have hLpos : 0 < L := by have : 1 ≤ ⌊x / 2⌋₊ := Nat.le_floor (by linarith only [hP.hx20]); omega
  have hz2Pos : 0 < z₂ := by linarith only [hP.hz2_ge1]
  have hRegLo : MaynardModuliRegion x ε_lo Q₁ Q₂ := h5Decomposition_maynardModuliRegion_mono_eps (by linarith only [hx16]) hεLoLe hReg
  have hQloLo : x ^ ((1 : ℝ) / 2 - internalEps ε_lo / 2) ≤ Q₁ * Q₂ := by
    dsimp [ε_lo]; rw [h5Decomposition_internalEps_ten_mul hε, div_div]; norm_num; exact hQlo
  let z : Fin 4 → ℝ := fun _ => z1Param x ε
  let constraints : List (MonomialConstraint 4) :=
    [h5Decomposition_dcVarLt (0 : Fin 4) (Z₂ : ℝ), h5Decomposition_dcLt (by decide : (1 : Fin 4) ≠ 0),
     h5Decomposition_dcPR2Le (by decide : (0 : Fin 4) ≠ 1) x, h5Decomposition_dcProd2Gt (by decide : (0 : Fin 4) ≠ 1) z₂,
     h5Decomposition_dcProd2Le (by decide : (0 : Fin 4) ≠ 1) z₃, h5Decomposition_dcLe (by decide : (1 : Fin 4) ≠ 2),
     h5Decomposition_dcLe (by decide : (2 : Fin 4) ≠ 3), h5Decomposition_dcProdAllGe (by decide : 0 < 4) L, h5Decomposition_dcProdAllLe (by decide : 0 < 4) U]
  have hWsum : (constraints.map MonomialConstraint.sepWidth).sum ≤ 500 := by
    simp only [constraints, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have h1 := h5Decomposition_dcVarLt_sepWidth (0 : Fin 4) (Z₂ : ℝ)
    have h2 := h5Decomposition_dcLt_sepWidth (by decide : (1 : Fin 4) ≠ 0)
    have h3 := h5Decomposition_dcPR2Le_sepWidth (by decide : (0 : Fin 4) ≠ 1) x
    have h4 := h5Decomposition_dcProd2Gt_sepWidth (by decide : (0 : Fin 4) ≠ 1) z₂
    have h5 := h5Decomposition_dcProd2Le_sepWidth (by decide : (0 : Fin 4) ≠ 1) z₃
    have h6 := h5Decomposition_dcLe_sepWidth (by decide : (1 : Fin 4) ≠ 2)
    have h7 := h5Decomposition_dcLe_sepWidth (by decide : (2 : Fin 4) ≠ 3)
    have h8 := h5Decomposition_dcProdAllGe_sepWidth (by decide : 0 < 4) L
    have h9 := h5Decomposition_dcProdAllLe_sepWidth (by decide : 0 < 4) U
    omega
  have hRewrite : ∀ q : ℕ,
      (∑ pr ∈ PR₂, ∑ u ∈ (Finset.Icc pr.2 U).filter Nat.Prime, ∑ v ∈ (Finset.Icc u U).filter Nat.Prime,
          if pr.1 * pr.2 * (u * v) ∈ Finset.Icc L U then apWeightC a q (pr.1 * pr.2 * (u * v)) else 0) =
      ∑ n ∈ (Fintype.piFinset fun i : Fin 4 => (Finset.Icc (⌊z i⌋₊ + 1) ⌊x⌋₊).filter Nat.Prime).filter
          (fun n => ∀ c ∈ constraints, c.holds n),
        apWeightC a q (∏ i : Fin 4, n i) := fun q => by
    have hFlat : (∑ pr ∈ PR₂, ∑ u ∈ (Finset.Icc pr.2 U).filter Nat.Prime, ∑ v ∈ (Finset.Icc u U).filter Nat.Prime,
            if pr.1 * pr.2 * (u * v) ∈ Finset.Icc L U then apWeightC a q (pr.1 * pr.2 * (u * v)) else 0) =
        ∑ t ∈ ((PR₂ ×ˢ (Finset.Icc Z₁ ⌊x⌋₊).filter Nat.Prime) ×ˢ (Finset.Icc Z₁ ⌊x⌋₊).filter Nat.Prime).filter
          (fun t => t.1.1.2 ≤ t.1.2 ∧ t.1.2 ≤ t.2 ∧ t.1.1.1 * t.1.1.2 * t.1.2 * t.2 ∈ Finset.Icc L U),
          apWeightC a q (t.1.1.1 * t.1.1.2 * t.1.2 * t.2) := by
      symm; rw [Finset.sum_filter, Finset.sum_product, Finset.sum_product]; symm
      refine Finset.sum_congr rfl fun pr hpr => ?_
      have hMidP := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hpr).1).1
      have hrZ1 : Z₁ ≤ pr.2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hMidP.2).1).1
      have hpr1 : 1 ≤ pr.1 * pr.2 := Nat.mul_pos (Finset.mem_filter.mp hMidP.1).2.pos (Finset.mem_filter.mp hMidP.2).2.pos
      have hSub : (Finset.Icc pr.2 U).filter Nat.Prime ⊆ (Finset.Icc Z₁ ⌊x⌋₊).filter Nat.Prime := fun u hu => by
        obtain ⟨huIcc, huPr⟩ := Finset.mem_filter.mp hu
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hrZ1.trans (Finset.mem_Icc.mp huIcc).1, (Finset.mem_Icc.mp huIcc).2.trans hU⟩, huPr⟩
      rw [← Finset.sum_subset hSub]
      · refine Finset.sum_congr rfl fun u hu => ?_
        obtain ⟨huIcc, huPr⟩ := Finset.mem_filter.mp hu
        have hru : pr.2 ≤ u := (Finset.mem_Icc.mp huIcc).1
        have huZ1 : Z₁ ≤ u := hrZ1.trans hru
        have hSubV : (Finset.Icc u U).filter Nat.Prime ⊆ (Finset.Icc Z₁ ⌊x⌋₊).filter Nat.Prime := fun v hv => by
          obtain ⟨hvIcc, hvPr⟩ := Finset.mem_filter.mp hv
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨huZ1.trans (Finset.mem_Icc.mp hvIcc).1, (Finset.mem_Icc.mp hvIcc).2.trans hU⟩, hvPr⟩
        rw [← Finset.sum_subset hSubV]
        · refine Finset.sum_congr rfl fun v hv => ?_
          have huv : u ≤ v := (Finset.mem_Icc.mp (Finset.mem_filter.mp hv).1).1
          rw [show pr.1 * pr.2 * (u * v) = pr.1 * pr.2 * u * v by ring]
          simp only [hru, huv, true_and]
        · intro v hv hnot; have hvPr := (Finset.mem_filter.mp hv).2
          by_cases hc : pr.2 ≤ u ∧ u ≤ v ∧ pr.1 * pr.2 * u * v ∈ Finset.Icc L U
          · exfalso; apply hnot
            have hvU : v ≤ U := (Nat.le_mul_of_pos_left v (Nat.mul_pos hpr1 huPr.pos)).trans (Finset.mem_Icc.mp hc.2.2).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hc.2.1, hvU⟩, hvPr⟩
          · simp only [hc, ↓reduceIte]
      · intro u hu hnot; have huPr := (Finset.mem_filter.mp hu).2
        refine Finset.sum_eq_zero fun v hv => ?_
        have hvPr := (Finset.mem_filter.mp hv).2
        by_cases hc : pr.2 ≤ u ∧ u ≤ v ∧ pr.1 * pr.2 * u * v ∈ Finset.Icc L U
        · exfalso; apply hnot
          have huU : u ≤ U := (Nat.le_mul_of_pos_right u hvPr.pos).trans ((Nat.le_mul_of_pos_left (u * v) hpr1).trans (by
            rw [← mul_assoc]; exact (Finset.mem_Icc.mp hc.2.2).2))
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hc.1, huU⟩, huPr⟩
        · simp only [hc, ↓reduceIte]
    rw [hFlat]
    refine Finset.sum_nbij (fun t => ![t.1.1.1, t.1.1.2, t.1.2, t.2]) ?_ ?_ ?_ ?_
    · intro t ht
      obtain ⟨htP, hru, huv, hLU⟩ := Finset.mem_filter.mp ht
      obtain ⟨ht1, htV⟩ := Finset.mem_product.mp htP
      obtain ⟨htPR2, htU⟩ := Finset.mem_product.mp ht1
      obtain ⟨htPR, hGtZ2, hLeZ3⟩ := Finset.mem_filter.mp htPR2
      obtain ⟨hMidP, hrLtP, hPR2⟩ := Finset.mem_filter.mp htPR
      obtain ⟨hpM, hrM⟩ := Finset.mem_product.mp hMidP
      obtain ⟨hpIco, hpPr⟩ := Finset.mem_filter.mp hpM
      obtain ⟨hrIco, hrPr⟩ := Finset.mem_filter.mp hrM
      obtain ⟨huIcc, huPr⟩ := Finset.mem_filter.mp htU
      obtain ⟨hvIcc, hvPr⟩ := Finset.mem_filter.mp htV
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => by
          fin_cases i
          · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hpIco).1, (Finset.mem_Ico.mp hpIco).2.le.trans hP.hZ2_le_x⟩, hpPr⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hrIco).1, (Finset.mem_Ico.mp hrIco).2.le.trans hP.hZ2_le_x⟩, hrPr⟩
          · exact Finset.mem_filter.mpr ⟨huIcc, huPr⟩
          · exact Finset.mem_filter.mpr ⟨hvIcc, hvPr⟩, ?_⟩
      intro c hc; simp only [constraints, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [h5Decomposition_dcVarLt_holds]; exact_mod_cast (Finset.mem_Ico.mp hpIco).2
      · rw [h5Decomposition_dcLt_holds (by decide : (1 : Fin 4) ≠ 0) hpPr.pos]; exact hrLtP
      · rw [h5Decomposition_dcPR2Le_holds (by decide : (0 : Fin 4) ≠ 1) x]; exact hPR2
      · rw [h5Decomposition_dcProd2Gt_holds (by decide : (0 : Fin 4) ≠ 1) hz2Pos hpPr.pos hrPr.pos]; exact hGtZ2
      · rw [h5Decomposition_dcProd2Le_holds (by decide : (0 : Fin 4) ≠ 1) z₃]; exact hLeZ3
      · rw [h5Decomposition_dcLe_holds (by decide : (1 : Fin 4) ≠ 2) huPr.pos]; exact hru
      · rw [h5Decomposition_dcLe_holds (by decide : (2 : Fin 4) ≠ 3) hvPr.pos]; exact huv
      · rw [h5Decomposition_dcProdAllGe_holds (by decide : 0 < 4) hLpos (fun i => by fin_cases i; exact hpPr.pos; exact hrPr.pos; exact huPr.pos; exact hvPr.pos), Fin.prod_univ_four]
        exact (Finset.mem_Icc.mp hLU).1
      · rw [h5Decomposition_dcProdAllLe_holds (by decide : 0 < 4) U, Fin.prod_univ_four]; exact (Finset.mem_Icc.mp hLU).2
    · intro t₁ _ t₂ _ heq; exact Prod.ext (Prod.ext (Prod.ext (congrFun heq 0) (congrFun heq 1)) (congrFun heq 2)) (congrFun heq 3)
    · intro n hn
      obtain ⟨hnPi, hnC⟩ := Finset.mem_filter.mp hn
      have h0 := Finset.mem_filter.mp (Fintype.mem_piFinset.mp hnPi 0)
      have h1 := Finset.mem_filter.mp (Fintype.mem_piFinset.mp hnPi 1)
      have h2 := Finset.mem_filter.mp (Fintype.mem_piFinset.mp hnPi 2)
      have h3 := Finset.mem_filter.mp (Fintype.mem_piFinset.mp hnPi 3)
      have h0LtZ2 : n 0 < Z₂ := by exact_mod_cast (h5Decomposition_dcVarLt_holds (0 : Fin 4) (Z₂ : ℝ) n).mp (hnC _ (by simp only [constraints, List.mem_cons, true_or]))
      have h10 : n 1 < n 0 := (h5Decomposition_dcLt_holds (by decide : (1 : Fin 4) ≠ 0) h0.2.pos).mp (hnC _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
      have hPR2 : (n 0 : ℝ) * (n 1 : ℝ) ^ 2 ≤ x := (h5Decomposition_dcPR2Le_holds (by decide : (0 : Fin 4) ≠ 1) x n).mp (hnC _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
      have hGtZ2 : z₂ < (n 0 : ℝ) * (n 1 : ℝ) := (h5Decomposition_dcProd2Gt_holds (by decide : (0 : Fin 4) ≠ 1) hz2Pos h0.2.pos h1.2.pos).mp (hnC _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
      have hLeZ3 : (n 0 : ℝ) * (n 1 : ℝ) ≤ z₃ := (h5Decomposition_dcProd2Le_holds (by decide : (0 : Fin 4) ≠ 1) z₃ n).mp (hnC _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
      have h12 : n 1 ≤ n 2 := (h5Decomposition_dcLe_holds (by decide : (1 : Fin 4) ≠ 2) h2.2.pos).mp (hnC _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
      have h23 : n 2 ≤ n 3 := (h5Decomposition_dcLe_holds (by decide : (2 : Fin 4) ≠ 3) h3.2.pos).mp (hnC _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
      have hGeL : L ≤ n 0 * n 1 * n 2 * n 3 := by
        have := (h5Decomposition_dcProdAllGe_holds (by decide : 0 < 4) hLpos (fun i => by fin_cases i; exact h0.2.pos; exact h1.2.pos; exact h2.2.pos; exact h3.2.pos)).mp
          (hnC _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
        rwa [Fin.prod_univ_four] at this
      have hLeU : n 0 * n 1 * n 2 * n 3 ≤ U := by
        have := (h5Decomposition_dcProdAllLe_holds (by decide : 0 < 4) U n).mp (hnC _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
        rwa [Fin.prod_univ_four] at this
      refine ⟨(((n 0, n 1), n 2), n 3), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp h0.1).1, h0LtZ2⟩, h0.2⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp h1.1).1, h10.trans h0LtZ2⟩, h1.2⟩⟩, h10, hPR2⟩, hGtZ2, hLeZ3⟩,
         Finset.mem_filter.mpr ⟨h2.1, h2.2⟩⟩, Finset.mem_filter.mpr ⟨h3.1, h3.2⟩⟩, h12, h23, Finset.mem_Icc.mpr ⟨hGeL, hLeU⟩⟩, ?_⟩
      ext i; fin_cases i <;> rfl
    · intro t _; simp [Fin.prod_univ_four]
  simp_rw [hRewrite]
  refine h5Decomposition_dec_prime_tuple_dyadic_le hx16 hCboxPos.le (fun _ => hP.hz1_ge1) ?_ ?_
  · intro k P ⟨n₀, hn0Box, hn0Pr, _, hn0C⟩
    have hPz1 : ∀ i : Fin 4, z1Param x ε ≤ P i := fun i => le_mul_of_one_le_left (by linarith only [hP.hz1_ge1]) (one_le_pow₀ (by norm_num))
    have hP1 : ∀ i : Fin 4, 1 ≤ P i := fun i => hP.hz1_ge1.trans (hPz1 i)
    have hProdL : L ≤ ∏ i : Fin 4, n₀ i :=
      (h5Decomposition_dcProdAllGe_holds (by decide : 0 < 4) hLpos (fun i => (hn0Pr i).pos)).mp (hn0C _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
    have hProdU : (∏ i : Fin 4, n₀ i) ≤ U :=
      (h5Decomposition_dcProdAllLe_holds (by decide : 0 < 4) U n₀).mp (hn0C _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
    obtain ⟨hCoord, hProdLo', hProdHi'⟩ := h5Decomposition_dec_prime_box_prod_bounds hP.hx20 hL hU hP1 hn0Box hProdL hProdU
    have hProdLo : ((1 : ℝ) / 256) * x ≤ ∏ i : Fin 4, P i :=
      (mul_le_mul_of_nonneg_right (by norm_num : ((1 : ℝ) / 256) ≤ 1 / (4 * (2 : ℝ) ^ 4)) hxPos.le).trans hProdLo'
    have hGtZ2 : z₂ < (n₀ 0 : ℝ) * (n₀ 1 : ℝ) := (h5Decomposition_dcProd2Gt_holds (by decide : (0 : Fin 4) ≠ 1) hz2Pos (hn0Pr 0).pos (hn0Pr 1).pos).mp (hn0C _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
    have hLeZ3 : (n₀ 0 : ℝ) * (n₀ 1 : ℝ) ≤ z₃ := (h5Decomposition_dcProd2Le_holds (by decide : (0 : Fin 4) ≠ 1) z₃ n₀).mp (hn0C _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
    obtain ⟨hPz1Lo, hSlo, hShi⟩ := dec_pr2_typeII_S01_bounds hε hP (by omega) hPz1 hCoord hGtZ2 hLeZ3
    exact hT2 x Q₁ Q₂ P constraints {0, 1} hx16 hRegLo hQloLo hPz1Lo hProdLo (by simpa only [one_mul] using hProdHi') hSlo hShi hWsum
  · intro n hnPr hnC i
    have hProdU : (∏ j : Fin 4, n j) ≤ U :=
      (h5Decomposition_dcProdAllLe_holds (by decide : 0 < 4) U n).mp (hnC _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
    have hDvd : n i ∣ ∏ j : Fin 4, n j := Finset.dvd_prod_of_mem n (Finset.mem_univ i)
    exact (Nat.le_of_dvd (Finset.prod_pos fun j _ => (hnPr j).pos) hDvd).trans (hProdU.trans hU)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma dec_leaf_Case2_J5
    {a : ℤ} (ha : a ≠ 0) {ε A : ℝ} (hε : 0 < ε) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x Q₁ Q₂ : ℝ) (L U : ℕ), h5Decomposition_DecCutoffProps x ε →
        MaynardModuliRegion x ε Q₁ Q₂ →
        x ^ ((1 : ℝ) / 2 - internalEps ε / 20) ≤ Q₁ * Q₂ →
        ⌊x / 2⌋₊ ≤ L → U ≤ ⌊x⌋₊ →
        let z₂ : ℝ := x ^ ((3 : ℝ) / 7 + (2 : ℝ) / 5 * internalEps ε)
        let z₃ : ℝ := x ^ ((4 : ℝ) / 7 - (2 : ℝ) / 5 * internalEps ε)
        let Z₁ : ℕ := ⌊z1Param x ε⌋₊ + 1
        let Z₂ : ℕ := ⌊z₂⌋₊ + 1
        let P_mid := (Finset.Ico Z₁ Z₂).filter Nat.Prime
        let PR := (P_mid ×ˢ P_mid).filter (fun pr => pr.2 < pr.1 ∧ (pr.1 : ℝ) * (pr.2 : ℝ) ^ 2 ≤ x)
        let PR₂ := PR.filter (fun pr => z₂ < (pr.1 : ℝ) * (pr.2 : ℝ) ∧ (pr.1 : ℝ) * (pr.2 : ℝ) ≤ z₃)
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ pr ∈ PR₂, ∑ u ∈ (Finset.Icc pr.2 U).filter Nat.Prime, ∑ v ∈ (Finset.Icc u U).filter Nat.Prime,
                ∑ w ∈ (Finset.Icc v U).filter Nat.Prime,
                  if pr.1 * pr.2 * (u * v * w) ∈ Finset.Icc L U then apWeightC a (q₁ * q₂) (pr.1 * pr.2 * (u * v * w)) else 0‖ ≤
          C * x / (Real.log x) ^ A := by
  let ε_lo : ℝ := 10 * internalEps ε
  obtain ⟨hε1Pos, _, hε1LeEps⟩ := internalEps_props hε
  have hεLoPos : 0 < ε_lo := by dsimp [ε_lo]; positivity
  have hεLoLe : ε_lo ≤ ε := by dsimp [ε_lo]; linarith only [hε1Pos, hε1LeEps]
  obtain ⟨C_box, hCboxPos, hT2⟩ := typeII_prime_box_of_engines ha 5 500
    (ε := ε_lo) (A := A + ((5 : ℕ) : ℝ)) (c₁ := (1 : ℝ) / 256) (c₂ := 1) hεLoPos (by positivity) (by norm_num) (by norm_num)
  refine ⟨(4 : ℝ) ^ 5 * C_box, by positivity, fun x Q₁ Q₂ L U hP hReg hQlo hL hU => ?_⟩
  intro z₂ z₃ Z₁ Z₂ P_mid PR PR₂
  have hx16 : 16 ≤ x := by linarith only [hP.hx20]
  have hxPos : 0 < x := by linarith only [hP.hx20]
  have hLpos : 0 < L := by have : 1 ≤ ⌊x / 2⌋₊ := Nat.le_floor (by linarith only [hP.hx20]); omega
  have hz2Pos : 0 < z₂ := by linarith only [hP.hz2_ge1]
  have hRegLo : MaynardModuliRegion x ε_lo Q₁ Q₂ := h5Decomposition_maynardModuliRegion_mono_eps (by linarith only [hx16]) hεLoLe hReg
  have hQloLo : x ^ ((1 : ℝ) / 2 - internalEps ε_lo / 2) ≤ Q₁ * Q₂ := by
    dsimp [ε_lo]; rw [h5Decomposition_internalEps_ten_mul hε, div_div]; norm_num; exact hQlo
  let z : Fin 5 → ℝ := fun _ => z1Param x ε
  let constraints : List (MonomialConstraint 5) :=
    [h5Decomposition_dcVarLt (0 : Fin 5) (Z₂ : ℝ), h5Decomposition_dcLt (by decide : (1 : Fin 5) ≠ 0),
     h5Decomposition_dcPR2Le (by decide : (0 : Fin 5) ≠ 1) x, h5Decomposition_dcProd2Gt (by decide : (0 : Fin 5) ≠ 1) z₂,
     h5Decomposition_dcProd2Le (by decide : (0 : Fin 5) ≠ 1) z₃, h5Decomposition_dcLe (by decide : (1 : Fin 5) ≠ 2),
     h5Decomposition_dcLe (by decide : (2 : Fin 5) ≠ 3), h5Decomposition_dcLe (by decide : (3 : Fin 5) ≠ 4),
     h5Decomposition_dcProdAllGe (by decide : 0 < 5) L, h5Decomposition_dcProdAllLe (by decide : 0 < 5) U]
  have hWsum : (constraints.map MonomialConstraint.sepWidth).sum ≤ 500 := by
    simp only [constraints, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have h1 := h5Decomposition_dcVarLt_sepWidth (0 : Fin 5) (Z₂ : ℝ)
    have h2 := h5Decomposition_dcLt_sepWidth (by decide : (1 : Fin 5) ≠ 0)
    have h3 := h5Decomposition_dcPR2Le_sepWidth (by decide : (0 : Fin 5) ≠ 1) x
    have h4 := h5Decomposition_dcProd2Gt_sepWidth (by decide : (0 : Fin 5) ≠ 1) z₂
    have h5 := h5Decomposition_dcProd2Le_sepWidth (by decide : (0 : Fin 5) ≠ 1) z₃
    have h6 := h5Decomposition_dcLe_sepWidth (by decide : (1 : Fin 5) ≠ 2)
    have h7 := h5Decomposition_dcLe_sepWidth (by decide : (2 : Fin 5) ≠ 3)
    have h8 := h5Decomposition_dcLe_sepWidth (by decide : (3 : Fin 5) ≠ 4)
    have h9 := h5Decomposition_dcProdAllGe_sepWidth (by decide : 0 < 5) L
    have h10 := h5Decomposition_dcProdAllLe_sepWidth (by decide : 0 < 5) U
    omega
  have hRewrite : ∀ q : ℕ,
      (∑ pr ∈ PR₂, ∑ u ∈ (Finset.Icc pr.2 U).filter Nat.Prime, ∑ v ∈ (Finset.Icc u U).filter Nat.Prime,
          ∑ w ∈ (Finset.Icc v U).filter Nat.Prime,
            if pr.1 * pr.2 * (u * v * w) ∈ Finset.Icc L U then apWeightC a q (pr.1 * pr.2 * (u * v * w)) else 0) =
      ∑ n ∈ (Fintype.piFinset fun i : Fin 5 => (Finset.Icc (⌊z i⌋₊ + 1) ⌊x⌋₊).filter Nat.Prime).filter
          (fun n => ∀ c ∈ constraints, c.holds n),
        apWeightC a q (∏ i : Fin 5, n i) := fun q => by
    let Pset := (Finset.Icc Z₁ ⌊x⌋₊).filter Nat.Prime
    have hFlat : (∑ pr ∈ PR₂, ∑ u ∈ (Finset.Icc pr.2 U).filter Nat.Prime, ∑ v ∈ (Finset.Icc u U).filter Nat.Prime,
            ∑ w ∈ (Finset.Icc v U).filter Nat.Prime,
              if pr.1 * pr.2 * (u * v * w) ∈ Finset.Icc L U then apWeightC a q (pr.1 * pr.2 * (u * v * w)) else 0) =
        ∑ t ∈ (((PR₂ ×ˢ Pset) ×ˢ Pset) ×ˢ Pset).filter
          (fun t => t.1.1.1.2 ≤ t.1.1.2 ∧ t.1.1.2 ≤ t.1.2 ∧ t.1.2 ≤ t.2 ∧ t.1.1.1.1 * t.1.1.1.2 * t.1.1.2 * t.1.2 * t.2 ∈ Finset.Icc L U),
          apWeightC a q (t.1.1.1.1 * t.1.1.1.2 * t.1.1.2 * t.1.2 * t.2) := by
      symm; rw [Finset.sum_filter, Finset.sum_product, Finset.sum_product, Finset.sum_product]; symm
      refine Finset.sum_congr rfl fun pr hpr => ?_
      have hMidP := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hpr).1).1
      have hrZ1 : Z₁ ≤ pr.2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hMidP.2).1).1
      have hpr1 : 1 ≤ pr.1 * pr.2 := Nat.mul_pos (Finset.mem_filter.mp hMidP.1).2.pos (Finset.mem_filter.mp hMidP.2).2.pos
      have hSubU : (Finset.Icc pr.2 U).filter Nat.Prime ⊆ Pset := fun u hu => by
        obtain ⟨huIcc, huPr⟩ := Finset.mem_filter.mp hu
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hrZ1.trans (Finset.mem_Icc.mp huIcc).1, (Finset.mem_Icc.mp huIcc).2.trans hU⟩, huPr⟩
      rw [← Finset.sum_subset hSubU]
      · refine Finset.sum_congr rfl fun u hu => ?_
        obtain ⟨huIcc, huPr⟩ := Finset.mem_filter.mp hu
        have hru : pr.2 ≤ u := (Finset.mem_Icc.mp huIcc).1
        have huZ1 : Z₁ ≤ u := hrZ1.trans hru
        have hSubV : (Finset.Icc u U).filter Nat.Prime ⊆ Pset := fun v hv => by
          obtain ⟨hvIcc, hvPr⟩ := Finset.mem_filter.mp hv
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨huZ1.trans (Finset.mem_Icc.mp hvIcc).1, (Finset.mem_Icc.mp hvIcc).2.trans hU⟩, hvPr⟩
        rw [← Finset.sum_subset hSubV]
        · refine Finset.sum_congr rfl fun v hv => ?_
          obtain ⟨hvIcc, hvPr⟩ := Finset.mem_filter.mp hv
          have huv : u ≤ v := (Finset.mem_Icc.mp hvIcc).1
          have hvZ1 : Z₁ ≤ v := huZ1.trans huv
          have hSubW : (Finset.Icc v U).filter Nat.Prime ⊆ Pset := fun w hw => by
            obtain ⟨hwIcc, hwPr⟩ := Finset.mem_filter.mp hw
            exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hvZ1.trans (Finset.mem_Icc.mp hwIcc).1, (Finset.mem_Icc.mp hwIcc).2.trans hU⟩, hwPr⟩
          rw [← Finset.sum_subset hSubW]
          · refine Finset.sum_congr rfl fun w hw => ?_
            have hvw : v ≤ w := (Finset.mem_Icc.mp (Finset.mem_filter.mp hw).1).1
            rw [show pr.1 * pr.2 * (u * v * w) = pr.1 * pr.2 * u * v * w by ring]
            simp only [hru, huv, hvw, true_and]
          · intro w hw hnot; have hwPr := (Finset.mem_filter.mp hw).2
            by_cases hc : pr.2 ≤ u ∧ u ≤ v ∧ v ≤ w ∧ pr.1 * pr.2 * u * v * w ∈ Finset.Icc L U
            · exfalso; apply hnot
              have hwU : w ≤ U := (Nat.le_mul_of_pos_left w (Nat.mul_pos (Nat.mul_pos hpr1 huPr.pos) hvPr.pos)).trans (Finset.mem_Icc.mp hc.2.2.2).2
              exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hc.2.2.1, hwU⟩, hwPr⟩
            · simp only [hc, ↓reduceIte]
        · intro v hv hnot; have hvPr := (Finset.mem_filter.mp hv).2
          refine Finset.sum_eq_zero fun w hw => ?_
          have hwPr := (Finset.mem_filter.mp hw).2
          by_cases hc : pr.2 ≤ u ∧ u ≤ v ∧ v ≤ w ∧ pr.1 * pr.2 * u * v * w ∈ Finset.Icc L U
          · exfalso; apply hnot
            have hvU : v ≤ U := (Nat.le_mul_of_pos_right v hwPr.pos).trans ((Nat.le_mul_of_pos_left (v * w) (Nat.mul_pos hpr1 huPr.pos)).trans (by
              rw [show pr.1 * pr.2 * u * (v * w) = pr.1 * pr.2 * u * v * w by ring]; exact (Finset.mem_Icc.mp hc.2.2.2).2))
            exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hc.2.1, hvU⟩, hvPr⟩
          · simp only [hc, ↓reduceIte]
      · intro u hu hnot; have huPr := (Finset.mem_filter.mp hu).2
        refine Finset.sum_eq_zero fun v hv => Finset.sum_eq_zero fun w hw => ?_
        have hvPr := (Finset.mem_filter.mp hv).2; have hwPr := (Finset.mem_filter.mp hw).2
        by_cases hc : pr.2 ≤ u ∧ u ≤ v ∧ v ≤ w ∧ pr.1 * pr.2 * u * v * w ∈ Finset.Icc L U
        · exfalso; apply hnot
          have huU : u ≤ U := (Nat.le_mul_of_pos_right u (Nat.mul_pos hvPr.pos hwPr.pos)).trans ((Nat.le_mul_of_pos_left (u * (v * w)) hpr1).trans (by
            rw [show pr.1 * pr.2 * (u * (v * w)) = pr.1 * pr.2 * u * v * w by ring]; exact (Finset.mem_Icc.mp hc.2.2.2).2))
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hc.1, huU⟩, huPr⟩
        · simp only [hc, ↓reduceIte]
    rw [hFlat]
    refine Finset.sum_nbij (fun t => ![t.1.1.1.1, t.1.1.1.2, t.1.1.2, t.1.2, t.2]) ?_ ?_ ?_ ?_
    · intro t ht
      obtain ⟨htP, hru, huv, hvw, hLU⟩ := Finset.mem_filter.mp ht
      obtain ⟨ht1, htW⟩ := Finset.mem_product.mp htP
      obtain ⟨ht2, htV⟩ := Finset.mem_product.mp ht1
      obtain ⟨htPR2, htU⟩ := Finset.mem_product.mp ht2
      obtain ⟨htPR, hGtZ2, hLeZ3⟩ := Finset.mem_filter.mp htPR2
      obtain ⟨hMidP, hrLtP, hPR2⟩ := Finset.mem_filter.mp htPR
      obtain ⟨hpM, hrM⟩ := Finset.mem_product.mp hMidP
      obtain ⟨hpIco, hpPr⟩ := Finset.mem_filter.mp hpM
      obtain ⟨hrIco, hrPr⟩ := Finset.mem_filter.mp hrM
      obtain ⟨huIcc, huPr⟩ := Finset.mem_filter.mp htU
      obtain ⟨hvIcc, hvPr⟩ := Finset.mem_filter.mp htV
      obtain ⟨hwIcc, hwPr⟩ := Finset.mem_filter.mp htW
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => by
          fin_cases i
          · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hpIco).1, (Finset.mem_Ico.mp hpIco).2.le.trans hP.hZ2_le_x⟩, hpPr⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hrIco).1, (Finset.mem_Ico.mp hrIco).2.le.trans hP.hZ2_le_x⟩, hrPr⟩
          · exact Finset.mem_filter.mpr ⟨huIcc, huPr⟩
          · exact Finset.mem_filter.mpr ⟨hvIcc, hvPr⟩
          · exact Finset.mem_filter.mpr ⟨hwIcc, hwPr⟩, ?_⟩
      intro c hc; simp only [constraints, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [h5Decomposition_dcVarLt_holds]; exact_mod_cast (Finset.mem_Ico.mp hpIco).2
      · rw [h5Decomposition_dcLt_holds (by decide : (1 : Fin 5) ≠ 0) hpPr.pos]; exact hrLtP
      · rw [h5Decomposition_dcPR2Le_holds (by decide : (0 : Fin 5) ≠ 1) x]; exact hPR2
      · rw [h5Decomposition_dcProd2Gt_holds (by decide : (0 : Fin 5) ≠ 1) hz2Pos hpPr.pos hrPr.pos]; exact hGtZ2
      · rw [h5Decomposition_dcProd2Le_holds (by decide : (0 : Fin 5) ≠ 1) z₃]; exact hLeZ3
      · rw [h5Decomposition_dcLe_holds (by decide : (1 : Fin 5) ≠ 2) huPr.pos]; exact hru
      · rw [h5Decomposition_dcLe_holds (by decide : (2 : Fin 5) ≠ 3) hvPr.pos]; exact huv
      · rw [h5Decomposition_dcLe_holds (by decide : (3 : Fin 5) ≠ 4) hwPr.pos]; exact hvw
      · rw [h5Decomposition_dcProdAllGe_holds (by decide : 0 < 5) hLpos (fun i => by fin_cases i; exact hpPr.pos; exact hrPr.pos; exact huPr.pos; exact hvPr.pos; exact hwPr.pos), Fin.prod_univ_five]
        exact (Finset.mem_Icc.mp hLU).1
      · rw [h5Decomposition_dcProdAllLe_holds (by decide : 0 < 5) U, Fin.prod_univ_five]; exact (Finset.mem_Icc.mp hLU).2
    · intro t₁ _ t₂ _ heq
      exact Prod.ext (Prod.ext (Prod.ext (Prod.ext (congrFun heq 0) (congrFun heq 1)) (congrFun heq 2)) (congrFun heq 3)) (congrFun heq 4)
    · intro n hn
      obtain ⟨hnPi, hnC⟩ := Finset.mem_filter.mp hn
      have h0 := Finset.mem_filter.mp (Fintype.mem_piFinset.mp hnPi 0)
      have h1 := Finset.mem_filter.mp (Fintype.mem_piFinset.mp hnPi 1)
      have h2 := Finset.mem_filter.mp (Fintype.mem_piFinset.mp hnPi 2)
      have h3 := Finset.mem_filter.mp (Fintype.mem_piFinset.mp hnPi 3)
      have h4 := Finset.mem_filter.mp (Fintype.mem_piFinset.mp hnPi 4)
      have h0LtZ2 : n 0 < Z₂ := by exact_mod_cast (h5Decomposition_dcVarLt_holds (0 : Fin 5) (Z₂ : ℝ) n).mp (hnC _ (by simp only [constraints, List.mem_cons, true_or]))
      have h10 : n 1 < n 0 := (h5Decomposition_dcLt_holds (by decide : (1 : Fin 5) ≠ 0) h0.2.pos).mp (hnC _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
      have hPR2 : (n 0 : ℝ) * (n 1 : ℝ) ^ 2 ≤ x := (h5Decomposition_dcPR2Le_holds (by decide : (0 : Fin 5) ≠ 1) x n).mp (hnC _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
      have hGtZ2 : z₂ < (n 0 : ℝ) * (n 1 : ℝ) := (h5Decomposition_dcProd2Gt_holds (by decide : (0 : Fin 5) ≠ 1) hz2Pos h0.2.pos h1.2.pos).mp (hnC _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
      have hLeZ3 : (n 0 : ℝ) * (n 1 : ℝ) ≤ z₃ := (h5Decomposition_dcProd2Le_holds (by decide : (0 : Fin 5) ≠ 1) z₃ n).mp (hnC _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
      have h12 : n 1 ≤ n 2 := (h5Decomposition_dcLe_holds (by decide : (1 : Fin 5) ≠ 2) h2.2.pos).mp (hnC _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
      have h23 : n 2 ≤ n 3 := (h5Decomposition_dcLe_holds (by decide : (2 : Fin 5) ≠ 3) h3.2.pos).mp (hnC _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
      have h34 : n 3 ≤ n 4 := (h5Decomposition_dcLe_holds (by decide : (3 : Fin 5) ≠ 4) h4.2.pos).mp (hnC _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
      have hGeL : L ≤ n 0 * n 1 * n 2 * n 3 * n 4 := by
        have := (h5Decomposition_dcProdAllGe_holds (by decide : 0 < 5) hLpos (fun i => by fin_cases i; exact h0.2.pos; exact h1.2.pos; exact h2.2.pos; exact h3.2.pos; exact h4.2.pos)).mp
          (hnC _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
        rwa [Fin.prod_univ_five] at this
      have hLeU : n 0 * n 1 * n 2 * n 3 * n 4 ≤ U := by
        have := (h5Decomposition_dcProdAllLe_holds (by decide : 0 < 5) U n).mp (hnC _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
        rwa [Fin.prod_univ_five] at this
      refine ⟨((((n 0, n 1), n 2), n 3), n 4), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp h0.1).1, h0LtZ2⟩, h0.2⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp h1.1).1, h10.trans h0LtZ2⟩, h1.2⟩⟩, h10, hPR2⟩, hGtZ2, hLeZ3⟩,
         Finset.mem_filter.mpr ⟨h2.1, h2.2⟩⟩, Finset.mem_filter.mpr ⟨h3.1, h3.2⟩⟩, Finset.mem_filter.mpr ⟨h4.1, h4.2⟩⟩,
        h12, h23, h34, Finset.mem_Icc.mpr ⟨hGeL, hLeU⟩⟩, ?_⟩
      ext i; fin_cases i <;> rfl
    · intro t _; simp [Fin.prod_univ_five]
  simp_rw [hRewrite]
  refine h5Decomposition_dec_prime_tuple_dyadic_le hx16 hCboxPos.le (fun _ => hP.hz1_ge1) ?_ ?_
  · intro k P ⟨n₀, hn0Box, hn0Pr, _, hn0C⟩
    have hPz1 : ∀ i : Fin 5, z1Param x ε ≤ P i := fun i => le_mul_of_one_le_left (by linarith only [hP.hz1_ge1]) (one_le_pow₀ (by norm_num))
    have hP1 : ∀ i : Fin 5, 1 ≤ P i := fun i => hP.hz1_ge1.trans (hPz1 i)
    have hProdL : L ≤ ∏ i : Fin 5, n₀ i :=
      (h5Decomposition_dcProdAllGe_holds (by decide : 0 < 5) hLpos (fun i => (hn0Pr i).pos)).mp (hn0C _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
    have hProdU : (∏ i : Fin 5, n₀ i) ≤ U :=
      (h5Decomposition_dcProdAllLe_holds (by decide : 0 < 5) U n₀).mp (hn0C _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
    obtain ⟨hCoord, hProdLo', hProdHi'⟩ := h5Decomposition_dec_prime_box_prod_bounds hP.hx20 hL hU hP1 hn0Box hProdL hProdU
    have hProdLo : ((1 : ℝ) / 256) * x ≤ ∏ i : Fin 5, P i :=
      (mul_le_mul_of_nonneg_right (by norm_num : ((1 : ℝ) / 256) ≤ 1 / (4 * (2 : ℝ) ^ 5)) hxPos.le).trans hProdLo'
    have hGtZ2 : z₂ < (n₀ 0 : ℝ) * (n₀ 1 : ℝ) := (h5Decomposition_dcProd2Gt_holds (by decide : (0 : Fin 5) ≠ 1) hz2Pos (hn0Pr 0).pos (hn0Pr 1).pos).mp (hn0C _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
    have hLeZ3 : (n₀ 0 : ℝ) * (n₀ 1 : ℝ) ≤ z₃ := (h5Decomposition_dcProd2Le_holds (by decide : (0 : Fin 5) ≠ 1) z₃ n₀).mp (hn0C _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
    obtain ⟨hPz1Lo, hSlo, hShi⟩ := dec_pr2_typeII_S01_bounds hε hP (by omega) hPz1 hCoord hGtZ2 hLeZ3
    exact hT2 x Q₁ Q₂ P constraints {0, 1} hx16 hRegLo hQloLo hPz1Lo hProdLo (by simpa only [one_mul] using hProdHi') hSlo hShi hWsum
  · intro n hnPr hnC i
    have hProdU : (∏ j : Fin 5, n j) ≤ U :=
      (h5Decomposition_dcProdAllLe_holds (by decide : 0 < 5) U n).mp (hnC _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
    have hDvd : n i ∣ ∏ j : Fin 5, n j := Finset.dvd_prod_of_mem n (Finset.mem_univ i)
    exact (Nat.le_of_dvd (Finset.prod_pos fun j _ => (hnPr j).pos) hDvd).trans (hProdU.trans hU)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private lemma dec_leaf_Case2_typeII345
    {a : ℤ} (ha : a ≠ 0) {ε A : ℝ} (hε : 0 < ε) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x Q₁ Q₂ : ℝ) (L U : ℕ), h5Decomposition_DecCutoffProps x ε →
        MaynardModuliRegion x ε Q₁ Q₂ →
        x ^ ((1 : ℝ) / 2 - internalEps ε / 20) ≤ Q₁ * Q₂ →
        ⌊x / 2⌋₊ ≤ L → U ≤ ⌊x⌋₊ →
        let z₂ : ℝ := x ^ ((3 : ℝ) / 7 + (2 : ℝ) / 5 * internalEps ε)
        let z₃ : ℝ := x ^ ((4 : ℝ) / 7 - (2 : ℝ) / 5 * internalEps ε)
        let Z₁ : ℕ := ⌊z1Param x ε⌋₊ + 1
        let Z₂ : ℕ := ⌊z₂⌋₊ + 1
        let P_mid := (Finset.Ico Z₁ Z₂).filter Nat.Prime
        let PR := (P_mid ×ˢ P_mid).filter (fun pr => pr.2 < pr.1 ∧ (pr.1 : ℝ) * (pr.2 : ℝ) ^ 2 ≤ x)
        let PR₂ := PR.filter (fun pr => z₂ < (pr.1 : ℝ) * (pr.2 : ℝ) ∧ (pr.1 : ℝ) * (pr.2 : ℝ) ≤ z₃)
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ pr ∈ PR₂, sieveSGe L U (pr.1 * pr.2) pr.2 (apWeightC a (q₁ * q₂))‖ ≤
          C * x / (Real.log x) ^ A := by
  obtain ⟨C3, hC3, hJ3⟩ := dec_leaf_Case2_J3 ha hε hA
  obtain ⟨C4, hC4, hJ4⟩ := dec_leaf_Case2_J4 ha hε hA
  obtain ⟨C5, hC5, hJ5⟩ := dec_leaf_Case2_J5 ha hε hA
  refine ⟨C3 + C4 + C5, by positivity, fun x Q₁ Q₂ L U hP hReg hQlo hL hU => ?_⟩
  intro z₂ z₃ Z₁ Z₂ P_mid PR PR₂
  have hxPos : 0 < x := by linarith only [hP.hx20]
  have hLgtQtr : x / 4 ≤ (L : ℝ) := by
    have h1 : x / 2 - 1 < (⌊x / 2⌋₊ : ℝ) := by linarith only [Nat.lt_floor_add_one (x / 2)]
    linarith only [h1, (Nat.cast_le.mpr hL : (⌊x / 2⌋₊ : ℝ) ≤ (L : ℝ)), hP.hx20]
  have hUleX : (U : ℝ) ≤ x := (Nat.cast_le.mpr hU).trans (Nat.floor_le hxPos.le)
  have hSplit : ∀ q : ℕ,
      (∑ pr ∈ PR₂, sieveSGe L U (pr.1 * pr.2) pr.2 (apWeightC a q)) =
      (∑ pr ∈ PR₂, ∑ u ∈ (Finset.Icc pr.2 U).filter Nat.Prime,
          if pr.1 * pr.2 * u ∈ Finset.Icc L U then apWeightC a q (pr.1 * pr.2 * u) else 0) +
      (∑ pr ∈ PR₂, ∑ u ∈ (Finset.Icc pr.2 U).filter Nat.Prime, ∑ v ∈ (Finset.Icc u U).filter Nat.Prime,
          if pr.1 * pr.2 * (u * v) ∈ Finset.Icc L U then apWeightC a q (pr.1 * pr.2 * (u * v)) else 0) +
      (∑ pr ∈ PR₂, ∑ u ∈ (Finset.Icc pr.2 U).filter Nat.Prime, ∑ v ∈ (Finset.Icc u U).filter Nat.Prime,
          ∑ w ∈ (Finset.Icc v U).filter Nat.Prime,
            if pr.1 * pr.2 * (u * v * w) ∈ Finset.Icc L U then apWeightC a q (pr.1 * pr.2 * (u * v * w)) else 0) := fun q => by
    have hEach : ∀ pr ∈ PR₂,
        sieveSGe L U (pr.1 * pr.2) pr.2 (apWeightC a q) =
        (∑ u ∈ (Finset.Icc pr.2 U).filter Nat.Prime, if pr.1 * pr.2 * u ∈ Finset.Icc L U then apWeightC a q (pr.1 * pr.2 * u) else 0) +
        (∑ u ∈ (Finset.Icc pr.2 U).filter Nat.Prime, ∑ v ∈ (Finset.Icc u U).filter Nat.Prime,
            if pr.1 * pr.2 * (u * v) ∈ Finset.Icc L U then apWeightC a q (pr.1 * pr.2 * (u * v)) else 0) +
        (∑ u ∈ (Finset.Icc pr.2 U).filter Nat.Prime, ∑ v ∈ (Finset.Icc u U).filter Nat.Prime, ∑ w ∈ (Finset.Icc v U).filter Nat.Prime,
            if pr.1 * pr.2 * (u * v * w) ∈ Finset.Icc L U then apWeightC a q (pr.1 * pr.2 * (u * v * w)) else 0) := fun pr hpr => by
      obtain ⟨hPR, hGtZ2, _⟩ := Finset.mem_filter.mp hpr
      obtain ⟨hMidP, hrLtP, _⟩ := Finset.mem_filter.mp hPR
      obtain ⟨hpM, hrM⟩ := Finset.mem_product.mp hMidP
      obtain ⟨hpIco, hpPr⟩ := Finset.mem_filter.mp hpM
      obtain ⟨hrIco, hrPr⟩ := Finset.mem_filter.mp hrM
      have hpLeZ2 : (pr.1 : ℝ) ≤ z₂ := (Nat.cast_le.mpr (by have := (Finset.mem_Ico.mp hpIco).2; dsimp [Z₂] at this; omega)).trans (Nat.floor_le (by linarith only [hP.hz2_ge1]))
      have hPRLtL : pr.1 * pr.2 < L := by
        have h1 : ((pr.1 * pr.2 : ℕ) : ℝ) < (L : ℝ) := by
          push_cast
          have hsq : (pr.1 : ℝ) * (pr.2 : ℝ) ≤ z₂ ^ 2 := by
            rw [sq]; exact mul_le_mul hpLeZ2 ((Nat.cast_le.mpr hrLtP.le).trans hpLeZ2) (Nat.cast_nonneg _) (by linarith only [hP.hz2_ge1])
          exact (hsq.trans_lt hP.hz2_sq_lt_qtr).trans_le hLgtQtr
        exact_mod_cast h1
      have hz1LtR : z1Param x ε < (pr.2 : ℝ) := by
        have h1 : (⌊z1Param x ε⌋₊ : ℝ) + 1 ≤ (pr.2 : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hrIco).1
        linarith only [h1, Nat.lt_floor_add_one (z1Param x ε)]
      have hULt : U < pr.1 * pr.2 * pr.2 ^ 4 := by
        have h1 : (U : ℝ) < ((pr.1 * pr.2 * pr.2 ^ 4 : ℕ) : ℝ) := by
          push_cast
          have hR4 : (z1Param x ε) ^ 4 < (pr.2 : ℝ) ^ 4 := pow_lt_pow_left₀ hz1LtR (by linarith only [hP.hz1_ge1]) (by norm_num)
          exact hUleX.trans_lt (hP.hx_lt_z2_z1_4.trans (mul_lt_mul'' hGtZ2 hR4 (by linarith only [hP.hz2_ge1]) (by positivity)))
        exact_mod_cast h1
      exact h5Decomposition_sieveSGe_eq_one_two_or_three_primes (Nat.mul_pos hpPr.pos hrPr.pos) hrPr.two_le hPRLtL hULt (apWeightC a q)
    rw [Finset.sum_congr rfl hEach]; simp only [Finset.sum_add_distrib]
  have hTri : (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ pr ∈ PR₂, sieveSGe L U (pr.1 * pr.2) pr.2 (apWeightC a (q₁ * q₂))‖) ≤
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ pr ∈ PR₂, ∑ u ∈ (Finset.Icc pr.2 U).filter Nat.Prime,
              if pr.1 * pr.2 * u ∈ Finset.Icc L U then apWeightC a (q₁ * q₂) (pr.1 * pr.2 * u) else 0‖) +
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ pr ∈ PR₂, ∑ u ∈ (Finset.Icc pr.2 U).filter Nat.Prime, ∑ v ∈ (Finset.Icc u U).filter Nat.Prime,
              if pr.1 * pr.2 * (u * v) ∈ Finset.Icc L U then apWeightC a (q₁ * q₂) (pr.1 * pr.2 * (u * v)) else 0‖) +
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ pr ∈ PR₂, ∑ u ∈ (Finset.Icc pr.2 U).filter Nat.Prime, ∑ v ∈ (Finset.Icc u U).filter Nat.Prime,
              ∑ w ∈ (Finset.Icc v U).filter Nat.Prime,
                if pr.1 * pr.2 * (u * v * w) ∈ Finset.Icc L U then apWeightC a (q₁ * q₂) (pr.1 * pr.2 * (u * v * w)) else 0‖) := by
    have hNorm3 : ∀ a b c : ℂ, ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := fun a b c => by
      linarith only [norm_add_le (a + b) c, norm_add_le a b]
    have hEach : ∀ q : ℕ,
        ‖∑ pr ∈ PR₂, sieveSGe L U (pr.1 * pr.2) pr.2 (apWeightC a q)‖ ≤
        ‖∑ pr ∈ PR₂, ∑ u ∈ (Finset.Icc pr.2 U).filter Nat.Prime,
            if pr.1 * pr.2 * u ∈ Finset.Icc L U then apWeightC a q (pr.1 * pr.2 * u) else 0‖ +
        ‖∑ pr ∈ PR₂, ∑ u ∈ (Finset.Icc pr.2 U).filter Nat.Prime, ∑ v ∈ (Finset.Icc u U).filter Nat.Prime,
            if pr.1 * pr.2 * (u * v) ∈ Finset.Icc L U then apWeightC a q (pr.1 * pr.2 * (u * v)) else 0‖ +
        ‖∑ pr ∈ PR₂, ∑ u ∈ (Finset.Icc pr.2 U).filter Nat.Prime, ∑ v ∈ (Finset.Icc u U).filter Nat.Prime,
            ∑ w ∈ (Finset.Icc v U).filter Nat.Prime,
              if pr.1 * pr.2 * (u * v * w) ∈ Finset.Icc L U then apWeightC a q (pr.1 * pr.2 * (u * v * w)) else 0‖ := fun q => by
      rw [hSplit q]
      exact hNorm3 _ _ _
    have h1 := Finset.sum_le_sum (s := (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs)) fun q₁ _ =>
      Finset.sum_le_sum (s := (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs)) fun q₂ _ => hEach (q₁ * q₂)
    simpa only [Finset.sum_add_distrib] using h1
  have b3 := hJ3 x Q₁ Q₂ L U hP hReg hQlo hL hU
  have b4 := hJ4 x Q₁ Q₂ L U hP hReg hQlo hL hU
  have b5 := hJ5 x Q₁ Q₂ L U hP hReg hQlo hL hU
  linarith only [hTri, b3, b4, b5,
    show C3 * x / (Real.log x) ^ A + C4 * x / (Real.log x) ^ A + C5 * x / (Real.log x) ^ A =
      (C3 + C4 + C5) * x / (Real.log x) ^ A by ring]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma dec_leaf_Case1_J5
    {a : ℤ} (ha : a ≠ 0) {ε A : ℝ} (hε : 0 < ε) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x Q₁ Q₂ : ℝ) (L U : ℕ), h5Decomposition_DecCutoffProps x ε →
        MaynardModuliRegion x ε Q₁ Q₂ →
        x ^ ((1 : ℝ) / 2 - internalEps ε / 20) ≤ Q₁ * Q₂ →
        ⌊x / 2⌋₊ ≤ L → U ≤ ⌊x⌋₊ →
        let z₂ : ℝ := x ^ ((3 : ℝ) / 7 + (2 : ℝ) / 5 * internalEps ε)
        let Z₁ : ℕ := ⌊z1Param x ε⌋₊ + 1
        let Z₂ : ℕ := ⌊z₂⌋₊ + 1
        let P_mid := (Finset.Ico Z₁ Z₂).filter Nat.Prime
        let PR := (P_mid ×ˢ P_mid).filter (fun pr => pr.2 < pr.1 ∧ (pr.1 : ℝ) * (pr.2 : ℝ) ^ 2 ≤ x)
        let PR₁ := PR.filter (fun pr => (pr.1 : ℝ) * (pr.2 : ℝ) ≤ z₂)
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ pr ∈ PR₁, ∑ s ∈ (Finset.Ico Z₁ pr.2).filter Nat.Prime, ∑ t ∈ (Finset.Ico Z₁ s).filter Nat.Prime,
                ∑ u ∈ (Finset.Icc t U).filter Nat.Prime,
                  if pr.1 * pr.2 * s * t * u ∈ Finset.Icc L U then apWeightC a (q₁ * q₂) (pr.1 * pr.2 * s * t * u) else 0‖ ≤
          C * x / (Real.log x) ^ A := by
  obtain ⟨hε1Pos, _, _⟩ := internalEps_props hε
  obtain ⟨C_box, hCboxPos, h5p⟩ := fourPrimes_prime_box_of_engines ha 5 500 (by norm_num)
    hε (A := A + ((5 : ℕ) : ℝ)) (c₁ := (1 : ℝ) / 256) (c₂ := 1) (by positivity) (by norm_num) (by norm_num)
  refine ⟨(4 : ℝ) ^ 5 * C_box, by positivity, fun x Q₁ Q₂ L U hP hReg hQlo hL hU => ?_⟩
  intro z₂ Z₁ Z₂ P_mid PR PR₁
  have hx16 : 16 ≤ x := by linarith only [hP.hx20]
  have hxPos : 0 < x := by linarith only [hP.hx20]
  have hQlo2 : x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂ :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Pos])).trans hQlo
  have hLpos : 0 < L := by have : 1 ≤ ⌊x / 2⌋₊ := Nat.le_floor (by linarith only [hP.hx20]); omega
  let z : Fin 5 → ℝ := fun _ => z1Param x ε
  let constraints : List (MonomialConstraint 5) :=
    [h5Decomposition_dcVarLt (0 : Fin 5) (Z₂ : ℝ), h5Decomposition_dcLt (by decide : (1 : Fin 5) ≠ 0),
     h5Decomposition_dcPR2Le (by decide : (0 : Fin 5) ≠ 1) x, h5Decomposition_dcProd2Le (by decide : (0 : Fin 5) ≠ 1) z₂,
     h5Decomposition_dcLt (by decide : (2 : Fin 5) ≠ 1), h5Decomposition_dcLt (by decide : (3 : Fin 5) ≠ 2),
     h5Decomposition_dcLe (by decide : (3 : Fin 5) ≠ 4), h5Decomposition_dcProdAllGe (by decide : 0 < 5) L, h5Decomposition_dcProdAllLe (by decide : 0 < 5) U]
  have hWsum : (constraints.map MonomialConstraint.sepWidth).sum ≤ 500 := by
    simp only [constraints, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have h1 := h5Decomposition_dcVarLt_sepWidth (0 : Fin 5) (Z₂ : ℝ)
    have h2 := h5Decomposition_dcLt_sepWidth (by decide : (1 : Fin 5) ≠ 0)
    have h3 := h5Decomposition_dcPR2Le_sepWidth (by decide : (0 : Fin 5) ≠ 1) x
    have h4 := h5Decomposition_dcProd2Le_sepWidth (by decide : (0 : Fin 5) ≠ 1) z₂
    have h5 := h5Decomposition_dcLt_sepWidth (by decide : (2 : Fin 5) ≠ 1)
    have h6 := h5Decomposition_dcLt_sepWidth (by decide : (3 : Fin 5) ≠ 2)
    have h7 := h5Decomposition_dcLe_sepWidth (by decide : (3 : Fin 5) ≠ 4)
    have h8 := h5Decomposition_dcProdAllGe_sepWidth (by decide : 0 < 5) L
    have h9 := h5Decomposition_dcProdAllLe_sepWidth (by decide : 0 < 5) U
    omega
  have hRewrite : ∀ q : ℕ,
      (∑ pr ∈ PR₁, ∑ s ∈ (Finset.Ico Z₁ pr.2).filter Nat.Prime, ∑ t ∈ (Finset.Ico Z₁ s).filter Nat.Prime,
          ∑ u ∈ (Finset.Icc t U).filter Nat.Prime,
            if pr.1 * pr.2 * s * t * u ∈ Finset.Icc L U then apWeightC a q (pr.1 * pr.2 * s * t * u) else 0) =
      ∑ n ∈ (Fintype.piFinset fun i : Fin 5 => (Finset.Icc (⌊z i⌋₊ + 1) ⌊x⌋₊).filter Nat.Prime).filter
          (fun n => ∀ c ∈ constraints, c.holds n),
        apWeightC a q (∏ i : Fin 5, n i) := fun q => by
    let Pset := (Finset.Icc Z₁ ⌊x⌋₊).filter Nat.Prime
    have hFlat : (∑ pr ∈ PR₁, ∑ s ∈ (Finset.Ico Z₁ pr.2).filter Nat.Prime, ∑ t ∈ (Finset.Ico Z₁ s).filter Nat.Prime,
            ∑ u ∈ (Finset.Icc t U).filter Nat.Prime,
              if pr.1 * pr.2 * s * t * u ∈ Finset.Icc L U then apWeightC a q (pr.1 * pr.2 * s * t * u) else 0) =
        ∑ tup ∈ (((PR₁ ×ˢ Pset) ×ˢ Pset) ×ˢ Pset).filter
          (fun tup => tup.1.1.2 < tup.1.1.1.2 ∧ tup.1.2 < tup.1.1.2 ∧ tup.1.2 ≤ tup.2 ∧
            tup.1.1.1.1 * tup.1.1.1.2 * tup.1.1.2 * tup.1.2 * tup.2 ∈ Finset.Icc L U),
          apWeightC a q (tup.1.1.1.1 * tup.1.1.1.2 * tup.1.1.2 * tup.1.2 * tup.2) := by
      symm; rw [Finset.sum_filter, Finset.sum_product, Finset.sum_product, Finset.sum_product]; symm
      refine Finset.sum_congr rfl fun pr hpr => ?_
      have hMidP := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hpr).1).1
      have hrLeX : pr.2 ≤ ⌊x⌋₊ := (Finset.mem_Ico.mp (Finset.mem_filter.mp hMidP.2).1).2.le.trans hP.hZ2_le_x
      have hpr1 : 1 ≤ pr.1 * pr.2 := Nat.mul_pos (Finset.mem_filter.mp hMidP.1).2.pos (Finset.mem_filter.mp hMidP.2).2.pos
      have hSubS : (Finset.Ico Z₁ pr.2).filter Nat.Prime ⊆ Pset := fun s hs => by
        obtain ⟨hsI, hsPr⟩ := Finset.mem_filter.mp hs
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hsI).1, (Finset.mem_Ico.mp hsI).2.le.trans hrLeX⟩, hsPr⟩
      rw [← Finset.sum_subset hSubS]
      · refine Finset.sum_congr rfl fun s hs => ?_
        obtain ⟨hsI, hsPr⟩ := Finset.mem_filter.mp hs
        have hsr : s < pr.2 := (Finset.mem_Ico.mp hsI).2
        have hsLeX : s ≤ ⌊x⌋₊ := hsr.le.trans hrLeX
        have hSubT : (Finset.Ico Z₁ s).filter Nat.Prime ⊆ Pset := fun t ht => by
          obtain ⟨htI, htPr⟩ := Finset.mem_filter.mp ht
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp htI).1, (Finset.mem_Ico.mp htI).2.le.trans hsLeX⟩, htPr⟩
        rw [← Finset.sum_subset hSubT]
        · refine Finset.sum_congr rfl fun t ht => ?_
          obtain ⟨htI, htPr⟩ := Finset.mem_filter.mp ht
          have hts : t < s := (Finset.mem_Ico.mp htI).2
          have htZ1 : Z₁ ≤ t := (Finset.mem_Ico.mp htI).1
          have hSubU : (Finset.Icc t U).filter Nat.Prime ⊆ Pset := fun u hu => by
            obtain ⟨huI, huPr⟩ := Finset.mem_filter.mp hu
            exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨htZ1.trans (Finset.mem_Icc.mp huI).1, (Finset.mem_Icc.mp huI).2.trans hU⟩, huPr⟩
          rw [← Finset.sum_subset hSubU]
          · refine Finset.sum_congr rfl fun u hu => ?_
            have htu : t ≤ u := (Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1).1
            simp only [hsr, hts, htu, true_and]
          · intro u hu hnot; have huPr := (Finset.mem_filter.mp hu).2
            by_cases hc : s < pr.2 ∧ t < s ∧ t ≤ u ∧ pr.1 * pr.2 * s * t * u ∈ Finset.Icc L U
            · exfalso; apply hnot
              have huU : u ≤ U := (Nat.le_mul_of_pos_left u (Nat.mul_pos (Nat.mul_pos hpr1 hsPr.pos) htPr.pos)).trans (Finset.mem_Icc.mp hc.2.2.2).2
              exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hc.2.2.1, huU⟩, huPr⟩
            · simp only [hc, ↓reduceIte]
        · intro t ht hnot; obtain ⟨htI, htPr⟩ := Finset.mem_filter.mp ht
          refine Finset.sum_eq_zero fun u _ => ?_
          by_cases hc : s < pr.2 ∧ t < s ∧ t ≤ u ∧ pr.1 * pr.2 * s * t * u ∈ Finset.Icc L U
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp htI).1, hc.2.1⟩, htPr⟩) hnot
          · simp only [hc, ↓reduceIte]
      · intro s hs hnot; obtain ⟨hsI, hsPr⟩ := Finset.mem_filter.mp hs
        refine Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun u _ => ?_
        by_cases hc : s < pr.2 ∧ t < s ∧ t ≤ u ∧ pr.1 * pr.2 * s * t * u ∈ Finset.Icc L U
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp hsI).1, hc.1⟩, hsPr⟩) hnot
        · simp only [hc, ↓reduceIte]
    rw [hFlat]
    refine Finset.sum_nbij (fun tup => ![tup.1.1.1.1, tup.1.1.1.2, tup.1.1.2, tup.1.2, tup.2]) ?_ ?_ ?_ ?_
    · intro tup htup
      obtain ⟨htP, hsr, hts, htu, hLU⟩ := Finset.mem_filter.mp htup
      obtain ⟨ht1, htU⟩ := Finset.mem_product.mp htP
      obtain ⟨ht2, htT⟩ := Finset.mem_product.mp ht1
      obtain ⟨htPR1, htS⟩ := Finset.mem_product.mp ht2
      obtain ⟨htPR, hLeZ2⟩ := Finset.mem_filter.mp htPR1
      obtain ⟨hMidP, hrLtP, hPR2⟩ := Finset.mem_filter.mp htPR
      obtain ⟨hpM, hrM⟩ := Finset.mem_product.mp hMidP
      obtain ⟨hpIco, hpPr⟩ := Finset.mem_filter.mp hpM
      obtain ⟨hrIco, hrPr⟩ := Finset.mem_filter.mp hrM
      obtain ⟨hsIcc, hsPr⟩ := Finset.mem_filter.mp htS
      obtain ⟨htIcc, htPr⟩ := Finset.mem_filter.mp htT
      obtain ⟨huIcc, huPr⟩ := Finset.mem_filter.mp htU
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => by
          fin_cases i
          · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hpIco).1, (Finset.mem_Ico.mp hpIco).2.le.trans hP.hZ2_le_x⟩, hpPr⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hrIco).1, (Finset.mem_Ico.mp hrIco).2.le.trans hP.hZ2_le_x⟩, hrPr⟩
          · exact Finset.mem_filter.mpr ⟨hsIcc, hsPr⟩
          · exact Finset.mem_filter.mpr ⟨htIcc, htPr⟩
          · exact Finset.mem_filter.mpr ⟨huIcc, huPr⟩, ?_⟩
      intro c hc; simp only [constraints, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [h5Decomposition_dcVarLt_holds]; exact_mod_cast (Finset.mem_Ico.mp hpIco).2
      · rw [h5Decomposition_dcLt_holds (by decide : (1 : Fin 5) ≠ 0) hpPr.pos]; exact hrLtP
      · rw [h5Decomposition_dcPR2Le_holds (by decide : (0 : Fin 5) ≠ 1) x]; exact hPR2
      · rw [h5Decomposition_dcProd2Le_holds (by decide : (0 : Fin 5) ≠ 1) z₂]; exact hLeZ2
      · rw [h5Decomposition_dcLt_holds (by decide : (2 : Fin 5) ≠ 1) hrPr.pos]; exact hsr
      · rw [h5Decomposition_dcLt_holds (by decide : (3 : Fin 5) ≠ 2) hsPr.pos]; exact hts
      · rw [h5Decomposition_dcLe_holds (by decide : (3 : Fin 5) ≠ 4) huPr.pos]; exact htu
      · rw [h5Decomposition_dcProdAllGe_holds (by decide : 0 < 5) hLpos (fun i => by fin_cases i; exact hpPr.pos; exact hrPr.pos; exact hsPr.pos; exact htPr.pos; exact huPr.pos), Fin.prod_univ_five]
        exact (Finset.mem_Icc.mp hLU).1
      · rw [h5Decomposition_dcProdAllLe_holds (by decide : 0 < 5) U, Fin.prod_univ_five]; exact (Finset.mem_Icc.mp hLU).2
    · intro t₁ _ t₂ _ heq
      exact Prod.ext (Prod.ext (Prod.ext (Prod.ext (congrFun heq 0) (congrFun heq 1)) (congrFun heq 2)) (congrFun heq 3)) (congrFun heq 4)
    · intro n hn
      obtain ⟨hnPi, hnC⟩ := Finset.mem_filter.mp hn
      have h0 := Finset.mem_filter.mp (Fintype.mem_piFinset.mp hnPi 0)
      have h1 := Finset.mem_filter.mp (Fintype.mem_piFinset.mp hnPi 1)
      have h2 := Finset.mem_filter.mp (Fintype.mem_piFinset.mp hnPi 2)
      have h3 := Finset.mem_filter.mp (Fintype.mem_piFinset.mp hnPi 3)
      have h4 := Finset.mem_filter.mp (Fintype.mem_piFinset.mp hnPi 4)
      have h0LtZ2 : n 0 < Z₂ := by exact_mod_cast (h5Decomposition_dcVarLt_holds (0 : Fin 5) (Z₂ : ℝ) n).mp (hnC _ (by simp only [constraints, List.mem_cons, true_or]))
      have h10 : n 1 < n 0 := (h5Decomposition_dcLt_holds (by decide : (1 : Fin 5) ≠ 0) h0.2.pos).mp (hnC _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
      have hPR2 : (n 0 : ℝ) * (n 1 : ℝ) ^ 2 ≤ x := (h5Decomposition_dcPR2Le_holds (by decide : (0 : Fin 5) ≠ 1) x n).mp (hnC _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
      have hLeZ2 : (n 0 : ℝ) * (n 1 : ℝ) ≤ z₂ := (h5Decomposition_dcProd2Le_holds (by decide : (0 : Fin 5) ≠ 1) z₂ n).mp (hnC _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
      have h21 : n 2 < n 1 := (h5Decomposition_dcLt_holds (by decide : (2 : Fin 5) ≠ 1) h1.2.pos).mp (hnC _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
      have h32 : n 3 < n 2 := (h5Decomposition_dcLt_holds (by decide : (3 : Fin 5) ≠ 2) h2.2.pos).mp (hnC _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
      have h34 : n 3 ≤ n 4 := (h5Decomposition_dcLe_holds (by decide : (3 : Fin 5) ≠ 4) h4.2.pos).mp (hnC _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
      have hGeL : L ≤ n 0 * n 1 * n 2 * n 3 * n 4 := by
        have := (h5Decomposition_dcProdAllGe_holds (by decide : 0 < 5) hLpos (fun i => by fin_cases i; exact h0.2.pos; exact h1.2.pos; exact h2.2.pos; exact h3.2.pos; exact h4.2.pos)).mp
          (hnC _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
        rwa [Fin.prod_univ_five] at this
      have hLeU : n 0 * n 1 * n 2 * n 3 * n 4 ≤ U := by
        have := (h5Decomposition_dcProdAllLe_holds (by decide : 0 < 5) U n).mp (hnC _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
        rwa [Fin.prod_univ_five] at this
      refine ⟨((((n 0, n 1), n 2), n 3), n 4), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp h0.1).1, h0LtZ2⟩, h0.2⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp h1.1).1, h10.trans h0LtZ2⟩, h1.2⟩⟩, h10, hPR2⟩, hLeZ2⟩,
         Finset.mem_filter.mpr ⟨h2.1, h2.2⟩⟩, Finset.mem_filter.mpr ⟨h3.1, h3.2⟩⟩, Finset.mem_filter.mpr ⟨h4.1, h4.2⟩⟩,
        h21, h32, h34, Finset.mem_Icc.mpr ⟨hGeL, hLeU⟩⟩, ?_⟩
      ext i; fin_cases i <;> rfl
    · intro tup _; simp [Fin.prod_univ_five]
  simp_rw [hRewrite]
  refine h5Decomposition_dec_prime_tuple_dyadic_le hx16 hCboxPos.le (fun _ => hP.hz1_ge1) ?_ ?_
  · intro k P ⟨n₀, hn0Box, hn0Pr, _, hn0C⟩
    have hPz1 : ∀ i : Fin 5, z1Param x ε ≤ P i := fun i => le_mul_of_one_le_left (by linarith only [hP.hz1_ge1]) (one_le_pow₀ (by norm_num))
    have hP1 : ∀ i : Fin 5, 1 ≤ P i := fun i => hP.hz1_ge1.trans (hPz1 i)
    have hProdL : L ≤ ∏ i : Fin 5, n₀ i :=
      (h5Decomposition_dcProdAllGe_holds (by decide : 0 < 5) hLpos (fun i => (hn0Pr i).pos)).mp (hn0C _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
    have hProdU : (∏ i : Fin 5, n₀ i) ≤ U :=
      (h5Decomposition_dcProdAllLe_holds (by decide : 0 < 5) U n₀).mp (hn0C _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
    obtain ⟨_, hProdLo', hProdHi'⟩ := h5Decomposition_dec_prime_box_prod_bounds hP.hx20 hL hU hP1 hn0Box hProdL hProdU
    have hProdLo : ((1 : ℝ) / 256) * x ≤ ∏ i : Fin 5, P i :=
      (mul_le_mul_of_nonneg_right (by norm_num : ((1 : ℝ) / 256) ≤ 1 / (4 * (2 : ℝ) ^ 5)) hxPos.le).trans hProdLo'
    exact h5p x Q₁ Q₂ P constraints hx16 hReg hQlo2 hPz1 hProdLo (by simpa only [one_mul] using hProdHi') hWsum
  · intro n hnPr hnC i
    have hProdU : (∏ j : Fin 5, n j) ≤ U :=
      (h5Decomposition_dcProdAllLe_holds (by decide : 0 < 5) U n).mp (hnC _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
    have hDvd : n i ∣ ∏ j : Fin 5, n j := Finset.dvd_prod_of_mem n (Finset.mem_univ i)
    exact (Nat.le_of_dvd (Finset.prod_pos fun j _ => (hnPr j).pos) hDvd).trans (hProdU.trans hU)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma dec_leaf_Case1_J6
    {a : ℤ} (ha : a ≠ 0) {ε A : ℝ} (hε : 0 < ε) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x Q₁ Q₂ : ℝ) (L U : ℕ), h5Decomposition_DecCutoffProps x ε →
        MaynardModuliRegion x ε Q₁ Q₂ →
        x ^ ((1 : ℝ) / 2 - internalEps ε / 20) ≤ Q₁ * Q₂ →
        ⌊x / 2⌋₊ ≤ L → U ≤ ⌊x⌋₊ →
        let z₂ : ℝ := x ^ ((3 : ℝ) / 7 + (2 : ℝ) / 5 * internalEps ε)
        let Z₁ : ℕ := ⌊z1Param x ε⌋₊ + 1
        let Z₂ : ℕ := ⌊z₂⌋₊ + 1
        let P_mid := (Finset.Ico Z₁ Z₂).filter Nat.Prime
        let PR := (P_mid ×ˢ P_mid).filter (fun pr => pr.2 < pr.1 ∧ (pr.1 : ℝ) * (pr.2 : ℝ) ^ 2 ≤ x)
        let PR₁ := PR.filter (fun pr => (pr.1 : ℝ) * (pr.2 : ℝ) ≤ z₂)
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ pr ∈ PR₁, ∑ s ∈ (Finset.Ico Z₁ pr.2).filter Nat.Prime, ∑ t ∈ (Finset.Ico Z₁ s).filter Nat.Prime,
                ∑ u ∈ (Finset.Icc t U).filter Nat.Prime, ∑ v ∈ (Finset.Icc u U).filter Nat.Prime,
                  if pr.1 * pr.2 * s * t * (u * v) ∈ Finset.Icc L U then apWeightC a (q₁ * q₂) (pr.1 * pr.2 * s * t * (u * v)) else 0‖ ≤
          C * x / (Real.log x) ^ A := by
  obtain ⟨hε1Pos, _, _⟩ := internalEps_props hε
  obtain ⟨C_box, hCboxPos, h6p⟩ := fourPrimes_prime_box_of_engines ha 6 500 (by norm_num)
    hε (A := A + ((6 : ℕ) : ℝ)) (c₁ := (1 : ℝ) / 256) (c₂ := 1) (by positivity) (by norm_num) (by norm_num)
  refine ⟨(4 : ℝ) ^ 6 * C_box, by positivity, fun x Q₁ Q₂ L U hP hReg hQlo hL hU => ?_⟩
  intro z₂ Z₁ Z₂ P_mid PR PR₁
  have hx16 : 16 ≤ x := by linarith only [hP.hx20]
  have hxPos : 0 < x := by linarith only [hP.hx20]
  have hQlo2 : x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂ :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Pos])).trans hQlo
  have hLpos : 0 < L := by have : 1 ≤ ⌊x / 2⌋₊ := Nat.le_floor (by linarith only [hP.hx20]); omega
  let z : Fin 6 → ℝ := fun _ => z1Param x ε
  let constraints : List (MonomialConstraint 6) :=
    [h5Decomposition_dcVarLt (0 : Fin 6) (Z₂ : ℝ), h5Decomposition_dcLt (by decide : (1 : Fin 6) ≠ 0),
     h5Decomposition_dcPR2Le (by decide : (0 : Fin 6) ≠ 1) x, h5Decomposition_dcProd2Le (by decide : (0 : Fin 6) ≠ 1) z₂,
     h5Decomposition_dcLt (by decide : (2 : Fin 6) ≠ 1), h5Decomposition_dcLt (by decide : (3 : Fin 6) ≠ 2),
     h5Decomposition_dcLe (by decide : (3 : Fin 6) ≠ 4), h5Decomposition_dcLe (by decide : (4 : Fin 6) ≠ 5),
     h5Decomposition_dcProdAllGe (by decide : 0 < 6) L, h5Decomposition_dcProdAllLe (by decide : 0 < 6) U]
  have hWsum : (constraints.map MonomialConstraint.sepWidth).sum ≤ 500 := by
    simp only [constraints, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have h1 := h5Decomposition_dcVarLt_sepWidth (0 : Fin 6) (Z₂ : ℝ)
    have h2 := h5Decomposition_dcLt_sepWidth (by decide : (1 : Fin 6) ≠ 0)
    have h3 := h5Decomposition_dcPR2Le_sepWidth (by decide : (0 : Fin 6) ≠ 1) x
    have h4 := h5Decomposition_dcProd2Le_sepWidth (by decide : (0 : Fin 6) ≠ 1) z₂
    have h5 := h5Decomposition_dcLt_sepWidth (by decide : (2 : Fin 6) ≠ 1)
    have h6 := h5Decomposition_dcLt_sepWidth (by decide : (3 : Fin 6) ≠ 2)
    have h7 := h5Decomposition_dcLe_sepWidth (by decide : (3 : Fin 6) ≠ 4)
    have h8 := h5Decomposition_dcLe_sepWidth (by decide : (4 : Fin 6) ≠ 5)
    have h9 := h5Decomposition_dcProdAllGe_sepWidth (by decide : 0 < 6) L
    have h10 := h5Decomposition_dcProdAllLe_sepWidth (by decide : 0 < 6) U
    omega
  have hRewrite : ∀ q : ℕ,
      (∑ pr ∈ PR₁, ∑ s ∈ (Finset.Ico Z₁ pr.2).filter Nat.Prime, ∑ t ∈ (Finset.Ico Z₁ s).filter Nat.Prime,
          ∑ u ∈ (Finset.Icc t U).filter Nat.Prime, ∑ v ∈ (Finset.Icc u U).filter Nat.Prime,
            if pr.1 * pr.2 * s * t * (u * v) ∈ Finset.Icc L U then apWeightC a q (pr.1 * pr.2 * s * t * (u * v)) else 0) =
      ∑ n ∈ (Fintype.piFinset fun i : Fin 6 => (Finset.Icc (⌊z i⌋₊ + 1) ⌊x⌋₊).filter Nat.Prime).filter
          (fun n => ∀ c ∈ constraints, c.holds n),
        apWeightC a q (∏ i : Fin 6, n i) := fun q => by
    let Pset := (Finset.Icc Z₁ ⌊x⌋₊).filter Nat.Prime
    have hFlat : (∑ pr ∈ PR₁, ∑ s ∈ (Finset.Ico Z₁ pr.2).filter Nat.Prime, ∑ t ∈ (Finset.Ico Z₁ s).filter Nat.Prime,
            ∑ u ∈ (Finset.Icc t U).filter Nat.Prime, ∑ v ∈ (Finset.Icc u U).filter Nat.Prime,
              if pr.1 * pr.2 * s * t * (u * v) ∈ Finset.Icc L U then apWeightC a q (pr.1 * pr.2 * s * t * (u * v)) else 0) =
        ∑ tup ∈ ((((PR₁ ×ˢ Pset) ×ˢ Pset) ×ˢ Pset) ×ˢ Pset).filter
          (fun tup => tup.1.1.1.2 < tup.1.1.1.1.2 ∧ tup.1.1.2 < tup.1.1.1.2 ∧ tup.1.1.2 ≤ tup.1.2 ∧ tup.1.2 ≤ tup.2 ∧
            tup.1.1.1.1.1 * tup.1.1.1.1.2 * tup.1.1.1.2 * tup.1.1.2 * tup.1.2 * tup.2 ∈ Finset.Icc L U),
          apWeightC a q (tup.1.1.1.1.1 * tup.1.1.1.1.2 * tup.1.1.1.2 * tup.1.1.2 * tup.1.2 * tup.2) := by
      symm; rw [Finset.sum_filter, Finset.sum_product, Finset.sum_product, Finset.sum_product, Finset.sum_product]; symm
      refine Finset.sum_congr rfl fun pr hpr => ?_
      have hMidP := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hpr).1).1
      have hrLeX : pr.2 ≤ ⌊x⌋₊ := (Finset.mem_Ico.mp (Finset.mem_filter.mp hMidP.2).1).2.le.trans hP.hZ2_le_x
      have hpr1 : 1 ≤ pr.1 * pr.2 := Nat.mul_pos (Finset.mem_filter.mp hMidP.1).2.pos (Finset.mem_filter.mp hMidP.2).2.pos
      have hSubS : (Finset.Ico Z₁ pr.2).filter Nat.Prime ⊆ Pset := fun s hs => by
        obtain ⟨hsI, hsPr⟩ := Finset.mem_filter.mp hs
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hsI).1, (Finset.mem_Ico.mp hsI).2.le.trans hrLeX⟩, hsPr⟩
      rw [← Finset.sum_subset hSubS]
      · refine Finset.sum_congr rfl fun s hs => ?_
        obtain ⟨hsI, hsPr⟩ := Finset.mem_filter.mp hs
        have hsr : s < pr.2 := (Finset.mem_Ico.mp hsI).2
        have hsLeX : s ≤ ⌊x⌋₊ := hsr.le.trans hrLeX
        have hSubT : (Finset.Ico Z₁ s).filter Nat.Prime ⊆ Pset := fun t ht => by
          obtain ⟨htI, htPr⟩ := Finset.mem_filter.mp ht
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp htI).1, (Finset.mem_Ico.mp htI).2.le.trans hsLeX⟩, htPr⟩
        rw [← Finset.sum_subset hSubT]
        · refine Finset.sum_congr rfl fun t ht => ?_
          obtain ⟨htI, htPr⟩ := Finset.mem_filter.mp ht
          have hts : t < s := (Finset.mem_Ico.mp htI).2
          have htZ1 : Z₁ ≤ t := (Finset.mem_Ico.mp htI).1
          have hSubU : (Finset.Icc t U).filter Nat.Prime ⊆ Pset := fun u hu => by
            obtain ⟨huI, huPr⟩ := Finset.mem_filter.mp hu
            exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨htZ1.trans (Finset.mem_Icc.mp huI).1, (Finset.mem_Icc.mp huI).2.trans hU⟩, huPr⟩
          rw [← Finset.sum_subset hSubU]
          · refine Finset.sum_congr rfl fun u hu => ?_
            obtain ⟨huI, huPr⟩ := Finset.mem_filter.mp hu
            have htu : t ≤ u := (Finset.mem_Icc.mp huI).1
            have huZ1 : Z₁ ≤ u := htZ1.trans htu
            have hSubV : (Finset.Icc u U).filter Nat.Prime ⊆ Pset := fun v hv => by
              obtain ⟨hvI, hvPr⟩ := Finset.mem_filter.mp hv
              exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨huZ1.trans (Finset.mem_Icc.mp hvI).1, (Finset.mem_Icc.mp hvI).2.trans hU⟩, hvPr⟩
            rw [← Finset.sum_subset hSubV]
            · refine Finset.sum_congr rfl fun v hv => ?_
              have huv : u ≤ v := (Finset.mem_Icc.mp (Finset.mem_filter.mp hv).1).1
              rw [show pr.1 * pr.2 * s * t * (u * v) = pr.1 * pr.2 * s * t * u * v by ring]
              simp only [hsr, hts, htu, huv, true_and]
            · intro v hv hnot; have hvPr := (Finset.mem_filter.mp hv).2
              by_cases hc : s < pr.2 ∧ t < s ∧ t ≤ u ∧ u ≤ v ∧ pr.1 * pr.2 * s * t * u * v ∈ Finset.Icc L U
              · exfalso; apply hnot
                have hvU : v ≤ U := (Nat.le_mul_of_pos_left v (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hpr1 hsPr.pos) htPr.pos) huPr.pos)).trans (Finset.mem_Icc.mp hc.2.2.2.2).2
                exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hc.2.2.2.1, hvU⟩, hvPr⟩
              · simp only [hc, ↓reduceIte]
          · intro u hu hnot; have huPr := (Finset.mem_filter.mp hu).2
            refine Finset.sum_eq_zero fun v hv => ?_
            have hvPr := (Finset.mem_filter.mp hv).2
            by_cases hc : s < pr.2 ∧ t < s ∧ t ≤ u ∧ u ≤ v ∧ pr.1 * pr.2 * s * t * u * v ∈ Finset.Icc L U
            · exfalso; apply hnot
              have huU : u ≤ U := (Nat.le_mul_of_pos_right u hvPr.pos).trans ((Nat.le_mul_of_pos_left (u * v) (Nat.mul_pos (Nat.mul_pos hpr1 hsPr.pos) htPr.pos)).trans (by
                rw [show pr.1 * pr.2 * s * t * (u * v) = pr.1 * pr.2 * s * t * u * v by ring]; exact (Finset.mem_Icc.mp hc.2.2.2.2).2))
              exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hc.2.2.1, huU⟩, huPr⟩
            · simp only [hc, ↓reduceIte]
        · intro t ht hnot; obtain ⟨htI, htPr⟩ := Finset.mem_filter.mp ht
          refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
          by_cases hc : s < pr.2 ∧ t < s ∧ t ≤ u ∧ u ≤ v ∧ pr.1 * pr.2 * s * t * u * v ∈ Finset.Icc L U
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp htI).1, hc.2.1⟩, htPr⟩) hnot
          · simp only [hc, ↓reduceIte]
      · intro s hs hnot; obtain ⟨hsI, hsPr⟩ := Finset.mem_filter.mp hs
        refine Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
        by_cases hc : s < pr.2 ∧ t < s ∧ t ≤ u ∧ u ≤ v ∧ pr.1 * pr.2 * s * t * u * v ∈ Finset.Icc L U
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp hsI).1, hc.1⟩, hsPr⟩) hnot
        · simp only [hc, ↓reduceIte]
    rw [hFlat]
    refine Finset.sum_nbij (fun tup => ![tup.1.1.1.1.1, tup.1.1.1.1.2, tup.1.1.1.2, tup.1.1.2, tup.1.2, tup.2]) ?_ ?_ ?_ ?_
    · intro tup htup
      obtain ⟨htP, hsr, hts, htu, huv, hLU⟩ := Finset.mem_filter.mp htup
      obtain ⟨ht1, htV⟩ := Finset.mem_product.mp htP
      obtain ⟨ht2, htU⟩ := Finset.mem_product.mp ht1
      obtain ⟨ht3, htT⟩ := Finset.mem_product.mp ht2
      obtain ⟨htPR1, htS⟩ := Finset.mem_product.mp ht3
      obtain ⟨htPR, hLeZ2⟩ := Finset.mem_filter.mp htPR1
      obtain ⟨hMidP, hrLtP, hPR2⟩ := Finset.mem_filter.mp htPR
      obtain ⟨hpM, hrM⟩ := Finset.mem_product.mp hMidP
      obtain ⟨hpIco, hpPr⟩ := Finset.mem_filter.mp hpM
      obtain ⟨hrIco, hrPr⟩ := Finset.mem_filter.mp hrM
      obtain ⟨hsIcc, hsPr⟩ := Finset.mem_filter.mp htS
      obtain ⟨htIcc, htPr⟩ := Finset.mem_filter.mp htT
      obtain ⟨huIcc, huPr⟩ := Finset.mem_filter.mp htU
      obtain ⟨hvIcc, hvPr⟩ := Finset.mem_filter.mp htV
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => by
          fin_cases i
          · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hpIco).1, (Finset.mem_Ico.mp hpIco).2.le.trans hP.hZ2_le_x⟩, hpPr⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hrIco).1, (Finset.mem_Ico.mp hrIco).2.le.trans hP.hZ2_le_x⟩, hrPr⟩
          · exact Finset.mem_filter.mpr ⟨hsIcc, hsPr⟩
          · exact Finset.mem_filter.mpr ⟨htIcc, htPr⟩
          · exact Finset.mem_filter.mpr ⟨huIcc, huPr⟩
          · exact Finset.mem_filter.mpr ⟨hvIcc, hvPr⟩, ?_⟩
      intro c hc; simp only [constraints, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [h5Decomposition_dcVarLt_holds]; exact_mod_cast (Finset.mem_Ico.mp hpIco).2
      · rw [h5Decomposition_dcLt_holds (by decide : (1 : Fin 6) ≠ 0) hpPr.pos]; exact hrLtP
      · rw [h5Decomposition_dcPR2Le_holds (by decide : (0 : Fin 6) ≠ 1) x]; exact hPR2
      · rw [h5Decomposition_dcProd2Le_holds (by decide : (0 : Fin 6) ≠ 1) z₂]; exact hLeZ2
      · rw [h5Decomposition_dcLt_holds (by decide : (2 : Fin 6) ≠ 1) hrPr.pos]; exact hsr
      · rw [h5Decomposition_dcLt_holds (by decide : (3 : Fin 6) ≠ 2) hsPr.pos]; exact hts
      · rw [h5Decomposition_dcLe_holds (by decide : (3 : Fin 6) ≠ 4) huPr.pos]; exact htu
      · rw [h5Decomposition_dcLe_holds (by decide : (4 : Fin 6) ≠ 5) hvPr.pos]; exact huv
      · rw [h5Decomposition_dcProdAllGe_holds (by decide : 0 < 6) hLpos (fun i => by fin_cases i; exact hpPr.pos; exact hrPr.pos; exact hsPr.pos; exact htPr.pos; exact huPr.pos; exact hvPr.pos), Fin.prod_univ_six]
        exact (Finset.mem_Icc.mp hLU).1
      · rw [h5Decomposition_dcProdAllLe_holds (by decide : 0 < 6) U, Fin.prod_univ_six]; exact (Finset.mem_Icc.mp hLU).2
    · intro t₁ _ t₂ _ heq
      exact Prod.ext (Prod.ext (Prod.ext (Prod.ext (Prod.ext (congrFun heq 0) (congrFun heq 1)) (congrFun heq 2)) (congrFun heq 3)) (congrFun heq 4)) (congrFun heq 5)
    · intro n hn
      obtain ⟨hnPi, hnC⟩ := Finset.mem_filter.mp hn
      have h0 := Finset.mem_filter.mp (Fintype.mem_piFinset.mp hnPi 0)
      have h1 := Finset.mem_filter.mp (Fintype.mem_piFinset.mp hnPi 1)
      have h2 := Finset.mem_filter.mp (Fintype.mem_piFinset.mp hnPi 2)
      have h3 := Finset.mem_filter.mp (Fintype.mem_piFinset.mp hnPi 3)
      have h4 := Finset.mem_filter.mp (Fintype.mem_piFinset.mp hnPi 4)
      have h5 := Finset.mem_filter.mp (Fintype.mem_piFinset.mp hnPi 5)
      have h0LtZ2 : n 0 < Z₂ := by exact_mod_cast (h5Decomposition_dcVarLt_holds (0 : Fin 6) (Z₂ : ℝ) n).mp (hnC _ (by simp only [constraints, List.mem_cons, true_or]))
      have h10 : n 1 < n 0 := (h5Decomposition_dcLt_holds (by decide : (1 : Fin 6) ≠ 0) h0.2.pos).mp (hnC _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
      have hPR2 : (n 0 : ℝ) * (n 1 : ℝ) ^ 2 ≤ x := (h5Decomposition_dcPR2Le_holds (by decide : (0 : Fin 6) ≠ 1) x n).mp (hnC _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
      have hLeZ2 : (n 0 : ℝ) * (n 1 : ℝ) ≤ z₂ := (h5Decomposition_dcProd2Le_holds (by decide : (0 : Fin 6) ≠ 1) z₂ n).mp (hnC _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
      have h21 : n 2 < n 1 := (h5Decomposition_dcLt_holds (by decide : (2 : Fin 6) ≠ 1) h1.2.pos).mp (hnC _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
      have h32 : n 3 < n 2 := (h5Decomposition_dcLt_holds (by decide : (3 : Fin 6) ≠ 2) h2.2.pos).mp (hnC _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
      have h34 : n 3 ≤ n 4 := (h5Decomposition_dcLe_holds (by decide : (3 : Fin 6) ≠ 4) h4.2.pos).mp (hnC _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
      have h45 : n 4 ≤ n 5 := (h5Decomposition_dcLe_holds (by decide : (4 : Fin 6) ≠ 5) h5.2.pos).mp (hnC _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
      have hGeL : L ≤ n 0 * n 1 * n 2 * n 3 * n 4 * n 5 := by
        have := (h5Decomposition_dcProdAllGe_holds (by decide : 0 < 6) hLpos (fun i => by fin_cases i; exact h0.2.pos; exact h1.2.pos; exact h2.2.pos; exact h3.2.pos; exact h4.2.pos; exact h5.2.pos)).mp
          (hnC _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
        rwa [Fin.prod_univ_six] at this
      have hLeU : n 0 * n 1 * n 2 * n 3 * n 4 * n 5 ≤ U := by
        have := (h5Decomposition_dcProdAllLe_holds (by decide : 0 < 6) U n).mp (hnC _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
        rwa [Fin.prod_univ_six] at this
      refine ⟨(((((n 0, n 1), n 2), n 3), n 4), n 5), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp h0.1).1, h0LtZ2⟩, h0.2⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp h1.1).1, h10.trans h0LtZ2⟩, h1.2⟩⟩, h10, hPR2⟩, hLeZ2⟩,
         Finset.mem_filter.mpr ⟨h2.1, h2.2⟩⟩, Finset.mem_filter.mpr ⟨h3.1, h3.2⟩⟩, Finset.mem_filter.mpr ⟨h4.1, h4.2⟩⟩, Finset.mem_filter.mpr ⟨h5.1, h5.2⟩⟩,
        h21, h32, h34, h45, Finset.mem_Icc.mpr ⟨hGeL, hLeU⟩⟩, ?_⟩
      ext i; fin_cases i <;> rfl
    · intro tup _; simp [Fin.prod_univ_six]
  simp_rw [hRewrite]
  refine h5Decomposition_dec_prime_tuple_dyadic_le hx16 hCboxPos.le (fun _ => hP.hz1_ge1) ?_ ?_
  · intro k P ⟨n₀, hn0Box, hn0Pr, _, hn0C⟩
    have hPz1 : ∀ i : Fin 6, z1Param x ε ≤ P i := fun i => le_mul_of_one_le_left (by linarith only [hP.hz1_ge1]) (one_le_pow₀ (by norm_num))
    have hP1 : ∀ i : Fin 6, 1 ≤ P i := fun i => hP.hz1_ge1.trans (hPz1 i)
    have hProdL : L ≤ ∏ i : Fin 6, n₀ i :=
      (h5Decomposition_dcProdAllGe_holds (by decide : 0 < 6) hLpos (fun i => (hn0Pr i).pos)).mp (hn0C _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
    have hProdU : (∏ i : Fin 6, n₀ i) ≤ U :=
      (h5Decomposition_dcProdAllLe_holds (by decide : 0 < 6) U n₀).mp (hn0C _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
    obtain ⟨_, hProdLo', hProdHi'⟩ := h5Decomposition_dec_prime_box_prod_bounds hP.hx20 hL hU hP1 hn0Box hProdL hProdU
    have hProdLo : ((1 : ℝ) / 256) * x ≤ ∏ i : Fin 6, P i :=
      (mul_le_mul_of_nonneg_right (by norm_num : ((1 : ℝ) / 256) ≤ 1 / (4 * (2 : ℝ) ^ 6)) hxPos.le).trans hProdLo'
    exact h6p x Q₁ Q₂ P constraints hx16 hReg hQlo2 hPz1 hProdLo (by simpa only [one_mul] using hProdHi') hWsum
  · intro n hnPr hnC i
    have hProdU : (∏ j : Fin 6, n j) ≤ U :=
      (h5Decomposition_dcProdAllLe_holds (by decide : 0 < 6) U n).mp (hnC _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
    have hDvd : n i ∣ ∏ j : Fin 6, n j := Finset.dvd_prod_of_mem n (Finset.mem_univ i)
    exact (Nat.le_of_dvd (Finset.prod_pos fun j _ => (hnPr j).pos) hDvd).trans (hProdU.trans hU)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma dec_leaf_Case1_fourPrimes56
    {a : ℤ} (ha : a ≠ 0) {ε A : ℝ} (hε : 0 < ε) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x Q₁ Q₂ : ℝ) (L U : ℕ), h5Decomposition_DecCutoffProps x ε →
        MaynardModuliRegion x ε Q₁ Q₂ →
        x ^ ((1 : ℝ) / 2 - internalEps ε / 20) ≤ Q₁ * Q₂ →
        ⌊x / 2⌋₊ ≤ L → U ≤ ⌊x⌋₊ →
        let z₂ : ℝ := x ^ ((3 : ℝ) / 7 + (2 : ℝ) / 5 * internalEps ε)
        let Z₁ : ℕ := ⌊z1Param x ε⌋₊ + 1
        let Z₂ : ℕ := ⌊z₂⌋₊ + 1
        let P_mid := (Finset.Ico Z₁ Z₂).filter Nat.Prime
        let PR := (P_mid ×ˢ P_mid).filter (fun pr => pr.2 < pr.1 ∧ (pr.1 : ℝ) * (pr.2 : ℝ) ^ 2 ≤ x)
        let PR₁ := PR.filter (fun pr => (pr.1 : ℝ) * (pr.2 : ℝ) ≤ z₂)
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ pr ∈ PR₁, ∑ s ∈ (Finset.Ico Z₁ pr.2).filter Nat.Prime, ∑ t ∈ (Finset.Ico Z₁ s).filter Nat.Prime,
                sieveSGe L U (pr.1 * pr.2 * s * t) t (apWeightC a (q₁ * q₂))‖ ≤
          C * x / (Real.log x) ^ A := by
  obtain ⟨C5, hC5, hJ5⟩ := dec_leaf_Case1_J5 ha hε hA
  obtain ⟨C6, hC6, hJ6⟩ := dec_leaf_Case1_J6 ha hε hA
  refine ⟨C5 + C6, by positivity, fun x Q₁ Q₂ L U hP hReg hQlo hL hU => ?_⟩
  intro z₂ Z₁ Z₂ P_mid PR PR₁
  have hxPos : 0 < x := by linarith only [hP.hx20]
  have hLgtQtr : x / 4 ≤ (L : ℝ) := by
    have h1 : x / 2 - 1 < (⌊x / 2⌋₊ : ℝ) := by linarith only [Nat.lt_floor_add_one (x / 2)]
    linarith only [h1, (Nat.cast_le.mpr hL : (⌊x / 2⌋₊ : ℝ) ≤ (L : ℝ)), hP.hx20]
  have hUleX : (U : ℝ) ≤ x := (Nat.cast_le.mpr hU).trans (Nat.floor_le hxPos.le)
  have hSplit : ∀ q : ℕ,
      (∑ pr ∈ PR₁, ∑ s ∈ (Finset.Ico Z₁ pr.2).filter Nat.Prime, ∑ t ∈ (Finset.Ico Z₁ s).filter Nat.Prime,
          sieveSGe L U (pr.1 * pr.2 * s * t) t (apWeightC a q)) =
      (∑ pr ∈ PR₁, ∑ s ∈ (Finset.Ico Z₁ pr.2).filter Nat.Prime, ∑ t ∈ (Finset.Ico Z₁ s).filter Nat.Prime,
          ∑ u ∈ (Finset.Icc t U).filter Nat.Prime,
            if pr.1 * pr.2 * s * t * u ∈ Finset.Icc L U then apWeightC a q (pr.1 * pr.2 * s * t * u) else 0) +
      (∑ pr ∈ PR₁, ∑ s ∈ (Finset.Ico Z₁ pr.2).filter Nat.Prime, ∑ t ∈ (Finset.Ico Z₁ s).filter Nat.Prime,
          ∑ u ∈ (Finset.Icc t U).filter Nat.Prime, ∑ v ∈ (Finset.Icc u U).filter Nat.Prime,
            if pr.1 * pr.2 * s * t * (u * v) ∈ Finset.Icc L U then apWeightC a q (pr.1 * pr.2 * s * t * (u * v)) else 0) := fun q => by
    have hEach : ∀ pr ∈ PR₁, ∀ s ∈ (Finset.Ico Z₁ pr.2).filter Nat.Prime, ∀ t ∈ (Finset.Ico Z₁ s).filter Nat.Prime,
        sieveSGe L U (pr.1 * pr.2 * s * t) t (apWeightC a q) =
        (∑ u ∈ (Finset.Icc t U).filter Nat.Prime, if pr.1 * pr.2 * s * t * u ∈ Finset.Icc L U then apWeightC a q (pr.1 * pr.2 * s * t * u) else 0) +
        (∑ u ∈ (Finset.Icc t U).filter Nat.Prime, ∑ v ∈ (Finset.Icc u U).filter Nat.Prime,
            if pr.1 * pr.2 * s * t * (u * v) ∈ Finset.Icc L U then apWeightC a q (pr.1 * pr.2 * s * t * (u * v)) else 0) := fun pr hpr s hs t ht => by
      obtain ⟨hPR, hLeZ2⟩ := Finset.mem_filter.mp hpr
      obtain ⟨hMidP, hrLtP, _⟩ := Finset.mem_filter.mp hPR
      obtain ⟨hpM, hrM⟩ := Finset.mem_product.mp hMidP
      obtain ⟨hpIco, hpPr⟩ := Finset.mem_filter.mp hpM
      obtain ⟨hrIco, hrPr⟩ := Finset.mem_filter.mp hrM
      obtain ⟨hsIco, hsPr⟩ := Finset.mem_filter.mp hs
      obtain ⟨htIco, htPr⟩ := Finset.mem_filter.mp ht
      have hPRSTLtL : pr.1 * pr.2 * s * t < L := by
        have h1 : ((pr.1 * pr.2 * s * t : ℕ) : ℝ) < (L : ℝ) := by
          push_cast
          have hst : (s : ℝ) * (t : ℝ) ≤ z₂ := by
            have hleS : (s : ℝ) ≤ (pr.1 : ℝ) := Nat.cast_le.mpr ((Finset.mem_Ico.mp hsIco).2.trans hrLtP).le
            have hleT : (t : ℝ) ≤ (pr.2 : ℝ) := Nat.cast_le.mpr ((Finset.mem_Ico.mp htIco).2.trans (Finset.mem_Ico.mp hsIco).2).le
            exact (mul_le_mul hleS hleT (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans hLeZ2
          have hsq : ((pr.1 : ℝ) * (pr.2 : ℝ)) * ((s : ℝ) * (t : ℝ)) ≤ z₂ ^ 2 := by
            rw [sq]; exact mul_le_mul hLeZ2 hst (by positivity) (by linarith only [hP.hz2_ge1])
          rw [show (pr.1 : ℝ) * (pr.2 : ℝ) * (s : ℝ) * (t : ℝ) = ((pr.1 : ℝ) * (pr.2 : ℝ)) * ((s : ℝ) * (t : ℝ)) by ring]
          exact (hsq.trans_lt hP.hz2_sq_lt_qtr).trans_le hLgtQtr
        exact_mod_cast h1
      have hGtZ1 : ∀ m : ℕ, Z₁ ≤ m → z1Param x ε < (m : ℝ) := fun m hm => by
        have h1 : (⌊z1Param x ε⌋₊ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm
        linarith only [h1, Nat.lt_floor_add_one (z1Param x ε)]
      have hp1z := hGtZ1 pr.1 (Finset.mem_Ico.mp hpIco).1
      have hr1z := hGtZ1 pr.2 (Finset.mem_Ico.mp hrIco).1
      have hs1z := hGtZ1 s (Finset.mem_Ico.mp hsIco).1
      have ht1z := hGtZ1 t (Finset.mem_Ico.mp htIco).1
      have hULt : U < pr.1 * pr.2 * s * t * t ^ 3 := by
        have hz1nn : 0 ≤ z1Param x ε := by linarith only [hP.hz1_ge1]
        have h1 : (U : ℝ) < ((pr.1 * pr.2 * s * t * t ^ 3 : ℕ) : ℝ) := by
          push_cast
          have hpr : (z1Param x ε) * (z1Param x ε) < (pr.1 : ℝ) * (pr.2 : ℝ) := mul_lt_mul'' hp1z hr1z hz1nn hz1nn
          have hst : (z1Param x ε) * (z1Param x ε) < (s : ℝ) * (t : ℝ) := mul_lt_mul'' hs1z ht1z hz1nn hz1nn
          have h4 : (z1Param x ε) ^ 4 < ((pr.1 : ℝ) * (pr.2 : ℝ)) * ((s : ℝ) * (t : ℝ)) := by
            have := mul_lt_mul'' hpr hst (by positivity) (by positivity)
            linarith only [this, show (z1Param x ε) * (z1Param x ε) * ((z1Param x ε) * (z1Param x ε)) = (z1Param x ε) ^ 4 by ring]
          have h3 : (z1Param x ε) ^ 3 < (t : ℝ) ^ 3 := pow_lt_pow_left₀ ht1z hz1nn (by norm_num)
          have h7 : (z1Param x ε) ^ 7 < (pr.1 : ℝ) * (pr.2 : ℝ) * (s : ℝ) * (t : ℝ) * (t : ℝ) ^ 3 := by
            have := mul_lt_mul'' h4 h3 (by positivity) (by positivity)
            linarith only [this, show (z1Param x ε) ^ 4 * (z1Param x ε) ^ 3 = (z1Param x ε) ^ 7 by ring,
              show ((pr.1 : ℝ) * (pr.2 : ℝ)) * ((s : ℝ) * (t : ℝ)) * (t : ℝ) ^ 3 = (pr.1 : ℝ) * (pr.2 : ℝ) * (s : ℝ) * (t : ℝ) * (t : ℝ) ^ 3 by ring]
          exact hUleX.trans_lt (hP.hx_lt_z1_7.trans h7)
        exact_mod_cast h1
      exact h5Decomposition_sieveSGe_eq_one_or_two_primes (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hpPr.pos hrPr.pos) hsPr.pos) htPr.pos)
        htPr.two_le hPRSTLtL hULt (apWeightC a q)
    rw [Finset.sum_congr rfl fun pr hpr => Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl (hEach pr hpr s hs)]
    simp only [Finset.sum_add_distrib]
  have hTri : (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ pr ∈ PR₁, ∑ s ∈ (Finset.Ico Z₁ pr.2).filter Nat.Prime, ∑ t ∈ (Finset.Ico Z₁ s).filter Nat.Prime,
              sieveSGe L U (pr.1 * pr.2 * s * t) t (apWeightC a (q₁ * q₂))‖) ≤
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ pr ∈ PR₁, ∑ s ∈ (Finset.Ico Z₁ pr.2).filter Nat.Prime, ∑ t ∈ (Finset.Ico Z₁ s).filter Nat.Prime,
              ∑ u ∈ (Finset.Icc t U).filter Nat.Prime,
                if pr.1 * pr.2 * s * t * u ∈ Finset.Icc L U then apWeightC a (q₁ * q₂) (pr.1 * pr.2 * s * t * u) else 0‖) +
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ pr ∈ PR₁, ∑ s ∈ (Finset.Ico Z₁ pr.2).filter Nat.Prime, ∑ t ∈ (Finset.Ico Z₁ s).filter Nat.Prime,
              ∑ u ∈ (Finset.Icc t U).filter Nat.Prime, ∑ v ∈ (Finset.Icc u U).filter Nat.Prime,
                if pr.1 * pr.2 * s * t * (u * v) ∈ Finset.Icc L U then apWeightC a (q₁ * q₂) (pr.1 * pr.2 * s * t * (u * v)) else 0‖) := by
    have hEach : ∀ q : ℕ,
        ‖∑ pr ∈ PR₁, ∑ s ∈ (Finset.Ico Z₁ pr.2).filter Nat.Prime, ∑ t ∈ (Finset.Ico Z₁ s).filter Nat.Prime,
            sieveSGe L U (pr.1 * pr.2 * s * t) t (apWeightC a q)‖ ≤
        ‖∑ pr ∈ PR₁, ∑ s ∈ (Finset.Ico Z₁ pr.2).filter Nat.Prime, ∑ t ∈ (Finset.Ico Z₁ s).filter Nat.Prime,
            ∑ u ∈ (Finset.Icc t U).filter Nat.Prime,
              if pr.1 * pr.2 * s * t * u ∈ Finset.Icc L U then apWeightC a q (pr.1 * pr.2 * s * t * u) else 0‖ +
        ‖∑ pr ∈ PR₁, ∑ s ∈ (Finset.Ico Z₁ pr.2).filter Nat.Prime, ∑ t ∈ (Finset.Ico Z₁ s).filter Nat.Prime,
            ∑ u ∈ (Finset.Icc t U).filter Nat.Prime, ∑ v ∈ (Finset.Icc u U).filter Nat.Prime,
              if pr.1 * pr.2 * s * t * (u * v) ∈ Finset.Icc L U then apWeightC a q (pr.1 * pr.2 * s * t * (u * v)) else 0‖ := fun q => by
      rw [hSplit q]; exact norm_add_le _ _
    have h1 := Finset.sum_le_sum (s := (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs)) fun q₁ _ =>
      Finset.sum_le_sum (s := (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs)) fun q₂ _ => hEach (q₁ * q₂)
    simpa only [Finset.sum_add_distrib] using h1
  have b5 := hJ5 x Q₁ Q₂ L U hP hReg hQlo hL hU
  have b6 := hJ6 x Q₁ Q₂ L U hP hReg hQlo hL hU
  linarith only [hTri, b5, b6,
    show C5 * x / (Real.log x) ^ A + C6 * x / (Real.log x) ^ A = (C5 + C6) * x / (Real.log x) ^ A by ring]

set_option maxHeartbeats 1800000 in
private lemma dec_prime_interval_trivial_le {a : ℤ} {ε A X₀ : ℝ}
    (hε : 0 < ε) (hA : 0 < A) (hX0 : 16 ≤ X₀) :
    ∀ (x Q₁ Q₂ : ℝ) (L U : ℕ),
      16 ≤ x → x ≤ X₀ →
      MaynardModuliRegion x ε Q₁ Q₂ →
      U ≤ ⌊x⌋₊ →
      ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ p ∈ (Finset.Icc L U).filter Nat.Prime, apWeightC a (q₁ * q₂) p‖ ≤
        (8 * X₀ * (Real.log X₀) ^ A) * x / (Real.log x) ^ A := by
  intro x Q₁ Q₂ L U hx16 hxLeX0 hReg hU
  have hxPos : 0 < x := by linarith only [hx16]
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
  have hQ1 : 1 ≤ Q₁ := hReg.1
  have hQ2 : 1 ≤ Q₂ := hReg.2.1
  have hQ12 : Q₁ * Q₂ ≤ X₀ := by
    have hPow19 : (Q₁ * Q₂) ^ 19 ≤ x ^ 19 := by
      have h1 : (Q₁ * Q₂) ^ 19 ≤ Q₁ ^ 20 * Q₂ ^ 19 := by
        have hEq : Q₁ ^ 20 * Q₂ ^ 19 = Q₁ * (Q₁ * Q₂) ^ 19 := by ring
        rw [hEq]; exact le_mul_of_one_le_left (by positivity) hQ1
      have h2 : x ^ (10 - 100 * ε) ≤ x ^ (19 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε])
      have h3 : x ^ (19 : ℝ) = x ^ 19 := by simpa only [Nat.cast_ofNat] using Real.rpow_natCast x 19
      exact h1.trans (hReg.2.2.2.2.le.trans (h2.trans_eq h3))
    have hLeX : Q₁ * Q₂ ≤ x := le_of_pow_le_pow_left₀ (by norm_num) hxPos.le hPow19
    exact hLeX.trans hxLeX0
  have hWle2 : ∀ q p : ℕ, ‖apWeightC a q p‖ ≤ 2 := fun q p => by
    dsimp [apWeightC, apWeightR]; rw [Complex.norm_real]
    have h1 : |if (q : ℤ) ∣ (p : ℤ) - a then (1 : ℝ) else 0| ≤ 1 := by split_ifs <;> norm_num
    have h2 : |if Nat.Coprime p q then (1 : ℝ) / (Nat.totient q : ℝ) else 0| ≤ 1 := by
      split_ifs
      · rw [abs_of_nonneg (by positivity)]
        by_cases hq : q = 0
        · subst hq; simp
        · have hphi : (1 : ℝ) ≤ (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hq)
          exact div_le_one_of_le₀ hphi (by positivity)
      · norm_num
    exact (abs_sub _ _).trans (by linarith only [h1, h2])
  have hInner : ∀ q : ℕ, ‖∑ p ∈ (Finset.Icc L U).filter Nat.Prime, apWeightC a q p‖ ≤ 2 * x := fun q => by
    have hSub : (Finset.Icc L U).filter Nat.Prime ⊆ Finset.Icc 1 ⌊x⌋₊ := fun p hp => by
      obtain ⟨hpI, hpPr⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_Icc.mpr ⟨hpPr.pos, (Finset.mem_Icc.mp hpI).2.trans hU⟩
    have hCard : (((Finset.Icc L U).filter Nat.Prime).card : ℝ) ≤ x :=
      (Nat.cast_le.mpr ((Finset.card_le_card hSub).trans_eq (by simp [Nat.card_Icc]))).trans (Nat.floor_le hxPos.le)
    calc ‖∑ p ∈ (Finset.Icc L U).filter Nat.Prime, apWeightC a q p‖
        ≤ ∑ p ∈ (Finset.Icc L U).filter Nat.Prime, ‖apWeightC a q p‖ := norm_sum_le _ _
      _ ≤ ∑ _p ∈ (Finset.Icc L U).filter Nat.Prime, (2 : ℝ) := Finset.sum_le_sum fun p _ => hWle2 q p
      _ = (((Finset.Icc L U).filter Nat.Prime).card : ℝ) * 2 := by simp
      _ ≤ 2 * x := by linarith only [hCard]
  have hCardQ : ∀ Q : ℝ, 1 ≤ Q → (((dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs)).card : ℝ) ≤ 2 * Q := fun Q hQ => by
    have h1 : ((dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs)).card ≤ ⌊2 * Q⌋₊ :=
      (Finset.card_filter_le _ _).trans (by rw [dyadicIoc, Nat.card_Ioc]; omega)
    exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by linarith only [hQ]))
  have hSumLe : (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ p ∈ (Finset.Icc L U).filter Nat.Prime, apWeightC a (q₁ * q₂) p‖) ≤ 8 * X₀ * x := by
    calc _ ≤ ∑ _q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
              ∑ _q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs), (2 * x) :=
            Finset.sum_le_sum fun q₁ _ => Finset.sum_le_sum fun q₂ _ => hInner (q₁ * q₂)
      _ = (((dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs)).card : ℝ) *
            (((dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs)).card : ℝ) * (2 * x) := by simp [mul_assoc]
      _ ≤ ((2 * Q₁) * (2 * Q₂)) * (2 * x) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (hCardQ Q₁ hQ1) (hCardQ Q₂ hQ2) (Nat.cast_nonneg _) (by linarith only [hQ1])) (by linarith only [hxPos])
      _ = 8 * (Q₁ * Q₂) * x := by ring
      _ ≤ 8 * X₀ * x := by nlinarith only [hQ12, hxPos]
  have hLogRatio : (1 : ℝ) ≤ (Real.log X₀) ^ A / (Real.log x) ^ A := by
    rw [one_le_div (Real.rpow_pos_of_pos hlogPos A)]
    exact Real.rpow_le_rpow hlogPos.le (Real.log_le_log hxPos hxLeX0) hA.le
  calc _ ≤ 8 * X₀ * x := hSumLe
    _ = (8 * X₀ * x) * 1 := (mul_one _).symm
    _ ≤ (8 * X₀ * x) * ((Real.log X₀) ^ A / (Real.log x) ^ A) := mul_le_mul_of_nonneg_left hLogRatio (by positivity)
    _ = (8 * X₀ * (Real.log X₀) ^ A) * x / (Real.log x) ^ A := by ring

private lemma norm_ten_signed_le (t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 : ℂ) :
    ‖t1 - t2 - t3 + t4 + t5 + t6 - t7 + t8 - t9 + t10‖ ≤
      ‖t1‖ + ‖t2‖ + ‖t3‖ + ‖t4‖ + ‖t5‖ + ‖t6‖ + ‖t7‖ + ‖t8‖ + ‖t9‖ + ‖t10‖ := by
  have h1 := norm_add_le (t1 - t2 - t3 + t4 + t5 + t6 - t7 + t8 - t9) t10
  have h2 := norm_sub_le (t1 - t2 - t3 + t4 + t5 + t6 - t7 + t8) t9
  have h3 := norm_add_le (t1 - t2 - t3 + t4 + t5 + t6 - t7) t8
  have h4 := norm_sub_le (t1 - t2 - t3 + t4 + t5 + t6) t7
  have h5 := norm_add_le (t1 - t2 - t3 + t4 + t5) t6
  have h6 := norm_add_le (t1 - t2 - t3 + t4) t5
  have h7 := norm_add_le (t1 - t2 - t3) t4
  have h8 := norm_sub_le (t1 - t2) t3
  have h9 := norm_sub_le t1 t2
  linarith only [h1, h2, h3, h4, h5, h6, h7, h8, h9]

set_option maxHeartbeats 1800000 in
private lemma thm11_prime_interval_large_Q_of_engines
    (hFouvry : PropFouvryHyp) (hSmallDiv : PropSmallDivisorHyp)
    (hTD : TripleDispersion.PropTripleBy true)
    {a : ℤ} (ha : a ≠ 0) {ε A : ℝ} (hε : 0 < ε) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x Q₁ Q₂ : ℝ) (L U : ℕ), 16 ≤ x →
        MaynardModuliRegion x ε Q₁ Q₂ →
        x ^ ((1 : ℝ) / 2 - internalEps ε / 20) ≤ Q₁ * Q₂ →
        ⌊x / 2⌋₊ ≤ L → U ≤ ⌊x⌋₊ →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ p ∈ (Finset.Icc L U).filter Nat.Prime, apWeightC a (q₁ * q₂) p‖ ≤
          C * x / (Real.log x) ^ A := by
  obtain ⟨x_par, hxPar20, hCut⟩ := h5Decomposition_dec_cutoffs_eventually hε
  obtain ⟨C1, hC1, hL1⟩ := h5Decomposition_dec_leaf_L1_sieve0 ha hε hA
  obtain ⟨C2, hC2, hL2⟩ := h5Decomposition_dec_leaf_L2_typeII2 ha hε hA
  obtain ⟨C3, hC3, hL3⟩ := h5Decomposition_dec_leaf_L3_sieve1 ha hε hA
  obtain ⟨C4, hC4, hL4⟩ := dec_leaf_Case2_typeII345 ha hε hA
  obtain ⟨C5, hC5, hL5⟩ := h5Decomposition_dec_leaf_Case4_threePrimes hFouvry hSmallDiv hTD ha hε hA
  obtain ⟨C6, hC6, hL6⟩ := h5Decomposition_dec_leaf_Case3_sieve2 ha hε hA
  obtain ⟨C7, hC7, hL7⟩ := h5Decomposition_dec_leaf_Case3_fourPrimes4 ha hε hA
  obtain ⟨C8, hC8, hL8⟩ := h5Decomposition_dec_leaf_Case1_sieve2 ha hε hA
  obtain ⟨C9, hC9, hL9⟩ := dec_leaf_Case1_sieve3 ha hε hA
  obtain ⟨C10, hC10, hL10⟩ := dec_leaf_Case1_fourPrimes56 ha hε hA
  let C_triv : ℝ := 8 * x_par * (Real.log x_par) ^ A
  let C_big : ℝ := C1 + C2 + C3 + C4 + C5 + C6 + C7 + C8 + C9 + C10
  have hlogXpar : 0 < Real.log x_par := Real.log_pos (by linarith only [hxPar20])
  have hCtrivPos : 0 < C_triv := by dsimp [C_triv]; positivity
  have hCbigPos : 0 < C_big := by dsimp [C_big]; linarith only [hC1, hC2, hC3, hC4, hC5, hC6, hC7, hC8, hC9, hC10]
  refine ⟨max C_triv C_big, lt_of_lt_of_le hCbigPos (le_max_right _ _), fun x Q₁ Q₂ L U hx16 hReg hQlo hL hU => ?_⟩
  have hxPos : 0 < x := by linarith only [hx16]
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
  by_cases hxSmall : x ≤ x_par
  · exact (dec_prime_interval_trivial_le hε hA (by linarith only [hxPar20]) x Q₁ Q₂ L U hx16 hxSmall hReg hU).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C_triv C_big) hxPos.le) (Real.rpow_nonneg hlogPos.le A))
  · have hP : h5Decomposition_DecCutoffProps x ε := hCut x (le_of_not_ge hxSmall)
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
    have hEach : ∀ q : ℕ,
        ‖∑ p ∈ (Finset.Icc L U).filter Nat.Prime, apWeightC a q p‖ ≤
          ‖sieveSGe L U 1 Z₁ (apWeightC a q)‖ +
          ‖∑ p ∈ P_hi, sieveSGe L U p p (apWeightC a q)‖ +
          ‖∑ p ∈ P_mid, sieveSGe L U p Z₁ (apWeightC a q)‖ +
          ‖∑ pr ∈ PR₂, sieveSGe L U (pr.1 * pr.2) pr.2 (apWeightC a q)‖ +
          ‖∑ pr ∈ PR₄, sieveSGe L U (pr.1 * pr.2) pr.2 (apWeightC a q)‖ +
          ‖∑ pr ∈ PR₃, sieveSGe L U (pr.1 * pr.2) Z₁ (apWeightC a q)‖ +
          ‖∑ pr ∈ PR₃, ∑ s ∈ (Finset.Ico Z₁ pr.2).filter Nat.Prime, sieveSGe L U (pr.1 * pr.2 * s) s (apWeightC a q)‖ +
          ‖∑ pr ∈ PR₁, sieveSGe L U (pr.1 * pr.2) Z₁ (apWeightC a q)‖ +
          ‖∑ pr ∈ PR₁, ∑ s ∈ (Finset.Ico Z₁ pr.2).filter Nat.Prime, sieveSGe L U (pr.1 * pr.2 * s) Z₁ (apWeightC a q)‖ +
          ‖∑ pr ∈ PR₁, ∑ s ∈ (Finset.Ico Z₁ pr.2).filter Nat.Prime,
              ∑ t ∈ (Finset.Ico Z₁ s).filter Nat.Prime, sieveSGe L U (pr.1 * pr.2 * s * t) t (apWeightC a q)‖ := fun q => by
      rw [h5Decomposition_maynard_sec4_buchstab_sieve_identity hP hL hU (apWeightC a q)]
      exact norm_ten_signed_le _ _ _ _ _ _ _ _ _ _
    have hTri := Finset.sum_le_sum (s := (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs)) fun q₁ _ =>
      Finset.sum_le_sum (s := (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs)) fun q₂ _ => hEach (q₁ * q₂)
    simp only [Finset.sum_add_distrib] at hTri
    have b1 := hL1 x Q₁ Q₂ L U hP hReg hQlo hL hU
    have b2 := hL2 x Q₁ Q₂ L U hP hReg hQlo hL hU
    have b3 := hL3 x Q₁ Q₂ L U hP hReg hQlo hL hU
    have b4 := hL4 x Q₁ Q₂ L U hP hReg hQlo hL hU
    have b5 := hL5 x Q₁ Q₂ L U hP hReg hQlo hL hU
    have b6 := hL6 x Q₁ Q₂ L U hP hReg hQlo hL hU
    have b7 := hL7 x Q₁ Q₂ L U hP hReg hQlo hL hU
    have b8 := hL8 x Q₁ Q₂ L U hP hReg hQlo hL hU
    have b9 := hL9 x Q₁ Q₂ L U hP hReg hQlo hL hU
    have b10 := hL10 x Q₁ Q₂ L U hP hReg hQlo hL hU
    have hBig : (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ p ∈ (Finset.Icc L U).filter Nat.Prime, apWeightC a (q₁ * q₂) p‖) ≤
        C_big * x / (Real.log x) ^ A := by
      linarith only [hTri, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10,
        show C1 * x / (Real.log x) ^ A + C2 * x / (Real.log x) ^ A + C3 * x / (Real.log x) ^ A +
          C4 * x / (Real.log x) ^ A + C5 * x / (Real.log x) ^ A + C6 * x / (Real.log x) ^ A +
          C7 * x / (Real.log x) ^ A + C8 * x / (Real.log x) ^ A + C9 * x / (Real.log x) ^ A +
          C10 * x / (Real.log x) ^ A = C_big * x / (Real.log x) ^ A by dsimp [C_big]; ring]
    exact hBig.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right C_triv C_big) hxPos.le) (Real.rpow_nonneg hlogPos.le A))

theorem thm11_prime_interval_of_engines
    (hFouvry : PropFouvryHyp) (hSmallDiv : PropSmallDivisorHyp)
    (hTD : TripleDispersion.PropTripleBy true) :
    IntervalBoxes.Theorem11PrimeIntervalHyp := by
  intro a ha ε A hε hA
  obtain ⟨hε1Pos, _, _⟩ := internalEps_props hε
  obtain ⟨C_sm, hCsmPos, hSmall⟩ :=
    PrimeWindows.thm11_prime_interval_small_Q a (internalEps ε / 10) A (by positivity) hA
  obtain ⟨C_lg, hClgPos, hLarge⟩ :=
    thm11_prime_interval_large_Q_of_engines hFouvry hSmallDiv hTD ha hε hA
  refine ⟨max C_sm C_lg, lt_of_lt_of_le hCsmPos (le_max_left _ _), fun x Q₁ Q₂ hx16 hReg L U hL hU => ?_⟩
  have hxPos : 0 < x := by linarith only [hx16]
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
  unfold TripleBoxes.good PrimeWindows.primeDisc
  by_cases hQ : Q₁ * Q₂ ≤ x ^ ((1 : ℝ) / 2 - internalEps ε / 20)
  · have hQ' : Q₁ * Q₂ ≤ x ^ ((1 : ℝ) / 2 - (internalEps ε / 10) / 2) := by
      simpa only [show (internalEps ε / 10) / 2 = internalEps ε / 20 by ring] using hQ
    exact (hSmall x Q₁ Q₂ hx16 hReg.1 hReg.2.1 hQ' L U ((Nat.le_floor (show (1 : ℝ) ≤ x / 2 by linarith only [hx16])).trans hL) hU).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C_sm C_lg) hxPos.le) (Real.rpow_nonneg hlogPos.le A))
  · have hEqAbs : ∀ q : ℕ, |∑ p ∈ (Finset.Icc L U).filter Nat.Prime, apWeightR a q p| =
        ‖∑ p ∈ (Finset.Icc L U).filter Nat.Prime, apWeightC a q p‖ := fun q => by
      dsimp only [apWeightC]
      rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
    simp_rw [hEqAbs]
    exact (hLarge x Q₁ Q₂ L U hx16 hReg (le_of_not_ge hQ) hL hU).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right C_sm C_lg) hxPos.le) (Real.rpow_nonneg hlogPos.le A))

end
end MaynardReduction.Deco
