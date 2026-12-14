import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TriplePhase

/-
Goldbach 10ed3398bc0117481174ea2782e043bb1e15d31a by Meredith2328,
TripleSmoothMainPart2.lean, Apache-2.0. Price both signs
and every gcd shell by the rectangular inequality, with one divisor loss
for the nonzero frequency fibres.
-/
namespace MaynardReduction.TripleSmooth
open Finset MeasureTheory Filter MaynardReduction.TripleDispersion
open Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound Erdos287.ClassicalDI.IntervalMean
open Erdos287.DIBilinear Erdos287.DIAverage Erdos287.PairPrimeMoment Erdos287.DICutoff
open scoped BigOperators FourierTransform Classical
noncomputable section
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
lemma stage4_diag_le {a : ℤ} {Q K M T w C_div : ℝ} {d J : ℕ}
    (hQ : 1 ≤ Q) (hK : 1 ≤ K) (hM : 1 ≤ M) (hJ : 1 ≤ J) (hT : 0 ≤ T) (hw : 0 < w)
    (hCdiv : 1 ≤ C_div)
    (hdiv_bd : ∀ {n : ℕ}, 0 < n → (n.divisors.card : ℝ) ≤ C_div * (n : ℝ) ^ w)
    (η' φ : ℕ → ℂ) (hη' : ∀ k ∈ dyadicIoc K, ‖η' k‖ ≤ T) (hφ : ∀ j ∈ Finset.Icc 1 J, ‖φ j‖ ≤ 1) :
    let P := (dyadicIoc K ×ˢ Finset.Icc 1 J) ×ˢ (dyadicIoc K ×ˢ Finset.Icc 1 J)
    ‖∑ x ∈ P.filter (fun x => x.2.2 * x.1.1 = x.1.2 * x.2.1),
      (η' x.1.1 * φ x.1.2 * starRingEnd ℂ (η' x.2.1 * φ x.2.2)) *
        ∑ q ∈ Finset.Icc 1 ⌈5 * Q⌉₊, ∑ m ∈ Finset.Icc 1 ⌈5 * M⌉₊,
          if Nat.Coprime (d * x.1.1 * m) q ∧ Nat.Coprime (d * x.2.1 * m) q then
            (FouvryCells.spectralWeight Q q : ℂ) * (FouvryCells.spectralWeight M m : ℂ) *
              FactorRow.diNaturalPhase (d * x.1.1 * m) q (a * (x.1.2 : ℤ)) *
              starRingEnd ℂ (FactorRow.diNaturalPhase (d * x.2.1 * m) q (a * (x.2.2 : ℤ)))
          else 0‖ ≤
    36 * Q * M * T ^ 2 * (2 * K * (J : ℝ)) * (C_div * (2 * K * (J : ℝ)) ^ w) := by
  intro P
  have hQ5 : (⌈5 * Q⌉₊ : ℝ) ≤ 6 * Q := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 5 * Q by positivity); linarith only [this, hQ]
  have hM5 : (⌈5 * M⌉₊ : ℝ) ≤ 6 * M := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 5 * M by positivity); linarith only [this, hM]
  have hterm_le (x : (ℕ × ℕ) × (ℕ × ℕ)) (hx : x ∈ P) :
      ‖(η' x.1.1 * φ x.1.2 * starRingEnd ℂ (η' x.2.1 * φ x.2.2)) *
        ∑ q ∈ Finset.Icc 1 ⌈5 * Q⌉₊, ∑ m ∈ Finset.Icc 1 ⌈5 * M⌉₊,
          if Nat.Coprime (d * x.1.1 * m) q ∧ Nat.Coprime (d * x.2.1 * m) q then
            (FouvryCells.spectralWeight Q q : ℂ) * (FouvryCells.spectralWeight M m : ℂ) *
              FactorRow.diNaturalPhase (d * x.1.1 * m) q (a * (x.1.2 : ℤ)) *
              starRingEnd ℂ (FactorRow.diNaturalPhase (d * x.2.1 * m) q (a * (x.2.2 : ℤ)))
          else 0‖ ≤ 36 * Q * M * T ^ 2 := by
    have hx1 := mem_product.mp (mem_product.mp hx).1
    have hx2 := mem_product.mp (mem_product.mp hx).2
    have hcoeff : ‖η' x.1.1 * φ x.1.2 * starRingEnd ℂ (η' x.2.1 * φ x.2.2)‖ ≤ T ^ 2 := by
      rw [norm_mul, norm_mul, Complex.norm_conj, norm_mul]
      calc ‖η' x.1.1‖ * ‖φ x.1.2‖ * (‖η' x.2.1‖ * ‖φ x.2.2‖)
          ≤ (T * 1) * (T * 1) := mul_le_mul (mul_le_mul (hη' _ hx1.1) (hφ _ hx1.2) (norm_nonneg _) hT)
              (mul_le_mul (hη' _ hx2.1) (hφ _ hx2.2) (norm_nonneg _) hT) (by positivity) (by positivity)
        _ = T ^ 2 := by ring
    have hqm : ‖∑ q ∈ Finset.Icc 1 ⌈5 * Q⌉₊, ∑ m ∈ Finset.Icc 1 ⌈5 * M⌉₊,
          if Nat.Coprime (d * x.1.1 * m) q ∧ Nat.Coprime (d * x.2.1 * m) q then
            (FouvryCells.spectralWeight Q q : ℂ) * (FouvryCells.spectralWeight M m : ℂ) *
              FactorRow.diNaturalPhase (d * x.1.1 * m) q (a * (x.1.2 : ℤ)) *
              starRingEnd ℂ (FactorRow.diNaturalPhase (d * x.2.1 * m) q (a * (x.2.2 : ℤ)))
          else 0‖ ≤ 36 * Q * M := by
      calc _ ≤ ∑ _q ∈ Finset.Icc 1 ⌈5 * Q⌉₊, ∑ _m ∈ Finset.Icc 1 ⌈5 * M⌉₊, (1 : ℝ) :=
            (norm_sum_le _ _).trans (sum_le_sum fun q _ => (norm_sum_le _ _).trans (sum_le_sum fun m _ => by
              split_ifs
              · have hp1 : ‖FactorRow.diNaturalPhase (d * x.1.1 * m) q (a * (x.1.2 : ℤ))‖ = 1 := by
                  simp only [naturalPhase_eq]; exact SwitchSqrt.norm_eC _
                have hp2 : ‖starRingEnd ℂ (FactorRow.diNaturalPhase (d * x.2.1 * m) q (a * (x.2.2 : ℤ)))‖ = 1 := by
                  rw [Complex.norm_conj]; simp only [naturalPhase_eq]; exact SwitchSqrt.norm_eC _
                rw [norm_mul, norm_mul, norm_mul, hp1, hp2, mul_one, mul_one,
                  Complex.norm_real, Complex.norm_real,
                  Real.norm_of_nonneg (FouvryCells.spectralWeight_bounds Q q).1,
                  Real.norm_of_nonneg (FouvryCells.spectralWeight_bounds M m).1]
                exact (mul_le_mul (FouvryCells.spectralWeight_bounds Q q).2
                  (FouvryCells.spectralWeight_bounds M m).2
                  (FouvryCells.spectralWeight_bounds M m).1 zero_le_one).trans_eq (one_mul 1)
              · simp))
        _ = (⌈5 * Q⌉₊ : ℝ) * (⌈5 * M⌉₊ : ℝ) := by
            simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
        _ ≤ (6 * Q) * (6 * M) := mul_le_mul hQ5 hM5 (Nat.cast_nonneg _) (by positivity)
        _ = 36 * Q * M := by ring
    rw [norm_mul]
    exact (mul_le_mul hcoeff hqm (norm_nonneg _) (sq_nonneg T)).trans_eq (by ring)

  have hcard_diag : ((P.filter (fun x => x.2.2 * x.1.1 = x.1.2 * x.2.1)).card : ℝ) ≤
      (2 * K * (J : ℝ)) * (C_div * (2 * K * (J : ℝ)) ^ w) := by
    let D := P.filter (fun x => x.2.2 * x.1.1 = x.1.2 * x.2.1)
    let f : ((ℕ × ℕ) × (ℕ × ℕ)) → (ℕ × ℕ) × ℕ := fun x => ((x.1.1, x.2.2), x.2.1)
    have hinj : Set.InjOn f (D : Set ((ℕ × ℕ) × (ℕ × ℕ))) := by
      rintro ⟨⟨k₁, j₁⟩, ⟨k₂, j₂⟩⟩ h₁ ⟨⟨k₁', j₁'⟩, ⟨k₂', j₂'⟩⟩ h₂ heq
      have hk1 : k₁ = k₁' := congrArg (fun z => z.1.1) heq
      have hj2 : j₂ = j₂' := congrArg (fun z => z.1.2) heq
      have hk2 : k₂ = k₂' := congrArg (fun z => z.2) heq
      subst hk1; subst hj2; subst hk2
      have he1 : j₂ * k₁ = j₁ * k₂ := (mem_filter.mp h₁).2
      have he2 : j₂ * k₁ = j₁' * k₂ := (mem_filter.mp h₂).2
      have hk2_pos : 0 < k₂ := by
        have hlt := (mem_Ioc.mp (mem_product.mp (mem_product.mp (mem_filter.mp h₁).1).2).1).1
        dsimp only at hlt; omega
      have hj1 : j₁ = j₁' := Nat.eq_of_mul_eq_mul_right hk2_pos (he1.symm.trans he2)
      subst hj1; rfl
    let T_img := (dyadicIoc K ×ˢ Finset.Icc 1 J).biUnion fun p => (p.2 * p.1).divisors.image fun k₂ => (p, k₂)
    have hsub : D.image f ⊆ T_img := by
      intro z hz
      obtain ⟨⟨⟨k₁, j₁⟩, ⟨k₂, j₂⟩⟩, hx, rfl⟩ := mem_image.mp hz
      obtain ⟨hxP, hdiag⟩ := mem_filter.mp hx
      have hk1 : k₁ ∈ dyadicIoc K := (mem_product.mp (mem_product.mp hxP).1).1
      have hj2 : j₂ ∈ Finset.Icc 1 J := (mem_product.mp (mem_product.mp hxP).2).2
      have hk1_pos : 0 < k₁ := by have := (mem_Ioc.mp hk1).1; omega
      have hj2_pos : 0 < j₂ := (mem_Icc.mp hj2).1
      exact mem_biUnion.mpr ⟨(k₁, j₂), mem_product.mpr ⟨hk1, hj2⟩,
        mem_image.mpr ⟨k₂, Nat.mem_divisors.mpr ⟨⟨j₁, by linarith only [hdiag]⟩, Nat.mul_ne_zero hj2_pos.ne' hk1_pos.ne'⟩, rfl⟩⟩
    have hcard_le : (D.card : ℝ) ≤ ∑ p ∈ dyadicIoc K ×ˢ Finset.Icc 1 J, ((p.2 * p.1).divisors.card : ℝ) := by
      have hnat : D.card ≤ ∑ p ∈ dyadicIoc K ×ˢ Finset.Icc 1 J, (p.2 * p.1).divisors.card := by
        calc D.card = (D.image f).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ T_img.card := card_le_card hsub
          _ ≤ ∑ p ∈ dyadicIoc K ×ˢ Finset.Icc 1 J, ((p.2 * p.1).divisors.image fun k₂ => (p, k₂)).card := card_biUnion_le
          _ ≤ ∑ p ∈ dyadicIoc K ×ˢ Finset.Icc 1 J, (p.2 * p.1).divisors.card := sum_le_sum fun _ _ => card_image_le
      exact_mod_cast hnat
    have hcard_K : ((dyadicIoc K).card : ℝ) ≤ 2 * K :=
      (Nat.cast_le.mpr (by unfold dyadicIoc; simp only [Nat.card_Ioc]; omega)).trans (Nat.floor_le (by positivity))
    calc (D.card : ℝ) ≤ ∑ p ∈ dyadicIoc K ×ˢ Finset.Icc 1 J, ((p.2 * p.1).divisors.card : ℝ) := hcard_le
      _ ≤ ∑ _p ∈ dyadicIoc K ×ˢ Finset.Icc 1 J, (C_div * (2 * K * (J : ℝ)) ^ w) := by
          refine sum_le_sum fun p hp => ?_
          obtain ⟨hk1, hj2⟩ := mem_product.mp hp
          have hk1_pos : 0 < p.1 := by have := (mem_Ioc.mp hk1).1; omega
          have hj2_pos : 0 < p.2 := (mem_Icc.mp hj2).1
          have hp_le : ((p.2 * p.1 : ℕ) : ℝ) ≤ 2 * K * (J : ℝ) := by
            push_cast
            have hk_le : (p.1 : ℝ) ≤ 2 * K := (Nat.cast_le.mpr (mem_Ioc.mp hk1).2).trans (Nat.floor_le (by positivity))
            have hj_le : (p.2 : ℝ) ≤ (J : ℝ) := by exact_mod_cast (mem_Icc.mp hj2).2
            exact (mul_le_mul hj_le hk_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans_eq (mul_comm _ _)
          exact (hdiv_bd (Nat.mul_pos hj2_pos hk1_pos)).trans
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hp_le hw.le) (by linarith only [hCdiv]))
      _ = ((dyadicIoc K).card : ℝ) * (J : ℝ) * (C_div * (2 * K * (J : ℝ)) ^ w) := by
          rw [sum_const, card_product, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, Nat.cast_mul]
      _ ≤ (2 * K * (J : ℝ)) * (C_div * (2 * K * (J : ℝ)) ^ w) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard_K (Nat.cast_nonneg J)) (by positivity)
  calc _ ≤ ∑ x ∈ P.filter (fun x => x.2.2 * x.1.1 = x.1.2 * x.2.1), (36 * Q * M * T ^ 2) :=
        (norm_sum_le _ _).trans (sum_le_sum fun x hx => hterm_le x (mem_filter.mp hx).1)
    _ = ((P.filter (fun x => x.2.2 * x.1.1 = x.1.2 * x.2.1)).card : ℝ) * (36 * Q * M * T ^ 2) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ((2 * K * (J : ℝ)) * (C_div * (2 * K * (J : ℝ)) ^ w)) * (36 * Q * M * T ^ 2) :=
        mul_le_mul_of_nonneg_right hcard_diag (by positivity)
    _ = _ := by ring

private lemma one_mem_diWindow_one : (1 : ℕ) ∈ FactorRow.diNaturalWindow 1 := by
  unfold FactorRow.diNaturalWindow
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, Nat.le_floor (by norm_num)⟩, by norm_num⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma stage4_offdiag_shell_energy {a : ℤ} (ha : a ≠ 0) {K T w C_div : ℝ} {d J g : ℕ}
    (hK : 1 ≤ K) (hd : 1 ≤ d) (hJ : 1 ≤ J) (hg1 : 1 ≤ g) (hT : 0 ≤ T)
    (hw : 0 < w) (hCdiv : 1 ≤ C_div)
    (hdiv_bd : ∀ {n : ℕ}, 0 < n → (n.divisors.card : ℝ) ≤ C_div * (n : ℝ) ^ w)
    (η' φ : ℕ → ℂ) (hη' : ∀ k ∈ dyadicIoc K, ‖η' k‖ ≤ T) (hφ : ∀ j ∈ Finset.Icc 1 J, ‖φ j‖ ≤ 1)
    (s_u neg : Bool) (r : ℕ) :
    let P := (dyadicIoc K ×ˢ Finset.Icc 1 J) ×ˢ (dyadicIoc K ×ˢ Finset.Icc 1 J)
    let U : ℝ := if s_u then 2 * ((d : ℝ) * K ^ 2 / (g : ℝ)) else (d : ℝ) * K ^ 2 / (g : ℝ)
    let W : ℝ := (2 : ℝ) ^ r
    let S_sh := P.filter (fun x =>
      x.2.2 * x.1.1 ≠ x.1.2 * x.2.1 ∧
      Nat.gcd x.1.1 x.2.1 = g ∧
      ((2 * ((d : ℝ) * K ^ 2 / (g : ℝ)) < ((d * g * (x.1.1 / g) * (x.2.1 / g) : ℕ) : ℝ)) ↔ s_u = true) ∧
      ((a * ((x.1.2 : ℤ) * ((x.2.1 / g : ℕ) : ℤ) - (x.2.2 : ℤ) * ((x.1.1 / g : ℕ) : ℤ)) < 0) ↔ neg = true) ∧
      Nat.log 2 (a * ((x.1.2 : ℤ) * ((x.2.1 / g : ℕ) : ℤ) - (x.2.2 : ℤ) * ((x.1.1 / g : ℕ) : ℤ))).natAbs = r)
    let B (u v : ℕ) (w0 : ℤ) : ℂ :=
      if v = 1 then
        ∑ x ∈ S_sh.filter (fun x =>
            d * g * (x.1.1 / g) * (x.2.1 / g) = u ∧
            a * ((x.1.2 : ℤ) * ((x.2.1 / g : ℕ) : ℤ) - (x.2.2 : ℤ) * ((x.1.1 / g : ℕ) : ℤ)) = w0),
          η' x.1.1 * φ x.1.2 * starRingEnd ℂ (η' x.2.1 * φ x.2.2)
      else 0
    (∀ Q M : ℝ,
      (∑ x ∈ S_sh,
        (η' x.1.1 * φ x.1.2 * starRingEnd ℂ (η' x.2.1 * φ x.2.2)) *
          ∑ q ∈ Finset.Icc 1 ⌈5 * Q⌉₊, ∑ m ∈ Finset.Icc 1 ⌈5 * M⌉₊,
            if Nat.Coprime (d * x.1.1 * m) q ∧ Nat.Coprime (d * x.2.1 * m) q then
              (FouvryCells.spectralWeight Q q : ℂ) * (FouvryCells.spectralWeight M m : ℂ) *
                FactorRow.diNaturalPhase (d * x.1.1 * m) q (a * (x.1.2 : ℤ)) *
                starRingEnd ℂ (FactorRow.diNaturalPhase (d * x.2.1 * m) q (a * (x.2.2 : ℤ)))
            else 0) =
      ∑ u ∈ FactorRow.diNaturalWindow U, ∑ v ∈ FactorRow.diNaturalWindow 1, ∑ k ∈ FactorRow.diNaturalWindow W,
        B u v (FouvryCells.diSign neg k) *
          ∑ c ∈ Finset.Icc 1 ⌈5 * Q⌉₊, ∑ m ∈ Finset.Icc 1 ⌈5 * M⌉₊,
            if Nat.Coprime (m * u) (c * v) then
              (FouvryCells.spectralWeight Q c : ℂ) * (FouvryCells.spectralWeight M m : ℂ) *
                FactorRow.diNaturalPhase (m * u) (c * v) (FouvryCells.diSign neg k)
            else 0) ∧
    (∑ u ∈ FactorRow.diNaturalWindow U, ∑ v ∈ FactorRow.diNaturalWindow 1, ∑ k ∈ FactorRow.diNaturalWindow W,
      ‖B u v (FouvryCells.diSign neg k)‖ ^ 2) ≤
      4 * T ^ 4 * (C_div * (4 * (d : ℝ) * K ^ 2 / (g : ℝ)) ^ w) *
        ((g : ℝ) * (J : ℝ) / K + 1) * ((K / (g : ℝ)) ^ 2 * (J : ℝ) ^ 2) := by
  intro P U W S_sh B
  have hKpos : 0 < K := by linarith only [hK]
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hgpos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg1
  let mapUW (x : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ × ℕ :=
    (d * g * (x.1.1 / g) * (x.2.1 / g),
     (a * ((x.1.2 : ℤ) * ((x.2.1 / g : ℕ) : ℤ) - (x.2.2 : ℤ) * ((x.1.1 / g : ℕ) : ℤ))).natAbs)

  have hmem_UW (x : (ℕ × ℕ) × (ℕ × ℕ)) (hx : x ∈ S_sh) :
      (mapUW x).1 ∈ FactorRow.diNaturalWindow U ∧ (mapUW x).2 ∈ FactorRow.diNaturalWindow W ∧
      a * ((x.1.2 : ℤ) * ((x.2.1 / g : ℕ) : ℤ) - (x.2.2 : ℤ) * ((x.1.1 / g : ℕ) : ℤ)) =
        FouvryCells.diSign neg (mapUW x).2 := by
    obtain ⟨hxP, hne, hgcd, hsu, hneg, hlog⟩ := mem_filter.mp hx
    have hk1_dy := (mem_product.mp (mem_product.mp hxP).1).1
    have hk2_dy := (mem_product.mp (mem_product.mp hxP).2).1
    have hg_d1 : g ∣ x.1.1 := hgcd ▸ Nat.gcd_dvd_left x.1.1 x.2.1
    have hg_d2 : g ∣ x.2.1 := hgcd ▸ Nat.gcd_dvd_right x.1.1 x.2.1
    have hk1_lo : K < (x.1.1 : ℝ) := (Nat.floor_lt hKpos.le).mp (mem_Ioc.mp hk1_dy).1
    have hk1_hi : (x.1.1 : ℝ) ≤ 2 * K := (Nat.cast_le.mpr (mem_Ioc.mp hk1_dy).2).trans (Nat.floor_le (by positivity))
    have hk2_lo : K < (x.2.1 : ℝ) := (Nat.floor_lt hKpos.le).mp (mem_Ioc.mp hk2_dy).1
    have hk2_hi : (x.2.1 : ℝ) ≤ 2 * K := (Nat.cast_le.mpr (mem_Ioc.mp hk2_dy).2).trans (Nat.floor_le (by positivity))
    have hmul_u : ((d * g * (x.1.1 / g) * (x.2.1 / g) : ℕ) : ℝ) = (d : ℝ) * (x.1.1 : ℝ) * (x.2.1 : ℝ) / (g : ℝ) := by
      have hm1 : g * (x.1.1 / g) = x.1.1 := Nat.mul_div_cancel' hg_d1
      have hm2 : g * (x.2.1 / g) = x.2.1 := Nat.mul_div_cancel' hg_d2
      have hnat : g * (d * g * (x.1.1 / g) * (x.2.1 / g)) = d * x.1.1 * x.2.1 := by
        calc g * (d * g * (x.1.1 / g) * (x.2.1 / g))
            = d * (g * (x.1.1 / g)) * (g * (x.2.1 / g)) := by ring
          _ = d * x.1.1 * x.2.1 := by rw [hm1, hm2]
      rw [eq_div_iff hgpos.ne']
      have hR : (g : ℝ) * ((d * g * (x.1.1 / g) * (x.2.1 / g) : ℕ) : ℝ) = (d : ℝ) * (x.1.1 : ℝ) * (x.2.1 : ℝ) := by
        exact_mod_cast hnat
      linarith only [hR]
    have hu_lo : (d : ℝ) * K ^ 2 / (g : ℝ) < ((mapUW x).1 : ℝ) := by
      dsimp only [mapUW]; rw [hmul_u]
      refine div_lt_div_of_pos_right ?_ hgpos
      have h1 : K ^ 2 < (x.1.1 : ℝ) * (x.2.1 : ℝ) := by rw [sq]; exact mul_lt_mul'' hk1_lo hk2_lo hKpos.le hKpos.le
      nlinarith only [h1, hdpos]
    have hu_hi : ((mapUW x).1 : ℝ) ≤ 4 * ((d : ℝ) * K ^ 2 / (g : ℝ)) := by
      dsimp only [mapUW]; rw [hmul_u]
      have h1 : (x.1.1 : ℝ) * (x.2.1 : ℝ) ≤ 4 * K ^ 2 := by
        calc (x.1.1 : ℝ) * (x.2.1 : ℝ) ≤ (2 * K) * (2 * K) := mul_le_mul hk1_hi hk2_hi (Nat.cast_nonneg _) (by positivity)
          _ = 4 * K ^ 2 := by ring
      have h2 := mul_le_mul_of_nonneg_left h1 hdpos.le
      have h3 := div_le_div_of_nonneg_right h2 hgpos.le
      rw [mul_assoc]
      exact h3.trans_eq (by ring)
    have hu_pos : 1 ≤ (mapUW x).1 := by
      have h0 : (0 : ℝ) < ((mapUW x).1 : ℝ) := lt_trans (by positivity) hu_lo
      exact_mod_cast h0
    have hu_mem : (mapUW x).1 ∈ FactorRow.diNaturalWindow U := by
      unfold FactorRow.diNaturalWindow
      cases s_u with
      | false =>
        have hnotgt : ¬ (2 * ((d : ℝ) * K ^ 2 / (g : ℝ)) < ((mapUW x).1 : ℝ)) := by
          intro h; exact absurd (hsu.mp h) (by decide)
        push Not at hnotgt
        refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hu_pos, Nat.le_floor (by dsimp only [U]; simpa using hnotgt)⟩, ?_⟩
        dsimp only [U]; simpa using hu_lo.le
      | true =>
        have hgt : 2 * ((d : ℝ) * K ^ 2 / (g : ℝ)) < ((mapUW x).1 : ℝ) := hsu.mpr rfl
        refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hu_pos, Nat.le_floor ?_⟩, ?_⟩
        · dsimp only [U]; simp only [↓reduceIte]; linarith only [hu_hi]
        · dsimp only [U]; simp only [↓reduceIte]; exact hgt.le
    set w0 : ℤ := a * ((x.1.2 : ℤ) * ((x.2.1 / g : ℕ) : ℤ) - (x.2.2 : ℤ) * ((x.1.1 / g : ℕ) : ℤ))
    have hw0_ne : w0 ≠ 0 := by
      dsimp only [w0]; refine mul_ne_zero ha ?_
      intro hz
      have heqZ : (x.1.2 : ℤ) * ((x.2.1 / g : ℕ) : ℤ) = (x.2.2 : ℤ) * ((x.1.1 / g : ℕ) : ℤ) := sub_eq_zero.mp hz
      have heqN : x.1.2 * (x.2.1 / g) = x.2.2 * (x.1.1 / g) := by exact_mod_cast heqZ
      have hm : x.2.2 * x.1.1 = x.1.2 * x.2.1 := by
        have hm1 : g * (x.1.1 / g) = x.1.1 := Nat.mul_div_cancel' hg_d1
        have hm2 : g * (x.2.1 / g) = x.2.1 := Nat.mul_div_cancel' hg_d2
        calc x.2.2 * x.1.1 = g * (x.2.2 * (x.1.1 / g)) := by (conv_lhs => rw [← hm1]); ring
          _ = g * (x.1.2 * (x.2.1 / g)) := by rw [heqN]
          _ = x.1.2 * x.2.1 := by (conv_rhs => rw [← hm2]); ring
      exact hne hm
    have hna_pos : 0 < w0.natAbs := Int.natAbs_pos.mpr hw0_ne
    have hw_mem : w0.natAbs ∈ FactorRow.diNaturalWindow W := by
      unfold FactorRow.diNaturalWindow
      have hlo : 2 ^ r ≤ w0.natAbs := hlog ▸ Nat.pow_log_le_self 2 hna_pos.ne'
      have hhi : w0.natAbs < 2 ^ (r + 1) := hlog ▸ Nat.lt_pow_succ_log_self (by decide) w0.natAbs
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hna_pos, Nat.le_floor ?_⟩, ?_⟩
      · have hhiR : (w0.natAbs : ℝ) < (2 : ℝ) ^ (r + 1) := by exact_mod_cast hhi
        dsimp only [W]; rw [pow_succ'] at hhiR; linarith only [hhiR]
      · dsimp only [W]; exact_mod_cast hlo
    have hsign_eq : w0 = FouvryCells.diSign neg w0.natAbs := by
      unfold FouvryCells.diSign
      cases neg with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hnn : 0 ≤ w0 := by
          by_contra hlt; push Not at hlt; exact absurd (hneg.mp hlt) (by decide)
        exact (Int.natAbs_of_nonneg hnn).symm
      | true =>
        simp only [↓reduceIte]
        have hlt : w0 < 0 := hneg.mpr rfl
        have hpos : 0 ≤ -w0 := by omega
        have := Int.natAbs_of_nonneg hpos
        rw [Int.natAbs_neg] at this; omega
    exact ⟨hu_mem, hw_mem, hsign_eq⟩
  constructor
  · intro Q M

    have hv_collapse : ∀ u,
        (∑ v ∈ FactorRow.diNaturalWindow 1, ∑ k ∈ FactorRow.diNaturalWindow W,
          B u v (FouvryCells.diSign neg k) *
            ∑ c ∈ Finset.Icc 1 ⌈5 * Q⌉₊, ∑ m ∈ Finset.Icc 1 ⌈5 * M⌉₊,
              if Nat.Coprime (m * u) (c * v) then
                (FouvryCells.spectralWeight Q c : ℂ) * (FouvryCells.spectralWeight M m : ℂ) *
                  FactorRow.diNaturalPhase (m * u) (c * v) (FouvryCells.diSign neg k)
              else 0) =
        ∑ k ∈ FactorRow.diNaturalWindow W,
          B u 1 (FouvryCells.diSign neg k) *
            ∑ c ∈ Finset.Icc 1 ⌈5 * Q⌉₊, ∑ m ∈ Finset.Icc 1 ⌈5 * M⌉₊,
              if Nat.Coprime (m * u) (c * 1) then
                (FouvryCells.spectralWeight Q c : ℂ) * (FouvryCells.spectralWeight M m : ℂ) *
                  FactorRow.diNaturalPhase (m * u) (c * 1) (FouvryCells.diSign neg k)
              else 0 := fun u => by
      have hzero_v : ∀ v ∈ FactorRow.diNaturalWindow 1, v ≠ 1 →
          (∑ k ∈ FactorRow.diNaturalWindow W, B u v (FouvryCells.diSign neg k) *
            ∑ c ∈ Finset.Icc 1 ⌈5 * Q⌉₊, ∑ m ∈ Finset.Icc 1 ⌈5 * M⌉₊,
              if Nat.Coprime (m * u) (c * v) then
                (FouvryCells.spectralWeight Q c : ℂ) * (FouvryCells.spectralWeight M m : ℂ) *
                  FactorRow.diNaturalPhase (m * u) (c * v) (FouvryCells.diSign neg k)
              else 0) = 0 := fun v _ hv =>
        sum_eq_zero fun k _ => by dsimp only [B]; simp only [hv, ↓reduceIte, zero_mul]
      rw [Finset.sum_eq_single 1 hzero_v (fun h => absurd one_mem_diWindow_one h)]
    simp_rw [hv_collapse]
    rw [← Finset.sum_product']
    have hfib := Finset.sum_fiberwise_of_maps_to (s := S_sh)
      (t := FactorRow.diNaturalWindow U ×ˢ FactorRow.diNaturalWindow W) (g := mapUW)
      (fun x hx => mem_product.mpr ⟨(hmem_UW x hx).1, (hmem_UW x hx).2.1⟩)
      (f := fun x =>
        (η' x.1.1 * φ x.1.2 * starRingEnd ℂ (η' x.2.1 * φ x.2.2)) *
          ∑ q ∈ Finset.Icc 1 ⌈5 * Q⌉₊, ∑ m ∈ Finset.Icc 1 ⌈5 * M⌉₊,
            if Nat.Coprime (d * x.1.1 * m) q ∧ Nat.Coprime (d * x.2.1 * m) q then
              (FouvryCells.spectralWeight Q q : ℂ) * (FouvryCells.spectralWeight M m : ℂ) *
                FactorRow.diNaturalPhase (d * x.1.1 * m) q (a * (x.1.2 : ℤ)) *
                starRingEnd ℂ (FactorRow.diNaturalPhase (d * x.2.1 * m) q (a * (x.2.2 : ℤ)))
            else 0)
    rw [← hfib]
    refine sum_congr rfl fun uk _ => ?_
    dsimp only [B]; simp only [↓reduceIte]; rw [sum_mul]
    have hfil_eq : S_sh.filter (fun x => mapUW x = uk) =
        S_sh.filter (fun x => d * g * (x.1.1 / g) * (x.2.1 / g) = uk.1 ∧
          a * ((x.1.2 : ℤ) * ((x.2.1 / g : ℕ) : ℤ) - (x.2.2 : ℤ) * ((x.1.1 / g : ℕ) : ℤ)) =
            FouvryCells.diSign neg uk.2) := by
      ext x; simp only [mem_filter]
      refine ⟨fun ⟨hx, heq⟩ => ⟨hx, congrArg Prod.fst heq, ?_⟩, fun ⟨hx, h1, h2⟩ => ⟨hx, Prod.ext h1 ?_⟩⟩
      · have hs := (hmem_UW x hx).2.2
        have h2 : (mapUW x).2 = uk.2 := congrArg Prod.snd heq
        rw [← h2]; exact hs
      · have hs := (hmem_UW x hx).2.2
        have h3 : FouvryCells.diSign neg (mapUW x).2 = FouvryCells.diSign neg uk.2 := hs.symm.trans h2
        unfold FouvryCells.diSign at h3; cases neg <;> simp at h3 <;> exact h3
    rw [hfil_eq]
    refine sum_congr rfl fun x hx => ?_
    obtain ⟨hxS, hu_eq, hw_eq⟩ := mem_filter.mp hx
    obtain ⟨_, _, hgcd, _, _, _⟩ := mem_filter.mp hxS
    have hm1 : g * (x.1.1 / g) = x.1.1 := Nat.mul_div_cancel' (hgcd ▸ Nat.gcd_dvd_left x.1.1 x.2.1)
    have hm2 : g * (x.2.1 / g) = x.2.1 := Nat.mul_div_cancel' (hgcd ▸ Nat.gcd_dvd_right x.1.1 x.2.1)
    congr 1
    refine sum_congr rfl fun c hc => sum_congr rfl fun m _ => ?_
    have hc1 : 1 ≤ c := (mem_Icc.mp hc).1
    conv_rhs => rw [← hu_eq, ← hw_eq]
    conv_lhs => rw [← hm1, ← hm2]
    have hcop_eq := coprime_quad_iff (q := c) (m := m) (d := d) (g := g) (k₁' := x.1.1 / g) (k₂' := x.2.1 / g)
    split_ifs with hL hR hR'
    · rw [mul_assoc ((FouvryCells.spectralWeight Q c : ℂ) * (FouvryCells.spectralWeight M m : ℂ))]
      rw [phaseInv_mul_conj_eq hc1 (by simpa only [mul_one] using hR)]
    · exact absurd (hcop_eq.mp hL) hR
    · exact absurd (hcop_eq.mpr hR') hL
    · rfl
  ·
    have hv_zero : ∀ u, (∑ v ∈ FactorRow.diNaturalWindow 1, ∑ k ∈ FactorRow.diNaturalWindow W,
        ‖B u v (FouvryCells.diSign neg k)‖ ^ 2) =
        ∑ k ∈ FactorRow.diNaturalWindow W, ‖B u 1 (FouvryCells.diSign neg k)‖ ^ 2 := fun u =>
      Finset.sum_eq_single 1 (fun v _ hv => sum_eq_zero fun k _ => by dsimp only [B]; simp only [hv, ↓reduceIte, norm_zero, zero_pow two_ne_zero])
        (fun h => absurd one_mem_diWindow_one h)
    simp_rw [hv_zero]
    rw [← Finset.sum_product']
    let M_fib : ℝ := (C_div * (4 * (d : ℝ) * K ^ 2 / (g : ℝ)) ^ w) * ((g : ℝ) * (J : ℝ) / K + 1)
    have hfib_card (u k : ℕ) (hu : u ∈ FactorRow.diNaturalWindow U) :
        ((S_sh.filter (fun x => d * g * (x.1.1 / g) * (x.2.1 / g) = u ∧
          a * ((x.1.2 : ℤ) * ((x.2.1 / g : ℕ) : ℤ) - (x.2.2 : ℤ) * ((x.1.1 / g : ℕ) : ℤ)) =
            FouvryCells.diSign neg k)).card : ℝ) ≤ M_fib := by
      let F := S_sh.filter (fun x => d * g * (x.1.1 / g) * (x.2.1 / g) = u ∧
        a * ((x.1.2 : ℤ) * ((x.2.1 / g : ℕ) : ℤ) - (x.2.2 : ℤ) * ((x.1.1 / g : ℕ) : ℤ)) =
          FouvryCells.diSign neg k)
      have hu1 : 1 ≤ u := (mem_Icc.mp (mem_filter.mp hu).1).1
      have hu_le : (u : ℝ) ≤ 4 * (d : ℝ) * K ^ 2 / (g : ℝ) := by
        have h2U : (u : ℝ) ≤ 2 * U := (Nat.cast_le.mpr (mem_Icc.mp (mem_filter.mp hu).1).2).trans (Nat.floor_le (by dsimp only [U]; split_ifs <;> positivity))
        have h4eq : 4 * (d : ℝ) * K ^ 2 / (g : ℝ) = 4 * ((d : ℝ) * K ^ 2 / (g : ℝ)) := by ring
        rw [h4eq]; dsimp only [U] at h2U
        cases s_u <;> simp only [Bool.false_eq_true, ↓reduceIte] at h2U <;>
          linarith only [h2U, show (0 : ℝ) ≤ (d : ℝ) * K ^ 2 / (g : ℝ) by positivity]

      have hmap_k1 : ∀ x ∈ F, x.1.1 / g ∈ u.divisors := fun x hx => by
        obtain ⟨hxS, hu_eq, _⟩ := mem_filter.mp hx
        exact Nat.mem_divisors.mpr ⟨⟨d * g * (x.2.1 / g), by linarith only [hu_eq]⟩, by omega⟩
      have hcard_F : (F.card : ℝ) = ∑ k₁' ∈ u.divisors, ((F.filter (fun x => x.1.1 / g = k₁')).card : ℝ) := by
        have h := Finset.card_eq_sum_card_fiberwise (f := fun x : (ℕ × ℕ) × (ℕ × ℕ) => x.1.1 / g) hmap_k1
        exact_mod_cast h
      have hper_k1 (k₁' : ℕ) (hk₁' : k₁' ∈ u.divisors) :
          ((F.filter (fun x => x.1.1 / g = k₁')).card : ℝ) ≤ (g : ℝ) * (J : ℝ) / K + 1 := by
        let F1 := F.filter (fun x => x.1.1 / g = k₁')
        by_cases hemp : F1.Nonempty
        · obtain ⟨x₀, hx₀⟩ := hemp
          obtain ⟨hx₀F, hk1_0⟩ := mem_filter.mp hx₀
          obtain ⟨hx₀S, hu_0, hw_0⟩ := mem_filter.mp hx₀F
          obtain ⟨hx₀P, _, hgcd_0, _, _, _⟩ := mem_filter.mp hx₀S
          have hk1_dy := (mem_product.mp (mem_product.mp hx₀P).1).1
          have hk1_gt : K < (x₀.1.1 : ℝ) := (Nat.floor_lt hKpos.le).mp (mem_Ioc.mp hk1_dy).1
          have hg_d1 : g ∣ x₀.1.1 := hgcd_0 ▸ Nat.gcd_dvd_left x₀.1.1 x₀.2.1
          have hk1'_gt : K / (g : ℝ) < (k₁' : ℝ) := by
            rw [div_lt_iff₀ hgpos, ← hk1_0]
            have hm : g * (x₀.1.1 / g) = x₀.1.1 := Nat.mul_div_cancel' hg_d1
            have hmR : ((x₀.1.1 / g : ℕ) : ℝ) * (g : ℝ) = (x₀.1.1 : ℝ) := by exact_mod_cast (mul_comm _ _).trans hm
            linarith only [hk1_gt, hmR]
          have hk1'_pos : 1 ≤ k₁' := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hk₁').1 hu1

          have hinj_j1 : Set.InjOn (fun x : (ℕ × ℕ) × (ℕ × ℕ) => x.1.2) (F1 : Set ((ℕ × ℕ) × (ℕ × ℕ))) := by
            intro x₁ hx₁ x₂ hx₂ hj1_eq
            obtain ⟨hx1F, hk1_1⟩ := mem_filter.mp hx₁
            obtain ⟨hx2F, hk1_2⟩ := mem_filter.mp hx₂
            obtain ⟨hx1S, hu_1, hw_1⟩ := mem_filter.mp hx1F
            obtain ⟨hx2S, hu_2, hw_2⟩ := mem_filter.mp hx2F
            obtain ⟨_, _, hgcd_1, _, _, _⟩ := mem_filter.mp hx1S
            obtain ⟨_, _, hgcd_2, _, _, _⟩ := mem_filter.mp hx2S
            have hdgk_pos : 0 < d * g * k₁' := Nat.mul_pos (Nat.mul_pos hd hg1) hk1'_pos
            have hk2'_eq : x₁.2.1 / g = x₂.2.1 / g :=
              Nat.eq_of_mul_eq_mul_left hdgk_pos (by
                calc d * g * k₁' * (x₁.2.1 / g) = d * g * (x₁.1.1 / g) * (x₁.2.1 / g) := by rw [hk1_1]
                  _ = u := hu_1
                  _ = d * g * (x₂.1.1 / g) * (x₂.2.1 / g) := hu_2.symm
                  _ = d * g * k₁' * (x₂.2.1 / g) := by rw [hk1_2])
            have hk1_eq : x₁.1.1 = x₂.1.1 := by
              have h1 := Nat.mul_div_cancel' (hgcd_1 ▸ Nat.gcd_dvd_left x₁.1.1 x₁.2.1)
              have h2 := Nat.mul_div_cancel' (hgcd_2 ▸ Nat.gcd_dvd_left x₂.1.1 x₂.2.1)
              rw [← h1, ← h2, hk1_1, hk1_2]
            have hk2_eq : x₁.2.1 = x₂.2.1 := by
              have h1 := Nat.mul_div_cancel' (hgcd_1 ▸ Nat.gcd_dvd_right x₁.1.1 x₁.2.1)
              have h2 := Nat.mul_div_cancel' (hgcd_2 ▸ Nat.gcd_dvd_right x₂.1.1 x₂.2.1)
              rw [← h1, ← h2, hk2'_eq]
            have hw_eq : (x₁.1.2 : ℤ) * ((x₁.2.1 / g : ℕ) : ℤ) - (x₁.2.2 : ℤ) * (k₁' : ℤ) =
                (x₂.1.2 : ℤ) * ((x₂.2.1 / g : ℕ) : ℤ) - (x₂.2.2 : ℤ) * (k₁' : ℤ) := by
              have h1 := hw_1.trans hw_2.symm
              rw [hk1_1, hk1_2] at h1
              exact mul_left_cancel₀ ha h1
            dsimp only at hj1_eq
            rw [hj1_eq, hk2'_eq] at hw_eq
            have hj2_eqZ : (x₁.2.2 : ℤ) * (k₁' : ℤ) = (x₂.2.2 : ℤ) * (k₁' : ℤ) := by linarith only [hw_eq]
            have hj2_eq : x₁.2.2 = x₂.2.2 := by
              have hk1'Z : (k₁' : ℤ) ≠ 0 := by omega
              exact_mod_cast mul_right_cancel₀ hk1'Z hj2_eqZ
            cases x₁ with | mk p1 q1 => cases x₂ with | mk p2 q2 =>
              cases p1; cases q1; cases p2; cases q2; simp only at hk1_eq hj1_eq hk2_eq hj2_eq
              subst hk1_eq; subst hj1_eq; subst hk2_eq; subst hj2_eq; rfl
          have hsub_mod : F1.image (fun x => x.1.2) ⊆ (Finset.Icc 1 J).filter (fun j => j % k₁' = x₀.1.2 % k₁') := by
            intro j hj
            obtain ⟨x, hx, rfl⟩ := mem_image.mp hj
            obtain ⟨hxF, hk1_x⟩ := mem_filter.mp hx
            obtain ⟨hxS, hu_x, hw_x⟩ := mem_filter.mp hxF
            obtain ⟨hxP, _, hgcd_x, _, _, _⟩ := mem_filter.mp hxS
            refine mem_filter.mpr ⟨(mem_product.mp (mem_product.mp hxP).1).2, ?_⟩
            have hdgk_pos : 0 < d * g * k₁' := Nat.mul_pos (Nat.mul_pos hd hg1) hk1'_pos
            have hk2'_eq : x.2.1 / g = x₀.2.1 / g :=
              Nat.eq_of_mul_eq_mul_left hdgk_pos (by
                calc d * g * k₁' * (x.2.1 / g) = d * g * (x.1.1 / g) * (x.2.1 / g) := by rw [hk1_x]
                  _ = u := hu_x
                  _ = d * g * (x₀.1.1 / g) * (x₀.2.1 / g) := hu_0.symm
                  _ = d * g * k₁' * (x₀.2.1 / g) := by rw [hk1_0])
            have hw_eq : (x.1.2 : ℤ) * ((x₀.2.1 / g : ℕ) : ℤ) - (x.2.2 : ℤ) * (k₁' : ℤ) =
                (x₀.1.2 : ℤ) * ((x₀.2.1 / g : ℕ) : ℤ) - (x₀.2.2 : ℤ) * (k₁' : ℤ) := by
              have h1 := hw_x.trans hw_0.symm
              rw [hk1_x, hk1_0, hk2'_eq] at h1
              exact mul_left_cancel₀ ha h1
            have hdvd_mul : (k₁' : ℤ) ∣ ((x.1.2 : ℤ) - (x₀.1.2 : ℤ)) * ((x₀.2.1 / g : ℕ) : ℤ) :=
              ⟨(x.2.2 : ℤ) - (x₀.2.2 : ℤ), by linarith only [hw_eq]⟩
            have hcop_12 : Nat.Coprime k₁' (x₀.2.1 / g) := by
              rw [← hk1_0, ← hgcd_0]
              exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ (by have := (mem_Ioc.mp hk1_dy).1; omega))
            have hcopZ : IsCoprime (k₁' : ℤ) ((x₀.2.1 / g : ℕ) : ℤ) := hcop_12.isCoprime
            have hdvd_sub : (k₁' : ℤ) ∣ ((x.1.2 : ℤ) - (x₀.1.2 : ℤ)) :=
              hcopZ.dvd_of_dvd_mul_right hdvd_mul
            have hzeq : (x.1.2 : ZMod k₁') = (x₀.1.2 : ZMod k₁') := by
              have h1 : ((x.1.2 : ℤ) : ZMod k₁') = ((x₀.1.2 : ℤ) : ZMod k₁') :=
                (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr (by simpa [dvd_neg] using hdvd_sub.neg_right)
              simpa only [Int.cast_natCast] using h1
            exact (ZMod.natCast_eq_natCast_iff' x.1.2 x₀.1.2 k₁').mp hzeq
          have hcard_1 : (F1.card : ℝ) ≤ (J : ℝ) / (k₁' : ℝ) + 1 := by
            have hnat : F1.card ≤ ((Finset.Icc 1 J).filter (fun j => j % k₁' = x₀.1.2 % k₁')).card :=
              (Finset.card_image_of_injOn hinj_j1).symm.le.trans (card_le_card hsub_mod)
            exact (Nat.cast_le.mpr hnat).trans (card_filter_mod_eq_le J k₁' (x₀.1.2 % k₁') hk1'_pos)
          have hdiv_le : (J : ℝ) / (k₁' : ℝ) ≤ (g : ℝ) * (J : ℝ) / K := by
            have h1 := div_le_div_of_nonneg_left (Nat.cast_nonneg J) (div_pos hKpos hgpos) hk1'_gt.le
            exact h1.trans_eq (by field_simp [hKpos.ne', hgpos.ne'])
          linarith only [hcard_1, hdiv_le]
        · change (F1.card : ℝ) ≤ _
          rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.card_empty, Nat.cast_zero]; positivity
      rw [hcard_F]
      calc (∑ k₁' ∈ u.divisors, ((F.filter (fun x => x.1.1 / g = k₁')).card : ℝ))
          ≤ ∑ _k₁' ∈ u.divisors, ((g : ℝ) * (J : ℝ) / K + 1) := sum_le_sum hper_k1
        _ = (u.divisors.card : ℝ) * ((g : ℝ) * (J : ℝ) / K + 1) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (C_div * (4 * (d : ℝ) * K ^ 2 / (g : ℝ)) ^ w) * ((g : ℝ) * (J : ℝ) / K + 1) :=
            mul_le_mul_of_nonneg_right ((hdiv_bd hu1).trans
              (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg u) hu_le hw.le) (by linarith only [hCdiv])))
              (by positivity)

    have hper_uk (uk : ℕ × ℕ) (huk : uk ∈ FactorRow.diNaturalWindow U ×ˢ FactorRow.diNaturalWindow W) :
        ‖B uk.1 1 (FouvryCells.diSign neg uk.2)‖ ^ 2 ≤
        M_fib * T ^ 4 * ((S_sh.filter (fun x => mapUW x = uk)).card : ℝ) := by
      let F := S_sh.filter (fun x => d * g * (x.1.1 / g) * (x.2.1 / g) = uk.1 ∧
        a * ((x.1.2 : ℤ) * ((x.2.1 / g : ℕ) : ℤ) - (x.2.2 : ℤ) * ((x.1.1 / g : ℕ) : ℤ)) =
          FouvryCells.diSign neg uk.2)
      have hF_eq : F = S_sh.filter (fun x => mapUW x = uk) := by
        ext x; simp only [F, mem_filter]
        refine ⟨fun ⟨hx, h1, h2⟩ => ⟨hx, Prod.ext h1 ?_⟩, fun ⟨hx, heq⟩ => ⟨hx, congrArg Prod.fst heq, ?_⟩⟩
        · have hs := (hmem_UW x hx).2.2
          have h3 : FouvryCells.diSign neg (mapUW x).2 = FouvryCells.diSign neg uk.2 := hs.symm.trans h2
          unfold FouvryCells.diSign at h3; cases neg <;> simp at h3 <;> exact h3
        · have hs := (hmem_UW x hx).2.2; rw [← congrArg Prod.snd heq]; exact hs
      have hterm_T2 (x : (ℕ × ℕ) × (ℕ × ℕ)) (hx : x ∈ F) :
          ‖η' x.1.1 * φ x.1.2 * starRingEnd ℂ (η' x.2.1 * φ x.2.2)‖ ≤ T ^ 2 := by
        have hxP := (mem_filter.mp (mem_filter.mp hx).1).1
        have hx1 := mem_product.mp (mem_product.mp hxP).1
        have hx2 := mem_product.mp (mem_product.mp hxP).2
        rw [norm_mul, norm_mul, Complex.norm_conj, norm_mul]
        calc ‖η' x.1.1‖ * ‖φ x.1.2‖ * (‖η' x.2.1‖ * ‖φ x.2.2‖)
            ≤ (T * 1) * (T * 1) := mul_le_mul (mul_le_mul (hη' _ hx1.1) (hφ _ hx1.2) (norm_nonneg _) hT)
                (mul_le_mul (hη' _ hx2.1) (hφ _ hx2.2) (norm_nonneg _) hT) (by positivity) (by positivity)
          _ = T ^ 2 := by ring
      have hB_le : ‖B uk.1 1 (FouvryCells.diSign neg uk.2)‖ ≤ (F.card : ℝ) * T ^ 2 := by
        dsimp only [B]; simp only [↓reduceIte]
        calc _ ≤ ∑ _x ∈ F, T ^ 2 := (norm_sum_le _ _).trans (sum_le_sum hterm_T2)
          _ = (F.card : ℝ) * T ^ 2 := by rw [sum_const, nsmul_eq_mul]
      calc ‖B uk.1 1 (FouvryCells.diSign neg uk.2)‖ ^ 2
          ≤ ((F.card : ℝ) * T ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hB_le 2
        _ = (F.card : ℝ) * T ^ 4 * (F.card : ℝ) := by ring
        _ ≤ M_fib * T ^ 4 * (F.card : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hfib_card uk.1 uk.2 (mem_product.mp huk).1) (by positivity))
              (Nat.cast_nonneg _)
        _ = M_fib * T ^ 4 * ((S_sh.filter (fun x => mapUW x = uk)).card : ℝ) := by rw [hF_eq]
    have hsum_card : (∑ uk ∈ FactorRow.diNaturalWindow U ×ˢ FactorRow.diNaturalWindow W,
        ((S_sh.filter (fun x => mapUW x = uk)).card : ℝ)) = (S_sh.card : ℝ) := by
      have h := Finset.card_eq_sum_card_fiberwise (f := mapUW) (s := S_sh)
        (t := FactorRow.diNaturalWindow U ×ˢ FactorRow.diNaturalWindow W)
        (fun x hx => mem_product.mpr ⟨(hmem_UW x hx).1, (hmem_UW x hx).2.1⟩)
      exact_mod_cast h.symm
    have hSsh_card : (S_sh.card : ℝ) ≤ 4 * (K / (g : ℝ)) ^ 2 * (J : ℝ) ^ 2 := by
      let Kg := (dyadicIoc K).filter (fun k => g ∣ k)
      have hKg_card : (Kg.card : ℝ) ≤ 2 * K / (g : ℝ) := by
        have hsub : Kg.image (fun k => k / g) ⊆ Finset.Icc 1 ⌊2 * K / (g : ℝ)⌋₊ := fun m hm => by
          obtain ⟨k, hk, rfl⟩ := mem_image.mp hm
          obtain ⟨hk_dy, hgk⟩ := mem_filter.mp hk
          have hk_pos : 0 < k := by have := (mem_Ioc.mp hk_dy).1; omega
          have hm1 : 1 ≤ k / g := Nat.div_pos (Nat.le_of_dvd hk_pos hgk) hg1
          have hk_hi : (k : ℝ) ≤ 2 * K := (Nat.cast_le.mpr (mem_Ioc.mp hk_dy).2).trans (Nat.floor_le (by positivity))
          have hm_hi : ((k / g : ℕ) : ℝ) ≤ 2 * K / (g : ℝ) := by
            rw [le_div_iff₀ hgpos]
            have hmR : ((k / g : ℕ) : ℝ) * (g : ℝ) = (k : ℝ) := by
              exact_mod_cast (mul_comm _ _).trans (Nat.mul_div_cancel' hgk)
            linarith only [hk_hi, hmR]
          exact mem_Icc.mpr ⟨hm1, Nat.le_floor hm_hi⟩
        have hinj : Set.InjOn (fun k => k / g) (Kg : Set ℕ) := fun k₁ h₁ k₂ h₂ heq => by
          dsimp only at heq
          rw [← Nat.mul_div_cancel' (mem_filter.mp h₁).2, ← Nat.mul_div_cancel' (mem_filter.mp h₂).2, heq]
        have hnat : Kg.card ≤ ⌊2 * K / (g : ℝ)⌋₊ := by
          calc Kg.card = (Kg.image (fun k => k / g)).card := (Finset.card_image_of_injOn hinj).symm
            _ ≤ (Finset.Icc 1 ⌊2 * K / (g : ℝ)⌋₊).card := card_le_card hsub
            _ = ⌊2 * K / (g : ℝ)⌋₊ := by rw [Nat.card_Icc, Nat.add_sub_cancel]
        exact (Nat.cast_le.mpr hnat).trans (Nat.floor_le (by positivity))
      have hsub_S : S_sh ⊆ (Kg ×ˢ Finset.Icc 1 J) ×ˢ (Kg ×ˢ Finset.Icc 1 J) := fun x hx => by
        obtain ⟨hxP, _, hgcd, _, _, _⟩ := mem_filter.mp hx
        have hx1 := mem_product.mp (mem_product.mp hxP).1
        have hx2 := mem_product.mp (mem_product.mp hxP).2
        exact mem_product.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨hx1.1, hgcd ▸ Nat.gcd_dvd_left _ _⟩, hx1.2⟩,
          mem_product.mpr ⟨mem_filter.mpr ⟨hx2.1, hgcd ▸ Nat.gcd_dvd_right _ _⟩, hx2.2⟩⟩
      have hnat : S_sh.card ≤ (Kg.card * J) * (Kg.card * J) := by
        have h1 := card_le_card hsub_S
        rw [card_product, card_product, Nat.card_Icc, Nat.add_sub_cancel] at h1
        exact h1
      have hR : (S_sh.card : ℝ) ≤ ((Kg.card : ℝ) * (J : ℝ)) ^ 2 := by
        have h1 : (S_sh.card : ℝ) ≤ ((Kg.card : ℝ) * (J : ℝ)) * ((Kg.card : ℝ) * (J : ℝ)) := by exact_mod_cast hnat
        linarith only [h1, show ((Kg.card : ℝ) * (J : ℝ)) ^ 2 = ((Kg.card : ℝ) * (J : ℝ)) * ((Kg.card : ℝ) * (J : ℝ)) by ring]
      calc (S_sh.card : ℝ) ≤ ((Kg.card : ℝ) * (J : ℝ)) ^ 2 := hR
        _ ≤ ((2 * K / (g : ℝ)) * (J : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
              (mul_le_mul_of_nonneg_right hKg_card (Nat.cast_nonneg J)) 2
        _ = 4 * (K / (g : ℝ)) ^ 2 * (J : ℝ) ^ 2 := by ring
    calc (∑ uk ∈ FactorRow.diNaturalWindow U ×ˢ FactorRow.diNaturalWindow W,
            ‖B uk.1 1 (FouvryCells.diSign neg uk.2)‖ ^ 2)
        ≤ ∑ uk ∈ FactorRow.diNaturalWindow U ×ˢ FactorRow.diNaturalWindow W,
            M_fib * T ^ 4 * ((S_sh.filter (fun x => mapUW x = uk)).card : ℝ) := sum_le_sum hper_uk
      _ = M_fib * T ^ 4 * ∑ uk ∈ FactorRow.diNaturalWindow U ×ˢ FactorRow.diNaturalWindow W,
            ((S_sh.filter (fun x => mapUW x = uk)).card : ℝ) := (mul_sum _ _ _).symm
      _ = M_fib * T ^ 4 * (S_sh.card : ℝ) := by rw [hsum_card]
      _ ≤ M_fib * T ^ 4 * (4 * (K / (g : ℝ)) ^ 2 * (J : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hSsh_card (by dsimp only [M_fib]; positivity)
      _ = 4 * T ^ 4 * (C_div * (4 * (d : ℝ) * K ^ 2 / (g : ℝ)) ^ w) *
            ((g : ℝ) * (J : ℝ) / K + 1) * ((K / (g : ℝ)) ^ 2 * (J : ℝ) ^ 2) := by
          dsimp only [M_fib]; ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma stage4_shell_geom_le {a : ℤ} (ha : a ≠ 0)
    {ε c₁ c₂ x Q K L M C_DI C_div U W : ℝ} {C_sm d g J : ℕ}
    (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hx16 : 16 ≤ x) (hQ : 1 ≤ Q) (hc1_le : c₁ * x ≤ K * L * M) (hc2_le : K * L * M ≤ c₂ * x)
    (hK : x ^ ε ≤ K) (hL : x ^ ε ≤ L) (hM : x ^ ε ≤ M)
    (hQKL : Q * x ^ ε < K * L) (hQ_med : M * x ^ (-(ε / 8)) < Q)
    (hd1 : 1 ≤ d) (hd_x : (d : ℝ) ≤ x ^ (ε / 1000))
    (hg1 : 1 ≤ g) (hg_le : (g : ℝ) ≤ 2 * K)
    (hJ_ub : (J : ℝ) ≤ 4 * (d : ℝ) * (Q / L) * (Real.log x + 1) ^ C_sm * x ^ (ε / 20))
    (hLsm : (Real.log x + 1) ^ (3 * C_sm) ≤ x ^ (ε / 100))
    (hCDI : 1 ≤ C_DI) (hCdiv : 1 ≤ C_div)
    (hCbig : 1000000 * C_DI * C_div * (1 + c₂) ^ 2 * (1 + c₁⁻¹) ^ 2 * (1 + (a.natAbs : ℝ)) ^ 2 ≤ x ^ (ε / 100))
    (hY100 : (100 * Real.exp 6) ^ 2 ≤ x ^ (1 / 2 : ℝ))
    (hU_lo : (d : ℝ) * K ^ 2 / (g : ℝ) ≤ U) (hU_hi : U ≤ 2 * ((d : ℝ) * K ^ 2 / (g : ℝ)))
    (hW1 : 1 ≤ W) (hW_ub : W ≤ 8 * (a.natAbs : ℝ) * (J : ℝ) * K / (g : ℝ)) :
    let δ_sp := diCompletionLoss (ε / 200)
    (1 < U ∧ W ≤ U ∧ M ≤ x ^ (3 : ℕ) ∧ Q ≤ x ^ (3 : ℕ) ∧ U ≤ x ^ (3 : ℕ) ∧ W ≤ x ^ (3 : ℕ) ∧ 4 * (U * 1) ≤ x ^ (3 : ℕ)) ∧
    (∀ j ∈ Finset.range (secondHRoundIndex (completionHeight δ_sp x 1 Q M) + 1),
      100 * Real.exp 6 ≤ sourceWindowY U 1 Q (secondHWindowScale j) W ∧
      sourceWindowY U 1 Q (secondHWindowScale j) W ≤ x ^ (3 : ℕ)) ∧
    ((J : ℝ) / K ≤ 1) := by
  intro δ_sp
  have hxpos : 0 < x := by linarith only [hx16]
  have hx1 : 1 ≤ x := by linarith only [hx16]
  have hQpos : 0 < Q := by linarith only [hQ]
  have hKpos : 0 < K := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos ε) hK
  have hLpos : 0 < L := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos ε) hL
  have hMpos : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos ε) hM
  have hK1 : 1 ≤ K := (Real.one_le_rpow hx1 hε.le).trans hK
  have hL1 : 1 ≤ L := (Real.one_le_rpow hx1 hε.le).trans hL
  have hM1 : 1 ≤ M := (Real.one_le_rpow hx1 hε.le).trans hM
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hd1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
  have hgpos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg1
  have hg1R : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg1
  have ha1 : (1 : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr ha
  have hLx1 : 1 ≤ Real.log x + 1 := by linarith only [Real.log_nonneg hx1]
  have hLsm1 : (Real.log x + 1) ^ C_sm ≤ x ^ (ε / 100) :=
    (pow_le_pow_right₀ hLx1 (by omega : C_sm ≤ 3 * C_sm)).trans hLsm
  have h12 : 1 ≤ (1 + c₂) ^ 2 := one_le_pow₀ (by linarith only [hc₂])
  have h11 : 1 ≤ (1 + c₁⁻¹) ^ 2 := one_le_pow₀ (by have : 0 < c₁⁻¹ := inv_pos.mpr hc₁; linarith only [this])
  have h1a : 1 ≤ (1 + (a.natAbs : ℝ)) ^ 2 := one_le_pow₀ (by linarith only [ha1])
  have hxe100 : 1000000 ≤ x ^ (ε / 100) := by
    have h1 : (1 : ℝ) ≤ C_DI * C_div * (1 + c₂) ^ 2 * (1 + c₁⁻¹) ^ 2 * (1 + (a.natAbs : ℝ)) ^ 2 :=
      one_le_prod5 hCDI hCdiv h12 h11 h1a
    nlinarith only [h1, hCbig]
  have hc2_sq : c₂ ^ 2 ≤ x ^ (ε / 100) := by
    have h1 : c₂ ^ 2 ≤ (1 + c₂) ^ 2 := by nlinarith only [hc₂]
    have hrest : 1 ≤ 1000000 * C_DI * C_div * (1 + c₁⁻¹) ^ 2 * (1 + (a.natAbs : ℝ)) ^ 2 :=
      one_le_prod5 (by norm_num) hCDI hCdiv h11 h1a
    have hm := le_mul_of_one_le_left (sq_nonneg (1 + c₂)) hrest
    have h2 : (1 + c₂) ^ 2 ≤ 1000000 * C_DI * C_div * (1 + c₂) ^ 2 * (1 + c₁⁻¹) ^ 2 * (1 + (a.natAbs : ℝ)) ^ 2 := by
      linarith only [hm]
    exact h1.trans (h2.trans hCbig)
  have hc2_x : c₂ ≤ x ^ (ε / 100) := by
    have h1 : c₂ ≤ (1 + c₂) ^ 2 := by nlinarith only [hc₂]
    have hrest : 1 ≤ 1000000 * C_DI * C_div * (1 + c₁⁻¹) ^ 2 * (1 + (a.natAbs : ℝ)) ^ 2 :=
      one_le_prod5 (by norm_num) hCDI hCdiv h11 h1a
    have hm := le_mul_of_one_le_left (sq_nonneg (1 + c₂)) hrest
    have h2 : (1 + c₂) ^ 2 ≤ 1000000 * C_DI * C_div * (1 + c₂) ^ 2 * (1 + c₁⁻¹) ^ 2 * (1 + (a.natAbs : ℝ)) ^ 2 := by
      linarith only [hm]
    exact h1.trans (h2.trans hCbig)
  have hK_le_x : K ≤ c₂ * x := by
    have hLM1 : 1 ≤ L * M := one_le_mul_of_one_le_of_one_le hL1 hM1
    nlinarith only [hc2_le, hLM1, hKpos]
  have hM_le_x : M ≤ c₂ * x := by
    have hKL1 : 1 ≤ K * L := one_le_mul_of_one_le_of_one_le hK1 hL1
    nlinarith only [hc2_le, hKL1, hMpos]
  have hQ_le_x : Q ≤ c₂ * x := by
    have hQKL' : Q ≤ K * L := by
      have h1 : 1 ≤ x ^ ε := Real.one_le_rpow hx1 hε.le
      nlinarith only [hQKL, h1, hQpos]
    have hKL0 : 0 ≤ K * L := mul_nonneg hKpos.le hLpos.le
    have hKL_le : K * L ≤ c₂ * x := by nlinarith only [hc2_le, hM1, hKL0]
    exact hQKL'.trans hKL_le
  have hQ_div_KL : Q / (K * L) ≤ x ^ (-ε) := by
    rw [Real.rpow_neg hxpos.le, ← one_div, div_le_iff₀ (mul_pos hKpos hLpos)]
    have h1 : Q ≤ K * L / x ^ ε := (le_div_iff₀ (Real.rpow_pos_of_pos hxpos ε)).mpr hQKL.le
    calc Q ≤ K * L / x ^ ε := h1
      _ = 1 / x ^ ε * (K * L) := by ring
  have hJ_div_dK : (J : ℝ) / ((d : ℝ) * K) ≤ 4 * x ^ (-(94 * ε / 100)) := by
    calc (J : ℝ) / ((d : ℝ) * K)
        ≤ (4 * (d : ℝ) * (Q / L) * (Real.log x + 1) ^ C_sm * x ^ (ε / 20)) / ((d : ℝ) * K) :=
          div_le_div_of_nonneg_right hJ_ub (by positivity)
      _ = 4 * (Q / (K * L)) * (Real.log x + 1) ^ C_sm * x ^ (ε / 20) := by field_simp [hdpos.ne', hKpos.ne', hLpos.ne']
      _ ≤ 4 * x ^ (-ε) * x ^ (ε / 100) * x ^ (ε / 20) :=
          mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hQ_div_KL (by norm_num))
            hLsm1 (by positivity) (by positivity)) (Real.rpow_nonneg hxpos.le _)
      _ = 4 * x ^ (-(94 * ε / 100)) := by rw [mul_assoc, mul_assoc, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; congr 2; ring
  have hJ_div_K : (J : ℝ) / K ≤ 1 := by
    have h1 : (J : ℝ) / K = (d : ℝ) * ((J : ℝ) / ((d : ℝ) * K)) := by field_simp [hdpos.ne', hKpos.ne']
    rw [h1]
    have h4 : (4 : ℝ) ≤ x ^ (ε / 100) := (by norm_num : (4 : ℝ) ≤ 1000000).trans hxe100
    calc (d : ℝ) * ((J : ℝ) / ((d : ℝ) * K))
        ≤ x ^ (ε / 1000) * (4 * x ^ (-(94 * ε / 100))) := mul_le_mul hd_x hJ_div_dK (by positivity) (by positivity)
      _ ≤ x ^ (ε / 1000) * (x ^ (ε / 100) * x ^ (-(94 * ε / 100))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hxpos.le _)) (by positivity)
      _ = x ^ (-(929 * ε / 1000)) := by rw [← mul_assoc, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; congr 1; ring
      _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith only [hε])
  have hU_gt1 : 1 < U := by
    have hK_ge4 : 4 ≤ K := (by norm_num : (4 : ℝ) ≤ 1000000).trans
      (hxe100.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε])).trans hK))
    have h1 : K / 2 ≤ (d : ℝ) * K ^ 2 / (g : ℝ) := by
      rw [div_le_div_iff₀ zero_lt_two hgpos]
      have hm1 : K * (g : ℝ) ≤ 2 * K ^ 2 := by rw [sq]; nlinarith only [hg_le, hKpos]
      have hm2 : 2 * K ^ 2 ≤ 2 * ((d : ℝ) * K ^ 2) := by nlinarith only [hd1R, sq_nonneg K]
      linarith only [hm1, hm2]
    linarith only [hK_ge4, h1, hU_lo]
  have hW_le_U : W ≤ U := by
    have h32a : 32 * (a.natAbs : ℝ) ≤ x ^ (ε / 100) := by
      have h1 : 32 * (a.natAbs : ℝ) ≤ 1000000 * (1 + (a.natAbs : ℝ)) ^ 2 := by nlinarith only [ha1]
      have hrest : 1 ≤ C_DI * C_div * (1 + c₂) ^ 2 * (1 + c₁⁻¹) ^ 2 := one_le_prod4 hCDI hCdiv h12 h11
      have hm := le_mul_of_one_le_left (show 0 ≤ 1000000 * (1 + (a.natAbs : ℝ)) ^ 2 by positivity) hrest
      have h2 : 1000000 * (1 + (a.natAbs : ℝ)) ^ 2 ≤
          1000000 * C_DI * C_div * (1 + c₂) ^ 2 * (1 + c₁⁻¹) ^ 2 * (1 + (a.natAbs : ℝ)) ^ 2 := by
        linarith only [hm]
      exact h1.trans (h2.trans hCbig)
    have hW_ratio : 8 * (a.natAbs : ℝ) * (J : ℝ) * K / (g : ℝ) ≤ (d : ℝ) * K ^ 2 / (g : ℝ) := by
      have hfac : 8 * (a.natAbs : ℝ) * ((J : ℝ) / ((d : ℝ) * K)) ≤ 1 := by
        calc 8 * (a.natAbs : ℝ) * ((J : ℝ) / ((d : ℝ) * K))
            ≤ 8 * (a.natAbs : ℝ) * (4 * x ^ (-(94 * ε / 100))) := mul_le_mul_of_nonneg_left hJ_div_dK (by positivity)
          _ = (32 * (a.natAbs : ℝ)) * x ^ (-(94 * ε / 100)) := by ring
          _ ≤ x ^ (ε / 100) * x ^ (-(94 * ε / 100)) := mul_le_mul_of_nonneg_right h32a (Real.rpow_nonneg hxpos.le _)
          _ = x ^ (-(93 * ε / 100)) := by rw [← Real.rpow_add hxpos]; congr 1; ring
          _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith only [hε])
      have hmul := mul_le_mul_of_nonneg_right hfac (show 0 ≤ (d : ℝ) * K ^ 2 / (g : ℝ) by positivity)
      rw [one_mul] at hmul
      refine (by field_simp [hdpos.ne', hKpos.ne', hgpos.ne'] : _ = _).trans_le hmul
    exact hW_ub.trans (hW_ratio.trans hU_lo)
  have hc2x_le : c₂ * x ≤ x ^ (3 / 2 : ℝ) := by
    calc c₂ * x ≤ x ^ (ε / 100) * x := mul_le_mul_of_nonneg_right hc2_x hxpos.le
      _ = x ^ (ε / 100 + 1) := by rw [Real.rpow_add hxpos, Real.rpow_one]
      _ ≤ x ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε1])
  have hx32_3 : x ^ (3 / 2 : ℝ) ≤ x ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast x 3]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hM_x3 : M ≤ x ^ (3 : ℕ) := hM_le_x.trans (hc2x_le.trans hx32_3)
  have hQ_x3 : Q ≤ x ^ (3 : ℕ) := hQ_le_x.trans (hc2x_le.trans hx32_3)
  have h4U_x3 : 4 * (U * 1) ≤ x ^ (3 : ℕ) := by
    have h8 : (8 : ℝ) ≤ x ^ (ε / 100) := (by norm_num : (8 : ℝ) ≤ 1000000).trans hxe100
    have hK2 : K ^ 2 ≤ c₂ ^ 2 * x ^ (2 : ℕ) := (pow_le_pow_left₀ hKpos.le hK_le_x 2).trans_eq (by ring)
    calc 4 * (U * 1) = 4 * U := by ring
      _ ≤ 4 * (2 * ((d : ℝ) * K ^ 2 / (g : ℝ))) := mul_le_mul_of_nonneg_left hU_hi (by norm_num)
      _ ≤ 8 * ((d : ℝ) * K ^ 2) := by
          have := div_le_self (show 0 ≤ (d : ℝ) * K ^ 2 by positivity) hg1R; linarith only [this]
      _ ≤ x ^ (ε / 100) * (x ^ (ε / 1000) * (x ^ (ε / 100) * x ^ (2 : ℕ))) := by
          have h1 : K ^ 2 ≤ x ^ (ε / 100) * x ^ (2 : ℕ) := hK2.trans (mul_le_mul_of_nonneg_right hc2_sq (sq_nonneg x))
          exact mul_le_mul h8 (mul_le_mul hd_x h1 (sq_nonneg K) (by positivity)) (by positivity) (by positivity)
      _ = x ^ (2 + 21 * ε / 1000) := by
          rw [← Real.rpow_natCast x 2, ← mul_assoc, ← mul_assoc, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
          congr 1; norm_num; ring
      _ ≤ x ^ (3 : ℕ) := by rw [← Real.rpow_natCast x 3]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε1])
  have hU_x3 : U ≤ x ^ (3 : ℕ) := by linarith only [h4U_x3, hU_gt1]
  have hW_x3 : W ≤ x ^ (3 : ℕ) := hW_le_U.trans hU_x3
  have hY_all : ∀ j ∈ Finset.range (secondHRoundIndex (completionHeight δ_sp x 1 Q M) + 1),
      100 * Real.exp 6 ≤ sourceWindowY U 1 Q (secondHWindowScale j) W ∧
      sourceWindowY U 1 Q (secondHWindowScale j) W ≤ x ^ (3 : ℕ) := by
    intro j hj
    let P := secondHWindowScale j
    have hP1 : 1 ≤ P := secondHWindowScale_one_le j
    have hP0 : 0 < P := zero_lt_one.trans_le hP1
    have hU0 : 0 < U := zero_lt_one.trans hU_gt1
    have hW0 : 0 < W := zero_lt_one.trans_le hW1
    constructor
    · have hδ_pos : 0 < δ_sp := lt_min (by norm_num) (by positivity)
      have hδ_le : δ_sp ≤ ε / 40000 := (min_le_right _ _).trans (by linarith only [hε])
      let Yc := completionHeight δ_sp x 1 Q M
      have hYc1 : 1 ≤ Yc := (by norm_num : (1 : ℝ) ≤ 2).trans (completionHeight_ge_two hx1 hδ_pos.le)
      have hj' : j ≤ secondHRoundIndex Yc := Nat.le_of_lt_succ (mem_range.mp hj)
      have hend : secondHWindowEnd j ≤ secondHRoundHeight Yc :=
        Nat.sub_le_sub_right (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide) hj')) 1
      have hP_le : P ≤ 15 * x ^ δ_sp * max 1 (Q / M) := by
        have h3Y : (secondHWindowEnd j : ℝ) ≤ 3 * Yc :=
          (Nat.cast_le.mpr hend).trans (secondHRoundHeight_bounds hYc1).2
        have hsc : P ≤ 3 / 2 * Yc := by unfold P secondHWindowScale; linarith only [h3Y]
        dsimp only [Yc] at hsc; unfold completionHeight at hsc
        rw [one_mul] at hsc; linarith only [hsc]
      have hP_W_le : P * W ≤ 480 * (a.natAbs : ℝ) * (d : ℝ) * (Q / L) * (Real.log x + 1) ^ C_sm *
          x ^ (δ_sp + ε / 20) * (K / (g : ℝ)) * max 1 (Q / M) := by
        have hW' : W ≤ 32 * (a.natAbs : ℝ) * (d : ℝ) * (Q / L) * (Real.log x + 1) ^ C_sm * x ^ (ε / 20) * (K / (g : ℝ)) := by
          calc W ≤ 8 * (a.natAbs : ℝ) * (J : ℝ) * K / (g : ℝ) := hW_ub
            _ ≤ 8 * (a.natAbs : ℝ) * (4 * (d : ℝ) * (Q / L) * (Real.log x + 1) ^ C_sm * x ^ (ε / 20)) * K / (g : ℝ) :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hJ_ub (by positivity)) hKpos.le) hgpos.le
            _ = _ := by ring
        calc P * W ≤ (15 * x ^ δ_sp * max 1 (Q / M)) *
              (32 * (a.natAbs : ℝ) * (d : ℝ) * (Q / L) * (Real.log x + 1) ^ C_sm * x ^ (ε / 20) * (K / (g : ℝ))) :=
              mul_le_mul hP_le hW' hW0.le (by positivity)
          _ = 480 * (a.natAbs : ℝ) * (d : ℝ) * (Q / L) * (Real.log x + 1) ^ C_sm *
              (x ^ δ_sp * x ^ (ε / 20)) * (K / (g : ℝ)) * max 1 (Q / M) := by ring
          _ = _ := by rw [← Real.rpow_add hxpos]
      have hQKL_max : c₁ * x ^ (1 - ε / 8) ≤ Q * K * L / max 1 (Q / M) := by
        have hmax_pos : 0 < max 1 (Q / M) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        rw [le_div_iff₀ hmax_pos]
        rcases le_total 1 (Q / M) with hle | hge
        · rw [max_eq_right hle]
          have h1 : c₁ * x ^ (1 - ε / 8) ≤ K * L * M := by
            have hx_le : x ^ (1 - ε / 8) ≤ x := by
              conv_rhs => rw [← Real.rpow_one x]
              exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε])
            exact (mul_le_mul_of_nonneg_left hx_le hc₁.le).trans hc1_le
          have h2 : (K * L * M) * (Q / M) = Q * K * L := by field_simp [hMpos.ne']
          exact (mul_le_mul_of_nonneg_right h1 (div_nonneg hQpos.le hMpos.le)).trans_eq h2
        · rw [max_eq_left hge, mul_one]
          have h1 : (K * L * M) * x ^ (-(ε / 8)) ≤ Q * K * L := by
            have hm := mul_le_mul_of_nonneg_right hQ_med.le (mul_pos hKpos hLpos).le
            linarith only [hm, show M * x ^ (-(ε / 8)) * (K * L) = (K * L * M) * x ^ (-(ε / 8)) by ring,
              show Q * (K * L) = Q * K * L by ring]
          calc c₁ * x ^ (1 - ε / 8) = (c₁ * x) * x ^ (-(ε / 8)) := by
                rw [mul_assoc]; congr 1
                rw [show (1 - ε / 8 : ℝ) = 1 + -(ε / 8) by ring, Real.rpow_add hxpos, Real.rpow_one]
            _ ≤ (K * L * M) * x ^ (-(ε / 8)) := mul_le_mul_of_nonneg_right hc1_le (Real.rpow_nonneg hxpos.le _)
            _ ≤ Q * K * L := h1
      have hden_le : (2 * Real.pi) ^ 2 * (P * W) ≤ (1 / x ^ (1 / 2 : ℝ)) * (Q ^ 2 * U) := by
        have hpi2 : (2 * Real.pi) ^ 2 ≤ 64 := by nlinarith only [Real.pi_lt_four, Real.pi_pos]
        have hconst : 64 * 480 * (a.natAbs : ℝ) * c₁⁻¹ ≤ x ^ (ε / 100) := by
          have ha_le : (a.natAbs : ℝ) ≤ (1 + (a.natAbs : ℝ)) ^ 2 := by nlinarith only [ha1]
          have hc_le : c₁⁻¹ ≤ (1 + c₁⁻¹) ^ 2 := by have : 0 < c₁⁻¹ := inv_pos.mpr hc₁; nlinarith only [this]
          have h1 : 64 * 480 * (a.natAbs : ℝ) * c₁⁻¹ ≤ 1000000 * (1 + c₁⁻¹) ^ 2 * (1 + (a.natAbs : ℝ)) ^ 2 := by
            have hm := mul_le_mul hc_le ha_le (by positivity) (by positivity)
            nlinarith only [hm, show (0 : ℝ) ≤ (1 + c₁⁻¹) ^ 2 * (1 + (a.natAbs : ℝ)) ^ 2 by positivity]
          have hrest : 1 ≤ C_DI * C_div * (1 + c₂) ^ 2 :=
            one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hCDI hCdiv) h12
          have hm := le_mul_of_one_le_left (show 0 ≤ 1000000 * (1 + c₁⁻¹) ^ 2 * (1 + (a.natAbs : ℝ)) ^ 2 by positivity) hrest
          have h2 : 1000000 * (1 + c₁⁻¹) ^ 2 * (1 + (a.natAbs : ℝ)) ^ 2 ≤
              1000000 * C_DI * C_div * (1 + c₂) ^ 2 * (1 + c₁⁻¹) ^ 2 * (1 + (a.natAbs : ℝ)) ^ 2 := by
            linarith only [hm]
          exact h1.trans (h2.trans hCbig)
        have hmax_pos : 0 < max 1 (Q / M) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        have hmax_le : max 1 (Q / M) ≤ Q * K * L * c₁⁻¹ * x ^ (-(1 - ε / 8)) := by
          have h1 := (le_div_iff₀ hmax_pos).mp hQKL_max
          have h2 : max 1 (Q / M) ≤ Q * K * L / (c₁ * x ^ (1 - ε / 8)) := (le_div_iff₀ (by positivity)).mpr (by linarith only [h1])
          exact h2.trans_eq (by rw [Real.rpow_neg hxpos.le]; field_simp [hc₁.ne', (Real.rpow_pos_of_pos hxpos _).ne'])
        calc (2 * Real.pi) ^ 2 * (P * W)
            ≤ 64 * (480 * (a.natAbs : ℝ) * (d : ℝ) * (Q / L) * (Real.log x + 1) ^ C_sm *
                x ^ (δ_sp + ε / 20) * (K / (g : ℝ)) * max 1 (Q / M)) :=
              mul_le_mul hpi2 hP_W_le (by positivity) (by norm_num)
          _ ≤ 64 * (480 * (a.natAbs : ℝ) * (d : ℝ) * (Q / L) * (Real.log x + 1) ^ C_sm *
                x ^ (δ_sp + ε / 20) * (K / (g : ℝ)) * (Q * K * L * c₁⁻¹ * x ^ (-(1 - ε / 8)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmax_le (by positivity)) (by norm_num)
          _ = (64 * 480 * (a.natAbs : ℝ) * c₁⁻¹) * (Real.log x + 1) ^ C_sm *
                (x ^ (δ_sp + ε / 20) * x ^ (-(1 - ε / 8))) * (Q ^ 2 * ((d : ℝ) * K ^ 2 / (g : ℝ))) := by
              field_simp [hLpos.ne', hgpos.ne']
          _ ≤ x ^ (ε / 100) * x ^ (ε / 100) * x ^ (δ_sp + ε / 20 - (1 - ε / 8)) * (Q ^ 2 * U) := by
              rw [← Real.rpow_add hxpos, show δ_sp + ε / 20 + -(1 - ε / 8) = δ_sp + ε / 20 - (1 - ε / 8) by ring]
              exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul hconst hLsm1 (by positivity) (by positivity))
                (Real.rpow_nonneg hxpos.le _)) (mul_le_mul_of_nonneg_left hU_lo (sq_nonneg Q)) (by positivity) (by positivity)
          _ = x ^ (δ_sp + ε / 20 + ε / 8 + ε / 50 - 1) * (Q ^ 2 * U) := by
              rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; congr 2; ring
          _ ≤ x ^ (-(1 / 2 : ℝ)) * (Q ^ 2 * U) :=
              mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hδ_le, hε1])) (by positivity)
          _ = (1 / x ^ (1 / 2 : ℝ)) * (Q ^ 2 * U) := by rw [Real.rpow_neg hxpos.le, inv_eq_one_div]
      have hY_sq : (100 * Real.exp 6) ^ 2 ≤ sourceWindowY U 1 Q P W ^ 2 := by
        unfold sourceWindowY
        conv_rhs => rw [one_mul, div_pow, mul_pow, mul_pow, Real.sq_sqrt hU0.le, Real.sq_sqrt (mul_pos hP0 hW0).le]
        rw [le_div_iff₀ (by positivity)]
        calc (100 * Real.exp 6) ^ 2 * ((2 * Real.pi) ^ 2 * (P * W))
            ≤ x ^ (1 / 2 : ℝ) * ((1 / x ^ (1 / 2 : ℝ)) * (Q ^ 2 * U)) :=
              mul_le_mul hY100 hden_le (by positivity) (by positivity)
          _ = Q ^ 2 * U := by field_simp [(Real.rpow_pos_of_pos hxpos _).ne']
      exact le_of_sq_le_sq hY_sq (by unfold sourceWindowY; positivity)
    · unfold sourceWindowY
      have hden_ge1 : 1 ≤ 2 * Real.pi * Real.sqrt (P * W) := by
        have h1 : 1 ≤ Real.sqrt (P * W) := by rw [Real.le_sqrt zero_le_one (by positivity)]; nlinarith only [hP1, hW1]
        nlinarith only [Real.pi_gt_three, h1]
      have hsqrtU : Real.sqrt U ≤ x ^ (3 / 2 : ℝ) := by
        rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
        rw [← Real.rpow_natCast (x ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hxpos.le,
          show (3 / 2 : ℝ) * (2 : ℕ) = 3 by norm_num, Real.rpow_ofNat]
        exact hU_x3
      calc 1 * Q * Real.sqrt U / (2 * Real.pi * Real.sqrt (P * W))
          ≤ 1 * Q * Real.sqrt U := div_le_self (by positivity) hden_ge1
        _ = Q * Real.sqrt U := by ring
        _ ≤ x ^ (3 / 2 : ℝ) * x ^ (3 / 2 : ℝ) := mul_le_mul (hQ_le_x.trans hc2x_le) hsqrtU (Real.sqrt_nonneg _) (by positivity)
        _ = x ^ (3 : ℕ) := by rw [← Real.rpow_add hxpos, show (3 / 2 : ℝ) + 3 / 2 = (3 : ℕ) by norm_num, Real.rpow_natCast]
  exact ⟨⟨hU_gt1, hW_le_U, hM_x3, hQ_x3, hU_x3, hW_x3, h4U_x3⟩, hY_all, hJ_div_K⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma stage4_shell_monomials_le {a : ℤ} (ha : a ≠ 0)
    {ε c₁ c₂ x Q K L M C_DI C_div U W : ℝ} {C_sm d g J : ℕ}
    (hε : 0 < ε) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hx16 : 16 ≤ x) (hQ : 1 ≤ Q) (hc1_le : c₁ * x ≤ K * L * M) (hc2_le : K * L * M ≤ c₂ * x)
    (hK : x ^ ε ≤ K) (hL : x ^ ε ≤ L) (hM : x ^ ε ≤ M)
    (hK3Q : K ^ 3 * Q < L * x ^ (1 - ε)) (hKQ2 : K * Q ^ 2 < L * x ^ (1 - ε))
    (hQ_med : M * x ^ (-(ε / 8)) < Q)
    (hd1 : 1 ≤ d) (hg1 : 1 ≤ g)
    (hJ_ub : (J : ℝ) ≤ 4 * (d : ℝ) * (Q / L) * (Real.log x + 1) ^ C_sm * x ^ (ε / 20))
    (hLsm : (Real.log x + 1) ^ (3 * C_sm) ≤ x ^ (ε / 100))
    (hCDI : 1 ≤ C_DI) (hCdiv : 1 ≤ C_div)
    (hCbig : 1000000 * C_DI * C_div * (1 + c₂) ^ 2 * (1 + c₁⁻¹) ^ 2 * (1 + (a.natAbs : ℝ)) ^ 2 ≤ x ^ (ε / 100))
    (hU_gt1 : 1 < U) (hU_hi : U ≤ 2 * ((d : ℝ) * K ^ 2 / (g : ℝ)))
    (hW_ub : W ≤ 8 * (a.natAbs : ℝ) * (J : ℝ) * K / (g : ℝ)) :
    let M_pre : ℝ := 8 * C_DI * C_div * x ^ (ε / 50)
    let Target : ℝ := (1 / (g : ℝ) ^ 2) * (d : ℝ) ^ 4 * K ^ 4 * M ^ 2 * Q ^ 2
    M_pre * (2 * Q ^ 2 * U + 2 * Q * M * U ^ 2 + 2 * Q ^ 2 * M * U + M ^ 2 * W * U) *
      ((K ^ 2 / (g : ℝ)) * (J : ℝ) ^ 2) ≤ Target * x ^ (-(3 * ε / 4)) := by
  intro M_pre Target
  have hxpos : 0 < x := by linarith only [hx16]
  have hx1 : 1 ≤ x := by linarith only [hx16]
  have hQpos : 0 < Q := by linarith only [hQ]
  have hKpos : 0 < K := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos ε) hK
  have hLpos : 0 < L := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos ε) hL
  have hMpos : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos ε) hM
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hd1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
  have hgpos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg1
  have hg1R : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg1
  have ha1 : (1 : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr ha
  have hLx1 : 1 ≤ Real.log x + 1 := by linarith only [Real.log_nonneg hx1]
  have hLsm2 : (Real.log x + 1) ^ (2 * C_sm) ≤ x ^ (ε / 100) :=
    (pow_le_pow_right₀ hLx1 (by omega : 2 * C_sm ≤ 3 * C_sm)).trans hLsm
  have hT_pos : 0 < Target := by dsimp only [Target]; positivity
  have hT_rew : (1 / 4 : ℝ) * Target * x ^ (-(3 * ε / 4)) = Target * ((1 / 4 : ℝ) * x ^ (-(3 * ε / 4))) := by ring
  have hJd_le : (J : ℝ) / (d : ℝ) ≤ 4 * (Q / L) * (Real.log x + 1) ^ C_sm * x ^ (ε / 20) := by
    rw [div_le_iff₀ hdpos]; linarith only [hJ_ub]
  have hJd2_le : ((J : ℝ) / (d : ℝ)) ^ 2 ≤ 16 * (Q / L) ^ 2 * x ^ (ε / 100) * x ^ (ε / 10) := by
    calc ((J : ℝ) / (d : ℝ)) ^ 2
        ≤ (4 * (Q / L) * (Real.log x + 1) ^ C_sm * x ^ (ε / 20)) ^ 2 := pow_le_pow_left₀ (by positivity) hJd_le 2
      _ = 16 * (Q / L) ^ 2 * (Real.log x + 1) ^ (2 * C_sm) * x ^ (ε / 10) := by
          rw [mul_pow, mul_pow, mul_pow, ← pow_mul, mul_comm C_sm 2, ← Real.rpow_natCast (x ^ (ε / 20)) 2,
            ← Real.rpow_mul hxpos.le, show ε / 20 * (2 : ℕ) = ε / 10 by norm_num; ring]; ring
      _ ≤ 16 * (Q / L) ^ 2 * x ^ (ε / 100) * x ^ (ε / 10) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLsm2 (by positivity)) (Real.rpow_nonneg hxpos.le _)
  have hJd3_le : ((J : ℝ) / (d : ℝ)) ^ 3 ≤ 64 * (Q / L) ^ 3 * x ^ (ε / 100) * x ^ (3 * ε / 20) := by
    calc ((J : ℝ) / (d : ℝ)) ^ 3
        ≤ (4 * (Q / L) * (Real.log x + 1) ^ C_sm * x ^ (ε / 20)) ^ 3 := pow_le_pow_left₀ (by positivity) hJd_le 3
      _ = 64 * (Q / L) ^ 3 * (Real.log x + 1) ^ (3 * C_sm) * x ^ (3 * ε / 20) := by
          rw [mul_pow, mul_pow, mul_pow, ← pow_mul, mul_comm C_sm 3, ← Real.rpow_natCast (x ^ (ε / 20)) 3,
            ← Real.rpow_mul hxpos.le, show ε / 20 * (3 : ℕ) = 3 * ε / 20 by norm_num; ring]; ring
      _ ≤ 64 * (Q / L) ^ 3 * x ^ (ε / 100) * x ^ (3 * ε / 20) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLsm (by positivity)) (Real.rpow_nonneg hxpos.le _)
  have hCabs (A_c : ℝ) (hAc : A_c ≤ 250000) :
      A_c * C_DI * C_div * (1 + c₂) ^ 2 * (1 + c₁⁻¹) ^ 2 * (1 + (a.natAbs : ℝ)) ^ 2 ≤ (1 / 4 : ℝ) * x ^ (ε / 100) := by
    have hnn : 0 ≤ C_DI * C_div * (1 + c₂) ^ 2 * (1 + c₁⁻¹) ^ 2 * (1 + (a.natAbs : ℝ)) ^ 2 := by positivity
    have h1 := mul_le_mul_of_nonneg_right hAc hnn
    linarith only [h1, hCbig]
  have h1e_split : x ^ (1 - ε) = x * x ^ (-ε) := by
    rw [show (1 - ε : ℝ) = 1 + -ε by ring, Real.rpow_add hxpos, Real.rpow_one]
  have hT1 : M_pre * (2 * Q ^ 2 * U) * ((K ^ 2 / (g : ℝ)) * (J : ℝ) ^ 2) ≤ (1 / 4 : ℝ) * Target * x ^ (-(3 * ε / 4)) := by
    have hKQ_sq : (K * Q) ^ 2 ≤ c₂ * x ^ (2 - 2 * ε) := by
      have hKL_le : K * L ≤ c₂ * x ^ (1 - ε) := by
        have h1 : K * L * x ^ ε ≤ c₂ * x := (mul_le_mul_of_nonneg_left hM (mul_pos hKpos hLpos).le).trans hc2_le
        calc K * L ≤ c₂ * x / x ^ ε := (le_div_iff₀ (Real.rpow_pos_of_pos hxpos ε)).mpr h1
          _ = c₂ * x ^ (1 - ε) := by rw [mul_div_assoc, Real.rpow_sub hxpos, Real.rpow_one]
      calc (K * Q) ^ 2 = K * (K * Q ^ 2) := by ring
        _ ≤ K * (L * x ^ (1 - ε)) := mul_le_mul_of_nonneg_left hKQ2.le hKpos.le
        _ = (K * L) * x ^ (1 - ε) := by ring
        _ ≤ (c₂ * x ^ (1 - ε)) * x ^ (1 - ε) := mul_le_mul_of_nonneg_right hKL_le (Real.rpow_nonneg hxpos.le _)
        _ = c₂ * x ^ (2 - 2 * ε) := by rw [mul_assoc, ← Real.rpow_add hxpos]; congr 2; ring
    have hQLM_sq : (Q / (L * M)) ^ 2 ≤ c₂ * c₁⁻¹ ^ 2 * x ^ (-(2 * ε)) := by
      have h1 : (Q / (L * M)) ^ 2 = (K * Q) ^ 2 / (K * L * M) ^ 2 := by field_simp [hKpos.ne', hLpos.ne', hMpos.ne']
      rw [h1]
      calc (K * Q) ^ 2 / (K * L * M) ^ 2
          ≤ (c₂ * x ^ (2 - 2 * ε)) / (c₁ * x) ^ 2 :=
            div_le_div₀ (by positivity) hKQ_sq (by positivity) (pow_le_pow_left₀ (by positivity) hc1_le 2)
        _ = c₂ * c₁⁻¹ ^ 2 * x ^ (-(2 * ε)) := by
            have h2e : x ^ (2 - 2 * ε) = x ^ (2 : ℕ) * x ^ (-(2 * ε)) := by
              rw [show (2 - 2 * ε : ℝ) = (2 : ℕ) + -(2 * ε) by norm_num; ring, Real.rpow_add hxpos, Real.rpow_natCast]
            rw [h2e, mul_pow]; field_simp [hc₁.ne', hxpos.ne']
    have hratio : M_pre * (2 * Q ^ 2 * (2 * ((d : ℝ) * K ^ 2 / (g : ℝ)))) * ((K ^ 2 / (g : ℝ)) * (J : ℝ) ^ 2) ≤
        (1 / 4 : ℝ) * Target * x ^ (-(3 * ε / 4)) := by
      have hrew : M_pre * (2 * Q ^ 2 * (2 * ((d : ℝ) * K ^ 2 / (g : ℝ)))) * ((K ^ 2 / (g : ℝ)) * (J : ℝ) ^ 2) =
          Target * (4 * M_pre * (1 / (d : ℝ)) * (((J : ℝ) / (d : ℝ)) ^ 2 / M ^ 2)) := by
        dsimp only [Target]; field_simp [hdpos.ne', hgpos.ne', hKpos.ne', hMpos.ne', hQpos.ne']; ring
      rw [hrew, hT_rew]
      refine mul_le_mul_of_nonneg_left ?_ hT_pos.le
      have hd_inv : (1 : ℝ) / (d : ℝ) ≤ 1 := (div_le_one hdpos).mpr hd1R
      have hcore : ((J : ℝ) / (d : ℝ)) ^ 2 / M ^ 2 ≤ 16 * (c₂ * c₁⁻¹ ^ 2) * x ^ (ε / 100) * x ^ (ε / 10) * x ^ (-(2 * ε)) := by
        calc _ ≤ (16 * (Q / L) ^ 2 * x ^ (ε / 100) * x ^ (ε / 10)) / M ^ 2 := div_le_div_of_nonneg_right hJd2_le (sq_nonneg M)
          _ = 16 * (Q / (L * M)) ^ 2 * x ^ (ε / 100) * x ^ (ε / 10) := by field_simp [hLpos.ne', hMpos.ne']
          _ ≤ 16 * (c₂ * c₁⁻¹ ^ 2 * x ^ (-(2 * ε))) * x ^ (ε / 100) * x ^ (ε / 10) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQLM_sq (by norm_num))
                (Real.rpow_nonneg hxpos.le _)) (Real.rpow_nonneg hxpos.le _)
          _ = _ := by ring
      have hc_le : 512 * C_DI * C_div * (c₂ * c₁⁻¹ ^ 2) ≤ (1 / 4 : ℝ) * x ^ (ε / 100) := by
        have h1 : c₂ * c₁⁻¹ ^ 2 ≤ (1 + c₂) ^ 2 * (1 + c₁⁻¹) ^ 2 * (1 + (a.natAbs : ℝ)) ^ 2 := by
          have hc2' : c₂ ≤ (1 + c₂) ^ 2 := by nlinarith only [hc₂]
          have hc1' : c₁⁻¹ ^ 2 ≤ (1 + c₁⁻¹) ^ 2 := by have : 0 < c₁⁻¹ := inv_pos.mpr hc₁; nlinarith only [this]
          have ha' : 1 ≤ (1 + (a.natAbs : ℝ)) ^ 2 := one_le_pow₀ (by linarith only [ha1])
          exact (mul_le_mul hc2' hc1' (by positivity) (by positivity)).trans (le_mul_of_one_le_right (by positivity) ha')
        exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (by linarith only [hCabs 512 (by norm_num)])
      calc 4 * M_pre * (1 / (d : ℝ)) * (((J : ℝ) / (d : ℝ)) ^ 2 / M ^ 2)
          ≤ 4 * M_pre * 1 * (16 * (c₂ * c₁⁻¹ ^ 2) * x ^ (ε / 100) * x ^ (ε / 10) * x ^ (-(2 * ε))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hd_inv (by dsimp only [M_pre]; positivity)) hcore (by positivity) (by dsimp only [M_pre]; positivity)
        _ = (512 * C_DI * C_div * (c₂ * c₁⁻¹ ^ 2)) * (x ^ (ε / 50) * x ^ (ε / 100) * x ^ (ε / 10) * x ^ (-(2 * ε))) := by
            dsimp only [M_pre]; ring
        _ ≤ ((1 / 4 : ℝ) * x ^ (ε / 100)) * (x ^ (ε / 50) * x ^ (ε / 100) * x ^ (ε / 10) * x ^ (-(2 * ε))) :=
            mul_le_mul_of_nonneg_right hc_le (by positivity)
        _ = (1 / 4 : ℝ) * x ^ (-(186 * ε / 100)) := by
            rw [mul_assoc, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
            congr 2; ring
        _ ≤ (1 / 4 : ℝ) * x ^ (-(3 * ε / 4)) := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε])) (by norm_num)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hU_hi (by positivity))
      (by dsimp only [M_pre]; positivity)) (by positivity)).trans hratio
  have hT2 : M_pre * (2 * Q * M * U ^ 2) * ((K ^ 2 / (g : ℝ)) * (J : ℝ) ^ 2) ≤ (1 / 4 : ℝ) * Target * x ^ (-(3 * ε / 4)) := by
    have hK3_ratio : K ^ 2 * Q / (L ^ 2 * M) ≤ c₁⁻¹ * x ^ (-ε) := by
      have h1 : K ^ 2 * Q / (L ^ 2 * M) = (K ^ 3 * Q) / (L * (K * L * M)) := by field_simp [hKpos.ne', hLpos.ne', hMpos.ne']
      rw [h1]
      calc (K ^ 3 * Q) / (L * (K * L * M))
          ≤ (L * x ^ (1 - ε)) / (L * (c₁ * x)) :=
            div_le_div₀ (by positivity) hK3Q.le (by positivity) (mul_le_mul_of_nonneg_left hc1_le hLpos.le)
        _ = c₁⁻¹ * x ^ (-ε) := by rw [h1e_split]; field_simp [hLpos.ne', hc₁.ne', hxpos.ne']
    have hU2_le : U ^ 2 ≤ 4 * ((d : ℝ) * K ^ 2 / (g : ℝ)) ^ 2 :=
      (pow_le_pow_left₀ (by linarith only [hU_gt1]) hU_hi 2).trans_eq (by ring)
    have hratio : M_pre * (2 * Q * M * (4 * ((d : ℝ) * K ^ 2 / (g : ℝ)) ^ 2)) * ((K ^ 2 / (g : ℝ)) * (J : ℝ) ^ 2) ≤
        (1 / 4 : ℝ) * Target * x ^ (-(3 * ε / 4)) := by
      have hrew : M_pre * (2 * Q * M * (4 * ((d : ℝ) * K ^ 2 / (g : ℝ)) ^ 2)) * ((K ^ 2 / (g : ℝ)) * (J : ℝ) ^ 2) =
          Target * (8 * M_pre * (1 / (g : ℝ)) * (K ^ 2 * ((J : ℝ) / (d : ℝ)) ^ 2 / (M * Q))) := by
        dsimp only [Target]; field_simp [hdpos.ne', hgpos.ne', hKpos.ne', hMpos.ne', hQpos.ne']; ring
      rw [hrew, hT_rew]
      refine mul_le_mul_of_nonneg_left ?_ hT_pos.le
      have hg_inv : (1 : ℝ) / (g : ℝ) ≤ 1 := (div_le_one hgpos).mpr hg1R
      have hcore : K ^ 2 * ((J : ℝ) / (d : ℝ)) ^ 2 / (M * Q) ≤ 16 * c₁⁻¹ * x ^ (ε / 100) * x ^ (ε / 10) * x ^ (-ε) := by
        calc _ ≤ K ^ 2 * (16 * (Q / L) ^ 2 * x ^ (ε / 100) * x ^ (ε / 10)) / (M * Q) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hJd2_le (sq_nonneg K)) (by positivity)
          _ = 16 * (K ^ 2 * Q / (L ^ 2 * M)) * x ^ (ε / 100) * x ^ (ε / 10) := by field_simp [hLpos.ne', hMpos.ne', hQpos.ne']
          _ ≤ 16 * (c₁⁻¹ * x ^ (-ε)) * x ^ (ε / 100) * x ^ (ε / 10) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK3_ratio (by norm_num))
                (Real.rpow_nonneg hxpos.le _)) (Real.rpow_nonneg hxpos.le _)
          _ = _ := by ring
      have hc_le : 1024 * C_DI * C_div * c₁⁻¹ ≤ (1 / 4 : ℝ) * x ^ (ε / 100) := by
        have h1 : c₁⁻¹ ≤ (1 + c₂) ^ 2 * (1 + c₁⁻¹) ^ 2 * (1 + (a.natAbs : ℝ)) ^ 2 := by
          have hc1' : c₁⁻¹ ≤ (1 + c₁⁻¹) ^ 2 := by have : 0 < c₁⁻¹ := inv_pos.mpr hc₁; nlinarith only [this]
          have h12 : 1 ≤ (1 + c₂) ^ 2 := one_le_pow₀ (by linarith only [hc₂])
          have h1a : 1 ≤ (1 + (a.natAbs : ℝ)) ^ 2 := one_le_pow₀ (by linarith only [ha1])
          exact hc1'.trans ((le_mul_of_one_le_left (sq_nonneg _) h12).trans (le_mul_of_one_le_right (by positivity) h1a))
        exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (by linarith only [hCabs 1024 (by norm_num)])
      calc 8 * M_pre * (1 / (g : ℝ)) * (K ^ 2 * ((J : ℝ) / (d : ℝ)) ^ 2 / (M * Q))
          ≤ 8 * M_pre * 1 * (16 * c₁⁻¹ * x ^ (ε / 100) * x ^ (ε / 10) * x ^ (-ε)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hg_inv (by dsimp only [M_pre]; positivity)) hcore (by positivity) (by dsimp only [M_pre]; positivity)
        _ = (1024 * C_DI * C_div * c₁⁻¹) * (x ^ (ε / 50) * x ^ (ε / 100) * x ^ (ε / 10) * x ^ (-ε)) := by
            dsimp only [M_pre]; ring
        _ ≤ ((1 / 4 : ℝ) * x ^ (ε / 100)) * (x ^ (ε / 50) * x ^ (ε / 100) * x ^ (ε / 10) * x ^ (-ε)) :=
            mul_le_mul_of_nonneg_right hc_le (by positivity)
        _ = (1 / 4 : ℝ) * x ^ (-(86 * ε / 100)) := by
            rw [mul_assoc, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
            congr 2; ring
        _ ≤ (1 / 4 : ℝ) * x ^ (-(3 * ε / 4)) := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε])) (by norm_num)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hU2_le (by positivity))
      (by dsimp only [M_pre]; positivity)) (by positivity)).trans hratio
  have hT3 : M_pre * (2 * Q ^ 2 * M * U) * ((K ^ 2 / (g : ℝ)) * (J : ℝ) ^ 2) ≤ (1 / 4 : ℝ) * Target * x ^ (-(3 * ε / 4)) := by
    have hKQ2_ratio : Q ^ 2 / (L ^ 2 * M) ≤ c₁⁻¹ * x ^ (-ε) := by
      have h1 : Q ^ 2 / (L ^ 2 * M) = (K * Q ^ 2) / (L * (K * L * M)) := by field_simp [hKpos.ne', hLpos.ne', hMpos.ne']
      rw [h1]
      calc (K * Q ^ 2) / (L * (K * L * M))
          ≤ (L * x ^ (1 - ε)) / (L * (c₁ * x)) :=
            div_le_div₀ (by positivity) hKQ2.le (by positivity) (mul_le_mul_of_nonneg_left hc1_le hLpos.le)
        _ = c₁⁻¹ * x ^ (-ε) := by rw [h1e_split]; field_simp [hLpos.ne', hc₁.ne', hxpos.ne']
    have hratio : M_pre * (2 * Q ^ 2 * M * (2 * ((d : ℝ) * K ^ 2 / (g : ℝ)))) * ((K ^ 2 / (g : ℝ)) * (J : ℝ) ^ 2) ≤
        (1 / 4 : ℝ) * Target * x ^ (-(3 * ε / 4)) := by
      have hrew : M_pre * (2 * Q ^ 2 * M * (2 * ((d : ℝ) * K ^ 2 / (g : ℝ)))) * ((K ^ 2 / (g : ℝ)) * (J : ℝ) ^ 2) =
          Target * (4 * M_pre * (1 / (d : ℝ)) * (((J : ℝ) / (d : ℝ)) ^ 2 / M)) := by
        dsimp only [Target]; field_simp [hdpos.ne', hgpos.ne', hKpos.ne', hMpos.ne', hQpos.ne']; ring
      rw [hrew, hT_rew]
      refine mul_le_mul_of_nonneg_left ?_ hT_pos.le
      have hd_inv : (1 : ℝ) / (d : ℝ) ≤ 1 := (div_le_one hdpos).mpr hd1R
      have hcore : ((J : ℝ) / (d : ℝ)) ^ 2 / M ≤ 16 * c₁⁻¹ * x ^ (ε / 100) * x ^ (ε / 10) * x ^ (-ε) := by
        calc _ ≤ (16 * (Q / L) ^ 2 * x ^ (ε / 100) * x ^ (ε / 10)) / M := div_le_div_of_nonneg_right hJd2_le hMpos.le
          _ = 16 * (Q ^ 2 / (L ^ 2 * M)) * x ^ (ε / 100) * x ^ (ε / 10) := by field_simp [hLpos.ne', hMpos.ne']
          _ ≤ 16 * (c₁⁻¹ * x ^ (-ε)) * x ^ (ε / 100) * x ^ (ε / 10) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKQ2_ratio (by norm_num))
                (Real.rpow_nonneg hxpos.le _)) (Real.rpow_nonneg hxpos.le _)
          _ = _ := by ring
      have hc_le : 512 * C_DI * C_div * c₁⁻¹ ≤ (1 / 4 : ℝ) * x ^ (ε / 100) := by
        have h1 : c₁⁻¹ ≤ (1 + c₂) ^ 2 * (1 + c₁⁻¹) ^ 2 * (1 + (a.natAbs : ℝ)) ^ 2 := by
          have hc1' : c₁⁻¹ ≤ (1 + c₁⁻¹) ^ 2 := by have : 0 < c₁⁻¹ := inv_pos.mpr hc₁; nlinarith only [this]
          have h12 : 1 ≤ (1 + c₂) ^ 2 := one_le_pow₀ (by linarith only [hc₂])
          have h1a : 1 ≤ (1 + (a.natAbs : ℝ)) ^ 2 := one_le_pow₀ (by linarith only [ha1])
          exact hc1'.trans ((le_mul_of_one_le_left (sq_nonneg _) h12).trans (le_mul_of_one_le_right (by positivity) h1a))
        exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (by linarith only [hCabs 512 (by norm_num)])
      calc 4 * M_pre * (1 / (d : ℝ)) * (((J : ℝ) / (d : ℝ)) ^ 2 / M)
          ≤ 4 * M_pre * 1 * (16 * c₁⁻¹ * x ^ (ε / 100) * x ^ (ε / 10) * x ^ (-ε)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hd_inv (by dsimp only [M_pre]; positivity)) hcore (by positivity) (by dsimp only [M_pre]; positivity)
        _ = (512 * C_DI * C_div * c₁⁻¹) * (x ^ (ε / 50) * x ^ (ε / 100) * x ^ (ε / 10) * x ^ (-ε)) := by
            dsimp only [M_pre]; ring
        _ ≤ ((1 / 4 : ℝ) * x ^ (ε / 100)) * (x ^ (ε / 50) * x ^ (ε / 100) * x ^ (ε / 10) * x ^ (-ε)) :=
            mul_le_mul_of_nonneg_right hc_le (by positivity)
        _ = (1 / 4 : ℝ) * x ^ (-(86 * ε / 100)) := by
            rw [mul_assoc, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
            congr 2; ring
        _ ≤ (1 / 4 : ℝ) * x ^ (-(3 * ε / 4)) := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε])) (by norm_num)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hU_hi (by positivity))
      (by dsimp only [M_pre]; positivity)) (by positivity)).trans hratio
  have hT4 : M_pre * (M ^ 2 * W * U) * ((K ^ 2 / (g : ℝ)) * (J : ℝ) ^ 2) ≤ (1 / 4 : ℝ) * Target * x ^ (-(3 * ε / 4)) := by
    have h178_split : x ^ (1 - 7 * ε / 8) = x * x ^ (-(7 * ε / 8)) := by
      rw [show (1 - 7 * ε / 8 : ℝ) = 1 + -(7 * ε / 8) by ring, Real.rpow_add hxpos, Real.rpow_one]
    have hM_lt : M < Q * x ^ (ε / 8) := by
      have hc : M * x ^ (-(ε / 8)) * x ^ (ε / 8) = M := by rw [mul_assoc, ← Real.rpow_add hxpos]; simp
      have hstrict := mul_lt_mul_of_pos_right hQ_med (Real.rpow_pos_of_pos hxpos (ε / 8))
      linarith only [hstrict, hc]
    have hQ_L2 : Q / L ^ 2 ≤ c₁⁻¹ * x ^ (-(7 * ε / 8)) := by
      have h1 : (K * Q ^ 2) * M < (L * x ^ (1 - ε)) * (Q * x ^ (ε / 8)) :=
        mul_lt_mul'' hKQ2 hM_lt (by positivity) hMpos.le
      have h2 : c₁ * x * (Q ^ 2 / L) ≤ (K * Q ^ 2) * M := by
        have hmul := mul_le_mul_of_nonneg_right hc1_le (show 0 ≤ Q ^ 2 / L by positivity)
        refine hmul.trans_eq ?_; field_simp [hLpos.ne']
      have h3 : c₁ * x * (Q ^ 2 / L) ≤ L * Q * x ^ (1 - 7 * ε / 8) := by
        refine h2.trans (h1.le.trans_eq ?_)
        have hxpow : x ^ (1 - ε) * x ^ (ε / 8) = x ^ (1 - 7 * ε / 8) := by rw [← Real.rpow_add hxpos]; congr 1; ring
        calc (L * x ^ (1 - ε)) * (Q * x ^ (ε / 8)) = L * Q * (x ^ (1 - ε) * x ^ (ε / 8)) := by ring
          _ = L * Q * x ^ (1 - 7 * ε / 8) := by rw [hxpow]
      rw [div_le_iff₀ (sq_pos_of_pos hLpos)]
      have h4 : c₁ * x * Q ≤ L ^ 2 * x ^ (1 - 7 * ε / 8) := by
        have hposQ : 0 < Q / L := div_pos hQpos hLpos
        have hmul : (c₁ * x * Q) * (Q / L) ≤ (L ^ 2 * x ^ (1 - 7 * ε / 8)) * (Q / L) := by
          have hl : (c₁ * x * Q) * (Q / L) = c₁ * x * (Q ^ 2 / L) := by ring
          have hr : (L ^ 2 * x ^ (1 - 7 * ε / 8)) * (Q / L) = L * Q * x ^ (1 - 7 * ε / 8) := by field_simp [hLpos.ne']
          rw [hl, hr]; exact h3
        exact le_of_mul_le_mul_right hmul hposQ
      calc Q = (c₁ * x * Q) * (c₁ * x)⁻¹ := by field_simp [hc₁.ne', hxpos.ne']
        _ ≤ (L ^ 2 * x ^ (1 - 7 * ε / 8)) * (c₁ * x)⁻¹ := mul_le_mul_of_nonneg_right h4 (by positivity)
        _ = c₁⁻¹ * x ^ (-(7 * ε / 8)) * L ^ 2 := by rw [h178_split]; field_simp [hc₁.ne', hxpos.ne']
    have hK_L : K / L ≤ Real.sqrt c₁⁻¹ * x ^ (-(7 * ε / 16)) := by
      have h1 : (K ^ 3 * Q) * M < (L * x ^ (1 - ε)) * (Q * x ^ (ε / 8)) :=
        mul_lt_mul'' hK3Q hM_lt (by positivity) hMpos.le
      have h2 : c₁ * x * (K ^ 2 * Q / L) ≤ (K ^ 3 * Q) * M := by
        have hmul := mul_le_mul_of_nonneg_right hc1_le (show 0 ≤ K ^ 2 * Q / L by positivity)
        refine hmul.trans_eq ?_; field_simp [hLpos.ne']
      have h3 : c₁ * x * (K ^ 2 * Q / L) ≤ L * Q * x ^ (1 - 7 * ε / 8) := by
        refine h2.trans (h1.le.trans_eq ?_)
        have hxpow : x ^ (1 - ε) * x ^ (ε / 8) = x ^ (1 - 7 * ε / 8) := by rw [← Real.rpow_add hxpos]; congr 1; ring
        calc (L * x ^ (1 - ε)) * (Q * x ^ (ε / 8)) = L * Q * (x ^ (1 - ε) * x ^ (ε / 8)) := by ring
          _ = L * Q * x ^ (1 - 7 * ε / 8) := by rw [hxpow]
      have hK2_L2 : (K / L) ^ 2 ≤ c₁⁻¹ * x ^ (-(7 * ε / 8)) := by
        have hposQ : 0 < Q / L := div_pos hQpos hLpos
        have h4 : c₁ * x * K ^ 2 ≤ L ^ 2 * x ^ (1 - 7 * ε / 8) := by
          have hmul : (c₁ * x * K ^ 2) * (Q / L) ≤ (L ^ 2 * x ^ (1 - 7 * ε / 8)) * (Q / L) := by
            have hl : (c₁ * x * K ^ 2) * (Q / L) = c₁ * x * (K ^ 2 * Q / L) := by ring
            have hr : (L ^ 2 * x ^ (1 - 7 * ε / 8)) * (Q / L) = L * Q * x ^ (1 - 7 * ε / 8) := by field_simp [hLpos.ne']
            rw [hl, hr]; exact h3
          exact le_of_mul_le_mul_right hmul hposQ
        rw [div_pow, div_le_iff₀ (sq_pos_of_pos hLpos)]
        calc K ^ 2 = (c₁ * x * K ^ 2) * (c₁ * x)⁻¹ := by field_simp [hc₁.ne', hxpos.ne']
          _ ≤ (L ^ 2 * x ^ (1 - 7 * ε / 8)) * (c₁ * x)⁻¹ := mul_le_mul_of_nonneg_right h4 (by positivity)
          _ = c₁⁻¹ * x ^ (-(7 * ε / 8)) * L ^ 2 := by rw [h178_split]; field_simp [hc₁.ne', hxpos.ne']
      have hsq_eq : (Real.sqrt c₁⁻¹ * x ^ (-(7 * ε / 16))) ^ 2 = c₁⁻¹ * x ^ (-(7 * ε / 8)) := by
        rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr hc₁.le), ← Real.rpow_natCast (x ^ (-(7 * ε / 16))) 2,
          ← Real.rpow_mul hxpos.le]; congr 2; norm_num; ring
      exact le_of_sq_le_sq (hK2_L2.trans_eq hsq_eq.symm) (by positivity)
    have hKQ_L3 : K * Q / L ^ 3 ≤ (1 + c₁⁻¹) ^ 2 * x ^ (-(21 * ε / 16)) := by
      have hc1_bd : Real.sqrt c₁⁻¹ * c₁⁻¹ ≤ (1 + c₁⁻¹) ^ 2 := by
        have hpos : 0 ≤ c₁⁻¹ := inv_nonneg.mpr hc₁.le
        have hsq : Real.sqrt c₁⁻¹ ≤ 1 + c₁⁻¹ := by rw [Real.sqrt_le_iff]; exact ⟨by linarith only [hpos], by nlinarith only [hpos]⟩
        nlinarith only [hsq, hpos]
      calc K * Q / L ^ 3 = (K / L) * (Q / L ^ 2) := by ring
        _ ≤ (Real.sqrt c₁⁻¹ * x ^ (-(7 * ε / 16))) * (c₁⁻¹ * x ^ (-(7 * ε / 8))) :=
            mul_le_mul hK_L hQ_L2 (by positivity) (by positivity)
        _ = (Real.sqrt c₁⁻¹ * c₁⁻¹) * (x ^ (-(7 * ε / 16)) * x ^ (-(7 * ε / 8))) := by ring
        _ ≤ (1 + c₁⁻¹) ^ 2 * x ^ (-(21 * ε / 16)) := by
            rw [← Real.rpow_add hxpos, show -(7 * ε / 16) + -(7 * ε / 8) = -(21 * ε / 16) by ring]
            exact mul_le_mul_of_nonneg_right hc1_bd (Real.rpow_nonneg hxpos.le _)
    have hWU_le : W * U ≤ 16 * (a.natAbs : ℝ) * (d : ℝ) * (J : ℝ) * K ^ 3 / (g : ℝ) ^ 2 := by
      calc W * U ≤ (8 * (a.natAbs : ℝ) * (J : ℝ) * K / (g : ℝ)) * (2 * ((d : ℝ) * K ^ 2 / (g : ℝ))) :=
            mul_le_mul hW_ub hU_hi (by linarith only [hU_gt1]) (by positivity)
        _ = _ := by ring
    have hratio : M_pre * (M ^ 2 * (16 * (a.natAbs : ℝ) * (d : ℝ) * (J : ℝ) * K ^ 3 / (g : ℝ) ^ 2)) *
          ((K ^ 2 / (g : ℝ)) * (J : ℝ) ^ 2) ≤ (1 / 4 : ℝ) * Target * x ^ (-(3 * ε / 4)) := by
      have hrew : M_pre * (M ^ 2 * (16 * (a.natAbs : ℝ) * (d : ℝ) * (J : ℝ) * K ^ 3 / (g : ℝ) ^ 2)) *
            ((K ^ 2 / (g : ℝ)) * (J : ℝ) ^ 2) =
          Target * (16 * (a.natAbs : ℝ) * M_pre * (1 / (g : ℝ)) * (K * ((J : ℝ) / (d : ℝ)) ^ 3 / Q ^ 2)) := by
        dsimp only [Target]; field_simp [hdpos.ne', hgpos.ne', hKpos.ne', hMpos.ne', hQpos.ne']
      rw [hrew, hT_rew]
      refine mul_le_mul_of_nonneg_left ?_ hT_pos.le
      have hg_inv : (1 : ℝ) / (g : ℝ) ≤ 1 := (div_le_one hgpos).mpr hg1R
      have hcore : K * ((J : ℝ) / (d : ℝ)) ^ 3 / Q ^ 2 ≤
          64 * (1 + c₁⁻¹) ^ 2 * x ^ (ε / 100) * x ^ (3 * ε / 20) * x ^ (-(21 * ε / 16)) := by
        calc _ ≤ K * (64 * (Q / L) ^ 3 * x ^ (ε / 100) * x ^ (3 * ε / 20)) / Q ^ 2 :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hJd3_le hKpos.le) (sq_nonneg Q)
          _ = 64 * (K * Q / L ^ 3) * x ^ (ε / 100) * x ^ (3 * ε / 20) := by field_simp [hLpos.ne', hQpos.ne']
          _ ≤ 64 * ((1 + c₁⁻¹) ^ 2 * x ^ (-(21 * ε / 16))) * x ^ (ε / 100) * x ^ (3 * ε / 20) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKQ_L3 (by norm_num))
                (Real.rpow_nonneg hxpos.le _)) (Real.rpow_nonneg hxpos.le _)
          _ = _ := by ring
      have hc_le : 8192 * C_DI * C_div * (a.natAbs : ℝ) * (1 + c₁⁻¹) ^ 2 ≤ (1 / 4 : ℝ) * x ^ (ε / 100) := by
        have h1 : (a.natAbs : ℝ) * (1 + c₁⁻¹) ^ 2 ≤ (1 + c₂) ^ 2 * (1 + c₁⁻¹) ^ 2 * (1 + (a.natAbs : ℝ)) ^ 2 := by
          have ha' : (a.natAbs : ℝ) ≤ (1 + (a.natAbs : ℝ)) ^ 2 := by nlinarith only [ha1]
          have h12 : 1 ≤ (1 + c₂) ^ 2 := one_le_pow₀ (by linarith only [hc₂])
          have hm1 := mul_le_mul_of_nonneg_left ha' (sq_nonneg (1 + c₁⁻¹))
          have hm2 := le_mul_of_one_le_left (show 0 ≤ (1 + c₁⁻¹) ^ 2 * (1 + (a.natAbs : ℝ)) ^ 2 by positivity) h12
          linarith only [hm1, hm2]
        have hm := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 8192 * C_DI * C_div by positivity)
        have hcap := hCabs 8192 (by norm_num)
        linarith only [hm, hcap, show 8192 * C_DI * C_div * ((a.natAbs : ℝ) * (1 + c₁⁻¹) ^ 2) =
          8192 * C_DI * C_div * (a.natAbs : ℝ) * (1 + c₁⁻¹) ^ 2 by ring,
          show 8192 * C_DI * C_div * ((1 + c₂) ^ 2 * (1 + c₁⁻¹) ^ 2 * (1 + (a.natAbs : ℝ)) ^ 2) =
          8192 * C_DI * C_div * (1 + c₂) ^ 2 * (1 + c₁⁻¹) ^ 2 * (1 + (a.natAbs : ℝ)) ^ 2 by ring]
      calc 16 * (a.natAbs : ℝ) * M_pre * (1 / (g : ℝ)) * (K * ((J : ℝ) / (d : ℝ)) ^ 3 / Q ^ 2)
          ≤ 16 * (a.natAbs : ℝ) * M_pre * 1 * (64 * (1 + c₁⁻¹) ^ 2 * x ^ (ε / 100) * x ^ (3 * ε / 20) * x ^ (-(21 * ε / 16))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hg_inv (by dsimp only [M_pre]; positivity)) hcore (by positivity) (by dsimp only [M_pre]; positivity)
        _ = (8192 * C_DI * C_div * (a.natAbs : ℝ) * (1 + c₁⁻¹) ^ 2) *
              (x ^ (ε / 50) * x ^ (ε / 100) * x ^ (3 * ε / 20) * x ^ (-(21 * ε / 16))) := by
            dsimp only [M_pre]; ring
        _ ≤ ((1 / 4 : ℝ) * x ^ (ε / 100)) *
              (x ^ (ε / 50) * x ^ (ε / 100) * x ^ (3 * ε / 20) * x ^ (-(21 * ε / 16))) :=
            mul_le_mul_of_nonneg_right hc_le (by positivity)
        _ = (1 / 4 : ℝ) * x ^ (-(449 * ε / 400)) := by
            rw [mul_assoc, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
            congr 2; ring
        _ ≤ (1 / 4 : ℝ) * x ^ (-(3 * ε / 4)) := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε])) (by norm_num)
    have hMWU : M ^ 2 * W * U ≤ M ^ 2 * (16 * (a.natAbs : ℝ) * (d : ℝ) * (J : ℝ) * K ^ 3 / (g : ℝ) ^ 2) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hWU_le (sq_nonneg M)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMWU
      (by dsimp only [M_pre]; positivity)) (by positivity)).trans hratio
  calc M_pre * (2 * Q ^ 2 * U + 2 * Q * M * U ^ 2 + 2 * Q ^ 2 * M * U + M ^ 2 * W * U) *
        ((K ^ 2 / (g : ℝ)) * (J : ℝ) ^ 2)
      = M_pre * (2 * Q ^ 2 * U) * ((K ^ 2 / (g : ℝ)) * (J : ℝ) ^ 2) +
        M_pre * (2 * Q * M * U ^ 2) * ((K ^ 2 / (g : ℝ)) * (J : ℝ) ^ 2) +
        M_pre * (2 * Q ^ 2 * M * U) * ((K ^ 2 / (g : ℝ)) * (J : ℝ) ^ 2) +
        M_pre * (M ^ 2 * W * U) * ((K ^ 2 / (g : ℝ)) * (J : ℝ) ^ 2) := by ring
    _ ≤ (1 / 4 : ℝ) * Target * x ^ (-(3 * ε / 4)) + (1 / 4 : ℝ) * Target * x ^ (-(3 * ε / 4)) +
        (1 / 4 : ℝ) * Target * x ^ (-(3 * ε / 4)) + (1 / 4 : ℝ) * Target * x ^ (-(3 * ε / 4)) := add_le_add (add_le_add (add_le_add hT1 hT2) hT3) hT4

    _ = Target * x ^ (-(3 * ε / 4)) := by ring

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private lemma stage4_shell_algebra_le {a : ℤ} (ha : a ≠ 0)
    {ε c₁ c₂ x Q K L M T C_DI C_div U W : ℝ} {C_sm d g J : ℕ}
    (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hx16 : 16 ≤ x) (hQ : 1 ≤ Q) (hc1_le : c₁ * x ≤ K * L * M) (hc2_le : K * L * M ≤ c₂ * x)
    (hK : x ^ ε ≤ K) (hL : x ^ ε ≤ L) (hM : x ^ ε ≤ M)
    (hQKL : Q * x ^ ε < K * L) (hK3Q : K ^ 3 * Q < L * x ^ (1 - ε)) (hKQ2 : K * Q ^ 2 < L * x ^ (1 - ε))
    (hQ_med : M * x ^ (-(ε / 8)) < Q)
    (hd1 : 1 ≤ d) (hd_x : (d : ℝ) ≤ x ^ (ε / 1000))
    (hg1 : 1 ≤ g) (hg_le : (g : ℝ) ≤ 2 * K)
    (_hJ1 : 1 ≤ J) (hJ_ub : (J : ℝ) ≤ 4 * (d : ℝ) * (Q / L) * (Real.log x + 1) ^ C_sm * x ^ (ε / 20))
    (_hT : 0 ≤ T) (hT4 : T ^ 4 ≤ x ^ (ε / 100))
    (hLsm : (Real.log x + 1) ^ (3 * C_sm) ≤ x ^ (ε / 100))
    (hCDI : 1 ≤ C_DI) (hCdiv : 1 ≤ C_div)
    (hCbig : 1000000 * C_DI * C_div * (1 + c₂) ^ 2 * (1 + c₁⁻¹) ^ 2 * (1 + (a.natAbs : ℝ)) ^ 2 ≤ x ^ (ε / 100))
    (hY100 : (100 * Real.exp 6) ^ 2 ≤ x ^ (1 / 2 : ℝ))
    (hU_lo : (d : ℝ) * K ^ 2 / (g : ℝ) ≤ U) (hU_hi : U ≤ 2 * ((d : ℝ) * K ^ 2 / (g : ℝ)))
    (hW1 : 1 ≤ W) (hW_ub : W ≤ 8 * (a.natAbs : ℝ) * (J : ℝ) * K / (g : ℝ)) :
    let δ_sp := diCompletionLoss (ε / 200)
    (1 < U ∧ W ≤ U ∧ M ≤ x ^ (3 : ℕ) ∧ Q ≤ x ^ (3 : ℕ) ∧ U ≤ x ^ (3 : ℕ) ∧ W ≤ x ^ (3 : ℕ) ∧ 4 * (U * 1) ≤ x ^ (3 : ℕ)) ∧
    (∀ j ∈ Finset.range (secondHRoundIndex (completionHeight δ_sp x 1 Q M) + 1),
      100 * Real.exp 6 ≤ sourceWindowY U 1 Q (secondHWindowScale j) W ∧
      sourceWindowY U 1 Q (secondHWindowScale j) W ≤ x ^ (3 : ℕ)) ∧
    (C_DI * x ^ (ε / 200) * correctedKSq U 1 W Q M *
      (4 * T ^ 4 * (C_div * (4 * (d : ℝ) * K ^ 2 / (g : ℝ)) ^ (ε / 1000)) *
        ((g : ℝ) * (J : ℝ) / K + 1) * ((K / (g : ℝ)) ^ 2 * (J : ℝ) ^ 2)) ≤
      (1 / (g : ℝ) ^ 2) * (d : ℝ) ^ 4 * K ^ 4 * M ^ 2 * Q ^ 2 * x ^ (-(3 * ε / 4))) := by
  intro δ_sp
  have hxpos : 0 < x := by linarith only [hx16]
  have hx1 : 1 ≤ x := by linarith only [hx16]
  have hQpos : 0 < Q := by linarith only [hQ]
  have hMpos : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos ε) hM
  have hgpos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg1
  have hg1R : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg1
  obtain ⟨⟨hU_gt1, hW_le_U, hM_x3, hQ_x3, hU_x3, hW_x3, h4U_x3⟩, hY_all, hJ_div_K⟩ :=
    stage4_shell_geom_le ha hε hε1 hc₁ hc₂ hx16 hQ hc1_le hc2_le hK hL hM hQKL hQ_med
      hd1 hd_x hg1 hg_le hJ_ub hLsm hCDI hCdiv hCbig hY100 hU_lo hU_hi hW1 hW_ub
  have hKsq_le : correctedKSq U 1 W Q M ≤
      2 * Q ^ 2 * U + 2 * Q * M * U ^ 2 + 2 * Q ^ 2 * M * U + M ^ 2 * W * U := by
    unfold correctedKSq
    have hU0 : 0 < U := zero_lt_one.trans hU_gt1
    have hUW : U * 1 + W ≤ 2 * U := by linarith only [hW_le_U]
    have h1 : Q * 1 * (U * 1 + W) * (Q + M * U) ≤ 2 * Q ^ 2 * U + 2 * Q * M * U ^ 2 := by
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hUW hQpos.le) (show 0 ≤ Q + M * U by positivity)
      linarith only [hm, show Q * (2 * U) * (Q + M * U) = 2 * Q ^ 2 * U + 2 * Q * M * U ^ 2 by ring]
    have h2 : Q ^ 2 * M * 1 * Real.sqrt ((U * 1 + W) * U) ≤ 2 * Q ^ 2 * M * U := by
      have hsq : Real.sqrt ((U * 1 + W) * U) ≤ 2 * U := by
        rw [Real.sqrt_le_iff]; exact ⟨by positivity, by nlinarith only [hUW, hU0]⟩
      have hm := mul_le_mul_of_nonneg_left hsq (show 0 ≤ Q ^ 2 * M by positivity)
      linarith only [hm]
    linarith only [h1, h2]
  have hdiv_pow : (4 * (d : ℝ) * K ^ 2 / (g : ℝ)) ^ (ε / 1000) ≤ x ^ (ε / 200) := by
    have harg : 4 * (d : ℝ) * K ^ 2 / (g : ℝ) ≤ x ^ (3 : ℕ) := by
      calc 4 * (d : ℝ) * K ^ 2 / (g : ℝ) = 4 * ((d : ℝ) * K ^ 2 / (g : ℝ)) := by ring
        _ ≤ 4 * (U * 1) := by linarith only [hU_lo]
        _ ≤ x ^ (3 : ℕ) := h4U_x3
    calc (4 * (d : ℝ) * K ^ 2 / (g : ℝ)) ^ (ε / 1000) ≤ (x ^ (3 : ℕ)) ^ (ε / 1000) :=
          Real.rpow_le_rpow (by positivity) harg (by positivity)
      _ = x ^ (3 * ε / 1000) := by rw [← Real.rpow_natCast x 3, ← Real.rpow_mul hxpos.le]; congr 1; norm_num; ring
      _ ≤ x ^ (ε / 200) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε])
  have hE_simp : 4 * T ^ 4 * (C_div * (4 * (d : ℝ) * K ^ 2 / (g : ℝ)) ^ (ε / 1000)) *
      ((g : ℝ) * (J : ℝ) / K + 1) * ((K / (g : ℝ)) ^ 2 * (J : ℝ) ^ 2) ≤
      8 * C_div * x ^ (3 * ε / 200) * (K ^ 2 / (g : ℝ)) * (J : ℝ) ^ 2 := by
    have hgf : (g : ℝ) * (J : ℝ) / K + 1 ≤ 2 * (g : ℝ) := by
      have h1 : (g : ℝ) * (J : ℝ) / K = (g : ℝ) * ((J : ℝ) / K) := by ring
      have h2 : (g : ℝ) * ((J : ℝ) / K) ≤ (g : ℝ) := by nlinarith only [hJ_div_K, hgpos]
      linarith only [h1, h2, hg1R]
    have hpre : T ^ 4 * (4 * (d : ℝ) * K ^ 2 / (g : ℝ)) ^ (ε / 1000) ≤ x ^ (3 * ε / 200) := by
      calc _ ≤ x ^ (ε / 100) * x ^ (ε / 200) := mul_le_mul hT4 hdiv_pow (by positivity) (by positivity)
        _ = x ^ (3 * ε / 200) := by rw [← Real.rpow_add hxpos]; congr 1; ring
    calc _ ≤ 4 * (C_div * (T ^ 4 * (4 * (d : ℝ) * K ^ 2 / (g : ℝ)) ^ (ε / 1000))) * (2 * (g : ℝ)) * ((K / (g : ℝ)) ^ 2 * (J : ℝ) ^ 2) := by
          have h1 : 4 * T ^ 4 * (C_div * (4 * (d : ℝ) * K ^ 2 / (g : ℝ)) ^ (ε / 1000)) =
              4 * (C_div * (T ^ 4 * (4 * (d : ℝ) * K ^ 2 / (g : ℝ)) ^ (ε / 1000))) := by ring
          rw [h1]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgf (by positivity)) (by positivity)
      _ ≤ 4 * (C_div * x ^ (3 * ε / 200)) * (2 * (g : ℝ)) * ((K / (g : ℝ)) ^ 2 * (J : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hpre (by linarith only [hCdiv])) (by norm_num)) (by positivity)) (by positivity)
      _ = 8 * C_div * x ^ (3 * ε / 200) * (K ^ 2 / (g : ℝ)) * (J : ℝ) ^ 2 := by field_simp [hgpos.ne']; ring
  let M_pre : ℝ := 8 * C_DI * C_div * x ^ (ε / 50)
  have hMpre_eq : C_DI * x ^ (ε / 200) * (8 * C_div * x ^ (3 * ε / 200)) = M_pre := by
    dsimp only [M_pre]
    have hxpow : x ^ (ε / 200) * x ^ (3 * ε / 200) = x ^ (ε / 50) := by rw [← Real.rpow_add hxpos]; congr 1; ring
    calc _ = 8 * C_DI * C_div * (x ^ (ε / 200) * x ^ (3 * ε / 200)) := by ring
      _ = 8 * C_DI * C_div * x ^ (ε / 50) := by rw [hxpow]
  have hmono := stage4_shell_monomials_le ha hε hc₁ hc₂ hx16 hQ hc1_le hc2_le hK hL hM
    hK3Q hKQ2 hQ_med hd1 hg1 hJ_ub hLsm hCDI hCdiv hCbig hU_gt1 hU_hi hW_ub
  refine ⟨⟨hU_gt1, hW_le_U, hM_x3, hQ_x3, hU_x3, hW_x3, h4U_x3⟩, hY_all, ?_⟩
  have hKnn : 0 ≤ correctedKSq U 1 W Q M := correctedKSq_nonneg (by linarith only [hU_gt1]) zero_le_one (by linarith only [hW1]) hQpos.le hMpos.le
  calc C_DI * x ^ (ε / 200) * correctedKSq U 1 W Q M *
        (4 * T ^ 4 * (C_div * (4 * (d : ℝ) * K ^ 2 / (g : ℝ)) ^ (ε / 1000)) *
          ((g : ℝ) * (J : ℝ) / K + 1) * ((K / (g : ℝ)) ^ 2 * (J : ℝ) ^ 2))
      ≤ C_DI * x ^ (ε / 200) * correctedKSq U 1 W Q M *
        (8 * C_div * x ^ (3 * ε / 200) * (K ^ 2 / (g : ℝ)) * (J : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hE_simp (by positivity)
    _ = M_pre * correctedKSq U 1 W Q M * ((K ^ 2 / (g : ℝ)) * (J : ℝ) ^ 2) := by rw [← hMpre_eq]; ring
    _ ≤ M_pre * (2 * Q ^ 2 * U + 2 * Q * M * U ^ 2 + 2 * Q ^ 2 * M * U + M ^ 2 * W * U) *
          ((K ^ 2 / (g : ℝ)) * (J : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKsq_le (by dsimp only [M_pre]; positivity)) (by positivity)
    _ ≤ (1 / (g : ℝ) ^ 2) * (d : ℝ) ^ 4 * K ^ 4 * M ^ 2 * Q ^ 2 * x ^ (-(3 * ε / 4)) := hmono

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma stage4_offdiag_le {a : ℤ} (ha : a ≠ 0)
    {ε c₁ c₂ x Q K L M T C_DI x_DI C_div : ℝ} {C_sm d J : ℕ}
    (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hx16 : 16 ≤ x) (hxDI : x_DI ≤ x)
    (hQ : 1 ≤ Q) (hc1_le : c₁ * x ≤ K * L * M) (hc2_le : K * L * M ≤ c₂ * x)
    (hK : x ^ ε ≤ K) (hL : x ^ ε ≤ L) (hM : x ^ ε ≤ M)
    (hQKL : Q * x ^ ε < K * L) (hK3Q : K ^ 3 * Q < L * x ^ (1 - ε)) (hKQ2 : K * Q ^ 2 < L * x ^ (1 - ε))
    (hQ_med : M * x ^ (-(ε / 8)) < Q)
    (hd1 : 1 ≤ d) (hd_x : (d : ℝ) ≤ x ^ (ε / 1000))
    (hJ1 : 1 ≤ J) (hJ_ub : (J : ℝ) ≤ 4 * (d : ℝ) * (Q / L) * (Real.log x + 1) ^ C_sm * x ^ (ε / 20))
    (hT : 0 ≤ T) (hT4 : T ^ 4 ≤ x ^ (ε / 100))
    (hLsm : (Real.log x + 1) ^ (3 * C_sm) ≤ x ^ (ε / 100))
    (hCDI : 1 ≤ C_DI) (hCdiv : 1 ≤ C_div)
    (hCbig : 1000000 * C_DI * C_div * (1 + c₂) ^ 2 * (1 + c₁⁻¹) ^ 2 * (1 + (a.natAbs : ℝ)) ^ 2 ≤ x ^ (ε / 100))
    (hY100 : (100 * Real.exp 6) ^ 2 ≤ x ^ (1 / 2 : ℝ))
    (hdiv_bd : ∀ {n : ℕ}, 0 < n → (n.divisors.card : ℝ) ≤ C_div * (n : ℝ) ^ (ε / 1000))
    (hDI : ∀ {x' U V D C Q' : ℝ},
      x_DI ≤ x' → 1 < U → 1 ≤ V → 1 ≤ Q' → Q' ≤ U * V →
      1 ≤ D → D ≤ x' ^ (3 : ℕ) → 1 ≤ C → C ≤ x' ^ (3 : ℕ) →
      U ≤ x' ^ (3 : ℕ) → V ≤ x' ^ (3 : ℕ) → Q' ≤ x' ^ (3 : ℕ) → 4 * (U * V) ≤ x' ^ (3 : ℕ) →
      ∀ (negativeW : Bool) (B : ℕ → ℕ → ℤ → ℂ),
        (∀ j ∈ Finset.range (secondHRoundIndex (completionHeight (diCompletionLoss (ε / 200)) x' V C D) + 1),
          100 * Real.exp 6 ≤ sourceWindowY U V C (secondHWindowScale j) Q') →
        (∀ j ∈ Finset.range (secondHRoundIndex (completionHeight (diCompletionLoss (ε / 200)) x' V C D) + 1),
          sourceWindowY U V C (secondHWindowScale j) Q' ≤ x' ^ (3 : ℕ)) →
        ‖∑ u ∈ FactorRow.diNaturalWindow U, ∑ v ∈ FactorRow.diNaturalWindow V, ∑ k ∈ FactorRow.diNaturalWindow Q',
            B u v (FouvryCells.diSign negativeW k) *
              ∑ c ∈ Finset.Icc 1 ⌈5 * C⌉₊, ∑ m ∈ Finset.Icc 1 ⌈5 * D⌉₊,
                if Nat.Coprime (m * u) (c * v) then
                  (FouvryCells.spectralWeight C c : ℂ) * (FouvryCells.spectralWeight D m : ℂ) *
                    FactorRow.diNaturalPhase (m * u) (c * v) (FouvryCells.diSign negativeW k)
                else 0‖ ^ 2 ≤
          C_DI * x' ^ (ε / 200) * correctedKSq U V Q' C D *
            (∑ u ∈ FactorRow.diNaturalWindow U, ∑ v ∈ FactorRow.diNaturalWindow V, ∑ k ∈ FactorRow.diNaturalWindow Q',
              ‖B u v (FouvryCells.diSign negativeW k)‖ ^ 2))
    (η' φ : ℕ → ℂ) (hη' : ∀ k ∈ dyadicIoc K, ‖η' k‖ ≤ T) (hφ : ∀ j ∈ Finset.Icc 1 J, ‖φ j‖ ≤ 1) :
    let P := (dyadicIoc K ×ˢ Finset.Icc 1 J) ×ˢ (dyadicIoc K ×ˢ Finset.Icc 1 J)
    ‖∑ x0 ∈ P.filter (fun x0 => x0.2.2 * x0.1.1 ≠ x0.1.2 * x0.2.1),
      (η' x0.1.1 * φ x0.1.2 * starRingEnd ℂ (η' x0.2.1 * φ x0.2.2)) *
        ∑ q ∈ Finset.Icc 1 ⌈5 * Q⌉₊, ∑ m ∈ Finset.Icc 1 ⌈5 * M⌉₊,
          if Nat.Coprime (d * x0.1.1 * m) q ∧ Nat.Coprime (d * x0.2.1 * m) q then
            (FouvryCells.spectralWeight Q q : ℂ) * (FouvryCells.spectralWeight M m : ℂ) *
              FactorRow.diNaturalPhase (d * x0.1.1 * m) q (a * (x0.1.2 : ℤ)) *
              starRingEnd ℂ (FactorRow.diNaturalPhase (d * x0.2.1 * m) q (a * (x0.2.2 : ℤ)))
          else 0‖ ≤
    80 * (Real.log x + 1) ^ 2 * (d : ℝ) ^ 2 * K ^ 2 * M * Q * x ^ (-(3 * ε / 8)) := by
  intro P
  have hxpos : 0 < x := by linarith only [hx16]
  have hx1 : 1 ≤ x := by linarith only [hx16]
  have hKpos : 0 < K := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos ε) hK
  have hLpos : 0 < L := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos ε) hL
  have hMpos : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos ε) hM
  have hQpos : 0 < Q := by linarith only [hQ]
  have hK1 : 1 ≤ K := (Real.one_le_rpow hx1 hε.le).trans hK
  have hM1 : 1 ≤ M := (Real.one_le_rpow hx1 hε.le).trans hM
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  let Off := P.filter (fun x0 => x0.2.2 * x0.1.1 ≠ x0.1.2 * x0.2.1)
  let term (x0 : (ℕ × ℕ) × (ℕ × ℕ)) : ℂ :=
    (η' x0.1.1 * φ x0.1.2 * starRingEnd ℂ (η' x0.2.1 * φ x0.2.2)) *
      ∑ q ∈ Finset.Icc 1 ⌈5 * Q⌉₊, ∑ m ∈ Finset.Icc 1 ⌈5 * M⌉₊,
        if Nat.Coprime (d * x0.1.1 * m) q ∧ Nat.Coprime (d * x0.2.1 * m) q then
          (FouvryCells.spectralWeight Q q : ℂ) * (FouvryCells.spectralWeight M m : ℂ) *
            FactorRow.diNaturalPhase (d * x0.1.1 * m) q (a * (x0.1.2 : ℤ)) *
            starRingEnd ℂ (FactorRow.diNaturalPhase (d * x0.2.1 * m) q (a * (x0.2.2 : ℤ)))
        else 0
  let R_max : ℕ := Nat.log 2 ⌊x ^ (3 : ℕ)⌋₊ + 1

  let shellOf (x0 : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ × Bool × Bool × ℕ :=
    let g := Nat.gcd x0.1.1 x0.2.1
    let u := d * g * (x0.1.1 / g) * (x0.2.1 / g)
    let w0 : ℤ := a * ((x0.1.2 : ℤ) * ((x0.2.1 / g : ℕ) : ℤ) - (x0.2.2 : ℤ) * ((x0.1.1 / g : ℕ) : ℤ))
    (g, decide (2 * ((d : ℝ) * K ^ 2 / (g : ℝ)) < (u : ℝ)), decide (w0 < 0), Nat.log 2 w0.natAbs)
  let Shells : Finset (ℕ × Bool × Bool × ℕ) :=
    Finset.Icc 1 ⌊2 * K⌋₊ ×ˢ ((Finset.univ : Finset Bool) ×ˢ ((Finset.univ : Finset Bool) ×ˢ Finset.range R_max))
  have hmaps : ∀ x0 ∈ Off, shellOf x0 ∈ Shells := by
    intro x0 hx0
    obtain ⟨hxP, hne⟩ := mem_filter.mp hx0
    have hk1_dy := (mem_product.mp (mem_product.mp hxP).1).1
    have hj1_I := (mem_product.mp (mem_product.mp hxP).1).2
    have hk2_dy := (mem_product.mp (mem_product.mp hxP).2).1
    have hj2_I := (mem_product.mp (mem_product.mp hxP).2).2
    set g := Nat.gcd x0.1.1 x0.2.1
    have hk1_pos : 0 < x0.1.1 := by have := (mem_Ioc.mp hk1_dy).1; omega
    have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_left _ hk1_pos
    have hg_hi : g ≤ ⌊2 * K⌋₊ := (Nat.gcd_le_left _ hk1_pos).trans (mem_Ioc.mp hk1_dy).2
    have hg_leR : (g : ℝ) ≤ 2 * K := (Nat.cast_le.mpr hg_hi).trans (Nat.floor_le (by positivity))
    have hgpos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg1
    set w0 : ℤ := a * ((x0.1.2 : ℤ) * ((x0.2.1 / g : ℕ) : ℤ) - (x0.2.2 : ℤ) * ((x0.1.1 / g : ℕ) : ℤ))
    have hw_ub : (w0.natAbs : ℝ) ≤ 8 * (a.natAbs : ℝ) * (J : ℝ) * K / (g : ℝ) := by
      have hk1_hi : ((x0.1.1 / g : ℕ) : ℝ) ≤ 2 * K / (g : ℝ) := by
        rw [le_div_iff₀ hgpos]
        have hm : ((x0.1.1 / g : ℕ) : ℝ) * (g : ℝ) = (x0.1.1 : ℝ) := by
          exact_mod_cast (mul_comm _ _).trans (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _))
        have h2K : (x0.1.1 : ℝ) ≤ 2 * K := (Nat.cast_le.mpr (mem_Ioc.mp hk1_dy).2).trans (Nat.floor_le (by positivity))
        linarith only [hm, h2K]
      have hk2_hi : ((x0.2.1 / g : ℕ) : ℝ) ≤ 2 * K / (g : ℝ) := by
        rw [le_div_iff₀ hgpos]
        have hm : ((x0.2.1 / g : ℕ) : ℝ) * (g : ℝ) = (x0.2.1 : ℝ) := by
          exact_mod_cast (mul_comm _ _).trans (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _))
        have h2K : (x0.2.1 : ℝ) ≤ 2 * K := (Nat.cast_le.mpr (mem_Ioc.mp hk2_dy).2).trans (Nat.floor_le (by positivity))
        linarith only [hm, h2K]
      have hj1_hi : (x0.1.2 : ℝ) ≤ (J : ℝ) := by exact_mod_cast (mem_Icc.mp hj1_I).2
      have hj2_hi : (x0.2.2 : ℝ) ≤ (J : ℝ) := by exact_mod_cast (mem_Icc.mp hj2_I).2
      have habs : |(w0 : ℝ)| ≤ 8 * (a.natAbs : ℝ) * (J : ℝ) * K / (g : ℝ) := by
        dsimp only [w0]; push_cast
        rw [abs_mul, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        have hdiff : |(x0.1.2 : ℝ) * ((x0.2.1 / g : ℕ) : ℝ) - (x0.2.2 : ℝ) * ((x0.1.1 / g : ℕ) : ℝ)| ≤
            4 * (J : ℝ) * K / (g : ℝ) := by
          have h1 : (x0.1.2 : ℝ) * ((x0.2.1 / g : ℕ) : ℝ) ≤ 2 * (J : ℝ) * K / (g : ℝ) :=
            (mul_le_mul hj1_hi hk2_hi (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans_eq (by ring)
          have h2 : (x0.2.2 : ℝ) * ((x0.1.1 / g : ℕ) : ℝ) ≤ 2 * (J : ℝ) * K / (g : ℝ) :=
            (mul_le_mul hj2_hi hk1_hi (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans_eq (by ring)
          have hnn1 : 0 ≤ (x0.1.2 : ℝ) * ((x0.2.1 / g : ℕ) : ℝ) := by positivity
          have hnn2 : 0 ≤ (x0.2.2 : ℝ) * ((x0.1.1 / g : ℕ) : ℝ) := by positivity
          have h4eq : 4 * (J : ℝ) * K / (g : ℝ) = 2 * (J : ℝ) * K / (g : ℝ) + 2 * (J : ℝ) * K / (g : ℝ) := by ring
          exact abs_le.mpr ⟨by linarith only [h1, h2, hnn1, hnn2, h4eq], by linarith only [h1, h2, hnn1, hnn2, h4eq]⟩
        calc (a.natAbs : ℝ) * |(x0.1.2 : ℝ) * ((x0.2.1 / g : ℕ) : ℝ) - (x0.2.2 : ℝ) * ((x0.1.1 / g : ℕ) : ℝ)|
            ≤ (a.natAbs : ℝ) * (4 * (J : ℝ) * K / (g : ℝ)) := mul_le_mul_of_nonneg_left hdiff (Nat.cast_nonneg _)
          _ ≤ 8 * (a.natAbs : ℝ) * (J : ℝ) * K / (g : ℝ) := by
              have hnn : 0 ≤ (a.natAbs : ℝ) * (J : ℝ) * K / (g : ℝ) := by positivity
              have h4 : (a.natAbs : ℝ) * (4 * (J : ℝ) * K / (g : ℝ)) = 4 * ((a.natAbs : ℝ) * (J : ℝ) * K / (g : ℝ)) := by ring
              have h8 : 8 * (a.natAbs : ℝ) * (J : ℝ) * K / (g : ℝ) = 8 * ((a.natAbs : ℝ) * (J : ℝ) * K / (g : ℝ)) := by ring
              linarith only [hnn, h4, h8]
      rwa [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at habs
    have hW_x3 : (w0.natAbs : ℝ) ≤ x ^ (3 : ℕ) := by
      have hgeom := (stage4_shell_algebra_le ha hε hε1 hc₁ hc₂ hx16 hQ hc1_le hc2_le hK hL hM
        hQKL hK3Q hKQ2 hQ_med hd1 hd_x hg1 hg_leR hJ1 hJ_ub hT hT4 hLsm hCDI hCdiv hCbig hY100
        (U := (d : ℝ) * K ^ 2 / (g : ℝ)) (W := max 1 (w0.natAbs : ℝ)) le_rfl (by linarith only [show (0 : ℝ) ≤ (d : ℝ) * K ^ 2 / (g : ℝ) by positivity])
        (le_max_left _ _) (max_le (by
          have hw_ge1 : (1 : ℝ) ≤ (w0.natAbs : ℝ) := by
            have hne0 : w0 ≠ 0 := by
              dsimp only [w0]; refine mul_ne_zero ha fun hz => hne ?_
              have heqN : x0.1.2 * (x0.2.1 / g) = x0.2.2 * (x0.1.1 / g) := by exact_mod_cast (sub_eq_zero.mp hz)
              have hm1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left x0.1.1 x0.2.1)
              have hm2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right x0.1.1 x0.2.1)
              calc x0.2.2 * x0.1.1 = g * (x0.2.2 * (x0.1.1 / g)) := by (conv_lhs => rw [← hm1]); ring
                _ = g * (x0.1.2 * (x0.2.1 / g)) := by rw [heqN]
                _ = x0.1.2 * x0.2.1 := by (conv_rhs => rw [← hm2]); ring
            exact_mod_cast Int.natAbs_pos.mpr hne0
          exact hw_ge1.trans hw_ub) hw_ub)).1
      exact (le_max_right _ _).trans hgeom.2.2.2.2.2.1
    have hlog_lt : Nat.log 2 w0.natAbs < R_max :=
      Nat.lt_succ_of_le (Nat.log_mono_right (Nat.le_floor hW_x3))
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨hg1, hg_hi⟩, mem_product.mpr ⟨mem_univ _, mem_product.mpr ⟨mem_univ _, mem_range.mpr hlog_lt⟩⟩⟩

  have hper_shell (sh : ℕ × Bool × Bool × ℕ) (hsh : sh ∈ Shells) :
      ‖∑ x0 ∈ Off.filter (fun x0 => shellOf x0 = sh), term x0‖ ≤
      (1 / (sh.1 : ℝ)) * (d : ℝ) ^ 2 * K ^ 2 * M * Q * x ^ (-(3 * ε / 8)) := by
    rcases sh with ⟨g, s_u, neg, r⟩
    have hgI := (mem_product.mp hsh).1
    have hg1 : 1 ≤ g := (mem_Icc.mp hgI).1
    have hg_le : (g : ℝ) ≤ 2 * K := (Nat.cast_le.mpr (mem_Icc.mp hgI).2).trans (Nat.floor_le (by positivity))
    have hgpos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg1
    let S_sh := P.filter (fun x0 =>
      x0.2.2 * x0.1.1 ≠ x0.1.2 * x0.2.1 ∧
      Nat.gcd x0.1.1 x0.2.1 = g ∧
      ((2 * ((d : ℝ) * K ^ 2 / (g : ℝ)) < ((d * g * (x0.1.1 / g) * (x0.2.1 / g) : ℕ) : ℝ)) ↔ s_u = true) ∧
      ((a * ((x0.1.2 : ℤ) * ((x0.2.1 / g : ℕ) : ℤ) - (x0.2.2 : ℤ) * ((x0.1.1 / g : ℕ) : ℤ)) < 0) ↔ neg = true) ∧
      Nat.log 2 (a * ((x0.1.2 : ℤ) * ((x0.2.1 / g : ℕ) : ℤ) - (x0.2.2 : ℤ) * ((x0.1.1 / g : ℕ) : ℤ))).natAbs = r)
    have hfil_eq : Off.filter (fun x0 => shellOf x0 = (g, s_u, neg, r)) = S_sh := by
      have hdec_iff : ∀ (Q_p : Prop) [Decidable Q_p] (b : Bool), (decide Q_p = b) ↔ (Q_p ↔ b = true) := fun Q_p _ b => by
        cases b <;> simp
      ext x0; simp only [Off, S_sh, shellOf, mem_filter, Prod.mk.injEq, hdec_iff]
      constructor
      · rintro ⟨⟨hxP, hne⟩, rfl, h1, h2, h3⟩; exact ⟨hxP, hne, rfl, h1, h2, h3⟩
      · rintro ⟨hxP, hne, rfl, h1, h2, h3⟩; exact ⟨⟨hxP, hne⟩, rfl, h1, h2, h3⟩
    rw [hfil_eq]
    by_cases hemp : S_sh = ∅
    · rw [hemp, sum_empty, norm_zero]; positivity
    obtain ⟨x_wit, hx_wit⟩ := Finset.nonempty_iff_ne_empty.mpr hemp

    let U : ℝ := if s_u then 2 * ((d : ℝ) * K ^ 2 / (g : ℝ)) else (d : ℝ) * K ^ 2 / (g : ℝ)
    let W : ℝ := (2 : ℝ) ^ r
    have hU_lo : (d : ℝ) * K ^ 2 / (g : ℝ) ≤ U := by
      dsimp only [U]; split_ifs <;> linarith only [show (0 : ℝ) ≤ (d : ℝ) * K ^ 2 / (g : ℝ) by positivity]
    have hU_hi : U ≤ 2 * ((d : ℝ) * K ^ 2 / (g : ℝ)) := by
      dsimp only [U]; split_ifs <;> linarith only [show (0 : ℝ) ≤ (d : ℝ) * K ^ 2 / (g : ℝ) by positivity]
    have hW1 : 1 ≤ W := one_le_pow₀ (by norm_num)
    have hW_ub : W ≤ 8 * (a.natAbs : ℝ) * (J : ℝ) * K / (g : ℝ) := by
      obtain ⟨hxP, hne, hgcd, _, _, hlog⟩ := mem_filter.mp hx_wit
      have hk1_dy := (mem_product.mp (mem_product.mp hxP).1).1
      have hj1_I := (mem_product.mp (mem_product.mp hxP).1).2
      have hk2_dy := (mem_product.mp (mem_product.mp hxP).2).1
      have hj2_I := (mem_product.mp (mem_product.mp hxP).2).2
      set w0 : ℤ := a * ((x_wit.1.2 : ℤ) * ((x_wit.2.1 / g : ℕ) : ℤ) - (x_wit.2.2 : ℤ) * ((x_wit.1.1 / g : ℕ) : ℤ))
      have hw0_ne : w0 ≠ 0 := by
        dsimp only [w0]; refine mul_ne_zero ha fun hz => hne ?_
        have heqN : x_wit.1.2 * (x_wit.2.1 / g) = x_wit.2.2 * (x_wit.1.1 / g) := by exact_mod_cast (sub_eq_zero.mp hz)
        have hm1 := Nat.mul_div_cancel' (hgcd ▸ Nat.gcd_dvd_left x_wit.1.1 x_wit.2.1)
        have hm2 := Nat.mul_div_cancel' (hgcd ▸ Nat.gcd_dvd_right x_wit.1.1 x_wit.2.1)
        calc x_wit.2.2 * x_wit.1.1 = g * (x_wit.2.2 * (x_wit.1.1 / g)) := by (conv_lhs => rw [← hm1]); ring
          _ = g * (x_wit.1.2 * (x_wit.2.1 / g)) := by rw [heqN]
          _ = x_wit.1.2 * x_wit.2.1 := by (conv_rhs => rw [← hm2]); ring
      have h2r_le : W ≤ (w0.natAbs : ℝ) := by
        dsimp only [W]; exact_mod_cast (hlog ▸ Nat.pow_log_le_self 2 (Int.natAbs_pos.mpr hw0_ne).ne')
      have hk1_hi : ((x_wit.1.1 / g : ℕ) : ℝ) ≤ 2 * K / (g : ℝ) := by
        rw [le_div_iff₀ hgpos]
        have hm : ((x_wit.1.1 / g : ℕ) : ℝ) * (g : ℝ) = (x_wit.1.1 : ℝ) := by
          exact_mod_cast (mul_comm _ _).trans (Nat.mul_div_cancel' (hgcd ▸ Nat.gcd_dvd_left _ _))
        have h2K : (x_wit.1.1 : ℝ) ≤ 2 * K := (Nat.cast_le.mpr (mem_Ioc.mp hk1_dy).2).trans (Nat.floor_le (by positivity))
        linarith only [hm, h2K]
      have hk2_hi : ((x_wit.2.1 / g : ℕ) : ℝ) ≤ 2 * K / (g : ℝ) := by
        rw [le_div_iff₀ hgpos]
        have hm : ((x_wit.2.1 / g : ℕ) : ℝ) * (g : ℝ) = (x_wit.2.1 : ℝ) := by
          exact_mod_cast (mul_comm _ _).trans (Nat.mul_div_cancel' (hgcd ▸ Nat.gcd_dvd_right _ _))
        have h2K : (x_wit.2.1 : ℝ) ≤ 2 * K := (Nat.cast_le.mpr (mem_Ioc.mp hk2_dy).2).trans (Nat.floor_le (by positivity))
        linarith only [hm, h2K]
      have hj1_hi : (x_wit.1.2 : ℝ) ≤ (J : ℝ) := by exact_mod_cast (mem_Icc.mp hj1_I).2
      have hj2_hi : (x_wit.2.2 : ℝ) ≤ (J : ℝ) := by exact_mod_cast (mem_Icc.mp hj2_I).2
      have habs : (w0.natAbs : ℝ) ≤ 8 * (a.natAbs : ℝ) * (J : ℝ) * K / (g : ℝ) := by
        have hcast : (w0.natAbs : ℝ) = |(w0 : ℝ)| := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        rw [hcast]; dsimp only [w0]; push_cast
        rw [abs_mul, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        have h1 : (x_wit.1.2 : ℝ) * ((x_wit.2.1 / g : ℕ) : ℝ) ≤ 2 * (J : ℝ) * K / (g : ℝ) :=
          (mul_le_mul hj1_hi hk2_hi (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans_eq (by ring)
        have h2 : (x_wit.2.2 : ℝ) * ((x_wit.1.1 / g : ℕ) : ℝ) ≤ 2 * (J : ℝ) * K / (g : ℝ) :=
          (mul_le_mul hj2_hi hk1_hi (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans_eq (by ring)
        have hdiff : |(x_wit.1.2 : ℝ) * ((x_wit.2.1 / g : ℕ) : ℝ) - (x_wit.2.2 : ℝ) * ((x_wit.1.1 / g : ℕ) : ℝ)| ≤
            4 * (J : ℝ) * K / (g : ℝ) := by
          have hnn1 : (0 : ℝ) ≤ (x_wit.1.2 : ℝ) * ((x_wit.2.1 / g : ℕ) : ℝ) := by positivity
          have hnn2 : (0 : ℝ) ≤ (x_wit.2.2 : ℝ) * ((x_wit.1.1 / g : ℕ) : ℝ) := by positivity
          have h4eq : 4 * (J : ℝ) * K / (g : ℝ) = 2 * (J : ℝ) * K / (g : ℝ) + 2 * (J : ℝ) * K / (g : ℝ) := by ring
          exact abs_le.mpr ⟨by linarith only [h1, h2, hnn1, hnn2, h4eq], by linarith only [h1, h2, hnn1, hnn2, h4eq]⟩
        calc (a.natAbs : ℝ) * _ ≤ (a.natAbs : ℝ) * (4 * (J : ℝ) * K / (g : ℝ)) := mul_le_mul_of_nonneg_left hdiff (Nat.cast_nonneg _)
          _ ≤ 8 * (a.natAbs : ℝ) * (J : ℝ) * K / (g : ℝ) := by
              have hnn : 0 ≤ (a.natAbs : ℝ) * (J : ℝ) * K / (g : ℝ) := by positivity
              have h4 : (a.natAbs : ℝ) * (4 * (J : ℝ) * K / (g : ℝ)) = 4 * ((a.natAbs : ℝ) * (J : ℝ) * K / (g : ℝ)) := by ring
              have h8 : 8 * (a.natAbs : ℝ) * (J : ℝ) * K / (g : ℝ) = 8 * ((a.natAbs : ℝ) * (J : ℝ) * K / (g : ℝ)) := by ring
              linarith only [hnn, h4, h8]
      exact h2r_le.trans habs
    obtain ⟨hrew, hE_le⟩ := stage4_offdiag_shell_energy ha hK1 hd1 hJ1 hg1 hT (by positivity : 0 < ε / 1000)
      hCdiv hdiv_bd η' φ hη' hφ s_u neg r
    obtain ⟨⟨hU_gt1, hW_le_U, hM_x3, hQ_x3, hU_x3, hW_x3, h4U_x3⟩, hY_all, halg⟩ :=
      stage4_shell_algebra_le ha hε hε1 hc₁ hc₂ hx16 hQ hc1_le hc2_le hK hL hM
        hQKL hK3Q hKQ2 hQ_med hd1 hd_x hg1 hg_le hJ1 hJ_ub hT hT4 hLsm hCDI hCdiv hCbig hY100
        hU_lo hU_hi hW1 hW_ub
    have hV_x3 : (1 : ℝ) ≤ x ^ (3 : ℕ) := one_le_pow₀ hx1
    let B_sh (u v : ℕ) (w0 : ℤ) : ℂ :=
      if v = 1 then
        ∑ x0 ∈ S_sh.filter (fun x0 =>
            d * g * (x0.1.1 / g) * (x0.2.1 / g) = u ∧
            a * ((x0.1.2 : ℤ) * ((x0.2.1 / g : ℕ) : ℤ) - (x0.2.2 : ℤ) * ((x0.1.1 / g : ℕ) : ℤ)) = w0),
          η' x0.1.1 * φ x0.1.2 * starRingEnd ℂ (η' x0.2.1 * φ x0.2.2)
      else 0
    have hdi_sq := hDI hxDI hU_gt1 le_rfl hW1 (by simpa only [mul_one] using hW_le_U)
      hM1 hM_x3 hQ hQ_x3 hU_x3 hV_x3 hW_x3 h4U_x3 neg B_sh
      (fun j hj => (hY_all j hj).1) (fun j hj => (hY_all j hj).2)
    have hKnn : 0 ≤ correctedKSq U 1 W Q M :=
      correctedKSq_nonneg (by linarith only [hU_gt1]) zero_le_one (by linarith only [hW1]) hQpos.le hMpos.le
    have hsq_le : ‖∑ x0 ∈ S_sh, term x0‖ ^ 2 ≤
        ((1 / (g : ℝ)) * (d : ℝ) ^ 2 * K ^ 2 * M * Q * x ^ (-(3 * ε / 8))) ^ 2 := by
      rw [hrew Q M]
      refine (hdi_sq.trans (mul_le_mul_of_nonneg_left hE_le (by positivity))).trans (halg.trans_eq ?_)
      rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, div_pow, one_pow,
        ← Real.rpow_natCast (x ^ (-(3 * ε / 8))) 2, ← Real.rpow_mul hxpos.le,
        show -(3 * ε / 8) * (2 : ℕ) = -(3 * ε / 4) by norm_num; ring]; ring
    exact le_of_sq_le_sq hsq_le (by positivity)

  have hpart := Finset.sum_fiberwise_of_maps_to (s := Off) (t := Shells) (g := shellOf) hmaps term
  have hR_le : (R_max : ℝ) ≤ 10 * (Real.log x + 1) := by
    dsimp only [R_max]
    have hfl_le : (⌊x ^ (3 : ℕ)⌋₊ : ℝ) ≤ x ^ (3 : ℕ) := Nat.floor_le (by positivity)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith only [this]
    have hnat_log : (Nat.log 2 ⌊x ^ (3 : ℕ)⌋₊ : ℝ) ≤ 6 * Real.log x := by
      by_cases hz : ⌊x ^ (3 : ℕ)⌋₊ = 0
      · rw [hz, Nat.log_zero_right, Nat.cast_zero]; exact mul_nonneg (by norm_num) (Real.log_nonneg hx1)
      · have h2p : (2 : ℝ) ^ Nat.log 2 ⌊x ^ (3 : ℕ)⌋₊ ≤ x ^ (3 : ℕ) :=
          (by exact_mod_cast Nat.pow_log_le_self 2 hz : (2 : ℝ) ^ Nat.log 2 ⌊x ^ (3 : ℕ)⌋₊ ≤ (⌊x ^ (3 : ℕ)⌋₊ : ℝ)).trans hfl_le
        have hlg := Real.log_le_log (pow_pos (by norm_num) _) h2p
        rw [Real.log_pow, Real.log_pow] at hlg
        have h1 : (Nat.log 2 ⌊x ^ (3 : ℕ)⌋₊ : ℝ) * (1 / 2 : ℝ) ≤ (Nat.log 2 ⌊x ^ (3 : ℕ)⌋₊ : ℝ) * Real.log 2 :=
          mul_le_mul_of_nonneg_left hlog2_ge (Nat.cast_nonneg _)
        norm_num only [Nat.cast_ofNat] at hlg; linarith only [h1, hlg]
    push_cast; linarith only [hnat_log, Real.log_nonneg hx1]
  have hharm : (∑ g ∈ Finset.Icc 1 ⌊2 * K⌋₊, (1 : ℝ) / (g : ℝ)) ≤ 2 * (Real.log x + 1) := by
    have h2K1 : 1 ≤ ⌊2 * K⌋₊ := Nat.le_floor (by rw [Nat.cast_one]; linarith only [hK1])
    have h2K_le : ((⌊2 * K⌋₊ : ℕ) : ℝ) ≤ x ^ (2 : ℕ) := by
      have hK_x : K ≤ c₂ * x := by
        have hLM1 : 1 ≤ L * M := one_le_mul_of_one_le_of_one_le ((Real.one_le_rpow hx1 hε.le).trans hL) hM1
        nlinarith only [hc2_le, hLM1, hKpos]
      have hc2_x : c₂ ≤ x ^ (ε / 100) := by
        have h1 : c₂ ≤ (1 + c₂) ^ 2 := by nlinarith only [hc₂]
        have h11 : 1 ≤ (1 + c₁⁻¹) ^ 2 := one_le_pow₀ (by have : 0 < c₁⁻¹ := inv_pos.mpr hc₁; linarith only [this])
        have h1a : 1 ≤ (1 + (a.natAbs : ℝ)) ^ 2 := one_le_pow₀ (by
          have ha1 : (1 : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr ha
          linarith only [ha1])
        have hrest : 1 ≤ 1000000 * C_DI * C_div * (1 + c₁⁻¹) ^ 2 * (1 + (a.natAbs : ℝ)) ^ 2 :=
          one_le_prod5 (by norm_num) hCDI hCdiv h11 h1a
        have hm := le_mul_of_one_le_left (sq_nonneg (1 + c₂)) hrest
        have h2 : (1 + c₂) ^ 2 ≤ 1000000 * C_DI * C_div * (1 + c₂) ^ 2 * (1 + c₁⁻¹) ^ 2 * (1 + (a.natAbs : ℝ)) ^ 2 := by
          linarith only [hm]
        exact h1.trans (h2.trans hCbig)
      have h2x : 2 * c₂ ≤ x := by
        have hxe : x ^ (ε / 100) ≤ x ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε1])
        have h2 : 2 ≤ x ^ (1 / 2 : ℝ) := by rw [← Real.sqrt_eq_rpow, Real.le_sqrt zero_le_two hxpos.le]; linarith only [hx16]
        calc 2 * c₂ ≤ x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) := mul_le_mul h2 (hc2_x.trans hxe) hc₂.le (by positivity)
          _ = x := by rw [← Real.rpow_add hxpos]; norm_num
      calc ((⌊2 * K⌋₊ : ℕ) : ℝ) ≤ 2 * K := Nat.floor_le (by positivity)
        _ ≤ (2 * c₂) * x := by nlinarith only [hK_x]
        _ ≤ x * x := mul_le_mul_of_nonneg_right h2x hxpos.le
        _ = x ^ (2 : ℕ) := by ring
    have hlg := Real.log_le_log (by exact_mod_cast h2K1) h2K_le
    rw [Real.log_pow] at hlg; norm_num only [Nat.cast_ofNat] at hlg
    exact (harmonic_le_log_add_one h2K1).trans (by linarith only [hlg])
  calc ‖∑ x0 ∈ Off, term x0‖
      = ‖∑ sh ∈ Shells, ∑ x0 ∈ Off.filter (fun x0 => shellOf x0 = sh), term x0‖ := by rw [hpart]
    _ ≤ ∑ sh ∈ Shells, ‖∑ x0 ∈ Off.filter (fun x0 => shellOf x0 = sh), term x0‖ := norm_sum_le _ _
    _ ≤ ∑ sh ∈ Shells, (1 / (sh.1 : ℝ)) * (d : ℝ) ^ 2 * K ^ 2 * M * Q * x ^ (-(3 * ε / 8)) := sum_le_sum hper_shell
    _ = (∑ g ∈ Finset.Icc 1 ⌊2 * K⌋₊, (1 : ℝ) / (g : ℝ)) * (4 * (R_max : ℝ)) *
          ((d : ℝ) ^ 2 * K ^ 2 * M * Q * x ^ (-(3 * ε / 8))) := by
        dsimp only [Shells]
        rw [Finset.sum_product]
        simp_rw [Finset.sum_product, sum_const, Finset.card_univ, Fintype.card_bool, card_range, nsmul_eq_mul]
        rw [sum_mul, sum_mul]; refine sum_congr rfl fun _ _ => by push_cast; ring
    _ ≤ (2 * (Real.log x + 1)) * (4 * (10 * (Real.log x + 1))) *
          ((d : ℝ) ^ 2 * K ^ 2 * M * Q * x ^ (-(3 * ε / 8))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hharm (mul_le_mul_of_nonneg_left hR_le (by norm_num))
          (by positivity) (by linarith only [Real.log_nonneg hx1])) (by positivity)
    _ = 80 * (Real.log x + 1) ^ 2 * (d : ℝ) ^ 2 * K ^ 2 * M * Q * x ^ (-(3 * ε / 8)) := by ring

end
end MaynardReduction.TripleSmooth
