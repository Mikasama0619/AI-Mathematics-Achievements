import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.ThreeRough
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.ThreeRemainder

/- The outer prime box separation and bounded-parameter treatment are
adapted from ThreePrimes by Meredith2328, Goldbach 10ed3398, Apache-2.0, as present
at d7456e0c. The prime-to-rough error has no engine parameters. The
rough main term uses the two bilinear estimates and the strict triple
dispersion estimate. -/

namespace MaynardReduction.ThreePrimes
open Finset Filter TripleBoxes TripleDispersion TypePrep
open scoped BigOperators Classical
noncomputable section

set_option maxHeartbeats 1800000 in
private lemma threePrimes_prime_box_small_x_le
    {a : ℤ} {A c₂ X₀ x Q₁ Q₂ : ℝ} {P : Fin 3 → ℝ} {constraints : List (MonomialConstraint 3)}
    (hA : 0 < A) (hc2 : 0 < c₂) (hx16 : 16 ≤ x) (hxLt : x < X₀)
    (hQ1 : 1 ≤ Q₁) (hQ2 : 1 ≤ Q₂) (hQleX : Q₁ * Q₂ ≤ x)
    (hP1 : ∀ i : Fin 3, 1 ≤ P i) (hProdHi : (∏ i : Fin 3, P i) ≤ c₂ * x) :
    ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
        ‖∑ n ∈ (dyadicBox P).filter (fun n => (∀ i : Fin 3, (n i).Prime) ∧ ∀ c ∈ constraints, c.holds n),
          apWeightC a (q₁ * q₂) (∏ i : Fin 3, n i)‖ ≤
      (64 * c₂ * X₀ ^ 2 * (Real.log X₀) ^ A) * x / (Real.log x) ^ A := by
  have hxPos : 0 < x := by linarith only [hx16]
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
  have hQ1leX : Q₁ ≤ x := (le_mul_of_one_le_right (by linarith only [hQ1]) hQ2).trans hQleX
  have hQ2leX : Q₂ ≤ x := (le_mul_of_one_le_left (by linarith only [hQ2]) hQ1).trans hQleX
  have hCardQ : ∀ Q : ℝ, 1 ≤ Q → Q ≤ x → (((dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs)).card : ℝ) ≤ 2 * X₀ := fun Q hQ hQle => by
    have hSub : (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs) ⊆ Finset.Icc 1 ⌊2 * Q⌋₊ := fun q hq =>
      Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1; omega, (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).2⟩
    have h1 : (((dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs)).card : ℝ) ≤ 2 * Q :=
      (Nat.cast_le.mpr ((Finset.card_le_card hSub).trans_eq (by simp [Nat.card_Icc]))).trans (Nat.floor_le (by linarith only [hQ]))
    linarith only [h1, hQle, hxLt]
  have hBoxCard : ((dyadicBox P).card : ℝ) ≤ 8 * c₂ * x := by
    have hCard1 : ∀ i : Fin 3, ((dyadicIoc (P i)).card : ℝ) ≤ 2 * P i := fun i =>
      (Nat.cast_le.mpr (by rw [dyadicIoc, Nat.card_Ioc]; omega : (dyadicIoc (P i)).card ≤ ⌊2 * P i⌋₊)).trans (Nat.floor_le (by linarith only [hP1 i]))
    dsimp [dyadicBox]; rw [Fintype.card_piFinset, Nat.cast_prod, Fin.prod_univ_three]
    rw [Fin.prod_univ_three] at hProdHi
    calc ((dyadicIoc (P 0)).card : ℝ) * ((dyadicIoc (P 1)).card : ℝ) * ((dyadicIoc (P 2)).card : ℝ)
        ≤ (2 * P 0) * (2 * P 1) * (2 * P 2) :=
          mul_le_mul (mul_le_mul (hCard1 0) (hCard1 1) (Nat.cast_nonneg _) (by linarith only [hP1 0])) (hCard1 2) (Nat.cast_nonneg _)
            (mul_nonneg (by linarith only [hP1 0]) (by linarith only [hP1 1]))
      _ = 8 * (P 0 * P 1 * P 2) := by ring
      _ ≤ 8 * (c₂ * x) := mul_le_mul_of_nonneg_left hProdHi (by norm_num)
      _ = 8 * c₂ * x := by ring
  have hEachQ : ∀ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∀ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
        ‖∑ n ∈ (dyadicBox P).filter (fun n => (∀ i : Fin 3, (n i).Prime) ∧ ∀ c ∈ constraints, c.holds n),
          apWeightC a (q₁ * q₂) (∏ i : Fin 3, n i)‖ ≤ 16 * c₂ * x := fun q₁ hq1 q₂ hq2 => by
    have hq1_1 : 1 ≤ q₁ := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq1).1).1; omega
    have hq2_1 : 1 ≤ q₂ := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq2).1).1; omega
    have hAp2 : ∀ r, ‖apWeightC a (q₁ * q₂) r‖ ≤ 2 := fun r => by
      have hphi1 : (1 : ℝ) ≤ ((q₁ * q₂).totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by nlinarith)
      have h1 := norm_apWeightC_le a (q₁ * q₂) r
      have h2 : (1 : ℝ) / ((q₁ * q₂).totient : ℝ) ≤ 1 := div_le_one_of_le₀ hphi1 (by positivity)
      have h3 : (if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((r : ℤ) - a) then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
      linarith only [h1, h2, h3]
    calc _ ≤ ∑ n ∈ (dyadicBox P).filter (fun n => (∀ i : Fin 3, (n i).Prime) ∧ ∀ c ∈ constraints, c.holds n),
              ‖apWeightC a (q₁ * q₂) (∏ i : Fin 3, n i)‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ (dyadicBox P).filter (fun n => (∀ i : Fin 3, (n i).Prime) ∧ ∀ c ∈ constraints, c.holds n), (2 : ℝ) :=
          Finset.sum_le_sum fun n _ => hAp2 _
      _ = (((dyadicBox P).filter (fun n => (∀ i : Fin 3, (n i).Prime) ∧ ∀ c ∈ constraints, c.holds n)).card : ℝ) * 2 := by simp
      _ ≤ ((dyadicBox P).card : ℝ) * 2 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))) zero_le_two
      _ ≤ (8 * c₂ * x) * 2 := mul_le_mul_of_nonneg_right hBoxCard zero_le_two
      _ = 16 * c₂ * x := by ring
  have hLogLe : (Real.log x) ^ A ≤ (Real.log X₀) ^ A :=
    Real.rpow_le_rpow hlogPos.le (Real.log_le_log hxPos hxLt.le) hA.le
  calc _ ≤ ∑ _q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
            ∑ _q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs), (16 * c₂ * x) :=
        Finset.sum_le_sum fun q₁ hq1 => Finset.sum_le_sum fun q₂ hq2 => hEachQ q₁ hq1 q₂ hq2
    _ = (((dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs)).card : ℝ) *
        (((dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs)).card : ℝ) * (16 * c₂ * x) := by simp [mul_assoc]
    _ ≤ ((2 * X₀) * (2 * X₀)) * (16 * c₂ * x) :=
        mul_le_mul_of_nonneg_right (mul_le_mul (hCardQ Q₁ hQ1 hQ1leX) (hCardQ Q₂ hQ2 hQ2leX) (Nat.cast_nonneg _) (by linarith only [hx16, hxLt])) (by positivity)
    _ = (64 * c₂ * X₀ ^ 2) * x := by ring
    _ ≤ (64 * c₂ * X₀ ^ 2 * (Real.log X₀) ^ A) * x / (Real.log x) ^ A := by
        rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogPos A)]
        calc (64 * c₂ * X₀ ^ 2) * x * (Real.log x) ^ A
            ≤ (64 * c₂ * X₀ ^ 2) * x * (Real.log X₀) ^ A :=
              mul_le_mul_of_nonneg_left hLogLe (by positivity)
          _ = (64 * c₂ * X₀ ^ 2 * (Real.log X₀) ^ A) * x := by ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem threePrimes_prime_box_of_engines
    (hFouvry : PropFouvryHyp)
    (hSmallDiv : PropSmallDivisorHyp)
    (hTD : TripleDispersion.PropTripleBy true)
    {a : ℤ} (ha : a ≠ 0) (W_max : ℕ) {ε A c₁ c₂ : ℝ}
    (hε : 0 < ε) (hA : 0 < A) (hc1 : 0 < c₁) (hc12 : c₁ ≤ c₂) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x Q₁ Q₂ : ℝ) (P : Fin 3 → ℝ) (constraints : List (MonomialConstraint 3)),
        16 ≤ x →
        MaynardModuliRegion x ε Q₁ Q₂ →
        x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂ →
        (∀ i : Fin 3, z1Param x ε ≤ P i ∧ P i ≤ x ^ ((3 : ℝ) / 7 + (4 : ℝ) / 5 * internalEps ε)) →
        c₁ * x ≤ (∏ i : Fin 3, P i) → (∏ i : Fin 3, P i) ≤ c₂ * x →
        (constraints.map MonomialConstraint.sepWidth).sum ≤ W_max →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ n ∈ (dyadicBox P).filter (fun n => (∀ i : Fin 3, (n i).Prime) ∧ ∀ c ∈ constraints, c.holds n),
              apWeightC a (q₁ * q₂) (∏ i : Fin 3, n i)‖ ≤
          C * x / (Real.log x) ^ A := by
  let C_K : ℕ := ⌈2 * A + (2 : ℝ) ^ (4 * 0 + 2 * 3) + 300⌉₊
  let A_box : ℝ := A + ((3 * C_K : ℕ) : ℝ)
  have hAboxPos : 0 < A_box := by dsimp [A_box]; positivity
  obtain ⟨C_err, hCerrPos, x_sep, hxSep16, hSep⟩ :=
    separation_monomial_apC (r := 3) 0 W_max a A c₂ hA (by linarith only [hc1, hc12])
  obtain ⟨C_rem, hCremPos, x_rem, hxRem16, hRem⟩ :=
    h5ThreePrimes_threePrimes_prime_sub_rough_le ha hε hAboxPos hc1 hc12
  obtain ⟨C_rgh, hCrghPos, x_rgh, hxRgh16, hRgh⟩ :=
    threePrimes_rough_box_le hFouvry hSmallDiv hTD ha hε hAboxPos hc1 hc12
  have hEv : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ C_K ≤ x ^ ((1 : ℝ) / 7) := by
    have ho := (isLittleO_log_rpow_rpow_atTop (C_K : ℝ) (by norm_num : (0 : ℝ) < 1 / 7)).bound (by norm_num : (0 : ℝ) < 1)
    filter_upwards [ho, eventually_ge_atTop (16 : ℝ)] with x hx hx16
    have hlogPos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
    simpa only [Real.norm_eq_abs, Real.rpow_natCast, abs_of_nonneg (pow_nonneg hlogPos.le C_K),
      abs_of_nonneg (Real.rpow_nonneg (by linarith only [hx16]) _), one_mul] using hx
  obtain ⟨x_ev, hxEv⟩ := eventually_atTop.mp hEv
  let X₀ : ℝ := max (max x_sep x_rem) (max x_rgh x_ev)
  have hX0_16 : 16 ≤ X₀ := (hxSep16.trans (le_max_left _ _)).trans (le_max_left _ _)
  let C_big : ℝ := C_err + C_rem + C_rgh
  let C_small : ℝ := 64 * c₂ * X₀ ^ 2 * (Real.log X₀) ^ A + 1
  refine ⟨max C_big C_small, lt_of_lt_of_le (by dsimp [C_big]; positivity) (le_max_left _ _), ?_⟩
  intro x Q₁ Q₂ P constraints hx16 hReg hQlo hPbds hProdLo hProdHi hWsum
  have hxPos : 0 < x := by linarith only [hx16]
  have hlogGe2 : 2 ≤ Real.log x := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  have hlogPos : 0 < Real.log x := by linarith only [hlogGe2]
  have hZ1ge1 : 1 ≤ z1Param x ε := Real.one_le_rpow (by linarith only [hx16]) (by have := (internalEps_props hε).1; positivity)
  have hP1 : ∀ i : Fin 3, 1 ≤ P i := fun i => hZ1ge1.trans (hPbds i).1
  by_cases hxBig : X₀ ≤ x
  · have hxSep : x_sep ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hxBig
    have hxRem : x_rem ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hxBig
    have hxRgh : x_rgh ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hxBig
    have hLog17 : (Real.log x) ^ C_K ≤ x ^ ((1 : ℝ) / 7) := hxEv x ((le_max_right _ _).trans ((le_max_right _ _).trans hxBig))
    have hQ34 : Q₁ * Q₂ ≤ x ^ ((3 : ℝ) / 4) :=
      (maynardModuliRegion_smallTypeII_bounds hx16 hReg).1.le.trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε]))
    let K : ℕ := ⌊(Real.log x) ^ C_K⌋₊
    have hK1 : 1 ≤ K := Nat.le_floor (one_le_pow₀ (by linarith only [hlogGe2]))
    have hPivot : ∀ c ∈ constraints, (K : ℝ) ≤ P c.pivot := fun c _ => by
      have h1 : (K : ℝ) ≤ (Real.log x) ^ C_K := Nat.floor_le (by positivity)
      have h2 : x ^ ((1 : ℝ) / 7) ≤ z1Param x ε :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [(internalEps_props hε).1])
      exact h1.trans (hLog17.trans (h2.trans (hPbds c.pivot).1))
    let α_pr : (Fin 3 → ℕ) → ℂ := fun n => if ∀ i : Fin 3, (n i).Prime then 1 else 0
    have hαBd : ∀ n ∈ dyadicBox P, ‖α_pr n‖ ≤ ((∏ i : Fin 3, n i).divisors.card : ℝ) ^ (0 : ℕ) := fun n _ => by
      rw [pow_zero]; dsimp [α_pr]; split_ifs <;> simp
    have hFiltEq : ∀ q : ℕ,
        (∑ n ∈ (dyadicBox P).filter (fun n => (∀ i : Fin 3, (n i).Prime) ∧ ∀ c ∈ constraints, c.holds n),
          apWeightC a q (∏ i : Fin 3, n i)) =
        ∑ n ∈ (dyadicBox P).filter (fun n => ∀ c ∈ constraints, c.holds n),
          α_pr n * apWeightC a q (∏ i : Fin 3, n i) := fun q => by
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      dsimp [α_pr]; by_cases h1 : ∀ i : Fin 3, (n i).Prime <;> by_cases h2 : ∀ c ∈ constraints, c.holds n <;> simp [h1, h2]
    simp_rw [hFiltEq]
    have hSepRes := hSep x Q₁ Q₂ P constraints α_pr hxSep hReg.1 hReg.2.1 hQ34 hP1 hProdHi hWsum hPivot hαBd
    refine hSepRes.trans ?_
    have hEachJ : ∀ j ∈ (Fintype.piFinset fun _ : Fin 3 => Finset.range K).filter
          (fun j => ∀ n ∈ subBox P K j, ∀ c ∈ constraints, c.holds n),
        (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ n ∈ subBox P K j, α_pr n * apWeightC a (q₁ * q₂) (∏ i : Fin 3, n i)‖) ≤
        (C_rem + C_rgh) * x / (Real.log x) ^ A_box := by
      intro j hj
      have hjG := (Finset.mem_filter.mp hj).1
      let lo : Fin 3 → ℕ := fun i => ⌊P i⌋₊ + j i * (⌊2 * P i⌋₊ - ⌊P i⌋₊) / K + 1
      let hi : Fin 3 → ℕ := fun i => ⌊P i⌋₊ + (j i + 1) * (⌊2 * P i⌋₊ - ⌊P i⌋₊) / K
      have hIocEq : ∀ i : Fin 3, subIoc ⌊P i⌋₊ ⌊2 * P i⌋₊ K (j i) = Finset.Icc (lo i) (hi i) := fun i => by
        ext u; simp only [subIoc, lo, hi, Finset.mem_Ioc, Finset.mem_Icc]; omega
      have hHiLe : ∀ i : Fin 3, hi i ≤ ⌊2 * P i⌋₊ := fun i => by
        have hji : j i < K := Finset.mem_range.mp (Fintype.mem_piFinset.mp hjG i)
        have h1 : (j i + 1) * (⌊2 * P i⌋₊ - ⌊P i⌋₊) / K ≤ ⌊2 * P i⌋₊ - ⌊P i⌋₊ :=
          (Nat.div_le_div_right (Nat.mul_le_mul_right _ hji)).trans_eq (Nat.mul_div_cancel_left _ (by omega))
        have h2 : ⌊P i⌋₊ ≤ ⌊2 * P i⌋₊ := Nat.floor_mono (by linarith only [hP1 i])
        dsimp [hi]; omega
      have hSubEq : ∀ q : ℕ,
          (∑ n ∈ subBox P K j, α_pr n * apWeightC a q (∏ i : Fin 3, n i)) =
          ∑ p₁ ∈ (Finset.Icc (lo 0) (hi 0)).filter Nat.Prime,
            ∑ p₂ ∈ (Finset.Icc (lo 1) (hi 1)).filter Nat.Prime,
              ∑ p₃ ∈ (Finset.Icc (lo 2) (hi 2)).filter Nat.Prime, apWeightC a q (p₁ * p₂ * p₃) := fun q => by
        let e3 : (ℕ × ℕ) × ℕ ≃ (Fin 3 → ℕ) :=
          { toFun := fun s => ![s.1.1, s.1.2, s.2], invFun := fun t => ((t 0, t 1), t 2),
            left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl, right_inv := fun t => by ext i; fin_cases i <;> rfl }
        symm
        simp_rw [Finset.sum_filter]
        rw [show (∑ p₁ ∈ Finset.Icc (lo 0) (hi 0), if p₁.Prime then ∑ p₂ ∈ Finset.Icc (lo 1) (hi 1), if p₂.Prime then
              ∑ p₃ ∈ Finset.Icc (lo 2) (hi 2), if p₃.Prime then apWeightC a q (p₁ * p₂ * p₃) else 0 else 0 else 0) =
            ∑ s ∈ (Finset.Icc (lo 0) (hi 0) ×ˢ Finset.Icc (lo 1) (hi 1)) ×ˢ Finset.Icc (lo 2) (hi 2),
              if s.1.1.Prime ∧ s.1.2.Prime ∧ s.2.Prime then apWeightC a q (s.1.1 * s.1.2 * s.2) else 0 by
          symm; rw [Finset.sum_product, Finset.sum_product]; symm
          refine Finset.sum_congr rfl fun p₁ _ => ?_
          by_cases h1 : p₁.Prime
          · simp only [h1, true_and, ↓reduceIte]; refine Finset.sum_congr rfl fun p₂ _ => ?_
            by_cases h2 : p₂.Prime
            · simp only [h2, true_and, ↓reduceIte]
            · simp only [h2, false_and, ↓reduceIte, Finset.sum_const_zero]
          · simp only [h1, false_and, ↓reduceIte, Finset.sum_const_zero]]
        refine Finset.sum_nbij e3.toFun ?_ (fun _ _ _ _ h => e3.injective h) ?_ ?_
        · intro s hs; obtain ⟨h12, h3⟩ := Finset.mem_product.mp hs; obtain ⟨h1, h2⟩ := Finset.mem_product.mp h12
          exact Fintype.mem_piFinset.mpr fun i => by rw [hIocEq i]; fin_cases i <;> assumption
        · intro t ht
          exact ⟨e3.symm t, Finset.mem_product.mpr ⟨Finset.mem_product.mpr
            ⟨by simpa [e3, hIocEq 0] using Fintype.mem_piFinset.mp ht 0,
             by simpa [e3, hIocEq 1] using Fintype.mem_piFinset.mp ht 1⟩,
            by simpa [e3, hIocEq 2] using Fintype.mem_piFinset.mp ht 2⟩, e3.apply_symm_apply t⟩
        · intro s _
          have hAll : (∀ i : Fin 3, (![s.1.1, s.1.2, s.2] i).Prime) ↔ s.1.1.Prime ∧ s.1.2.Prime ∧ s.2.Prime :=
            ⟨fun h => ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i => by fin_cases i <;> assumption⟩
          dsimp only [e3, α_pr]
          simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          by_cases hp : s.1.1.Prime ∧ s.1.2.Prime ∧ s.2.Prime <;> simp [hp, hAll]
      simp_rw [hSubEq]
      rw [Fin.prod_univ_three] at hProdLo hProdHi
      have hBrem := hRem x Q₁ Q₂ (P 0) (P 1) (P 2) (lo 0) (hi 0) (lo 1) (hi 1) (lo 2) (hi 2)
        hxRem hReg hQlo (hPbds 0).1 (hPbds 0).2 (hPbds 1).1 (hPbds 1).2 (hPbds 2).1 (hPbds 2).2
        hProdLo hProdHi (Nat.lt_succ_of_le (Nat.le_add_right _ _)) (hHiLe 0)
        (Nat.lt_succ_of_le (Nat.le_add_right _ _)) (hHiLe 1) (Nat.lt_succ_of_le (Nat.le_add_right _ _)) (hHiLe 2)
      have hBrgh := hRgh x Q₁ Q₂ (P 0) (P 1) (P 2) (lo 0) (hi 0) (lo 1) (hi 1) (lo 2) (hi 2)
        hxRgh hReg hQlo (hPbds 0).1 (hPbds 0).2 (hPbds 1).1 (hPbds 1).2 (hPbds 2).1 (hPbds 2).2
        hProdLo hProdHi (Nat.lt_succ_of_le (Nat.le_add_right _ _)) (hHiLe 0)
        (Nat.lt_succ_of_le (Nat.le_add_right _ _)) (hHiLe 1) (Nat.lt_succ_of_le (Nat.le_add_right _ _)) (hHiLe 2)
      have hTri := Finset.sum_le_sum (s := (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs)) fun q₁ _ =>
        Finset.sum_le_sum (s := (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs)) fun q₂ _ =>
          norm_le_norm_sub_add
            (∑ p₁ ∈ (Finset.Icc (lo 0) (hi 0)).filter Nat.Prime, ∑ p₂ ∈ (Finset.Icc (lo 1) (hi 1)).filter Nat.Prime,
              ∑ p₃ ∈ (Finset.Icc (lo 2) (hi 2)).filter Nat.Prime, apWeightC a (q₁ * q₂) (p₁ * p₂ * p₃))
            (∑ m₁ ∈ (Finset.Icc (lo 0) (hi 0)).filter (IsRoughGt (z1Param x ε)),
              ∑ m₂ ∈ (Finset.Icc (lo 1) (hi 1)).filter (IsRoughGt (z1Param x ε)),
                ∑ m₃ ∈ (Finset.Icc (lo 2) (hi 2)).filter (IsRoughGt (z1Param x ε)), apWeightC a (q₁ * q₂) (m₁ * m₂ * m₃))
      simp only [Finset.sum_add_distrib] at hTri
      linarith only [hTri, hBrem, hBrgh,
        show C_rem * x / (Real.log x) ^ A_box + C_rgh * x / (Real.log x) ^ A_box = (C_rem + C_rgh) * x / (Real.log x) ^ A_box by ring]
    have hCardG : (((Fintype.piFinset fun _ : Fin 3 => Finset.range K).filter
          (fun j => ∀ n ∈ subBox P K j, ∀ c ∈ constraints, c.holds n)).card : ℝ) ≤ (Real.log x) ^ (3 * C_K) := by
      have hc : ((Fintype.piFinset fun _ : Fin 3 => Finset.range K).filter
          (fun j => ∀ n ∈ subBox P K j, ∀ c ∈ constraints, c.holds n)).card ≤ K ^ 3 :=
        (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp [Fintype.card_piFinset])
      calc _ ≤ (K : ℝ) ^ 3 := by exact_mod_cast hc
        _ ≤ ((Real.log x) ^ C_K) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg K) (Nat.floor_le (by positivity)) 3
        _ = (Real.log x) ^ (3 * C_K) := by rw [← pow_mul, mul_comm]
    have hSumGood :
        (∑ j ∈ (Fintype.piFinset fun _ : Fin 3 => Finset.range K).filter
            (fun j => ∀ n ∈ subBox P K j, ∀ c ∈ constraints, c.holds n),
          ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
            ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
              ‖∑ n ∈ subBox P K j, α_pr n * apWeightC a (q₁ * q₂) (∏ i : Fin 3, n i)‖) ≤
        (C_rem + C_rgh) * x / (Real.log x) ^ A := by
      calc _ ≤ ∑ _j ∈ (Fintype.piFinset fun _ : Fin 3 => Finset.range K).filter
              (fun j => ∀ n ∈ subBox P K j, ∀ c ∈ constraints, c.holds n),
              ((C_rem + C_rgh) * x / (Real.log x) ^ A_box) := Finset.sum_le_sum hEachJ
        _ = (((Fintype.piFinset fun _ : Fin 3 => Finset.range K).filter
              (fun j => ∀ n ∈ subBox P K j, ∀ c ∈ constraints, c.holds n)).card : ℝ) *
            ((C_rem + C_rgh) * x / (Real.log x) ^ A_box) := by simp
        _ ≤ (Real.log x) ^ (3 * C_K) * ((C_rem + C_rgh) * x / (Real.log x) ^ A_box) :=
          mul_le_mul_of_nonneg_right hCardG (by positivity)
        _ = (C_rem + C_rgh) * x / (Real.log x) ^ A := by
          dsimp [A_box]; rw [Real.rpow_add hlogPos, Real.rpow_natCast]
          field_simp [(Real.rpow_pos_of_pos hlogPos A).ne', (pow_pos hlogPos (3 * C_K)).ne']
    have hCbigLe : C_err * x / (Real.log x) ^ A + (C_rem + C_rgh) * x / (Real.log x) ^ A ≤
        max C_big C_small * x / (Real.log x) ^ A :=
      (by linarith only [show C_err * x / (Real.log x) ^ A + (C_rem + C_rgh) * x / (Real.log x) ^ A =
          C_big * x / (Real.log x) ^ A by dsimp [C_big]; ring] :
        C_err * x / (Real.log x) ^ A + (C_rem + C_rgh) * x / (Real.log x) ^ A ≤ C_big * x / (Real.log x) ^ A).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hxPos.le) (Real.rpow_nonneg hlogPos.le A))
    exact (add_le_add le_rfl hSumGood).trans hCbigLe
  ·
    have hQleX : Q₁ * Q₂ ≤ x :=
      (maynardModuliRegion_smallTypeII_bounds hx16 hReg).1.le.trans
        ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16])
          (show (11 : ℝ) / 21 - (200 / 21) * ε ≤ 1 by linarith only [hε])).trans_eq (Real.rpow_one x))
    have hSmall := threePrimes_prime_box_small_x_le (a := a) (A := A) (c₂ := c₂) (X₀ := X₀)
      (P := P) (constraints := constraints) hA (by linarith only [hc1, hc12]) hx16 (lt_of_not_ge hxBig) hReg.1 hReg.2.1 hQleX hP1 hProdHi
    have hCsmLe : 64 * c₂ * X₀ ^ 2 * (Real.log X₀) ^ A ≤ max C_big C_small := by
      have : C_small ≤ max C_big C_small := le_max_right _ _
      dsimp [C_small] at this; linarith only [this]
    exact hSmall.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCsmLe hxPos.le) (Real.rpow_nonneg hlogPos.le A))

end
end MaynardReduction.ThreePrimes
