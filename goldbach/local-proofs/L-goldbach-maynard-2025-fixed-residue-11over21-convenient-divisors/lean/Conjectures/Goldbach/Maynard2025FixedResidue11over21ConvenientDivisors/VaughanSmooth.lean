import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.BoxSeparation
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleSmooth

/-
Goldbach 10ed3398bc0117481174ea2782e043bb1e15d31a by Meredith2328,
TypeIIPrep and TypeIIPart1.lean, Apache-2.0. Vaughan lower shell. Only the two finite cut decompositions and
short logarithmic shell are adapted. The closed private rough-endpoint
pricing theorem is applied directly; there is no smooth engine input.
-/
namespace MaynardReduction.TypeBox
open Finset Filter TripleDispersion TripleBDH TripleBoxes RoughWindows TypePrep
open scoped BigOperators Classical
noncomputable section

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem vaughan_two_var_separated_le
    (B₀ : ℕ) (a : ℤ) (A c₂ : ℝ) (hA : 0 < A) (hc2 : 0 < c₂) :
    let C_K : ℕ := ⌈2 * A + (2 : ℝ) ^ (4 * B₀ + 6) + 300⌉₊
    ∃ C_err : ℝ, 0 < C_err ∧ ∃ x₀ : ℝ, 16 ≤ x₀ ∧
      ∀ (x Q₁ Q₂ U_sc L_sc M_sc C_box : ℝ) (L' U' : ℕ) (f_U f_L β : ℕ → ℂ),
        x₀ ≤ x → 1 ≤ Q₁ → 1 ≤ Q₂ → Q₁ * Q₂ ≤ x ^ ((3 : ℝ) / 4) →
        1 ≤ U_sc → x ^ ((1 : ℝ) / 10) ≤ L_sc → 1 ≤ M_sc →
        U_sc * L_sc * M_sc ≤ c₂ * x →
        1 ≤ L' → 0 ≤ C_box →
        (∀ u ∈ dyadicIoc U_sc, ∀ ℓ ∈ dyadicIoc L_sc, ∀ m ∈ dyadicIoc M_sc,
          ‖f_U u * f_L ℓ * β m‖ ≤ ((u * ℓ * m).divisors.card : ℝ) ^ B₀) →
        (∀ (U₁ U₂ L₁ L₂ M₁ M₂ : ℕ),
          ⌊U_sc⌋₊ < U₁ → U₂ ≤ ⌊2 * U_sc⌋₊ →
          ⌊L_sc⌋₊ < L₁ → L₂ ≤ ⌊2 * L_sc⌋₊ →
          ⌊M_sc⌋₊ < M₁ → M₂ ≤ ⌊2 * M_sc⌋₊ →
          ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
            ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
              ‖∑ u ∈ Finset.Icc U₁ U₂, ∑ ℓ ∈ Finset.Icc L₁ L₂, ∑ m ∈ Finset.Icc M₁ M₂,
                f_U u * f_L ℓ * β m * apWeightC a (q₁ * q₂) (u * ℓ * m)‖ ≤
            C_box * x / (Real.log x) ^ (A + (3 * C_K : ℝ))) →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ u ∈ dyadicIoc U_sc, ∑ ℓ ∈ dyadicIoc L_sc, ∑ m ∈ dyadicIoc M_sc,
              if u * ℓ ∈ Finset.Icc L' U' then f_U u * f_L ℓ * β m * apWeightC a (q₁ * q₂) (u * ℓ * m) else 0‖ ≤
          (C_err + C_box) * x / (Real.log x) ^ A := by
  intro C_K
  obtain ⟨C_err, hCerrPos, x₁, hx1_16, hSep⟩ := separation_monomial_apC (r := 3) B₀ 60 a A c₂ hA hc2
  have hEv : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ C_K ≤ x ^ ((1 : ℝ) / 10) := by
    have ho := (isLittleO_log_rpow_rpow_atTop (C_K : ℝ) (by norm_num : (0 : ℝ) < 1 / 10)).bound (by norm_num : (0 : ℝ) < 1)
    filter_upwards [ho, eventually_ge_atTop (16 : ℝ)] with x hx hx16
    have hlogPos : 0 < Real.log x := Real.log_pos (by linarith)
    simpa only [Real.norm_eq_abs, Real.rpow_natCast, abs_of_nonneg (pow_nonneg hlogPos.le C_K),
      abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) _), one_mul] using hx
  obtain ⟨x₂, hx₂⟩ := eventually_atTop.mp hEv
  refine ⟨C_err, hCerrPos, max x₁ x₂, hx1_16.trans (le_max_left _ _), ?_⟩
  intro x Q₁ Q₂ U_sc L_sc M_sc C_box L' U' f_U f_L β hx hQ1 hQ2 hQ34 hU1 hL10 hM1 hProd hL'1 hCboxNn hBd hBox
  have hx1 : x₁ ≤ x := (le_max_left _ _).trans hx
  have hx16 : 16 ≤ x := hx1_16.trans hx1
  have hxPos : 0 < x := by linarith
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith)
  have hL1 : 1 ≤ L_sc := (Real.one_le_rpow (by linarith) (by norm_num)).trans hL10
  let N : Fin 3 → ℝ := ![U_sc, L_sc, M_sc]
  let cUp : MonomialConstraint 3 := ⟨![1, 1, 0], (U' : ℝ), false, 1, by norm_num⟩
  let cLo : MonomialConstraint 3 := ⟨![-1, -1, 0], ((L' : ℝ))⁻¹, false, 1, by norm_num⟩
  let constraints : List (MonomialConstraint 3) := [cUp, cLo]
  let α : (Fin 3 → ℕ) → ℂ := fun n => f_U (n 0) * f_L (n 1) * β (n 2)
  have hN1 : ∀ i : Fin 3, 1 ≤ N i := fun i => by fin_cases i <;> assumption
  have hNprod : (∏ i : Fin 3, N i) ≤ c₂ * x := by
    simpa [N, Fin.prod_univ_three] using hProd
  have hWsum : (constraints.map MonomialConstraint.sepWidth).sum ≤ 60 := by
    have h1 : cUp.sepWidth ≤ 30 := by
      dsimp [MonomialConstraint.sepWidth, cUp]
      simp [Fin.sum_univ_three]
      norm_num
    have h2 : cLo.sepWidth ≤ 30 := by
      dsimp [MonomialConstraint.sepWidth, cLo]
      simp [Fin.sum_univ_three]
      norm_num
    dsimp [constraints]; simp; omega
  have hPivot : ∀ c ∈ constraints, (⌊(Real.log x) ^ C_K⌋₊ : ℝ) ≤ N c.pivot := by
    intro c hc
    have hKle : (⌊(Real.log x) ^ C_K⌋₊ : ℝ) ≤ L_sc :=
      (Nat.floor_le (by positivity)).trans ((hx₂ x ((le_max_right _ _).trans hx)).trans hL10)
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact hKle
    · rcases List.mem_singleton.mp hc' with rfl; exact hKle
  have hαBd : ∀ n ∈ dyadicBox N, ‖α n‖ ≤ ((∏ i : Fin 3, n i).divisors.card : ℝ) ^ B₀ := fun n hn => by
    have h0 : n 0 ∈ dyadicIoc U_sc := Fintype.mem_piFinset.mp hn 0
    have h1 : n 1 ∈ dyadicIoc L_sc := Fintype.mem_piFinset.mp hn 1
    have h2 : n 2 ∈ dyadicIoc M_sc := Fintype.mem_piFinset.mp hn 2
    simpa [α, Fin.prod_univ_three] using hBd (n 0) h0 (n 1) h1 (n 2) h2

  have hHoldsIff : ∀ n ∈ dyadicBox N, (∀ c ∈ constraints, c.holds n) ↔ n 0 * n 1 ∈ Finset.Icc L' U' := by
    intro n hn
    have hn0pos : (0 : ℝ) < (n 0 : ℝ) := by
      have := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hn 0)).1; exact_mod_cast (show 0 < n 0 by omega)
    have hn1pos : (0 : ℝ) < (n 1 : ℝ) := by
      have := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hn 1)).1; exact_mod_cast (show 0 < n 1 by omega)
    have hUp : cUp.holds n ↔ n 0 * n 1 ≤ U' := by
      dsimp [MonomialConstraint.holds, cUp]
      simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Real.rpow_one, Real.rpow_zero, mul_one]
      exact_mod_cast Iff.rfl
    have hLo : cLo.holds n ↔ L' ≤ n 0 * n 1 := by
      dsimp [MonomialConstraint.holds, cLo]
      simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Real.rpow_neg_one, Real.rpow_zero, mul_one, ← mul_inv]
      rw [inv_le_inv₀ (mul_pos hn0pos hn1pos) (by exact_mod_cast hL'1)]
      exact_mod_cast Iff.rfl
    simp only [constraints, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Finset.mem_Icc, hUp, hLo]
    exact and_comm
  have hSumBox : ∀ q : ℕ,
      (∑ u ∈ dyadicIoc U_sc, ∑ ℓ ∈ dyadicIoc L_sc, ∑ m ∈ dyadicIoc M_sc,
        if u * ℓ ∈ Finset.Icc L' U' then f_U u * f_L ℓ * β m * apWeightC a q (u * ℓ * m) else 0) =
      ∑ n ∈ (dyadicBox N).filter (fun n => ∀ c ∈ constraints, c.holds n),
        α n * apWeightC a q (∏ i : Fin 3, n i) := fun q => by
    rw [Finset.sum_filter]
    let e : (ℕ × ℕ) × ℕ ≃ (Fin 3 → ℕ) :=
      { toFun := fun t => ![t.1.1, t.1.2, t.2]
        invFun := fun n => ((n 0, n 1), n 2)
        left_inv := fun ⟨⟨u, ℓ⟩, m⟩ => rfl
        right_inv := fun n => by ext i; fin_cases i <;> rfl }
    have hEqProd : (∑ u ∈ dyadicIoc U_sc, ∑ ℓ ∈ dyadicIoc L_sc, ∑ m ∈ dyadicIoc M_sc,
        if u * ℓ ∈ Finset.Icc L' U' then f_U u * f_L ℓ * β m * apWeightC a q (u * ℓ * m) else 0) =
        ∑ t ∈ (dyadicIoc U_sc ×ˢ dyadicIoc L_sc) ×ˢ dyadicIoc M_sc,
          if t.1.1 * t.1.2 ∈ Finset.Icc L' U' then f_U t.1.1 * f_L t.1.2 * β t.2 * apWeightC a q (t.1.1 * t.1.2 * t.2) else 0 := by
      rw [Finset.sum_product, Finset.sum_product]
    rw [hEqProd]
    refine Finset.sum_nbij e.toFun ?_ (fun _ _ _ _ h => e.injective h) ?_ ?_
    · intro t ht
      obtain ⟨h12, hm⟩ := Finset.mem_product.mp ht
      obtain ⟨hu, hℓ⟩ := Finset.mem_product.mp h12
      exact Fintype.mem_piFinset.mpr fun i => by fin_cases i <;> assumption
    · intro n hn
      refine ⟨e.symm n, Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Fintype.mem_piFinset.mp hn 0, Fintype.mem_piFinset.mp hn 1⟩, Fintype.mem_piFinset.mp hn 2⟩, e.apply_symm_apply n⟩
    · intro t ht
      have hmem : e.toFun t ∈ dyadicBox N := by
        obtain ⟨h12, hm⟩ := Finset.mem_product.mp ht
        obtain ⟨hu, hℓ⟩ := Finset.mem_product.mp h12
        exact Fintype.mem_piFinset.mpr fun i => by fin_cases i <;> assumption
      have hiff := hHoldsIff (e.toFun t) hmem
      simp only [e, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.prod_univ_three, α] at hiff ⊢
      simp only [hiff]
  have hSepRes := hSep x Q₁ Q₂ N constraints α hx1 hQ1 hQ2 hQ34 hN1 hNprod hWsum hPivot hαBd
  simp_rw [hSumBox]
  refine hSepRes.trans ?_
  let K : ℕ := ⌊(Real.log x) ^ C_K⌋₊
  have hK1 : 1 ≤ K := Nat.le_floor (one_le_pow₀ (by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]))
  have hEachJ : ∀ j ∈ (Fintype.piFinset fun _ : Fin 3 => Finset.range K).filter
        (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n),
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ n ∈ subBox N K j, α n * apWeightC a (q₁ * q₂) (∏ i : Fin 3, n i)‖) ≤
      C_box * x / (Real.log x) ^ (A + (3 * C_K : ℝ)) := by
    intro j hj
    have hjG := (Finset.mem_filter.mp hj).1
    have hj0 : j 0 < K := Finset.mem_range.mp (Fintype.mem_piFinset.mp hjG 0)
    have hj1 : j 1 < K := Finset.mem_range.mp (Fintype.mem_piFinset.mp hjG 1)
    have hj2 : j 2 < K := Finset.mem_range.mp (Fintype.mem_piFinset.mp hjG 2)
    let lo : Fin 3 → ℕ := fun i => ⌊N i⌋₊ + j i * (⌊2 * N i⌋₊ - ⌊N i⌋₊) / K + 1
    let hi : Fin 3 → ℕ := fun i => ⌊N i⌋₊ + (j i + 1) * (⌊2 * N i⌋₊ - ⌊N i⌋₊) / K
    have hIocEq : ∀ i : Fin 3, subIoc ⌊N i⌋₊ ⌊2 * N i⌋₊ K (j i) = Finset.Icc (lo i) (hi i) := fun i => by
      ext u; simp only [subIoc, lo, hi, Finset.mem_Ioc, Finset.mem_Icc]; omega
    have hHiLe : ∀ i : Fin 3, hi i ≤ ⌊2 * N i⌋₊ := fun i => by
      have hji : j i < K := Finset.mem_range.mp (Fintype.mem_piFinset.mp hjG i)
      have h1 : (j i + 1) * (⌊2 * N i⌋₊ - ⌊N i⌋₊) / K ≤ ⌊2 * N i⌋₊ - ⌊N i⌋₊ :=
        (Nat.div_le_div_right (Nat.mul_le_mul_right _ hji)).trans_eq (Nat.mul_div_cancel_left _ (by omega))
      have h2 : ⌊N i⌋₊ ≤ ⌊2 * N i⌋₊ := Nat.floor_mono (by linarith [hN1 i])
      dsimp [hi]; omega
    have hSubEq : ∀ q : ℕ,
        (∑ n ∈ subBox N K j, α n * apWeightC a q (∏ i : Fin 3, n i)) =
        ∑ u ∈ Finset.Icc (lo 0) (hi 0), ∑ ℓ ∈ Finset.Icc (lo 1) (hi 1), ∑ m ∈ Finset.Icc (lo 2) (hi 2),
          f_U u * f_L ℓ * β m * apWeightC a q (u * ℓ * m) := fun q => by
      let e : (ℕ × ℕ) × ℕ ≃ (Fin 3 → ℕ) :=
        { toFun := fun t => ![t.1.1, t.1.2, t.2]
          invFun := fun n => ((n 0, n 1), n 2)
          left_inv := fun ⟨⟨u, ℓ⟩, m⟩ => rfl
          right_inv := fun n => by ext i; fin_cases i <;> rfl }
      have hEqProd :
          (∑ u ∈ Finset.Icc (lo 0) (hi 0), ∑ ℓ ∈ Finset.Icc (lo 1) (hi 1), ∑ m ∈ Finset.Icc (lo 2) (hi 2),
            f_U u * f_L ℓ * β m * apWeightC a q (u * ℓ * m)) =
          ∑ t ∈ (Finset.Icc (lo 0) (hi 0) ×ˢ Finset.Icc (lo 1) (hi 1)) ×ˢ Finset.Icc (lo 2) (hi 2),
            f_U t.1.1 * f_L t.1.2 * β t.2 * apWeightC a q (t.1.1 * t.1.2 * t.2) := by
        rw [Finset.sum_product, Finset.sum_product]
      symm
      rw [hEqProd]
      refine Finset.sum_nbij e.toFun ?_ (fun _ _ _ _ h => e.injective h) ?_ ?_
      · intro t ht
        obtain ⟨h12, hm⟩ := Finset.mem_product.mp ht
        obtain ⟨hu, hℓ⟩ := Finset.mem_product.mp h12
        exact Fintype.mem_piFinset.mpr fun i => by rw [hIocEq i]; fin_cases i <;> assumption
      · intro n hn
        refine ⟨e.symm n, Finset.mem_product.mpr ⟨Finset.mem_product.mpr ?_, ?_⟩, e.apply_symm_apply n⟩
        · exact ⟨by simpa [e, hIocEq 0] using Fintype.mem_piFinset.mp hn 0,
                 by simpa [e, hIocEq 1] using Fintype.mem_piFinset.mp hn 1⟩
        · simpa [e, hIocEq 2] using Fintype.mem_piFinset.mp hn 2
      · intro t _
        simp [e, α, Fin.prod_univ_three]
    simp_rw [hSubEq]
    exact hBox (lo 0) (hi 0) (lo 1) (hi 1) (lo 2) (hi 2)
      (Nat.lt_succ_of_le (Nat.le_add_right _ _)) (hHiLe 0)
      (Nat.lt_succ_of_le (Nat.le_add_right _ _)) (hHiLe 1)
      (Nat.lt_succ_of_le (Nat.le_add_right _ _)) (hHiLe 2)
  have hCardG : (((Fintype.piFinset fun _ : Fin 3 => Finset.range K).filter
        (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n)).card : ℝ) ≤ (Real.log x) ^ (3 * C_K) := by
    have hc : ((Fintype.piFinset fun _ : Fin 3 => Finset.range K).filter
        (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n)).card ≤ K ^ 3 :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp [Fintype.card_piFinset])
    calc
      _ ≤ (K : ℝ) ^ 3 := by exact_mod_cast hc
      _ ≤ ((Real.log x) ^ C_K) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg K) (Nat.floor_le (by positivity)) 3
      _ = (Real.log x) ^ (3 * C_K) := by rw [← pow_mul, mul_comm]
  have hSumGood :
      (∑ j ∈ (Fintype.piFinset fun _ : Fin 3 => Finset.range K).filter
          (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n),
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ n ∈ subBox N K j, α n * apWeightC a (q₁ * q₂) (∏ i : Fin 3, n i)‖) ≤
      C_box * x / (Real.log x) ^ A := by
    calc
      _ ≤ ∑ _j ∈ (Fintype.piFinset fun _ : Fin 3 => Finset.range K).filter
            (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n),
            (C_box * x / (Real.log x) ^ (A + (3 * C_K : ℝ))) := Finset.sum_le_sum hEachJ
      _ = (((Fintype.piFinset fun _ : Fin 3 => Finset.range K).filter
            (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n)).card : ℝ) *
          (C_box * x / (Real.log x) ^ (A + (3 * C_K : ℝ))) := by simp
      _ ≤ (Real.log x) ^ (3 * C_K) * (C_box * x / (Real.log x) ^ (A + (3 * C_K : ℝ))) :=
        mul_le_mul_of_nonneg_right hCardG (by positivity)
      _ = C_box * x / (Real.log x) ^ A := by
        rw [Real.rpow_add hlogPos, show (3 : ℝ) * (C_K : ℝ) = ((3 * C_K : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast]
        field_simp [(Real.rpow_pos_of_pos hlogPos A).ne', (pow_pos hlogPos (3 * C_K)).ne']
  linarith only [hSumGood, show
    C_err * x / (Real.log x) ^ A + C_box * x / (Real.log x) ^ A =
    (C_err + C_box) * x / (Real.log x) ^ A by ring]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem vaughan_three_var_separated_le
    (B₀ : ℕ) (a : ℤ) (A c₂ : ℝ) (hA : 0 < A) (hc2 : 0 < c₂) :
    let C_K : ℕ := ⌈2 * A + (2 : ℝ) ^ (4 * B₀ + 8) + 300⌉₊
    ∃ C_err : ℝ, 0 < C_err ∧ ∃ x₀ : ℝ, 16 ≤ x₀ ∧
      ∀ (x Q₁ Q₂ D_sc K_sc L_sc M_sc C_box : ℝ) (L' U' : ℕ) (f_D f_K f_L β : ℕ → ℂ),
        x₀ ≤ x → 1 ≤ Q₁ → 1 ≤ Q₂ → Q₁ * Q₂ ≤ x ^ ((3 : ℝ) / 4) →
        1 ≤ D_sc → x ^ ((1 : ℝ) / 10) ≤ K_sc → 1 ≤ L_sc → 1 ≤ M_sc →
        D_sc * K_sc * L_sc * M_sc ≤ c₂ * x →
        1 ≤ L' → 0 ≤ C_box →
        (∀ d ∈ dyadicIoc D_sc, ∀ k ∈ dyadicIoc K_sc, ∀ ℓ ∈ dyadicIoc L_sc, ∀ m ∈ dyadicIoc M_sc,
          ‖f_D d * f_K k * f_L ℓ * β m‖ ≤ ((d * k * ℓ * m).divisors.card : ℝ) ^ B₀) →
        (∀ (D₁ D₂ K₁ K₂ L₁ L₂ M₁ M₂ : ℕ),
          ⌊D_sc⌋₊ < D₁ → D₂ ≤ ⌊2 * D_sc⌋₊ →
          ⌊K_sc⌋₊ < K₁ → K₂ ≤ ⌊2 * K_sc⌋₊ →
          ⌊L_sc⌋₊ < L₁ → L₂ ≤ ⌊2 * L_sc⌋₊ →
          ⌊M_sc⌋₊ < M₁ → M₂ ≤ ⌊2 * M_sc⌋₊ →
          ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
            ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
              ‖∑ d ∈ Finset.Icc D₁ D₂, ∑ k ∈ Finset.Icc K₁ K₂, ∑ ℓ ∈ Finset.Icc L₁ L₂, ∑ m ∈ Finset.Icc M₁ M₂,
                f_D d * f_K k * f_L ℓ * β m * apWeightC a (q₁ * q₂) (d * k * ℓ * m)‖ ≤
            C_box * x / (Real.log x) ^ (A + (4 * C_K : ℝ))) →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ d ∈ dyadicIoc D_sc, ∑ k ∈ dyadicIoc K_sc, ∑ ℓ ∈ dyadicIoc L_sc, ∑ m ∈ dyadicIoc M_sc,
              if d * k * ℓ ∈ Finset.Icc L' U' then f_D d * f_K k * f_L ℓ * β m * apWeightC a (q₁ * q₂) (d * k * ℓ * m) else 0‖ ≤
          (C_err + C_box) * x / (Real.log x) ^ A := by
  intro C_K
  obtain ⟨C_err, hCerrPos, x₁, hx1_16, hSep⟩ := separation_monomial_apC (r := 4) B₀ 84 a A c₂ hA hc2
  have hEv : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ C_K ≤ x ^ ((1 : ℝ) / 10) := by
    have ho := (isLittleO_log_rpow_rpow_atTop (C_K : ℝ) (by norm_num : (0 : ℝ) < 1 / 10)).bound (by norm_num : (0 : ℝ) < 1)
    filter_upwards [ho, eventually_ge_atTop (16 : ℝ)] with x hx hx16
    have hlogPos : 0 < Real.log x := Real.log_pos (by linarith)
    simpa only [Real.norm_eq_abs, Real.rpow_natCast, abs_of_nonneg (pow_nonneg hlogPos.le C_K),
      abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) _), one_mul] using hx
  obtain ⟨x₂, hx₂⟩ := eventually_atTop.mp hEv
  refine ⟨C_err, hCerrPos, max x₁ x₂, hx1_16.trans (le_max_left _ _), ?_⟩
  intro x Q₁ Q₂ D_sc K_sc L_sc M_sc C_box L' U' f_D f_K f_L β hx hQ1 hQ2 hQ34 hD1 hK10 hL1 hM1 hProd hL'1 hCboxNn hBd hBox
  have hx1 : x₁ ≤ x := (le_max_left _ _).trans hx
  have hx16 : 16 ≤ x := hx1_16.trans hx1
  have hxPos : 0 < x := by linarith
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith)
  have hK1 : 1 ≤ K_sc := (Real.one_le_rpow (by linarith) (by norm_num)).trans hK10
  let N : Fin 4 → ℝ := ![D_sc, K_sc, L_sc, M_sc]
  let cUp : MonomialConstraint 4 := ⟨![1, 1, 1, 0], (U' : ℝ), false, 1, by norm_num⟩
  let cLo : MonomialConstraint 4 := ⟨![-1, -1, -1, 0], ((L' : ℝ))⁻¹, false, 1, by norm_num⟩
  let constraints : List (MonomialConstraint 4) := [cUp, cLo]
  let α : (Fin 4 → ℕ) → ℂ := fun n => f_D (n 0) * f_K (n 1) * f_L (n 2) * β (n 3)
  have hN1 : ∀ i : Fin 4, 1 ≤ N i := fun i => by fin_cases i <;> assumption
  have hNprod : (∏ i : Fin 4, N i) ≤ c₂ * x := by
    simpa [N, Fin.prod_univ_four] using hProd
  have hWsum : (constraints.map MonomialConstraint.sepWidth).sum ≤ 84 := by
    have h1 : cUp.sepWidth ≤ 42 := by
      dsimp [MonomialConstraint.sepWidth, cUp]; simp [Fin.sum_univ_four]; norm_num
    have h2 : cLo.sepWidth ≤ 42 := by
      dsimp [MonomialConstraint.sepWidth, cLo]; simp [Fin.sum_univ_four]; norm_num
    dsimp [constraints]; simp; omega
  have hPivot : ∀ c ∈ constraints, (⌊(Real.log x) ^ C_K⌋₊ : ℝ) ≤ N c.pivot := by
    intro c hc
    have hKle : (⌊(Real.log x) ^ C_K⌋₊ : ℝ) ≤ K_sc :=
      (Nat.floor_le (by positivity)).trans ((hx₂ x ((le_max_right _ _).trans hx)).trans hK10)
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact hKle
    · rcases List.mem_singleton.mp hc' with rfl; exact hKle
  have hαBd : ∀ n ∈ dyadicBox N, ‖α n‖ ≤ ((∏ i : Fin 4, n i).divisors.card : ℝ) ^ B₀ := fun n hn => by
    simpa [α, Fin.prod_univ_four] using hBd (n 0) (Fintype.mem_piFinset.mp hn 0)
      (n 1) (Fintype.mem_piFinset.mp hn 1) (n 2) (Fintype.mem_piFinset.mp hn 2) (n 3) (Fintype.mem_piFinset.mp hn 3)
  have hHoldsIff : ∀ n ∈ dyadicBox N, (∀ c ∈ constraints, c.holds n) ↔ n 0 * n 1 * n 2 ∈ Finset.Icc L' U' := by
    intro n hn
    have h0pos : (0 : ℝ) < (n 0 : ℝ) := by have := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hn 0)).1; exact_mod_cast (show 0 < n 0 by omega)
    have h1pos : (0 : ℝ) < (n 1 : ℝ) := by have := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hn 1)).1; exact_mod_cast (show 0 < n 1 by omega)
    have h2pos : (0 : ℝ) < (n 2 : ℝ) := by have := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hn 2)).1; exact_mod_cast (show 0 < n 2 by omega)
    have hUp : cUp.holds n ↔ n 0 * n 1 * n 2 ≤ U' := by
      dsimp [MonomialConstraint.holds, cUp]
      simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Real.rpow_one, Real.rpow_zero, mul_one]
      exact_mod_cast Iff.rfl
    have hLo : cLo.holds n ↔ L' ≤ n 0 * n 1 * n 2 := by
      dsimp [MonomialConstraint.holds, cLo]
      simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Real.rpow_neg_one, Real.rpow_zero, mul_one, ← mul_inv]
      rw [inv_le_inv₀ (mul_pos (mul_pos h0pos h1pos) h2pos) (by exact_mod_cast hL'1)]
      exact_mod_cast Iff.rfl
    simp only [constraints, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Finset.mem_Icc, hUp, hLo]
    exact and_comm
  have hSumBox : ∀ q : ℕ,
      (∑ d ∈ dyadicIoc D_sc, ∑ k ∈ dyadicIoc K_sc, ∑ ℓ ∈ dyadicIoc L_sc, ∑ m ∈ dyadicIoc M_sc,
        if d * k * ℓ ∈ Finset.Icc L' U' then f_D d * f_K k * f_L ℓ * β m * apWeightC a q (d * k * ℓ * m) else 0) =
      ∑ n ∈ (dyadicBox N).filter (fun n => ∀ c ∈ constraints, c.holds n),
        α n * apWeightC a q (∏ i : Fin 4, n i) := fun q => by
    rw [Finset.sum_filter]
    let e : ((ℕ × ℕ) × ℕ) × ℕ ≃ (Fin 4 → ℕ) :=
      { toFun := fun t => ![t.1.1.1, t.1.1.2, t.1.2, t.2]
        invFun := fun n => (((n 0, n 1), n 2), n 3)
        left_inv := fun ⟨⟨⟨d, k⟩, ℓ⟩, m⟩ => rfl
        right_inv := fun n => by ext i; fin_cases i <;> rfl }
    have hEqProd : (∑ d ∈ dyadicIoc D_sc, ∑ k ∈ dyadicIoc K_sc, ∑ ℓ ∈ dyadicIoc L_sc, ∑ m ∈ dyadicIoc M_sc,
        if d * k * ℓ ∈ Finset.Icc L' U' then f_D d * f_K k * f_L ℓ * β m * apWeightC a q (d * k * ℓ * m) else 0) =
        ∑ t ∈ ((dyadicIoc D_sc ×ˢ dyadicIoc K_sc) ×ˢ dyadicIoc L_sc) ×ˢ dyadicIoc M_sc,
          if t.1.1.1 * t.1.1.2 * t.1.2 ∈ Finset.Icc L' U'
          then f_D t.1.1.1 * f_K t.1.1.2 * f_L t.1.2 * β t.2 * apWeightC a q (t.1.1.1 * t.1.1.2 * t.1.2 * t.2) else 0 := by
      rw [Finset.sum_product, Finset.sum_product, Finset.sum_product]
    rw [hEqProd]
    refine Finset.sum_nbij e.toFun ?_ (fun _ _ _ _ h => e.injective h) ?_ ?_
    · intro t ht
      obtain ⟨h123, hm⟩ := Finset.mem_product.mp ht
      obtain ⟨h12, hℓ⟩ := Finset.mem_product.mp h123
      obtain ⟨hd, hk⟩ := Finset.mem_product.mp h12
      exact Fintype.mem_piFinset.mpr fun i => by fin_cases i <;> assumption
    · intro n hn
      refine ⟨e.symm n, Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Fintype.mem_piFinset.mp hn 0, Fintype.mem_piFinset.mp hn 1⟩, Fintype.mem_piFinset.mp hn 2⟩,
        Fintype.mem_piFinset.mp hn 3⟩, e.apply_symm_apply n⟩
    · intro t ht
      have hmem : e.toFun t ∈ dyadicBox N := by
        obtain ⟨h123, hm⟩ := Finset.mem_product.mp ht
        obtain ⟨h12, hℓ⟩ := Finset.mem_product.mp h123
        obtain ⟨hd, hk⟩ := Finset.mem_product.mp h12
        exact Fintype.mem_piFinset.mpr fun i => by fin_cases i <;> assumption
      have hiff := hHoldsIff (e.toFun t) hmem
      simp only [e, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.prod_univ_four, α] at hiff ⊢
      simp only [hiff]
  have hSepRes := hSep x Q₁ Q₂ N constraints α hx1 hQ1 hQ2 hQ34 hN1 hNprod hWsum hPivot hαBd
  simp_rw [hSumBox]
  refine hSepRes.trans ?_
  let K : ℕ := ⌊(Real.log x) ^ C_K⌋₊
  have hK1' : 1 ≤ K := Nat.le_floor (one_le_pow₀ (by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]))
  have hEachJ : ∀ j ∈ (Fintype.piFinset fun _ : Fin 4 => Finset.range K).filter
        (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n),
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ n ∈ subBox N K j, α n * apWeightC a (q₁ * q₂) (∏ i : Fin 4, n i)‖) ≤
      C_box * x / (Real.log x) ^ (A + (4 * C_K : ℝ)) := by
    intro j hj
    have hjG := (Finset.mem_filter.mp hj).1
    let lo : Fin 4 → ℕ := fun i => ⌊N i⌋₊ + j i * (⌊2 * N i⌋₊ - ⌊N i⌋₊) / K + 1
    let hi : Fin 4 → ℕ := fun i => ⌊N i⌋₊ + (j i + 1) * (⌊2 * N i⌋₊ - ⌊N i⌋₊) / K
    have hIocEq : ∀ i : Fin 4, subIoc ⌊N i⌋₊ ⌊2 * N i⌋₊ K (j i) = Finset.Icc (lo i) (hi i) := fun i => by
      ext u; simp only [subIoc, lo, hi, Finset.mem_Ioc, Finset.mem_Icc]; omega
    have hHiLe : ∀ i : Fin 4, hi i ≤ ⌊2 * N i⌋₊ := fun i => by
      have hji : j i < K := Finset.mem_range.mp (Fintype.mem_piFinset.mp hjG i)
      have h1 : (j i + 1) * (⌊2 * N i⌋₊ - ⌊N i⌋₊) / K ≤ ⌊2 * N i⌋₊ - ⌊N i⌋₊ :=
        (Nat.div_le_div_right (Nat.mul_le_mul_right _ hji)).trans_eq (Nat.mul_div_cancel_left _ (by omega))
      have h2 : ⌊N i⌋₊ ≤ ⌊2 * N i⌋₊ := Nat.floor_mono (by linarith [hN1 i])
      dsimp [hi]; omega
    have hSubEq : ∀ q : ℕ,
        (∑ n ∈ subBox N K j, α n * apWeightC a q (∏ i : Fin 4, n i)) =
        ∑ d ∈ Finset.Icc (lo 0) (hi 0), ∑ k ∈ Finset.Icc (lo 1) (hi 1),
          ∑ ℓ ∈ Finset.Icc (lo 2) (hi 2), ∑ m ∈ Finset.Icc (lo 3) (hi 3),
            f_D d * f_K k * f_L ℓ * β m * apWeightC a q (d * k * ℓ * m) := fun q => by
      let e : ((ℕ × ℕ) × ℕ) × ℕ ≃ (Fin 4 → ℕ) :=
        { toFun := fun t => ![t.1.1.1, t.1.1.2, t.1.2, t.2]
          invFun := fun n => (((n 0, n 1), n 2), n 3)
          left_inv := fun ⟨⟨⟨d, k⟩, ℓ⟩, m⟩ => rfl
          right_inv := fun n => by ext i; fin_cases i <;> rfl }
      have hEqProd :
          (∑ d ∈ Finset.Icc (lo 0) (hi 0), ∑ k ∈ Finset.Icc (lo 1) (hi 1),
            ∑ ℓ ∈ Finset.Icc (lo 2) (hi 2), ∑ m ∈ Finset.Icc (lo 3) (hi 3),
              f_D d * f_K k * f_L ℓ * β m * apWeightC a q (d * k * ℓ * m)) =
          ∑ t ∈ ((Finset.Icc (lo 0) (hi 0) ×ˢ Finset.Icc (lo 1) (hi 1)) ×ˢ Finset.Icc (lo 2) (hi 2)) ×ˢ Finset.Icc (lo 3) (hi 3),
            f_D t.1.1.1 * f_K t.1.1.2 * f_L t.1.2 * β t.2 * apWeightC a q (t.1.1.1 * t.1.1.2 * t.1.2 * t.2) := by
        rw [Finset.sum_product, Finset.sum_product, Finset.sum_product]
      symm
      rw [hEqProd]
      refine Finset.sum_nbij e.toFun ?_ (fun _ _ _ _ h => e.injective h) ?_ ?_
      · intro t ht
        obtain ⟨h123, hm⟩ := Finset.mem_product.mp ht
        obtain ⟨h12, hℓ⟩ := Finset.mem_product.mp h123
        obtain ⟨hd, hk⟩ := Finset.mem_product.mp h12
        exact Fintype.mem_piFinset.mpr fun i => by rw [hIocEq i]; fin_cases i <;> assumption
      · intro n hn
        refine ⟨e.symm n, Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ?_, ?_⟩, ?_⟩, e.apply_symm_apply n⟩
        · exact ⟨by simpa [e, hIocEq 0] using Fintype.mem_piFinset.mp hn 0,
                 by simpa [e, hIocEq 1] using Fintype.mem_piFinset.mp hn 1⟩
        · simpa [e, hIocEq 2] using Fintype.mem_piFinset.mp hn 2
        · simpa [e, hIocEq 3] using Fintype.mem_piFinset.mp hn 3
      · intro t _; simp [e, α, Fin.prod_univ_four]
    simp_rw [hSubEq]
    exact hBox (lo 0) (hi 0) (lo 1) (hi 1) (lo 2) (hi 2) (lo 3) (hi 3)
      (Nat.lt_succ_of_le (Nat.le_add_right _ _)) (hHiLe 0)
      (Nat.lt_succ_of_le (Nat.le_add_right _ _)) (hHiLe 1)
      (Nat.lt_succ_of_le (Nat.le_add_right _ _)) (hHiLe 2)
      (Nat.lt_succ_of_le (Nat.le_add_right _ _)) (hHiLe 3)
  have hCardG : (((Fintype.piFinset fun _ : Fin 4 => Finset.range K).filter
        (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n)).card : ℝ) ≤ (Real.log x) ^ (4 * C_K) := by
    have hc : ((Fintype.piFinset fun _ : Fin 4 => Finset.range K).filter
        (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n)).card ≤ K ^ 4 :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp [Fintype.card_piFinset])
    calc
      _ ≤ (K : ℝ) ^ 4 := by exact_mod_cast hc
      _ ≤ ((Real.log x) ^ C_K) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg K) (Nat.floor_le (by positivity)) 4
      _ = (Real.log x) ^ (4 * C_K) := by rw [← pow_mul, mul_comm]
  have hSumGood :
      (∑ j ∈ (Fintype.piFinset fun _ : Fin 4 => Finset.range K).filter
          (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n),
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ n ∈ subBox N K j, α n * apWeightC a (q₁ * q₂) (∏ i : Fin 4, n i)‖) ≤
      C_box * x / (Real.log x) ^ A := by
    calc
      _ ≤ ∑ _j ∈ (Fintype.piFinset fun _ : Fin 4 => Finset.range K).filter
            (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n),
            (C_box * x / (Real.log x) ^ (A + (4 * C_K : ℝ))) := Finset.sum_le_sum hEachJ
      _ = (((Fintype.piFinset fun _ : Fin 4 => Finset.range K).filter
            (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n)).card : ℝ) *
          (C_box * x / (Real.log x) ^ (A + (4 * C_K : ℝ))) := by simp
      _ ≤ (Real.log x) ^ (4 * C_K) * (C_box * x / (Real.log x) ^ (A + (4 * C_K : ℝ))) :=
        mul_le_mul_of_nonneg_right hCardG (by positivity)
      _ = C_box * x / (Real.log x) ^ A := by
        rw [Real.rpow_add hlogPos, show (4 : ℝ) * (C_K : ℝ) = ((4 * C_K : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast]
        field_simp [(Real.rpow_pos_of_pos hlogPos A).ne', (pow_pos hlogPos (4 * C_K)).ne']
  linarith only [hSumGood, show
    C_err * x / (Real.log x) ^ A + C_box * x / (Real.log x) ^ A =
    (C_err + C_box) * x / (Real.log x) ^ A by ring]

set_option maxHeartbeats 400000 in
lemma typeII_prod_le_prod_nn {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a t)).trans (hfg a (Finset.mem_insert_self a t)))

lemma typeII_divisorBounded_mono {B₁ B₂ : ℝ} {f : ℕ → ℂ} (hB : B₁ ≤ B₂)
    (hf : DivisorBounded B₁ f) : DivisorBounded B₂ f := fun n hn => by
  have hd1 : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩⟩)
  exact (hf n hn).trans (Real.rpow_le_rpow_of_exponent_le hd1 hB)

lemma typeII_siegelWalfiszAt_mono {B₁ B₂ : ℝ} {C₁ C₂ : ℝ → ℝ} {N : ℝ} {f : ℕ → ℂ}
    (hB : B₁ ≤ B₂) (hC : ∀ A, 1 < A → 0 ≤ C₁ A ∧ C₁ A ≤ C₂ A) (hN : 1 ≤ N)
    (h : SiegelWalfiszSubintervalAt B₁ C₁ N f) :
    SiegelWalfiszAt B₂ C₂ N f := by
  have h1 := siegelWalfiszAt_of_subinterval (siegelWalfiszSubinterval_mono_B0 hB (fun A hA => (hC A hA).1) hN h)
  intro A hA d q hd hq b hcop
  exact (h1 A hA d q hd hq b hcop).trans
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hC A hA).2 (by linarith)) (by positivity))
      (Real.rpow_nonneg (Real.log_nonneg hN) A))

lemma typeII_restrictedConv_comm (I₁ I₂ : Finset ℕ) (f₁ f₂ : ℕ → ℂ) :
    restrictedConv I₁ I₂ f₁ f₂ = restrictedConv I₂ I₁ f₂ f₁ := by
  funext r; dsimp [restrictedConv]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  rw [Nat.mul_comm a b, mul_comm (f₁ a) (f₂ b)]

set_option maxHeartbeats 400000 in
private lemma sum_swap_2_2 {α β γ δ : Type*} (S₁ : Finset α) (S₂ : Finset β)
    (I : Finset γ) (J : Finset δ) (F : α → β → γ → δ → ℝ) :
    (∑ a ∈ S₁, ∑ b ∈ S₂, ∑ i ∈ I, ∑ j ∈ J, F a b i j) =
    ∑ i ∈ I, ∑ j ∈ J, ∑ a ∈ S₁, ∑ b ∈ S₂, F a b i j := by
  calc
    (∑ a ∈ S₁, ∑ b ∈ S₂, ∑ i ∈ I, ∑ j ∈ J, F a b i j)
        = ∑ a ∈ S₁, ∑ i ∈ I, ∑ b ∈ S₂, ∑ j ∈ J, F a b i j :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i ∈ I, ∑ a ∈ S₁, ∑ b ∈ S₂, ∑ j ∈ J, F a b i j := Finset.sum_comm
    _ = ∑ i ∈ I, ∑ a ∈ S₁, ∑ j ∈ J, ∑ b ∈ S₂, F a b i j :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i ∈ I, ∑ j ∈ J, ∑ a ∈ S₁, ∑ b ∈ S₂, F a b i j :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm

set_option maxHeartbeats 400000 in
lemma sum_swap_2_3 {α β γ δ ι : Type*} (S₁ : Finset α) (S₂ : Finset β)
    (I : Finset γ) (J : Finset δ) (T : Finset ι) (F : α → β → γ → δ → ι → ℝ) :
    (∑ a ∈ S₁, ∑ b ∈ S₂, ∑ i ∈ I, ∑ j ∈ J, ∑ t ∈ T, F a b i j t) =
    ∑ i ∈ I, ∑ j ∈ J, ∑ t ∈ T, ∑ a ∈ S₁, ∑ b ∈ S₂, F a b i j t := by
  calc
    (∑ a ∈ S₁, ∑ b ∈ S₂, ∑ i ∈ I, ∑ j ∈ J, ∑ t ∈ T, F a b i j t)
        = ∑ a ∈ S₁, ∑ i ∈ I, ∑ b ∈ S₂, ∑ j ∈ J, ∑ t ∈ T, F a b i j t :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i ∈ I, ∑ a ∈ S₁, ∑ b ∈ S₂, ∑ j ∈ J, ∑ t ∈ T, F a b i j t := Finset.sum_comm
    _ = ∑ i ∈ I, ∑ j ∈ J, ∑ t ∈ T, ∑ a ∈ S₁, ∑ b ∈ S₂, F a b i j t :=
          Finset.sum_congr rfl fun i _ => sum_swap_2_2 S₁ S₂ J T (fun a b j t => F a b i j t)

set_option maxHeartbeats 700000 in
private lemma sum_Icc_dvd_eq_sum_mul {L' U' A_lo A_hi : ℕ} (hL' : 1 ≤ L') (hAlo : 1 ≤ A_lo)
    (f g w : ℕ → ℂ) :
    (∑ n ∈ Finset.Icc L' U',
      (∑ d ∈ (Finset.Icc A_lo A_hi).filter (fun d => d ∣ n), f d * g (n / d)) * w n) =
    ∑ d ∈ Finset.Icc A_lo A_hi, ∑ ℓ ∈ Finset.Icc 1 U',
      if d * ℓ ∈ Finset.Icc L' U' then f d * g ℓ * w (d * ℓ) else 0 := by
  have h1 :
      (∑ n ∈ Finset.Icc L' U',
        (∑ d ∈ (Finset.Icc A_lo A_hi).filter (fun d => d ∣ n), f d * g (n / d)) * w n) =
      ∑ d ∈ Finset.Icc A_lo A_hi, ∑ n ∈ (Finset.Icc L' U').filter (fun n => d ∣ n), f d * g (n / d) * w n := by
    simp_rw [Finset.sum_mul, Finset.sum_filter]
    rw [Finset.sum_comm]
  rw [h1]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd1 : 1 ≤ d := hAlo.trans (Finset.mem_Icc.mp hd).1
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_nbij (fun ℓ => d * ℓ) ?_ ?_ ?_ ?_
  · intro ℓ hℓ
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hℓ).2, dvd_mul_right d ℓ⟩
  · intro ℓ₁ _ ℓ₂ _ heq
    exact Nat.eq_of_mul_eq_mul_left (by omega) heq
  · intro n hn
    obtain ⟨hnI, hdn⟩ := Finset.mem_filter.mp hn
    have hnd1 : 1 ≤ n / d := Nat.pos_of_ne_zero fun h0 => by
      have := Nat.mul_div_cancel' hdn; rw [h0, mul_zero] at this; have := (Finset.mem_Icc.mp hnI).1; omega
    have hndLe : n / d ≤ U' := (Nat.div_le_self n d).trans (Finset.mem_Icc.mp hnI).2
    refine ⟨n / d, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hnd1, hndLe⟩, ?_⟩, Nat.mul_div_cancel' hdn⟩
    rwa [Nat.mul_div_cancel' hdn]
  · intro ℓ _
    rw [Nat.mul_div_cancel_left ℓ (by omega)]

set_option maxHeartbeats 2100000 in
lemma sum_Icc_vaughan2_eq_sum_mul3 {L' U' U V : ℕ} (hL' : 1 ≤ L') (f g h w : ℕ → ℂ) :
    (∑ n ∈ Finset.Icc L' U',
      (∑ r ∈ (Finset.Icc 1 (U * V)).filter (fun r => r ∣ n),
        (∑ d ∈ (Finset.Icc 1 U).filter (fun d => d ∣ r ∧ r / d ≤ V), f d * g (r / d)) * h (n / r)) * w n) =
    ∑ d ∈ Finset.Icc 1 U, ∑ k ∈ Finset.Icc 1 V, ∑ ℓ ∈ Finset.Icc 1 U',
      if d * k * ℓ ∈ Finset.Icc L' U' then f d * g k * h ℓ * w (d * k * ℓ) else 0 := by
  have h1 := sum_Icc_dvd_eq_sum_mul (U' := U') (A_hi := U * V) hL' le_rfl
    (fun r => ∑ d ∈ (Finset.Icc 1 U).filter (fun d => d ∣ r ∧ r / d ≤ V), f d * g (r / d)) h w
  rw [h1]

  rw [Finset.sum_comm]
  have hInner : ∀ ℓ ∈ Finset.Icc 1 U',
      (∑ r ∈ Finset.Icc 1 (U * V),
        if r * ℓ ∈ Finset.Icc L' U'
        then (∑ d ∈ (Finset.Icc 1 U).filter (fun d => d ∣ r ∧ r / d ≤ V), f d * g (r / d)) * h ℓ * w (r * ℓ)
        else 0) =
      ∑ d ∈ Finset.Icc 1 U, ∑ k ∈ Finset.Icc 1 V,
        if d * k * ℓ ∈ Finset.Icc L' U' then f d * g k * h ℓ * w (d * k * ℓ) else 0 := by
    intro ℓ _
    have hSw :
        (∑ r ∈ Finset.Icc 1 (U * V),
          if r * ℓ ∈ Finset.Icc L' U'
          then (∑ d ∈ (Finset.Icc 1 U).filter (fun d => d ∣ r ∧ r / d ≤ V), f d * g (r / d)) * h ℓ * w (r * ℓ)
          else 0) =
        ∑ d ∈ Finset.Icc 1 U, ∑ r ∈ (Finset.Icc 1 (U * V)).filter (fun r => d ∣ r ∧ r / d ≤ V),
          if r * ℓ ∈ Finset.Icc L' U' then f d * g (r / d) * h ℓ * w (r * ℓ) else 0 := by
      have hDist : ∀ r ∈ Finset.Icc 1 (U * V),
          (if r * ℓ ∈ Finset.Icc L' U'
           then (∑ d ∈ (Finset.Icc 1 U).filter (fun d => d ∣ r ∧ r / d ≤ V), f d * g (r / d)) * h ℓ * w (r * ℓ)
           else 0) =
          ∑ d ∈ Finset.Icc 1 U,
            if d ∣ r ∧ r / d ≤ V then (if r * ℓ ∈ Finset.Icc L' U' then f d * g (r / d) * h ℓ * w (r * ℓ) else 0) else 0 := fun r _ => by
        rw [Finset.sum_filter]
        split_ifs with hmem
        · simp_rw [Finset.sum_mul, ite_mul, zero_mul]
        · refine (Finset.sum_eq_zero fun d _ => ?_).symm; split_ifs <;> rfl
      rw [Finset.sum_congr rfl hDist, Finset.sum_comm]
      exact Finset.sum_congr rfl fun d _ => (Finset.sum_filter _ _).symm
    rw [hSw]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hdU : d ≤ U := (Finset.mem_Icc.mp hd).2
    symm
    refine Finset.sum_nbij (fun k => d * k) ?_ ?_ ?_ ?_
    · intro k hk
      obtain ⟨hk1, hkV⟩ := Finset.mem_Icc.mp hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd1 hk1, Nat.mul_le_mul hdU hkV⟩,
        dvd_mul_right d k, by rwa [Nat.mul_div_cancel_left k (by omega)]⟩
    · intro k₁ _ k₂ _ heq; exact Nat.eq_of_mul_eq_mul_left (by omega) heq
    · intro r hr
      obtain ⟨hrI, hdr, hrdV⟩ := Finset.mem_filter.mp hr
      have hrd1 : 1 ≤ r / d := Nat.pos_of_ne_zero fun h0 => by
        have := Nat.mul_div_cancel' hdr; rw [h0, mul_zero] at this; have := (Finset.mem_Icc.mp hrI).1; omega
      exact ⟨r / d, Finset.mem_Icc.mpr ⟨hrd1, hrdV⟩, Nat.mul_div_cancel' hdr⟩
    · intro k _; rw [Nat.mul_div_cancel_left k (by omega)]
  rw [Finset.sum_congr rfl hInner]
  calc
    _ = ∑ d ∈ Finset.Icc 1 U, ∑ ℓ ∈ Finset.Icc 1 U', ∑ k ∈ Finset.Icc 1 V,
          if d * k * ℓ ∈ Finset.Icc L' U' then f d * g k * h ℓ * w (d * k * ℓ) else 0 := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

set_option maxHeartbeats 2100000 in
lemma sum_Icc_vaughan3_eq_sum_mul3 {L' U' U V : ℕ} (hL' : 1 ≤ L') (f g h w : ℕ → ℂ) :
    (∑ n ∈ Finset.Icc L' U',
      (∑ d ∈ (Finset.Icc (U + 1) n).filter (fun d => d ∣ n),
        ∑ k ∈ (Finset.Icc (V + 1) (n / d)).filter (fun k => k ∣ (n / d)),
          f d * g k * h ((n / d) / k)) * w n) =
    ∑ d ∈ Finset.Icc (U + 1) U', ∑ k ∈ Finset.Icc (V + 1) U', ∑ ℓ ∈ Finset.Icc 1 U',
      if d * k * ℓ ∈ Finset.Icc L' U' then f d * g k * h ℓ * w (d * k * ℓ) else 0 := by
  have hInnerEq : ∀ n ∈ Finset.Icc L' U',
      (∑ d ∈ (Finset.Icc (U + 1) n).filter (fun d => d ∣ n),
        ∑ k ∈ (Finset.Icc (V + 1) (n / d)).filter (fun k => k ∣ (n / d)),
          f d * g k * h ((n / d) / k)) =
      ∑ d ∈ (Finset.Icc (U + 1) U').filter (fun d => d ∣ n),
        f d * (∑ k ∈ (Finset.Icc (V + 1) U').filter (fun k => k ∣ (n / d)), g k * h ((n / d) / k)) := by
    intro n hn
    have hn1 : 1 ≤ n := hL'.trans (Finset.mem_Icc.mp hn).1
    have hnU' : n ≤ U' := (Finset.mem_Icc.mp hn).2
    have hEqD : (Finset.Icc (U + 1) n).filter (fun d => d ∣ n) = (Finset.Icc (U + 1) U').filter (fun d => d ∣ n) := by
      ext d; simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h2.trans hnU'⟩, h3⟩
      · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨⟨h1, Nat.le_of_dvd (by omega) h3⟩, h3⟩
    rw [hEqD]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdn := (Finset.mem_filter.mp hd).2
    have hnd1 : 1 ≤ n / d := Nat.pos_of_ne_zero fun h0 => by
      have := Nat.mul_div_cancel' hdn; rw [h0, mul_zero] at this; omega
    have hndU' : n / d ≤ U' := (Nat.div_le_self n d).trans hnU'
    have hEqK : (Finset.Icc (V + 1) (n / d)).filter (fun k => k ∣ (n / d)) =
        (Finset.Icc (V + 1) U').filter (fun k => k ∣ (n / d)) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h2.trans hndU'⟩, h3⟩
      · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨⟨h1, Nat.le_of_dvd (by omega) h3⟩, h3⟩
    rw [hEqK, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [Finset.sum_congr rfl fun n hn => by rw [hInnerEq n hn]]
  rw [sum_Icc_dvd_eq_sum_mul (U' := U') (A_lo := U + 1) (A_hi := U') hL' (by omega)
    f (fun m => ∑ k ∈ (Finset.Icc (V + 1) U').filter (fun k => k ∣ m), g k * h (m / k)) w]
  refine Finset.sum_congr rfl fun d _ => ?_
  have h1 := sum_Icc_dvd_eq_sum_mul (L' := 1) (U' := U') (A_lo := V + 1) (A_hi := U') le_rfl (Nat.succ_pos V) g h
    (fun m => if d * m ∈ Finset.Icc L' U' then f d * w (d * m) else 0)
  have hL : (∑ m ∈ Finset.Icc 1 U',
      if d * m ∈ Finset.Icc L' U'
      then f d * (∑ k ∈ (Finset.Icc (V + 1) U').filter (fun k => k ∣ m), g k * h (m / k)) * w (d * m) else 0) =
      ∑ m ∈ Finset.Icc 1 U',
        (∑ k ∈ (Finset.Icc (V + 1) U').filter (fun k => k ∣ m), g k * h (m / k)) *
          (if d * m ∈ Finset.Icc L' U' then f d * w (d * m) else 0) :=
    Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
  rw [hL, h1]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun ℓ _ => ?_
  by_cases hkl : k * ℓ ∈ Finset.Icc 1 U'
  · simp only [hkl, ↓reduceIte]
    rw [← Nat.mul_assoc]
    split_ifs <;> ring
  · simp only [hkl, ↓reduceIte]
    have hNot : ¬ d * k * ℓ ∈ Finset.Icc L' U' := by
      intro hmem
      have h1' : 1 ≤ k * ℓ := by
        have := (Finset.mem_Icc.mp hmem).1
        have hk0 : k ≠ 0 := by intro h0; rw [h0, mul_zero, zero_mul] at this; omega
        have hℓ0 : ℓ ≠ 0 := by intro h0; rw [h0, mul_zero] at this; omega
        exact Nat.pos_of_ne_zero (mul_ne_zero hk0 hℓ0)
      have h2' : k * ℓ ≤ U' := by
        have hd1 : 1 ≤ d := by
          have := (Finset.mem_Icc.mp hmem).1
          exact Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul, zero_mul] at this; omega
        have hle := (Finset.mem_Icc.mp hmem).2
        rw [Nat.mul_assoc] at hle
        exact (Nat.le_mul_of_pos_left (k * ℓ) (by omega)).trans hle
      exact hkl (Finset.mem_Icc.mpr ⟨h1', h2'⟩)
    simp only [hNot, ↓reduceIte]

set_option maxHeartbeats 400000 in
private lemma Ioc_subset_biUnion_dyadicIoc {B : ℝ} (hB : 1 ≤ B) (M : ℕ) :
    Finset.Ioc ⌊B⌋₊ M ⊆ (Finset.range (Nat.log 2 M + 1)).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * B)) := by
  rw [← Ioc_pow2_eq_biUnion_dyadicIoc (by linarith) (Nat.log 2 M + 1)]
  refine Finset.Ioc_subset_Ioc_right ?_
  by_cases hM0 : M = 0
  · simp [hM0]
  · apply Nat.le_floor
    have h1 : (M : ℝ) < (2 : ℝ) ^ (Nat.log 2 M + 1) := by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) M
    have h2 : (2 : ℝ) ^ (Nat.log 2 M + 1) ≤ (2 : ℝ) ^ (Nat.log 2 M + 1) * B := by
      have : (0 : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 M + 1) := by positivity
      nlinarith only [hB, this]
    linarith only [h1, h2]

set_option maxHeartbeats 400000 in
lemma nat_log2_add_one_le_three_log {x : ℝ} {M : ℕ} (hx16 : 16 ≤ x) (hM : (M : ℝ) ≤ 4 * x) :
    ((Nat.log 2 M + 1 : ℕ) : ℝ) ≤ 4 * Real.log x := by
  have hlogGe2 : 2 ≤ Real.log x := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  by_cases hM0 : M = 0
  · simp [hM0]; linarith
  · have h2pow : (2 : ℝ) ^ (Nat.log 2 M) ≤ (M : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hM0
    have h4x : (4 * x : ℝ) ≤ x ^ 2 := by nlinarith only [hx16]
    have hL := (Real.log_le_log (by positivity) (h2pow.trans (hM.trans h4x))).trans_eq (by rw [Real.log_pow])
    rw [Real.log_pow] at hL; push_cast at hL
    have hlog2 : (2 : ℝ) / 3 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h1 : (Nat.log 2 M : ℝ) ≤ 3 * Real.log x := by
      nlinarith only [hL, hlog2, Nat.cast_nonneg (α := ℝ) (Nat.log 2 M)]
    push_cast; linarith only [h1, hlogGe2]

set_option maxHeartbeats 400000 in
lemma sum_Ioc_eq_sum_dyadic_filter {B : ℝ} {M : ℕ} (hB : 1 ≤ B) (F : ℕ → ℂ) :
    (∑ n ∈ Finset.Ioc ⌊B⌋₊ M, F n) =
      ∑ j ∈ Finset.range (Nat.log 2 M + 1),
        ∑ n ∈ dyadicIoc ((2 : ℝ) ^ j * B), if n ≤ M then F n else 0 := by
  have hEq : Finset.Ioc ⌊B⌋₊ M =
      ((Finset.range (Nat.log 2 M + 1)).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * B))).filter (fun n => n ≤ M) := by
    ext n; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · intro hn
      have hmem := Ioc_subset_biUnion_dyadicIoc hB M hn
      exact ⟨Finset.mem_biUnion.mp hmem |>.imp fun j ⟨hj, hnj⟩ => ⟨Finset.mem_range.mp hj, hnj⟩, (Finset.mem_Ioc.mp hn).2⟩
    · rintro ⟨⟨j, _, hnj⟩, hnM⟩
      have hlo : ⌊B⌋₊ < n := by
        have h1 := (Finset.mem_Ioc.mp hnj).1
        have h2 : ⌊B⌋₊ ≤ ⌊(2 : ℝ) ^ j * B⌋₊ :=
          Nat.floor_mono (by have : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num); nlinarith only [this, hB])
        omega
      exact Finset.mem_Ioc.mpr ⟨hlo, hnM⟩
  rw [hEq, Finset.sum_filter, Finset.sum_biUnion (pairwiseDisjoint_dyadicIoc_pow2 (by linarith) (Nat.log 2 M + 1))]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma vaughan_term1_piece2_dyadic_le
    {a : ℤ} {ε A B₀ c₁ c₂ C_sep C_sm x_sep x Q₁ Q₂ N M D_s L_s : ℝ} {k₀ C_K L' U' U : ℕ} {β : ℕ → ℂ}
    (_hε : 0 < ε) (hCsepPos : 0 < C_sep) (hCsmPos : 0 < C_sm)
    (hk0 : k₀ = ⌈B₀⌉₊) (hUdef : U = ⌊4 * N ^ ((1 : ℝ) / 4)⌋₊)
    (hxSep : x_sep ≤ x) (hx16 : 16 ≤ x)
    (h8eps : (8 : ℝ) ≤ x ^ (internalEps ε / 2))
    (h16_10 : (16 : ℝ) ≤ x ^ ((1 : ℝ) / 10))
    (hQ1 : 1 ≤ Q₁) (hQ2 : 1 ≤ Q₂) (hQ34 : Q₁ * Q₂ ≤ x ^ ((3 : ℝ) / 4))
    (hM1 : 1 ≤ M) (hNMlo : c₁ * x ≤ N * M) (hNMhi : N * M ≤ c₂ * x)
    (hNlo : x ^ ((5 : ℝ) / 2 * internalEps ε) * (Q₁ * Q₂) ≤ N)
    (hNhi : N ≤ x ^ ((4 : ℝ) / 7 - (5 : ℝ) / 2 * internalEps ε))
    (hNge12 : x ^ ((1 : ℝ) / 2) ≤ N) (hNge1 : 1 ≤ N) (hN2x : N ≤ x)
    (hL' : ⌊N⌋₊ < L') (hU' : U' ≤ ⌊2 * N⌋₊) (hL'1 : 1 ≤ L')
    (hD1 : 1 ≤ D_s) (hL1' : 1 ≤ L_s)
    (hDivβ : DivisorBounded B₀ β)
    (hSep : ∀ (x' Q₁' Q₂' D_s' L_s' M' C_box : ℝ) (L'' U'' : ℕ) (f₁ f₂ β' : ℕ → ℂ),
      x_sep ≤ x' → 1 ≤ Q₁' → 1 ≤ Q₂' → Q₁' * Q₂' ≤ x' ^ ((3 : ℝ) / 4) →
      1 ≤ D_s' → x' ^ ((1 : ℝ) / 10) ≤ L_s' → 1 ≤ M' → D_s' * L_s' * M' ≤ (2 * c₂) * x' →
      1 ≤ L'' → 0 ≤ C_box →
      (∀ d ∈ dyadicIoc D_s', ∀ ℓ ∈ dyadicIoc L_s', ∀ m ∈ dyadicIoc M',
        ‖f₁ d * f₂ ℓ * β' m‖ ≤ ((d * ℓ * m).divisors.card : ℝ) ^ k₀) →
      (∀ D₁ D₂ L₁ L₂ M₁ M₂ : ℕ,
        ⌊D_s'⌋₊ < D₁ → D₂ ≤ ⌊2 * D_s'⌋₊ → ⌊L_s'⌋₊ < L₁ → L₂ ≤ ⌊2 * L_s'⌋₊ →
        ⌊M'⌋₊ < M₁ → M₂ ≤ ⌊2 * M'⌋₊ →
        ∑ q₁ ∈ (dyadicIoc Q₁').filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂').filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ d ∈ Finset.Icc D₁ D₂, ∑ ℓ ∈ Finset.Icc L₁ L₂, ∑ m ∈ Finset.Icc M₁ M₂,
              f₁ d * f₂ ℓ * β' m * apWeightC a (q₁ * q₂) (d * ℓ * m)‖ ≤
          C_box * x' / (Real.log x') ^ ((A + 4) + (3 * C_K : ℝ))) →
      ∑ q₁ ∈ (dyadicIoc Q₁').filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂').filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ d ∈ dyadicIoc D_s', ∑ ℓ ∈ dyadicIoc L_s', ∑ m ∈ dyadicIoc M',
            if d * ℓ ∈ Finset.Icc L'' U'' then f₁ d * f₂ ℓ * β' m * apWeightC a (q₁ * q₂) (d * ℓ * m) else 0‖ ≤
        (C_sep + C_box) * x' / (Real.log x') ^ (A + 4))
    (hLogBox : ∀ (D_s' L_s' : ℝ) (D₁ D₂ L₁ L₂ M₁ M₂ : ℕ),
      (1 : ℝ) / 2 ≤ D_s' → 1 ≤ L_s' →
      (c₁ / 4) * x ≤ D_s' * L_s' * M → D_s' * L_s' * M ≤ (2 * c₂) * x →
      x ^ (2 * internalEps ε) * (Q₁ * Q₂) ≤ D_s' * L_s' → D_s' * L_s' ≤ x ^ ((4 : ℝ) / 7 - 2 * internalEps ε) →
      D_s' ≤ 8 * (D_s' * L_s') ^ ((1 : ℝ) / 4) →
      ⌊D_s'⌋₊ < D₁ → D₂ ≤ ⌊2 * D_s'⌋₊ →
      ⌊L_s'⌋₊ < L₁ → L₂ ≤ ⌊2 * L_s'⌋₊ →
      ⌊M⌋₊ < M₁ → M₂ ≤ ⌊2 * M⌋₊ →
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ d ∈ Finset.Icc D₁ D₂, ∑ ℓ ∈ Finset.Icc L₁ L₂, ∑ m ∈ Finset.Icc M₁ M₂,
            (if IsRoughGt (z0Param x) d then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
            (if IsRoughGt (z0Param x) ℓ then (Real.log (ℓ : ℝ) : ℂ) else 0) *
            β m * apWeightC a (q₁ * q₂) (d * ℓ * m)‖) ≤
      4 * C_sm * x / (Real.log x) ^ ((A + 4) + (3 * C_K : ℝ))) :
    let f_μ : ℕ → ℂ := fun d => if IsRoughGt (z0Param x) d then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0
    let f_log : ℕ → ℂ := fun ℓ => if IsRoughGt (z0Param x) ℓ then (Real.log (ℓ : ℝ) : ℂ) else 0
    (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
        ‖∑ d ∈ dyadicIoc D_s, ∑ ℓ ∈ dyadicIoc L_s, ∑ m ∈ dyadicIoc M,
          if d * ℓ ∈ Finset.Icc L' U'
          then (if d ≤ U then f_μ d else 0) * (if ℓ ≤ U' then f_log ℓ else 0) * β m * apWeightC a (q₁ * q₂) (d * ℓ * m) else 0‖) ≤
    2 * (C_sep + 4 * C_sm) * x / (Real.log x) ^ (A + 3) := by
  intro f_μ f_log
  let ε₁ : ℝ := internalEps ε
  have hxPos : 0 < x := by linarith only [hx16]
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
  have hlogGe2 : 2 ≤ Real.log x := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  have hLog2xLe : Real.log (2 * x) ≤ 2 * Real.log x :=
    (Real.log_le_log (by linarith only [hx16]) (by nlinarith only [hx16] : 2 * x ≤ x ^ 2)).trans_eq (by rw [Real.log_pow]; ring)
  by_cases hActive : D_s ≤ (U : ℝ) ∧ N / 4 ≤ D_s * L_s ∧ D_s * L_s ≤ 2 * N
  · obtain ⟨hDU, hDLlo, hDLhi⟩ := hActive
    let g_D : ℕ → ℂ := fun d => if d ≤ U then f_μ d else 0
    let g_L : ℕ → ℂ := fun ℓ => if ℓ ≤ U' then ((1 / (2 * Real.log x) : ℝ) : ℂ) * f_log ℓ else 0
    have hUle : (U : ℝ) ≤ 4 * N ^ ((1 : ℝ) / 4) := by rw [hUdef]; exact Nat.floor_le (by positivity)
    have hLge10 : x ^ ((1 : ℝ) / 10) ≤ L_s := by
      have h1 : N ^ ((3 : ℝ) / 4) / 16 ≤ L_s := by
        have hEq : N ^ ((1 : ℝ) / 4) * N ^ ((3 : ℝ) / 4) = N := by rw [← Real.rpow_add (by linarith only [hNge1])]; norm_num
        have h2 : 16 * (D_s * L_s) ≤ (4 * N ^ ((1 : ℝ) / 4)) * (16 * L_s) := by nlinarith only [hDU, hUle, hL1']
        nlinarith only [h2, hDLlo, hEq, show (0 : ℝ) < N ^ ((1 : ℝ) / 4) by positivity]
      have h2 : x ^ ((3 : ℝ) / 8) ≤ N ^ ((3 : ℝ) / 4) := by
        have := Real.rpow_le_rpow (by positivity) hNge12 (by norm_num : (0 : ℝ) ≤ 3 / 4)
        rw [← Real.rpow_mul hxPos.le] at this
        simpa only [show (1 : ℝ) / 2 * (3 / 4) = 3 / 8 by norm_num] using this
      calc
        x ^ ((1 : ℝ) / 10) ≤ x ^ ((3 : ℝ) / 8 - 1 / 10) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by norm_num)
        _ = x ^ ((3 : ℝ) / 8) / x ^ ((1 : ℝ) / 10) := Real.rpow_sub hxPos _ _
        _ ≤ N ^ ((3 : ℝ) / 4) / 16 := div_le_div₀ (by positivity) h2 (by norm_num) h16_10
        _ ≤ L_s := h1
    have hBd : ∀ d ∈ dyadicIoc D_s, ∀ ℓ ∈ dyadicIoc L_s, ∀ m ∈ dyadicIoc M,
        ‖g_D d * g_L ℓ * β m‖ ≤ ((d * ℓ * m).divisors.card : ℝ) ^ k₀ := by
      intro d hd ℓ hℓ m hm
      have hd1 : 1 ≤ d := by have := (Finset.mem_Ioc.mp hd).1; omega
      have hℓ1 : 1 ≤ ℓ := by have := (Finset.mem_Ioc.mp hℓ).1; omega
      have hm1 : 1 ≤ m := by have := (Finset.mem_Ioc.mp hm).1; omega
      have hG_D : ‖g_D d‖ ≤ 1 := by
        dsimp [g_D, f_μ]; split_ifs
        · rw [Complex.norm_intCast]
          rcases eq_or_ne (ArithmeticFunction.moebius d) 0 with h0 | hne
          · simp [h0]
          · have hsq : Squarefree d := by by_contra hnsq; exact hne (ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq)
            rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; simp
        · simp
        · simp
      have hG_L : ‖g_L ℓ‖ ≤ 1 := by
        dsimp [g_L, f_log]; split_ifs with hℓU'
        · rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (by positivity), abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hℓ1))]
          have hℓ2x : (ℓ : ℝ) ≤ 2 * x := ((Nat.cast_le.mpr (hℓU'.trans hU')).trans (Nat.floor_le (by linarith only [hNge1]))).trans (by linarith only [hN2x])
          have hlogLe : Real.log (ℓ : ℝ) ≤ 2 * Real.log x :=
            (Real.log_le_log (by exact_mod_cast hℓ1) hℓ2x).trans hLog2xLe
          rw [one_div_mul_eq_div, div_le_one (by positivity)]; exact hlogLe
        · simp
        · simp
      have hβm : ‖β m‖ ≤ ((d * ℓ * m).divisors.card : ℝ) ^ k₀ := by
        have hdivM : (m.divisors.card : ℝ) ≤ ((d * ℓ * m).divisors.card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card (Nat.divisors_subset_of_dvd (Nat.mul_pos (Nat.mul_pos hd1 hℓ1) hm1).ne' (dvd_mul_left m (d * ℓ))))
        have hdm1 : (1 : ℝ) ≤ (m.divisors.card : ℝ) := by
          exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd m, by omega⟩⟩)
        calc ‖β m‖ ≤ (m.divisors.card : ℝ) ^ B₀ := hDivβ m hm1
          _ ≤ (m.divisors.card : ℝ) ^ (k₀ : ℝ) := Real.rpow_le_rpow_of_exponent_le hdm1 (by rw [hk0]; exact Nat.le_ceil B₀)
          _ = (m.divisors.card : ℝ) ^ k₀ := Real.rpow_natCast _ k₀
          _ ≤ ((d * ℓ * m).divisors.card : ℝ) ^ k₀ := pow_le_pow_left₀ (Nat.cast_nonneg _) hdivM k₀
      rw [norm_mul, norm_mul]
      calc _ ≤ (1 * 1) * ((d * ℓ * m).divisors.card : ℝ) ^ k₀ :=
            mul_le_mul (mul_le_mul hG_D hG_L (norm_nonneg _) zero_le_one) hβm (norm_nonneg _) (by norm_num)
        _ = ((d * ℓ * m).divisors.card : ℝ) ^ k₀ := by ring
    have hSepCall := hSep x Q₁ Q₂ D_s L_s M (4 * C_sm) L' U' g_D g_L β
      hxSep hQ1 hQ2 hQ34 hD1 hLge10 hM1 (by nlinarith only [hDLhi, hNMhi, hM1]) hL'1 (by positivity) hBd ?_
    · have hScaleEq : ∀ q : ℕ,
          (∑ d ∈ dyadicIoc D_s, ∑ ℓ ∈ dyadicIoc L_s, ∑ m ∈ dyadicIoc M,
            if d * ℓ ∈ Finset.Icc L' U'
            then (if d ≤ U then f_μ d else 0) * (if ℓ ≤ U' then f_log ℓ else 0) * β m * apWeightC a q (d * ℓ * m) else 0) =
          ((2 * Real.log x : ℝ) : ℂ) *
          (∑ d ∈ dyadicIoc D_s, ∑ ℓ ∈ dyadicIoc L_s, ∑ m ∈ dyadicIoc M,
            if d * ℓ ∈ Finset.Icc L' U' then g_D d * g_L ℓ * β m * apWeightC a q (d * ℓ * m) else 0) := fun q => by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun m _ => ?_
        have hne : (Real.log x : ℂ) ≠ 0 := by exact_mod_cast hlogPos.ne'
        by_cases h1 : d * ℓ ∈ Finset.Icc L' U' <;> by_cases h2 : d ≤ U <;> by_cases h3 : ℓ ≤ U'
        · simp only [g_D, g_L, h1, h2, h3, ↓reduceIte]
          push_cast; field_simp [hne]
        all_goals simp only [g_D, g_L, h1, h2, h3, ↓reduceIte, mul_zero, zero_mul]
      simp_rw [hScaleEq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (show 0 ≤ 2 * Real.log x by positivity), ← Finset.mul_sum]
      calc
        _ ≤ (2 * Real.log x) * ((C_sep + 4 * C_sm) * x / (Real.log x) ^ (A + 4)) :=
          mul_le_mul_of_nonneg_left hSepCall (by positivity)
        _ = 2 * (C_sep + 4 * C_sm) * x / (Real.log x) ^ (A + 3) := by
          rw [show A + 4 = (A + 3) + 1 by ring, Real.rpow_add hlogPos, Real.rpow_one]
          field_simp [(Real.rpow_pos_of_pos hlogPos (A + 3)).ne', hlogPos.ne']
    · intro D₁ D₂ L₁ L₂ M₁ M₂ hD1' hD2' hL1'' hL2'' hM1'' hM2''
      have hUnscale : ∀ q : ℕ,
          (∑ d ∈ Finset.Icc D₁ D₂, ∑ ℓ ∈ Finset.Icc L₁ L₂, ∑ m ∈ Finset.Icc M₁ M₂,
            g_D d * g_L ℓ * β m * apWeightC a q (d * ℓ * m)) =
          ((1 / (2 * Real.log x) : ℝ) : ℂ) *
          (∑ d ∈ Finset.Icc D₁ (min D₂ U), ∑ ℓ ∈ Finset.Icc L₁ (min L₂ U'), ∑ m ∈ Finset.Icc M₁ M₂,
            f_μ d * f_log ℓ * β m * apWeightC a q (d * ℓ * m)) := fun q => by
        rw [Finset.mul_sum]
        have hSubD : Finset.Icc D₁ (min D₂ U) ⊆ Finset.Icc D₁ D₂ := Finset.Icc_subset_Icc_right (min_le_left _ _)
        symm; rw [← Finset.sum_subset hSubD]
        · refine Finset.sum_congr rfl fun d hd => ?_
          have hdU : d ≤ U := (Finset.mem_Icc.mp hd).2.trans (min_le_right _ _)
          rw [Finset.mul_sum]
          have hSubL : Finset.Icc L₁ (min L₂ U') ⊆ Finset.Icc L₁ L₂ := Finset.Icc_subset_Icc_right (min_le_left _ _)
          rw [← Finset.sum_subset hSubL]
          · refine Finset.sum_congr rfl fun ℓ hℓ => ?_
            have hℓU' : ℓ ≤ U' := (Finset.mem_Icc.mp hℓ).2.trans (min_le_right _ _)
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by simp only [g_D, g_L, hdU, hℓU', ↓reduceIte]; ring
          · intro ℓ hℓ hNot
            have hgt : ¬ ℓ ≤ U' := fun h => hNot (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hℓ).1, le_min (Finset.mem_Icc.mp hℓ).2 h⟩)
            exact Finset.sum_eq_zero fun m _ => by simp only [g_L, hgt, ↓reduceIte, mul_zero, zero_mul]
        · intro d hd hNot
          have hgt : ¬ d ≤ U := fun h => hNot (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hd).1, le_min (Finset.mem_Icc.mp hd).2 h⟩)
          exact Finset.sum_eq_zero fun ℓ _ => Finset.sum_eq_zero fun m _ => by simp only [g_D, hgt, ↓reduceIte, zero_mul]
      simp_rw [hUnscale, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (show 0 ≤ 1 / (2 * Real.log x) by positivity), ← Finset.mul_sum]
      have hQDL : x ^ (2 * ε₁) * (Q₁ * Q₂) ≤ D_s * L_s := by
        have h4 : (4 : ℝ) ≤ x ^ (ε₁ / 2) := (by norm_num : (4 : ℝ) ≤ 8).trans h8eps
        calc
          x ^ (2 * ε₁) * (Q₁ * Q₂) ≤ (x ^ (ε₁ / 2) / 4) * (x ^ (2 * ε₁) * (Q₁ * Q₂)) := by
            have h1 : (1 : ℝ) ≤ x ^ (ε₁ / 2) / 4 := by rw [le_div_iff₀ (by norm_num)]; linarith only [h4]
            have hnn : 0 ≤ x ^ (2 * ε₁) * (Q₁ * Q₂) := by positivity
            nlinarith only [h1, hnn]
          _ = (x ^ ((5 : ℝ) / 2 * ε₁) * (Q₁ * Q₂)) / 4 := by
            rw [show (5 : ℝ) / 2 * ε₁ = ε₁ / 2 + 2 * ε₁ by ring, Real.rpow_add hxPos]; ring
          _ ≤ N / 4 := div_le_div_of_nonneg_right hNlo (by norm_num)
          _ ≤ D_s * L_s := hDLlo
      have hDLhi' : D_s * L_s ≤ x ^ ((4 : ℝ) / 7 - 2 * ε₁) := by
        calc
          D_s * L_s ≤ 2 * N := hDLhi
          _ ≤ x ^ (ε₁ / 2) * x ^ ((4 : ℝ) / 7 - (5 : ℝ) / 2 * ε₁) :=
            mul_le_mul ((by norm_num : (2 : ℝ) ≤ 8).trans h8eps) hNhi (by linarith only [hNge1]) (by positivity)
          _ = x ^ ((4 : ℝ) / 7 - 2 * ε₁) := by rw [← Real.rpow_add hxPos]; congr 1; ring
      have hD8 : D_s ≤ 8 * (D_s * L_s) ^ ((1 : ℝ) / 4) := by
        have h1 : N ^ ((1 : ℝ) / 4) ≤ (4 * (D_s * L_s)) ^ ((1 : ℝ) / 4) :=
          Real.rpow_le_rpow (by linarith only [hNge1]) (by linarith only [hDLlo]) (by norm_num)
        rw [Real.mul_rpow (by norm_num) (by positivity)] at h1
        have h4rt : (4 : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 := by
          have h := Real.rpow_le_rpow (by norm_num) (show (4 : ℝ) ≤ 2 ^ 4 by norm_num) (by norm_num : (0 : ℝ) ≤ 1 / 4)
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h; simpa using h
        calc D_s ≤ 4 * N ^ ((1 : ℝ) / 4) := hDU.trans hUle
          _ ≤ 4 * (2 * (D_s * L_s) ^ ((1 : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right h4rt (by positivity))) (by norm_num)
          _ = 8 * (D_s * L_s) ^ ((1 : ℝ) / 4) := by ring
      have hBox := hLogBox D_s L_s D₁ (min D₂ U) L₁ (min L₂ U') M₁ M₂ (by linarith only [hD1]) hL1'
        (by nlinarith only [hDLlo, hNMlo, hM1]) (by nlinarith only [hDLhi, hNMhi, hM1])
        hQDL hDLhi' hD8 hD1' ((min_le_left _ _).trans hD2') hL1'' ((min_le_left _ _).trans hL2'') hM1'' hM2''
      have hInvLe1 : 1 / (2 * Real.log x) ≤ 1 := div_le_one_of_le₀ (by linarith only [hlogGe2]) (by positivity)
      calc
        _ ≤ 1 * (4 * C_sm * x / (Real.log x) ^ ((A + 4) + (3 * C_K : ℝ))) :=
          mul_le_mul hInvLe1 hBox (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) zero_le_one
        _ = 4 * C_sm * x / (Real.log x) ^ ((A + 4) + (3 * C_K : ℝ)) := one_mul _
  · have hZero : ∀ q : ℕ,
        (∑ d ∈ dyadicIoc D_s, ∑ ℓ ∈ dyadicIoc L_s, ∑ m ∈ dyadicIoc M,
          if d * ℓ ∈ Finset.Icc L' U'
          then (if d ≤ U then f_μ d else 0) * (if ℓ ≤ U' then f_log ℓ else 0) * β m * apWeightC a q (d * ℓ * m) else 0) = 0 := fun q => by
      refine Finset.sum_eq_zero fun d hd => Finset.sum_eq_zero fun ℓ hℓ => Finset.sum_eq_zero fun m _ => ?_
      by_cases hmem : d * ℓ ∈ Finset.Icc L' U'
      · by_cases hdU : d ≤ U
        · exfalso
          have hdGt : D_s < (d : ℝ) := by
            have : (⌊D_s⌋₊ : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hd).1
            linarith [Nat.lt_floor_add_one D_s]
          have hdLe : (d : ℝ) ≤ 2 * D_s := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hd).2).trans (Nat.floor_le (by linarith only [hD1]))
          have hℓGt : L_s < (ℓ : ℝ) := by
            have : (⌊L_s⌋₊ : ℝ) + 1 ≤ (ℓ : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hℓ).1
            linarith [Nat.lt_floor_add_one L_s]
          have hℓLe : (ℓ : ℝ) ≤ 2 * L_s := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hℓ).2).trans (Nat.floor_le (by linarith only [hL1']))
          have hprodGt : N < (d : ℝ) * (ℓ : ℝ) := by
            have h1 : (⌊N⌋₊ : ℝ) + 1 ≤ ((d * ℓ : ℕ) : ℝ) := by exact_mod_cast (lt_of_lt_of_le hL' (Finset.mem_Icc.mp hmem).1)
            push_cast at h1; linarith [Nat.lt_floor_add_one N]
          have hprodLe : (d : ℝ) * (ℓ : ℝ) ≤ 2 * N := by
            have h1 : ((d * ℓ : ℕ) : ℝ) ≤ (⌊2 * N⌋₊ : ℝ) := by exact_mod_cast ((Finset.mem_Icc.mp hmem).2.trans hU')
            push_cast at h1; exact h1.trans (Nat.floor_le (by linarith only [hNge1]))
          apply hActive
          refine ⟨hdGt.le.trans (by exact_mod_cast hdU), ?_, ?_⟩
          · have h1 := mul_le_mul hdLe hℓLe (Nat.cast_nonneg _) (by linarith only [hD1])
            linarith only [hprodGt, h1]
          · have h1 := mul_lt_mul'' hdGt hℓGt (by linarith only [hD1]) (by linarith only [hL1'])
            linarith only [h1, hprodLe]
        · simp only [hmem, hdU, ↓reduceIte, zero_mul]
      · simp only [hmem, ↓reduceIte]
    simp_rw [hZero, norm_zero, Finset.sum_const_zero]; positivity

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma vaughan_term1_piece2_le
    {a : ℤ} {ε A B₀ c₁ c₂ C_sep C_sm x_sep x Q₁ Q₂ N M : ℝ} {k₀ C_K L' U' U : ℕ} {β : ℕ → ℂ}
    (hε : 0 < ε) (hCsepPos : 0 < C_sep) (hCsmPos : 0 < C_sm)
    (hk0 : k₀ = ⌈B₀⌉₊) (hUdef : U = ⌊4 * N ^ ((1 : ℝ) / 4)⌋₊)
    (hxSep : x_sep ≤ x) (hx16 : 16 ≤ x)
    (h8eps : (8 : ℝ) ≤ x ^ (internalEps ε / 2))
    (h16_10 : (16 : ℝ) ≤ x ^ ((1 : ℝ) / 10))
    (h4_10 : (4 : ℝ) ≤ x ^ ((1 : ℝ) / 10))
    (hQ1 : 1 ≤ Q₁) (hQ2 : 1 ≤ Q₂) (hQ34 : Q₁ * Q₂ ≤ x ^ ((3 : ℝ) / 4))
    (hM1 : 1 ≤ M) (hNMlo : c₁ * x ≤ N * M) (hNMhi : N * M ≤ c₂ * x)
    (hNlo : x ^ ((5 : ℝ) / 2 * internalEps ε) * (Q₁ * Q₂) ≤ N)
    (hNhi : N ≤ x ^ ((4 : ℝ) / 7 - (5 : ℝ) / 2 * internalEps ε))
    (hNge12 : x ^ ((1 : ℝ) / 2) ≤ N) (hNge1 : 1 ≤ N) (hN2x : N ≤ x)
    (hL' : ⌊N⌋₊ < L') (hU' : U' ≤ ⌊2 * N⌋₊) (hL'1 : 1 ≤ L')
    (hDivβ : DivisorBounded B₀ β)
    (hSep : ∀ (x' Q₁' Q₂' D_s L_s M' C_box : ℝ) (L'' U'' : ℕ) (f₁ f₂ β' : ℕ → ℂ),
      x_sep ≤ x' → 1 ≤ Q₁' → 1 ≤ Q₂' → Q₁' * Q₂' ≤ x' ^ ((3 : ℝ) / 4) →
      1 ≤ D_s → x' ^ ((1 : ℝ) / 10) ≤ L_s → 1 ≤ M' → D_s * L_s * M' ≤ (2 * c₂) * x' →
      1 ≤ L'' → 0 ≤ C_box →
      (∀ d ∈ dyadicIoc D_s, ∀ ℓ ∈ dyadicIoc L_s, ∀ m ∈ dyadicIoc M',
        ‖f₁ d * f₂ ℓ * β' m‖ ≤ ((d * ℓ * m).divisors.card : ℝ) ^ k₀) →
      (∀ D₁ D₂ L₁ L₂ M₁ M₂ : ℕ,
        ⌊D_s⌋₊ < D₁ → D₂ ≤ ⌊2 * D_s⌋₊ → ⌊L_s⌋₊ < L₁ → L₂ ≤ ⌊2 * L_s⌋₊ →
        ⌊M'⌋₊ < M₁ → M₂ ≤ ⌊2 * M'⌋₊ →
        ∑ q₁ ∈ (dyadicIoc Q₁').filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂').filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ d ∈ Finset.Icc D₁ D₂, ∑ ℓ ∈ Finset.Icc L₁ L₂, ∑ m ∈ Finset.Icc M₁ M₂,
              f₁ d * f₂ ℓ * β' m * apWeightC a (q₁ * q₂) (d * ℓ * m)‖ ≤
          C_box * x' / (Real.log x') ^ ((A + 4) + (3 * C_K : ℝ))) →
      ∑ q₁ ∈ (dyadicIoc Q₁').filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂').filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ d ∈ dyadicIoc D_s, ∑ ℓ ∈ dyadicIoc L_s, ∑ m ∈ dyadicIoc M',
            if d * ℓ ∈ Finset.Icc L'' U'' then f₁ d * f₂ ℓ * β' m * apWeightC a (q₁ * q₂) (d * ℓ * m) else 0‖ ≤
        (C_sep + C_box) * x' / (Real.log x') ^ (A + 4))
    (hLogBox : ∀ (D_s L_s : ℝ) (D₁ D₂ L₁ L₂ M₁ M₂ : ℕ),
      (1 : ℝ) / 2 ≤ D_s → 1 ≤ L_s →
      (c₁ / 4) * x ≤ D_s * L_s * M → D_s * L_s * M ≤ (2 * c₂) * x →
      x ^ (2 * internalEps ε) * (Q₁ * Q₂) ≤ D_s * L_s → D_s * L_s ≤ x ^ ((4 : ℝ) / 7 - 2 * internalEps ε) →
      D_s ≤ 8 * (D_s * L_s) ^ ((1 : ℝ) / 4) →
      ⌊D_s⌋₊ < D₁ → D₂ ≤ ⌊2 * D_s⌋₊ →
      ⌊L_s⌋₊ < L₁ → L₂ ≤ ⌊2 * L_s⌋₊ →
      ⌊M⌋₊ < M₁ → M₂ ≤ ⌊2 * M⌋₊ →
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ d ∈ Finset.Icc D₁ D₂, ∑ ℓ ∈ Finset.Icc L₁ L₂, ∑ m ∈ Finset.Icc M₁ M₂,
            (if IsRoughGt (z0Param x) d then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
            (if IsRoughGt (z0Param x) ℓ then (Real.log (ℓ : ℝ) : ℂ) else 0) *
            β m * apWeightC a (q₁ * q₂) (d * ℓ * m)‖) ≤
      4 * C_sm * x / (Real.log x) ^ ((A + 4) + (3 * C_K : ℝ))) :
    let f_μ : ℕ → ℂ := fun d => if IsRoughGt (z0Param x) d then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0
    let f_log : ℕ → ℂ := fun ℓ => if IsRoughGt (z0Param x) ℓ then (Real.log (ℓ : ℝ) : ℂ) else 0
    (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
        ‖∑ d ∈ Finset.Ioc 1 U, ∑ ℓ ∈ Finset.Icc 1 U',
          if d * ℓ ∈ Finset.Icc L' U'
          then f_μ d * f_log ℓ * ∑ m ∈ dyadicIoc M, β m * apWeightC a (q₁ * q₂) (d * ℓ * m) else 0‖) ≤
    32 * (C_sep + 4 * C_sm) * x / (Real.log x) ^ A := by
  intro f_μ f_log
  let ε₁ : ℝ := internalEps ε
  have hxPos : 0 < x := by linarith only [hx16]
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
  have hlogGe2 : 2 ≤ Real.log x := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  have hLog2xLe : Real.log (2 * x) ≤ 2 * Real.log x :=
    (Real.log_le_log (by linarith only [hx16]) (by nlinarith only [hx16] : 2 * x ≤ x ^ 2)).trans_eq (by rw [Real.log_pow]; ring)
  have hU_lt_L' : U < L' := by
    have h4 : 4 * N ^ ((1 : ℝ) / 4) < N := by
      have h1 : x ^ ((3 : ℝ) / 8) ≤ N ^ ((3 : ℝ) / 4) := by
        have := Real.rpow_le_rpow (by positivity) hNge12 (by norm_num : (0 : ℝ) ≤ 3 / 4)
        rw [← Real.rpow_mul hxPos.le] at this
        simpa only [show (1 : ℝ) / 2 * (3 / 4) = 3 / 8 by norm_num] using this
      have h2 : (4 : ℝ) < x ^ ((3 : ℝ) / 8) :=
        h4_10.trans_lt (Real.rpow_lt_rpow_of_exponent_lt (by linarith only [hx16]) (by norm_num))
      have hEq : N ^ ((1 : ℝ) / 4) * N ^ ((3 : ℝ) / 4) = N := by rw [← Real.rpow_add (by linarith only [hNge1])]; norm_num
      nlinarith only [h1, h2, hEq, show (0 : ℝ) < N ^ ((1 : ℝ) / 4) by positivity]
    have hUle : (U : ℝ) ≤ 4 * N ^ ((1 : ℝ) / 4) := by rw [hUdef]; exact Nat.floor_le (by positivity)
    have hL'gt : N < (L' : ℝ) := by
      have : (⌊N⌋₊ : ℝ) + 1 ≤ (L' : ℝ) := by exact_mod_cast hL'
      linarith [Nat.lt_floor_add_one N]
    exact_mod_cast (hUle.trans_lt (h4.trans hL'gt))
  let K_d : ℕ := Nat.log 2 U + 1
  let K_ℓ : ℕ := Nat.log 2 U' + 1
  have hDyadEq : ∀ q : ℕ,
      (∑ d ∈ Finset.Ioc 1 U, ∑ ℓ ∈ Finset.Icc 1 U',
        if d * ℓ ∈ Finset.Icc L' U'
        then f_μ d * f_log ℓ * ∑ m ∈ dyadicIoc M, β m * apWeightC a q (d * ℓ * m) else 0) =
      ∑ i ∈ Finset.range K_d, ∑ j ∈ Finset.range K_ℓ,
        ∑ d ∈ dyadicIoc ((2 : ℝ) ^ i), ∑ ℓ ∈ dyadicIoc ((2 : ℝ) ^ j), ∑ m ∈ dyadicIoc M,
          if d * ℓ ∈ Finset.Icc L' U'
          then (if d ≤ U then f_μ d else 0) * (if ℓ ≤ U' then f_log ℓ else 0) * β m * apWeightC a q (d * ℓ * m) else 0 := by
    intro q
    have hDrop1 : ∀ d ∈ Finset.Ioc 1 U,
        (∑ ℓ ∈ Finset.Icc 1 U', if d * ℓ ∈ Finset.Icc L' U'
          then f_μ d * f_log ℓ * ∑ m ∈ dyadicIoc M, β m * apWeightC a q (d * ℓ * m) else 0) =
        ∑ ℓ ∈ Finset.Ioc 1 U', if d * ℓ ∈ Finset.Icc L' U'
          then f_μ d * f_log ℓ * ∑ m ∈ dyadicIoc M, β m * apWeightC a q (d * ℓ * m) else 0 := fun d hd => by
      by_cases hU'1 : 1 ≤ U'
      · have hSp : Finset.Icc 1 U' = insert 1 (Finset.Ioc 1 U') := by
          ext ℓ; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
        rw [hSp, Finset.sum_insert (by simp)]
        have hNot : ¬ d * 1 ∈ Finset.Icc L' U' := by
          have hdU := (Finset.mem_Ioc.mp hd).2; simp only [mul_one, Finset.mem_Icc]; omega
        simp only [hNot, ↓reduceIte, zero_add]
      · rw [Finset.Icc_eq_empty (by omega), Finset.Ioc_eq_empty (by omega)]
    rw [Finset.sum_congr rfl hDrop1]
    have h1 : Finset.Ioc 1 U = Finset.Ioc ⌊(1 : ℝ)⌋₊ U := by simp
    have h2 : Finset.Ioc 1 U' = Finset.Ioc ⌊(1 : ℝ)⌋₊ U' := by simp
    rw [h1, sum_Ioc_eq_sum_dyadic_filter le_rfl]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hIn : ∀ d ∈ dyadicIoc ((2 : ℝ) ^ i * 1),
        (if d ≤ U then ∑ ℓ ∈ Finset.Ioc 1 U',
          if d * ℓ ∈ Finset.Icc L' U'
          then f_μ d * f_log ℓ * ∑ m ∈ dyadicIoc M, β m * apWeightC a q (d * ℓ * m) else 0 else 0) =
        ∑ j ∈ Finset.range K_ℓ, ∑ ℓ ∈ dyadicIoc ((2 : ℝ) ^ j), ∑ m ∈ dyadicIoc M,
          if d * ℓ ∈ Finset.Icc L' U'
          then (if d ≤ U then f_μ d else 0) * (if ℓ ≤ U' then f_log ℓ else 0) * β m * apWeightC a q (d * ℓ * m) else 0 := by
      intro d _
      rw [h2, sum_Ioc_eq_sum_dyadic_filter le_rfl]
      by_cases hdU : d ≤ U
      · simp only [hdU, ↓reduceIte]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [mul_one]
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        by_cases hℓU' : ℓ ≤ U'
        · simp only [hℓU', ↓reduceIte]
          split_ifs
          · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
          · simp
        · simp only [hℓU', ↓reduceIte, mul_zero, zero_mul, ite_self, Finset.sum_const_zero]
      · simp only [hdU, ↓reduceIte, zero_mul, ite_self, Finset.sum_const_zero]
    simp only [mul_one] at hIn ⊢
    rw [Finset.sum_congr rfl hIn, Finset.sum_comm]
  have hEachIJ : ∀ i ∈ Finset.range K_d, ∀ j ∈ Finset.range K_ℓ,
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ d ∈ dyadicIoc ((2 : ℝ) ^ i), ∑ ℓ ∈ dyadicIoc ((2 : ℝ) ^ j), ∑ m ∈ dyadicIoc M,
            if d * ℓ ∈ Finset.Icc L' U'
            then (if d ≤ U then f_μ d else 0) * (if ℓ ≤ U' then f_log ℓ else 0) * β m * apWeightC a (q₁ * q₂) (d * ℓ * m) else 0‖) ≤
      2 * (C_sep + 4 * C_sm) * x / (Real.log x) ^ (A + 3) := fun i _ j _ =>
    vaughan_term1_piece2_dyadic_le hε hCsepPos hCsmPos hk0 hUdef hxSep hx16 h8eps h16_10
      hQ1 hQ2 hQ34 hM1 hNMlo hNMhi hNlo hNhi hNge12 hNge1 hN2x hL' hU' hL'1
      (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num)) hDivβ hSep hLogBox
  have hUle2N : U ≤ ⌊2 * N⌋₊ := by
    rw [hUdef]; exact Nat.floor_mono (by
      have h3 : (2 : ℝ) ≤ N ^ ((3 : ℝ) / 4) := by
        have := Real.rpow_le_rpow (by positivity) hNge12 (by norm_num : (0 : ℝ) ≤ 3 / 4)
        rw [← Real.rpow_mul hxPos.le] at this
        have h2lt : (2 : ℝ) ≤ x ^ ((3 : ℝ) / 8) :=
          ((by norm_num : (2 : ℝ) ≤ 4).trans h4_10).trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by norm_num))
        rw [show (1 : ℝ) / 2 * (3 / 4) = 3 / 8 by norm_num] at this
        exact h2lt.trans this
      have hEq : N ^ ((1 : ℝ) / 4) * N ^ ((3 : ℝ) / 4) = N := by rw [← Real.rpow_add (by linarith only [hNge1])]; norm_num
      nlinarith only [h3, hEq, show (0 : ℝ) < N ^ ((1 : ℝ) / 4) by positivity])
  have hKdLe : (K_d : ℝ) ≤ 4 * Real.log x :=
    nat_log2_add_one_le_three_log hx16 (((Nat.cast_le.mpr hUle2N).trans (Nat.floor_le (by linarith only [hNge1]))).trans (by linarith only [hN2x, hxPos]))
  have hKℓLe : (K_ℓ : ℝ) ≤ 4 * Real.log x :=
    nat_log2_add_one_le_three_log hx16 (((Nat.cast_le.mpr hU').trans (Nat.floor_le (by linarith only [hNge1]))).trans (by linarith only [hN2x, hxPos]))
  have hTri : ∀ q₁ q₂ : ℕ,
      ‖∑ d ∈ Finset.Ioc 1 U, ∑ ℓ ∈ Finset.Icc 1 U',
        if d * ℓ ∈ Finset.Icc L' U'
        then f_μ d * f_log ℓ * ∑ m ∈ dyadicIoc M, β m * apWeightC a (q₁ * q₂) (d * ℓ * m) else 0‖ ≤
      ∑ i ∈ Finset.range K_d, ∑ j ∈ Finset.range K_ℓ,
        ‖∑ d ∈ dyadicIoc ((2 : ℝ) ^ i), ∑ ℓ ∈ dyadicIoc ((2 : ℝ) ^ j), ∑ m ∈ dyadicIoc M,
          if d * ℓ ∈ Finset.Icc L' U'
          then (if d ≤ U then f_μ d else 0) * (if ℓ ≤ U' then f_log ℓ else 0) * β m * apWeightC a (q₁ * q₂) (d * ℓ * m) else 0‖ :=
    fun q₁ q₂ => by rw [hDyadEq]; exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
  have hSwap := sum_swap_2_2
    ((dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs))
    ((dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs))
    (Finset.range K_d) (Finset.range K_ℓ)
    (fun q₁ q₂ i j =>
      ‖∑ d ∈ dyadicIoc ((2 : ℝ) ^ i), ∑ ℓ ∈ dyadicIoc ((2 : ℝ) ^ j), ∑ m ∈ dyadicIoc M,
        if d * ℓ ∈ Finset.Icc L' U'
        then (if d ≤ U then f_μ d else 0) * (if ℓ ≤ U' then f_log ℓ else 0) * β m * apWeightC a (q₁ * q₂) (d * ℓ * m) else 0‖)
  calc
    _ ≤ ∑ i ∈ Finset.range K_d, ∑ j ∈ Finset.range K_ℓ, (2 * (C_sep + 4 * C_sm) * x / (Real.log x) ^ (A + 3)) :=
      ((Finset.sum_le_sum fun q₁ _ => Finset.sum_le_sum fun q₂ _ => hTri q₁ q₂).trans_eq hSwap).trans
        (Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hEachIJ i hi j hj)
    _ = (K_d : ℝ) * (K_ℓ : ℝ) * (2 * (C_sep + 4 * C_sm) * x / (Real.log x) ^ (A + 3)) := by simp [mul_assoc]
    _ ≤ (4 * Real.log x) * (4 * Real.log x) * (2 * (C_sep + 4 * C_sm) * x / (Real.log x) ^ (A + 3)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hKdLe hKℓLe (Nat.cast_nonneg _) (by positivity)) (by positivity)
    _ = 32 * (C_sep + 4 * C_sm) * x / (Real.log x) ^ (A + 1) := by
      rw [show A + 3 = (A + 1) + 2 by ring, Real.rpow_add hlogPos (A + 1) 2, Real.rpow_two]
      field_simp [(Real.rpow_pos_of_pos hlogPos (A + 1)).ne', hlogPos.ne']; ring
    _ ≤ 32 * (C_sep + 4 * C_sm) * x / (Real.log x) ^ A :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogGe2]) (by linarith))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma vaughan_term1_le

    {a : ℤ} (ha : a ≠ 0) {ε A B₀ c₁ c₂ : ℝ}
    (hε : 0 < ε) (hA : 0 < A) (hB0 : 0 ≤ B₀) (hc1 : 0 < c₁) (hc12 : c₁ ≤ c₂) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℝ, 16 ≤ X₀ ∧
      ∀ (x Q₁ Q₂ N M : ℝ) (L' U' : ℕ) (β : ℕ → ℂ),
        X₀ ≤ x →
        MaynardModuliRegion x ε Q₁ Q₂ →
        x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂ →
        1 ≤ M → c₁ * x ≤ N * M → N * M ≤ c₂ * x →
        x ^ ((5 : ℝ) / 2 * internalEps ε) * (Q₁ * Q₂) ≤ N →
        N ≤ x ^ ((4 : ℝ) / 7 - (5 : ℝ) / 2 * internalEps ε) →
        ⌊N⌋₊ < L' → U' ≤ ⌊2 * N⌋₊ →
        DivisorBounded B₀ β →
        let U : ℕ := ⌊4 * N ^ ((1 : ℝ) / 4)⌋₊
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ n ∈ Finset.Icc L' U',
              (∑ d ∈ (Finset.Icc 1 U).filter (fun d => d ∣ n),
                (if IsRoughGt (z0Param x) d then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
                (if IsRoughGt (z0Param x) (n / d) then (Real.log ((n / d : ℕ) : ℝ) : ℂ) else 0)) *
              (∑ m ∈ dyadicIoc M, β m * apWeightC a (q₁ * q₂) (n * m))‖ ≤
          C * x / (Real.log x) ^ A := by
  let ε₁ : ℝ := internalEps ε
  obtain ⟨hε1Pos, hε1Le, _⟩ := internalEps_props hε
  let k₀ : ℕ := ⌈B₀⌉₊
  let A_sep : ℝ := A + 4
  let C_K : ℕ := ⌈2 * A_sep + (2 : ℝ) ^ (4 * k₀ + 6) + 300⌉₊
  let A_box : ℝ := A_sep + (3 * C_K : ℝ) + 2
  obtain ⟨C_sep, hCsepPos, x_sep, hxSep16, hSep⟩ := vaughan_two_var_separated_le k₀ a A_sep (2 * c₂) (by dsimp [A_sep]; positivity) (by linarith)
  obtain ⟨C_sm, hCsmPos, hSm⟩ := q1q2_smooth_box_le ha hε (show 0 < A_box by dsimp [A_box, A_sep]; positivity)
    hB0 (show 0 < c₁ / 4 by linarith) (show c₁ / 4 ≤ 2 * c₂ by linarith)
  have hEv : ∀ᶠ x : ℝ in atTop,
      (8 : ℝ) ≤ x ^ (ε₁ / 2) ∧ (16 : ℝ) ≤ x ^ ((1 : ℝ) / 10) ∧ (4 : ℝ) ≤ x ^ ((1 : ℝ) / 10) := by
    have h1 := (tendsto_rpow_atTop (show 0 < ε₁ / 2 by linarith)).eventually_ge_atTop (8 : ℝ)
    have h2 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).eventually_ge_atTop (16 : ℝ)
    filter_upwards [h1, h2] with x hx1 hx2
    exact ⟨hx1, hx2, (by norm_num : (4 : ℝ) ≤ 16).trans hx2⟩
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.mp hEv
  let X₀ : ℝ := max x_sep (max 16 x₁)
  let C_big : ℝ := 4 * C_sm + 32 * (C_sep + 4 * C_sm)
  refine ⟨C_big, by dsimp [C_big]; positivity, X₀, hxSep16.trans (le_max_left _ _), ?_⟩
  intro x Q₁ Q₂ N M L' U' β hxBig hReg hQlo hM1 hNMlo hNMhi hNlo hNhi hL' hU' hDivβ U
  have hxSep : x_sep ≤ x := (le_max_left _ _).trans hxBig
  have hx16 : 16 ≤ x := hxSep16.trans hxSep
  have hxPos : 0 < x := by linarith
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogGe2 : 2 ≤ Real.log x := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  obtain ⟨h8eps, h16_10, h4_10⟩ := hx₁ x ((le_max_right 16 x₁).trans ((le_max_right x_sep _).trans hxBig))
  have hQ1 := hReg.1
  have hQ2 := hReg.2.1
  have hQprod11 : Q₁ * Q₂ ≤ x ^ ((11 : ℝ) / 21) :=
    (maynardModuliRegion_smallTypeII_bounds hx16 hReg).1.le.trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  have hQ34 : Q₁ * Q₂ ≤ x ^ ((3 : ℝ) / 4) :=
    hQprod11.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
  have hNge12 : x ^ ((1 : ℝ) / 2) ≤ N := by
    calc x ^ ((1 : ℝ) / 2) ≤ x ^ ((5 : ℝ) / 2 * ε₁ + (1 / 2 - ε₁ / 2)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = x ^ ((5 : ℝ) / 2 * ε₁) * x ^ ((1 : ℝ) / 2 - ε₁ / 2) := Real.rpow_add hxPos _ _
      _ ≤ x ^ ((5 : ℝ) / 2 * ε₁) * (Q₁ * Q₂) := mul_le_mul_of_nonneg_left hQlo (by positivity)
      _ ≤ N := hNlo
  have hNge1 : 1 ≤ N := (Real.one_le_rpow (by linarith) (by norm_num)).trans hNge12
  have hN2x : N ≤ x :=
    hNhi.trans (by simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16])
        (show (4 : ℝ) / 7 - (5 : ℝ) / 2 * ε₁ ≤ 1 by linarith only [hε1Pos])))
  have hL'1 : 1 ≤ L' := by have : 1 ≤ ⌊N⌋₊ := Nat.le_floor hNge1; omega
  have hLog2xLe : Real.log (2 * x) ≤ 2 * Real.log x :=
    (Real.log_le_log (by linarith) (by nlinarith only [hx16] : 2 * x ≤ x ^ 2)).trans_eq (by rw [Real.log_pow]; ring)
  have hUge1 : 1 ≤ U := Nat.le_floor (by have : (1 : ℝ) ≤ N ^ ((1 : ℝ) / 4) := Real.one_le_rpow hNge1 (by norm_num); linarith)
  let f_μ : ℕ → ℂ := fun d => if IsRoughGt (z0Param x) d then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0
  let f_log : ℕ → ℂ := fun ℓ => if IsRoughGt (z0Param x) ℓ then (Real.log (ℓ : ℝ) : ℂ) else 0
  have hDivμ : DivisorBounded B₀ f_μ := fun d hd => by
    dsimp [f_μ]; split_ifs
    · rw [Complex.norm_intCast]
      have hle1 : (|ArithmeticFunction.moebius d| : ℝ) ≤ 1 := by
        rcases eq_or_ne (ArithmeticFunction.moebius d) 0 with h0 | hne
        · simp [h0]
        · have hsq : Squarefree d := by by_contra hnsq; exact hne (ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq)
          rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; simp
      have hd1 : (1 : ℝ) ≤ (d.divisors.card : ℝ) := by
        exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd d, by omega⟩⟩)
      exact hle1.trans (Real.one_le_rpow hd1 hB0)
    · simp only [norm_zero]; positivity
  have hRewrite : ∀ q : ℕ,
      (∑ n ∈ Finset.Icc L' U',
        (∑ d ∈ (Finset.Icc 1 U).filter (fun d => d ∣ n), f_μ d * f_log (n / d)) *
          (∑ m ∈ dyadicIoc M, β m * apWeightC a q (n * m))) =
      (∑ ℓ ∈ Finset.Icc L' U', f_log ℓ * ∑ m ∈ dyadicIoc M, β m * apWeightC a q (ℓ * m)) +
      (∑ d ∈ Finset.Ioc 1 U, ∑ ℓ ∈ Finset.Icc 1 U',
        if d * ℓ ∈ Finset.Icc L' U'
        then f_μ d * f_log ℓ * ∑ m ∈ dyadicIoc M, β m * apWeightC a q (d * ℓ * m) else 0) := fun q => by
    rw [sum_Icc_dvd_eq_sum_mul hL'1 le_rfl f_μ f_log (fun n => ∑ m ∈ dyadicIoc M, β m * apWeightC a q (n * m))]
    have hSp : Finset.Icc 1 U = insert 1 (Finset.Ioc 1 U) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
    rw [hSp, Finset.sum_insert (by simp)]
    congr 1
    have hf1 : f_μ 1 = 1 := by
      have hR1 : IsRoughGt (z0Param x) 1 := fun p hp hp1 => absurd (Nat.eq_one_of_dvd_one hp1) hp.ne_one
      simp [f_μ, hR1]
    simp_rw [hf1, one_mul]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext ℓ; simp only [Finset.mem_filter, Finset.mem_Icc]; omega

  have hLogBox : ∀ (D_s L_s : ℝ) (D₁ D₂ L₁ L₂ M₁ M₂ : ℕ),
      (1 : ℝ) / 2 ≤ D_s → 1 ≤ L_s →
      (c₁ / 4) * x ≤ D_s * L_s * M → D_s * L_s * M ≤ (2 * c₂) * x →
      x ^ (2 * ε₁) * (Q₁ * Q₂) ≤ D_s * L_s → D_s * L_s ≤ x ^ ((4 : ℝ) / 7 - 2 * ε₁) →
      D_s ≤ 8 * (D_s * L_s) ^ ((1 : ℝ) / 4) →
      ⌊D_s⌋₊ < D₁ → D₂ ≤ ⌊2 * D_s⌋₊ →
      ⌊L_s⌋₊ < L₁ → L₂ ≤ ⌊2 * L_s⌋₊ →
      ⌊M⌋₊ < M₁ → M₂ ≤ ⌊2 * M⌋₊ →
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ d ∈ Finset.Icc D₁ D₂, ∑ ℓ ∈ Finset.Icc L₁ L₂, ∑ m ∈ Finset.Icc M₁ M₂,
            f_μ d * f_log ℓ * β m * apWeightC a (q₁ * q₂) (d * ℓ * m)‖) ≤
      4 * C_sm * x / (Real.log x) ^ (A_sep + (3 * C_K : ℝ)) := by
    intro D_s L_s D₁ D₂ L₁ L₂ M₁ M₂ hDh hL1' hLo hHi hQDL hDLhi hD8 hD1 hD2 hL1'' hL2 hM1'' hM2
    let S_Q := ((dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs)) ×ˢ
      ((dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs))
    have hPull : ∀ q₁ q₂ : ℕ,
        (∑ d ∈ Finset.Icc D₁ D₂, ∑ ℓ ∈ Finset.Icc L₁ L₂, ∑ m ∈ Finset.Icc M₁ M₂,
          f_μ d * f_log ℓ * β m * apWeightC a (q₁ * q₂) (d * ℓ * m)) =
        ∑ ℓ ∈ Finset.Icc L₁ L₂, (Real.log (ℓ : ℝ) : ℂ) *
          (if IsRoughGt (z0Param x) ℓ then
            ∑ d ∈ Finset.Icc D₁ D₂, ∑ m ∈ Finset.Icc M₁ M₂, f_μ d * β m * apWeightC a (q₁ * q₂) (d * m * ℓ)
          else 0) := fun q₁ q₂ => by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      dsimp [f_log]; split_ifs
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [show d * ℓ * m = d * m * ℓ by ring]; ring
      · simp
    rw [← Finset.sum_product']
    simp_rw [hPull]
    have hPref : ∀ v ∈ Finset.Icc L₁ L₂,
        (∑ qq ∈ S_Q, ‖∑ ℓ ∈ Finset.Icc L₁ v,
          if IsRoughGt (z0Param x) ℓ then
            ∑ d ∈ Finset.Icc D₁ D₂, ∑ m ∈ Finset.Icc M₁ M₂, f_μ d * β m * apWeightC a (qq.1 * qq.2) (d * m * ℓ)
          else 0‖) ≤ C_sm * x / (Real.log x) ^ A_box := by
      intro v hv
      dsimp only [S_Q]; rw [Finset.sum_product]
      have hEqV : ∀ q₁ q₂ : ℕ,
          (∑ ℓ ∈ Finset.Icc L₁ v, if IsRoughGt (z0Param x) ℓ then
            ∑ d ∈ Finset.Icc D₁ D₂, ∑ m ∈ Finset.Icc M₁ M₂, f_μ d * β m * apWeightC a (q₁ * q₂) (d * m * ℓ) else 0) =
          ∑ d ∈ Finset.Icc D₁ D₂, ∑ m ∈ Finset.Icc M₁ M₂,
            ∑ ℓ ∈ (Finset.Icc L₁ v).filter (IsRoughGt (z0Param x)), f_μ d * β m * apWeightC a (q₁ * q₂) (d * m * ℓ) := fun q₁ q₂ => by
        rw [← Finset.sum_filter, Finset.sum_comm]
        exact Finset.sum_congr rfl fun d _ => Finset.sum_comm
      simp_rw [hEqV]
      exact hSm x Q₁ Q₂ D_s L_s M D₁ D₂ L₁ v M₁ M₂ f_μ β hx16 hReg hQlo hDh hL1' hM1 hLo hHi hQDL hDLhi hD8
        hD1 hD2 hL1'' ((Finset.mem_Icc.mp hv).2.trans hL2) hM1'' hM2 hDivμ hDivβ
    have hAbel := abel_sum_increasing_norm_le S_Q (B := C_sm * x / (Real.log x) ^ A_box)
      (c := fun ℓ : ℕ => Real.log (ℓ : ℝ))
      (by positivity)
      (fun ℓ hℓ => Real.log_nonneg (by have := (Finset.mem_Icc.mp hℓ).1; exact_mod_cast (show 1 ≤ ℓ by omega)))
      (fun v hv => Real.log_le_log (by have := (Finset.mem_Icc.mp hv).1; exact_mod_cast (show 0 < v by omega)) (by push_cast; linarith))
      hPref
    refine hAbel.trans ?_
    by_cases hLU : L₁ ≤ L₂
    · simp only [hLU, ↓reduceIte]
      have hLogL2 : Real.log (L₂ : ℝ) ≤ 2 * Real.log x := by
        have hL2pos : (0 : ℝ) < (L₂ : ℝ) := by exact_mod_cast (show 0 < L₂ by omega)
        have hL2_4x : (L₂ : ℝ) ≤ 4 * x := by
          have h1 : (L₂ : ℝ) ≤ 2 * L_s := (Nat.cast_le.mpr hL2).trans (Nat.floor_le (by linarith))
          have h2 : L_s ≤ 2 * (D_s * L_s) := by nlinarith only [hDh, hL1']
          have h3 : D_s * L_s ≤ x := hDLhi.trans (by
            simpa only [Real.rpow_one] using
              (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16])
                (show (4 : ℝ) / 7 - 2 * ε₁ ≤ 1 by linarith only [hε1Pos])))
          nlinarith only [h1, h2, h3]
        exact (Real.log_le_log hL2pos (hL2_4x.trans (by nlinarith only [hx16] : 4 * x ≤ x ^ 2))).trans_eq (by rw [Real.log_pow]; ring)
      calc
        _ ≤ (2 * (2 * Real.log x)) * (C_sm * x / (Real.log x) ^ A_box) :=
          mul_le_mul_of_nonneg_right (by linarith only [hLogL2]) (by positivity)
        _ = 4 * C_sm * x / (Real.log x) ^ (A_sep + (3 * C_K : ℝ) + 1) := by
          dsimp [A_box]
          rw [show A_sep + (3 * C_K : ℝ) + 2 = (A_sep + (3 * C_K : ℝ) + 1) + 1 by ring,
            Real.rpow_add hlogPos, Real.rpow_one]
          field_simp [(Real.rpow_pos_of_pos hlogPos _).ne', hlogPos.ne']; ring
        _ ≤ 4 * C_sm * x / (Real.log x) ^ (A_sep + (3 * C_K : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
    · simp only [hLU, ↓reduceIte, zero_mul]; positivity

  have hPiece1 :
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ ℓ ∈ Finset.Icc L' U', f_log ℓ * ∑ m ∈ dyadicIoc M, β m * apWeightC a (q₁ * q₂) (ℓ * m)‖) ≤
      4 * C_sm * x / (Real.log x) ^ A := by
    have hEq1 : ∀ q : ℕ,
        (∑ ℓ ∈ Finset.Icc L' U', f_log ℓ * ∑ m ∈ dyadicIoc M, β m * apWeightC a q (ℓ * m)) =
        ∑ d ∈ Finset.Icc 1 1, ∑ ℓ ∈ Finset.Icc L' U', ∑ m ∈ Finset.Icc (⌊M⌋₊ + 1) ⌊2 * M⌋₊,
          f_μ d * f_log ℓ * β m * apWeightC a q (d * ℓ * m) := fun q => by
      rw [Finset.Icc_self, Finset.sum_singleton]
      have hf1 : f_μ 1 = 1 := by
        have hR1 : IsRoughGt (z0Param x) 1 := fun p hp hp1 => absurd (Nat.eq_one_of_dvd_one hp1) hp.ne_one
        simp [f_μ, hR1]
      have hM : dyadicIoc M = Finset.Icc (⌊M⌋₊ + 1) ⌊2 * M⌋₊ := by
        ext m; simp only [dyadicIoc, Finset.mem_Ioc, Finset.mem_Icc]; omega
      rw [hM]; refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by simp [hf1, mul_assoc]
    simp_rw [hEq1]
    have hQ12 : x ^ (2 * ε₁) * (Q₁ * Q₂) ≤ ((1 : ℝ) / 2) * N := by
      calc
        x ^ (2 * ε₁) * (Q₁ * Q₂) ≤ (x ^ (ε₁ / 2) / 2) * (x ^ (2 * ε₁) * (Q₁ * Q₂)) := by
          have h1 : (1 : ℝ) ≤ x ^ (ε₁ / 2) / 2 := by rw [le_div_iff₀ (by norm_num)]; linarith only [h8eps]
          have hnn : 0 ≤ x ^ (2 * ε₁) * (Q₁ * Q₂) := by positivity
          nlinarith only [h1, hnn]
        _ = ((1 : ℝ) / 2) * (x ^ ((5 : ℝ) / 2 * ε₁) * (Q₁ * Q₂)) := by
          rw [show (5 : ℝ) / 2 * ε₁ = ε₁ / 2 + 2 * ε₁ by ring, Real.rpow_add hxPos]; ring
        _ ≤ ((1 : ℝ) / 2) * N := mul_le_mul_of_nonneg_left hNlo (by norm_num)
    have hDLhi : ((1 : ℝ) / 2) * N ≤ x ^ ((4 : ℝ) / 7 - 2 * ε₁) :=
      (by linarith only [hNge1] : ((1 : ℝ) / 2) * N ≤ N).trans
        (hNhi.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Pos])))
    have h1 := hLogBox ((1 : ℝ) / 2) N 1 1 L' U' (⌊M⌋₊ + 1) ⌊2 * M⌋₊ le_rfl hNge1
      (by nlinarith only [hNMlo, hc1, hxPos]) (by nlinarith only [hNMhi, hc1, hc12, hxPos]) hQ12 hDLhi
      (by
        have h2 : (2 : ℝ) ≤ N := (by
          have := Real.rpow_le_rpow (by norm_num) hx16 (by norm_num : (0 : ℝ) ≤ 1 / 2)
          have h16 : (16 : ℝ) ^ ((1 : ℝ) / 2) = 4 := by
            rw [show (16 : ℝ) = 4 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
          linarith only [this, h16] : (2 : ℝ) ≤ x ^ ((1 : ℝ) / 2)).trans hNge12
        have : (1 : ℝ) ≤ (((1 : ℝ) / 2) * N) ^ ((1 : ℝ) / 4) := Real.one_le_rpow (by linarith) (by norm_num)
        linarith)
      (by rw [show ⌊((1 : ℝ) / 2)⌋₊ = 0 by norm_num]; omega) (by norm_num) hL' hU' (Nat.lt_succ_self _) le_rfl
    exact h1.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp [A_sep]; linarith)))

  have hPiece2 :
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ d ∈ Finset.Ioc 1 U, ∑ ℓ ∈ Finset.Icc 1 U',
            if d * ℓ ∈ Finset.Icc L' U'
            then f_μ d * f_log ℓ * ∑ m ∈ dyadicIoc M, β m * apWeightC a (q₁ * q₂) (d * ℓ * m) else 0‖) ≤
      32 * (C_sep + 4 * C_sm) * x / (Real.log x) ^ A :=
    vaughan_term1_piece2_le hε hCsepPos hCsmPos rfl rfl hxSep hx16
      h8eps h16_10 h4_10 hQ1 hQ2 hQ34 hM1 hNMlo hNMhi hNlo hNhi hNge12 hNge1 hN2x
      hL' hU' hL'1 hDivβ hSep hLogBox

  dsimp only [f_μ, f_log] at hRewrite
  simp_rw [hRewrite]
  calc
    _ ≤ (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ ℓ ∈ Finset.Icc L' U', f_log ℓ * ∑ m ∈ dyadicIoc M, β m * apWeightC a (q₁ * q₂) (ℓ * m)‖) +
        (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ d ∈ Finset.Ioc 1 U, ∑ ℓ ∈ Finset.Icc 1 U',
              if d * ℓ ∈ Finset.Icc L' U'
              then f_μ d * f_log ℓ * ∑ m ∈ dyadicIoc M, β m * apWeightC a (q₁ * q₂) (d * ℓ * m) else 0‖) := by
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun q₁ _ => Finset.sum_le_sum fun q₂ _ => norm_add_le _ _
    _ ≤ 4 * C_sm * x / (Real.log x) ^ A + 32 * (C_sep + 4 * C_sm) * x / (Real.log x) ^ A := add_le_add hPiece1 hPiece2

    _ = C_big * x / (Real.log x) ^ A := by dsimp [C_big]; ring

end
end MaynardReduction.TypeBox
