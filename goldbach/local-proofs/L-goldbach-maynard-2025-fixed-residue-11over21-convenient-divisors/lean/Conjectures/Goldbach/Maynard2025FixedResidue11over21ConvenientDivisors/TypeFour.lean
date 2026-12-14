import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TypePrime

/-
Goldbach 10ed3398bc0117481174ea2782e043bb1e15d31a by Meredith2328,
FourPrimes.lean, Apache-2.0. Four-prime geometry and the fifth cofactor. The private
paired estimate now covers the full finite range, so no
secondary lower threshold or weighted box conversion is needed.
The product, SW and finite-window estimates are shared with TypePrime.
-/
namespace MaynardReduction.TypeBox
open Finset Filter TripleDispersion TripleBDH TripleBoxes RoughWindows TypePrep
open scoped BigOperators Classical
noncomputable section

private def permMonomialConstraint {J : ℕ} (σ : Equiv.Perm (Fin J)) (c : MonomialConstraint J) :
    MonomialConstraint J where
  exp := c.exp ∘ σ
  bound := c.bound
  isStrict := c.isStrict
  pivot := σ.symm c.pivot
  pivot_ne := by simpa using c.pivot_ne

private lemma permMonomialConstraint_sepWidth {J : ℕ} (σ : Equiv.Perm (Fin J)) (c : MonomialConstraint J) :
    (permMonomialConstraint σ c).sepWidth = c.sepWidth := by
  dsimp [MonomialConstraint.sepWidth, permMonomialConstraint]
  congr 3
  · rw [← Equiv.sum_comp σ (fun i => |c.exp i|)]
  · simp

private lemma permMonomialConstraint_holds {J : ℕ} (σ : Equiv.Perm (Fin J)) (c : MonomialConstraint J)
    (n : Fin J → ℕ) :
    (permMonomialConstraint σ c).holds (n ∘ σ) ↔ c.holds n := by
  dsimp [MonomialConstraint.holds, permMonomialConstraint]
  have hProd : (∏ i : Fin J, ((n (σ i) : ℝ)) ^ (c.exp (σ i))) = ∏ i : Fin J, ((n i : ℝ)) ^ (c.exp i) :=
    Equiv.prod_comp σ (fun i => ((n i : ℝ)) ^ (c.exp i))
  simp only [hProd]

set_option maxHeartbeats 700000 in
private lemma sum_dyadicBox_prime_perm {J : ℕ} (σ : Equiv.Perm (Fin J)) (P : Fin J → ℝ)
    (constraints : List (MonomialConstraint J)) (w : ℕ → ℂ) :
    (∑ n ∈ (dyadicBox P).filter (fun n => (∀ i : Fin J, (n i).Prime) ∧ ∀ c ∈ constraints, c.holds n),
      w (∏ i : Fin J, n i)) =
    ∑ m ∈ (dyadicBox (P ∘ σ)).filter
        (fun m => (∀ i : Fin J, (m i).Prime) ∧ ∀ c ∈ constraints.map (permMonomialConstraint σ), c.holds m),
      w (∏ i : Fin J, m i) := by
  let e : (Fin J → ℕ) ≃ (Fin J → ℕ) :=
    { toFun := fun n => n ∘ σ
      invFun := fun m => m ∘ σ.symm
      left_inv := fun n => by ext i; simp
      right_inv := fun m => by ext i; simp }
  refine Finset.sum_nbij e.toFun ?_ (fun _ _ _ _ h => e.injective h) ?_ ?_
  · intro n hn
    obtain ⟨hBox, hPr, hCons⟩ := Finset.mem_filter.mp hn
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mp hBox (σ i),
      fun i => hPr (σ i), fun c' hc' => ?_⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
    exact (permMonomialConstraint_holds σ c n).mpr (hCons c hc)
  · intro m hm
    obtain ⟨hBox, hPr, hCons⟩ := Finset.mem_filter.mp hm
    refine ⟨e.symm m, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, fun i => ?_, fun c hc => ?_⟩,
      e.apply_symm_apply m⟩
    · simpa [e] using Fintype.mem_piFinset.mp hBox (σ.symm i)
    · exact hPr (σ.symm i)
    · have h1 := hCons (permMonomialConstraint σ c) (List.mem_map_of_mem hc)
      have hEq : (e.symm m) ∘ σ = m := e.apply_symm_apply m
      exact (permMonomialConstraint_holds σ c (e.symm m)).mp (hEq.symm ▸ h1)
  · intro n _
    dsimp [e]; rw [Equiv.prod_comp σ n]

set_option maxHeartbeats 2100000 in
private lemma fourPrimes_J4_box_rewrite
    {x : ℝ} {P : Fin 4 → ℝ} {K_g : ℕ} {j lo hi : Fin 4 → ℕ}
    (hIocEq : ∀ i : Fin 4, subIoc ⌊P i⌋₊ ⌊2 * P i⌋₊ K_g (j i) = Finset.Icc (lo i) (hi i))
    (hLo : ∀ i : Fin 4, ⌊P i⌋₊ < lo i) (hHi : ∀ i : Fin 4, hi i ≤ ⌊2 * P i⌋₊)
    (hGtZ : ∀ (i : Fin 4) (v : ℕ), v ∈ Finset.Icc (lo i) (hi i) → z0Param x < (v : ℝ))
    (hMem12 : ∀ p₁ ∈ Finset.Icc (lo 1) (hi 1), ∀ p₂ ∈ Finset.Icc (lo 2) (hi 2),
      p₁ * p₂ ∈ Finset.Ioc ⌊P 1 * P 2⌋₊ ⌊(2 : ℝ) ^ 2 * (P 1 * P 2)⌋₊)
    (w : ℕ → ℂ) :
    let α_box : (Fin 4 → ℕ) → ℂ := fun n => if ∀ i : Fin 4, (n i).Prime then (1 : ℂ) else 0
    let f₀ : ℕ → ℂ := fun n => if n.Prime ∧ z0Param x < (n : ℝ) then (1 : ℂ) else 0
    let g0 : ℕ → ℂ := fun n => if n ∈ Finset.Icc (lo 0) (hi 0) then f₀ n else 0
    let g3 : ℕ → ℂ := fun n => if n ∈ Finset.Icc (lo 3) (hi 3) then f₀ n else 0
    let g12 : ℕ → ℂ := restrictedConv (Finset.Icc (lo 1) (hi 1)) (Finset.Icc (lo 2) (hi 2)) f₀ f₀
    (∑ n ∈ subBox P K_g j, α_box n * w (∏ i : Fin 4, n i)) =
    ∑ p₀ ∈ Finset.Ioc ⌊P 0⌋₊ ⌊(2 : ℝ) ^ 1 * P 0⌋₊,
      ∑ p₃ ∈ dyadicIoc (P 3),
        ∑ u ∈ Finset.Ioc ⌊P 1 * P 2⌋₊ ⌊(2 : ℝ) ^ 2 * (P 1 * P 2)⌋₊,
          g0 p₀ * g3 p₃ * g12 u * w (p₀ * p₃ * u) := by
  intro α_box f₀ g0 g3 g12
  have hSubBox :
      (∑ n ∈ subBox P K_g j, α_box n * w (∏ i : Fin 4, n i)) =
      ∑ p₀ ∈ Finset.Icc (lo 0) (hi 0), ∑ p₁ ∈ Finset.Icc (lo 1) (hi 1),
        ∑ p₂ ∈ Finset.Icc (lo 2) (hi 2), ∑ p₃ ∈ Finset.Icc (lo 3) (hi 3),
          f₀ p₀ * f₀ p₁ * f₀ p₂ * f₀ p₃ * w (p₀ * p₁ * p₂ * p₃) := by
    let e : ((ℕ × ℕ) × ℕ) × ℕ ≃ (Fin 4 → ℕ) :=
      { toFun := fun t => ![t.1.1.1, t.1.1.2, t.1.2, t.2]
        invFun := fun n => (((n 0, n 1), n 2), n 3)
        left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl
        right_inv := fun n => by ext i; fin_cases i <;> rfl }
    symm; rw [← Finset.sum_product', ← Finset.sum_product', ← Finset.sum_product']
    refine Finset.sum_nbij e.toFun ?_ (fun _ _ _ _ h => e.injective h) ?_ ?_
    · intro t ht
      obtain ⟨h012, h3⟩ := Finset.mem_product.mp ht
      obtain ⟨h01, h2⟩ := Finset.mem_product.mp h012
      obtain ⟨h0, h1⟩ := Finset.mem_product.mp h01
      exact Fintype.mem_piFinset.mpr fun i => by rw [hIocEq i]; fin_cases i <;> assumption
    · intro n hn
      refine ⟨e.symm n, Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ?_, ?_⟩, ?_⟩, e.apply_symm_apply n⟩
      · exact ⟨by simpa [e, hIocEq 0] using Fintype.mem_piFinset.mp hn 0, by simpa [e, hIocEq 1] using Fintype.mem_piFinset.mp hn 1⟩
      · simpa [e, hIocEq 2] using Fintype.mem_piFinset.mp hn 2
      · simpa [e, hIocEq 3] using Fintype.mem_piFinset.mp hn 3
    · intro t ht
      obtain ⟨h012, h3⟩ := Finset.mem_product.mp ht
      obtain ⟨h01, h2⟩ := Finset.mem_product.mp h012
      obtain ⟨h0, h1⟩ := Finset.mem_product.mp h01
      simp only [e, Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, α_box, f₀]
      by_cases hAll : t.1.1.1.Prime ∧ t.1.1.2.Prime ∧ t.1.2.Prime ∧ t.2.Prime
      · obtain ⟨hp0, hp1, hp2, hp3⟩ := hAll
        have hall : ∀ i : Fin 4, (![t.1.1.1, t.1.1.2, t.1.2, t.2] i).Prime := fun i => by fin_cases i <;> assumption
        simp [hall, hp0, hp1, hp2, hp3, hGtZ 0 _ h0, hGtZ 1 _ h1, hGtZ 2 _ h2, hGtZ 3 _ h3]
      · have hnot : ¬ ∀ i : Fin 4, (![t.1.1.1, t.1.1.2, t.1.2, t.2] i).Prime := fun h => hAll ⟨h 0, h 1, h 2, h 3⟩
        simp only [hnot, ↓reduceIte, zero_mul]
        by_cases hp0 : t.1.1.1.Prime
        · by_cases hp1 : t.1.1.2.Prime
          · by_cases hp2 : t.1.2.Prime
            · have hp3 : ¬ t.2.Prime := fun hp3 => hAll ⟨hp0, hp1, hp2, hp3⟩
              simp [hp3]
            · simp [hp2]
          · simp [hp1]
        · simp [hp0]
  rw [hSubBox]
  have hSub0 : Finset.Icc (lo 0) (hi 0) ⊆ Finset.Ioc ⌊P 0⌋₊ ⌊(2 : ℝ) ^ 1 * P 0⌋₊ := fun u hu => by
    rw [pow_one]; exact Finset.mem_Ioc.mpr ⟨lt_of_lt_of_le (hLo 0) (Finset.mem_Icc.mp hu).1, (Finset.mem_Icc.mp hu).2.trans (hHi 0)⟩
  have hSub3 : Finset.Icc (lo 3) (hi 3) ⊆ dyadicIoc (P 3) := fun u hu =>
    Finset.mem_Ioc.mpr ⟨lt_of_lt_of_le (hLo 3) (Finset.mem_Icc.mp hu).1, (Finset.mem_Icc.mp hu).2.trans (hHi 3)⟩
  symm
  rw [← Finset.sum_subset hSub0]
  · refine Finset.sum_congr rfl fun p₀ hp₀ => ?_
    rw [← Finset.sum_subset hSub3]
    · have hSw : (∑ p₁ ∈ Finset.Icc (lo 1) (hi 1), ∑ p₂ ∈ Finset.Icc (lo 2) (hi 2), ∑ p₃ ∈ Finset.Icc (lo 3) (hi 3),
          f₀ p₀ * f₀ p₁ * f₀ p₂ * f₀ p₃ * w (p₀ * p₁ * p₂ * p₃)) =
        ∑ p₃ ∈ Finset.Icc (lo 3) (hi 3), ∑ p₁ ∈ Finset.Icc (lo 1) (hi 1), ∑ p₂ ∈ Finset.Icc (lo 2) (hi 2),
          f₀ p₁ * f₀ p₂ * (f₀ p₀ * f₀ p₃ * w (p₀ * p₃ * (p₁ * p₂))) := by
        calc _ = ∑ p₁ ∈ Finset.Icc (lo 1) (hi 1), ∑ p₃ ∈ Finset.Icc (lo 3) (hi 3), ∑ p₂ ∈ Finset.Icc (lo 2) (hi 2),
              f₀ p₁ * f₀ p₂ * (f₀ p₀ * f₀ p₃ * w (p₀ * p₃ * (p₁ * p₂))) := by
              refine Finset.sum_congr rfl fun p₁ _ => ?_; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun p₃ _ => Finset.sum_congr rfl fun p₂ _ => by
                rw [show p₀ * p₃ * (p₁ * p₂) = p₀ * p₁ * p₂ * p₃ by ring]; ring
          _ = _ := Finset.sum_comm
      rw [hSw]
      refine Finset.sum_congr rfl fun p₃ hp₃ => ?_
      have hC := sum_mul_eq_sum_restrictedConv (f₁ := f₀) (f₂ := f₀)
        (w := fun u => f₀ p₀ * f₀ p₃ * w (p₀ * p₃ * u)) hMem12
      rw [hC]
      refine Finset.sum_congr rfl fun u _ => by simp only [g0, g3, hp₀, hp₃, ↓reduceIte]; ring
    · intro p₃ _ hp3Not; exact Finset.sum_eq_zero fun _ _ => by simp only [g3, hp3Not, ↓reduceIte, mul_zero, zero_mul]
  · intro p₀ _ hp0Not; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp only [g0, hp0Not, ↓reduceIte, zero_mul]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private lemma fourPrimes_J5_box_rewrite
    {x : ℝ} {P : Fin 5 → ℝ} {K_g : ℕ} {j lo hi : Fin 5 → ℕ}
    (hIocEq : ∀ i : Fin 5, subIoc ⌊P i⌋₊ ⌊2 * P i⌋₊ K_g (j i) = Finset.Icc (lo i) (hi i))
    (hLo : ∀ i : Fin 5, ⌊P i⌋₊ < lo i) (hHi : ∀ i : Fin 5, hi i ≤ ⌊2 * P i⌋₊)
    (hGtZ : ∀ (i : Fin 5) (v : ℕ), v ∈ Finset.Icc (lo i) (hi i) → z0Param x < (v : ℝ))
    (hMemPair : ∀ (i₁ i₂ : Fin 5) (p₁ : ℕ), p₁ ∈ Finset.Icc (lo i₁) (hi i₁) → ∀ (p₂ : ℕ), p₂ ∈ Finset.Icc (lo i₂) (hi i₂) →
      p₁ * p₂ ∈ Finset.Ioc ⌊P i₁ * P i₂⌋₊ ⌊(2 : ℝ) ^ 2 * (P i₁ * P i₂)⌋₊)
    (w : ℕ → ℂ) :
    let α_box : (Fin 5 → ℕ) → ℂ := fun n => if ∀ i : Fin 5, (n i).Prime then (1 : ℂ) else 0
    let f₀ : ℕ → ℂ := fun n => if n.Prime ∧ z0Param x < (n : ℝ) then (1 : ℂ) else 0
    let g34 : ℕ → ℂ := restrictedConv (Finset.Icc (lo 3) (hi 3)) (Finset.Icc (lo 4) (hi 4)) f₀ f₀
    let g2 : ℕ → ℂ := fun n => if n ∈ Finset.Icc (lo 2) (hi 2) then f₀ n else 0
    let g01 : ℕ → ℂ := restrictedConv (Finset.Icc (lo 0) (hi 0)) (Finset.Icc (lo 1) (hi 1)) f₀ f₀
    (∑ n ∈ subBox P K_g j, α_box n * w (∏ i : Fin 5, n i)) =
    ∑ k ∈ Finset.Ioc ⌊P 3 * P 4⌋₊ ⌊(2 : ℝ) ^ 2 * (P 3 * P 4)⌋₊,
      ∑ ℓ ∈ dyadicIoc (P 2),
        ∑ m ∈ Finset.Ioc ⌊P 0 * P 1⌋₊ ⌊(2 : ℝ) ^ 2 * (P 0 * P 1)⌋₊,
          g34 k * g2 ℓ * g01 m * w (k * ℓ * m) := by
  intro α_box f₀ g34 g2 g01
  have hSubBox :
      (∑ n ∈ subBox P K_g j, α_box n * w (∏ i : Fin 5, n i)) =
      ∑ p₃ ∈ Finset.Icc (lo 3) (hi 3), ∑ p₄ ∈ Finset.Icc (lo 4) (hi 4),
        ∑ p₂ ∈ Finset.Icc (lo 2) (hi 2),
          ∑ p₀ ∈ Finset.Icc (lo 0) (hi 0), ∑ p₁ ∈ Finset.Icc (lo 1) (hi 1),
            f₀ p₃ * f₀ p₄ * f₀ p₂ * f₀ p₀ * f₀ p₁ * w (p₃ * p₄ * p₂ * (p₀ * p₁)) := by
    let e : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) ≃ (Fin 5 → ℕ) :=
      { toFun := fun t => ![t.2.1, t.2.2, t.1.2, t.1.1.1, t.1.1.2]
        invFun := fun n => (((n 3, n 4), n 2), (n 0, n 1))
        left_inv := fun ⟨⟨⟨_, _⟩, _⟩, ⟨_, _⟩⟩ => rfl
        right_inv := fun n => by ext i; fin_cases i <;> rfl }
    symm
    have hFlat :
        (∑ p₃ ∈ Finset.Icc (lo 3) (hi 3), ∑ p₄ ∈ Finset.Icc (lo 4) (hi 4),
          ∑ p₂ ∈ Finset.Icc (lo 2) (hi 2),
            ∑ p₀ ∈ Finset.Icc (lo 0) (hi 0), ∑ p₁ ∈ Finset.Icc (lo 1) (hi 1),
              f₀ p₃ * f₀ p₄ * f₀ p₂ * f₀ p₀ * f₀ p₁ * w (p₃ * p₄ * p₂ * (p₀ * p₁))) =
        ∑ t ∈ (((Finset.Icc (lo 3) (hi 3) ×ˢ Finset.Icc (lo 4) (hi 4)) ×ˢ Finset.Icc (lo 2) (hi 2)) ×ˢ
            (Finset.Icc (lo 0) (hi 0) ×ˢ Finset.Icc (lo 1) (hi 1))),
          f₀ t.1.1.1 * f₀ t.1.1.2 * f₀ t.1.2 * f₀ t.2.1 * f₀ t.2.2 *
            w (t.1.1.1 * t.1.1.2 * t.1.2 * (t.2.1 * t.2.2)) := by
      symm
      rw [Finset.sum_product, Finset.sum_product, Finset.sum_product]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_product]
    rw [hFlat]
    refine Finset.sum_nbij e.toFun ?_ (fun _ _ _ _ h => e.injective h) ?_ ?_
    · intro t ht
      obtain ⟨h342, h01⟩ := Finset.mem_product.mp ht
      obtain ⟨h34, h2⟩ := Finset.mem_product.mp h342
      obtain ⟨h3, h4⟩ := Finset.mem_product.mp h34
      obtain ⟨h0, h1⟩ := Finset.mem_product.mp h01
      exact Fintype.mem_piFinset.mpr fun i => by rw [hIocEq i]; fin_cases i <;> assumption
    · intro n hn
      refine ⟨e.symm n, Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ?_, ?_⟩, Finset.mem_product.mpr ?_⟩, e.apply_symm_apply n⟩
      · exact ⟨by simpa [e, hIocEq 3] using Fintype.mem_piFinset.mp hn 3, by simpa [e, hIocEq 4] using Fintype.mem_piFinset.mp hn 4⟩
      · simpa [e, hIocEq 2] using Fintype.mem_piFinset.mp hn 2
      · exact ⟨by simpa [e, hIocEq 0] using Fintype.mem_piFinset.mp hn 0, by simpa [e, hIocEq 1] using Fintype.mem_piFinset.mp hn 1⟩
    · intro t ht
      obtain ⟨h342, h01⟩ := Finset.mem_product.mp ht
      obtain ⟨h34, h2⟩ := Finset.mem_product.mp h342
      obtain ⟨h3, h4⟩ := Finset.mem_product.mp h34
      obtain ⟨h0, h1⟩ := Finset.mem_product.mp h01
      simp only [e, Fin.prod_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, α_box, f₀]
      have hProdNat : t.1.1.1 * t.1.1.2 * t.1.2 * (t.2.1 * t.2.2) =
          t.2.1 * t.2.2 * t.1.2 * t.1.1.1 * t.1.1.2 := by ring
      rw [hProdNat]
      by_cases hAll : t.2.1.Prime ∧ t.2.2.Prime ∧ t.1.2.Prime ∧ t.1.1.1.Prime ∧ t.1.1.2.Prime
      · obtain ⟨hp0, hp1, hp2, hp3, hp4⟩ := hAll
        have hall : ∀ i : Fin 5, (![t.2.1, t.2.2, t.1.2, t.1.1.1, t.1.1.2] i).Prime := fun i => by fin_cases i <;> assumption
        simp [hall, hp0, hp1, hp2, hp3, hp4, hGtZ 0 _ h0, hGtZ 1 _ h1, hGtZ 2 _ h2, hGtZ 3 _ h3, hGtZ 4 _ h4]
      · have hnot : ¬ ∀ i : Fin 5, (![t.2.1, t.2.2, t.1.2, t.1.1.1, t.1.1.2] i).Prime := fun h => hAll ⟨h 0, h 1, h 2, h 3, h 4⟩
        simp only [hnot, ↓reduceIte, zero_mul]
        by_cases hp0 : t.2.1.Prime
        · by_cases hp1 : t.2.2.Prime
          · by_cases hp2 : t.1.2.Prime
            · by_cases hp3 : t.1.1.1.Prime
              · have hp4 : ¬ t.1.1.2.Prime := fun hp4 => hAll ⟨hp0, hp1, hp2, hp3, hp4⟩
                simp [hp4]
              · simp [hp3]
            · simp [hp2]
          · simp [hp1]
        · simp [hp0]
  rw [hSubBox]
  have hSub2 : Finset.Icc (lo 2) (hi 2) ⊆ dyadicIoc (P 2) := fun u hu =>
    Finset.mem_Ioc.mpr ⟨lt_of_lt_of_le (hLo 2) (Finset.mem_Icc.mp hu).1, (Finset.mem_Icc.mp hu).2.trans (hHi 2)⟩
  have hStep1 : ∀ p₃ p₄ p₂ : ℕ,
      (∑ p₀ ∈ Finset.Icc (lo 0) (hi 0), ∑ p₁ ∈ Finset.Icc (lo 1) (hi 1),
        f₀ p₃ * f₀ p₄ * f₀ p₂ * f₀ p₀ * f₀ p₁ * w (p₃ * p₄ * p₂ * (p₀ * p₁))) =
      ∑ m ∈ Finset.Ioc ⌊P 0 * P 1⌋₊ ⌊(2 : ℝ) ^ 2 * (P 0 * P 1)⌋₊,
        f₀ p₃ * f₀ p₄ * (f₀ p₂ * g01 m * w ((p₃ * p₄) * p₂ * m)) := fun p₃ p₄ p₂ => by
    have hC := sum_mul_eq_sum_restrictedConv (f₁ := f₀) (f₂ := f₀)
      (w := fun m => f₀ p₃ * f₀ p₄ * f₀ p₂ * w (p₃ * p₄ * p₂ * m)) (hMemPair 0 1)
    calc _ = ∑ p₀ ∈ Finset.Icc (lo 0) (hi 0), ∑ p₁ ∈ Finset.Icc (lo 1) (hi 1),
              f₀ p₀ * f₀ p₁ * (f₀ p₃ * f₀ p₄ * f₀ p₂ * w (p₃ * p₄ * p₂ * (p₀ * p₁))) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ m ∈ Finset.Ioc ⌊P 0 * P 1⌋₊ ⌊(2 : ℝ) ^ 2 * (P 0 * P 1)⌋₊,
            g01 m * (f₀ p₃ * f₀ p₄ * f₀ p₂ * w (p₃ * p₄ * p₂ * m)) := hC
      _ = _ := Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [hStep1]
  have hStep2 :
      (∑ p₃ ∈ Finset.Icc (lo 3) (hi 3), ∑ p₄ ∈ Finset.Icc (lo 4) (hi 4),
        ∑ p₂ ∈ Finset.Icc (lo 2) (hi 2), ∑ m ∈ Finset.Ioc ⌊P 0 * P 1⌋₊ ⌊(2 : ℝ) ^ 2 * (P 0 * P 1)⌋₊,
          f₀ p₃ * f₀ p₄ * (f₀ p₂ * g01 m * w ((p₃ * p₄) * p₂ * m))) =
      ∑ k ∈ Finset.Ioc ⌊P 3 * P 4⌋₊ ⌊(2 : ℝ) ^ 2 * (P 3 * P 4)⌋₊,
        ∑ p₂ ∈ Finset.Icc (lo 2) (hi 2), ∑ m ∈ Finset.Ioc ⌊P 0 * P 1⌋₊ ⌊(2 : ℝ) ^ 2 * (P 0 * P 1)⌋₊,
          g34 k * f₀ p₂ * g01 m * w (k * p₂ * m) := by
    have hC := sum_mul_eq_sum_restrictedConv (f₁ := f₀) (f₂ := f₀)
      (w := fun k => ∑ p₂ ∈ Finset.Icc (lo 2) (hi 2), ∑ m ∈ Finset.Ioc ⌊P 0 * P 1⌋₊ ⌊(2 : ℝ) ^ 2 * (P 0 * P 1)⌋₊,
        f₀ p₂ * g01 m * w (k * p₂ * m)) (hMemPair 3 4)
    calc _ = ∑ p₃ ∈ Finset.Icc (lo 3) (hi 3), ∑ p₄ ∈ Finset.Icc (lo 4) (hi 4),
              f₀ p₃ * f₀ p₄ * (∑ p₂ ∈ Finset.Icc (lo 2) (hi 2), ∑ m ∈ Finset.Ioc ⌊P 0 * P 1⌋₊ ⌊(2 : ℝ) ^ 2 * (P 0 * P 1)⌋₊,
                f₀ p₂ * g01 m * w ((p₃ * p₄) * p₂ * m)) := by
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_; rw [Finset.mul_sum]
      _ = ∑ k ∈ Finset.Ioc ⌊P 3 * P 4⌋₊ ⌊(2 : ℝ) ^ 2 * (P 3 * P 4)⌋₊,
            g34 k * (∑ p₂ ∈ Finset.Icc (lo 2) (hi 2), ∑ m ∈ Finset.Ioc ⌊P 0 * P 1⌋₊ ⌊(2 : ℝ) ^ 2 * (P 0 * P 1)⌋₊,
              f₀ p₂ * g01 m * w (k * p₂ * m)) := hC
      _ = _ := by
          refine Finset.sum_congr rfl fun _ _ => ?_; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ => ?_; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hStep2]
  refine Finset.sum_congr rfl fun k _ => ?_
  symm
  rw [← Finset.sum_subset hSub2]
  · exact Finset.sum_congr rfl fun ℓ hℓ => Finset.sum_congr rfl fun _ _ => by simp only [g2, hℓ, ↓reduceIte]
  · intro ℓ _ hℓNot; exact Finset.sum_eq_zero fun _ _ => by simp only [g2, hℓNot, ↓reduceIte, mul_zero, zero_mul]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private lemma fourPrimes_J4_branch2_geom
    {ε c₂ x : ℝ} {P : Fin 4 → ℝ}
    (hε : 0 < ε) (hc2Pos : 0 < c₂) (hx16 : 16 ≤ x)
    (hc5eps : max c₂ 1 ≤ x ^ (5 * internalEps ε))
    (hc42 : (max c₂ 1) ^ ((3 : ℝ) / 2) ≤ x ^ ((1 : ℝ) / 42))
    (hSort : ∀ i j : Fin 4, i ≤ j → P j ≤ P i)
    (hP1 : ∀ i : Fin 4, 1 ≤ P i)
    (hProd4Hi : P 0 * P 1 * P 2 * P 3 ≤ c₂ * x)
    (hP123gt : z3Param x ε < P 1 * P 2 * P 3)
    (hP03gt : z3Param x ε < P 0 * P 3) :
    let ε₁ := internalEps ε
    let K_base := min (P 0) (P 1 * P 2)
    P 0 ≤ x ^ ((3 : ℝ) / 7 + 8 * ε₁) ∧
    P 0 ≤ 2 * x ∧ P 1 * P 2 ≤ x ∧ P 1 ≤ 2 * x ∧ P 2 ≤ 2 * x ∧
    K_base * P 3 ≤ x ^ ((3 : ℝ) / 5 + 8 * ε₁) ∧
    K_base * P 3 ^ 4 ≤ x ^ ((26 : ℝ) / 21 + 18 * ε₁) := by
  intro ε₁ K_base
  obtain ⟨hε1Pos, hε1Le, _⟩ := internalEps_props hε
  have hxPos : 0 < x := by linarith only [hx16]
  have hMaxPos : 0 < max c₂ 1 := lt_of_lt_of_le zero_lt_one (le_max_right c₂ 1)
  have hC2le : c₂ ≤ x ^ (5 * ε₁) := (le_max_left _ _).trans hc5eps
  have hC2_35 : c₂ ^ ((3 : ℝ) / 5) ≤ x ^ (8 * ε₁) := by
    have h1 := Real.rpow_le_rpow hc2Pos.le ((le_max_left c₂ 1).trans hc5eps) (by norm_num : (0 : ℝ) ≤ 3 / 5)
    rw [← Real.rpow_mul hxPos.le] at h1
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Pos]))
  have hP0hi : P 0 ≤ x ^ ((3 : ℝ) / 7 + 8 * ε₁) := by
    have h1 : P 0 * x ^ ((4 : ℝ) / 7 - 3 * ε₁) ≤ x ^ ((3 : ℝ) / 7 + 8 * ε₁) * x ^ ((4 : ℝ) / 7 - 3 * ε₁) := by
      calc P 0 * x ^ ((4 : ℝ) / 7 - 3 * ε₁) ≤ P 0 * (P 1 * P 2 * P 3) :=
            mul_le_mul_of_nonneg_left hP123gt.le (by linarith only [hP1 0])
        _ = P 0 * P 1 * P 2 * P 3 := by ring
        _ ≤ c₂ * x := hProd4Hi
        _ ≤ x ^ (5 * ε₁) * x := mul_le_mul_of_nonneg_right hC2le hxPos.le
        _ = x ^ (5 * ε₁) * x ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = x ^ ((3 : ℝ) / 7 + 8 * ε₁) * x ^ ((4 : ℝ) / 7 - 3 * ε₁) := by
          rw [← Real.rpow_add hxPos, ← Real.rpow_add hxPos]; congr 1; ring
    exact le_of_mul_le_mul_right h1 (by positivity)
  have hP12hi : P 1 * P 2 ≤ c₂ * x ^ ((3 : ℝ) / 7 + 3 * ε₁) := by
    have h1 : (P 1 * P 2) * x ^ ((4 : ℝ) / 7 - 3 * ε₁) ≤ (c₂ * x ^ ((3 : ℝ) / 7 + 3 * ε₁)) * x ^ ((4 : ℝ) / 7 - 3 * ε₁) := by
      calc (P 1 * P 2) * x ^ ((4 : ℝ) / 7 - 3 * ε₁) ≤ (P 1 * P 2) * (P 0 * P 3) :=
            mul_le_mul_of_nonneg_left hP03gt.le (by nlinarith only [hP1 1, hP1 2])
        _ = P 0 * P 1 * P 2 * P 3 := by ring
        _ ≤ c₂ * x := hProd4Hi
        _ = (c₂ * x ^ ((3 : ℝ) / 7 + 3 * ε₁)) * x ^ ((4 : ℝ) / 7 - 3 * ε₁) := by
          rw [mul_assoc, ← Real.rpow_add hxPos, show (3 : ℝ) / 7 + 3 * ε₁ + (4 / 7 - 3 * ε₁) = 1 by ring, Real.rpow_one]
    exact le_of_mul_le_mul_right h1 (by positivity)
  have hP0le2x : P 0 ≤ 2 * x := by
    have h1 : P 0 ≤ x := hP0hi.trans ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (show (3 : ℝ) / 7 + 8 * ε₁ ≤ 1 by linarith only [hε1Le])).trans_eq (Real.rpow_one x))
    linarith only [h1, hxPos]
  have hP12leX : P 1 * P 2 ≤ x := by
    calc P 1 * P 2 ≤ x ^ (5 * ε₁) * x ^ ((3 : ℝ) / 7 + 3 * ε₁) :=
          hP12hi.trans (mul_le_mul_of_nonneg_right hC2le (by positivity))
      _ = x ^ ((3 : ℝ) / 7 + 8 * ε₁) := by rw [← Real.rpow_add hxPos]; congr 1; ring
      _ ≤ x := (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (show (3 : ℝ) / 7 + 8 * ε₁ ≤ 1 by linarith only [hε1Le])).trans_eq (Real.rpow_one x)
  have hP1le2x : P 1 ≤ 2 * x := ((by nlinarith only [hP1 1, hP1 2] : P 1 ≤ P 1 * P 2).trans hP12leX).trans (by linarith only [hxPos])
  have hP2le2x : P 2 ≤ 2 * x := ((by nlinarith only [hP1 1, hP1 2] : P 2 ≤ P 1 * P 2).trans hP12leX).trans (by linarith only [hxPos])
  have hP3sq : P 3 ^ 2 ≤ P 1 * P 2 := by
    have h31 : P 3 ≤ P 1 := hSort 1 3 (by decide)
    have h32 : P 3 ≤ P 2 := hSort 2 3 (by decide)
    nlinarith only [h31, h32, hP1 3]
  have hKL5 : K_base * P 3 ≤ x ^ ((3 : ℝ) / 5 + 8 * ε₁) := by
    have h5 : (K_base * P 3) ^ 5 ≤ (c₂ * x) ^ 3 := by
      have hK0 : K_base ≤ P 0 := min_le_left _ _
      have hK12 : K_base ≤ P 1 * P 2 := min_le_right _ _
      have hKnn : 0 ≤ K_base := le_min (by linarith only [hP1 0]) (by nlinarith only [hP1 1, hP1 2])
      have hStep1 : K_base ^ 5 ≤ P 0 ^ 3 * (P 1 * P 2) ^ 2 := by
        calc K_base ^ 5 = K_base ^ 3 * K_base ^ 2 := by ring
          _ ≤ P 0 ^ 3 * (P 1 * P 2) ^ 2 :=
            mul_le_mul (pow_le_pow_left₀ hKnn hK0 3) (pow_le_pow_left₀ hKnn hK12 2) (sq_nonneg _) (pow_nonneg (by linarith only [hP1 0]) 3)
      calc (K_base * P 3) ^ 5 = K_base ^ 5 * P 3 ^ 5 := mul_pow _ _ _
        _ ≤ (P 0 ^ 3 * (P 1 * P 2) ^ 2) * P 3 ^ 5 := mul_le_mul_of_nonneg_right hStep1 (pow_nonneg (by linarith only [hP1 3]) 5)
        _ = (P 0 ^ 3 * (P 1 * P 2) ^ 2 * P 3 ^ 3) * P 3 ^ 2 := by ring
        _ ≤ (P 0 ^ 3 * (P 1 * P 2) ^ 2 * P 3 ^ 3) * (P 1 * P 2) :=
          mul_le_mul_of_nonneg_left hP3sq (by have := hP1 0; have := hP1 1; have := hP1 2; have := hP1 3; positivity)
        _ = (P 0 * P 1 * P 2 * P 3) ^ 3 := by ring
        _ ≤ (c₂ * x) ^ 3 := pow_le_pow_left₀ (by have := hP1 0; have := hP1 1; have := hP1 2; have := hP1 3; positivity) hProd4Hi 3
    have hKbasePos : 0 ≤ K_base * P 3 := mul_nonneg (le_min (by linarith only [hP1 0]) (by nlinarith only [hP1 1, hP1 2])) (by linarith only [hP1 3])
    have hRt := Real.rpow_le_rpow (pow_nonneg hKbasePos 5) h5 (by norm_num : (0 : ℝ) ≤ 1 / 5)
    rw [← Real.rpow_natCast (K_base * P 3) 5, ← Real.rpow_mul hKbasePos,
      show ((5 : ℕ) : ℝ) * (1 / 5) = 1 by norm_num, Real.rpow_one,
      ← Real.rpow_natCast (c₂ * x) 3, ← Real.rpow_mul (by positivity),
      show ((3 : ℕ) : ℝ) * (1 / 5) = 3 / 5 by norm_num, Real.mul_rpow hc2Pos.le hxPos.le] at hRt
    calc K_base * P 3 ≤ c₂ ^ ((3 : ℝ) / 5) * x ^ ((3 : ℝ) / 5) := hRt
      _ ≤ x ^ (8 * ε₁) * x ^ ((3 : ℝ) / 5) := mul_le_mul_of_nonneg_right hC2_35 (by positivity)
      _ = x ^ ((3 : ℝ) / 5 + 8 * ε₁) := by rw [← Real.rpow_add hxPos]; congr 1; ring
  have hKL4 : K_base * P 3 ^ 4 ≤ x ^ ((26 : ℝ) / 21 + 18 * ε₁) := by
    have hP3_3 : P 3 ^ 3 ≤ (P 1 * P 2) ^ ((3 : ℝ) / 2) := by
      have h1 := Real.rpow_le_rpow (sq_nonneg (P 3)) hP3sq (by norm_num : (0 : ℝ) ≤ 3 / 2)
      rw [← Real.rpow_natCast (P 3) 2, ← Real.rpow_mul (by linarith only [hP1 3])] at h1
      simpa only [show ((2 : ℕ) : ℝ) * (3 / 2) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using h1
    have hRt12 : (P 1 * P 2) ^ ((1 : ℝ) / 2) ≤ (max c₂ 1) ^ ((1 : ℝ) / 2) * x ^ ((3 : ℝ) / 14 + (3 : ℝ) / 2 * ε₁) := by
      have hle : P 1 * P 2 ≤ max c₂ 1 * x ^ ((3 : ℝ) / 7 + 3 * ε₁) :=
        hP12hi.trans (mul_le_mul_of_nonneg_right (le_max_left c₂ 1) (by positivity))
      have h1 := Real.rpow_le_rpow (by nlinarith only [hP1 1, hP1 2]) hle (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [Real.mul_rpow (x := max c₂ 1) hMaxPos.le (by positivity), ← Real.rpow_mul hxPos.le] at h1
      exact h1.trans_eq (by congr 2; ring)
    have hP12pow : (P 1 * P 2) ^ ((3 : ℝ) / 2) = (P 1 * P 2) * (P 1 * P 2) ^ ((1 : ℝ) / 2) := by
      calc (P 1 * P 2) ^ ((3 : ℝ) / 2) = (P 1 * P 2) ^ ((1 : ℝ) + (1 : ℝ) / 2) := by norm_num
        _ = (P 1 * P 2) ^ (1 : ℝ) * (P 1 * P 2) ^ ((1 : ℝ) / 2) := Real.rpow_add (by nlinarith only [hP1 1, hP1 2]) _ _
        _ = (P 1 * P 2) * (P 1 * P 2) ^ ((1 : ℝ) / 2) := by rw [Real.rpow_one]
    have hC32 : (max c₂ 1) * (max c₂ 1) ^ ((1 : ℝ) / 2) = (max c₂ 1) ^ ((3 : ℝ) / 2) := by
      calc (max c₂ 1) * (max c₂ 1) ^ ((1 : ℝ) / 2) = (max c₂ 1) ^ (1 : ℝ) * (max c₂ 1) ^ ((1 : ℝ) / 2) := by rw [Real.rpow_one]
        _ = (max c₂ 1) ^ ((1 : ℝ) + (1 : ℝ) / 2) := (Real.rpow_add hMaxPos _ _).symm
        _ = (max c₂ 1) ^ ((3 : ℝ) / 2) := by norm_num
    calc K_base * P 3 ^ 4 ≤ P 0 * P 3 ^ 4 := mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ = (P 0 * P 3) * P 3 ^ 3 := by ring
      _ ≤ (P 0 * P 3) * (P 1 * P 2) ^ ((3 : ℝ) / 2) := mul_le_mul_of_nonneg_left hP3_3 (by nlinarith only [hP1 0, hP1 3])
      _ = (P 0 * P 1 * P 2 * P 3) * (P 1 * P 2) ^ ((1 : ℝ) / 2) := by rw [hP12pow]; ring
      _ ≤ (max c₂ 1 * x) * ((max c₂ 1) ^ ((1 : ℝ) / 2) * x ^ ((3 : ℝ) / 14 + (3 : ℝ) / 2 * ε₁)) :=
        mul_le_mul (hProd4Hi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hxPos.le)) hRt12
          (Real.rpow_nonneg (by nlinarith only [hP1 1, hP1 2]) _) (mul_nonneg hMaxPos.le hxPos.le)
      _ = (max c₂ 1) ^ ((3 : ℝ) / 2) * (x * x ^ ((3 : ℝ) / 14 + (3 : ℝ) / 2 * ε₁)) := by rw [← hC32]; ring
      _ ≤ x ^ ((1 : ℝ) / 42) * x ^ ((17 : ℝ) / 14 + (3 : ℝ) / 2 * ε₁) := by
        have hEq : x * x ^ ((3 : ℝ) / 14 + (3 : ℝ) / 2 * ε₁) = x ^ ((17 : ℝ) / 14 + (3 : ℝ) / 2 * ε₁) := by
          calc x * x ^ ((3 : ℝ) / 14 + (3 : ℝ) / 2 * ε₁)
                = x ^ (1 : ℝ) * x ^ ((3 : ℝ) / 14 + (3 : ℝ) / 2 * ε₁) := by rw [Real.rpow_one]
            _ = x ^ ((1 : ℝ) + ((3 : ℝ) / 14 + (3 : ℝ) / 2 * ε₁)) := (Real.rpow_add hxPos _ _).symm
            _ = x ^ ((17 : ℝ) / 14 + (3 : ℝ) / 2 * ε₁) := by congr 1; ring
        rw [hEq]; exact mul_le_mul_of_nonneg_right hc42 (by positivity)
      _ = x ^ ((26 : ℝ) / 21 + (3 : ℝ) / 2 * ε₁) := by rw [← Real.rpow_add hxPos]; congr 1; ring
      _ ≤ x ^ ((26 : ℝ) / 21 + 18 * ε₁) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Pos])
  exact ⟨hP0hi, hP0le2x, hP12leX, hP1le2x, hP2le2x, hKL5, hKL4⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private lemma fourPrimes_J5_branch2_geom
    {ε c₂ x : ℝ} {P : Fin 5 → ℝ}
    (hε : 0 < ε) (hx16 : 16 ≤ x)
    (hc17 : max c₂ 1 < x ^ ((1 : ℝ) / 7))
    (hc43 : (max c₂ 1) ^ ((4 : ℝ) / 3) ≤ x ^ (8 * internalEps ε))
    (hSort : ∀ i j : Fin 5, i ≤ j → P j ≤ P i)
    (hP17 : ∀ i : Fin 5, x ^ ((1 : ℝ) / 7) ≤ P i)
    (hP1 : ∀ i : Fin 5, 1 ≤ P i)
    (hProd5Hi : P 0 * P 1 * P 2 * P 3 * P 4 ≤ c₂ * x) :
    let ε₁ := internalEps ε
    P 2 ≤ P 3 * P 4 ∧
    P 3 * P 4 ≤ x ^ ((3 : ℝ) / 7 + 8 * ε₁) ∧
    (P 3 * P 4) * P 2 ≤ x ^ ((3 : ℝ) / 5 + 8 * ε₁) ∧
    (P 3 * P 4) * P 2 ^ 4 ≤ x ^ ((26 : ℝ) / 21 + 18 * ε₁) ∧
    P 3 * P 4 ≤ x ∧ P 3 ≤ 2 * x ∧ P 4 ≤ 2 * x := by
  intro ε₁
  obtain ⟨hε1Pos, hε1Le, _⟩ := internalEps_props hε
  have hxPos : 0 < x := by linarith only [hx16]
  have hMaxPos : 0 < max c₂ 1 := lt_of_lt_of_le zero_lt_one (le_max_right c₂ 1)
  have hC2m : c₂ ≤ max c₂ 1 := le_max_left _ _
  have hC2_25 : (max c₂ 1) ^ ((2 : ℝ) / 5) ≤ x ^ (8 * ε₁) :=
    (Real.rpow_le_rpow_of_exponent_le (le_max_right c₂ 1) (by norm_num : (2 : ℝ) / 5 ≤ 4 / 3)).trans hc43
  have hC2_35 : (max c₂ 1) ^ ((3 : ℝ) / 5) ≤ x ^ (8 * ε₁) :=
    (Real.rpow_le_rpow_of_exponent_le (le_max_right c₂ 1) (by norm_num : (3 : ℝ) / 5 ≤ 4 / 3)).trans hc43
  have hP2le34 : P 2 ≤ P 3 * P 4 := by
    by_contra hgt; push Not at hgt
    have h20 : P 2 ≤ P 0 := hSort 0 2 (by decide)
    have h21 : P 2 ≤ P 1 := hSort 1 2 (by decide)
    have h34ge : x ^ ((2 : ℝ) / 7) ≤ P 3 * P 4 := by
      calc x ^ ((2 : ℝ) / 7) = x ^ ((1 : ℝ) / 7) * x ^ ((1 : ℝ) / 7) := by rw [← Real.rpow_add hxPos]; norm_num
        _ ≤ P 3 * P 4 := mul_le_mul (hP17 3) (hP17 4) (by positivity) (by linarith only [hP1 3])
    have hLow : x ^ ((8 : ℝ) / 7) < P 0 * P 1 * P 2 * P 3 * P 4 := by
      have h34pos : 0 < P 3 * P 4 := by nlinarith only [hP1 3, hP1 4]
      have h4pow : (P 3 * P 4) ^ 4 < P 0 * P 1 * P 2 * (P 3 * P 4) := by
        have h1 : (P 3 * P 4) ^ 3 < P 0 * P 1 * P 2 := by
          have hA' : P 3 * P 4 < P 0 := hgt.trans_le h20
          have hB' : P 3 * P 4 < P 1 := hgt.trans_le h21
          have hAB : (P 3 * P 4) * (P 3 * P 4) < P 0 * P 1 := mul_lt_mul'' hA' hB' h34pos.le h34pos.le
          have hABC := mul_lt_mul'' hAB hgt (by positivity) h34pos.le
          linarith only [hABC, show (P 3 * P 4) * (P 3 * P 4) * (P 3 * P 4) = (P 3 * P 4) ^ 3 by ring]
        nlinarith only [h1, h34pos, show (P 3 * P 4) ^ 4 = (P 3 * P 4) ^ 3 * (P 3 * P 4) by ring]
      have h87 : x ^ ((8 : ℝ) / 7) ≤ (P 3 * P 4) ^ 4 := by
        have h1 := pow_le_pow_left₀ (by positivity) h34ge 4
        rw [← Real.rpow_natCast, ← Real.rpow_mul hxPos.le] at h1
        simpa only [show (2 : ℝ) / 7 * ((4 : ℕ) : ℝ) = 8 / 7 by norm_num] using h1
      linarith only [h87, h4pow, show P 0 * P 1 * P 2 * (P 3 * P 4) = P 0 * P 1 * P 2 * P 3 * P 4 by ring]
    have hHigh : P 0 * P 1 * P 2 * P 3 * P 4 < x ^ ((8 : ℝ) / 7) := by
      calc P 0 * P 1 * P 2 * P 3 * P 4 ≤ max c₂ 1 * x := hProd5Hi.trans (mul_le_mul_of_nonneg_right hC2m hxPos.le)
        _ < x ^ ((1 : ℝ) / 7) * x := mul_lt_mul_of_pos_right hc17 hxPos
        _ = x ^ ((1 : ℝ) / 7) * x ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = x ^ ((8 : ℝ) / 7) := by rw [← Real.rpow_add hxPos]; congr 1; norm_num
    linarith only [hLow, hHigh]
  have hP34hi : P 3 * P 4 ≤ x ^ ((3 : ℝ) / 7 + 8 * ε₁) := by
    have h5 : (P 3 * P 4) ^ 5 ≤ (max c₂ 1 * x) ^ 2 := by
      have h30 : P 3 ≤ P 0 := hSort 0 3 (by decide)
      have h31 : P 3 ≤ P 1 := hSort 1 3 (by decide)
      have h32 : P 3 ≤ P 2 := hSort 2 3 (by decide)
      have h40 : P 4 ≤ P 0 := hSort 0 4 (by decide)
      have h41 : P 4 ≤ P 1 := hSort 1 4 (by decide)
      have h42 : P 4 ≤ P 2 := hSort 2 4 (by decide)
      have h34_3 : (P 3 * P 4) ^ 3 ≤ (P 0 * P 1 * P 2) ^ 2 := by
        have h1 : P 3 * P 4 ≤ P 0 ^ 2 := by rw [sq]; exact mul_le_mul h30 h40 (by linarith only [hP1 4]) (by linarith only [hP1 0])
        have h2 : P 3 * P 4 ≤ P 1 ^ 2 := by rw [sq]; exact mul_le_mul h31 h41 (by linarith only [hP1 4]) (by linarith only [hP1 1])
        have h3 : P 3 * P 4 ≤ P 2 ^ 2 := by rw [sq]; exact mul_le_mul h32 h42 (by linarith only [hP1 4]) (by linarith only [hP1 2])
        have h12 := mul_le_mul h1 h2 (by nlinarith only [hP1 3, hP1 4]) (sq_nonneg _)
        have h123 := mul_le_mul h12 h3 (by nlinarith only [hP1 3, hP1 4]) (by positivity)
        linarith only [h123, show (P 3 * P 4) * (P 3 * P 4) * (P 3 * P 4) = (P 3 * P 4) ^ 3 by ring,
          show P 0 ^ 2 * P 1 ^ 2 * P 2 ^ 2 = (P 0 * P 1 * P 2) ^ 2 by ring]
      calc (P 3 * P 4) ^ 5 = (P 3 * P 4) ^ 3 * (P 3 * P 4) ^ 2 := by ring
        _ ≤ (P 0 * P 1 * P 2) ^ 2 * (P 3 * P 4) ^ 2 := mul_le_mul_of_nonneg_right h34_3 (sq_nonneg _)
        _ = (P 0 * P 1 * P 2 * P 3 * P 4) ^ 2 := by ring
        _ ≤ (max c₂ 1 * x) ^ 2 :=
          pow_le_pow_left₀ (by have := hP1 0; have := hP1 1; have := hP1 2; have := hP1 3; have := hP1 4; positivity)
            (hProd5Hi.trans (mul_le_mul_of_nonneg_right hC2m hxPos.le)) 2
    have hRt := Real.rpow_le_rpow (pow_nonneg (by nlinarith only [hP1 3, hP1 4]) 5) h5 (by norm_num : (0 : ℝ) ≤ 1 / 5)
    rw [← Real.rpow_natCast (P 3 * P 4) 5, ← Real.rpow_mul (by nlinarith only [hP1 3, hP1 4]),
      show ((5 : ℕ) : ℝ) * (1 / 5) = 1 by norm_num, Real.rpow_one,
      ← Real.rpow_natCast (max c₂ 1 * x) 2, ← Real.rpow_mul (mul_nonneg hMaxPos.le hxPos.le),
      show ((2 : ℕ) : ℝ) * (1 / 5) = 2 / 5 by norm_num, Real.mul_rpow hMaxPos.le hxPos.le] at hRt
    calc P 3 * P 4 ≤ (max c₂ 1) ^ ((2 : ℝ) / 5) * x ^ ((2 : ℝ) / 5) := hRt
      _ ≤ x ^ (8 * ε₁) * x ^ ((3 : ℝ) / 7) :=
        mul_le_mul hC2_25 (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by norm_num)) (by positivity) (by positivity)
      _ = x ^ ((3 : ℝ) / 7 + 8 * ε₁) := by rw [← Real.rpow_add hxPos]; congr 1; ring
  have hP234hi : (P 3 * P 4) * P 2 ≤ x ^ ((3 : ℝ) / 5 + 8 * ε₁) := by
    have h5 : ((P 3 * P 4) * P 2) ^ 5 ≤ (max c₂ 1 * x) ^ 3 := by
      have h20 : P 2 ≤ P 0 := hSort 0 2 (by decide)
      have h30 : P 3 ≤ P 0 := hSort 0 3 (by decide)
      have h40 : P 4 ≤ P 0 := hSort 0 4 (by decide)
      have h21 : P 2 ≤ P 1 := hSort 1 2 (by decide)
      have h31 : P 3 ≤ P 1 := hSort 1 3 (by decide)
      have h41 : P 4 ≤ P 1 := hSort 1 4 (by decide)
      have hSq : (P 2 * P 3 * P 4) ^ 2 ≤ (P 0 * P 1) ^ 3 := by
        have hA' : P 2 * P 3 * P 4 ≤ P 0 ^ 3 := by
          have h1 := mul_le_mul h20 h30 (by linarith only [hP1 3]) (by linarith only [hP1 0])
          have h2 := mul_le_mul h1 h40 (by linarith only [hP1 4]) (by nlinarith only [hP1 0])
          linarith only [h2, show P 0 * P 0 * P 0 = P 0 ^ 3 by ring]
        have hB' : P 2 * P 3 * P 4 ≤ P 1 ^ 3 := by
          have h1 := mul_le_mul h21 h31 (by linarith only [hP1 3]) (by linarith only [hP1 1])
          have h2 := mul_le_mul h1 h41 (by linarith only [hP1 4]) (by nlinarith only [hP1 1])
          linarith only [h2, show P 1 * P 1 * P 1 = P 1 ^ 3 by ring]
        have hAB := mul_le_mul hA' hB' (by have := hP1 2; have := hP1 3; have := hP1 4; positivity) (pow_nonneg (by linarith only [hP1 0]) 3)
        linarith only [hAB, show (P 2 * P 3 * P 4) * (P 2 * P 3 * P 4) = (P 2 * P 3 * P 4) ^ 2 by ring,
          show P 0 ^ 3 * P 1 ^ 3 = (P 0 * P 1) ^ 3 by ring]
      calc ((P 3 * P 4) * P 2) ^ 5 = (P 2 * P 3 * P 4) ^ 2 * (P 2 * P 3 * P 4) ^ 3 := by ring
        _ ≤ (P 0 * P 1) ^ 3 * (P 2 * P 3 * P 4) ^ 3 := mul_le_mul_of_nonneg_right hSq (by have := hP1 2; have := hP1 3; have := hP1 4; positivity)
        _ = (P 0 * P 1 * P 2 * P 3 * P 4) ^ 3 := by ring
        _ ≤ (max c₂ 1 * x) ^ 3 :=
          pow_le_pow_left₀ (by have := hP1 0; have := hP1 1; have := hP1 2; have := hP1 3; have := hP1 4; positivity)
            (hProd5Hi.trans (mul_le_mul_of_nonneg_right hC2m hxPos.le)) 3
    have hRt := Real.rpow_le_rpow (pow_nonneg (by have := hP1 2; have := hP1 3; have := hP1 4; positivity) 5) h5 (by norm_num : (0 : ℝ) ≤ 1 / 5)
    rw [← Real.rpow_natCast ((P 3 * P 4) * P 2) 5, ← Real.rpow_mul (by have := hP1 2; have := hP1 3; have := hP1 4; positivity),
      show ((5 : ℕ) : ℝ) * (1 / 5) = 1 by norm_num, Real.rpow_one,
      ← Real.rpow_natCast (max c₂ 1 * x) 3, ← Real.rpow_mul (mul_nonneg hMaxPos.le hxPos.le),
      show ((3 : ℕ) : ℝ) * (1 / 5) = 3 / 5 by norm_num, Real.mul_rpow hMaxPos.le hxPos.le] at hRt
    calc (P 3 * P 4) * P 2 ≤ (max c₂ 1) ^ ((3 : ℝ) / 5) * x ^ ((3 : ℝ) / 5) := hRt
      _ ≤ x ^ (8 * ε₁) * x ^ ((3 : ℝ) / 5) := mul_le_mul_of_nonneg_right hC2_35 (by positivity)
      _ = x ^ ((3 : ℝ) / 5 + 8 * ε₁) := by rw [← Real.rpow_add hxPos]; congr 1; ring
  have hKL4 : (P 3 * P 4) * P 2 ^ 4 ≤ x ^ ((26 : ℝ) / 21 + 18 * ε₁) := by
    have h3 : ((P 3 * P 4) * P 2 ^ 4) ^ 3 ≤ (max c₂ 1) ^ 4 * x ^ ((26 : ℝ) / 7) := by
      have h20 : P 2 ≤ P 0 := hSort 0 2 (by decide)
      have h21 : P 2 ≤ P 1 := hSort 1 2 (by decide)
      have h34ge : x ^ ((2 : ℝ) / 7) ≤ P 3 * P 4 := by
        calc x ^ ((2 : ℝ) / 7) = x ^ ((1 : ℝ) / 7) * x ^ ((1 : ℝ) / 7) := by rw [← Real.rpow_add hxPos]; norm_num
          _ ≤ P 3 * P 4 := mul_le_mul (hP17 3) (hP17 4) (by positivity) (by linarith only [hP1 3])
      have hMul : ((P 3 * P 4) * P 2 ^ 4) ^ 3 * x ^ ((2 : ℝ) / 7) ≤
          ((max c₂ 1) ^ 4 * x ^ ((26 : ℝ) / 7)) * x ^ ((2 : ℝ) / 7) := by
        calc ((P 3 * P 4) * P 2 ^ 4) ^ 3 * x ^ ((2 : ℝ) / 7)
              ≤ ((P 3 * P 4) * P 2 ^ 4) ^ 3 * (P 3 * P 4) :=
                mul_le_mul_of_nonneg_left h34ge (by have := hP1 2; have := hP1 3; have := hP1 4; positivity)
          _ = P 2 ^ 4 * P 2 ^ 4 * (P 2 ^ 4 * (P 3 * P 4) ^ 4) := by ring
          _ ≤ P 0 ^ 4 * P 1 ^ 4 * (P 2 ^ 4 * (P 3 * P 4) ^ 4) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (pow_le_pow_left₀ (by linarith only [hP1 2]) h20 4) (pow_le_pow_left₀ (by linarith only [hP1 2]) h21 4)
                (by positivity) (by positivity)) (by have := hP1 2; have := hP1 3; have := hP1 4; positivity)
          _ = (P 0 * P 1 * P 2 * P 3 * P 4) ^ 4 := by ring
          _ ≤ (max c₂ 1 * x) ^ 4 :=
            pow_le_pow_left₀ (by have := hP1 0; have := hP1 1; have := hP1 2; have := hP1 3; have := hP1 4; positivity)
              (hProd5Hi.trans (mul_le_mul_of_nonneg_right hC2m hxPos.le)) 4
          _ = (max c₂ 1) ^ 4 * x ^ (4 : ℝ) := by rw [mul_pow, ← Real.rpow_natCast]; norm_num
          _ = ((max c₂ 1) ^ 4 * x ^ ((26 : ℝ) / 7)) * x ^ ((2 : ℝ) / 7) := by
            rw [mul_assoc, ← Real.rpow_add hxPos]; congr 2; norm_num
      exact le_of_mul_le_mul_right hMul (by positivity)
    have hRt := Real.rpow_le_rpow (pow_nonneg (by have := hP1 2; have := hP1 3; have := hP1 4; positivity) 3) h3 (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_natCast ((P 3 * P 4) * P 2 ^ 4) 3, ← Real.rpow_mul (by have := hP1 2; have := hP1 3; have := hP1 4; positivity),
      show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one,
      Real.mul_rpow (pow_nonneg hMaxPos.le 4) (by positivity), ← Real.rpow_natCast (max c₂ 1) 4,
      ← Real.rpow_mul hMaxPos.le, ← Real.rpow_mul hxPos.le,
      show ((4 : ℕ) : ℝ) * (1 / 3) = 4 / 3 by norm_num,
      show (26 : ℝ) / 7 * (1 / 3) = 26 / 21 by norm_num] at hRt
    calc (P 3 * P 4) * P 2 ^ 4 ≤ (max c₂ 1) ^ ((4 : ℝ) / 3) * x ^ ((26 : ℝ) / 21) := hRt
      _ ≤ x ^ (8 * ε₁) * x ^ ((26 : ℝ) / 21) := mul_le_mul_of_nonneg_right hc43 (by positivity)
      _ = x ^ ((26 : ℝ) / 21 + 8 * ε₁) := by rw [← Real.rpow_add hxPos]; congr 1; ring
      _ ≤ x ^ ((26 : ℝ) / 21 + 18 * ε₁) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Pos])
  have hP34leX : P 3 * P 4 ≤ x :=
    hP34hi.trans ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (show (3 : ℝ) / 7 + 8 * ε₁ ≤ 1 by linarith only [hε1Le])).trans_eq (Real.rpow_one x))
  have hP3le2x : P 3 ≤ 2 * x := ((by nlinarith only [hP1 3, hP1 4] : P 3 ≤ P 3 * P 4).trans hP34leX).trans (by linarith only [hxPos])
  have hP4le2x : P 4 ≤ 2 * x := ((by nlinarith only [hP1 3, hP1 4] : P 4 ≤ P 3 * P 4).trans hP34leX).trans (by linarith only [hxPos])
  exact ⟨hP2le34, hP34hi, hP234hi, hKL4, hP34leX, hP3le2x, hP4le2x⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma fourPrimes_J4_branch2_le

    {a : ℤ} (ha : a ≠ 0) (W_max : ℕ) {ε A c₁ c₂ : ℝ}
    (hε : 0 < ε) (hA : 0 < A) (hc1 : 0 < c₁) (hc12 : c₁ ≤ c₂) :
    ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, 16 ≤ x₀ ∧
      ∀ (x Q₁ Q₂ : ℝ) (P : Fin 4 → ℝ) (constraints : List (MonomialConstraint 4)),
        x₀ ≤ x →
        MaynardModuliRegion x ε Q₁ Q₂ →
        x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂ →
        (∀ i j : Fin 4, i ≤ j → P j ≤ P i) →
        (∀ i : Fin 4, z1Param x ε ≤ P i) →
        c₁ * x ≤ (∏ i : Fin 4, P i) → (∏ i : Fin 4, P i) ≤ c₂ * x →
        z3Param x ε < P 1 * P 2 * P 3 →
        z3Param x ε < P 0 * P 3 →
        (constraints.map MonomialConstraint.sepWidth).sum ≤ W_max →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ n ∈ (dyadicBox P).filter (fun n => (∀ i : Fin 4, (n i).Prime) ∧ ∀ c ∈ constraints, c.holds n),
              apWeightC a (q₁ * q₂) (∏ i : Fin 4, n i)‖ ≤
          C * x / (Real.log x) ^ A := by
  let ε₁ : ℝ := internalEps ε
  obtain ⟨hε1Pos, hε1Le, _⟩ := internalEps_props hε
  let C_K : ℕ := ⌈2 * A + (2 : ℝ) ^ (4 * 0 + 2 * 4) + 300⌉₊
  obtain ⟨C_err, hCerrPos, x_sep, hxSep16, hSep⟩ :=
    separation_monomial_apC (r := 4) 0 W_max a A c₂ hA (lt_of_lt_of_le hc1 hc12)
  let A_box : ℝ := A + ((4 * C_K : ℕ) : ℝ)
  have hAboxPos : 0 < A_box := by dsimp [A_box]; positivity
  obtain ⟨C_sw_p, hCswP, hSWp⟩ := siegelWalfiszSubinterval_prime (by norm_num : (0 : ℝ) < 1 / 7)
  obtain ⟨C_sw_c, hCswC, hSWc⟩ := siegelWalfiszSubinterval_convolve (ε := (1 : ℝ) / 7) (B₁ := 1) (B₂ := 0) (c₂ := 1)
    (by norm_num) (by norm_num) le_rfl (by norm_num) (fun A' _ => hCswP A')
  let C_sw_tot : ℝ → ℝ := fun A' => max (C_sw_p A') (C_sw_c A')
  obtain ⟨C_b2, hCb2Pos, hB2⟩ :=
    q1q2_combined_branch2_box_le ha hε hAboxPos (by norm_num : (1 : ℝ) ≤ 2) hc1 hc12 (C_SW := C_sw_tot)
  have hEv : ∀ᶠ x : ℝ in atTop,
      z0Param x < x ^ ((1 : ℝ) / 7) ∧
      (3 : ℝ) ≤ x ^ ((1 : ℝ) / 7) ∧
      (Real.log x) ^ C_K ≤ x ^ ((1 : ℝ) / 7) ∧
      max c₂ 1 ≤ x ^ (5 * ε₁) ∧
      (max c₂ 1) ^ ((3 : ℝ) / 2) ≤ x ^ ((1 : ℝ) / 42) := by
    have hLL := (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop (3 : ℝ)
    have hLog : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ C_K ≤ x ^ ((1 : ℝ) / 7) := by
      have ho := (isLittleO_log_rpow_rpow_atTop (C_K : ℝ) (by norm_num : (0 : ℝ) < 1 / 7)).bound (by norm_num : (0 : ℝ) < 1)
      filter_upwards [ho, eventually_ge_atTop (16 : ℝ)] with x hx hx16
      have hlogPos : 0 < Real.log x := Real.log_pos (by linarith)
      simpa only [Real.norm_eq_abs, Real.rpow_natCast, abs_of_nonneg (pow_nonneg hlogPos.le C_K),
        abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) _), one_mul] using hx
    have h3 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 7)).eventually_ge_atTop (3 : ℝ)
    have hc := (tendsto_rpow_atTop (by positivity : 0 < 5 * ε₁)).eventually_ge_atTop (max c₂ 1)
    have h42 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 42)).eventually_ge_atTop ((max c₂ 1) ^ ((3 : ℝ) / 2))
    filter_upwards [hLL, hLog, h3, hc, h42, eventually_ge_atTop (16 : ℝ)] with x hll hlg h3x hcx h42x hx16
    refine ⟨?_, h3x, hlg, hcx, h42x⟩
    dsimp [z0Param]
    refine Real.rpow_lt_rpow_of_exponent_lt (by linarith) ?_
    have hpow : (27 : ℝ) ≤ (Real.log (Real.log x)) ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) hll 3; norm_num at this; exact this
    rw [div_lt_iff₀ (by linarith)]; linarith
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.mp hEv
  let x₀ : ℝ := max (max x_sep 16) x₁
  refine ⟨C_err + C_b2, by positivity, x₀, hxSep16.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro x Q₁ Q₂ P constraints hx0 hReg hQlo hSort hPz hProdLo hProdHi hP123gt hP03gt hWsum
  have hxSep : x_sep ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans hx0)
  have hxB2 : 16 ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans hx0)
  have hx16 : 16 ≤ x := hxSep16.trans hxSep
  obtain ⟨hzLt, h3_17, hLogCK, hc5eps, hc42⟩ := hx₁ x ((le_max_right _ _).trans hx0)
  have hxPos : 0 < x := by linarith only [hx16]
  have hc2Pos : 0 < c₂ := lt_of_lt_of_le hc1 hc12
  have hMaxPos : 0 < max c₂ 1 := lt_of_lt_of_le zero_lt_one (le_max_right c₂ 1)
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
  have hP17 : ∀ i : Fin 4, x ^ ((1 : ℝ) / 7) ≤ P i := fun i =>
    (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Pos])).trans (hPz i)
  have hP1 : ∀ i : Fin 4, 1 ≤ P i := fun i => (Real.one_le_rpow (by linarith) (by norm_num)).trans (hP17 i)
  have hP3ge : ∀ i : Fin 4, 3 ≤ P i := fun i => h3_17.trans (hP17 i)
  have hProdEq : (∏ i : Fin 4, P i) = P 0 * P 1 * P 2 * P 3 := by simp [Fin.prod_univ_four, mul_assoc]
  have hProd4Lo : c₁ * x ≤ P 0 * P 1 * P 2 * P 3 := hProdEq ▸ hProdLo
  have hProd4Hi : P 0 * P 1 * P 2 * P 3 ≤ c₂ * x := hProdEq ▸ hProdHi
  let K_base : ℝ := min (P 0) (P 1 * P 2)
  obtain ⟨hP0hi, hP0le2x, hP12leX, hP1le2x, hP2le2x, hKL5, hKL4⟩ :=
    fourPrimes_J4_branch2_geom hε hc2Pos hx16 hc5eps hc42 hSort hP1 hProd4Hi hP123gt hP03gt

  let α_box : (Fin 4 → ℕ) → ℂ := fun n => if ∀ i : Fin 4, (n i).Prime then (1 : ℂ) else 0
  have hQ34 : Q₁ * Q₂ ≤ x ^ ((3 : ℝ) / 4) :=
    (maynardModuliRegion_smallTypeII_bounds hx16 hReg).1.le.trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  have hPivot : ∀ c ∈ constraints, (⌊(Real.log x) ^ C_K⌋₊ : ℝ) ≤ P c.pivot := fun c _ =>
    (Nat.floor_le (by positivity)).trans (hLogCK.trans (hP17 c.pivot))
  have hαBd : ∀ n ∈ dyadicBox P, ‖α_box n‖ ≤ ((∏ i : Fin 4, n i).divisors.card : ℝ) ^ (0 : ℕ) := fun _ _ => by
    simp only [pow_zero, α_box]; split_ifs <;> simp
  have hSumEq : ∀ q : ℕ,
      (∑ n ∈ (dyadicBox P).filter (fun n => (∀ i : Fin 4, (n i).Prime) ∧ ∀ c ∈ constraints, c.holds n),
        apWeightC a q (∏ i : Fin 4, n i)) =
      ∑ n ∈ (dyadicBox P).filter (fun n => ∀ c ∈ constraints, c.holds n),
        α_box n * apWeightC a q (∏ i : Fin 4, n i) := fun q => by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp [α_box]; by_cases hP : ∀ i : Fin 4, (n i).Prime <;> by_cases hC : ∀ c ∈ constraints, c.holds n <;> simp [hP, hC]
  simp_rw [hSumEq]
  refine (hSep x Q₁ Q₂ P constraints α_box hxSep hReg.1 hReg.2.1 hQ34 hP1 hProdHi hWsum hPivot hαBd).trans ?_
  let K_g : ℕ := ⌊(Real.log x) ^ C_K⌋₊
  have hKg1 : 1 ≤ K_g := Nat.le_floor (one_le_pow₀ (by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]))
  let f₀ : ℕ → ℂ := fun n => if n.Prime ∧ z0Param x < (n : ℝ) then (1 : ℂ) else 0
  have hDivF0 : DivisorBounded 0 f₀ := fun _ _ => by simp only [Real.rpow_zero, f₀]; split_ifs <;> simp
  have hDivF1 : DivisorBounded 1 f₀ := typeII_divisorBounded_mono (by norm_num : (0 : ℝ) ≤ 1) hDivF0
  have hDivF2 : DivisorBounded 2 f₀ := typeII_divisorBounded_mono (by norm_num : (0 : ℝ) ≤ 2) hDivF0
  have hRoughF0 : RoughSupported (z0Param x) f₀ := fun n hne => by
    have hcond : n.Prime ∧ z0Param x < (n : ℝ) := by by_contra h; exact hne (by simp [f₀, h])
    intro p hp hdvd; rw [(Nat.prime_dvd_prime_iff_eq hp hcond.1).mp hdvd]; exact hcond.2
  have hEachJ : ∀ j ∈ (Fintype.piFinset fun _ : Fin 4 => Finset.range K_g).filter
        (fun j => ∀ n ∈ subBox P K_g j, ∀ c ∈ constraints, c.holds n),
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ n ∈ subBox P K_g j, α_box n * apWeightC a (q₁ * q₂) (∏ i : Fin 4, n i)‖) ≤
      C_b2 * x / (Real.log x) ^ A_box := by
    intro j hj
    have hjG := (Finset.mem_filter.mp hj).1
    let lo : Fin 4 → ℕ := fun i => ⌊P i⌋₊ + j i * (⌊2 * P i⌋₊ - ⌊P i⌋₊) / K_g + 1
    let hi : Fin 4 → ℕ := fun i => ⌊P i⌋₊ + (j i + 1) * (⌊2 * P i⌋₊ - ⌊P i⌋₊) / K_g
    have hIocEq : ∀ i : Fin 4, subIoc ⌊P i⌋₊ ⌊2 * P i⌋₊ K_g (j i) = Finset.Icc (lo i) (hi i) := fun i => by
      ext u; simp only [subIoc, lo, hi, Finset.mem_Ioc, Finset.mem_Icc]; omega
    have hLo : ∀ i : Fin 4, ⌊P i⌋₊ < lo i := fun i => Nat.lt_succ_of_le (Nat.le_add_right _ _)
    have hHi : ∀ i : Fin 4, hi i ≤ ⌊2 * P i⌋₊ := fun i => by
      have hji : j i < K_g := Finset.mem_range.mp (Fintype.mem_piFinset.mp hjG i)
      have h1 : (j i + 1) * (⌊2 * P i⌋₊ - ⌊P i⌋₊) / K_g ≤ ⌊2 * P i⌋₊ - ⌊P i⌋₊ :=
        (Nat.div_le_div_right (Nat.mul_le_mul_right _ hji)).trans_eq (Nat.mul_div_cancel_left _ (by omega))
      have h2 : ⌊P i⌋₊ ≤ ⌊2 * P i⌋₊ := Nat.floor_mono (by linarith [hP1 i])
      dsimp [hi]; omega
    let g0 : ℕ → ℂ := fun n => if n ∈ Finset.Icc (lo 0) (hi 0) then f₀ n else 0
    let g3 : ℕ → ℂ := fun n => if n ∈ Finset.Icc (lo 3) (hi 3) then f₀ n else 0
    let g12 : ℕ → ℂ := restrictedConv (Finset.Icc (lo 1) (hi 1)) (Finset.Icc (lo 2) (hi 2)) f₀ f₀
    have hDivG0 : DivisorBounded 2 g0 := fun n hn => by
      dsimp [g0]; split_ifs
      · exact hDivF2 n hn
      · rw [norm_zero]; positivity
    have hDivG3 : DivisorBounded 2 g3 := fun n hn => by
      dsimp [g3]; split_ifs
      · exact hDivF2 n hn
      · rw [norm_zero]; positivity
    have hDivG12 : DivisorBounded 2 g12 :=
      typeII_divisorBounded_mono (by norm_num : (0 : ℝ) + 0 + 1 ≤ 2)
        (divisorBounded_restrictedConv (I₁ := Finset.Icc (lo 1) (hi 1)) (I₂ := Finset.Icc (lo 2) (hi 2))
          le_rfl le_rfl (fun u hu => by have := (Finset.mem_Icc.mp hu).1; have := hLo 1; omega)
          (fun v hv => by have := (Finset.mem_Icc.mp hv).1; have := hLo 2; omega) hDivF0 hDivF0)
    have hRoughG0 : RoughSupported (z0Param x) g0 := fun n hne => hRoughF0 n (by intro h0; apply hne; simp [g0, h0])
    have hRoughG3 : RoughSupported (z0Param x) g3 := fun n hne => hRoughF0 n (by intro h0; apply hne; simp [g3, h0])
    have hRoughG12 : RoughSupported (z0Param x) g12 := roughSupported_restrictedConv hRoughF0 hRoughF0
    have hMem12 : ∀ p₁ ∈ Finset.Icc (lo 1) (hi 1), ∀ p₂ ∈ Finset.Icc (lo 2) (hi 2),
        p₁ * p₂ ∈ Finset.Ioc ⌊P 1 * P 2⌋₊ ⌊(2 : ℝ) ^ 2 * (P 1 * P 2)⌋₊ := fun p₁ hp₁ p₂ hp₂ => by
      have hp1gt : P 1 < (p₁ : ℝ) := by
        have : (⌊P 1⌋₊ : ℝ) + 1 ≤ (p₁ : ℝ) := by exact_mod_cast (lt_of_lt_of_le (hLo 1) (Finset.mem_Icc.mp hp₁).1)
        linarith [Nat.lt_floor_add_one (P 1)]
      have hp2gt : P 2 < (p₂ : ℝ) := by
        have : (⌊P 2⌋₊ : ℝ) + 1 ≤ (p₂ : ℝ) := by exact_mod_cast (lt_of_lt_of_le (hLo 2) (Finset.mem_Icc.mp hp₂).1)
        linarith [Nat.lt_floor_add_one (P 2)]
      have hp1le : (p₁ : ℝ) ≤ 2 * P 1 := (Nat.cast_le.mpr ((Finset.mem_Icc.mp hp₁).2.trans (hHi 1))).trans (Nat.floor_le (by linarith [hP1 1]))
      have hp2le : (p₂ : ℝ) ≤ 2 * P 2 := (Nat.cast_le.mpr ((Finset.mem_Icc.mp hp₂).2.trans (hHi 2))).trans (Nat.floor_le (by linarith [hP1 2]))
      refine Finset.mem_Ioc.mpr ⟨?_, Nat.le_floor ?_⟩
      · exact_mod_cast (Nat.floor_le (by nlinarith only [hP1 1, hP1 2])).trans_lt (mul_lt_mul'' hp1gt hp2gt (by linarith [hP1 1]) (by linarith [hP1 2]))
      · push_cast; linarith only [mul_le_mul hp1le hp2le (Nat.cast_nonneg _) (by linarith [hP1 1]),
          show (2 * P 1) * (2 * P 2) = (2 : ℝ) ^ 2 * (P 1 * P 2) by ring]
    have hBoxTo4 : ∀ q : ℕ,
        (∑ n ∈ subBox P K_g j, α_box n * apWeightC a q (∏ i : Fin 4, n i)) =
        ∑ p₀ ∈ Finset.Ioc ⌊P 0⌋₊ ⌊(2 : ℝ) ^ 1 * P 0⌋₊,
          ∑ p₃ ∈ dyadicIoc (P 3),
            ∑ u ∈ Finset.Ioc ⌊P 1 * P 2⌋₊ ⌊(2 : ℝ) ^ 2 * (P 1 * P 2)⌋₊,
              g0 p₀ * g3 p₃ * g12 u * apWeightC a q (p₀ * p₃ * u) := fun q =>
      fourPrimes_J4_box_rewrite hIocEq hLo hHi
        (fun i v hv => by
          have : (⌊P i⌋₊ : ℝ) + 1 ≤ (v : ℝ) := by exact_mod_cast (lt_of_lt_of_le (hLo i) (Finset.mem_Icc.mp hv).1)
          linarith [Nat.lt_floor_add_one (P i), hP17 i])
        hMem12 (apWeightC a q)

    by_cases hP0le12 : P 0 ≤ P 1 * P 2
    · have hKeq : K_base = P 0 := min_eq_left hP0le12
      simp_rw [hBoxTo4]
      exact hB2 x Q₁ Q₂ (P 0) (P 3) (P 1 * P 2) 1 2 g0 g3 g12 hxB2 hReg hQlo le_rfl (by omega) (by omega) le_rfl
        (hP1 0) (hP1 3) (by nlinarith only [hP1 1, hP1 2])
        (by linarith only [hProd4Lo, show P 0 * P 3 * (P 1 * P 2) = P 0 * P 1 * P 2 * P 3 by ring])
        (by linarith only [hProd4Hi, show P 0 * P 3 * (P 1 * P 2) = P 0 * P 1 * P 2 * P 3 by ring])
        (hP17 3) (hSort 0 3 (by decide))
        ((Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith only [hε1Le])).trans
          ((hP17 1).trans (by nlinarith only [hP1 1, hP1 2])))
        hP03gt.le hP0hi (hKeq ▸ hKL5) (hKeq ▸ hKL4) hDivG0 hDivG3 hDivG12 hRoughG0 hRoughG3
        (fun i hiMem => by
          have hi0 : i = 0 := by have := Finset.mem_range.mp hiMem; omega
          subst hi0; rw [pow_zero, one_mul]
          exact typeII_siegelWalfiszAt_mono (by norm_num : (1 : ℝ) ≤ 2)
            (fun A' _ => ⟨(hCswP A').le, le_max_left _ _⟩) (hP1 0)
            (siegelWalfiszSubinterval_restrict_Icc (hSWp x (P 0) hx16 (hP3ge 0) (hP17 0) hP0le2x) (lo 0) (hi 0)))
    · have h12le0 : P 1 * P 2 ≤ P 0 := le_of_not_ge hP0le12
      have hKeq : K_base = P 1 * P 2 := min_eq_right h12le0
      have hSwap012 : ∀ q : ℕ,
          (∑ n ∈ subBox P K_g j, α_box n * apWeightC a q (∏ i : Fin 4, n i)) =
          ∑ u ∈ Finset.Ioc ⌊P 1 * P 2⌋₊ ⌊(2 : ℝ) ^ 2 * (P 1 * P 2)⌋₊,
            ∑ p₃ ∈ dyadicIoc (P 3),
              ∑ p₀ ∈ Finset.Ioc ⌊P 0⌋₊ ⌊(2 : ℝ) ^ 1 * P 0⌋₊,
                g12 u * g3 p₃ * g0 p₀ * apWeightC a q (u * p₃ * p₀) := fun q => by
        rw [hBoxTo4 q]
        calc _ = ∑ p₀ ∈ Finset.Ioc ⌊P 0⌋₊ ⌊(2 : ℝ) ^ 1 * P 0⌋₊,
                  ∑ u ∈ Finset.Ioc ⌊P 1 * P 2⌋₊ ⌊(2 : ℝ) ^ 2 * (P 1 * P 2)⌋₊,
                    ∑ p₃ ∈ dyadicIoc (P 3), g12 u * g3 p₃ * g0 p₀ * apWeightC a q (u * p₃ * p₀) := by
              refine Finset.sum_congr rfl fun p₀ _ => ?_; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun p₃ _ => by
                rw [show u * p₃ * p₀ = p₀ * p₃ * u by ring]; ring
          _ = ∑ u ∈ Finset.Ioc ⌊P 1 * P 2⌋₊ ⌊(2 : ℝ) ^ 2 * (P 1 * P 2)⌋₊,
                ∑ p₀ ∈ Finset.Ioc ⌊P 0⌋₊ ⌊(2 : ℝ) ^ 1 * P 0⌋₊,
                  ∑ p₃ ∈ dyadicIoc (P 3), g12 u * g3 p₃ * g0 p₀ * apWeightC a q (u * p₃ * p₀) := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      simp_rw [hSwap012]
      exact hB2 x Q₁ Q₂ (P 1 * P 2) (P 3) (P 0) 2 1 g12 g3 g0 hxB2 hReg hQlo (by omega) le_rfl le_rfl (by omega)
        (by nlinarith only [hP1 1, hP1 2]) (hP1 3) (hP1 0)
        (by linarith only [hProd4Lo, show (P 1 * P 2) * P 3 * P 0 = P 0 * P 1 * P 2 * P 3 by ring])
        (by linarith only [hProd4Hi, show (P 1 * P 2) * P 3 * P 0 = P 0 * P 1 * P 2 * P 3 by ring])
        (hP17 3) ((hSort 1 3 (by decide)).trans (by nlinarith only [hP1 1, hP1 2]))
        ((Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith only [hε1Le])).trans (hP17 0))
        hP123gt.le (h12le0.trans hP0hi) (hKeq ▸ hKL5) (hKeq ▸ hKL4) hDivG12 hDivG3 hDivG0 hRoughG12 hRoughG3
        (fun i hiMem => by
          have hi2 : i < 2 := Finset.mem_range.mp hiMem
          have h2iGe1 : (1 : ℝ) ≤ (2 : ℝ) ^ i := one_le_pow₀ (by norm_num)
          have h2iLe2 : (2 : ℝ) ^ i ≤ 2 := (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)).trans_eq (pow_one 2)
          have h12ge1 : 1 ≤ P 1 * P 2 := one_le_mul_of_one_le_of_one_le (hP1 1) (hP1 2)
          have h12geP1 : P 1 ≤ P 1 * P 2 := le_mul_of_one_le_right (by linarith only [hP1 1]) (hP1 2)
          have hNge12 : P 1 * P 2 ≤ (2 : ℝ) ^ i * (P 1 * P 2) := le_mul_of_one_le_left (by linarith only [h12ge1]) h2iGe1
          have hN3 : 3 ≤ (2 : ℝ) ^ i * (P 1 * P 2) := ((hP3ge 1).trans h12geP1).trans hNge12
          have hN17 : x ^ ((1 : ℝ) / 7) ≤ (2 : ℝ) ^ i * (P 1 * P 2) := ((hP17 1).trans h12geP1).trans hNge12
          have hN2x : (2 : ℝ) ^ i * (P 1 * P 2) ≤ 2 * x := mul_le_mul h2iLe2 hP12leX (by linarith only [h12ge1]) (by norm_num)
          have hSW1 := hSWc x (P 1) (P 2) ((2 : ℝ) ^ i * (P 1 * P 2)) (lo 1) (hi 1) (lo 2) (hi 2) f₀ f₀ hx16
            (hP3ge 1) (hP1 2) hN3 (hP17 1) hP1le2x hP2le2x hN17 hN2x (by rw [one_mul]; exact hNge12)
            (hLo 1) (hHi 1) (by have := Nat.le_floor (hP1 2); have := hLo 2; omega) (hHi 2)
            hDivF1 hDivF0 hRoughF0 hRoughF0 (hSWp x (P 1) hx16 (hP3ge 1) (hP17 1) hP1le2x)
          exact typeII_siegelWalfiszAt_mono (by norm_num : (1 : ℝ) + 0 + 1 ≤ 2) (fun A' _ => ⟨(hCswC A').le, le_max_right _ _⟩) (by linarith only [hN3]) hSW1)
  have hCardG : (((Fintype.piFinset fun _ : Fin 4 => Finset.range K_g).filter
        (fun j => ∀ n ∈ subBox P K_g j, ∀ c ∈ constraints, c.holds n)).card : ℝ) ≤ (Real.log x) ^ (4 * C_K) := by
    have hc : ((Fintype.piFinset fun _ : Fin 4 => Finset.range K_g).filter
        (fun j => ∀ n ∈ subBox P K_g j, ∀ c ∈ constraints, c.holds n)).card ≤ K_g ^ 4 :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp [Fintype.card_piFinset])
    calc _ ≤ (K_g : ℝ) ^ 4 := by exact_mod_cast hc
      _ ≤ ((Real.log x) ^ C_K) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg K_g) (Nat.floor_le (by positivity)) 4
      _ = (Real.log x) ^ (4 * C_K) := by rw [← pow_mul, mul_comm]
  have hSumGood :
      (∑ j ∈ (Fintype.piFinset fun _ : Fin 4 => Finset.range K_g).filter
          (fun j => ∀ n ∈ subBox P K_g j, ∀ c ∈ constraints, c.holds n),
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ n ∈ subBox P K_g j, α_box n * apWeightC a (q₁ * q₂) (∏ i : Fin 4, n i)‖) ≤
      C_b2 * x / (Real.log x) ^ A := by
    calc
      _ ≤ ∑ _j ∈ (Fintype.piFinset fun _ : Fin 4 => Finset.range K_g).filter
            (fun j => ∀ n ∈ subBox P K_g j, ∀ c ∈ constraints, c.holds n),
            (C_b2 * x / (Real.log x) ^ A_box) := Finset.sum_le_sum hEachJ
      _ = (((Fintype.piFinset fun _ : Fin 4 => Finset.range K_g).filter
            (fun j => ∀ n ∈ subBox P K_g j, ∀ c ∈ constraints, c.holds n)).card : ℝ) *
          (C_b2 * x / (Real.log x) ^ A_box) := by simp
      _ ≤ (Real.log x) ^ (4 * C_K) * (C_b2 * x / (Real.log x) ^ A_box) :=
        mul_le_mul_of_nonneg_right hCardG (div_nonneg (mul_nonneg hCb2Pos.le hxPos.le) (Real.rpow_nonneg hlogPos.le _))
      _ = C_b2 * x / (Real.log x) ^ A := by
        dsimp [A_box]; rw [Real.rpow_add hlogPos, Real.rpow_natCast]
        field_simp [(Real.rpow_pos_of_pos hlogPos A).ne', (pow_pos hlogPos (4 * C_K)).ne']
  calc
    _ ≤ C_err * x / (Real.log x) ^ A + C_b2 * x / (Real.log x) ^ A := add_le_add le_rfl hSumGood

    _ = (C_err + C_b2) * x / (Real.log x) ^ A := by ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma fourPrimes_J5_branch2_le

    {a : ℤ} (ha : a ≠ 0) (W_max : ℕ) {ε A c₁ c₂ : ℝ}
    (hε : 0 < ε) (hA : 0 < A) (hc1 : 0 < c₁) (hc12 : c₁ ≤ c₂) :
    ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, 16 ≤ x₀ ∧
      ∀ (x Q₁ Q₂ : ℝ) (P : Fin 5 → ℝ) (constraints : List (MonomialConstraint 5)),
        x₀ ≤ x →
        MaynardModuliRegion x ε Q₁ Q₂ →
        x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂ →
        (∀ i j : Fin 5, i ≤ j → P j ≤ P i) →
        (∀ i : Fin 5, z1Param x ε ≤ P i) →
        c₁ * x ≤ (∏ i : Fin 5, P i) → (∏ i : Fin 5, P i) ≤ c₂ * x →
        z3Param x ε < P 2 * P 3 * P 4 →
        (constraints.map MonomialConstraint.sepWidth).sum ≤ W_max →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ n ∈ (dyadicBox P).filter (fun n => (∀ i : Fin 5, (n i).Prime) ∧ ∀ c ∈ constraints, c.holds n),
              apWeightC a (q₁ * q₂) (∏ i : Fin 5, n i)‖ ≤
          C * x / (Real.log x) ^ A := by
  let ε₁ : ℝ := internalEps ε
  obtain ⟨hε1Pos, hε1Le, _⟩ := internalEps_props hε
  let C_K : ℕ := ⌈2 * A + (2 : ℝ) ^ (4 * 0 + 2 * 5) + 300⌉₊
  obtain ⟨C_err, hCerrPos, x_sep, hxSep16, hSep⟩ :=
    separation_monomial_apC (r := 5) 0 W_max a A c₂ hA (lt_of_lt_of_le hc1 hc12)
  let A_box : ℝ := A + ((5 * C_K : ℕ) : ℝ)
  have hAboxPos : 0 < A_box := by dsimp [A_box]; positivity
  obtain ⟨C_sw_p, hCswP, hSWp⟩ := siegelWalfiszSubinterval_prime (by norm_num : (0 : ℝ) < 1 / 7)
  obtain ⟨C_sw_c, hCswC, hSWc⟩ := siegelWalfiszSubinterval_convolve (ε := (1 : ℝ) / 7) (B₁ := 1) (B₂ := 0) (c₂ := 1)
    (by norm_num) (by norm_num) le_rfl (by norm_num) (fun A' _ => hCswP A')
  obtain ⟨C_b2, hCb2Pos, hB2⟩ :=
    q1q2_combined_branch2_box_le ha hε hAboxPos (by norm_num : (1 : ℝ) ≤ 2) hc1 hc12 (C_SW := C_sw_c)
  have hEv : ∀ᶠ x : ℝ in atTop,
      z0Param x < x ^ ((1 : ℝ) / 7) ∧
      (3 : ℝ) ≤ x ^ ((1 : ℝ) / 7) ∧
      (Real.log x) ^ C_K ≤ x ^ ((1 : ℝ) / 7) ∧
      max c₂ 1 < x ^ ((1 : ℝ) / 7) ∧
      (max c₂ 1) ^ ((4 : ℝ) / 3) ≤ x ^ (8 * ε₁) := by
    have hLL := (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop (3 : ℝ)
    have hLog : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ C_K ≤ x ^ ((1 : ℝ) / 7) := by
      have ho := (isLittleO_log_rpow_rpow_atTop (C_K : ℝ) (by norm_num : (0 : ℝ) < 1 / 7)).bound (by norm_num : (0 : ℝ) < 1)
      filter_upwards [ho, eventually_ge_atTop (16 : ℝ)] with x hx hx16
      have hlogPos : 0 < Real.log x := Real.log_pos (by linarith)
      simpa only [Real.norm_eq_abs, Real.rpow_natCast, abs_of_nonneg (pow_nonneg hlogPos.le C_K),
        abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) _), one_mul] using hx
    have h3 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 7)).eventually_ge_atTop (3 : ℝ)
    have hc17 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 7)).eventually_gt_atTop (max c₂ 1)
    have hc43 := (tendsto_rpow_atTop (by positivity : 0 < 8 * ε₁)).eventually_ge_atTop ((max c₂ 1) ^ ((4 : ℝ) / 3))
    filter_upwards [hLL, hLog, h3, hc17, hc43, eventually_ge_atTop (16 : ℝ)] with x hll hlg h3x hc17x hc43x hx16
    refine ⟨?_, h3x, hlg, hc17x, hc43x⟩
    dsimp [z0Param]
    refine Real.rpow_lt_rpow_of_exponent_lt (by linarith) ?_
    have hpow : (27 : ℝ) ≤ (Real.log (Real.log x)) ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) hll 3; norm_num at this; exact this
    rw [div_lt_iff₀ (by linarith)]; linarith
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.mp hEv
  let x₀ : ℝ := max (max x_sep 16) x₁
  refine ⟨C_err + C_b2, by positivity, x₀, hxSep16.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro x Q₁ Q₂ P constraints hx0 hReg hQlo hSort hPz hProdLo hProdHi hP234gt hWsum
  have hxSep : x_sep ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans hx0)
  have hxB2 : 16 ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans hx0)
  have hx16 : 16 ≤ x := hxSep16.trans hxSep
  obtain ⟨hzLt, h3_17, hLogCK, hc17, hc43⟩ := hx₁ x ((le_max_right _ _).trans hx0)
  have hxPos : 0 < x := by linarith only [hx16]
  have hc2Pos : 0 < c₂ := lt_of_lt_of_le hc1 hc12
  have hMaxPos : 0 < max c₂ 1 := lt_of_lt_of_le zero_lt_one (le_max_right c₂ 1)
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
  have hP17 : ∀ i : Fin 5, x ^ ((1 : ℝ) / 7) ≤ P i := fun i =>
    (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Pos])).trans (hPz i)
  have hP1 : ∀ i : Fin 5, 1 ≤ P i := fun i => (Real.one_le_rpow (by linarith) (by norm_num)).trans (hP17 i)
  have hP3ge : ∀ i : Fin 5, 3 ≤ P i := fun i => h3_17.trans (hP17 i)
  have hProdEq : (∏ i : Fin 5, P i) = P 0 * P 1 * P 2 * P 3 * P 4 := by simp [Fin.prod_univ_five, mul_assoc]
  have hProd5Lo : c₁ * x ≤ P 0 * P 1 * P 2 * P 3 * P 4 := hProdEq ▸ hProdLo
  have hProd5Hi : P 0 * P 1 * P 2 * P 3 * P 4 ≤ c₂ * x := hProdEq ▸ hProdHi
  obtain ⟨hP2le34, hP34hi, hP234hi, hKL4, hP34leX, hP3le2x, hP4le2x⟩ :=
    fourPrimes_J5_branch2_geom hε hx16 hc17 hc43 hSort hP17 hP1 hProd5Hi

  let α_box : (Fin 5 → ℕ) → ℂ := fun n => if ∀ i : Fin 5, (n i).Prime then (1 : ℂ) else 0
  have hQ34 : Q₁ * Q₂ ≤ x ^ ((3 : ℝ) / 4) :=
    (maynardModuliRegion_smallTypeII_bounds hx16 hReg).1.le.trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  have hPivot : ∀ c ∈ constraints, (⌊(Real.log x) ^ C_K⌋₊ : ℝ) ≤ P c.pivot := fun c _ =>
    (Nat.floor_le (by positivity)).trans (hLogCK.trans (hP17 c.pivot))
  have hαBd : ∀ n ∈ dyadicBox P, ‖α_box n‖ ≤ ((∏ i : Fin 5, n i).divisors.card : ℝ) ^ (0 : ℕ) := fun _ _ => by
    simp only [pow_zero, α_box]; split_ifs <;> simp
  have hSumEq : ∀ q : ℕ,
      (∑ n ∈ (dyadicBox P).filter (fun n => (∀ i : Fin 5, (n i).Prime) ∧ ∀ c ∈ constraints, c.holds n),
        apWeightC a q (∏ i : Fin 5, n i)) =
      ∑ n ∈ (dyadicBox P).filter (fun n => ∀ c ∈ constraints, c.holds n),
        α_box n * apWeightC a q (∏ i : Fin 5, n i) := fun q => by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp [α_box]; by_cases hP : ∀ i : Fin 5, (n i).Prime <;> by_cases hC : ∀ c ∈ constraints, c.holds n <;> simp [hP, hC]
  simp_rw [hSumEq]
  refine (hSep x Q₁ Q₂ P constraints α_box hxSep hReg.1 hReg.2.1 hQ34 hP1 hProdHi hWsum hPivot hαBd).trans ?_
  let K_g : ℕ := ⌊(Real.log x) ^ C_K⌋₊
  have hKg1 : 1 ≤ K_g := Nat.le_floor (one_le_pow₀ (by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]))
  let f₀ : ℕ → ℂ := fun n => if n.Prime ∧ z0Param x < (n : ℝ) then (1 : ℂ) else 0
  have hDivF0 : DivisorBounded 0 f₀ := fun _ _ => by simp only [Real.rpow_zero, f₀]; split_ifs <;> simp
  have hDivF1 : DivisorBounded 1 f₀ := typeII_divisorBounded_mono (by norm_num : (0 : ℝ) ≤ 1) hDivF0
  have hDivF2 : DivisorBounded 2 f₀ := typeII_divisorBounded_mono (by norm_num : (0 : ℝ) ≤ 2) hDivF0
  have hRoughF0 : RoughSupported (z0Param x) f₀ := fun n hne => by
    have hcond : n.Prime ∧ z0Param x < (n : ℝ) := by by_contra h; exact hne (by simp [f₀, h])
    intro p hp hdvd; rw [(Nat.prime_dvd_prime_iff_eq hp hcond.1).mp hdvd]; exact hcond.2
  have hEachJ : ∀ j ∈ (Fintype.piFinset fun _ : Fin 5 => Finset.range K_g).filter
        (fun j => ∀ n ∈ subBox P K_g j, ∀ c ∈ constraints, c.holds n),
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ n ∈ subBox P K_g j, α_box n * apWeightC a (q₁ * q₂) (∏ i : Fin 5, n i)‖) ≤
      C_b2 * x / (Real.log x) ^ A_box := by
    intro j hj
    have hjG := (Finset.mem_filter.mp hj).1
    let lo : Fin 5 → ℕ := fun i => ⌊P i⌋₊ + j i * (⌊2 * P i⌋₊ - ⌊P i⌋₊) / K_g + 1
    let hi : Fin 5 → ℕ := fun i => ⌊P i⌋₊ + (j i + 1) * (⌊2 * P i⌋₊ - ⌊P i⌋₊) / K_g
    have hIocEq : ∀ i : Fin 5, subIoc ⌊P i⌋₊ ⌊2 * P i⌋₊ K_g (j i) = Finset.Icc (lo i) (hi i) := fun i => by
      ext u; simp only [subIoc, lo, hi, Finset.mem_Ioc, Finset.mem_Icc]; omega
    have hLo : ∀ i : Fin 5, ⌊P i⌋₊ < lo i := fun i => Nat.lt_succ_of_le (Nat.le_add_right _ _)
    have hHi : ∀ i : Fin 5, hi i ≤ ⌊2 * P i⌋₊ := fun i => by
      have hji : j i < K_g := Finset.mem_range.mp (Fintype.mem_piFinset.mp hjG i)
      have h1 : (j i + 1) * (⌊2 * P i⌋₊ - ⌊P i⌋₊) / K_g ≤ ⌊2 * P i⌋₊ - ⌊P i⌋₊ :=
        (Nat.div_le_div_right (Nat.mul_le_mul_right _ hji)).trans_eq (Nat.mul_div_cancel_left _ (by omega))
      have h2 : ⌊P i⌋₊ ≤ ⌊2 * P i⌋₊ := Nat.floor_mono (by linarith [hP1 i])
      dsimp [hi]; omega
    let g34 : ℕ → ℂ := restrictedConv (Finset.Icc (lo 3) (hi 3)) (Finset.Icc (lo 4) (hi 4)) f₀ f₀
    let g2 : ℕ → ℂ := fun n => if n ∈ Finset.Icc (lo 2) (hi 2) then f₀ n else 0
    let g01 : ℕ → ℂ := restrictedConv (Finset.Icc (lo 0) (hi 0)) (Finset.Icc (lo 1) (hi 1)) f₀ f₀
    have hDivG34 : DivisorBounded 2 g34 :=
      typeII_divisorBounded_mono (by norm_num : (0 : ℝ) + 0 + 1 ≤ 2)
        (divisorBounded_restrictedConv (I₁ := Finset.Icc (lo 3) (hi 3)) (I₂ := Finset.Icc (lo 4) (hi 4))
          le_rfl le_rfl (fun u hu => by have := (Finset.mem_Icc.mp hu).1; have := hLo 3; omega)
          (fun v hv => by have := (Finset.mem_Icc.mp hv).1; have := hLo 4; omega) hDivF0 hDivF0)
    have hDivG2 : DivisorBounded 2 g2 := fun n hn => by
      dsimp [g2]; split_ifs
      · exact hDivF2 n hn
      · rw [norm_zero]; positivity
    have hDivG01 : DivisorBounded 2 g01 :=
      typeII_divisorBounded_mono (by norm_num : (0 : ℝ) + 0 + 1 ≤ 2)
        (divisorBounded_restrictedConv (I₁ := Finset.Icc (lo 0) (hi 0)) (I₂ := Finset.Icc (lo 1) (hi 1))
          le_rfl le_rfl (fun u hu => by have := (Finset.mem_Icc.mp hu).1; have := hLo 0; omega)
          (fun v hv => by have := (Finset.mem_Icc.mp hv).1; have := hLo 1; omega) hDivF0 hDivF0)
    have hRoughG34 : RoughSupported (z0Param x) g34 := roughSupported_restrictedConv hRoughF0 hRoughF0
    have hRoughG2 : RoughSupported (z0Param x) g2 := fun n hne => hRoughF0 n (by intro h0; apply hne; simp [g2, h0])
    have hMemPair : ∀ (i₁ i₂ : Fin 5) (p₁ : ℕ), p₁ ∈ Finset.Icc (lo i₁) (hi i₁) → ∀ (p₂ : ℕ), p₂ ∈ Finset.Icc (lo i₂) (hi i₂) →
        p₁ * p₂ ∈ Finset.Ioc ⌊P i₁ * P i₂⌋₊ ⌊(2 : ℝ) ^ 2 * (P i₁ * P i₂)⌋₊ := fun i₁ i₂ p₁ hp₁ p₂ hp₂ => by
      have hp1gt : P i₁ < (p₁ : ℝ) := by
        have : (⌊P i₁⌋₊ : ℝ) + 1 ≤ (p₁ : ℝ) := by exact_mod_cast (lt_of_lt_of_le (hLo i₁) (Finset.mem_Icc.mp hp₁).1)
        linarith [Nat.lt_floor_add_one (P i₁)]
      have hp2gt : P i₂ < (p₂ : ℝ) := by
        have : (⌊P i₂⌋₊ : ℝ) + 1 ≤ (p₂ : ℝ) := by exact_mod_cast (lt_of_lt_of_le (hLo i₂) (Finset.mem_Icc.mp hp₂).1)
        linarith [Nat.lt_floor_add_one (P i₂)]
      have hp1le : (p₁ : ℝ) ≤ 2 * P i₁ := (Nat.cast_le.mpr ((Finset.mem_Icc.mp hp₁).2.trans (hHi i₁))).trans (Nat.floor_le (by linarith [hP1 i₁]))
      have hp2le : (p₂ : ℝ) ≤ 2 * P i₂ := (Nat.cast_le.mpr ((Finset.mem_Icc.mp hp₂).2.trans (hHi i₂))).trans (Nat.floor_le (by linarith [hP1 i₂]))
      refine Finset.mem_Ioc.mpr ⟨?_, Nat.le_floor ?_⟩
      · exact_mod_cast (Nat.floor_le (by nlinarith only [hP1 i₁, hP1 i₂])).trans_lt
          (mul_lt_mul'' hp1gt hp2gt (by linarith [hP1 i₁]) (by linarith [hP1 i₂]))
      · push_cast; linarith only [mul_le_mul hp1le hp2le (Nat.cast_nonneg _) (by linarith [hP1 i₁]),
          show (2 * P i₁) * (2 * P i₂) = (2 : ℝ) ^ 2 * (P i₁ * P i₂) by ring]
    have hBoxTo3 : ∀ q : ℕ,
        (∑ n ∈ subBox P K_g j, α_box n * apWeightC a q (∏ i : Fin 5, n i)) =
        ∑ k ∈ Finset.Ioc ⌊P 3 * P 4⌋₊ ⌊(2 : ℝ) ^ 2 * (P 3 * P 4)⌋₊,
          ∑ ℓ ∈ dyadicIoc (P 2),
            ∑ m ∈ Finset.Ioc ⌊P 0 * P 1⌋₊ ⌊(2 : ℝ) ^ 2 * (P 0 * P 1)⌋₊,
              g34 k * g2 ℓ * g01 m * apWeightC a q (k * ℓ * m) := fun q =>
      fourPrimes_J5_box_rewrite hIocEq hLo hHi
        (fun i v hv => by
          have : (⌊P i⌋₊ : ℝ) + 1 ≤ (v : ℝ) := by exact_mod_cast (lt_of_lt_of_le (hLo i) (Finset.mem_Icc.mp hv).1)
          linarith [Nat.lt_floor_add_one (P i), hP17 i])
        hMemPair (apWeightC a q)
    simp_rw [hBoxTo3]
    exact hB2 x Q₁ Q₂ (P 3 * P 4) (P 2) (P 0 * P 1) 2 2 g34 g2 g01 hxB2 hReg hQlo (by omega) le_rfl (by omega) le_rfl
      (by nlinarith only [hP1 3, hP1 4]) (hP1 2) (by nlinarith only [hP1 0, hP1 1])
      (by linarith only [hProd5Lo, show (P 3 * P 4) * P 2 * (P 0 * P 1) = P 0 * P 1 * P 2 * P 3 * P 4 by ring])
      (by linarith only [hProd5Hi, show (P 3 * P 4) * P 2 * (P 0 * P 1) = P 0 * P 1 * P 2 * P 3 * P 4 by ring])
      (hP17 2) hP2le34
      ((Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith only [hε1Le])).trans
        ((hP17 0).trans (by nlinarith only [hP1 0, hP1 1])))
      (hP234gt.le.trans_eq (by ring))
      hP34hi hP234hi hKL4 hDivG34 hDivG2 hDivG01 hRoughG34 hRoughG2
      (fun i hiMem => by
        have hi2 : i < 2 := Finset.mem_range.mp hiMem
        have h2iGe1 : (1 : ℝ) ≤ (2 : ℝ) ^ i := one_le_pow₀ (by norm_num)
        have h2iLe2 : (2 : ℝ) ^ i ≤ 2 := (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)).trans_eq (pow_one 2)
        have h34ge1 : 1 ≤ P 3 * P 4 := one_le_mul_of_one_le_of_one_le (hP1 3) (hP1 4)
        have h34geP3 : P 3 ≤ P 3 * P 4 := le_mul_of_one_le_right (by linarith only [hP1 3]) (hP1 4)
        have hNge34 : P 3 * P 4 ≤ (2 : ℝ) ^ i * (P 3 * P 4) := le_mul_of_one_le_left (by linarith only [h34ge1]) h2iGe1
        have hN3 : 3 ≤ (2 : ℝ) ^ i * (P 3 * P 4) := ((hP3ge 3).trans h34geP3).trans hNge34
        have hN17 : x ^ ((1 : ℝ) / 7) ≤ (2 : ℝ) ^ i * (P 3 * P 4) := ((hP17 3).trans h34geP3).trans hNge34
        have hN2x : (2 : ℝ) ^ i * (P 3 * P 4) ≤ 2 * x := mul_le_mul h2iLe2 hP34leX (by linarith only [h34ge1]) (by norm_num)
        have hSW1 := hSWc x (P 3) (P 4) ((2 : ℝ) ^ i * (P 3 * P 4)) (lo 3) (hi 3) (lo 4) (hi 4) f₀ f₀ hx16
          (hP3ge 3) (hP1 4) hN3 (hP17 3) hP3le2x hP4le2x hN17 hN2x (by rw [one_mul]; exact hNge34)
          (hLo 3) (hHi 3) (by have := Nat.le_floor (hP1 4); have := hLo 4; omega) (hHi 4)
          hDivF1 hDivF0 hRoughF0 hRoughF0 (hSWp x (P 3) hx16 (hP3ge 3) (hP17 3) hP3le2x)
        exact typeII_siegelWalfiszAt_mono (by norm_num : (1 : ℝ) + 0 + 1 ≤ 2) (fun A' _ => ⟨(hCswC A').le, le_rfl⟩) (by linarith only [hN3]) hSW1)
  have hCardG : (((Fintype.piFinset fun _ : Fin 5 => Finset.range K_g).filter
        (fun j => ∀ n ∈ subBox P K_g j, ∀ c ∈ constraints, c.holds n)).card : ℝ) ≤ (Real.log x) ^ (5 * C_K) := by
    have hc : ((Fintype.piFinset fun _ : Fin 5 => Finset.range K_g).filter
        (fun j => ∀ n ∈ subBox P K_g j, ∀ c ∈ constraints, c.holds n)).card ≤ K_g ^ 5 :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp [Fintype.card_piFinset])
    calc _ ≤ (K_g : ℝ) ^ 5 := by exact_mod_cast hc
      _ ≤ ((Real.log x) ^ C_K) ^ 5 := pow_le_pow_left₀ (Nat.cast_nonneg K_g) (Nat.floor_le (by positivity)) 5
      _ = (Real.log x) ^ (5 * C_K) := by rw [← pow_mul, mul_comm]
  have hSumGood :
      (∑ j ∈ (Fintype.piFinset fun _ : Fin 5 => Finset.range K_g).filter
          (fun j => ∀ n ∈ subBox P K_g j, ∀ c ∈ constraints, c.holds n),
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ n ∈ subBox P K_g j, α_box n * apWeightC a (q₁ * q₂) (∏ i : Fin 5, n i)‖) ≤
      C_b2 * x / (Real.log x) ^ A := by
    calc
      _ ≤ ∑ _j ∈ (Fintype.piFinset fun _ : Fin 5 => Finset.range K_g).filter
            (fun j => ∀ n ∈ subBox P K_g j, ∀ c ∈ constraints, c.holds n),
            (C_b2 * x / (Real.log x) ^ A_box) := Finset.sum_le_sum hEachJ
      _ = (((Fintype.piFinset fun _ : Fin 5 => Finset.range K_g).filter
            (fun j => ∀ n ∈ subBox P K_g j, ∀ c ∈ constraints, c.holds n)).card : ℝ) *
          (C_b2 * x / (Real.log x) ^ A_box) := by simp
      _ ≤ (Real.log x) ^ (5 * C_K) * (C_b2 * x / (Real.log x) ^ A_box) :=
        mul_le_mul_of_nonneg_right hCardG (div_nonneg (mul_nonneg hCb2Pos.le hxPos.le) (Real.rpow_nonneg hlogPos.le _))
      _ = C_b2 * x / (Real.log x) ^ A := by
        dsimp [A_box]; rw [Real.rpow_add hlogPos, Real.rpow_natCast]
        field_simp [(Real.rpow_pos_of_pos hlogPos A).ne', (pow_pos hlogPos (5 * C_K)).ne']
  calc
    _ ≤ C_err * x / (Real.log x) ^ A + C_b2 * x / (Real.log x) ^ A := add_le_add le_rfl hSumGood

    _ = (C_err + C_b2) * x / (Real.log x) ^ A := by ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem fourPrimes_prime_box_of_engines

    {a : ℤ} (ha : a ≠ 0) (J W_max : ℕ) (hJ4 : 4 ≤ J) {ε A c₁ c₂ : ℝ}
    (hε : 0 < ε) (hA : 0 < A) (hc1 : 0 < c₁) (hc12 : c₁ ≤ c₂) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x Q₁ Q₂ : ℝ) (P : Fin J → ℝ) (constraints : List (MonomialConstraint J)),
        16 ≤ x →
        MaynardModuliRegion x ε Q₁ Q₂ →
        x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂ →
        (∀ i : Fin J, z1Param x ε ≤ P i) →
        c₁ * x ≤ (∏ i : Fin J, P i) → (∏ i : Fin J, P i) ≤ c₂ * x →
        (constraints.map MonomialConstraint.sepWidth).sum ≤ W_max →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ n ∈ (dyadicBox P).filter (fun n => (∀ i : Fin J, (n i).Prime) ∧ ∀ c ∈ constraints, c.holds n),
              apWeightC a (q₁ * q₂) (∏ i : Fin J, n i)‖ ≤
          C * x / (Real.log x) ^ A := by
  let ε₁ : ℝ := internalEps ε
  obtain ⟨hε1Pos, hε1Le, _⟩ := internalEps_props hε
  obtain ⟨C_t2, hCt2Pos, hT2⟩ := typeII_prime_box_of_engines ha J W_max hε hA hc1 hc12
  obtain ⟨C_j4, hCj4Pos, x_j4, hxj4_16, hJ4b2⟩ := fourPrimes_J4_branch2_le ha W_max hε hA hc1 hc12
  obtain ⟨C_j5, hCj5Pos, x_j5, hxj5_16, hJ5b2⟩ := fourPrimes_J5_branch2_le ha W_max hε hA hc1 hc12
  have hEv : ∀ᶠ x : ℝ in atTop,
      1 / c₁ ≤ x ^ ε₁ ∧ c₂ < x ^ (12 * ε₁) := by
    have h1 := (tendsto_rpow_atTop hε1Pos).eventually_ge_atTop (1 / c₁)
    have h2 := (tendsto_rpow_atTop (by positivity : 0 < 12 * ε₁)).eventually_gt_atTop c₂
    filter_upwards [h1, h2] with x a1 a2
    exact ⟨a1, a2⟩
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.mp hEv
  let X₀ : ℝ := max (max x_j4 x_j5) (max 16 x₁)
  let C_big : ℝ := max C_t2 (max C_j4 C_j5)
  let C_small : ℝ := 8 * (2 : ℝ) ^ J * c₂ * X₀ ^ 2 * (Real.log X₀) ^ A + 1
  have hCbigPos : 0 < C_big := lt_of_lt_of_le hCt2Pos (le_max_left _ _)
  refine ⟨max C_big C_small, lt_of_lt_of_le hCbigPos (le_max_left _ _), ?_⟩
  intro x Q₁ Q₂ P constraints hx16 hReg hQlo hPz hProdLo hProdHi hWsum
  have hxPos : 0 < x := by linarith only [hx16]
  have hc2Pos : 0 < c₂ := lt_of_lt_of_le hc1 hc12
  have hMaxPos : 0 < max c₂ 1 := lt_of_lt_of_le zero_lt_one (le_max_right c₂ 1)
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
  have hP1 : ∀ i : Fin J, 1 ≤ P i := fun i =>
    (Real.one_le_rpow (by linarith only [hx16]) (by positivity)).trans (hPz i)
  by_cases hxBig : X₀ ≤ x
  · have hxj4 : x_j4 ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans hxBig)
    have hxj5 : x_j5 ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans hxBig)
    obtain ⟨hc1eps, hc2eps⟩ := hx₁ x ((le_max_right 16 x₁).trans ((le_max_right _ _).trans hxBig))

    let σ : Equiv.Perm (Fin J) := Tuple.sort (fun i => OrderDual.toDual (P i))
    let P' : Fin J → ℝ := P ∘ σ
    let constraints' : List (MonomialConstraint J) := constraints.map (permMonomialConstraint σ)
    have hSort : ∀ i j : Fin J, i ≤ j → P' j ≤ P' i := fun i j hij =>
      Tuple.monotone_sort (fun k => OrderDual.toDual (P k)) hij
    have hP'z : ∀ i : Fin J, z1Param x ε ≤ P' i := fun i => hPz (σ i)
    have hP'1 : ∀ i : Fin J, 1 ≤ P' i := fun i => hP1 (σ i)
    have hP'prod : (∏ i : Fin J, P' i) = ∏ i : Fin J, P i := Equiv.prod_comp σ P
    have hWsum' : (constraints'.map MonomialConstraint.sepWidth).sum ≤ W_max := by
      have hMap : constraints'.map MonomialConstraint.sepWidth = constraints.map MonomialConstraint.sepWidth := by
        dsimp [constraints']; rw [List.map_map]
        exact List.map_congr_left fun c _ => permMonomialConstraint_sepWidth σ c
      rwa [hMap]
    have hPermSum :
        (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ n ∈ (dyadicBox P).filter (fun n => (∀ i : Fin J, (n i).Prime) ∧ ∀ c ∈ constraints, c.holds n),
              apWeightC a (q₁ * q₂) (∏ i : Fin J, n i)‖) =
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ m ∈ (dyadicBox P').filter (fun m => (∀ i : Fin J, (m i).Prime) ∧ ∀ c ∈ constraints', c.holds m),
              apWeightC a (q₁ * q₂) (∏ i : Fin J, m i)‖ :=
      Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ =>
        congrArg norm (sum_dyadicBox_prime_perm σ P constraints (apWeightC a (q₁ * q₂)))
    rw [hPermSum]

    have hJle6 : J ≤ 6 := by
      by_contra h7
      have hge7 : 7 ≤ J := by omega
      have hZ1ge1 : 1 ≤ z1Param x ε := Real.one_le_rpow (by linarith) (by positivity)
      have hLow : (z1Param x ε) ^ 7 ≤ ∏ i : Fin J, P i := by
        have h1 : (z1Param x ε) ^ J ≤ ∏ i : Fin J, P i := by
          calc (z1Param x ε) ^ J = ∏ _i : Fin J, z1Param x ε := by rw [Finset.prod_const, Finset.card_fin]
            _ ≤ ∏ i : Fin J, P i := typeII_prod_le_prod_nn (fun _ _ => by dsimp [z1Param]; positivity) (fun i _ => hPz i)
        exact (pow_le_pow_right₀ hZ1ge1 hge7).trans h1
      have hGt : c₂ * x < (z1Param x ε) ^ 7 := by
        dsimp [z1Param]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hxPos.le]
        calc c₂ * x < x ^ (12 * ε₁) * x := mul_lt_mul_of_pos_right hc2eps hxPos
          _ = x ^ (1 + 12 * ε₁) := by nth_rw 2 [← Real.rpow_one x]; rw [← Real.rpow_add hxPos]; congr 1; ring
          _ ≤ x ^ (((1 : ℝ) / 7 + 5 * ε₁) * ((7 : ℕ) : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
      linarith only [hProdHi, hLow, hGt]
    have hJcase : J = 4 ∨ J = 5 ∨ J = 6 := by omega
    rcases hJcase with rfl | rfl | rfl
    ·
      have hP123lo : z2Param x ε ≤ P' 1 * P' 2 * P' 3 := by
        calc z2Param x ε = x ^ ((3 : ℝ) / 7 + 3 * ε₁) := rfl
          _ ≤ x ^ ((3 : ℝ) / 7 + 15 * ε₁) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          _ = (z1Param x ε) * (z1Param x ε) * (z1Param x ε) := by
            dsimp [z1Param]; rw [← Real.rpow_add hxPos, ← Real.rpow_add hxPos]; congr 1; ring
          _ ≤ P' 1 * P' 2 * P' 3 :=
            mul_le_mul (mul_le_mul (hP'z 1) (hP'z 2) (by dsimp [z1Param]; positivity) (by linarith only [hP'1 1]))
              (hP'z 3) (by dsimp [z1Param]; positivity) (by nlinarith only [hP'1 1, hP'1 2])
      by_cases h123 : P' 1 * P' 2 * P' 3 ≤ z3Param x ε
      · let S : Finset (Fin 4) := {1, 2, 3}
        have hSprod : (∏ i ∈ S, P' i) = P' 1 * P' 2 * P' 3 := by
          dsimp [S]; rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide), mul_assoc]
        exact (hT2 x Q₁ Q₂ P' constraints' S hx16 hReg hQlo hP'z (hP'prod.symm ▸ hProdLo) (hP'prod.symm ▸ hProdHi)
          (hSprod.symm ▸ hP123lo) (hSprod.symm ▸ h123) hWsum').trans
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) hxPos.le) (by positivity))
      · have hP03lo : z2Param x ε ≤ P' 0 * P' 3 := by
          have hC1ge : (1 : ℝ) ≤ c₁ * x ^ ε₁ := by
            have := mul_le_mul_of_nonneg_left hc1eps hc1.le; rwa [mul_one_div_cancel hc1.ne'] at this
          have h3 : (z2Param x ε) ^ 3 ≤ (P' 0 * P' 3) ^ 3 := by
            have h01 : P' 1 ≤ P' 0 := hSort 0 1 (by decide)
            have h02 : P' 2 ≤ P' 0 := hSort 0 2 (by decide)
            have hP12le : P' 1 * P' 2 ≤ P' 0 ^ 2 := by
              rw [sq]; exact mul_le_mul h01 h02 (by linarith only [hP'1 2]) (by linarith only [hP'1 0])
            have hProdEq : P' 0 * P' 1 * P' 2 * P' 3 = ∏ i : Fin 4, P' i := by simp [Fin.prod_univ_four, mul_assoc]
            calc (z2Param x ε) ^ 3 = x ^ ((9 : ℝ) / 7 + 9 * ε₁) := by
                  dsimp [z2Param]; rw [← Real.rpow_natCast, ← Real.rpow_mul hxPos.le]; congr 1; push_cast; ring
              _ = 1 * x ^ ((9 : ℝ) / 7 + 9 * ε₁) := (one_mul _).symm
              _ ≤ (c₁ * x ^ ε₁) * x ^ ((9 : ℝ) / 7 + 9 * ε₁) := mul_le_mul_of_nonneg_right hC1ge (by positivity)
              _ = (c₁ * x) * (z1Param x ε) ^ 2 := by
                dsimp [z1Param]; rw [← Real.rpow_natCast, ← Real.rpow_mul hxPos.le]
                have hEq : x ^ ε₁ * x ^ ((9 : ℝ) / 7 + 9 * ε₁) = x * x ^ (((1 : ℝ) / 7 + 5 * ε₁) * ((2 : ℕ) : ℝ)) := by
                  calc x ^ ε₁ * x ^ ((9 : ℝ) / 7 + 9 * ε₁)
                        = x ^ (ε₁ + ((9 : ℝ) / 7 + 9 * ε₁)) := (Real.rpow_add hxPos _ _).symm
                    _ = x ^ ((1 : ℝ) + (((1 : ℝ) / 7 + 5 * ε₁) * ((2 : ℕ) : ℝ))) := by congr 1; push_cast; ring
                    _ = x ^ (1 : ℝ) * x ^ (((1 : ℝ) / 7 + 5 * ε₁) * ((2 : ℕ) : ℝ)) := Real.rpow_add hxPos _ _
                    _ = x * x ^ (((1 : ℝ) / 7 + 5 * ε₁) * ((2 : ℕ) : ℝ)) := by rw [Real.rpow_one]
                rw [mul_assoc, hEq, ← mul_assoc]
              _ ≤ (P' 0 * P' 1 * P' 2 * P' 3) * P' 3 ^ 2 :=
                mul_le_mul (hProdEq.symm ▸ (hP'prod.symm ▸ hProdLo))
                  (pow_le_pow_left₀ (by dsimp [z1Param]; positivity) (hP'z 3) 2) (by positivity)
                  (by have := hP'1 0; have := hP'1 1; have := hP'1 2; have := hP'1 3; positivity)
              _ = (P' 0 * P' 3 ^ 3) * (P' 1 * P' 2) := by ring
              _ ≤ (P' 0 * P' 3 ^ 3) * P' 0 ^ 2 :=
                mul_le_mul_of_nonneg_left hP12le (by have := hP'1 0; have := hP'1 3; positivity)
              _ = (P' 0 * P' 3) ^ 3 := by ring
          by_contra hlt; push Not at hlt
          have := pow_lt_pow_left₀ hlt (by nlinarith only [hP'1 0, hP'1 3]) (by norm_num : 3 ≠ 0)
          linarith only [h3, this]
        by_cases h03 : P' 0 * P' 3 ≤ z3Param x ε
        · let S : Finset (Fin 4) := {0, 3}
          have hSprod : (∏ i ∈ S, P' i) = P' 0 * P' 3 := by dsimp [S]; rw [Finset.prod_pair (by decide)]
          exact (hT2 x Q₁ Q₂ P' constraints' S hx16 hReg hQlo hP'z (hP'prod.symm ▸ hProdLo) (hP'prod.symm ▸ hProdHi)
            (hSprod.symm ▸ hP03lo) (hSprod.symm ▸ h03) hWsum').trans
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) hxPos.le) (by positivity))
        · exact (hJ4b2 x Q₁ Q₂ P' constraints' hxj4 hReg hQlo hSort hP'z
            (hP'prod.symm ▸ hProdLo) (hP'prod.symm ▸ hProdHi) (lt_of_not_ge h123) (lt_of_not_ge h03) hWsum').trans
            (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (((le_max_left C_j4 C_j5).trans (le_max_right C_t2 _)).trans (le_max_left _ _)) hxPos.le)
              (by positivity))
    ·
      have hP234lo : z2Param x ε ≤ P' 2 * P' 3 * P' 4 := by
        calc z2Param x ε = x ^ ((3 : ℝ) / 7 + 3 * ε₁) := rfl
          _ ≤ x ^ ((3 : ℝ) / 7 + 15 * ε₁) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          _ = (z1Param x ε) * (z1Param x ε) * (z1Param x ε) := by
            dsimp [z1Param]; rw [← Real.rpow_add hxPos, ← Real.rpow_add hxPos]; congr 1; ring
          _ ≤ P' 2 * P' 3 * P' 4 :=
            mul_le_mul (mul_le_mul (hP'z 2) (hP'z 3) (by dsimp [z1Param]; positivity) (by linarith only [hP'1 2]))
              (hP'z 4) (by dsimp [z1Param]; positivity) (by nlinarith only [hP'1 2, hP'1 3])
      by_cases h234 : P' 2 * P' 3 * P' 4 ≤ z3Param x ε
      · let S : Finset (Fin 5) := {2, 3, 4}
        have hSprod : (∏ i ∈ S, P' i) = P' 2 * P' 3 * P' 4 := by
          dsimp [S]; rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide), mul_assoc]
        exact (hT2 x Q₁ Q₂ P' constraints' S hx16 hReg hQlo hP'z (hP'prod.symm ▸ hProdLo) (hP'prod.symm ▸ hProdHi)
          (hSprod.symm ▸ hP234lo) (hSprod.symm ▸ h234) hWsum').trans
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) hxPos.le) (by positivity))
      · exact (hJ5b2 x Q₁ Q₂ P' constraints' hxj5 hReg hQlo hSort hP'z
          (hP'prod.symm ▸ hProdLo) (hP'prod.symm ▸ hProdHi) (lt_of_not_ge h234) hWsum').trans
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (((le_max_right C_j4 C_j5).trans (le_max_right C_t2 _)).trans (le_max_left _ _)) hxPos.le)
            (by positivity))
    ·
      let S : Finset (Fin 6) := {0, 1, 2}
      have hSprod : (∏ i ∈ S, P' i) = P' 0 * P' 1 * P' 2 := by
        dsimp [S]; rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide), mul_assoc]
      have hScProd : (∏ i ∈ Sᶜ, P' i) = P' 3 * P' 4 * P' 5 := by
        have hEq : Sᶜ = ({3, 4, 5} : Finset (Fin 6)) := by decide
        rw [hEq, Finset.prod_insert (by decide), Finset.prod_pair (by decide), mul_assoc]
      have hSlo : z2Param x ε ≤ ∏ i ∈ S, P' i := by
        rw [hSprod]
        calc z2Param x ε ≤ x ^ ((3 : ℝ) / 7 + 15 * ε₁) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          _ = (z1Param x ε) * (z1Param x ε) * (z1Param x ε) := by
            dsimp [z1Param]; rw [← Real.rpow_add hxPos, ← Real.rpow_add hxPos]; congr 1; ring
          _ ≤ P' 0 * P' 1 * P' 2 :=
            mul_le_mul (mul_le_mul (hP'z 0) (hP'z 1) (by dsimp [z1Param]; positivity) (by linarith only [hP'1 0]))
              (hP'z 2) (by dsimp [z1Param]; positivity) (by nlinarith only [hP'1 0, hP'1 1])
      have hSclo : x ^ ((3 : ℝ) / 7 + 15 * ε₁) ≤ ∏ i ∈ Sᶜ, P' i := by
        rw [hScProd]
        calc x ^ ((3 : ℝ) / 7 + 15 * ε₁) = (z1Param x ε) * (z1Param x ε) * (z1Param x ε) := by
              dsimp [z1Param]; rw [← Real.rpow_add hxPos, ← Real.rpow_add hxPos]; congr 1; ring
          _ ≤ P' 3 * P' 4 * P' 5 :=
            mul_le_mul (mul_le_mul (hP'z 3) (hP'z 4) (by dsimp [z1Param]; positivity) (by linarith only [hP'1 3]))
              (hP'z 5) (by dsimp [z1Param]; positivity) (by nlinarith only [hP'1 3, hP'1 4])
      have hShi : (∏ i ∈ S, P' i) ≤ z3Param x ε := by
        have hMul : (∏ i ∈ S, P' i) * x ^ ((3 : ℝ) / 7 + 15 * ε₁) ≤ z3Param x ε * x ^ ((3 : ℝ) / 7 + 15 * ε₁) := by
          calc (∏ i ∈ S, P' i) * x ^ ((3 : ℝ) / 7 + 15 * ε₁)
                ≤ (∏ i ∈ S, P' i) * (∏ i ∈ Sᶜ, P' i) :=
                  mul_le_mul_of_nonneg_left hSclo (Finset.prod_nonneg fun i _ => by linarith only [hP'1 i])
            _ = ∏ i : Fin 6, P' i := Finset.prod_mul_prod_compl S P'
            _ ≤ c₂ * x := hP'prod.symm ▸ hProdHi
            _ ≤ x ^ (12 * ε₁) * x := mul_le_mul_of_nonneg_right hc2eps.le hxPos.le
            _ = x ^ (12 * ε₁) * x ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = z3Param x ε * x ^ ((3 : ℝ) / 7 + 15 * ε₁) := by
              dsimp [z3Param]; rw [← Real.rpow_add hxPos, ← Real.rpow_add hxPos]; congr 1; ring
        exact le_of_mul_le_mul_right hMul (by positivity)
      exact (hT2 x Q₁ Q₂ P' constraints' S hx16 hReg hQlo hP'z (hP'prod.symm ▸ hProdLo) (hP'prod.symm ▸ hProdHi)
        hSlo hShi hWsum').trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) hxPos.le) (by positivity))
  ·
    have hQleX : Q₁ * Q₂ ≤ x :=
      (maynardModuliRegion_smallTypeII_bounds hx16 hReg).1.le.trans
        ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16])
          (show (11 : ℝ) / 21 - (200 / 21) * ε ≤ 1 by linarith only [hε])).trans_eq (Real.rpow_one x))
    have hSmall := typeII_prime_box_small_x_le (a := a) (A := A) (c₂ := c₂) (X₀ := X₀)
      (P := P) (constraints := constraints)
      hA (lt_of_lt_of_le hc1 hc12) hx16 (lt_of_not_ge hxBig) hReg.1 hReg.2.1 hQleX hP1 hProdHi
    have hCsmLe : 8 * (2 : ℝ) ^ J * c₂ * X₀ ^ 2 * (Real.log X₀) ^ A ≤ max C_big C_small := by
      have : C_small ≤ max C_big C_small := le_max_right _ _
      dsimp [C_small] at this; linarith only [this]
    exact hSmall.trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCsmLe hxPos.le) (Real.rpow_nonneg hlogPos.le A))

end
end MaynardReduction.TypeBox
