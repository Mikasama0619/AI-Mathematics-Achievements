import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators Matrix

-- A repeated key creates duplicate rows; otherwise the matrix is diagonal.
private theorem k083_det {m : ℕ} {α β : Type} [DecidableEq β]
    (key : α → β) (idx : Fin m → α) :
    Matrix.det (fun i j => if key (idx i) = key (idx j) then (1 / 2 : ℂ) else 0) =
      if Function.Injective (fun i => key (idx i)) then (1 / 2 : ℂ) ^ m else 0 := by
  classical
  by_cases h : Function.Injective (fun i => key (idx i))
  · rw [ite_eq_left h]
    have he : (fun i j : Fin m => if key (idx i) = key (idx j) then (1 / 2 : ℂ) else 0) =
        Matrix.diagonal (fun _ : Fin m => (1 / 2 : ℂ)) := by
      funext i j
      by_cases hij : i = j
      · subst j
        simp
      · rw [Matrix.diagonal_apply_ne _ hij, ite_eq_right (fun hk => hij (h hk))]
    rw [he, Matrix.det_diagonal]
    simp
  · rw [ite_eq_right h]
    obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp h
    apply Matrix.det_zero_of_row_eq hne
    funext k
    simp only [hij]

private theorem k083_inj_two {β : Type} (f : Fin 2 → β) (h : f 0 ≠ f 1) :
    Function.Injective f := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exact (h hij).elim
  · exact (h hij.symm).elim
  · rfl

private theorem k083_pow (a : ℕ) :
    ((32 * ((a : ℝ) + 1)) ^ (-(3 / 2 : ℝ))) *
      ((32 * ((a : ℝ) + 1)) ^ (-(3 / 2 : ℝ))) / 16 =
    1 / (524288 * ((a : ℝ) + 1) ^ 3) := by
  let x : ℝ := 32 * ((a : ℝ) + 1)
  have hx : 0 < x := by dsimp [x]; positivity
  change (x ^ (-(3 / 2 : ℝ))) * (x ^ (-(3 / 2 : ℝ))) / 16 = _
  rw [← Real.rpow_add hx, show (-(3 / 2 : ℝ)) + (-(3 / 2 : ℝ)) = ((-3 : ℤ) : ℝ) by norm_num,
    Real.rpow_intCast]
  simp only [zpow_neg, zpow_ofNat]
  dsimp [x] at *
  have ha : (a : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

theorem Conjectures.Cuts.Refuteb379c8398e45794020cd1287 : ¬ (∀ (CA ε : ℝ), 0 < CA → 0 < ε →
  ∃ L0 : ℝ, 10 ≤ L0 ∧
    ∀ (M : ℕ) (L : ℝ) (A : Fin M → Fin M → ℝ) (K : Fin M → Fin M → ℂ) (blk : Fin M → ℕ),
      L0 ≤ L →
      let γ : Fin M → ℝ := fun i => 10 + 2 * Real.pi * (i.1 : ℝ) / L
      (∀ i j : Fin M, A i j = A j i ∧ |A i j| ≤ CA * Real.rpow (γ i + γ j) (-(3 / 2 : ℝ))) →
      (∀ i j : Fin M, blk i ≠ blk j → K i j = 0) →
      (∀ i j : Fin M, K i j = starRingEnd ℂ (K j i)) →
      (∀ i : Fin M, (∑ j : Fin M, ‖K i j‖ ^ 2) ≤ 1) →
      let D4 : Fin M → Fin M → Fin M → Fin M → ℂ := fun i j k l =>
        Matrix.det (fun a b : Fin 4 =>
          let idx : Fin 4 → Fin M := ![i, j, k, l]
          K (idx a) (idx b))
        - Matrix.det (fun a b : Fin 2 =>
            let idx : Fin 2 → Fin M := ![i, j]
            K (idx a) (idx b))
          * Matrix.det (fun a b : Fin 2 =>
              let idx : Fin 2 → Fin M := ![k, l]
              K (idx a) (idx b))
      ‖∑ t ∈ Finset.univ.filter (fun t : Fin M × Fin M × Fin M × Fin M =>
          ({t.1, t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin M)).card = 4),
        ((A t.1 t.2.1 * A t.2.2.1 t.2.2.2 : ℝ) : ℂ) * D4 t.1 t.2.1 t.2.2.1 t.2.2.2‖
        ≤ ε * L ^ 6) := by
  classical
  intro h
  obtain ⟨L, hL, hbound⟩ := h 1 1 (by norm_num) (by norm_num)
  obtain ⟨N, _, hN⟩ := Filter.exists_lt_of_tendsto_atTop
    Real.tendsto_sum_range_one_div_nat_succ_atTop 0 ((524288 : ℝ) * L ^ 6)
  have hL0 : 0 < L := by linarith
  let block (i : Fin (4 * N)) := i.val / 4
  let active (i : Fin (4 * N)) : Prop := i.val % 4 < 2
  let key (i : Fin (4 * N)) := (block i, i.val % 4 - 1)
  let K (i j : Fin (4 * N)) : ℂ := if key i = key j then 1 / 2 else 0
  let scale (a : ℕ) : ℝ := (32 * ((a : ℝ) + 1)) ^ (-(3 / 2 : ℝ))
  let A (i j : Fin (4 * N)) : ℝ :=
    if active i = active j then 0 else scale (max (block i) (block j))
  let γ (i : Fin (4 * N)) : ℝ := 10 + 2 * Real.pi * (i.val : ℝ) / L
  have hγ (i : Fin (4 * N)) : 0 < γ i := by dsimp [γ]; positivity
  have hscale (a : ℕ) : 0 ≤ scale a := by dsimp [scale]; positivity
  have hA (i j : Fin (4 * N)) : 0 ≤ A i j := by
    dsimp only [A]
    split
    · exact le_rfl
    · exact hscale _
  have hAxy (i j : Fin (4 * N)) : A i j = A j i ∧
      |A i j| ≤ 1 * Real.rpow (γ i + γ j) (-(3 / 2 : ℝ)) := by
    refine ⟨?_, ?_⟩
    · dsimp only [A]
      by_cases hs : active i = active j
      · rw [ite_eq_left hs, ite_eq_left hs.symm]
      · rw [ite_eq_right hs, ite_eq_right (Ne.symm hs), max_comm]
    · rw [abs_of_nonneg (hA i j), one_mul]
      change A i j ≤ (γ i + γ j) ^ (-(3 / 2 : ℝ))
      by_cases hs : active i = active j
      · rw [show A i j = 0 from ite_eq_left hs]
        exact Real.rpow_nonneg (add_nonneg (hγ i).le (hγ j).le) _
      · rw [show A i j = scale (max (block i) (block j)) from ite_eq_right hs]
        refine Real.rpow_le_rpow_of_nonpos (add_pos (hγ i) (hγ j)) ?_ (by norm_num)
        let a := max (block i) (block j)
        have hγle (z : Fin (4 * N)) : γ z ≤ 10 + (z.val : ℝ) := by
          have hπ : 2 * Real.pi ≤ L := by linarith [Real.pi_lt_four]
          have hz := mul_le_mul_of_nonneg_right hπ (Nat.cast_nonneg z.val)
          have hd : 2 * Real.pi * (z.val : ℝ) / L ≤ (z.val : ℝ) :=
            (div_le_iff₀ hL0).2 (by rwa [mul_comm (z.val : ℝ) L])
          dsimp only [γ]
          linarith
        have hzi : i.val ≤ 4 * a + 3 := by
          have hs' : i.val / 4 ≤ a := le_max_left _ _
          omega
        have hzj : j.val ≤ 4 * a + 3 := by
          have hs' : j.val / 4 ≤ a := le_max_right _ _
          omega
        have hi : (i.val : ℝ) ≤ 4 * (a : ℝ) + 3 := by exact_mod_cast hzi
        have hj : (j.val : ℝ) ≤ 4 * (a : ℝ) + 3 := by exact_mod_cast hzj
        change γ i + γ j ≤ 32 * ((a : ℝ) + 1)
        linarith [hγle i, hγle j, Nat.cast_nonneg (α := ℝ) a]
  have hkey_block {i j : Fin (4 * N)} (he : key i = key j) : block i = block j :=
    congrArg Prod.fst he
  have hkey_active {i j : Fin (4 * N)} (he : key i = key j) : active i = active j := by
    have hs := congrArg Prod.snd he
    change i.val % 4 - 1 = j.val % 4 - 1 at hs
    apply propext
    dsimp only [active]
    omega
  have hKblock (i j : Fin (4 * N)) (hb : block i ≠ block j) : K i j = 0 := by
    exact ite_eq_right (fun hk => hb (hkey_block hk))
  have hKherm (i j : Fin (4 * N)) : K i j = starRingEnd ℂ (K j i) := by
    by_cases hk : key i = key j
    · rw [show K i j = 1 / 2 from ite_eq_left hk,
        show K j i = 1 / 2 from ite_eq_left hk.symm]
      rw [map_div₀, map_one, map_ofNat]
    · rw [show K i j = 0 from ite_eq_right hk,
        show K j i = 0 from ite_eq_right (Ne.symm hk)]
      simp
  have hKrow (i : Fin (4 * N)) : (∑ j : Fin (4 * N), ‖K i j‖ ^ 2) ≤ 1 := by
    let B := Finset.univ.filter (fun j : Fin (4 * N) => block j = block i)
    have hc : B.card ≤ 4 := by
      calc
        B.card ≤ (Finset.univ : Finset (Fin 4)).card := by
          apply Finset.card_le_card_of_injOn (fun j => (⟨j.val % 4, by omega⟩ : Fin 4))
          · intro j _
            exact Finset.mem_univ _
          · intro j hj k hk hjk
            have hjb : j.val / 4 = i.val / 4 := (Finset.mem_filter.mp hj).2
            have hkb : k.val / 4 = i.val / 4 := (Finset.mem_filter.mp hk).2
            have hrem : j.val % 4 = k.val % 4 := congrArg Fin.val hjk
            apply Fin.ext
            omega
        _ = 4 := by simp
    calc
      (∑ j : Fin (4 * N), ‖K i j‖ ^ 2) ≤
          ∑ j : Fin (4 * N), if block j = block i then (1 / 4 : ℝ) else 0 := by
        apply Finset.sum_le_sum
        intro j _
        by_cases hk : key i = key j
        · have hb := (hkey_block hk).symm
          simp [K, hk, hb]
          norm_num
        · simp [K, hk]; split <;> norm_num
      _ = (B.card : ℝ) * (1 / 4) := by
        rw [← Finset.sum_filter]
        simp [B, nsmul_eq_mul]
      _ ≤ 1 := by
        have hc' : (B.card : ℝ) ≤ 4 := by exact_mod_cast hc
        linarith
  let Q := Fin (4 * N) × Fin (4 * N) × Fin (4 * N) × Fin (4 * N)
  let idx (t : Q) : Fin 4 → Fin (4 * N) := ![t.1, t.2.1, t.2.2.1, t.2.2.2]
  let inj (t : Q) : Prop := Function.Injective (fun i => key (idx t i))
  let I : Finset Q := Finset.univ.filter (fun t =>
    ({t.1, t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin (4 * N))).card = 4)
  let d4 (t : Q) : ℂ :=
    Matrix.det (fun i j => K (idx t i) (idx t j))
        - Matrix.det (fun i j : Fin 2 => K (![t.1, t.2.1] i) (![t.1, t.2.1] j))
          * Matrix.det (fun i j : Fin 2 => K (![t.2.2.1, t.2.2.2] i) (![t.2.2.1, t.2.2.2] j))
  let v (t : Q) : ℝ := if inj t then 0 else A t.1 t.2.1 * A t.2.2.1 t.2.2.2 / 16
  have hv (t : Q) : 0 ≤ v t := by
    dsimp only [v]
    split
    · exact le_rfl
    · exact div_nonneg (mul_nonneg (hA _ _) (hA _ _)) (by norm_num)
  have hterm (t : Q) : ((A t.1 t.2.1 * A t.2.2.1 t.2.2.2 : ℝ) : ℂ) * d4 t =
      -(v t : ℂ) := by
    by_cases h₁ : active t.1 = active t.2.1
    · by_cases hi : inj t <;> simp [v, A, h₁, hi]
    by_cases h₂ : active t.2.2.1 = active t.2.2.2
    · by_cases hi : inj t <;> simp [v, A, h₂, hi]
    have hi₁ : Function.Injective
        (fun i : Fin 2 => key (![t.1, t.2.1] i)) :=
      k083_inj_two _ (by simpa using fun hk => h₁ (hkey_active hk))
    have hi₂ : Function.Injective
        (fun i : Fin 2 => key (![t.2.2.1, t.2.2.2] i)) :=
      k083_inj_two _ (by simpa using fun hk => h₂ (hkey_active hk))
    dsimp only [d4, K]
    rw [k083_det key (idx t), k083_det key (![t.1, t.2.1]),
      k083_det key (![t.2.2.1, t.2.2.2]), ite_eq_left hi₁, ite_eq_left hi₂]
    by_cases hi : inj t
    · rw [ite_eq_left hi]
      simp only [v, ite_eq_left hi, Complex.ofReal_zero, neg_zero]
      ring
    · rw [ite_eq_right hi]
      simp only [v, ite_eq_right hi, Complex.ofReal_div, Complex.ofReal_ofNat]
      ring
  have hbound' : ‖∑ t ∈ I, ((A t.1 t.2.1 * A t.2.2.1 t.2.2.2 : ℝ) : ℂ) * d4 t‖ ≤ L ^ 6 := by
    simpa only [one_mul] using hbound (4 * N) L A K block le_rfl hAxy hKblock hKherm hKrow
  have hsum : ∑ t ∈ I, v t ≤ L ^ 6 := by
    rw [Finset.sum_congr rfl (fun t _ => hterm t), Finset.sum_neg_distrib, norm_neg,
      ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun t _ => hv t)] at hbound'
    exact hbound'
  -- Slots 0 and 1 have the same key; the four slots have distinct indices.
  let slot (a : ℕ) (ha : a < N) (r : Fin 4) : Fin (4 * N) := ⟨4 * a + r.val, by omega⟩
  have hslot_div (a : ℕ) (ha : a < N) (r : Fin 4) : block (slot a ha r) = a := by
    dsimp [block, slot]
    omega
  have hslot_mod (a : ℕ) (ha : a < N) (r : Fin 4) : (slot a ha r).val % 4 = r.val := by
    dsimp [slot]
    omega
  let T := Σ a : Fin N, Fin (a.val+1) × Fin (a.val+1)
  let f (s : T) : Q :=
    (slot s.1.val s.1.isLt 0,
      slot s.2.1.val (by have := s.2.1.isLt; have := s.1.isLt; omega) 2,
      slot s.1.val s.1.isLt 1,
      slot s.2.2.val (by have := s.2.2.isLt; have := s.1.isLt; omega) 3)
  have hf : Function.Injective f := by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ hEq
    have ha : a = a' := by
      apply Fin.ext
      simpa only [f, hslot_div] using congrArg (fun t : Q => block t.1) hEq
    subst a'
    have hb : b = b' := by
      apply Fin.ext
      simpa only [f, hslot_div] using congrArg (fun t : Q => block t.2.1) hEq
    have hc : c = c' := by
      apply Fin.ext
      simpa only [f, hslot_div] using congrArg (fun t : Q => block t.2.2.2) hEq
    subst b'
    subst c'
    rfl
  have hfI (s : T) : f s ∈ I := by
    have hdiff (a b : ℕ) (ha : a < N) (hb : b < N) {r r' : Fin 4} (hr : r ≠ r') :
        slot a ha r ≠ slot b hb r' := by
      intro he
      apply hr
      apply Fin.ext
      simpa only [hslot_mod] using congrArg (fun i : Fin (4 * N) => i.val % 4) he
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, f]
    have h01 : (0 : Fin 4) ≠ 1 := by decide
    have h02 : (0 : Fin 4) ≠ 2 := by decide
    have h03 : (0 : Fin 4) ≠ 3 := by decide
    have h21 : (2 : Fin 4) ≠ 1 := by decide
    have h23 : (2 : Fin 4) ≠ 3 := by decide
    have h13 : (1 : Fin 4) ≠ 3 := by decide
    simp [Finset.card_insert_of_notMem, hdiff _ _ _ _ h01, hdiff _ _ _ _ h02,
      hdiff _ _ _ _ h03, hdiff _ _ _ _ h21, hdiff _ _ _ _ h23, hdiff _ _ _ _ h13]
  have hvf (s : T) : v (f s) = 1 / (524288 * ((s.1.val : ℝ) + 1) ^ 3) := by
    have hn : ¬ inj (f s) := by
      intro hh
      have he : key (idx (f s) 0) = key (idx (f s) 2) := by
        simp [idx, f, key, hslot_div, hslot_mod]
      exact (by decide : (0 : Fin 4) ≠ 2) (hh he)
    have h₁ : active (f s).1 ≠ active (f s).2.1 := by
      simp [f, active, hslot_mod]
    have h₂ : active (f s).2.2.1 ≠ active (f s).2.2.2 := by
      simp [f, active, hslot_mod]
    have hb : s.2.1.val ≤ s.1.val := by have := s.2.1.isLt; omega
    have hc : s.2.2.val ≤ s.1.val := by have := s.2.2.isLt; omega
    simp only [v, ite_eq_right hn, A, ite_eq_right h₁, ite_eq_right h₂, f, hslot_div, max_eq_left hb,
      max_eq_left hc, scale]
    exact k083_pow _
  have hsubset : Finset.univ.image f ⊆ I := by
    intro t ht
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp ht
    exact hfI s
  have hlow : (∑ s : T, v (f s)) ≤ L ^ 6 := by
    calc
      (∑ s : T, v (f s)) = ∑ t ∈ Finset.univ.image f, v t := by
        symm
        apply Finset.sum_image
        intro a _ b _ he
        exact hf he
      _ ≤ ∑ t ∈ I, v t := Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun t _ _ => hv t)
      _ ≤ L ^ 6 := hsum
  -- Each level a has (a+1)^2 selected terms, each contributing a cubic reciprocal.
  have hconvert : (∑ s : T, v (f s)) =
      (∑ a ∈ Finset.range N, 1 / ((a : ℝ) + 1)) / 524288 := by
    have hinner (a : Fin N) :
        (∑ _ : Fin (a.val+1) × Fin (a.val+1), (1 : ℝ) / (524288 * ((a.val : ℝ) + 1) ^ 3))
          = (1 / ((a.val : ℝ) + 1)) / 524288 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have ha : (a.val : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    calc
      (∑ s : T, v (f s)) =
          ∑ a : Fin N, (1 / ((a.val : ℝ) + 1)) / 524288 := by
        simp only [hvf]
        exact (Fintype.sum_sigma (fun s : T =>
          (1 : ℝ) / (524288 * ((s.1.val : ℝ) + 1) ^ 3))).trans
            (Finset.sum_congr rfl (fun a _ => hinner a))
      _ = _ := by
        rw [Fin.sum_univ_eq_sum_range (fun a : ℕ => (1 / ((a : ℝ) + 1)) / 524288)]
        simp only [div_eq_mul_inv, Finset.sum_mul]
  rw [hconvert] at hlow
  have hend := (div_le_iff₀ (by norm_num : (0 : ℝ) < 524288)).1 hlow
  have hN' : (524288 : ℝ) * L ^ 6 < ∑ a ∈ Finset.range N, 1 / ((a : ℝ) + 1) := by
    simpa only [one_div] using hN
  exact (not_lt_of_ge (by simpa only [mul_comm] using hend)) hN'
