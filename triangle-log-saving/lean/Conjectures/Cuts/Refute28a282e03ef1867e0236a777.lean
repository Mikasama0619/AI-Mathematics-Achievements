import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

theorem Conjectures.Cuts.Refute28a282e03ef1867e0236a777 : ¬ (∀ (Cχ C0 : ℝ), 0 < Cχ → 0 < C0 →
  ∃ C : ℝ, 0 < C ∧
    ∀ (X : ℝ) (J : ℕ) (M : Fin (J + 1) → ℕ)
      (v : ∀ j : Fin (J + 1), Fin (M j) → ℝ)
      (c : ∀ j : Fin (J + 1), Fin (M j) → ℂ)
      (χhat : ℝ → ℂ),
      3 ≤ X →
      (∀ y : ℝ, ‖χhat y‖ ≤ Cχ / ((1 + |y|) ^ 4)) →
      (∀ j : Fin (J + 1), ∀ p : Fin (M j), ((2 ^ j.1 : ℕ) : ℝ) ≤ v j p ∧ v j p < ((2 ^ (j.1 + 1) : ℕ) : ℝ)) →
      (∀ (j : Fin (J + 1)) (m : ℕ),
        (∑ p ∈ Finset.univ.filter (fun p : Fin (M j) => (m : ℝ) ≤ v j p ∧ v j p < (m : ℝ) + 1), ‖c j p‖)
          ≤ C0 * Real.rpow ((m : ℝ) + 1) (-(1 / 2 : ℝ)) * (Real.log ((m : ℝ) + 2)) ^ 2) →
      (∑ j : Fin (J + 1),
        ∑ p ∈ Finset.univ.filter (fun p : Fin (M j) × Fin (M j) => (Real.log X) ^ 2 < |v j p.1 - v j p.2|),
          ‖c j p.1‖ * ‖c j p.2‖ * ‖χhat (v j p.1 - v j p.2)‖)
        ≤ C) := by
  classical
  intro h
  obtain ⟨C, hC, hCbound⟩ := h 1 1 (by norm_num) (by norm_num)
  obtain ⟨k, hk⟩ := exists_nat_gt (20000 * C + 1)
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by linarith only [hk, hC]
  have hkN : 1 ≤ k := by exact_mod_cast hkR
  have hkk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hkR) (show 0 ≤ (k : ℝ) by positivity)]
  let n : ℕ := 2 ^ k
  have hnN : 2 ≤ n := by
    change 2 ^ 1 ≤ 2 ^ k
    gcongr
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN
  have hn_pos : 0 < (n : ℝ) := by linarith only [hnR]
  let J : ℕ := 2 * k + 2
  let j0 : Fin (J + 1) := Fin.last J
  let M : Fin (J + 1) → ℕ := fun _ => n ^ 2
  let v (j : Fin (J + 1)) (p : Fin (M j)) : ℝ :=
    ((2 ^ j.val + (if j = j0 then 4 * p.val else 0) : ℕ) : ℝ)
  let δ : ℝ := (k : ℝ) / (4 * (n : ℝ))
  -- Only the final dyadic band has nonzero weights.
  let c (j : Fin (J + 1)) (_p : Fin (M j)) : ℂ :=
    ((if j = j0 then δ else 0 : ℝ) : ℂ)
  let χhat (y : ℝ) : ℂ := ((1 / (1 + |y|) ^ 4 : ℝ) : ℂ)
  have hχ (y : ℝ) : ‖χhat y‖ = 1 / (1 + |y|) ^ 4 :=
    Complex.norm_of_nonneg (by positivity)
  have hδ : 0 ≤ δ := by positivity
  have hc (j : Fin (J + 1)) (p : Fin (M j)) :
      ‖c j p‖ = if j = j0 then δ else 0 := by
    apply Complex.norm_of_nonneg
    split <;> positivity
  have hW : 2 ^ j0.val = 4 * n ^ 2 := by
    change 2 ^ (2 * k + 2) = 4 * (2 ^ k) ^ 2
    rw [pow_add, mul_comm 2 k, pow_mul]
    ring
  have hW' : 2 ^ (j0.val + 1) = 8 * n ^ 2 := by
    rw [pow_succ, hW]
    ring
  have hv (j : Fin (J + 1)) (p : Fin (M j)) :
      ((2 ^ j.val : ℕ) : ℝ) ≤ v j p ∧ v j p < ((2 ^ (j.val + 1) : ℕ) : ℝ) := by
    constructor
    · exact Nat.cast_le.mpr (Nat.le_add_right _ _)
    · apply Nat.cast_lt.mpr
      by_cases hj : j = j0
      · subst j
        rw [ite_eq_left rfl, hW', hW]
        have hp : p.val < n ^ 2 := p.isLt
        omega
      · rw [ite_eq_right hj, Nat.add_zero, pow_succ]
        have h2 : (0 : ℕ) < 2 ^ j.val := by positivity
        omega
  have hmass (j : Fin (J + 1)) (m : ℕ) :
      (∑ p ∈ Finset.univ.filter
        (fun p : Fin (M j) => (m : ℝ) ≤ v j p ∧ v j p < (m : ℝ) + 1), ‖c j p‖) ≤
        (1 : ℝ) * Real.rpow ((m : ℝ) + 1) (-(1 / 2 : ℝ)) * (Real.log ((m : ℝ) + 2)) ^ 2 := by
    let S := Finset.univ.filter
      (fun p : Fin (M j) => (m : ℝ) ≤ v j p ∧ v j p < (m : ℝ) + 1)
    change (∑ p ∈ S, ‖c j p‖) ≤ _
    have hnonneg : 0 ≤ (1 : ℝ) * Real.rpow ((m : ℝ) + 1) (-(1 / 2 : ℝ)) *
        (Real.log ((m : ℝ) + 2)) ^ 2 :=
      mul_nonneg (mul_nonneg zero_le_one (Real.rpow_nonneg (by positivity) _)) (sq_nonneg _)
    by_cases hj : j = j0
    · -- The occupied unit bins in the final band are singletons.
      have hm (p : Fin (M j)) (hp : p ∈ S) : m = 2 ^ j.val + 4 * p.val := by
        have hh := (Finset.mem_filter.mp hp).2
        change (m : ℝ) ≤ ((2 ^ j.val + (if j = j0 then 4 * p.val else 0) : ℕ) : ℝ) ∧
          ((2 ^ j.val + (if j = j0 then 4 * p.val else 0) : ℕ) : ℝ) < (m : ℝ) + 1 at hh
        rw [ite_eq_left hj] at hh
        have lo : m ≤ 2 ^ j.val + 4 * p.val := by exact_mod_cast hh.1
        have hi : 2 ^ j.val + 4 * p.val < m + 1 := by exact_mod_cast hh.2
        omega
      by_cases hS : S.Nonempty
      · obtain ⟨p, hp⟩ := hS
        have hS' : S = {p} := Finset.eq_singleton_iff_unique_mem.mpr
          ⟨hp, fun q hq => Fin.ext (by
            have hp' := hm p hp
            have hq' := hm q hq
            omega)⟩
        have hmN : m = 4 * n ^ 2 + 4 * p.val := by
          simpa only [hj, hW] using hm p hp
        have hmn : m + 1 ≤ 8 * n ^ 2 := by
          have hp' : p.val < n ^ 2 := p.isLt
          omega
        have hlow : 2 ^ J ≤ m := by
          have hv0 : 2 ^ J = 4 * n ^ 2 := hW
          omega
        have hlog1 : Real.log ((2 : ℝ) ^ J) ≤ Real.log ((m : ℝ) + 2) := by
          apply Real.log_le_log (by positivity)
          have hmR : (2 : ℝ) ^ J ≤ (m : ℝ) := by exact_mod_cast hlow
          linarith only [hmR]
        rw [Real.log_pow] at hlog1
        have hhalf : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
        have hJK : (J : ℝ) = 2 * (k : ℝ) + 2 := by simp [J]
        have hklog : (k : ℝ) ≤ Real.log ((m : ℝ) + 2) := calc
          (k : ℝ) ≤ (J : ℝ) * (1 / 2 : ℝ) := by rw [hJK]; linarith
          _ ≤ (J : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_left hhalf (by positivity)
          _ ≤ Real.log ((m : ℝ) + 2) := hlog1
        have hksq : (k : ℝ) ≤ (Real.log ((m : ℝ) + 2)) ^ 2 := by
          refine hkk.trans ?_
          gcongr
        have hsqrt : Real.sqrt ((m : ℝ) + 1) ≤ 4 * (n : ℝ) := by
          apply (Real.sqrt_le_left (by positivity)).mpr
          have hmnR : (m : ℝ) + 1 ≤ 8 * (n : ℝ) ^ 2 := by exact_mod_cast hmn
          nlinarith only [hmnR, sq_nonneg (n : ℝ)]
        rw [hS', Finset.sum_singleton, hc j p, ite_eq_left hj, one_mul]
        change δ ≤ ((m : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * _
        rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, ← div_eq_inv_mul]
        calc
          δ ≤ (Real.log ((m : ℝ) + 2)) ^ 2 / (4 * (n : ℝ)) :=
            div_le_div_of_nonneg_right hksq (by positivity)
          _ ≤ (Real.log ((m : ℝ) + 2)) ^ 2 / Real.sqrt ((m : ℝ) + 1) :=
            div_le_div_of_nonneg_left (sq_nonneg _) (Real.sqrt_pos.mpr (by positivity)) hsqrt
      · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.sum_empty]
        exact hnonneg
    · have hz : (∑ p ∈ S, ‖c j p‖) = 0 := by
        apply Finset.sum_eq_zero
        intro p _
        rw [hc j p, ite_eq_right hj]
      rw [hz]
      exact hnonneg
  let P (j : Fin (J + 1)) : Finset (Fin (M j) × Fin (M j)) :=
    Finset.univ.filter (fun p => (Real.log 3) ^ 2 < |v j p.1 - v j p.2|)
  let f (j : Fin (J + 1)) (p : Fin (M j) × Fin (M j)) : ℝ :=
    ‖c j p.1‖ * ‖c j p.2‖ * ‖χhat (v j p.1 - v j p.2)‖
  have hf0 (j : Fin (J + 1)) (p : Fin (M j) × Fin (M j)) : 0 ≤ f j p := by
    dsimp [f]
    positivity
  have hB : (∑ j : Fin (J + 1), ∑ p ∈ P j, f j p) ≤ C :=
    hCbound 3 J M v c χhat le_rfl (fun y => (hχ y).le) hv hmass
  -- Restrict the nonnegative sum to consecutive pairs in the final band.
  let e : Fin (n ^ 2 - 1) ↪ (Fin (M j0) × Fin (M j0)) :=
    ⟨fun i => (⟨i.val, by
        have hi := i.isLt
        change i.val < n ^ 2
        omega⟩, ⟨i.val + 1, by
        have hi := i.isLt
        change i.val + 1 < n ^ 2
        omega⟩), by
        intro i i' hh
        exact Fin.ext (congrArg (fun p : Fin (M j0) × Fin (M j0) => p.1.val) hh)⟩
  have hdif (i : Fin (n ^ 2 - 1)) : |v j0 (e i).1 - v j0 (e i).2| = 4 := by
    change |((2 ^ j0.val + (if j0 = j0 then 4 * i.val else 0) : ℕ) : ℝ) -
      ((2 ^ j0.val + (if j0 = j0 then 4 * (i.val + 1) else 0) : ℕ) : ℝ)| = 4
    have hi (x : ℕ) : (if j0 = j0 then 4 * x else 0) = 4 * x := ite_eq_left rfl
    rw [hi i.val, hi (i.val + 1)]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have heq : ((2 ^ j0.val : ℕ) : ℝ) + 4 * (i.val : ℝ) -
        (((2 ^ j0.val : ℕ) : ℝ) + 4 * ((i.val : ℝ) + 1)) = -4 := by ring
    rw [heq]
    norm_num
  have hlog3 : (Real.log 3) ^ 2 < 4 := by
    have hlo : 0 < Real.log 3 := by linarith only [Real.log_three_gt_d9]
    have hhi : Real.log 3 < 2 := by linarith only [Real.log_three_lt_d9]
    nlinarith only [mul_pos (sub_pos.mpr hhi) (show 0 < 2 + Real.log 3 by linarith only [hlo])]
  let t : Finset (Fin (M j0) × Fin (M j0)) := Finset.univ.map e
  have ht : t ⊆ P j0 := by
    intro p hp
    obtain ⟨i, _hi, rfl⟩ := Finset.mem_map.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hdif i).symm ▸ hlog3⟩
  have hterm (i : Fin (n ^ 2 - 1)) : f j0 (e i) = δ * δ * (1 / 625 : ℝ) := by
    dsimp only [f]
    simp only [hχ, hdif, hc]
    norm_num
  have hsum : (∑ p ∈ t, f j0 p) =
      ((n ^ 2 - 1 : ℕ) : ℝ) * (δ * δ * (1 / 625 : ℝ)) := by
    change (∑ p ∈ Finset.univ.map e, f j0 p) = _
    rw [Finset.sum_map]
    simp_rw [hterm]
    simp [nsmul_eq_mul]
  have hNc : (n : ℝ) ^ 2 / 2 ≤ ((n ^ 2 - 1 : ℕ) : ℝ) := by
    have hn1 : 1 ≤ n ^ 2 := by
      have hh : 0 < n ^ 2 := by positivity
      omega
    have hn2 : (2 : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by gcongr
    calc
      (n : ℝ) ^ 2 / 2 ≤ (n : ℝ) ^ 2 - 1 := by linarith only [hn2]
      _ = ((n ^ 2 - 1 : ℕ) : ℝ) := by
        simp only [Nat.cast_sub hn1, Nat.cast_pow, Nat.cast_one]
  have htotal : (k : ℝ) ^ 2 / 20000 ≤ C := calc
    (k : ℝ) ^ 2 / 20000 = ((n : ℝ) ^ 2 / 2) * (δ * δ * (1 / 625 : ℝ)) := by
      dsimp only [δ]
      field_simp
      ring
    _ ≤ ((n ^ 2 - 1 : ℕ) : ℝ) * (δ * δ * (1 / 625 : ℝ)) :=
      mul_le_mul_of_nonneg_right hNc (by positivity)
    _ = ∑ p ∈ t, f j0 p := hsum.symm
    _ ≤ ∑ p ∈ P j0, f j0 p :=
      Finset.sum_le_sum_of_subset_of_nonneg ht (fun p _ _ => hf0 j0 p)
    _ ≤ ∑ j : Fin (J + 1), ∑ p ∈ P j, f j p :=
      Finset.single_le_sum
        (f := fun j => ∑ p ∈ P j, f j p)
        (fun j _ => Finset.sum_nonneg (fun p _ => hf0 j p)) (Finset.mem_univ j0)
    _ ≤ C := hB
  linarith only [htotal, hk, hkk]
