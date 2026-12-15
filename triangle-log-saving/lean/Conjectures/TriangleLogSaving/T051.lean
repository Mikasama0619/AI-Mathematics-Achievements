import Mathlib.Algebra.BigOperators.Module
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring

private theorem t051_weighted_prefix_bound (H : ℕ) (hH : 1 ≤ H)
    (b : Fin H → ℂ) (g : ℕ → ℂ) (B M : ℝ) (hb : ∀ j, ‖b j‖ ≤ B)
    (hprefix : ∀ m : ℕ, 1 ≤ m → m ≤ H → ‖∑ j ∈ Finset.range m, g j‖ ≤ M) :
    ‖∑ j : Fin H, b j * g j.1‖ ≤
      (B + ∑ j : Fin (H - 1), ‖b ⟨j.1 + 1, by omega⟩ - b ⟨j.1, by omega⟩‖) * M := by
  let bw : ℕ → ℂ := fun j => if hj : j < H then b ⟨j, hj⟩ else 0
  let P : ℕ → ℂ := fun m => ∑ j ∈ Finset.range m, g j
  have hB : 0 ≤ B := (norm_nonneg (b ⟨0, by omega⟩)).trans (hb _)
  have hweighted :
      (∑ j : Fin H, b j * g j.1) = ∑ j ∈ Finset.range H, bw j * g j := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => bw j * g j)]
    apply Finset.sum_congr rfl
    intro j _
    simp [bw, j.isLt]
  have hparts : (∑ j ∈ Finset.range H, bw j * g j) =
      bw (H - 1) * P H - ∑ j ∈ Finset.range (H - 1), (bw (j + 1) - bw j) * P (j + 1) := by
    simpa only [smul_eq_mul, P] using (Finset.sum_range_by_parts bw g H)
  have hlastlt : H - 1 < H := by omega
  have hlast : ‖bw (H - 1) * P H‖ ≤ B * M := by
    rw [Complex.norm_mul]
    apply mul_le_mul _ (hprefix H hH le_rfl) (norm_nonneg _) hB
    simpa only [bw, dite_eq_left hlastlt] using hb ⟨H - 1, hlastlt⟩
  have htail : ‖∑ j ∈ Finset.range (H - 1), (bw (j + 1) - bw j) * P (j + 1)‖ ≤
      (∑ j ∈ Finset.range (H - 1), ‖bw (j + 1) - bw j‖) * M := by
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro j hj
    have hjs : j < H - 1 := Finset.mem_range.mp hj
    rw [Complex.norm_mul]
    exact mul_le_mul_of_nonneg_left (hprefix (j + 1) (by omega) (by omega)) (norm_nonneg _)
  have hvar : (∑ j ∈ Finset.range (H - 1), ‖bw (j + 1) - bw j‖) =
      (∑ j : Fin (H - 1), ‖b ⟨j.1 + 1, by omega⟩ - b ⟨j.1, by omega⟩‖) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => ‖bw (j + 1) - bw j‖)]
    apply Finset.sum_congr rfl
    intro j _
    have h0 : j.1 < H := by have := j.isLt; omega
    have h1 : j.1 + 1 < H := by have := j.isLt; omega
    simp only [bw, dite_eq_left h0, dite_eq_left h1]
  rw [hweighted, hparts]
  calc
    _ ≤ ‖bw (H - 1) * P H‖ +
        ‖∑ j ∈ Finset.range (H - 1), (bw (j + 1) - bw j) * P (j + 1)‖ := norm_sub_le _ _
    _ ≤ B * M + (∑ j ∈ Finset.range (H - 1), ‖bw (j + 1) - bw j‖) * M :=
      by exact add_le_add hlast htail
    _ = _ := by rw [← add_mul, hvar]

theorem Conjectures.TriangleLogSaving.T051 :
∀ (C0 κ a c : ℝ) (H : ℕ) (b : Fin H → ℂ) (Binf : ℝ),
  0 < C0 → 0 < |κ| → |κ| ≤ 1 → 1 ≤ H →
  (∀ j : Fin H, ‖b j‖ ≤ Binf) →
  (∀ m : ℕ, 1 ≤ m → m ≤ H →
    ‖∑ j : Fin m, Complex.exp (Complex.I * ((κ * ((j.1 : ℝ) ^ 2) + a * (j.1 : ℝ) + c : ℝ) : ℂ))‖
      ≤ C0 * ((m : ℝ) * Real.sqrt |κ| + 1 / Real.sqrt |κ|)) →
  ‖∑ j : Fin H, b j * Complex.exp (Complex.I * ((κ * ((j.1 : ℝ) ^ 2) + a * (j.1 : ℝ) + c : ℝ) : ℂ))‖
    ≤ C0 * (Binf + ∑ j : Fin (H - 1), ‖b ⟨j.1 + 1, by omega⟩ - b ⟨j.1, by omega⟩‖) *
        ((H : ℝ) * Real.sqrt |κ| + 1 / Real.sqrt |κ|) := by
  intro C0 κ a c H b Binf hC0 _ _ hH hb hsum
  let g : ℕ → ℂ := fun j => Complex.exp
    (Complex.I * ((κ * ((j : ℝ) ^ 2) + a * (j : ℝ) + c : ℝ) : ℂ))
  let M : ℝ := C0 * ((H : ℝ) * Real.sqrt |κ| + 1 / Real.sqrt |κ|)
  have hprefix (m : ℕ) (hm1 : 1 ≤ m) (hmH : m ≤ H) :
      ‖∑ j ∈ Finset.range m, g j‖ ≤ M := by
    have hsmall : ‖∑ j : Fin m, g j.1‖ ≤
        C0 * ((m : ℝ) * Real.sqrt |κ| + 1 / Real.sqrt |κ|) := hsum m hm1 hmH
    rw [Fin.sum_univ_eq_sum_range] at hsmall
    refine hsmall.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) hC0.le)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmH) (Real.sqrt_nonneg _)
  refine (t051_weighted_prefix_bound H hH b g Binf M hb hprefix).trans_eq ?_
  dsimp only [M]
  ring
