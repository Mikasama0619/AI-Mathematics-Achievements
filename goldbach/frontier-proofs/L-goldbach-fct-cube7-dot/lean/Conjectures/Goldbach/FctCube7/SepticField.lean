import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/- Source: the second septic in Poonen, Schaefer and Stoll, Corollary 10.1.
We use the pure septic field and compute with its power basis over the
rationals. No assumption that the powers form an integral basis is used. -/

namespace FctCubeSeven.Septic631

open Polynomial NumberField Module

private theorem integral_of_seventh {R : Type} [CommRing R] {x : R} (h : x ^ 7 = 2) :
    IsIntegral ℤ x := by
  refine ⟨X ^ 7 - C 2, monic_X_pow_sub_C _ (by decide), ?_⟩
  rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, map_ofNat, h, sub_self]

theorem septic_irreducible : Irreducible ((X : ℚ[X]) ^ 7 - C 2) := by
  apply irreducible_X_pow_sub_C_of_prime (by decide)
  intro x hx
  have ht := congrArg (padicValRat 2) hx
  have h2 : padicValRat 2 (2 : ℚ) = 1 := by
    simpa using padicValRat.self (p := 2) (by decide)
  rw [padicValRat.pow, h2] at ht
  omega

private theorem with_generator {R : Prop} {K : Type} [Field K] [NumberField K]
    (P : PowerBasis ℚ K) (he : P.gen ^ 7 = 2) (hd : P.dim = 7)
    (h : ∀ θ : 𝓞 K, θ ^ 7 = 2 → ∀ P : PowerBasis ℚ K, P.gen = (θ : K) → P.dim = 7 → R) :
    R := by
  let θ : 𝓞 K := ⟨P.gen, integral_of_seventh he⟩
  have ht : θ ^ 7 = 2 := by
    apply IsFractionRing.injective (𝓞 K) K
    rw [map_pow, map_ofNat]
    exact he
  exact h θ ht P rfl hd

set_option maxHeartbeats 600000 in
theorem with_septic_field {R : Prop}
    (h : ∀ {K : Type} [Field K] [NumberField K], ∀ θ : 𝓞 K, θ ^ 7 = 2 →
      ∀ P : PowerBasis ℚ K, P.gen = (θ : K) → P.dim = 7 → R) : R := by
  let f : ℚ[X] := X ^ 7 - C 2
  have hf : Fact (Irreducible f) := ⟨septic_irreducible⟩
  have he : (AdjoinRoot.root f) ^ 7 = 2 := by
    refine (root_X_pow_sub_C_pow 7 (2 : ℚ)).trans ?_
    change AdjoinRoot.of f 2 = 2
    exact map_ofNat (AdjoinRoot.of f) 2
  let P := AdjoinRoot.powerBasis hf.out.ne_zero
  have hd : P.dim = 7 := by
    change ((X : ℚ[X]) ^ 7 - C 2).natDegree = 7
    rw [natDegree_X_pow_sub_C]
  exact with_generator (K := AdjoinRoot f) P he hd h

variable {K : Type} [Field K] [NumberField K]

theorem septic_minpoly (θ : 𝓞 K) (hθ : θ ^ 7 = 2) (P : PowerBasis ℚ K)
    (hP : P.gen = (θ : K)) : minpoly ℚ P.gen = X ^ 7 - C 2 := by
  have hz : (θ : K) ^ 7 = 2 := by
    simpa only [map_pow, map_ofNat] using congrArg (algebraMap (𝓞 K) K) hθ
  symm
  apply minpoly.eq_of_irreducible_of_monic septic_irreducible _ (monic_X_pow_sub_C _ (by decide))
  rw [map_sub, map_pow, aeval_X, aeval_C, map_ofNat, hP, hz, sub_self]

theorem shifted_norm (θ : 𝓞 K) (hθ : θ ^ 7 = 2) (P : PowerBasis ℚ K)
    (hP : P.gen = (θ : K)) (hd : P.dim = 7) (r : ℚ) :
    Algebra.norm ℚ ((θ : K) - algebraMap ℚ K r) = 2 - r ^ 7 := by
  have hm := septic_minpoly θ hθ P hP
  rw [← charpoly_leftMulMatrix P] at hm
  have he := congrArg (Polynomial.eval r) hm
  rw [Matrix.eval_charpoly, eval_sub, eval_pow, eval_X, eval_C] at he
  have hc : Algebra.leftMulMatrix P.basis (algebraMap ℚ K r) = Matrix.scalar _ r :=
    (Algebra.leftMulMatrix P.basis).commutes r
  rw [← hP, Algebra.norm_eq_matrix_det P.basis, map_sub, hc, ← neg_sub,
    Matrix.det_neg, he, Fintype.card_fin, hd]
  ring

set_option maxHeartbeats 1800000 in
theorem power_discr (θ : 𝓞 K) (hθ : θ ^ 7 = 2) (P : PowerBasis ℚ K)
    (hP : P.gen = (θ : K)) (hd : P.dim = 7) :
    Algebra.discr ℚ P.basis = -52706752 := by
  have hf : finrank ℚ K = 7 := P.finrank.trans hd
  have hm := septic_minpoly θ hθ P hP
  have hn : Algebra.norm ℚ P.gen = 2 := by
    rw [Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly P, hm, hd]
    norm_num [coeff_X_pow]
  have he : aeval P.gen (minpoly ℚ P.gen).derivative = (7 : K) * P.gen ^ 6 := by
    rw [hm, derivative_sub, derivative_X_pow, derivative_C, sub_zero]
    norm_num
  have h7 : Algebra.norm ℚ (7 : K) = 7 ^ 7 := by
    simpa [hf] using (Algebra.norm_natCast (R := ℚ) (S := K) 7)
  rw [Algebra.discr_powerBasis_eq_norm ℚ P, he, map_mul, map_pow, hn, h7, hf]
  norm_num

set_option maxHeartbeats 2400000 in
theorem field_discr_dvd (θ : 𝓞 K) (hθ : θ ^ 7 = 2) (P : PowerBasis ℚ K)
    (hP : P.gen = (θ : K)) (hd : P.dim = 7) :
    NumberField.discr K ∣ -52706752 := by
  classical
  let e := (integralBasis K).indexEquiv P.basis
  let B := (integralBasis K).reindex e
  have hi : IsIntegral ℤ (B.toMatrix P.basis).det := by
    apply IsIntegral.det
    intro i j
    dsimp only [B]
    rw [Basis.toMatrix_apply, Basis.repr_reindex_apply, P.basis_eq_pow, hP]
    have hj : (θ : K) ^ j.val = algebraMap (𝓞 K) K (θ ^ j.val) := by
      rw [map_pow]
    rw [hj, integralBasis_repr_apply]
    exact isIntegral_algebraMap
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  have he : Algebra.discr ℚ P.basis = (B.toMatrix P.basis).det ^ 2 * Algebra.discr ℚ B := by
    have hh := Algebra.discr_of_matrix_vecMul B (B.toMatrix P.basis)
    rw [B.toMatrix_map_vecMul] at hh
    exact hh
  have hb : Algebra.discr ℚ B = (NumberField.discr K : ℚ) := by
    unfold B
    rw [Basis.coe_reindex, Algebra.discr_reindex, coe_discr]
  rw [power_discr θ hθ P hP hd, ← hm, hb, mul_comm] at he
  refine ⟨m ^ 2, ?_⟩
  apply IsFractionRing.injective ℤ ℚ
  rw [map_neg, map_ofNat, map_mul, map_pow]
  exact he

open NumberField.InfinitePlace Real

set_option maxHeartbeats 1600000 in
theorem minkowski_lt (θ : 𝓞 K) (hθ : θ ^ 7 = 2) (P : PowerBasis ℚ K)
    (hP : P.gen = (θ : K)) (hd : P.dim = 7) :
    (4 / π) ^ nrComplexPlaces K * ((Nat.factorial (finrank ℚ K) : ℝ) /
      (finrank ℚ K) ^ (finrank ℚ K) * √|NumberField.discr K|) < 92 := by
  have hf : finrank ℚ K = 7 := P.finrank.trans hd
  have hr : nrComplexPlaces K ≤ 3 := by
    have hh := card_add_two_mul_card_eq_rank K
    omega
  have hD : |NumberField.discr K| ≤ 52706752 := by
    have hu := Int.natAbs_le_of_dvd_ne_zero (field_discr_dvd θ hθ P hP hd) (by decide)
    rw [Int.abs_eq_natAbs]
    omega
  have hs : √|NumberField.discr K| ≤ (7260 : ℝ) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num, ?_⟩
    have hh : (↑|NumberField.discr K| : ℝ) ≤ 52706752 := by exact_mod_cast hD
    rw [Int.cast_abs] at hh
    norm_num
    linarith
  have hp : (4 / π) ^ nrComplexPlaces K ≤ ((4 : ℝ) / 3.14) ^ 3 := by
    calc
      _ ≤ (4 / π) ^ 3 := pow_le_pow_right₀ ((one_le_div Real.pi_pos).mpr Real.pi_lt_four.le) hr
      _ ≤ _ := by gcongr; exact Real.pi_gt_d2.le
  rw [hf]
  calc
    _ ≤ ((4 : ℝ) / 3.14) ^ 3 * ((Nat.factorial 7 : ℝ) / (7 : ℝ) ^ 7 * 7260) := by
      simp only [Nat.cast_ofNat]
      exact mul_le_mul hp (mul_le_mul_of_nonneg_left hs (by positivity)) (by positivity)
        (by positivity)
    _ < _ := by norm_num [Nat.factorial]

end FctCubeSeven.Septic631
