import Mathlib.Data.Nat.ModEq
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Algebra.Algebra.Subalgebra.IsSimpleOrder
import Mathlib.RingTheory.Adjoin.PowerBasis
import Mathlib.RingTheory.Polynomial.Tower
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Source: direct small-prime generators for the pure septic field.
   Each displayed polynomial g is the tail of an annihilator for f evaluated
   at the seventh root. The identities below certify the norms without
   assuming an integral power basis, a class group or a table of units. -/

namespace FctCubeSeven.Septic631

open Polynomial NumberField

variable {K : Type} [Field K] [NumberField K]

private theorem cert_norm (θ : 𝓞 K) (P : PowerBasis ℚ K) (hP : P.gen = (θ : K))
    (hd : P.dim = 7) (f g : ℤ[X]) (hf : 0 < f.natDegree) (hf' : f.natDegree < 7)
    (hg : g.natDegree < 7)
    (hroot : (aeval (θ : K) f) ^ 7 + aeval (aeval (θ : K) f) g = 0) :
    Algebra.norm ℤ (aeval θ f) = -g.eval 0 := by
  let a := aeval (θ : K) f
  let F := f.map (algebraMap ℤ ℚ)
  let G := g.map (algebraMap ℤ ℚ)
  have hd7 : Module.finrank ℚ K = 7 := P.finrank.trans hd
  have hfdeg : F.natDegree = f.natDegree :=
    natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ) _
  have hna : a ∉ (⊥ : Subalgebra ℚ K) := by
    intro hq
    obtain ⟨q, hq⟩ := (show ∃ q : ℚ, algebraMap ℚ K q = a from hq)
    have hn : F - C q ≠ 0 := by
      intro he
      have h0 := congrArg natDegree he
      rw [natDegree_sub_C, hfdeg, natDegree_zero] at h0
      omega
    have hz : aeval P.gen (F - C q) = 0 := by
      rw [hP, map_sub, aeval_C, hq]
      dsimp only [a, F]
      rw [aeval_map_algebraMap, sub_self]
    have h := natDegree_le_of_dvd (minpoly.dvd ℚ P.gen hz) hn
    rw [P.natDegree_minpoly, hd, natDegree_sub_C, hfdeg] at h
    omega
  have ht : Algebra.adjoin ℚ ({a} : Set K) = ⊤ := by
    have hp : Nat.Prime (Module.finrank ℚ K) := hd7 ▸ (by decide : Nat.Prime 7)
    apply ((Subalgebra.isSimpleOrder_of_finrank_prime ℚ K hp).eq_bot_or_eq_top _).resolve_left
    intro he
    exact hna (he ▸ Algebra.subset_adjoin (show a ∈ ({a} : Set K) by simp))
  have ha : IsIntegral ℚ a := Algebra.IsIntegral.isIntegral a
  let B := PowerBasis.ofAdjoinEqTop ha ht
  have hb : B.gen = a := rfl
  have hbd : B.dim = 7 := B.finrank.symm.trans hd7
  have hdeg : G.natDegree < (X ^ 7 : ℚ[X]).natDegree := by
    rw [natDegree_X_pow]
    exact lt_of_le_of_lt natDegree_map_le hg
  have heval : aeval B.gen ((X : ℚ[X]) ^ 7 + G) = 0 := by
    rw [hb, map_add, map_pow, aeval_X]
    unfold G
    rw [aeval_map_algebraMap]
    exact hroot
  have hm : (X : ℚ[X]) ^ 7 + G = minpoly ℚ B.gen := by
    apply eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (B.isIntegral_gen))
      ((monic_X_pow 7).add_of_left (degree_lt_degree hdeg)) (minpoly.dvd _ _ heval)
    rw [natDegree_add_eq_left_of_natDegree_lt hdeg, natDegree_X_pow, B.natDegree_minpoly, hbd]
  have hcast : ((aeval θ f : 𝓞 K) : K) = B.gen := by
    rw [hb]
    exact (aeval_algebraMap_apply K θ f).symm
  apply Int.cast_injective (α := ℚ)
  rw [Algebra.coe_norm_int, hcast, Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly B,
    ← hm, hbd, coeff_add, coeff_X_pow, Int.cast_neg, ← coeff_zero_eq_eval_zero]
  unfold G
  rw [coeff_map]
  norm_num

set_option maxHeartbeats 3200000 in
private theorem cert2 (θ : 𝓞 K) (hθ : θ ^ 7 = 2) (P : PowerBasis ℚ K)
    (hP : P.gen = (θ : K)) (hd : P.dim = 7) :
    ∃ f : ℤ[X], (2 : ℤ) ∣ f.eval 0 ∧ (Algebra.norm ℤ (aeval θ f)).natAbs = 2 := by
  let f : ℤ[X] := X
  let g : ℤ[X] := -2
  have hfd : f.natDegree = 1 := by dsimp [f]; compute_degree!
  have hgd : g.natDegree ≤ 6 := by dsimp [g]; compute_degree!
  refine ⟨f, ?_, ?_⟩
  · norm_num [f]
  · rw [cert_norm θ P hP hd f g (by omega) (by omega) (by omega)]
    · norm_num [g]
    · have ht : (θ : K) ^ 7 = 2 := by
        simpa only [map_pow, map_ofNat] using congrArg (algebraMap (𝓞 K) K) hθ
      simp only [f, g, map_neg, map_ofNat, aeval_X]
      linear_combination (1) * ht

set_option maxHeartbeats 3200000 in
private theorem cert3 (θ : 𝓞 K) (hθ : θ ^ 7 = 2) (P : PowerBasis ℚ K)
    (hP : P.gen = (θ : K)) (hd : P.dim = 7) :
    ∃ f : ℤ[X], (3 : ℤ) ∣ f.eval 2 ∧ (Algebra.norm ℤ (aeval θ f)).natAbs = 3 := by
  let f : ℤ[X] := 1 + X
  let g : ℤ[X] := -3 + 7 * X - 21 * X ^ 2 + 35 * X ^ 3 - 35 * X ^ 4 + 21 * X ^ 5 - 7 * X ^ 6
  have hfd : f.natDegree = 1 := by dsimp [f]; compute_degree!
  have hgd : g.natDegree ≤ 6 := by dsimp [g]; compute_degree!
  refine ⟨f, ?_, ?_⟩
  · norm_num [f]
  · rw [cert_norm θ P hP hd f g (by omega) (by omega) (by omega)]
    · norm_num [g]
    · have ht : (θ : K) ^ 7 = 2 := by
        simpa only [map_pow, map_ofNat] using congrArg (algebraMap (𝓞 K) K) hθ
      simp only [f, g, map_add, map_sub, map_pow, map_mul, map_neg, map_one, map_ofNat, aeval_X]
      linear_combination (1) * ht

set_option maxHeartbeats 3200000 in
private theorem cert5 (θ : 𝓞 K) (hθ : θ ^ 7 = 2) (P : PowerBasis ℚ K)
    (hP : P.gen = (θ : K)) (hd : P.dim = 7) :
    ∃ f : ℤ[X], (5 : ℤ) ∣ f.eval 3 ∧ (Algebra.norm ℤ (aeval θ f)).natAbs = 5 := by
  let f : ℤ[X] := -1 + X - X ^ 3 + X ^ 4 + X ^ 5 - X ^ 6
  let g : ℤ[X] := -5 + 77 * X - 119 * X ^ 2 - 35 * X ^ 3 + 91 * X ^ 4 + 49 * X ^ 5 + 7 * X ^ 6
  have hfd : f.natDegree = 6 := by dsimp [f]; compute_degree!
  have hgd : g.natDegree ≤ 6 := by dsimp [g]; compute_degree!
  refine ⟨f, ?_, ?_⟩
  · norm_num [f]
  · rw [cert_norm θ P hP hd f g (by omega) (by omega) (by omega)]
    · norm_num [g]
    · have ht : (θ : K) ^ 7 = 2 := by
        simpa only [map_pow, map_ofNat] using congrArg (algebraMap (𝓞 K) K) hθ
      simp only [f, g, map_add, map_sub, map_pow, map_mul, map_neg, map_one, map_ofNat, aeval_X]
      linear_combination (59 - 28 * (θ : K) - 63 * (θ : K) ^ 2 + 35 * (θ : K) ^ 3 + 140 * (θ : K) ^ 4 - 189 * (θ : K) ^ 5 -
        308 * (θ : K) ^ 6 +
        561 * (θ : K) ^ 7 + 336 * (θ : K) ^ 8 - 1190 * (θ : K) ^ 9 + 112 * (θ : K) ^ 10 + 1953 * (θ : K) ^ 11 -
        1421 * (θ : K) ^ 12 - 2009 * (θ : K) ^ 13 +
        3252 * (θ : K) ^ 14 + 511 * (θ : K) ^ 15 - 4172 * (θ : K) ^ 16 + 1981 * (θ : K) ^ 17 +
        3052 * (θ : K) ^ 18 - 3598 * (θ : K) ^ 19 - 714 * (θ : K) ^ 20 + 3289 * (θ : K) ^ 21 -
        1043 * (θ : K) ^ 22 - 1827 * (θ : K) ^ 23 +
        1463 * (θ : K) ^ 24 + 483 * (θ : K) ^ 25 - 994 * (θ : K) ^ 26 + 140 * (θ : K) ^ 27 + 405 * (θ : K) ^ 28 -
        210 * (θ : K) ^ 29 - 70 * (θ : K) ^ 30 +
        91 * (θ : K) ^ 31 - 14 * (θ : K) ^ 32 - 14 * (θ : K) ^ 33 + 7 * (θ : K) ^ 34 -
        (θ : K) ^ 35) * ht

set_option maxHeartbeats 3200000 in
private theorem cert7 (θ : 𝓞 K) (hθ : θ ^ 7 = 2) (P : PowerBasis ℚ K)
    (hP : P.gen = (θ : K)) (hd : P.dim = 7) :
    ∃ f : ℤ[X], (7 : ℤ) ∣ f.eval 2 ∧ (Algebra.norm ℤ (aeval θ f)).natAbs = 7 := by
  let f : ℤ[X] := 1 - X - X ^ 3 + X ^ 4
  let g : ℤ[X] := -7 + 203 * X - 245 * X ^ 2 + 189 * X ^ 3 - 91 * X ^ 4 + 35 * X ^ 5 - 7 * X ^ 6
  have hfd : f.natDegree = 4 := by dsimp [f]; compute_degree!
  have hgd : g.natDegree ≤ 6 := by dsimp [g]; compute_degree!
  refine ⟨f, ?_, ?_⟩
  · norm_num [f]
  · rw [cert_norm θ P hP hd f g (by omega) (by omega) (by omega)]
    · norm_num [g]
    · have ht : (θ : K) ^ 7 = 2 := by
        simpa only [map_pow, map_ofNat] using congrArg (algebraMap (𝓞 K) K) hθ
      simp only [f, g, map_add, map_sub, map_pow, map_mul, map_neg, map_one, map_ofNat, aeval_X]
      linear_combination (-39 + 28 * (θ : K) - 21 * (θ : K) ^ 2 + 63 * (θ : K) ^ 3 - 77 * (θ : K) ^ 4 + 154 * (θ : K) ^ 5 -
        154 * (θ : K) ^ 6 +
        191 * (θ : K) ^ 7 - 294 * (θ : K) ^ 8 + 287 * (θ : K) ^ 9 - 287 * (θ : K) ^ 10 + 301 * (θ : K) ^ 11 -
        280 * (θ : K) ^ 12 +
        252 * (θ : K) ^ 13 - 209 * (θ : K) ^ 14 + 168 * (θ : K) ^ 15 - 126 * (θ : K) ^ 16 + 77 * (θ : K) ^ 17 -
        42 * (θ : K) ^ 18 +
        21 * (θ : K) ^ 19 - 7 * (θ : K) ^ 20 + (θ : K) ^ 21) * ht

set_option maxHeartbeats 3200000 in
private theorem cert11 (θ : 𝓞 K) (hθ : θ ^ 7 = 2) (P : PowerBasis ℚ K)
    (hP : P.gen = (θ : K)) (hd : P.dim = 7) :
    ∃ f : ℤ[X], (11 : ℤ) ∣ f.eval 8 ∧ (Algebra.norm ℤ (aeval θ f)).natAbs = 11 := by
  let f : ℤ[X] := -1 + X - X ^ 3 + X ^ 5
  let g : ℤ[X] := -11 + 7 * X + 35 * X ^ 2 + 35 * X ^ 3 + 7 * X ^ 4 + 21 * X ^ 5 + 7 * X ^ 6
  have hfd : f.natDegree = 5 := by dsimp [f]; compute_degree!
  have hgd : g.natDegree ≤ 6 := by dsimp [g]; compute_degree!
  refine ⟨f, ?_, ?_⟩
  · norm_num [f]
  · rw [cert_norm θ P hP hd f g (by omega) (by omega) (by omega)]
    · norm_num [g]
    · have ht : (θ : K) ^ 7 = 2 := by
        simpa only [map_pow, map_ofNat] using congrArg (algebraMap (𝓞 K) K) hθ
      simp only [f, g, map_add, map_sub, map_pow, map_mul, map_neg, map_one, map_ofNat, aeval_X]
      linear_combination (13 - 42 * (θ : K) + 77 * (θ : K) ^ 2 - 14 * (θ : K) ^ 3 - 140 * (θ : K) ^ 4 + 126 * (θ : K) ^ 5 +
        175 * (θ : K) ^ 6 - 330 * (θ : K) ^ 7 - 35 * (θ : K) ^ 8 + 434 * (θ : K) ^ 9 -
        154 * (θ : K) ^ 10 - 420 * (θ : K) ^ 11 +
        329 * (θ : K) ^ 12 + 294 * (θ : K) ^ 13 - 389 * (θ : K) ^ 14 - 154 * (θ : K) ^ 15 + 357 * (θ : K) ^ 16 +
        56 * (θ : K) ^ 17 - 266 * (θ : K) ^ 18 - 14 * (θ : K) ^ 19 + 161 * (θ : K) ^ 20 + 2 * (θ : K) ^ 21 -
        77 * (θ : K) ^ 22 +
        28 * (θ : K) ^ 24 - 7 * (θ : K) ^ 26 + (θ : K) ^ 28) * ht

set_option maxHeartbeats 3200000 in
private theorem cert13 (θ : 𝓞 K) (hθ : θ ^ 7 = 2) (P : PowerBasis ℚ K)
    (hP : P.gen = (θ : K)) (hd : P.dim = 7) :
    ∃ f : ℤ[X], (13 : ℤ) ∣ f.eval 11 ∧ (Algebra.norm ℤ (aeval θ f)).natAbs = 13 := by
  let f : ℤ[X] := 1 - X - X ^ 2 - X ^ 3 + X ^ 5 + X ^ 6
  let g : ℤ[X] := -13 + 21 * X - 7 * X ^ 2 + 35 * X ^ 3 - 77 * X ^ 4 + 49 * X ^ 5 - 7 * X ^ 6
  have hfd : f.natDegree = 6 := by dsimp [f]; compute_degree!
  have hgd : g.natDegree ≤ 6 := by dsimp [g]; compute_degree!
  refine ⟨f, ?_, ?_⟩
  · norm_num [f]
  · rw [cert_norm θ P hP hd f g (by omega) (by omega) (by omega)]
    · norm_num [g]
    · have ht : (θ : K) ^ 7 = 2 := by
        simpa only [map_pow, map_ofNat] using congrArg (algebraMap (𝓞 K) K) hθ
      simp only [f, g, map_add, map_sub, map_pow, map_mul, map_neg, map_one, map_ofNat, aeval_X]
      linear_combination (-1 + 7 * (θ : K) - 14 * (θ : K) ^ 2 + 21 * (θ : K) ^ 3 + 56 * (θ : K) ^ 4 + 105 * (θ : K) ^ 5 -
        14 * (θ : K) ^ 6 - 322 * (θ : K) ^ 7 - 560 * (θ : K) ^ 8 - 175 * (θ : K) ^ 9 +
        826 * (θ : K) ^ 10 + 1729 * (θ : K) ^ 11 + 1281 * (θ : K) ^ 12 - 763 * (θ : K) ^ 13 -
        2957 * (θ : K) ^ 14 - 3199 * (θ : K) ^ 15 - 861 * (θ : K) ^ 16 +
        2422 * (θ : K) ^ 17 + 3983 * (θ : K) ^ 18 + 2653 * (θ : K) ^ 19 - 280 * (θ : K) ^ 20 -
        2458 * (θ : K) ^ 21 - 2555 * (θ : K) ^ 22 - 1071 * (θ : K) ^ 23 +
        511 * (θ : K) ^ 24 + 1148 * (θ : K) ^ 25 + 840 * (θ : K) ^ 26 + 210 * (θ : K) ^ 27 -
        200 * (θ : K) ^ 28 - 259 * (θ : K) ^ 29 - 133 * (θ : K) ^ 30 - 14 * (θ : K) ^ 31 +
        28 * (θ : K) ^ 32 + 21 * (θ : K) ^ 33 + 7 * (θ : K) ^ 34 + (θ : K) ^ 35) * ht

set_option maxHeartbeats 3200000 in
private theorem cert17 (θ : 𝓞 K) (hθ : θ ^ 7 = 2) (P : PowerBasis ℚ K)
    (hP : P.gen = (θ : K)) (hd : P.dim = 7) :
    ∃ f : ℤ[X], (17 : ℤ) ∣ f.eval 9 ∧ (Algebra.norm ℤ (aeval θ f)).natAbs = 17 := by
  let f : ℤ[X] := 1 - X - X ^ 2 + X ^ 6
  let g : ℤ[X] := -17 - 7 * X + 49 * X ^ 2 + 105 * X ^ 3 - 77 * X ^ 4 + 35 * X ^ 5 - 7 * X ^ 6
  have hfd : f.natDegree = 6 := by dsimp [f]; compute_degree!
  have hgd : g.natDegree ≤ 6 := by dsimp [g]; compute_degree!
  refine ⟨f, ?_, ?_⟩
  · norm_num [f]
  · rw [cert_norm θ P hP hd f g (by omega) (by omega) (by omega)]
    · norm_num [g]
    · have ht : (θ : K) ^ 7 = 2 := by
        simpa only [map_pow, map_ofNat] using congrArg (algebraMap (𝓞 K) K) hθ
      simp only [f, g, map_add, map_sub, map_pow, map_mul, map_neg, map_one, map_ofNat, aeval_X]
      linear_combination (-41 + 119 * (θ : K) + 35 * (θ : K) ^ 2 - 147 * (θ : K) ^ 3 - 35 * (θ : K) ^ 4 + 14 * (θ : K) ^ 5 -
        147 * (θ : K) ^ 6 +
        162 * (θ : K) ^ 7 + 224 * (θ : K) ^ 8 - 7 * (θ : K) ^ 9 + 21 * (θ : K) ^ 10 + 28 * (θ : K) ^ 11 -
        224 * (θ : K) ^ 12 - 168 * (θ : K) ^ 13 - 27 * (θ : K) ^ 14 - 56 * (θ : K) ^ 15 +
        70 * (θ : K) ^ 16 + 210 * (θ : K) ^ 17 + 112 * (θ : K) ^ 18 + 49 * (θ : K) ^ 19 + 7 * (θ : K) ^ 20 -
        101 * (θ : K) ^ 21 - 105 * (θ : K) ^ 22 - 35 * (θ : K) ^ 23 - 14 * (θ : K) ^ 24 +
        21 * (θ : K) ^ 25 + 42 * (θ : K) ^ 26 + 21 * (θ : K) ^ 27 + 2 * (θ : K) ^ 28 -
        7 * (θ : K) ^ 30 - 7 * (θ : K) ^ 31 +
        (θ : K) ^ 35) * ht

set_option maxHeartbeats 3200000 in
private theorem cert19 (θ : 𝓞 K) (hθ : θ ^ 7 = 2) (P : PowerBasis ℚ K)
    (hP : P.gen = (θ : K)) (hd : P.dim = 7) :
    ∃ f : ℤ[X], (19 : ℤ) ∣ f.eval 3 ∧ (Algebra.norm ℤ (aeval θ f)).natAbs = 19 := by
  let f : ℤ[X] := 1 - X - X ^ 4 + X ^ 6
  let g : ℤ[X] := -19 + 147 * X - 343 * X ^ 2 + 329 * X ^ 3 - 133 * X ^ 4 + 35 * X ^ 5 - 7 * X ^ 6
  have hfd : f.natDegree = 6 := by dsimp [f]; compute_degree!
  have hgd : g.natDegree ≤ 6 := by dsimp [g]; compute_degree!
  refine ⟨f, ?_, ?_⟩
  · norm_num [f]
  · rw [cert_norm θ P hP hd f g (by omega) (by omega) (by omega)]
    · norm_num [g]
    · have ht : (θ : K) ^ 7 = 2 := by
        simpa only [map_pow, map_ofNat] using congrArg (algebraMap (𝓞 K) K) hθ
      simp only [f, g, map_add, map_sub, map_pow, map_mul, map_neg, map_one, map_ofNat, aeval_X]
      linear_combination (-5 + 28 * (θ : K) - 56 * (θ : K) ^ 2 + 21 * (θ : K) ^ 3 + 42 * (θ : K) ^ 4 - 105 * (θ : K) ^ 5 +
        35 * (θ : K) ^ 6 + 166 * (θ : K) ^ 7 - 70 * (θ : K) ^ 8 - 21 * (θ : K) ^ 9 + 175 * (θ : K) ^ 10 -
        35 * (θ : K) ^ 11 - 259 * (θ : K) ^ 12 +
        7 * (θ : K) ^ 13 + 174 * (θ : K) ^ 14 - 154 * (θ : K) ^ 15 - 126 * (θ : K) ^ 16 + 301 * (θ : K) ^ 17 +
        63 * (θ : K) ^ 18 - 308 * (θ : K) ^ 19 + 77 * (θ : K) ^ 20 + 227 * (θ : K) ^ 21 -
        175 * (θ : K) ^ 22 - 98 * (θ : K) ^ 23 +
        182 * (θ : K) ^ 24 - 119 * (θ : K) ^ 26 + 35 * (θ : K) ^ 27 + 44 * (θ : K) ^ 28 -
        35 * (θ : K) ^ 29 - 7 * (θ : K) ^ 30 +
        21 * (θ : K) ^ 31 - 7 * (θ : K) ^ 33 + (θ : K) ^ 35) * ht

set_option maxHeartbeats 3200000 in
private theorem cert23 (θ : 𝓞 K) (hθ : θ ^ 7 = 2) (P : PowerBasis ℚ K)
    (hP : P.gen = (θ : K)) (hd : P.dim = 7) :
    ∃ f : ℤ[X], (23 : ℤ) ∣ f.eval 3 ∧ (Algebra.norm ℤ (aeval θ f)).natAbs = 23 := by
  let f : ℤ[X] := -1 + X - X ^ 2 + X ^ 3 - X ^ 5 + X ^ 6
  let g : ℤ[X] := -23 + 105 * X - 217 * X ^ 2 + 259 * X ^ 3 - 35 * X ^ 4 - 7 * X ^ 5 + 7 * X ^ 6
  have hfd : f.natDegree = 6 := by dsimp [f]; compute_degree!
  have hgd : g.natDegree ≤ 6 := by dsimp [g]; compute_degree!
  refine ⟨f, ?_, ?_⟩
  · norm_num [f]
  · rw [cert_norm θ P hP hd f g (by omega) (by omega) (by omega)]
    · norm_num [g]
    · have ht : (θ : K) ^ 7 = 2 := by
        simpa only [map_pow, map_ofNat] using congrArg (algebraMap (𝓞 K) K) hθ
      simp only [f, g, map_add, map_sub, map_pow, map_mul, map_neg, map_one, map_ofNat, aeval_X]
      linear_combination (313 - 693 * (θ : K) + 1218 * (θ : K) ^ 2 - 1855 * (θ : K) ^ 3 + 1876 * (θ : K) ^ 4 -
        875 * (θ : K) ^ 5 - 854 * (θ : K) ^ 6 +
        2690 * (θ : K) ^ 7 - 4060 * (θ : K) ^ 8 + 3773 * (θ : K) ^ 9 - 1498 * (θ : K) ^ 10 -
        1547 * (θ : K) ^ 11 +
        3843 * (θ : K) ^ 12 - 4375 * (θ : K) ^ 13 + 2861 * (θ : K) ^ 14 + 21 * (θ : K) ^ 15 -
        2639 * (θ : K) ^ 16 +
        3598 * (θ : K) ^ 17 - 2639 * (θ : K) ^ 18 + 581 * (θ : K) ^ 19 + 1344 * (θ : K) ^ 20 -
        2210 * (θ : K) ^ 21 +
        1799 * (θ : K) ^ 22 - 595 * (θ : K) ^ 23 - 567 * (θ : K) ^ 24 + 1036 * (θ : K) ^ 25 -
        756 * (θ : K) ^ 26 +
        182 * (θ : K) ^ 27 + 204 * (θ : K) ^ 28 - 259 * (θ : K) ^ 29 + 133 * (θ : K) ^ 30 -
        14 * (θ : K) ^ 31 - 28 * (θ : K) ^ 32 +
        21 * (θ : K) ^ 33 - 7 * (θ : K) ^ 34 + (θ : K) ^ 35) * ht

set_option maxHeartbeats 3200000 in
private theorem cert31 (θ : 𝓞 K) (hθ : θ ^ 7 = 2) (P : PowerBasis ℚ K)
    (hP : P.gen = (θ : K)) (hd : P.dim = 7) :
    ∃ f : ℤ[X], (31 : ℤ) ∣ f.eval 8 ∧ (Algebra.norm ℤ (aeval θ f)).natAbs = 31 := by
  let f : ℤ[X] := -1 + X + X ^ 3 + X ^ 6
  let g : ℤ[X] := -31 - 175 * X - 301 * X ^ 2 - 161 * X ^ 3 - 49 * X ^ 4 + 7 * X ^ 5 + 7 * X ^ 6
  have hfd : f.natDegree = 6 := by dsimp [f]; compute_degree!
  have hgd : g.natDegree ≤ 6 := by dsimp [g]; compute_degree!
  refine ⟨f, ?_, ?_⟩
  · norm_num [f]
  · rw [cert_norm θ P hP hd f g (by omega) (by omega) (by omega)]
    · norm_num [g]
    · have ht : (θ : K) ^ 7 = 2 := by
        simpa only [map_pow, map_ofNat] using congrArg (algebraMap (𝓞 K) K) hθ
      simp only [f, g, map_add, map_sub, map_pow, map_mul, map_neg, map_one, map_ofNat, aeval_X]
      linear_combination (23 - 70 * (θ : K) + 49 * (θ : K) ^ 2 - 70 * (θ : K) ^ 3 + 105 * (θ : K) ^ 4 + 7 * (θ : K) ^ 5 +
        7 * (θ : K) ^ 6 + 144 * (θ : K) ^ 7 + 7 * (θ : K) ^ 8 + 217 * (θ : K) ^ 9 + 28 * (θ : K) ^ 10 +
        196 * (θ : K) ^ 11 + 196 * (θ : K) ^ 12 + 105 * (θ : K) ^ 13 + 303 * (θ : K) ^ 14 + 91 * (θ : K) ^ 15 +
        280 * (θ : K) ^ 16 + 203 * (θ : K) ^ 17 + 105 * (θ : K) ^ 18 + 280 * (θ : K) ^ 19 + 70 * (θ : K) ^ 20 +
        144 * (θ : K) ^ 21 + 147 * (θ : K) ^ 22 + 35 * (θ : K) ^ 23 + 105 * (θ : K) ^ 24 + 35 * (θ : K) ^ 25 +
        35 * (θ : K) ^ 26 + 42 * (θ : K) ^ 27 + 2 * (θ : K) ^ 28 + 21 * (θ : K) ^ 29 + 7 * (θ : K) ^ 30 +
        7 * (θ : K) ^ 32 + (θ : K) ^ 35) * ht

set_option maxHeartbeats 3200000 in
private theorem cert37 (θ : 𝓞 K) (hθ : θ ^ 7 = 2) (P : PowerBasis ℚ K)
    (hP : P.gen = (θ : K)) (hd : P.dim = 7) :
    ∃ f : ℤ[X], (37 : ℤ) ∣ f.eval 22 ∧ (Algebra.norm ℤ (aeval θ f)).natAbs = 37 := by
  let f : ℤ[X] := -1 + X + X ^ 2 + X ^ 5
  let g : ℤ[X] := -37 - 91 * X - 133 * X ^ 2 - 119 * X ^ 3 - 49 * X ^ 4 + 7 * X ^ 5 + 7 * X ^ 6
  have hfd : f.natDegree = 5 := by dsimp [f]; compute_degree!
  have hgd : g.natDegree ≤ 6 := by dsimp [g]; compute_degree!
  refine ⟨f, ?_, ?_⟩
  · norm_num [f]
  · rw [cert_norm θ P hP hd f g (by omega) (by omega) (by omega)]
    · norm_num [g]
    · have ht : (θ : K) ^ 7 = 2 := by
        simpa only [map_pow, map_ofNat] using congrArg (algebraMap (𝓞 K) K) hθ
      simp only [f, g, map_add, map_sub, map_pow, map_mul, map_neg, map_one, map_ofNat, aeval_X]
      linear_combination (5 - 7 * (θ : K) + 21 * (θ : K) ^ 2 + 35 * (θ : K) ^ 3 - 28 * (θ : K) ^ 4 - 35 * (θ : K) ^ 5 +
        112 * (θ : K) ^ 6 + 93 * (θ : K) ^ 7 - 28 * (θ : K) ^ 8 + 91 * (θ : K) ^ 9 + 259 * (θ : K) ^ 10 +
        140 * (θ : K) ^ 11 + 70 * (θ : K) ^ 12 + 189 * (θ : K) ^ 13 + 228 * (θ : K) ^ 14 + 112 * (θ : K) ^ 15 +
        70 * (θ : K) ^ 16 + 119 * (θ : K) ^ 17 + 105 * (θ : K) ^ 18 + 35 * (θ : K) ^ 19 + 21 * (θ : K) ^ 20 +
        44 * (θ : K) ^ 21 + 21 * (θ : K) ^ 22 + 7 * (θ : K) ^ 24 + 7 * (θ : K) ^ 25 + (θ : K) ^ 28) * ht

set_option maxHeartbeats 3200000 in
private theorem cert41 (θ : 𝓞 K) (hθ : θ ^ 7 = 2) (P : PowerBasis ℚ K)
    (hP : P.gen = (θ : K)) (hd : P.dim = 7) :
    ∃ f : ℤ[X], (41 : ℤ) ∣ f.eval 8 ∧ (Algebra.norm ℤ (aeval θ f)).natAbs = 41 := by
  let f : ℤ[X] := -1 + X ^ 2 + X ^ 5 - X ^ 6
  let g : ℤ[X] := -41 + 833 * X + 357 * X ^ 2 - 105 * X ^ 3 - 63 * X ^ 4 + 7 * X ^ 5 + 7 * X ^ 6
  have hfd : f.natDegree = 6 := by dsimp [f]; compute_degree!
  have hgd : g.natDegree ≤ 6 := by dsimp [g]; compute_degree!
  refine ⟨f, ?_, ?_⟩
  · norm_num [f]
  · rw [cert_norm θ P hP hd f g (by omega) (by omega) (by omega)]
    · norm_num [g]
    · have ht : (θ : K) ^ 7 = 2 := by
        simpa only [map_pow, map_ofNat] using congrArg (algebraMap (𝓞 K) K) hθ
      simp only [f, g, map_add, map_sub, map_pow, map_mul, map_neg, map_one, map_ofNat, aeval_X]
      linear_combination (238 - 28 * (θ : K) ^ 2 - 154 * (θ : K) ^ 4 - 28 * (θ : K) ^ 5 - 28 * (θ : K) ^ 6 -
        189 * (θ : K) ^ 7 +
        322 * (θ : K) ^ 8 - 182 * (θ : K) ^ 9 + 21 * (θ : K) ^ 10 + 287 * (θ : K) ^ 11 -
        392 * (θ : K) ^ 12 +
        357 * (θ : K) ^ 13 - 214 * (θ : K) ^ 14 - 63 * (θ : K) ^ 15 + 231 * (θ : K) ^ 16 -
        245 * (θ : K) ^ 17 +
        105 * (θ : K) ^ 18 + 42 * (θ : K) ^ 19 - 84 * (θ : K) ^ 20 + 68 * (θ : K) ^ 21 + 7 * (θ : K) ^ 22 -
        98 * (θ : K) ^ 23 +
        154 * (θ : K) ^ 24 - 133 * (θ : K) ^ 25 + 21 * (θ : K) ^ 26 + 98 * (θ : K) ^ 27 -
        141 * (θ : K) ^ 28 +
        98 * (θ : K) ^ 29 - 21 * (θ : K) ^ 30 - 28 * (θ : K) ^ 31 + 35 * (θ : K) ^ 32 -
        21 * (θ : K) ^ 33 +
        7 * (θ : K) ^ 34 - (θ : K) ^ 35) * ht

set_option maxHeartbeats 3200000 in
private theorem cert47 (θ : 𝓞 K) (hθ : θ ^ 7 = 2) (P : PowerBasis ℚ K)
    (hP : P.gen = (θ : K)) (hd : P.dim = 7) :
    ∃ f : ℤ[X], (47 : ℤ) ∣ f.eval 37 ∧ (Algebra.norm ℤ (aeval θ f)).natAbs = 47 := by
  let f : ℤ[X] := -1 + X ^ 2 + X ^ 3 + X ^ 4 - X ^ 6
  let g : ℤ[X] := -47 + 133 * X - 147 * X ^ 2 + 91 * X ^ 3 - 49 * X ^ 4 + 7 * X ^ 5 + 7 * X ^ 6
  have hfd : f.natDegree = 6 := by dsimp [f]; compute_degree!
  have hgd : g.natDegree ≤ 6 := by dsimp [g]; compute_degree!
  refine ⟨f, ?_, ?_⟩
  · norm_num [f]
  · rw [cert_norm θ P hP hd f g (by omega) (by omega) (by omega)]
    · norm_num [g]
    · have ht : (θ : K) ^ 7 = 2 := by
        simpa only [map_pow, map_ofNat] using congrArg (algebraMap (𝓞 K) K) hθ
      simp only [f, g, map_add, map_sub, map_pow, map_mul, map_neg, map_one, map_ofNat, aeval_X]
      linear_combination (234 - 448 * (θ : K) ^ 2 - 448 * (θ : K) ^ 3 - 98 * (θ : K) ^ 4 + 700 * (θ : K) ^ 5 + 1372 * (θ : K) ^ 6 +
        439 * (θ : K) ^ 7 - 1099 * (θ : K) ^ 8 - 1778 * (θ : K) ^ 9 - 1225 * (θ : K) ^ 10 + 476 * (θ : K) ^ 11 +
        1918 * (θ : K) ^ 12 + 1680 * (θ : K) ^ 13 + 401 * (θ : K) ^ 14 - 882 * (θ : K) ^ 15 -
        1435 * (θ : K) ^ 16 - 1001 * (θ : K) ^ 17 - 105 * (θ : K) ^ 18 +
        616 * (θ : K) ^ 19 + 826 * (θ : K) ^ 20 + 501 * (θ : K) ^ 21 - 28 * (θ : K) ^ 22 -
        392 * (θ : K) ^ 23 - 378 * (θ : K) ^ 24 - 105 * (θ : K) ^ 25 +
        119 * (θ : K) ^ 26 + 154 * (θ : K) ^ 27 + 61 * (θ : K) ^ 28 - 28 * (θ : K) ^ 29 -
        42 * (θ : K) ^ 30 - 14 * (θ : K) ^ 31 +
        7 * (θ : K) ^ 32 + 7 * (θ : K) ^ 33 - (θ : K) ^ 35) * ht

set_option maxHeartbeats 3200000 in
private theorem cert53 (θ : 𝓞 K) (hθ : θ ^ 7 = 2) (P : PowerBasis ℚ K)
    (hP : P.gen = (θ : K)) (hd : P.dim = 7) :
    ∃ f : ℤ[X], (53 : ℤ) ∣ f.eval 14 ∧ (Algebra.norm ℤ (aeval θ f)).natAbs = 53 := by
  let f : ℤ[X] := 1 + X ^ 2 - X ^ 6
  let g : ℤ[X] := -53 + 175 * X - 161 * X ^ 2 + 147 * X ^ 3 - 63 * X ^ 4 + 21 * X ^ 5 - 7 * X ^ 6
  have hfd : f.natDegree = 6 := by dsimp [f]; compute_degree!
  have hgd : g.natDegree ≤ 6 := by dsimp [g]; compute_degree!
  refine ⟨f, ?_, ?_⟩
  · norm_num [f]
  · rw [cert_norm θ P hP hd f g (by omega) (by omega) (by omega)]
    · norm_num [g]
    · have ht : (θ : K) ^ 7 = 2 := by
        simpa only [map_pow, map_ofNat] using congrArg (algebraMap (𝓞 K) K) hθ
      simp only [f, g, map_add, map_sub, map_pow, map_mul, map_neg, map_one, map_ofNat, aeval_X]
      linear_combination (-30 - 56 * (θ : K) ^ 2 - 14 * (θ : K) ^ 4 + 56 * (θ : K) ^ 6 - 15 * (θ : K) ^ 7 + 42 * (θ : K) ^ 8 -
        28 * (θ : K) ^ 9 - 7 * (θ : K) ^ 11 - 70 * (θ : K) ^ 12 +
        28 * (θ : K) ^ 13 - 8 * (θ : K) ^ 14 + 21 * (θ : K) ^ 15 + 70 * (θ : K) ^ 16 -
        35 * (θ : K) ^ 19 - 42 * (θ : K) ^ 20 - 4 * (θ : K) ^ 21 +
        35 * (θ : K) ^ 23 + 14 * (θ : K) ^ 24 - 21 * (θ : K) ^ 27 - 2 * (θ : K) ^ 28 + 7 * (θ : K) ^ 31 -
        (θ : K) ^ 35) * ht

set_option maxHeartbeats 3200000 in
private theorem cert59 (θ : 𝓞 K) (hθ : θ ^ 7 = 2) (P : PowerBasis ℚ K)
    (hP : P.gen = (θ : K)) (hd : P.dim = 7) :
    ∃ f : ℤ[X], (59 : ℤ) ∣ f.eval 11 ∧ (Algebra.norm ℤ (aeval θ f)).natAbs = 59 := by
  let f : ℤ[X] := 1 - X ^ 2 + X ^ 3 + X ^ 4 - X ^ 5
  let g : ℤ[X] := -59 - 105 * X + 7 * X ^ 2 + 119 * X ^ 3 + 63 * X ^ 4 - 7 * X ^ 5 - 7 * X ^ 6
  have hfd : f.natDegree = 5 := by dsimp [f]; compute_degree!
  have hgd : g.natDegree ≤ 6 := by dsimp [g]; compute_degree!
  refine ⟨f, ?_, ?_⟩
  · norm_num [f]
  · rw [cert_norm θ P hP hd f g (by omega) (by omega) (by omega)]
    · norm_num [g]
    · have ht : (θ : K) ^ 7 = 2 := by
        simpa only [map_pow, map_ofNat] using congrArg (algebraMap (𝓞 K) K) hθ
      simp only [f, g, map_add, map_sub, map_pow, map_mul, map_neg, map_one, map_ofNat, aeval_X]
      linear_combination (-6 + 224 * (θ : K) ^ 2 - 224 * (θ : K) ^ 3 - 518 * (θ : K) ^ 4 + 812 * (θ : K) ^ 5 + 392 * (θ : K) ^ 6 -
        1473 * (θ : K) ^ 7 +
        315 * (θ : K) ^ 8 + 1400 * (θ : K) ^ 9 - 966 * (θ : K) ^ 10 - 525 * (θ : K) ^ 11 + 763 * (θ : K) ^ 12 -
        182 * (θ : K) ^ 13 +
        48 * (θ : K) ^ 14 + 98 * (θ : K) ^ 15 - 560 * (θ : K) ^ 16 + 406 * (θ : K) ^ 17 + 364 * (θ : K) ^ 18 -
        574 * (θ : K) ^ 19 +
        28 * (θ : K) ^ 20 + 342 * (θ : K) ^ 21 - 168 * (θ : K) ^ 22 - 77 * (θ : K) ^ 23 + 91 * (θ : K) ^ 24 -
        14 * (θ : K) ^ 25 - 14 * (θ : K) ^ 26 +
        7 * (θ : K) ^ 27 - (θ : K) ^ 28) * ht

set_option maxHeartbeats 3200000 in
private theorem cert61 (θ : 𝓞 K) (hθ : θ ^ 7 = 2) (P : PowerBasis ℚ K)
    (hP : P.gen = (θ : K)) (hd : P.dim = 7) :
    ∃ f : ℤ[X], (61 : ℤ) ∣ f.eval 43 ∧ (Algebra.norm ℤ (aeval θ f)).natAbs = 61 := by
  let f : ℤ[X] := -1 + X + X ^ 2
  let g : ℤ[X] := -61 - 105 * X - 49 * X ^ 2 + 21 * X ^ 3 + 35 * X ^ 4 + 21 * X ^ 5 + 7 * X ^ 6
  have hfd : f.natDegree = 2 := by dsimp [f]; compute_degree!
  have hgd : g.natDegree ≤ 6 := by dsimp [g]; compute_degree!
  refine ⟨f, ?_, ?_⟩
  · norm_num [f]
  · rw [cert_norm θ P hP hd f g (by omega) (by omega) (by omega)]
    · norm_num [g]
    · have ht : (θ : K) ^ 7 = 2 := by
        simpa only [map_pow, map_ofNat] using congrArg (algebraMap (𝓞 K) K) hθ
      simp only [f, g, map_add, map_sub, map_pow, map_mul, map_neg, map_one, map_ofNat, aeval_X]
      linear_combination (3 + 7 * (θ : K) + 21 * (θ : K) ^ 2 + 35 * (θ : K) ^ 3 + 35 * (θ : K) ^ 4 + 21 * (θ : K) ^ 5 +
        7 * (θ : K) ^ 6 + (θ : K) ^ 7) * ht

set_option maxHeartbeats 3200000 in
private theorem cert67 (θ : 𝓞 K) (hθ : θ ^ 7 = 2) (P : PowerBasis ℚ K)
    (hP : P.gen = (θ : K)) (hd : P.dim = 7) :
    ∃ f : ℤ[X], (67 : ℤ) ∣ f.eval 13 ∧ (Algebra.norm ℤ (aeval θ f)).natAbs = 67 := by
  let f : ℤ[X] := -1 + X ^ 2 - X ^ 3 + X ^ 4
  let g : ℤ[X] := -67 + 49 * X + 273 * X ^ 2 + 259 * X ^ 3 + 119 * X ^ 4 + 35 * X ^ 5 + 7 * X ^ 6
  have hfd : f.natDegree = 4 := by dsimp [f]; compute_degree!
  have hgd : g.natDegree ≤ 6 := by dsimp [g]; compute_degree!
  refine ⟨f, ?_, ?_⟩
  · norm_num [f]
  · rw [cert_norm θ P hP hd f g (by omega) (by omega) (by omega)]
    · norm_num [g]
    · have ht : (θ : K) ^ 7 = 2 := by
        simpa only [map_pow, map_ofNat] using congrArg (algebraMap (𝓞 K) K) hθ
      simp only [f, g, map_add, map_sub, map_pow, map_mul, map_neg, map_one, map_ofNat, aeval_X]
      linear_combination (6 + 28 * (θ : K) ^ 2 - 28 * (θ : K) ^ 3 + 56 * (θ : K) ^ 4 - 56 * (θ : K) ^ 5 + 70 * (θ : K) ^ 6 -
        11 * (θ : K) ^ 7 - 63 * (θ : K) ^ 8 +
        140 * (θ : K) ^ 9 - 175 * (θ : K) ^ 10 + 217 * (θ : K) ^ 11 - 280 * (θ : K) ^ 12 + 357 * (θ : K) ^ 13 -
        391 * (θ : K) ^ 14 +
        357 * (θ : K) ^ 15 - 266 * (θ : K) ^ 16 + 161 * (θ : K) ^ 17 - 77 * (θ : K) ^ 18 + 28 * (θ : K) ^ 19 -
        7 * (θ : K) ^ 20 +
        (θ : K) ^ 21) * ht

set_option maxHeartbeats 3200000 in
private theorem cert73 (θ : 𝓞 K) (hθ : θ ^ 7 = 2) (P : PowerBasis ℚ K)
    (hP : P.gen = (θ : K)) (hd : P.dim = 7) :
    ∃ f : ℤ[X], (73 : ℤ) ∣ f.eval 16 ∧ (Algebra.norm ℤ (aeval θ f)).natAbs = 73 := by
  let f : ℤ[X] := 1 + X ^ 3 + X ^ 6
  let g : ℤ[X] := -73 + 7 * X + 35 * X ^ 2 - 21 * X ^ 3 - 35 * X ^ 4 + 21 * X ^ 5 - 7 * X ^ 6
  have hfd : f.natDegree = 6 := by dsimp [f]; compute_degree!
  have hgd : g.natDegree ≤ 6 := by dsimp [g]; compute_degree!
  refine ⟨f, ?_, ?_⟩
  · norm_num [f]
  · rw [cert_norm θ P hP hd f g (by omega) (by omega) (by omega)]
    · norm_num [g]
    · have ht : (θ : K) ^ 7 = 2 := by
        simpa only [map_pow, map_ofNat] using congrArg (algebraMap (𝓞 K) K) hθ
      simp only [f, g, map_add, map_sub, map_pow, map_mul, map_neg, map_one, map_ofNat, aeval_X]
      linear_combination (36 + 28 * (θ : K) ^ 3 + 84 * (θ : K) ^ 6 + 18 * (θ : K) ^ 7 + 140 * (θ : K) ^ 9 + 14 * (θ : K) ^ 10 +
        140 * (θ : K) ^ 12 + 42 * (θ : K) ^ 13 + 9 * (θ : K) ^ 14 + 84 * (θ : K) ^ 15 + 70 * (θ : K) ^ 16 +
        7 * (θ : K) ^ 17 + 28 * (θ : K) ^ 18 + 70 * (θ : K) ^ 19 + 21 * (θ : K) ^ 20 + 4 * (θ : K) ^ 21 +
        42 * (θ : K) ^ 22 + 35 * (θ : K) ^ 23 + 14 * (θ : K) ^ 25 + 35 * (θ : K) ^ 26 + 2 * (θ : K) ^ 28 +
        21 * (θ : K) ^ 29 + 7 * (θ : K) ^ 32 + (θ : K) ^ 35) * ht

set_option maxHeartbeats 3200000 in
private theorem cert79 (θ : 𝓞 K) (hθ : θ ^ 7 = 2) (P : PowerBasis ℚ K)
    (hP : P.gen = (θ : K)) (hd : P.dim = 7) :
    ∃ f : ℤ[X], (79 : ℤ) ∣ f.eval 13 ∧ (Algebra.norm ℤ (aeval θ f)).natAbs = 79 := by
  let f : ℤ[X] := 1 - X - X ^ 2 + X ^ 4 + X ^ 5 + X ^ 6
  let g : ℤ[X] := -79 + 273 * X - 553 * X ^ 2 + 539 * X ^ 3 - 245 * X ^ 4 + 49 * X ^ 5 - 7 * X ^ 6
  have hfd : f.natDegree = 6 := by dsimp [f]; compute_degree!
  have hgd : g.natDegree ≤ 6 := by dsimp [g]; compute_degree!
  refine ⟨f, ?_, ?_⟩
  · norm_num [f]
  · rw [cert_norm θ P hP hd f g (by omega) (by omega) (by omega)]
    · norm_num [g]
    · have ht : (θ : K) ^ 7 = 2 := by
        simpa only [map_pow, map_ofNat] using congrArg (algebraMap (𝓞 K) K) hθ
      simp only [f, g, map_add, map_sub, map_pow, map_mul, map_neg, map_one, map_ofNat, aeval_X]
      linear_combination (11 + 7 * (θ : K) + 7 * (θ : K) ^ 2 - 28 * (θ : K) ^ 3 - 56 * (θ : K) ^ 4 + 63 * (θ : K) ^ 5 +
        329 * (θ : K) ^ 6 + 398 * (θ : K) ^ 7 - 112 * (θ : K) ^ 8 - 1078 * (θ : K) ^ 9 -
        1694 * (θ : K) ^ 10 - 1015 * (θ : K) ^ 11 +
        1043 * (θ : K) ^ 12 + 3157 * (θ : K) ^ 13 + 3612 * (θ : K) ^ 14 + 1638 * (θ : K) ^ 15 -
        1687 * (θ : K) ^ 16 - 4207 * (θ : K) ^ 17 - 4270 * (θ : K) ^ 18 - 1995 * (θ : K) ^ 19 +
        1001 * (θ : K) ^ 20 + 2877 * (θ : K) ^ 21 + 2849 * (θ : K) ^ 22 + 1463 * (θ : K) ^ 23 -
        119 * (θ : K) ^ 24 - 1008 * (θ : K) ^ 25 - 1043 * (θ : K) ^ 26 - 588 * (θ : K) ^ 27 -
        102 * (θ : K) ^ 28 +
        168 * (θ : K) ^ 29 + 217 * (θ : K) ^ 30 + 154 * (θ : K) ^ 31 + 77 * (θ : K) ^ 32 + 28 * (θ : K) ^ 33 +
        7 * (θ : K) ^ 34 + (θ : K) ^ 35) * ht

set_option maxHeartbeats 3200000 in
private theorem cert83 (θ : 𝓞 K) (hθ : θ ^ 7 = 2) (P : PowerBasis ℚ K)
    (hP : P.gen = (θ : K)) (hd : P.dim = 7) :
    ∃ f : ℤ[X], (83 : ℤ) ∣ f.eval 19 ∧ (Algebra.norm ℤ (aeval θ f)).natAbs = 83 := by
  let f : ℤ[X] := -1 + X - X ^ 2 + X ^ 4
  let g : ℤ[X] := -83 + 105 * X + 245 * X ^ 2 + 175 * X ^ 3 + 63 * X ^ 4 + 21 * X ^ 5 + 7 * X ^ 6
  have hfd : f.natDegree = 4 := by dsimp [f]; compute_degree!
  have hgd : g.natDegree ≤ 6 := by dsimp [g]; compute_degree!
  refine ⟨f, ?_, ?_⟩
  · norm_num [f]
  · rw [cert_norm θ P hP hd f g (by omega) (by omega) (by omega)]
    · norm_num [g]
    · have ht : (θ : K) ^ 7 = 2 := by
        simpa only [map_pow, map_ofNat] using congrArg (algebraMap (𝓞 K) K) hθ
      simp only [f, g, map_add, map_sub, map_pow, map_mul, map_neg, map_one, map_ofNat, aeval_X]
      linear_combination (35 + 21 * (θ : K) - 7 * (θ : K) ^ 2 - 42 * (θ : K) ^ 3 + 63 * (θ : K) ^ 4 + 42 * (θ : K) ^ 5 -
        140 * (θ : K) ^ 6 +
        101 * (θ : K) ^ 7 + 140 * (θ : K) ^ 8 - 224 * (θ : K) ^ 9 + 7 * (θ : K) ^ 10 + 203 * (θ : K) ^ 11 -
        119 * (θ : K) ^ 12 - 70 * (θ : K) ^ 13 +
        107 * (θ : K) ^ 14 - 14 * (θ : K) ^ 15 - 42 * (θ : K) ^ 16 + 21 * (θ : K) ^ 17 + 7 * (θ : K) ^ 18 -
        7 * (θ : K) ^ 19 +
        (θ : K) ^ 21) * ht

set_option maxHeartbeats 3200000 in
private theorem cert89 (θ : 𝓞 K) (hθ : θ ^ 7 = 2) (P : PowerBasis ℚ K)
    (hP : P.gen = (θ : K)) (hd : P.dim = 7) :
    ∃ f : ℤ[X], (89 : ℤ) ∣ f.eval 78 ∧ (Algebra.norm ℤ (aeval θ f)).natAbs = 89 := by
  let f : ℤ[X] := 1 - X + X ^ 2 + X ^ 4
  let g : ℤ[X] := -89 + 77 * X + 63 * X ^ 2 - 77 * X ^ 3 - 7 * X ^ 4 + 21 * X ^ 5 - 7 * X ^ 6
  have hfd : f.natDegree = 4 := by dsimp [f]; compute_degree!
  have hgd : g.natDegree ≤ 6 := by dsimp [g]; compute_degree!
  refine ⟨f, ?_, ?_⟩
  · norm_num [f]
  · rw [cert_norm θ P hP hd f g (by omega) (by omega) (by omega)]
    · norm_num [g]
    · have ht : (θ : K) ^ 7 = 2 := by
        simpa only [map_pow, map_ofNat] using congrArg (algebraMap (𝓞 K) K) hθ
      simp only [f, g, map_add, map_sub, map_pow, map_mul, map_neg, map_one, map_ofNat, aeval_X]
      linear_combination (9 + 7 * (θ : K) + 35 * (θ : K) ^ 2 - 84 * (θ : K) ^ 3 + 21 * (θ : K) ^ 4 - 28 * (θ : K) ^ 5 +
        117 * (θ : K) ^ 7 - 140 * (θ : K) ^ 8 + 196 * (θ : K) ^ 9 - 203 * (θ : K) ^ 10 + 217 * (θ : K) ^ 11 -
        161 * (θ : K) ^ 12 +
        140 * (θ : K) ^ 13 - 103 * (θ : K) ^ 14 + 56 * (θ : K) ^ 15 - 42 * (θ : K) ^ 16 + 21 * (θ : K) ^ 17 -
        7 * (θ : K) ^ 18 +
        7 * (θ : K) ^ 19 + (θ : K) ^ 21) * ht

set_option maxHeartbeats 4000000 in
private theorem small_pairs : ∀ p : Fin 92, p.val.Prime →
    ∀ r : Fin p.val, r.val ^ 7 ≡ 2 [MOD p.val] →
      (p.val = 2 ∧ r.val = 0) ∨
      (p.val = 3 ∧ r.val = 2) ∨
      (p.val = 5 ∧ r.val = 3) ∨
      (p.val = 7 ∧ r.val = 2) ∨
      (p.val = 11 ∧ r.val = 8) ∨
      (p.val = 13 ∧ r.val = 11) ∨
      (p.val = 17 ∧ r.val = 9) ∨
      (p.val = 19 ∧ r.val = 3) ∨
      (p.val = 23 ∧ r.val = 3) ∨
      (p.val = 31 ∧ r.val = 8) ∨
      (p.val = 37 ∧ r.val = 22) ∨
      (p.val = 41 ∧ r.val = 8) ∨
      (p.val = 47 ∧ r.val = 37) ∨
      (p.val = 53 ∧ r.val = 14) ∨
      (p.val = 59 ∧ r.val = 11) ∨
      (p.val = 61 ∧ r.val = 43) ∨
      (p.val = 67 ∧ r.val = 13) ∨
      (p.val = 73 ∧ r.val = 16) ∨
      (p.val = 79 ∧ r.val = 13) ∨
      (p.val = 83 ∧ r.val = 19) ∨
      (p.val = 89 ∧ r.val = 78) := by
  decide +kernel

theorem norm_cert (θ : 𝓞 K) (hθ : θ ^ 7 = 2) (P : PowerBasis ℚ K)
    (hP : P.gen = (θ : K)) (hd : P.dim = 7) (p : ℕ) (hp : p.Prime) (hb : p ≤ 91)
    (r : ℕ) (hr : r < p) (he : r ^ 7 ≡ 2 [MOD p]) :
    ∃ f : ℤ[X], (p : ℤ) ∣ f.eval (r : ℤ) ∧ (Algebra.norm ℤ (aeval θ f)).natAbs = p := by
  have hc := small_pairs ⟨p, by omega⟩ hp ⟨r, hr⟩ he
  dsimp only at hc
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact cert2 θ hθ P hP hd
  · exact cert3 θ hθ P hP hd
  · exact cert5 θ hθ P hP hd
  · exact cert7 θ hθ P hP hd
  · exact cert11 θ hθ P hP hd
  · exact cert13 θ hθ P hP hd
  · exact cert17 θ hθ P hP hd
  · exact cert19 θ hθ P hP hd
  · exact cert23 θ hθ P hP hd
  · exact cert31 θ hθ P hP hd
  · exact cert37 θ hθ P hP hd
  · exact cert41 θ hθ P hP hd
  · exact cert47 θ hθ P hP hd
  · exact cert53 θ hθ P hP hd
  · exact cert59 θ hθ P hP hd
  · exact cert61 θ hθ P hP hd
  · exact cert67 θ hθ P hP hd
  · exact cert73 θ hθ P hP hd
  · exact cert79 θ hθ P hP hd
  · exact cert83 θ hθ P hP hd
  · exact cert89 θ hθ P hP hd

end FctCubeSeven.Septic631
