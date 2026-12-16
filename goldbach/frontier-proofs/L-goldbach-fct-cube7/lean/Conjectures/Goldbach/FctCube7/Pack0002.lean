import Mathlib.Data.Nat.ModEq
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Algebra.Algebra.Subalgebra.IsSimpleOrder
import Mathlib.RingTheory.Adjoin.PowerBasis
import Mathlib.RingTheory.Polynomial.Tower
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.NumberTheory.NumberField.Cyclotomic.PID
import Mathlib.NumberTheory.NumberField.Cyclotomic.Three
import Mathlib.Tactic.Linarith
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Field.ZMod
import Conjectures.Goldbach.FnsTwistsAtTwo.TorsionCount
import Mathlib.Algebra.Module.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

section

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

end

section

/- Source: Poonen, Schaefer, Stoll, Duke Math. J. 137 (2007), sections 5
   and 10. Direct descent on the rational parameter of X₀(7). The argument
   keeps the two possible cancellations at 7 separate. -/

namespace CubeSeven.XSeven

private def quad (u v : ℤ) := u ^ 2 + 13 * u * v + 49 * v ^ 2
private def aux (u v : ℤ) := u ^ 2 + 5 * u * v + v ^ 2
private def numerator (u v : ℤ) := quad u v * aux u v ^ 3
private def squareRoot (u v : ℤ) :=
  u ^ 4 + 14 * u ^ 3 * v + 63 * u ^ 2 * v ^ 2 + 70 * u * v ^ 3 - 7 * v ^ 4

private theorem numerator_sub (u v : ℤ) :
    squareRoot u v ^ 2 = numerator u v - 1728 * u * v ^ 7 := by
  unfold squareRoot numerator quad aux
  ring

private theorem auxiliary_coprime {u v : ℤ} (h : IsCoprime u v) :
    IsCoprime (numerator u v) v ∧ IsCoprime (aux u v) u := by
  have hD : IsCoprime (quad u v) v := by
    rw [show quad u v = u ^ 2 + v * (13 * u + 49 * v) by unfold quad; ring]
    exact (show IsCoprime (u ^ 2) v from h.pow_left).add_mul_left_left _
  have hH : IsCoprime (aux u v) v := by
    rw [show aux u v = u ^ 2 + v * (5 * u + v) by unfold aux; ring]
    exact (show IsCoprime (u ^ 2) v from h.pow_left).add_mul_left_left _
  refine ⟨hD.mul_left hH.pow_left, ?_⟩
  rw [show aux u v = v ^ 2 + u * (u + 5 * v) by unfold aux; ring]
  exact (show IsCoprime (v ^ 2) u from h.symm.pow_left).add_mul_left_left _

private theorem common_dvd {u v k : ℤ} (h : IsCoprime u v)
    (hn : k ∣ numerator u v) (hv : k ∣ u * v ^ 7) :
    k ∣ u ∧ k ∣ quad u v ∧ k ∣ 49 := by
  obtain ⟨hnv, hhu⟩ := auxiliary_coprime h
  have hkv := hnv.of_isCoprime_of_dvd_left hn
  have hku : k ∣ u := (show IsCoprime k (v ^ 7) from hkv.pow_right).dvd_of_dvd_mul_right hv
  have hkh := hhu.symm.of_isCoprime_of_dvd_left hku
  have hkd : k ∣ quad u v :=
    (show IsCoprime k (aux u v ^ 3) from hkh.pow_right).dvd_of_dvd_mul_right hn
  refine ⟨hku, hkd, (show IsCoprime k (v ^ 2) from hkv.pow_right).dvd_of_dvd_mul_right ?_⟩
  rw [show 49 * v ^ 2 = quad u v - u * (u + 13 * v) by unfold quad; ring]
  exact dvd_sub hkd (hku.mul_right _)

private theorem numerator_odd {u v : ℤ} (h : IsCoprime u v) : ¬2 ∣ numerator u v := by
  have hf : ∀ x y : ZMod 2,
      (x ^ 2 + 13 * x * y + 49 * y ^ 2) * (x ^ 2 + 5 * x * y + y ^ 2) ^ 3 = 0 →
      x = 0 ∧ y = 0 := by decide
  intro hd
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (numerator u v) 2).mpr hd
  unfold numerator quad aux at hz
  push_cast at hz
  obtain ⟨hu, hv⟩ := hf u v hz
  have hu' : (2 : ℤ) ∣ u := (ZMod.intCast_zmod_eq_zero_iff_dvd u 2).mp hu
  have hv' : (2 : ℤ) ∣ v := (ZMod.intCast_zmod_eq_zero_iff_dvd v 2).mp hv
  exact (show Prime (2 : ℤ) by norm_num; decide).not_isUnit (h.isUnit_of_dvd' hu' hv')

private theorem three_parity {A B C D : ℤ} (hB : B ≠ 0)
    (hC : ¬3 ∣ C) (hD : ¬3 ∣ D) (he : A ^ 2 * C = B ^ 2 * (D * 3)) : False := by
  have hC0 : C ≠ 0 := fun h => hC (h ▸ dvd_zero _)
  have hD0 : D ≠ 0 := fun h => hD (h ▸ dvd_zero _)
  have hA : A ≠ 0 := by
    intro h
    have hn := mul_ne_zero (pow_ne_zero 2 hB) (mul_ne_zero hD0 (by norm_num : (3 : ℤ) ≠ 0))
    exact hn (by rw [← he, h]; ring)
  have h := congrArg (padicValInt 3) he
  have h3 : padicValInt 3 (3 : ℤ) = 1 := padicValInt.self (by decide)
  rw [sq, sq, padicValInt.mul (mul_ne_zero hA hA) hC0,
    padicValInt.mul (mul_ne_zero hB hB) (mul_ne_zero hD0 (by norm_num : (3 : ℤ) ≠ 0)),
    padicValInt.mul hA hA, padicValInt.mul hB hB,
    padicValInt.mul hD0 (by norm_num : (3 : ℤ) ≠ 0),
    padicValInt.eq_zero_of_not_dvd (p := 3) hC,
    padicValInt.eq_zero_of_not_dvd (p := 3) hD, h3] at h
  omega

private theorem six_support {a b c u v : ℤ} (ha : a ≠ 0) (hv : v ≠ 0)
    (he : a ^ 2 + b ^ 3 = c ^ 7) (h : IsCoprime u v)
    (hj : numerator u v * c ^ 7 = 1728 * b ^ 3 * (u * v ^ 7)) : 6 ∣ c := by
  have h2 : 2 ∣ c := by
    have hp : Prime (2 : ℤ) := by norm_num; decide
    apply hp.dvd_of_dvd_pow (n := 7)
    apply (hp.coprime_iff_not_dvd.mpr (numerator_odd h)).dvd_of_dvd_mul_left
    rw [hj]
    exact ((show (2 : ℤ) ∣ 1728 by decide).mul_right _).mul_right _
  have h3 : 3 ∣ c := by
    by_contra hn
    have hp : Prime (3 : ℤ) := by norm_num; decide
    have hnc : IsCoprime (3 : ℤ) (c ^ 7) := (hp.coprime_iff_not_dvd.mpr hn).pow_right
    have hd : (3 : ℤ) ∣ numerator u v := by
      apply hnc.dvd_of_dvd_mul_right
      rw [hj]
      exact ((show (3 : ℤ) ∣ 1728 by decide).mul_right _).mul_right _
    have hnuv : ¬3 ∣ u * v := by
      intro h3uv
      have hv7 : (3 : ℤ) ∣ u * v ^ 7 := by
        rw [show u * v ^ 7 = u * v * v ^ 6 by ring]
        exact h3uv.mul_right _
      exact (show ¬(3 : ℤ) ∣ 49 by decide) (common_dvd h hd hv7).2.2
    apply three_parity (A := squareRoot u v * c ^ 3) (B := 24 * a * v ^ 3)
      (mul_ne_zero (mul_ne_zero (by norm_num) ha) (pow_ne_zero 3 hv))
      (C := -c) (by simpa using hn) hnuv
    rw [mul_pow, numerator_sub]
    linear_combination -hj - 1728 * u * v ^ 7 * he
  exact (show IsCoprime (2 : ℤ) 3 from ⟨-1, 1, by norm_num⟩).mul_dvd h2 h3

private theorem square_scale {a k p : ℤ} (ha : a ≠ 0) (hk : k ∣ 49)
    (hp : p ^ 2 = -k * a ^ 2) : k = -1 ∨ k = -49 := by
  have hd : a ^ 2 ∣ p ^ 2 := by rw [hp]; exact dvd_mul_left _ _
  obtain ⟨w, hw⟩ := (Int.pow_dvd_pow_iff two_ne_zero).mp hd
  have hkw : k = -(w ^ 2) := by
    apply mul_right_cancel₀ (pow_ne_zero 2 ha)
    rw [hw] at hp
    linear_combination hp
  rw [hkw] at hk ⊢
  have h7 : w ∣ 7 :=
    (Int.pow_dvd_pow_iff two_ne_zero).mp ((neg_dvd.mp hk) : w ^ 2 ∣ (7 : ℤ) ^ 2)
  have he : w.natAbs = 1 ∨ w.natAbs = 7 :=
    (Nat.dvd_prime (by decide : Nat.Prime 7)).mp (by
      exact Int.natAbs_dvd_natAbs.mpr h7)
  rcases he with h | h <;> rcases Int.natAbs_eq_iff.mp h with h | h <;> rw [h] <;> norm_num

private theorem scale_class {a b c u v z : ℤ} (ha : a ≠ 0) (hc : c ≠ 0)
    (hbc : IsCoprime b c) (he : a ^ 2 + b ^ 3 = c ^ 7)
    (h : IsCoprime u v) (hj : numerator u v * c ^ 7 = 1728 * b ^ 3 * (u * v ^ 7))
    (hz : c = 6 * z) :
    ∃ k : ℤ, (k = -1 ∨ k = -49) ∧ u * v ^ 7 = k * (162 * z ^ 7) ∧
      numerator u v = k * b ^ 3 ∧ k ∣ u ∧ k ∣ quad u v := by
  have hz0 : z ≠ 0 := by intro e; rw [e, mul_zero] at hz; exact hc hz
  have hs : c ^ 7 = 1728 * (162 * z ^ 7) := by rw [hz]; ring
  have hsb : IsCoprime (162 * z ^ 7) (b ^ 3) := by
    apply (show IsCoprime (c ^ 7) (b ^ 3) from hbc.symm.pow).of_isCoprime_of_dvd_left
    rw [hs]
    exact dvd_mul_left _ _
  have hs0 : 162 * z ^ 7 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 7 hz0)
  have hratio : numerator u v * (162 * z ^ 7) = b ^ 3 * (u * v ^ 7) := by
    rw [hs] at hj
    apply mul_left_cancel₀ (show (1728 : ℤ) ≠ 0 by norm_num)
    linear_combination hj
  have hd : 162 * z ^ 7 ∣ u * v ^ 7 := by
    apply hsb.dvd_of_dvd_mul_left
    rw [← hratio]
    exact dvd_mul_left _ _
  obtain ⟨k, hk⟩ := hd
  have hk' : u * v ^ 7 = k * (162 * z ^ 7) := hk.trans (mul_comm _ _)
  have hnum : numerator u v = k * b ^ 3 := by
    apply mul_right_cancel₀ hs0
    rw [hk'] at hratio
    linear_combination hratio
  have hP : squareRoot u v ^ 2 = -k * a ^ 2 := by
    rw [numerator_sub, hnum]
    linear_combination k * he - 1728 * hk' + k * hs
  obtain ⟨hu, hD, h49⟩ := common_dvd h (show k ∣ numerator u v from ⟨_, hnum⟩)
    (show k ∣ u * v ^ 7 from ⟨_, hk'⟩)
  exact ⟨k, square_scale ha h49 hP, hk', hnum, hu, hD⟩


private theorem seventh_scale {u v k z : ℤ} (h : IsCoprime u v)
    (hu : u ≠ 0) (hv : v ≠ 0) (hk : k = -1 ∨ k = -49) (hku : k ∣ u)
    (he : u * v ^ 7 = k * (162 * z ^ 7)) :
    ∃ w : ℤ, w ≠ 0 ∧ u = -k * (162 * w ^ 7) := by
  have hvk := h.symm.of_isCoprime_of_dvd_right hku
  have hmul : 1728 * u * v ^ 7 = k * (6 * z) ^ 7 := by
    linear_combination 1728 * he
  have hd : v ^ 7 ∣ (6 * z) ^ 7 := by
    apply (show IsCoprime (v ^ 7) k from hvk.pow_left).dvd_of_dvd_mul_left
    rw [← hmul]
    exact dvd_mul_left _ _
  obtain ⟨e, he'⟩ := (Int.pow_dvd_pow_iff (by decide : 7 ≠ 0)).mp hd
  have hk6 : IsCoprime (6 : ℤ) k := by
    rcases hk with h1 | h49
    · exact ⟨0, -1, by rw [h1]; norm_num⟩
    · exact ⟨-8, -1, by rw [h49]; norm_num⟩
  have heq : 1728 * u = k * e ^ 7 := by
    apply mul_right_cancel₀ (pow_ne_zero 7 hv)
    rw [he'] at hmul
    linear_combination hmul
  have he6 : 6 ∣ e ^ 7 := by
    apply hk6.dvd_of_dvd_mul_left
    rw [← heq]
    exact (show (6 : ℤ) ∣ 1728 by decide).mul_right _
  have he2 := (show Prime (2 : ℤ) by norm_num; decide).dvd_of_dvd_pow
    (dvd_trans (by decide : (2 : ℤ) ∣ 6) he6)
  have he3 := (show Prime (3 : ℤ) by norm_num; decide).dvd_of_dvd_pow
    (dvd_trans (by decide : (3 : ℤ) ∣ 6) he6)
  obtain ⟨x, hx⟩ := (show IsCoprime (2 : ℤ) 3 from ⟨-1, 1, by norm_num⟩).mul_dvd he2 he3
  have hw : u = -k * (162 * (-x) ^ 7) := by
    rw [hx] at heq
    apply mul_left_cancel₀ (show (1728 : ℤ) ≠ 0 by norm_num)
    linear_combination heq
  exact ⟨-x, fun e0 => hu (by rw [hw, e0]; ring), hw⟩

private theorem cube_scale {b u v k : ℤ} (hb : b ≠ 0)
    (hk : k = -1 ∨ k = -49) (hkd : k ∣ quad u v) (he : numerator u v = k * b ^ 3) :
    ∃ d : ℤ, quad u v = -k * d ^ 3 := by
  have hk0 : k ≠ 0 := by omega
  have hdiv : aux u v ^ 3 ∣ b ^ 3 := by
    obtain ⟨y, hy⟩ := hkd
    refine ⟨y, ?_⟩
    apply mul_left_cancel₀ hk0
    unfold numerator at he
    rw [hy] at he
    linear_combination -he
  obtain ⟨x, hx⟩ := (Int.pow_dvd_pow_iff (by decide : 3 ≠ 0)).mp hdiv
  have h0 : aux u v ≠ 0 := fun h => hb (by rw [hx, h, zero_mul])
  refine ⟨-x, ?_⟩
  apply mul_right_cancel₀ (pow_ne_zero 3 h0)
  unfold numerator at he
  rw [hx] at he
  linear_combination he

private theorem clear_parameter {b c : ℤ} (hc : c ≠ 0) (t : ℚ) (ht : t ≠ 0)
    (hj : 1728 * (b : ℚ) ^ 3 / (c : ℚ) ^ 7 =
      (t ^ 2 + 13 * t + 49) * (t ^ 2 + 5 * t + 1) ^ 3 / t) :
    ∃ u v : ℤ, u ≠ 0 ∧ v ≠ 0 ∧ IsCoprime u v ∧
      numerator u v * c ^ 7 = 1728 * b ^ 3 * (u * v ^ 7) := by
  let u := t.num
  let v : ℤ := t.den
  have hu : u ≠ 0 := Rat.num_ne_zero.mpr ht
  have hv : v ≠ 0 := Int.natCast_ne_zero.mpr t.den_ne_zero
  have huv : IsCoprime u v :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa [u, v] using t.reduced)
  refine ⟨u, v, hu, hv, huv, ?_⟩
  have hut : (u : ℚ) ≠ 0 := by exact_mod_cast hu
  have hvt : (v : ℚ) ≠ 0 := by exact_mod_cast hv
  have hct : (c : ℚ) ≠ 0 := by exact_mod_cast hc
  have ht' : t = (u : ℚ) / (v : ℚ) := by simp [u, v, Rat.num_div_den]
  rw [ht'] at hj
  field_simp at hj
  have he : ((u : ℚ) ^ 2 + 13 * u * v + 49 * (v : ℚ) ^ 2) *
      ((u : ℚ) ^ 2 + 5 * u * v + (v : ℚ) ^ 2) ^ 3 * (c : ℚ) ^ 7 =
      1728 * (b : ℚ) ^ 3 * ((u : ℚ) * (v : ℚ) ^ 7) := by
    linear_combination -hj
  unfold numerator quad aux
  exact_mod_cast he

theorem parameter_six (a b c : ℤ) (ha : a ≠ 0) (hc : c ≠ 0)
    (he : a ^ 2 + b ^ 3 = c ^ 7) (t : ℚ) (ht : t ≠ 0)
    (hj : 1728 * (b : ℚ) ^ 3 / (c : ℚ) ^ 7 =
      (t ^ 2 + 13 * t + 49) * (t ^ 2 + 5 * t + 1) ^ 3 / t) : 6 ∣ c := by
  obtain ⟨u, v, _, hv, huv, hj'⟩ := clear_parameter hc t ht hj
  exact six_support ha hv he huv hj'

theorem normalized_parameter (a b c : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hbc : IsCoprime b c) (he : a ^ 2 + b ^ 3 = c ^ 7) (t : ℚ) (ht : t ≠ 0)
    (hj : 1728 * (b : ℚ) ^ 3 / (c : ℚ) ^ 7 =
      (t ^ 2 + 13 * t + 49) * (t ^ 2 + 5 * t + 1) ^ 3 / t) :
    ∃ U V d w : ℤ, IsCoprime U V ∧ (3 ∣ U ∨ 3 ∣ V) ∧
      U ^ 2 + 13 * U * V + 49 * V ^ 2 = d ^ 3 ∧ w ≠ 0 ∧
      (U = 162 * w ^ 7 ∨ V = 162 * w ^ 7) := by
  obtain ⟨u, v, hu, hv, h, hj'⟩ := clear_parameter hc t ht hj
  obtain ⟨z, hz⟩ := six_support ha hv he h hj'
  obtain ⟨k, hk, hscale, hnum, hku, hkd⟩ := scale_class ha hc hbc he h hj' hz
  obtain ⟨w, hw, hu'⟩ := seventh_scale h hu hv hk hku hscale
  obtain ⟨d, hd⟩ := cube_scale hb hk hkd hnum
  have h3 : (3 : ℤ) ∣ 162 * w ^ 7 := (show (3 : ℤ) ∣ 162 by decide).mul_right _
  rcases hk with rfl | rfl
  · have heq : u = 162 * w ^ 7 := by simpa using hu'
    refine ⟨u, v, d, w, h, Or.inl (heq.symm ▸ h3), ?_, hw, Or.inl heq⟩
    simpa [quad] using hd
  · have hvu : IsCoprime v (162 * w ^ 7) :=
      h.symm.of_isCoprime_of_dvd_right ⟨49, by rw [hu']; ring⟩
    refine ⟨v, 162 * w ^ 7, d, w, hvu, Or.inr h3, ?_, hw, Or.inr rfl⟩
    apply mul_left_cancel₀ (show (49 : ℤ) ≠ 0 by norm_num)
    unfold quad at hd
    rw [hu'] at hd
    linear_combination hd

end CubeSeven.XSeven

end

section

/- Source: the reducible descent of Poonen, Schaefer and Stoll.
Here the cubic parameter is obtained by an explicit coprime norm
factorization in the ring of Eisenstein integers. The unit step uses
the cyclotomic congruence theorem in Mathlib. -/

namespace CubeSeven.XSeven

open NumberField IsCyclotomicExtension.Rat.Three

private theorem bezout_three {u v : ℤ} (h : IsCoprime u v) (h3 : 3 ∣ u ∨ 3 ∣ v) :
    IsCoprime (u + 8 * v) (3 * v) := by
  have hv : IsCoprime (u + 8 * v) v := by
    obtain ⟨a, b, e⟩ := h
    exact ⟨a, b - 8 * a, by linear_combination e⟩
  have hp : Prime (3 : ℤ) := by norm_num; decide
  have ht : IsCoprime 3 (u + 8 * v) := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have hu : 3 ∣ u := by omega
    have hw : 3 ∣ v := by omega
    exact hp.coprime_iff_not_dvd.mp (h.of_isCoprime_of_dvd_left hu) hw
  exact ht.symm.mul_right hv

set_option maxHeartbeats 1000000 in
private theorem factors_coprime {R : Type*} [CommRing R] (w x y a b : R)
    (hw : w ^ 2 + w + 1 = 0) (h : a * x + b * (3 * y) = 1) :
    IsCoprime (x + 3 * y * w) (x - 3 * y - 3 * y * w) := by
  let H := a * (1 + w) + b
  let G := a * w - b
  let X := 1 + 2 * w
  let C := b - a * w
  have e : H * (x + 3 * y * w) + G * (x - 3 * y - 3 * y * w) = X := by
    dsimp only [H, G, X]
    linear_combination (1 + 2 * w) * h
  have e₁ : a * (x + 3 * y * w) + 3 * C * y = 1 := by
    dsimp only [C]
    linear_combination h
  have e₂ : X ^ 2 = -3 := by
    dsimp only [X]
    linear_combination 4 * hw
  refine ⟨a - C * y * X * H, -C * y * X * G, ?_⟩
  linear_combination e₁ - C * y * X * e - C * y * e₂

private theorem cube_coords {R : Type*} [CommRing R] {w : R} (hw : w ^ 2 + w + 1 = 0)
    (p q : R) : (p + q * w) ^ 3 =
    p ^ 3 - 3 * p * q ^ 2 + q ^ 3 + 3 * (p * q * (p - q)) * w := by
  linear_combination (3 * p * q ^ 2 + q ^ 3 * (w - 1)) * hw

private theorem coord_unique {R : Type*} [CommRing R] [CharZero R] {w : R}
    (hw : w ^ 2 + w + 1 = 0) (x y s t : ℤ)
    (h : (x : R) + (y : R) * w = (s : R) + (t : R) * w) : x = s ∧ y = t := by
  have hn : ((x - s : ℤ) : R) ^ 2 - ((x - s : ℤ) : R) * ((y - t : ℤ) : R) +
      ((y - t : ℤ) : R) ^ 2 = 0 := by
    push_cast
    linear_combination ((x - (s : R)) - (y - (t : R)) * (1 + w)) * h +
      (y - (t : R)) ^ 2 * hw
  have hz : (x - s) ^ 2 - (x - s) * (y - t) + (y - t) ^ 2 = 0 := by exact_mod_cast hn
  have he : (2 * (x - s) - (y - t)) ^ 2 + 3 * (y - t) ^ 2 = 0 := by
    linear_combination 4 * hz
  have hyt : y - t = 0 := by
    have hs : (y - t) ^ 2 = 0 := by nlinarith [sq_nonneg (2 * (x - s) - (y - t))]
    exact (sq_eq_zero_iff.mp hs)
  rw [hyt, mul_zero, sub_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at hz
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp hz), sub_eq_zero.mp hyt⟩

section Cyclotomic

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K] {ζ : K}

set_option maxHeartbeats 1600000 in
private theorem coordinates (hζ : IsPrimitiveRoot ζ 3) (x : 𝓞 K) :
    ∃ p q : ℤ, x = (p : 𝓞 K) + (q : 𝓞 K) * hζ.toInteger := by
  have hw : hζ.toInteger ^ 2 + hζ.toInteger + 1 = 0 := eta_sq_add_eta_add_one hζ
  have hx : x ∈ Algebra.adjoin ℤ ({hζ.toInteger} : Set (𝓞 K)) := by
    rw [← hζ.integralPowerBasis_gen, hζ.integralPowerBasis.adjoin_gen_eq_top]
    exact Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rw [Set.mem_singleton_iff] at hy
    exact ⟨0, 1, by simp [hy]⟩
  | algebraMap z => exact ⟨z, 0, by simp⟩
  | add x y _ _ h k =>
    obtain ⟨p, q, rfl⟩ := h
    obtain ⟨r, s, rfl⟩ := k
    exact ⟨p + r, q + s, by push_cast; ring⟩
  | mul x y _ _ h k =>
    obtain ⟨p, q, rfl⟩ := h
    obtain ⟨r, s, rfl⟩ := k
    refine ⟨p * r - q * s, p * s + q * r - q * s, ?_⟩
    push_cast
    linear_combination (q : 𝓞 K) * s * hw

set_option maxHeartbeats 2400000 in
private theorem remove_unit (hζ : IsPrimitiveRoot ζ 3) (x y a b : ℤ)
    (h : (a : 𝓞 K) * x + b * (3 * (y : 𝓞 K)) = 1)
    (z : 𝓞 K) (e : (𝓞 K)ˣ) (he : ((x : 𝓞 K) + 3 * y * hζ.toInteger) * e = z ^ 3) :
    ∃ z' : 𝓞 K, (x : 𝓞 K) + 3 * y * hζ.toInteger = z' ^ 3 := by
  let w := hζ.toInteger
  have hw : w ^ 2 + w + 1 = 0 := eta_sq_add_eta_add_one hζ
  have hu : e = 1 ∨ e = -1 := by
    apply eq_one_or_neg_one_of_unit_of_congruent hζ
    obtain ⟨p, q, hz⟩ := coordinates hζ z
    change z = (p : 𝓞 K) + (q : 𝓞 K) * w at hz
    change ((x : 𝓞 K) + 3 * y * w) * e = z ^ 3 at he
    rw [hz, cube_coords hw] at he
    let M : 𝓞 K := a * ((p : 𝓞 K) * q * (p - (q : 𝓞 K))) * w +
      (y : 𝓞 K) * (b - a * w) * e
    have hlam : (w - 1) ^ 2 * (-w ^ 2) = 3 := by
      linear_combination (-w ^ 2 + 3 * w - 3) * hw
    refine ⟨a * (p ^ 3 - 3 * p * q ^ 2 + q ^ 3), (-w ^ 2) * M, ?_⟩
    change (e : 𝓞 K) - ((a * (p ^ 3 - 3 * p * q ^ 2 + q ^ 3) : ℤ) : 𝓞 K) =
      (w - 1) ^ 2 * (-w ^ 2 * M)
    rw [← mul_assoc, hlam]
    dsimp only [M]
    push_cast
    linear_combination (a : 𝓞 K) * he - (e : 𝓞 K) * h
  rcases hu with rfl | rfl
  · exact ⟨z, by simpa using he⟩
  · refine ⟨-z, ?_⟩
    rw [show (-z) ^ 3 = -(z ^ 3) by ring, ← he]
    simp

set_option maxHeartbeats 2400000 in
private theorem lift_at (hζ : IsPrimitiveRoot ζ 3) (u v d : ℤ)
    (h : IsCoprime u v) (h3 : 3 ∣ u ∨ 3 ∣ v)
    (hD : u ^ 2 + 13 * u * v + 49 * v ^ 2 = d ^ 3) :
    ∃ p q : ℤ, v = p * q * (p - q) ∧ u = p ^ 3 - 8 * p ^ 2 * q + 5 * p * q ^ 2 + q ^ 3 := by
  let _ : IsPrincipalIdealRing (𝓞 K) := IsCyclotomicExtension.Rat.three_pid K
  let w := hζ.toInteger
  have hw : w ^ 2 + w + 1 = 0 := eta_sq_add_eta_add_one hζ
  obtain ⟨a, b, hab⟩ := bezout_three h h3
  let x := u + 8 * v
  have hcast : (a : 𝓞 K) * x + b * (3 * (v : 𝓞 K)) = 1 := by
    change a * x + b * (3 * v) = 1 at hab
    exact_mod_cast hab
  have hcp := factors_coprime w (x : 𝓞 K) v a b hw hcast
  have hprod : ((x : 𝓞 K) + 3 * v * w) * ((x : 𝓞 K) - 3 * v - 3 * v * w) =
      (d : 𝓞 K) ^ 3 := by
    have ht : (u : 𝓞 K) ^ 2 + 13 * (u : 𝓞 K) * v + 49 * (v : 𝓞 K) ^ 2 =
        (d : 𝓞 K) ^ 3 := by exact_mod_cast hD
    dsimp only [x]
    push_cast
    linear_combination ht - (3 * (v : 𝓞 K)) ^ 2 * hw
  obtain ⟨z, hz⟩ := exists_associated_pow_of_mul_eq_pow' hcp hprod
  obtain ⟨e, he⟩ := hz.symm
  obtain ⟨z', he'⟩ := remove_unit hζ x v a b hcast z e he
  obtain ⟨p, q, hpq⟩ := coordinates hζ z'
  change z' = (p : 𝓞 K) + (q : 𝓞 K) * w at hpq
  rw [hpq, cube_coords hw] at he'
  have hc := coord_unique hw x (3 * v) (p ^ 3 - 3 * p * q ^ 2 + q ^ 3)
    (3 * (p * q * (p - q))) (by push_cast; exact he')
  refine ⟨p, q, ?_, ?_⟩
  · omega
  · have h₀ : v = p * q * (p - q) := by omega
    have h₁ := hc.1
    dsimp only [x] at h₁
    linear_combination h₁ - 8 * h₀

end Cyclotomic

theorem eisenstein_lift (u v d : ℤ) (h : IsCoprime u v) (h3 : 3 ∣ u ∨ 3 ∣ v)
    (hD : u ^ 2 + 13 * u * v + 49 * v ^ 2 = d ^ 3) :
    ∃ p q : ℤ, v = p * q * (p - q) ∧ u = p ^ 3 - 8 * p ^ 2 * q + 5 * p * q ^ 2 + q ^ 3 := by
  let K := CyclotomicField 3 ℚ
  let _ : IsCyclotomicExtension {3} ℚ K := CyclotomicField.isCyclotomicExtension 3 ℚ
  let _ : NumberField K := IsCyclotomicExtension.numberField {3} ℚ K
  exact lift_at (IsCyclotomicExtension.zeta_spec 3 ℚ K) u v d h h3 hD

theorem eisenstein_lift_coprime (u v d : ℤ) (h : IsCoprime u v) (h3 : 3 ∣ u ∨ 3 ∣ v)
    (hD : u ^ 2 + 13 * u * v + 49 * v ^ 2 = d ^ 3) :
    ∃ p q : ℤ, IsCoprime p q ∧ v = p * q * (p - q) := by
  obtain ⟨p, q, hv, hu⟩ := eisenstein_lift u v d h h3 hD
  refine ⟨p, q, ?_, hv⟩
  obtain ⟨a, b, hab⟩ := h
  rw [hu, hv] at hab
  exact ⟨a * (p ^ 2 - 8 * p * q + 5 * q ^ 2) + b * q * (p - q), a * q ^ 2,
    by linear_combination hab⟩

end CubeSeven.XSeven

end

section

/- The second diagonal septic in the reduction of X₀(7), compare Poonen,
   Schaefer, Stoll, Corollary 10.1. Instead of assuming a list of rational
   points, split the norm in a pure septic field and remove the factor at 3. -/

namespace FctCubeSeven.Septic631

private theorem local_conditions {x y z : ℤ}
    (hxy : IsCoprime x y) (hxz : IsCoprime x z) (hyz : IsCoprime y z)
    (he : x ^ 7 + 2 * y ^ 7 + 81 * z ^ 7 = 0) :
    (¬2 ∣ z) ∧ (¬7 ∣ z) ∧ 3 ∣ x - y ∧ IsCoprime (3 : ℤ) y := by
  have h2 : ¬2 ∣ z := by
    intro hz
    have hp : Prime (2 : ℤ) := by norm_num; decide
    have hx : 2 ∣ x ^ 7 := by
      have h7 := dvd_pow hz (by decide : 7 ≠ 0)
      omega
    exact hp.not_isUnit (hxz.isUnit_of_dvd' (hp.dvd_of_dvd_pow hx) hz)
  have h7 : ¬7 ∣ z := by
    intro hz
    have cop : IsCoprime y ((7 : ℤ) ^ 2) :=
      (hyz.of_isCoprime_of_dvd_right hz).pow_right
    obtain ⟨r, s, hrs⟩ := cop
    have hmod : ∀ a : ZMod 49, a ^ 7 + 2 ≠ 0 := by decide
    have hri : (r : ZMod 49) * y = 1 := by
      have hr : (49 : ℤ) ∣ r * y - 1 := ⟨-s, by linear_combination hrs⟩
      have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 49).mpr hr
      push_cast at h
      exact sub_eq_zero.mp h
    have hzz : (z : ZMod 49) ^ 7 = 0 := by
      have hd : (49 : ℤ) ∣ z ^ 7 := by
        obtain ⟨k, hk⟩ := hz
        exact ⟨7 ^ 5 * k ^ 7, by rw [hk]; ring⟩
      simpa only [Int.cast_pow] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 49).mpr hd
    have eq := congrArg (Int.castRingHom (ZMod 49)) he
    simp only [map_add, map_mul, map_pow, map_ofNat, map_zero, Int.coe_castRingHom] at eq
    rw [hzz, mul_zero, add_zero] at eq
    apply hmod ((r : ZMod 49) * x)
    rw [mul_pow]
    have hi := congrArg (fun t : ZMod 49 => t ^ 7) hri
    simp only [mul_pow, one_pow] at hi
    linear_combination (r : ZMod 49) ^ 7 * eq - 2 * hi
  have h3 : 3 ∣ x - y := by
    have e := congrArg (Int.castRingHom (ZMod 3)) he
    simp only [map_add, map_mul, map_pow, map_ofNat, map_zero, Int.coe_castRingHom] at e
    have hfin : ∀ a b c : ZMod 3, a ^ 7 + 2 * b ^ 7 + 81 * c ^ 7 = 0 → a - b = 0 := by
      decide
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
    rw [Int.cast_sub]
    exact hfin _ _ _ e
  refine ⟨h2, h7, h3, ?_⟩
  have hp : Prime (3 : ℤ) := by norm_num; decide
  apply hp.coprime_iff_not_dvd.mpr
  intro hy
  exact hp.not_isUnit (hxy.isUnit_of_dvd' (by omega) hy)

variable {R : Type*} [CommRing R]

private def cofac (x t : R) : R :=
  x ^ 6 - x ^ 5 * t + x ^ 4 * t ^ 2 - x ^ 3 * t ^ 3 +
    x ^ 2 * t ^ 4 - x * t ^ 5 + t ^ 6

private theorem factor (x t : R) : (x + t) * cofac x t = x ^ 7 + t ^ 7 := by
  unfold cofac
  ring

private theorem separate {x t : R} (h7 : IsCoprime (x + t) 7)
    (hx : IsCoprime (x + t) x) : IsCoprime (x + t) (cofac x t) := by
  have h : IsCoprime (x + t) (7 * x ^ 6) := h7.mul_right hx.pow_right
  rw [show cofac x t = 7 * x ^ 6 + (x + t) *
    (t ^ 5 - 2 * x * t ^ 4 + 3 * x ^ 2 * t ^ 3 - 4 * x ^ 3 * t ^ 2 +
      5 * x ^ 4 * t - 6 * x ^ 5) by unfold cofac; ring]
  exact h.add_mul_left_right _

private theorem int_cop {a b : ℤ} (h : IsCoprime a b) : IsCoprime (a : R) (b : R) :=
  h.map (Int.castRingHom R)

private theorem strip {A B C D Z : R} [IsDomain R] [IsPrincipalIdealRing R] [CharZero R]
    (h : A * B = 81 * Z ^ 7) (hd : D * C = 3) (hab : IsCoprime A B)
    (hda : D ∣ A) (hca : IsCoprime C A) :
    ∃ u : Rˣ, ∃ g : R, A = D ^ 4 * (u : R) * g ^ 7 := by
  have hdb : IsCoprime D B := hab.of_isCoprime_of_dvd_left hda
  have hd4 : D ^ 4 ∣ A := by
    apply (show IsCoprime (D ^ 4) B from hdb.pow_left).dvd_of_dvd_mul_right
    rw [h, show (81 : R) = (D * C) ^ 4 by rw [hd]; norm_num, mul_pow]
    exact (dvd_mul_right _ _).mul_right _
  have hc4 : C ^ 4 ∣ B := by
    apply (show IsCoprime (C ^ 4) A from hca.pow_left).dvd_of_dvd_mul_left
    rw [h, show (81 : R) = (D * C) ^ 4 by rw [hd]; norm_num, mul_pow]
    exact (dvd_mul_left _ _).mul_right _
  obtain ⟨a, ha⟩ := hd4
  obtain ⟨b, hb⟩ := hc4
  have hcop : IsCoprime a b :=
    hab.mono ⟨_, ha.trans (mul_comm _ _)⟩ ⟨_, hb.trans (mul_comm _ _)⟩
  have hpow : a * b = Z ^ 7 := by
    apply mul_left_cancel₀ (show (81 : R) ≠ 0 by norm_num)
    rw [ha, hb] at h
    calc
      (81 : R) * (a * b) = (D * C) ^ 4 * (a * b) := by rw [hd]; norm_num
      _ = D ^ 4 * a * (C ^ 4 * b) := by ring
      _ = 81 * Z ^ 7 := h
  obtain ⟨g, ⟨u, hu⟩⟩ := exists_associated_pow_of_mul_eq_pow' hcop hpow
  exact ⟨u, g, by rw [ha, ← hu]; ring⟩

theorem factor_septic [IsDomain R] [IsPrincipalIdealRing R] [CharZero R]
    (θ : R) (hθ : θ ^ 7 = 2) {x y z : ℤ}
    (hxy : IsCoprime x y) (hxz : IsCoprime x z) (hyz : IsCoprime y z)
    (he : x ^ 7 + 2 * y ^ 7 + 81 * z ^ 7 = 0) :
    ∃ u : Rˣ, ∃ g : R, (x : R) + θ * y = (1 + θ) ^ 4 * (u : R) * g ^ 7 := by
  obtain ⟨h2, h7, h3, h3y⟩ := local_conditions hxy hxz hyz he
  have he' : (x : R) ^ 7 + 2 * (y : R) ^ 7 + 81 * (z : R) ^ 7 = 0 := by
    exact_mod_cast he
  let A := (x : R) + θ * y
  let B := cofac (x : R) (θ * y)
  let D := 1 + θ
  let C := cofac 1 θ
  have hAB : A * B = 81 * (-(z : R)) ^ 7 := by
    dsimp [A, B]
    rw [factor, mul_pow, hθ]
    linear_combination he'
  have hDC : D * C = 3 := by
    dsimp [D, C]
    rw [factor, hθ]
    norm_num
  have hcop : IsCoprime A (2 * 7) := by
    have hp2 : Prime (2 : ℤ) := by norm_num; decide
    have hp7 : Prime (7 : ℤ) := by norm_num; decide
    have hz := (hp2.coprime_iff_not_dvd.mpr h2).mul_left (hp7.coprime_iff_not_dvd.mpr h7)
    have h81 : IsCoprime (81 : ℤ) (2 * 7) := ⟨-5, 29, by norm_num⟩
    have hc : IsCoprime (81 * (-z) ^ 7) (2 * 7) := h81.mul_left hz.symm.neg_left.pow_left
    have hc' : IsCoprime (81 * (-(z : R)) ^ 7) (2 * 7) := by
      simpa only [Int.cast_mul, Int.cast_ofNat, Int.cast_neg, Int.cast_pow] using
        (int_cop (R := R) hc)
    exact hc'.of_isCoprime_of_dvd_left ⟨B, hAB.symm⟩
  have hAt : IsCoprime A θ :=
    hcop.of_mul_right_left.of_isCoprime_of_dvd_right
      (hθ ▸ dvd_pow (dvd_refl θ) (by decide : 7 ≠ 0))
  have hAy : IsCoprime A (y : R) := (int_cop hxy).add_mul_right_left θ
  have hAx : IsCoprime A (x : R) := by
    rw [show (x : R) = -(θ * y) + A * 1 by dsimp [A]; ring]
    exact (hAt.mul_right hAy).neg_right.add_mul_left_right _
  have hab : IsCoprime A B := separate hcop.of_mul_right_right hAx
  have hd : D ∣ (3 : R) := ⟨C, hDC.symm⟩
  have hc : C ∣ (3 : R) := ⟨D, hDC.symm.trans (mul_comm _ _)⟩
  have hD7 : IsCoprime D 7 :=
    (show IsCoprime (3 : R) 7 from ⟨-2, 1, by ring⟩).of_isCoprime_of_dvd_left hd
  have hcd : IsCoprime C D := (separate hD7 isCoprime_one_right).symm
  have hcy : IsCoprime C (y : R) := by
    apply IsCoprime.of_isCoprime_of_dvd_left _ hc
    simpa only [Int.cast_ofNat] using (int_cop (R := R) h3y)
  obtain ⟨l, hl⟩ := h3
  have hl' : (x : R) - y = 3 * (l : R) := by exact_mod_cast hl
  have hA : A = D * y + C * (D * l) := by
    dsimp [A]
    rw [show C * (D * (l : R)) = 3 * l by rw [← mul_assoc, mul_comm C D, hDC]]
    dsimp [D]
    linear_combination hl'
  have hda : D ∣ A := ⟨(y : R) + C * l, by rw [hA]; ring⟩
  have hca : IsCoprime C A := by
    rw [hA]
    exact (hcd.mul_right hcy).add_mul_left_right _
  exact strip hAB hDC hab hda hca

end FctCubeSeven.Septic631

end

section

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

end

section

/-!
The Brauer–Nesbitt argument in Poonen, Schaefer and Stoll, section 6.
An elementary two dimensional proof using the two eigenlines of
complex conjugation. The source representation has no invariant line.
It suffices to compare traces everywhere and the determinant at one
element. No semisimplicity assumption on the target is needed.
-/

namespace FctCubeSeven.OddTrace

open Matrix

variable {K : Type*} [Field K] {G : Type*} [Monoid G]

abbrev Mat (K : Type*) := Matrix (Fin 2) (Fin 2) K

def NoLine (ρ : G →* Mat K) : Prop :=
  ∀ v : Fin 2 → K, v ≠ 0 → ∃ g : G, ∀ a : K, ρ g *ᵥ v ≠ a • v

private def sign (K : Type*) [Field K] : Mat K := !![1, 0; 0, -1]

private theorem split (two : (2 : K) ≠ 0) (C : Mat K)
    (ht : C.trace = 0) (hd : C.det = -1) :
    ∃ P : Mat K, IsUnit P.det ∧ C * P = P * sign K := by
  rw [Matrix.trace_fin_two] at ht
  rw [Matrix.det_fin_two] at hd
  by_cases h : 1 + C 0 0 = 0
  · refine ⟨!![C 0 1, 1 - C 0 0; 1 - C 0 0, -C 1 0], ?_, ?_⟩
    · rw [Matrix.det_fin_two_of, isUnit_iff_ne_zero]
      intro e
      apply mul_ne_zero two two
      linear_combination hd - C 0 0 * ht - e + 2 * h
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [sign, Matrix.mul_apply, Fin.sum_univ_two]
      · ring
      · linear_combination hd - C 0 0 * ht
      · linear_combination ht - hd
      · linear_combination -C 1 0 * ht
  · refine ⟨!![1 + C 0 0, -C 0 1; C 1 0, 1 + C 0 0], ?_, ?_⟩
    · rw [Matrix.det_fin_two_of, isUnit_iff_ne_zero]
      intro e
      apply mul_ne_zero two h
      linear_combination hd - C 0 0 * ht + e
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [sign, Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination -hd + C 0 0 * ht
      · ring
      · linear_combination C 1 0 * ht
      · linear_combination hd + ht

private noncomputable def conj (P : Mat K) (hp : IsUnit P.det) (ρ : G →* Mat K) :
    G →* Mat K where
  toFun g := P⁻¹ * ρ g * P
  map_one' := by rw [map_one, mul_one, P.nonsing_inv_mul hp]
  map_mul' x y := by
    rw [map_mul, Matrix.mul_assoc _ _ (P⁻¹ * ρ y * P),
      ← Matrix.mul_assoc P (P⁻¹ * ρ y), P.mul_nonsing_inv_cancel_left _ hp,
      Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]

private theorem conj_trace (P : Mat K) (hp : IsUnit P.det) (ρ : G →* Mat K) (g : G) :
    (conj P hp ρ g).trace = (ρ g).trace := by
  change (P⁻¹ * ρ g * P).trace = _
  rw [Matrix.trace_mul_cycle, P.mul_nonsing_inv hp, one_mul]

private theorem conj_rel (P : Mat K) (hp : IsUnit P.det) (ρ : G →* Mat K) (g : G) :
    P * conj P hp ρ g = ρ g * P := by
  change P * (P⁻¹ * ρ g * P) = _
  rw [← Matrix.mul_assoc, P.mul_nonsing_inv_cancel_left _ hp]

private theorem conj_sign (P : Mat K) (hp : IsUnit P.det) (ρ : G →* Mat K)
    (c : G) (hc : ρ c * P = P * sign K) : conj P hp ρ c = sign K := by
  change P⁻¹ * ρ c * P = _
  rw [Matrix.mul_assoc, hc, P.nonsing_inv_mul_cancel_left _ hp]

private theorem conj_noLine (P : Mat K) (hp : IsUnit P.det) {ρ : G →* Mat K}
    (h : NoLine ρ) : NoLine (conj P hp ρ) := by
  intro v hv
  have hpv : P *ᵥ v ≠ 0 := by
    intro e
    apply hv
    have e' := congrArg P⁻¹.mulVec e
    rwa [mulVec_mulVec, P.nonsing_inv_mul hp, one_mulVec, mulVec_zero] at e'
  obtain ⟨g,hg⟩ := h _ hpv
  refine ⟨g,fun a ha => hg a ?_⟩
  rw [mulVec_mulVec, ← conj_rel P hp ρ g, ← mulVec_mulVec, ha, Matrix.mulVec_smul]

private theorem legs {ρ : G →* Mat K} (h : NoLine ρ) :
    (∃ g, ρ g 0 1 ≠ 0) ∧ (∃ g, ρ g 1 0 ≠ 0) := by
  constructor
  · obtain ⟨g,hg⟩ := h ![0,1] (by intro e; simpa using congrFun e 1)
    refine ⟨g, fun e => hg (ρ g 1 1) ?_⟩
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, e]
  · obtain ⟨g,hg⟩ := h ![1,0] (by intro e; simpa using congrFun e 0)
    refine ⟨g, fun e => hg (ρ g 0 0) ?_⟩
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, e]

private theorem diagonal_eq (two : (2 : K) ≠ 0) {ρ σ : G →* Mat K}
    (c : G) (hc : ρ c = sign K) (hc' : σ c = sign K)
    (ht : ∀ g, (ρ g).trace = (σ g).trace) (g : G) :
    ρ g 0 0 = σ g 0 0 ∧ ρ g 1 1 = σ g 1 1 := by
  have h₁ := ht g
  have h₂ := ht (c * g)
  rw [map_mul, map_mul, hc, hc'] at h₂
  simp [sign, Matrix.trace_fin_two, Matrix.vecMul, dotProduct, Fin.sum_univ_two] at h₁ h₂
  constructor
  · apply mul_left_cancel₀ two
    linear_combination h₁ + h₂
  · apply mul_left_cancel₀ two
    linear_combination h₁ - h₂

private theorem signs_equiv (two : (2 : K) ≠ 0) {ρ σ : G →* Mat K}
    (c : G) (hc : ρ c = sign K) (hc' : σ c = sign K)
    (ht : ∀ g, (ρ g).trace = (σ g).trace) (hirr : NoLine ρ) :
    ∃ D : Mat K, IsUnit D.det ∧ ∀ g, D * ρ g = σ g * D := by
  have diag := diagonal_eq two c hc hc' ht
  have off (g h : G) : ρ g 0 1 * ρ h 1 0 = σ g 0 1 * σ h 1 0 := by
    have d := (diag (g * h)).1
    rw [map_mul, map_mul, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_two, (diag g).1, (diag h).1] at d
    exact add_left_cancel d
  obtain ⟨⟨r,hr⟩,⟨s,hs⟩⟩ := legs hirr
  have hn : σ r 0 1 ≠ 0 := left_ne_zero_of_mul (by rw [← off r s]; exact mul_ne_zero hr hs)
  refine ⟨!![σ r 0 1, 0; 0, ρ r 0 1], ?_, ?_⟩
  · simpa [Matrix.det_fin_two_of, isUnit_iff_ne_zero] using mul_ne_zero hn hr
  intro g
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, (diag g).1, (diag g).2]
  · exact mul_comm _ _
  · apply mul_right_cancel₀ hs
    rw [mul_assoc, off g s, mul_assoc, off r s, mul_left_comm]
  · rw [off r g, mul_comm]
  · exact mul_comm _ _

theorem trace_intertwiner (two : (2 : K) ≠ 0) {ρ σ : G →* Mat K}
    (hirr : NoLine ρ) (ht : ∀ g, (ρ g).trace = (σ g).trace)
    (c : G) (htr : (ρ c).trace = 0)
    (hd : (ρ c).det = -1) (hd' : (σ c).det = -1) :
    ∃ T : Mat K, IsUnit T.det ∧ ∀ g, T * ρ g = σ g * T := by
  obtain ⟨P,hp,ep⟩ := split two _ htr hd
  obtain ⟨Q,hq,eq⟩ := split two _ ((ht c).symm.trans htr) hd'
  have htc (g : G) : (conj P hp ρ g).trace = (conj Q hq σ g).trace := by
    rw [conj_trace, conj_trace, ht]
  obtain ⟨D,hdD,e⟩ := signs_equiv two c (conj_sign _ _ _ c ep) (conj_sign _ _ _ c eq)
    htc (conj_noLine P hp hirr)
  refine ⟨Q * D * P⁻¹, ?_, ?_⟩
  · rw [Matrix.det_mul, Matrix.det_mul]
    exact (hq.mul hdD).mul (P.isUnit_nonsing_inv_det hp)
  intro g
  have hv : P⁻¹ * ρ g = conj P hp ρ g * P⁻¹ := by
    change _ = P⁻¹ * ρ g * P * P⁻¹
    rw [P.mul_nonsing_inv_cancel_right _ hp]
  rw [Matrix.mul_assoc, hv, ← Matrix.mul_assoc, Matrix.mul_assoc Q D,
    e, ← Matrix.mul_assoc Q, conj_rel, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]

end FctCubeSeven.OddTrace

end

section

/- Source: Poonen, Schaefer and Stoll, the reducible case of the equation
of signature (2,3,7). We derive the X₀(7) function directly from the
three conjugate x coordinates. No modular parametrization is assumed. -/

namespace CubeSeven.XSeven

variable {K : Type*} [Field K]

def chord (a b r s w : K) : K :=
  2 * (r ^ 3 + a * r + b + (s ^ 3 + a * s + b)) - (3 * r + 2 * s + w) * (r - s) ^ 2

def disc (a b : K) : K := -16 * (4 * a ^ 3 + 27 * b ^ 2)

def parameter (r s w : K) : K :=
  (s - r) / (w - r) + (w - s) / (r - s) + (r - w) / (s - w) - 8

private def denom (d : K) := d * (d - 1)
private def numer (d : K) := d ^ 3 - 8 * d ^ 2 + 5 * d + 1
private def shift (d : K) := d ^ 4 - 6 * d ^ 3 + 3 * d ^ 2 + 2 * d + 1
private def quart (d : K) := (d ^ 2 - d + 1) *
  (d ^ 6 - 11 * d ^ 5 + 30 * d ^ 4 - 15 * d ^ 3 - 10 * d ^ 2 + 5 * d + 1)
private def sext (d : K) := d ^ 12 - 18 * d ^ 11 + 117 * d ^ 10 - 354 * d ^ 9 +
  570 * d ^ 8 - 486 * d ^ 7 + 273 * d ^ 6 - 222 * d ^ 5 + 174 * d ^ 4 -
  46 * d ^ 3 - 15 * d ^ 2 + 6 * d + 1

set_option maxHeartbeats 8000000 in
private theorem calc_coeff (a b r d : K)
    (h : chord a b r (r + d) (r + 1) = 0)
    (i : chord a b (r + d) (r + 1) r = 0)
    (k : chord a b (r + 1) r (r + d) = 0) :
    -48 * a * denom d ^ 2 = quart d ∧ 864 * b * denom d ^ 3 = sext d := by
  unfold chord at h i k
  have hr : 12 * denom d * r = shift d := by
    unfold denom shift
    linear_combination k + (d - 1) * i - d * h
  constructor
  · unfold quart
    unfold denom shift at hr
    unfold denom
    linear_combination -24 * (d * (d - 1)) ^ 2 * (i - h) +
      (12 * (d * (d - 1)) * r + (d ^ 4 - 6 * d ^ 3 + 3 * d ^ 2 + 2 * d + 1) +
        24 * d * (d * (d - 1))) * hr
  · let C := denom d
    let L := 12 * C * r
    let R := shift d
    have hR : L = R := hr
    have hE : 864 * b * C ^ 3 = R ^ 3 + 36 * d * C * R ^ 2 +
        36 * C ^ 2 * (-d ^ 3 + 11 * d ^ 2 + d) * R +
        216 * C ^ 3 * (-d ^ 4 + 5 * d ^ 3 + 2 * d ^ 2) := by
      dsimp only [L] at hR
      linear_combination 216 * C ^ 3 * (h - (2 * r + d) * (i - h)) +
        ((12 * C * r) ^ 2 + (12 * C * r) * R + R ^ 2 + 36 * d * C * (12 * C * r + R) +
          36 * C ^ 2 * (-d ^ 3 + 11 * d ^ 2 + d)) * hR
    refine hE.trans ?_
    dsimp only [R, C, shift, denom, sext]
    ring

set_option maxHeartbeats 8000000 in
private theorem calc_disc [CharZero K] (a b d : K) (hc : denom d ≠ 0)
    (ha : -48 * a * denom d ^ 2 = quart d) (hb : 864 * b * denom d ^ 3 = sext d) :
    disc a b = denom d * numer d := by
  have h : quart d ^ 3 - sext d ^ 2 = 1728 * denom d ^ 7 * numer d := by
    unfold quart sext denom numer
    ring
  rw [← ha, ← hb] at h
  apply mul_left_cancel₀ (show (1728 : K) * denom d ^ 6 ≠ 0 by
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hc))
  unfold disc
  linear_combination h

set_option maxHeartbeats 8000000 in
private theorem calc_j [CharZero K] (a b j d : K)
    (hc : denom d ≠ 0) (hΔ : disc a b ≠ 0) (hj : j * disc a b = (-48 * a) ^ 3)
    (ha : -48 * a * denom d ^ 2 = quart d) (hb : 864 * b * denom d ^ 3 = sext d) :
    let t := numer d / denom d
    t ≠ 0 ∧ j * t = (t ^ 2 + 13 * t + 49) * (t ^ 2 + 5 * t + 1) ^ 3 := by
  dsimp only
  rw [calc_disc a b d hc ha hb] at hΔ hj
  have hn := right_ne_zero_of_mul hΔ
  refine ⟨div_ne_zero hn hc, ?_⟩
  have he : j * numer d * denom d ^ 7 = quart d ^ 3 := by
    rw [← ha]
    linear_combination denom d ^ 6 * hj
  have he' : quart d ^ 3 =
      (numer d ^ 2 + 13 * numer d * denom d + 49 * denom d ^ 2) *
      (numer d ^ 2 + 5 * numer d * denom d + denom d ^ 2) ^ 3 := by
    unfold numer denom quart
    ring
  rw [he'] at he
  field_simp
  linear_combination he

set_option maxHeartbeats 8000000 in
private theorem chord_scale (a b r s w v : K) (hv : v ≠ 0) (h : chord a b r s w = 0) :
    chord (a / v ^ 2) (b / v ^ 3) (r / v) (s / v) (w / v) = 0 := by
  unfold chord at h ⊢
  field_simp
  linear_combination h

set_option maxHeartbeats 8000000 in
theorem chord_parameter [CharZero K] (a b j r s w : K) (hr : r ≠ s) (hs : s ≠ w) (hw : w ≠ r)
    (h : chord a b r s w = 0) (i : chord a b s w r = 0) (k : chord a b w r s = 0)
    (hΔ : disc a b ≠ 0) (hj : j * disc a b = (-48 * a) ^ 3) :
    let t := parameter r s w
    t ≠ 0 ∧ j * t = (t ^ 2 + 13 * t + 49) * (t ^ 2 + 5 * t + 1) ^ 3 := by
  let v := w - r
  let d := (s - r) / v
  have hv : v ≠ 0 := sub_ne_zero.mpr hw
  have hd : d ≠ 0 := div_ne_zero (sub_ne_zero.mpr hr.symm) hv
  have hd1 : d - 1 ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    have e := (div_eq_iff hv).mp he
    rw [one_mul] at e
    apply hs
    change s - r = w - r at e
    linear_combination e
  have hds : s / v = r / v + d := by dsimp only [d]; rw [← add_div]; ring
  have hdw : w / v = r / v + 1 := by
    field_simp
    dsimp only [v]
    ring
  have h0 := chord_scale a b r s w v hv h
  have h1 := chord_scale a b s w r v hv i
  have h2 := chord_scale a b w r s v hv k
  rw [hds, hdw] at h0 h1 h2
  obtain ⟨ha, hb⟩ := calc_coeff _ _ _ _ h0 h1 h2
  have hscale : disc (a / v ^ 2) (b / v ^ 3) = disc a b / v ^ 6 := by
    unfold disc
    field_simp
  have hΔ' : disc (a / v ^ 2) (b / v ^ 3) ≠ 0 := by
    rw [hscale]
    exact div_ne_zero hΔ (pow_ne_zero 6 hv)
  have hj' : j * disc (a / v ^ 2) (b / v ^ 3) = (-48 * (a / v ^ 2)) ^ 3 := by
    rw [hscale, ← mul_div_assoc, hj]
    field_simp
  have ht : parameter r s w = numer d / denom d := by
    have he : parameter r s w = d + (d - 1) / d + 1 / (1 - d) - 8 := by
      unfold parameter
      have e₁ : (w - s) / (r - s) = (d - 1) / d := by
        rw [eq_div_iff hd]
        dsimp only [d, v]
        have hr' := sub_ne_zero.mpr hr
        have hw' := sub_ne_zero.mpr hw
        field_simp
        ring
      have e₂ : (r - w) / (s - w) = 1 / (1 - d) := by
        rw [eq_div_iff (sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hd1)))]
        dsimp only [d, v]
        have hs' := sub_ne_zero.mpr hs
        have hw' := sub_ne_zero.mpr hw
        field_simp
        ring
      rw [e₁, e₂]
    rw [he]
    have hn : 1 - d ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hd1))
    unfold numer denom
    field_simp
    ring
  dsimp only
  rw [ht]
  exact calc_j _ _ _ _ (mul_ne_zero hd hd1) hΔ' hj' ha hb

end CubeSeven.XSeven

end

section

/- Source: Poonen, Schaefer and Stoll, Twists of X(7), reducible branch.
This file proves the parametrization from the group law on a short model,
using cyclic symmetry under replacing a generator by twice itself. -/

namespace CubeSeven.XSeven

open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

variable {K : Type*} [Field K] {E : Affine K}

private noncomputable def xc (P : E.Point) := P.xRep 0

private theorem xc_neg (P : E.Point) : xc (-P) = xc P := by
  unfold xc
  rw [Point.xRep_neg]

private theorem xc_inj {P Q : E.Point} (hP : P ≠ 0) (hQ : Q ≠ 0) (hx : xc P = xc Q) :
    P = Q ∨ P = -Q := by
  apply Point.eq_or_eq_neg_of_xRep_eq_xRep
  rcases P with _ | ⟨r, u, hu⟩
  · exact False.elim (hP rfl)
  rcases Q with _ | ⟨s, v, hv⟩
  · exact False.elim (hQ rfl)
  change r = s at hx
  subst s
  rfl

set_option maxHeartbeats 1600000 in
private theorem chord_points (h1 : E.a₁ = 0) (h2 : E.a₂ = 0) (h3 : E.a₃ = 0)
    {P Q : E.Point} (hP : P ≠ 0) (hQ : Q ≠ 0) (hne : xc P ≠ xc Q) :
    2 * (xc P ^ 3 + E.a₄ * xc P + E.a₆ + (xc Q ^ 3 + E.a₄ * xc Q + E.a₆)) =
      (xc (P + Q) + xc (P - Q) + 2 * (xc P + xc Q)) * (xc P - xc Q) ^ 2 := by
  classical
  rcases P with _ | ⟨r, u, hu⟩
  · exact False.elim (hP rfl)
  rcases Q with _ | ⟨s, v, hv⟩
  · exact False.elim (hQ rfl)
  change r ≠ s at hne
  have ha := congrFun (Point.xRep_add_of_X_ne hu hv hne) 0
  have hb := congrFun (Point.xRep_sub_of_X_ne hu hv hne) 0
  let P := Point.some r u hu
  let Q := Point.some s v hv
  change xc (P + Q) = ((u - v)^2 + E.a₁ * (u - v) * (r - s) -
    (E.a₂ + r + s) * (r - s)^2) / (r - s)^2 at ha
  change xc (P - Q) = ((u + v + E.a₁ * s + E.a₃)^2 +
    E.a₁ * (u + v + E.a₁ * s + E.a₃) * (r - s) - (E.a₂ + r + s) * (r - s)^2) /
      (r - s)^2 at hb
  have he := (E.equation_iff r u).mp hu.1
  have hf := (E.equation_iff s v).mp hv.1
  simp only [h1, h2, h3, zero_mul, add_zero, zero_add] at ha hb he hf
  have hsq := pow_ne_zero 2 (sub_ne_zero.mpr hne)
  rw [eq_div_iff hsq] at ha hb
  change 2 * (r ^ 3 + E.a₄ * r + E.a₆ + (s ^ 3 + E.a₄ * s + E.a₆)) =
      (xc (P + Q) + xc (P - Q) + 2 * (r + s)) * (r - s) ^ 2
  linear_combination -ha - hb - 2 * he - 2 * hf

private theorem dbl_ne {P : E.Point} (hP : P ≠ 0) (h7 : (7 : ℕ) • P = 0) : P + P ≠ 0 := by
  intro e
  apply hP
  calc
    P = 7 • P - 3 • (P + P) := by abel
    _ = 0 := by rw [h7, e, smul_zero, sub_self]

private theorem cycle {P : E.Point} (h7 : (7 : ℕ) • P = 0) :
    ((P + P) + (P + P)) + ((P + P) + (P + P)) = P := by
  calc
    _ = 7 • P + P := by abel
    _ = P := by rw [h7, zero_add]

private theorem one_chord (h1 : E.a₁ = 0) (h2 : E.a₂ = 0) (h3 : E.a₃ = 0)
    {P : E.Point} (hP : P ≠ 0) (h7 : (7 : ℕ) • P = 0) :
    xc P ≠ xc (P + P) ∧ chord E.a₄ E.a₆ (xc P) (xc (P + P)) (xc ((P + P) + (P + P))) = 0 := by
  have hQ := dbl_ne hP h7
  have hne : xc P ≠ xc (P + P) := by
    intro hx
    rcases xc_inj hP hQ hx with e | e
    · exact hP (add_left_cancel (show P + P = P + 0 by rw [← e, add_zero]))
    · have h3P : P + (P + P) = 0 := eq_neg_iff_add_eq_zero.mp e
      apply hP
      calc
        P = 7 • P - 2 • (P + (P + P)) := by abel
        _ = 0 := by rw [h7, h3P, smul_zero, sub_self]
  have h := chord_points h1 h2 h3 hP hQ hne
  have e : P + (P + P) = -((P + P) + (P + P)) := by
    calc
      _ = 7 • P - ((P + P) + (P + P)) := by abel
      _ = _ := by rw [h7, zero_sub]
  rw [e, xc_neg, show P - (P + P) = -P by abel, xc_neg] at h
  refine ⟨hne, ?_⟩
  unfold chord
  linear_combination h

private noncomputable def invariant (P : E.Point) :=
  parameter (xc P) (xc (P + P)) (xc ((P + P) + (P + P)))

private theorem invariant_neg (P : E.Point) : invariant (-P) = invariant P := by
  have h : -P + -P = -(P + P) := by abel
  unfold invariant
  rw [h, show -(P + P) + -(P + P) = -((P + P) + (P + P)) by abel, xc_neg, xc_neg, xc_neg]

private theorem invariant_double {P : E.Point} (h7 : (7 : ℕ) • P = 0) :
    invariant (P + P) = invariant P := by
  unfold invariant parameter
  rw [cycle h7]
  ring

private theorem invariant_mul {P : E.Point} (h7 : (7 : ℕ) • P = 0)
    {n : ℕ} (hn : n • P ≠ 0) : invariant (n • P) = invariant P := by
  have h₄ := invariant_double (P := P + P) (by rw [smul_add, h7, zero_add])
  have h₂ := invariant_double h7
  have hmod : (n % 7) • P = n • P := by
    calc
      _ = (n % 7 + 7 * (n / 7)) • P := by
        rw [add_smul, mul_comm 7, mul_smul, h7, smul_zero, add_zero]
      _ = n • P := by rw [Nat.mod_add_div]
  rw [← hmod] at hn ⊢
  have hk := Nat.mod_lt n (by decide : 0 < 7)
  generalize n % 7 = k at hk hn ⊢
  interval_cases k
  · exact False.elim (hn (zero_smul _ _))
  · rw [one_smul]
  · rw [two_smul, h₂]
  · have he : (3 : ℕ) • P = -((P + P) + (P + P)) := by
      calc
        _ = 7 • P - ((P + P) + (P + P)) := by abel
        _ = _ := by rw [h7, zero_sub]
    rw [he, invariant_neg, h₄, h₂]
  · rw [show (4 : ℕ) • P = (P + P) + (P + P) by abel, h₄, h₂]
  · have he : (5 : ℕ) • P = -(P + P) := by
      calc
        _ = 7 • P - (P + P) := by abel
        _ = _ := by rw [h7, zero_sub]
    rw [he, invariant_neg, h₂]
  · have he : (6 : ℕ) • P = -P := by
      calc
        _ = 7 • P - P := by abel
        _ = _ := by rw [h7, zero_sub]
    rw [he, invariant_neg]

set_option maxHeartbeats 1600000 in
private theorem invariant_j [CharZero K] (h1 : E.a₁ = 0) (h2 : E.a₂ = 0) (h3 : E.a₃ = 0)
    {P : E.Point} (hP : P ≠ 0) (h7 : (7 : ℕ) • P = 0)
    (j : K) (hΔ : disc E.a₄ E.a₆ ≠ 0) (hj : j * disc E.a₄ E.a₆ = (-48 * E.a₄) ^ 3) :
    let t := invariant P
    t ≠ 0 ∧ j * t = (t ^ 2 + 13 * t + 49) * (t ^ 2 + 5 * t + 1) ^ 3 := by
  have hQ := dbl_ne hP h7
  have h7Q : (7 : ℕ) • (P + P) = 0 := by rw [smul_add, h7, zero_add]
  have hR := dbl_ne hQ h7Q
  have h7R : (7 : ℕ) • ((P + P) + (P + P)) = 0 := by rw [smul_add, h7Q, zero_add]
  obtain ⟨hr, h⟩ := one_chord h1 h2 h3 hP h7
  obtain ⟨hs, i⟩ := one_chord h1 h2 h3 hQ h7Q
  obtain ⟨hw, k⟩ := one_chord h1 h2 h3 hR h7R
  rw [cycle h7] at i hw k
  exact chord_parameter _ _ _ _ _ _ hr hs hw h i k hΔ hj

abbrev Kbar := AlgebraicClosure ℚ

def StableSeven (W : WeierstrassCurve ℚ) : Prop :=
  ∃ P : (W.toAffine.baseChange Kbar).Point, P ≠ 0 ∧ (7 : ℕ) • P = 0 ∧
    ∀ g : Kbar ≃ₐ[ℚ] Kbar, ∃ n : ℕ, Point.map (W' := W.toAffine) g.toAlgHom P = n • P

private theorem map_xc {W : WeierstrassCurve ℚ} (g : Kbar ≃ₐ[ℚ] Kbar)
    (P : (W.toAffine.baseChange Kbar).Point) :
    g (xc P) = xc (Point.map (W' := W.toAffine) g.toAlgHom P) := by
  cases P
  · exact map_one g
  · rfl

private theorem rational_invariant {W : WeierstrassCurve ℚ}
    {P : (W.toAffine.baseChange Kbar).Point} (hP : P ≠ 0) (h7 : (7 : ℕ) • P = 0)
    (hst : ∀ g : Kbar ≃ₐ[ℚ] Kbar, ∃ n : ℕ, Point.map (W' := W.toAffine) g.toAlgHom P = n • P) :
    ∃ t : ℚ, algebraMap ℚ Kbar t = invariant P := by
  apply (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) (invariant P)).mpr
  intro g
  let f := Point.map (W' := W.toAffine) g.toAlgHom
  have he : g (invariant P) = invariant (f P) := by
    unfold invariant parameter
    simp only [f, map_sub, map_add, map_div₀, map_ofNat, map_xc (W := W)]
  rw [he]
  obtain ⟨n, hn⟩ := hst g
  have hne : f P ≠ 0 := by
    rw [← map_zero f]
    exact (Point.map_injective (W' := W.toAffine) g.toAlgHom).ne hP
  change f P = n • P at hn
  rw [hn] at hne ⊢
  exact invariant_mul h7 hne

set_option maxHeartbeats 2000000 in
theorem stable_parameter (W : WeierstrassCurve ℚ)
    (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0) (j : ℚ)
    (hΔ : disc W.a₄ W.a₆ ≠ 0) (hj : j * disc W.a₄ W.a₆ = (-48 * W.a₄) ^ 3)
    (hs : StableSeven W) :
    ∃ t : ℚ, t ≠ 0 ∧ j = (t ^ 2 + 13 * t + 49) * (t ^ 2 + 5 * t + 1) ^ 3 / t := by
  obtain ⟨P, hP, h7, hst⟩ := hs
  obtain ⟨t, ht⟩ := rational_invariant (W := W) hP h7 hst
  let f := algebraMap ℚ Kbar
  have hz : f (disc W.a₄ W.a₆) ≠ 0 := (map_ne_zero f).mpr hΔ
  have he := congrArg f hj
  simp only [disc, map_mul, map_add, map_pow, map_neg, map_ofNat] at hz he
  have h := invariant_j (E := W.toAffine.baseChange Kbar) (by change f W.a₁ = 0; rw [h1, map_zero])
    (by change f W.a₂ = 0; rw [h2, map_zero]) (by change f W.a₃ = 0; rw [h3, map_zero])
    hP h7 (f j) hz he
  dsimp only at h
  rw [← ht] at h
  have ht0 : t ≠ 0 := fun h0 => h.1 (by rw [h0, map_zero])
  refine ⟨t, ht0, (eq_div_iff ht0).mpr ?_⟩
  apply (algebraMap ℚ Kbar).injective
  simp only [map_mul, map_pow, map_add, map_ofNat]
  exact h.2

end CubeSeven.XSeven

end

section

/-!
Actual geometric 7-torsion in Poonen, Schaefer and Stoll, section 6.
The division-polynomial criterion is the TorsionCount module of
FnsTwistsAtTwo. Degree gives at most 49 points; without a stable
subgroup, existence of one nonzero torsion point forces equality.
-/
namespace FctCubeSeven.SevenAction

open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open CubeSeven.XSeven Conjectures.Goldbach.FnsTwistsAtTwoAux
open scoped Classical

abbrev Gal := Kbar ≃ₐ[ℚ] Kbar
abbrev V := Fin 2 → ZMod 7
noncomputable abbrev EC (W : WeierstrassCurve ℚ) := W.toAffine.baseChange Kbar

noncomputable def tors (W : WeierstrassCurve ℚ) : AddSubgroup (EC W).Point :=
  ((7 : ℕ) • AddMonoidHom.id (EC W).Point).ker

private theorem killed (W : WeierstrassCurve ℚ) (P : tors W) :
    (7 : ℕ) • P = 0 := by
  apply Subtype.ext
  exact P.property

noncomputable abbrev modSeven (W : WeierstrassCurve ℚ) : Module (ZMod 7) (tors W) :=
  AddCommGroup.zmodModule (killed W)

variable (W : WeierstrassCurve ℚ) [W.IsElliptic] (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0)

include h₁ h₃ in
private theorem tors_bound :
    ∃ S : Finset (EC W).Point, S.card ≤ 49 ∧ ∀ P : tors W, P.val ∈ S := by
  have e₁ : (EC W).a₁ = 0 := by
    change algebraMap ℚ Kbar W.a₁ = 0
    rw [h₁, map_zero]
  have e₃ : (EC W).a₃ = 0 := by
    change algebraMap ℚ Kbar W.a₃ = 0
    rw [h₃, map_zero]
  have h₇ : ((7 : ℤ) : Kbar) ≠ 0 := by norm_num
  have hn : ¬ Even (7 : ℤ) := by decide
  let Xs := ((EC W).preΨ 7).roots.toFinset
  have hs : Xs.card ≤ 24 := by
    have hcard : Xs.card ≤ ((EC W).preΨ 7).natDegree :=
      (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)
    rw [(EC W).natDegree_preΨ h₇, ite_eq_right hn] at hcard
    exact hcard
  let : (EC W).IsElliptic := show (W.map (algebraMap ℚ Kbar)).IsElliptic from inferInstance
  choose y hy using TorsionCount.exists_point e₁ e₃
  let f : Kbar → (EC W).Point := fun x => Point.some x (y x) (hy x)
  refine ⟨insert 0 ((Xs.image f) ∪ (Xs.image fun x => -f x)), ?_, ?_⟩
  · refine (Finset.card_insert_le _ _).trans ?_
    have h := Finset.card_union_le (Xs.image f) (Xs.image fun x => -f x)
    have ha : (Xs.image f).card ≤ 24 := Finset.card_image_le.trans hs
    have hb : (Xs.image fun x => -f x).card ≤ 24 := Finset.card_image_le.trans hs
    omega
  · rintro ⟨(_ | ⟨x,z,hz⟩), he⟩
    · exact Finset.mem_insert_self _ _
    have h0 := (TorsionCount.smul_eq_zero_iff_ΨSq e₁ e₃ hz 7).mp he
    have hx : x ∈ Xs := by
      unfold Xs
      rw [Multiset.mem_toFinset,
        mem_roots ((EC W).preΨ_ne_zero h₇), IsRoot]
      change ((EC W).ΨSq 7).eval x = 0 at h0
      rw [WeierstrassCurve.ΨSq, ite_eq_right hn, mul_one, eval_pow, pow_eq_zero_iff two_ne_zero] at h0
      exact h0
    apply Finset.mem_insert_of_mem
    rw [Finset.mem_union]
    rcases Point.eq_or_eq_neg_of_xRep_eq_xRep
        (P := Point.some x z hz) (Q := f x) rfl with eq | eq
    · exact Or.inl (Finset.mem_image.mpr ⟨x,hx,eq.symm⟩)
    · exact Or.inr (Finset.mem_image.mpr ⟨x,hx,eq.symm⟩)

private noncomputable def operation (g : Gal) : tors W →+ tors W :=
  let f := Point.map (W' := W.toAffine) g.toAlgHom
  { toFun := fun P => ⟨f P.val, show (7 : ℕ) • f P.val = 0 by
      rw [← map_nsmul, show (7 : ℕ) • P.val = 0 from P.property, map_zero]⟩
    map_zero' := Subtype.ext (map_zero f)
    map_add' := fun _ _ => Subtype.ext (map_add f _ _) }

include h₁ h₃ in
theorem rank_two (h : ¬StableSeven W) :
    letI := modSeven W
    Module.finrank (ZMod 7) (tors W) = 2 := by
  let := modSeven W
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨S,hs,hsub⟩ := tors_bound W h₁ h₃
  let f : tors W → S := fun P => ⟨P.val, hsub P⟩
  have inj : Function.Injective f := fun _ _ e => Subtype.ext (congrArg (fun t : S => t.val) e)
  let : Fintype (tors W) := Fintype.ofInjective f inj
  have hcard := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe, Module.card_eq_pow_finrank (K := ZMod 7), ZMod.card] at hcard
  have upper : Module.finrank (ZMod 7) (tors W) ≤ 2 := by
    by_contra! hi
    have hp : 7^3 ≤ 7^Module.finrank (ZMod 7) (tors W) :=
      Nat.pow_le_pow_right (by decide) hi
    omega
  suffices lower : ¬Module.finrank (ZMod 7) (tors W) ≤ 1 by omega
  intro hj
  obtain ⟨P,hP⟩ := finrank_le_one_iff.mp hj
  have e₁ : (EC W).a₁ = 0 := by
    change algebraMap ℚ Kbar W.a₁ = 0
    rw [h₁, map_zero]
  have e₃ : (EC W).a₃ = 0 := by
    change algebraMap ℚ Kbar W.a₃ = 0
    rw [h₃, map_zero]
  let : (EC W).IsElliptic := show (W.map (algebraMap ℚ Kbar)).IsElliptic from inferInstance
  obtain ⟨Q,hQ,h7⟩ := exists_nonzero_prime_torsion e₁ e₃ (by decide : Nat.Prime 7)
  have hn : P.val ≠ 0 := by
    intro e
    obtain ⟨a,ha⟩ := hP ⟨Q,h7⟩
    rw [show P = 0 from Subtype.ext e, smul_zero] at ha
    exact hQ (congrArg Subtype.val ha.symm)
  apply h
  refine ⟨P.val, hn, P.property, ?_⟩
  intro g
  obtain ⟨a,ha⟩ := hP (operation W g P)
  exact ⟨a.val, congrArg Subtype.val ha.symm⟩


open Matrix

def Realizes (ρ : Gal →* OddTrace.Mat (ZMod 7)) : Prop :=
  ∃ e : V ≃+ tors W, ∀ g v, (e (ρ g *ᵥ v)).val =
    Point.map (W' := W.toAffine) g.toAlgHom (e v).val

def Irred (ρ : Gal →* OddTrace.Mat (ZMod 7)) : Prop :=
  ∀ v : V, v ≠ 0 → ∃ g : Gal, ∀ a : ZMod 7, ρ g *ᵥ v ≠ a • v

omit [W.IsElliptic] in
theorem noLine_of_realizes (h : ¬StableSeven W) {ρ : Gal →* OddTrace.Mat (ZMod 7)}
    (hr : Realizes W ρ) : Irred ρ := by
  obtain ⟨e,he⟩ := hr
  intro v hv
  by_contra! hn
  have hp : (e v).val ≠ 0 := by
    intro E
    exact hv (e.injective ((show e v = 0 from Subtype.ext E).trans (map_zero e).symm))
  apply h
  refine ⟨(e v).val,hp,(e v).property,?_⟩
  intro g
  obtain ⟨a,ha⟩ := hn g
  refine ⟨a.val, ?_⟩
  rw [← he,ha, ← ZMod.natCast_zmod_val a, Nat.cast_smul_eq_nsmul, map_nsmul]
  simp

include h₁ h₃ in
theorem matrix_action (h : ¬StableSeven W) :
    ∃ ρ : Gal →* OddTrace.Mat (ZMod 7), Realizes W ρ ∧ Irred ρ := by
  let := modSeven W
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨S,_,hsub⟩ := tors_bound W h₁ h₃
  let f : tors W → S := fun P => ⟨P.val,hsub P⟩
  have inj : Function.Injective f := fun _ _ e => Subtype.ext (congrArg (fun t : S => t.val) e)
  let : Fintype (tors W) := Fintype.ofInjective f inj
  let b := Module.finBasisOfFinrankEq (ZMod 7) (tors W) (rank_two W h₁ h₃ h)
  let L := fun g : Gal => (operation W g).toZModLinearMap 7
  have h1 : L 1 = LinearMap.id := by
    apply LinearMap.ext
    intro P
    apply Subtype.ext
    exact Point.map_id (W' := W.toAffine) P.val
  have hmul (g h : Gal) : L (g*h) = (L g).comp (L h) := by
    apply LinearMap.ext
    intro P
    apply Subtype.ext
    exact (Point.map_map (W' := W.toAffine) h.toAlgHom g.toAlgHom P.val).symm
  let ρ : Gal →* OddTrace.Mat (ZMod 7) :=
    { toFun := fun g => LinearMap.toMatrix b b (L g)
      map_one' := by rw [h1, LinearMap.toMatrix_id]
      map_mul' := fun g h => by rw [hmul, LinearMap.toMatrix_comp b b b] }
  suffices hr : Realizes W ρ from ⟨ρ,hr,noLine_of_realizes W h hr⟩
  refine ⟨b.equivFun.symm.toAddEquiv, ?_⟩
  intro g v
  change (b.equivFun.symm (LinearMap.toMatrix b b (L g) *ᵥ v)).val =
    (L g (b.equivFun.symm v)).val
  obtain ⟨x,rfl⟩ := b.equivFun.surjective v
  have he : LinearMap.toMatrix b b (L g) *ᵥ b.equivFun x = b.equivFun (L g x) :=
    LinearMap.toMatrix_mulVec_repr b b (L g) x
  rw [he, b.equivFun.symm_apply_apply, b.equivFun.symm_apply_apply]

end FctCubeSeven.SevenAction

end
