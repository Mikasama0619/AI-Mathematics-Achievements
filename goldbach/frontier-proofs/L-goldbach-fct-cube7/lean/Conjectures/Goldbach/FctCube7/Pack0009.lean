import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Rat.Cast.Lemmas
import Conjectures.Goldbach.FctCube7.Pack0008
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Trace.Defs
import Mathlib.RingTheory.Norm.Defs
import Mathlib.RingTheory.PowerBasis
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.Tactic.NormNum.IsSquare
import Conjectures.Goldbach.FctCube7.KummerGroup
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Field.ZMod
import Conjectures.Goldbach.FctCube7.Pack0003
import Mathlib.RingTheory.Norm.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Nat.Find

section

/- The pure cubic field in a two descent on the fourth twist of
Poonen, Schaefer and Stoll. The discriminant estimate uses a power basis
over the rationals, not an identification of the order with the full
integer ring. Adapted from the pure cube calculation in this proof. -/

namespace FctCubeSeven.C4

open Polynomial NumberField Module

private theorem integral_of_cube {R : Type} [CommRing R] {x : R} (h : x ^ 3 = 7) :
    IsIntegral ℤ x := by
  refine ⟨X ^ 3 - C 7, monic_X_pow_sub_C _ (by decide), ?_⟩
  rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, map_ofNat, h, sub_self]

theorem cube_irreducible : Irreducible ((X : ℚ[X]) ^ 3 - C 7) := by
  apply irreducible_X_pow_sub_C_of_prime (by decide)
  intro x hx
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have ht := congrArg (padicValRat 7) hx
  have h2 : padicValRat 7 (7 : ℚ) = 1 := by
    simpa using padicValRat.self (p := 7) (by decide)
  rw [padicValRat.pow, h2] at ht
  omega

private theorem with_generator {R : Prop} {K : Type} [Field K] [NumberField K]
    (P : PowerBasis ℚ K) (he : P.gen ^ 3 = 7) (hd : P.dim = 3)
    (h : ∀ θ : 𝓞 K, θ ^ 3 = 7 → ∀ P : PowerBasis ℚ K, P.gen = (θ : K) → P.dim = 3 → R) :
    R := by
  let θ : 𝓞 K := ⟨P.gen, integral_of_cube he⟩
  have ht : θ ^ 3 = 7 := by
    apply IsFractionRing.injective (𝓞 K) K
    rw [map_pow, map_ofNat]
    exact he
  exact h θ ht P rfl hd

set_option maxHeartbeats 600000 in
theorem with_cube_field {R : Prop}
    (h : ∀ {K : Type} [Field K] [NumberField K], ∀ θ : 𝓞 K, θ ^ 3 = 7 →
      ∀ P : PowerBasis ℚ K, P.gen = (θ : K) → P.dim = 3 → R) : R := by
  let f : ℚ[X] := X ^ 3 - C 7
  have hf : Fact (Irreducible f) := ⟨cube_irreducible⟩
  have he : (AdjoinRoot.root f) ^ 3 = 7 := by
    refine (root_X_pow_sub_C_pow 3 (7 : ℚ)).trans ?_
    change AdjoinRoot.of f 7 = 7
    exact map_ofNat (AdjoinRoot.of f) 7
  let P := AdjoinRoot.powerBasis hf.out.ne_zero
  have hd : P.dim = 3 := by
    change ((X : ℚ[X]) ^ 3 - C 7).natDegree = 3
    rw [natDegree_X_pow_sub_C]
  exact with_generator (K := AdjoinRoot f) P he hd h

variable {K : Type} [Field K] [NumberField K]

theorem cube_minpoly (θ : 𝓞 K) (hθ : θ ^ 3 = 7) (P : PowerBasis ℚ K)
    (hP : P.gen = (θ : K)) : minpoly ℚ P.gen = X ^ 3 - C 7 := by
  have hz : (θ : K) ^ 3 = 7 := by
    simpa only [map_pow, map_ofNat] using congrArg (algebraMap (𝓞 K) K) hθ
  symm
  apply minpoly.eq_of_irreducible_of_monic cube_irreducible _ (monic_X_pow_sub_C _ (by decide))
  rw [map_sub, map_pow, aeval_X, aeval_C, map_ofNat, hP, hz, sub_self]

theorem shifted_norm (θ : 𝓞 K) (hθ : θ ^ 3 = 7) (P : PowerBasis ℚ K)
    (hP : P.gen = (θ : K)) (hd : P.dim = 3) (r : ℚ) :
    Algebra.norm ℚ ((θ : K) - algebraMap ℚ K r) = 7 - r ^ 3 := by
  have hm := cube_minpoly θ hθ P hP
  rw [← charpoly_leftMulMatrix P] at hm
  have he := congrArg (Polynomial.eval r) hm
  rw [Matrix.eval_charpoly, eval_sub, eval_pow, eval_X, eval_C] at he
  have hc : Algebra.leftMulMatrix P.basis (algebraMap ℚ K r) = Matrix.scalar _ r :=
    (Algebra.leftMulMatrix P.basis).commutes r
  rw [← hP, Algebra.norm_eq_matrix_det P.basis, map_sub, hc, ← neg_sub,
    Matrix.det_neg, he, Fintype.card_fin, hd]
  ring

set_option maxHeartbeats 1800000 in
theorem power_discr (θ : 𝓞 K) (hθ : θ ^ 3 = 7) (P : PowerBasis ℚ K)
    (hP : P.gen = (θ : K)) (hd : P.dim = 3) :
    Algebra.discr ℚ P.basis = -1323 := by
  have hf : finrank ℚ K = 3 := P.finrank.trans hd
  have hm := cube_minpoly θ hθ P hP
  have hn : Algebra.norm ℚ P.gen = 7 := by
    rw [Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly P, hm, hd]
    norm_num [coeff_X_pow]
  have he : aeval P.gen (minpoly ℚ P.gen).derivative = (3 : K) * P.gen ^ 2 := by
    rw [hm, derivative_sub, derivative_X_pow, derivative_C, sub_zero]
    norm_num
  have h7 : Algebra.norm ℚ (3 : K) = 3 ^ 3 := by
    simpa [hf] using (Algebra.norm_natCast (R := ℚ) (S := K) 3)
  rw [Algebra.discr_powerBasis_eq_norm ℚ P, he, map_mul, map_pow, hn, h7, hf]
  norm_num

set_option maxHeartbeats 2400000 in
theorem field_discr_dvd (θ : 𝓞 K) (hθ : θ ^ 3 = 7) (P : PowerBasis ℚ K)
    (hP : P.gen = (θ : K)) (hd : P.dim = 3) :
    NumberField.discr K ∣ -1323 := by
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
theorem minkowski_lt (θ : 𝓞 K) (hθ : θ ^ 3 = 7) (P : PowerBasis ℚ K)
    (hP : P.gen = (θ : K)) (hd : P.dim = 3) :
    (4 / π) ^ nrComplexPlaces K * ((Nat.factorial (finrank ℚ K) : ℝ) /
      (finrank ℚ K) ^ (finrank ℚ K) * √|NumberField.discr K|) < 11 := by
  have hf : finrank ℚ K = 3 := P.finrank.trans hd
  have hr : nrComplexPlaces K ≤ 1 := by
    have hh := card_add_two_mul_card_eq_rank K
    omega
  have hD : |NumberField.discr K| ≤ 1323 := by
    have hu := Int.natAbs_le_of_dvd_ne_zero (field_discr_dvd θ hθ P hP hd) (by decide)
    rw [Int.abs_eq_natAbs]
    omega
  have hs : √|NumberField.discr K| ≤ (37 : ℝ) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num, ?_⟩
    have hh : (↑|NumberField.discr K| : ℝ) ≤ 1323 := by exact_mod_cast hD
    rw [Int.cast_abs] at hh
    norm_num
    linarith
  have hp : (4 / π) ^ nrComplexPlaces K ≤ ((4 : ℝ) / 3.14) ^ 1 := by
    calc
      _ ≤ (4 / π) ^ 1 := pow_le_pow_right₀ ((one_le_div Real.pi_pos).mpr Real.pi_lt_four.le) hr
      _ ≤ _ := by gcongr; exact Real.pi_gt_d2.le
  rw [hf]
  calc
    _ ≤ ((4 : ℝ) / 3.14) ^ 1 * ((Nat.factorial 3 : ℝ) / (3 : ℝ) ^ 3 * 37) := by
      simp only [Nat.cast_ofNat]
      exact mul_le_mul hp (mul_le_mul_of_nonneg_left hs (by positivity)) (by positivity)
        (by positivity)
    _ < _ := by norm_num [Nat.factorial]

open scoped nonZeroDivisors

private theorem span_scalar_norm (P : PowerBasis ℚ K) (hd : P.dim = 3) (p : ℕ) :
    Ideal.absNorm (Ideal.span {(p:𝓞 K)}) = p ^ 3 := by
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, P.finrank, hd]

private theorem cert_two (θ : 𝓞 K) (hθ : θ ^ 3 = 7) (P : PowerBasis ℚ K)
    (hP : P.gen = (θ : K)) (hd : P.dim = 3) :
    Ideal.absNorm (Ideal.span {θ + 1}) = 2 ^ 3 ∧
    Ideal.absNorm (Ideal.span {θ^2-θ+1}) = 4 ^ 3 := by
  have h₁ : Algebra.norm ℤ (θ + 1) = 8 := by
    apply Int.cast_injective (α:=ℚ)
    rw [Algebra.coe_norm_int]
    have hh := shifted_norm θ hθ P hP hd (-1)
    norm_num at hh ⊢
    exact hh
  have h₂ : Ideal.absNorm (Ideal.span {θ + 1}) = 2 ^ 3 := by
    rw [Ideal.absNorm_span_singleton,h₁]
    rfl
  refine ⟨h₂,?_⟩
  have hh : Ideal.absNorm (Ideal.span {θ + 1}) *
      Ideal.absNorm (Ideal.span {θ^2-θ+1}) = 8^3 := by
    rw [← map_mul,Ideal.span_singleton_mul_span_singleton,
      show (θ+1)*(θ^2-θ+1)=(8:𝓞 K) by linear_combination hθ]
    exact span_scalar_norm P hd 8
  rw [h₂] at hh
  omega

private theorem cert_five (θ : 𝓞 K) (hθ : θ ^ 3 = 7) (P : PowerBasis ℚ K)
    (hP : P.gen = (θ : K)) (hd : P.dim = 3) :
    Ideal.absNorm (Ideal.span {3*θ - 4}) = 5 ^ 3 := by
  have h₁ : Algebra.norm ℤ (3*θ - 4) = 125 := by
    apply Int.cast_injective (α:=ℚ)
    rw [Algebra.coe_norm_int]
    have hh := shifted_norm θ hθ P hP hd (4/3)
    have hn : Algebra.norm ℚ (3:K) = 3^3 := by
      simpa [P.finrank,hd] using (Algebra.norm_natCast (R:=ℚ) (S:=K) 3)
    have he : ((3*θ-4:𝓞 K):K) = 3*((θ:K)-algebraMap ℚ K (4/3)) := by
      change algebraMap (𝓞 K) K (3*θ-4) = _
      rw [map_sub,map_mul,map_ofNat,map_ofNat,map_div₀,map_ofNat,map_ofNat]
      ring
    rw [he,map_mul,hn,hh]
    norm_num
  rw [Ideal.absNorm_span_singleton,h₁]
  rfl

private theorem principal_by_norm (J : Ideal (𝓞 K)) (m : ℕ) (hm : 0 < m)
    (hmin : m ≤ J.absNorm) (α : 𝓞 K)
    (hN : Ideal.absNorm (Ideal.span {α}) = m^3)
    (hJ : J^3 ∣ Ideal.span {α}) : Submodule.IsPrincipal (J^3) := by
  obtain ⟨I,hI⟩ := hJ
  rw [hI,map_mul,map_pow] at hN
  have hi : I.absNorm = 1 := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos (hm.trans_le hmin) 3)
    rw [hN,mul_one]
    refine le_antisymm (Nat.pow_le_pow_left hmin _) ?_
    exact Nat.le_of_dvd (pow_pos hm 3) ⟨_,hN.symm⟩
  have htop : I = 1 := (Ideal.absNorm_eq_one_iff.mp hi).trans Ideal.one_eq_top.symm
  rw [htop,mul_one] at hI
  exact ⟨α,hI.symm⟩

private theorem principal_by_factor (J : Ideal (𝓞 K)) (hJ : Prime J)
    (m : ℕ) (hm : 0 < m) (hmin : m ≤ J.absNorm) (x α β : 𝓞 K)
    (hx : x ∈ J) (hβ : β ∉ J) (he : β*α=x^3)
    (hN : Ideal.absNorm (Ideal.span {α}) = m^3) :
    Submodule.IsPrincipal (J^3) := by
  apply principal_by_norm J m hm hmin α hN
  have hn : ¬ J ∣ Ideal.span {β} :=
    fun h ↦ hβ ((Ideal.span_singleton_le_iff_mem J).mp (Ideal.dvd_iff_le.mp h))
  apply hJ.pow_dvd_of_dvd_mul_left 3 hn
  rw [Ideal.span_singleton_mul_span_singleton,he,← Ideal.span_singleton_pow]
  exact pow_dvd_pow_of_dvd (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem J).mpr hx)) _

private theorem norm_first (p n : ℕ) (h : 1 < p) (hn : 0 < n) (hl : p^n < p^2) :
    p ^ n = p := by
  have h' : n < 2 := by
    by_contra! h'
    exact hl.not_ge (Nat.pow_le_pow_right (by omega) h')
  rw [show n = 1 by omega,pow_one]

set_option maxHeartbeats 1500000 in
private theorem small_prime (θ : 𝓞 K) (hθ : θ ^ 3 = 7) (P : PowerBasis ℚ K)
    (hP : P.gen = (θ : K)) (hd : P.dim = 3)
    (J : Ideal (𝓞 K)) (hne : J ≠ ⊥) (hJ : J.IsPrime)
    (hb : J.absNorm ≤ 10) : Submodule.IsPrincipal (J^3) := by
  classical
  have hpr := (Ideal.prime_iff_isPrime hne).mpr hJ
  have hmax : J.IsMaximal := hJ.isMaximal hne
  let _ := Ideal.Quotient.field J
  have hfin := Ring.HasFiniteQuotients.finiteQuotient hne
  let _ := Fintype.ofFinite (𝓞 K ⧸ J)
  let g := Ideal.Quotient.mk J
  let x := g θ
  have hx : x^3 = 7 := by rw [show x = g θ by rfl,←map_pow,hθ,map_ofNat]
  obtain ⟨p,hchar,n,hp,hq⟩ := FiniteField.card' (𝓞 K ⧸ J)
  have hn : J.absNorm = p^(n:ℕ) := by
    rw [Ideal.absNorm_eq_natCard,Nat.card_eq_fintype_card,hq]
  have hlow : p ≤ J.absNorm := by rw [hn];exact Nat.le_self_pow n.pos.ne' p
  have hp10 := hlow.trans hb
  have cases' : p=2 ∨ p=3 ∨ p=5 ∨ p=7 := by
    interval_cases p <;> first | decide | exact absurd hp (by decide)
  have hzero : (p : 𝓞 K ⧸ J) = 0 := CharP.cast_eq_zero _ p
  have hm : (p : 𝓞 K) ∈ J := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_natCast,hzero]
  have hpow := FiniteField.pow_card x
  rw [hq] at hpow
  rcases cases' with rfl|rfl|rfl|rfl
  · norm_num only [Nat.cast_ofNat] at hzero hm
    obtain ⟨hn₁,hn₂⟩ := cert_two θ hθ P hP hd
    by_cases he : x+1 = 0
    · have ht : θ^2-θ+1 ∉ J := by
        intro h
        have e : g (θ^2-θ+1) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h
        rw [map_add,map_sub,map_pow,map_one] at e
        change x^2-x+1=0 at e
        apply one_ne_zero (α:=𝓞 K ⧸ J)
        linear_combination e-(x-2)*he-hzero
      exact principal_by_factor J hpr 2 (by decide) hlow 2 (θ+1) _ hm ht
        (by linear_combination hθ) hn₁
    · have ht : θ+1 ∉ J := by
        intro h
        have e : g (θ+1) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h
        rw [map_add,map_one] at e
        exact he e
      have hq4 : 4 ≤ J.absNorm := by
        by_contra! h4
        have hp2 := norm_first 2 n (by decide) n.pos (by rw [←hn]; exact h4)
        rw [hp2] at hpow
        apply he
        linear_combination hx-(x+1)*hpow+4*hzero
      exact principal_by_factor J hpr 4 (by decide) hq4 2 (θ^2-θ+1) _ hm ht
        (by linear_combination hθ) hn₂
  · norm_num only [Nat.cast_ofNat] at hzero
    have he : x-1 = 0 := by
      apply eq_zero_of_pow_eq_zero (n:=3)
      linear_combination hx+(-x^2+x+2)*hzero
    have hl : θ - 1 ∈ J := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [map_sub,map_one]
      exact he
    have ht : 2+θ-θ^2 ∉ J := by
      intro h
      have e : g (2+θ-θ^2) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h
      rw [map_sub,map_add,map_ofNat,map_pow] at e
      change 2+x-x^2=0 at e
      apply one_ne_zero (α:=𝓞 K ⧸ J)
      linear_combination hzero-e-x*he
    exact principal_by_factor J hpr 3 (by decide) hlow (θ-1) 3 _ hl ht
      (by linear_combination -hθ) (span_scalar_norm P hd 3)
  · norm_num only [Nat.cast_ofNat] at hzero hm
    have hp5 := norm_first 5 n (by decide) n.pos (by rw [←hn];omega)
    rw [hp5] at hpow
    have hh : x^2+1=0 := by linear_combination (x^3+7)*hx-x*hpow+10*hzero
    have he : 3*x-4=0 := by linear_combination 3*x*hh-3*hx-5*hzero
    have ht : 9*θ^2+12*θ+16 ∉ J := by
      intro h
      have e : g (9*θ^2+12*θ+16) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h
      simp only [map_add,map_mul,map_pow,map_ofNat] at e
      change 9*x^2+12*x+16=0 at e
      apply one_ne_zero (α:=𝓞 K ⧸ J)
      linear_combination 2*e-2*(3*x+8)*he-19*hzero
    exact principal_by_factor J hpr 5 (by decide) hlow 5 (3*θ-4) _ hm ht
      (by linear_combination 27*hθ) (cert_five θ hθ P hP hd)
  · norm_num only [Nat.cast_ofNat] at hzero
    have ht : θ ∈ J := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      exact eq_zero_of_pow_eq_zero (hx.trans hzero)
    have h₁ : (1:𝓞 K) ∉ J := mt (Ideal.eq_top_iff_one J).mpr hJ.ne_top
    exact principal_by_factor J hpr 7 (by decide) hlow θ 7 1 ht h₁
      (by rw [one_mul,hθ]) (span_scalar_norm P hd 7)

omit [NumberField K] in
private theorem principal_prod (l : Multiset (Ideal (𝓞 K)))
    (h : ∀ J ∈ l, Submodule.IsPrincipal (J^3)) :
    Submodule.IsPrincipal (l.prod^3) := by
  induction l using Multiset.induction_on with
  | empty =>
    rw [Multiset.prod_zero,one_pow]
    exact Ideal.mem_isPrincipalSubmonoid_iff.mp (Ideal.isPrincipalSubmonoid (𝓞 K)).one_mem
  | @cons a l ih =>
    rw [Multiset.prod_cons,mul_pow]
    apply Ideal.mem_isPrincipalSubmonoid_iff.mp
    apply (Ideal.isPrincipalSubmonoid (𝓞 K)).mul_mem
    · exact Ideal.mem_isPrincipalSubmonoid_iff.mpr (h a (Multiset.mem_cons_self _ _))
    · exact Ideal.mem_isPrincipalSubmonoid_iff.mpr (ih (fun J hJ => h J (Multiset.mem_cons_of_mem hJ)))

private theorem class_pow_zero {R : Type} [CommRing R] [IsDedekindDomain R]
    (I : (Ideal R)⁰) (n : ℕ) :
    ClassGroup.mk0 I ^ n = 1 ↔ Submodule.IsPrincipal ((I : Ideal R) ^ n) := by
  rw [← map_pow, ClassGroup.mk0_eq_one_iff, SubmonoidClass.coe_pow]

private theorem class_odd_principal {R : Type} [CommRing R] [IsDedekindDomain R]
    (hall : ∀ C : ClassGroup R, C^3=1)
    (I : Ideal R) (h : Submodule.IsPrincipal (I^2)) : Submodule.IsPrincipal I := by
  by_cases h0 : I = 0
  · rw [h0,Ideal.zero_eq_bot]
    exact bot_isPrincipal
  let J : (Ideal R)⁰ := ⟨I,mem_nonZeroDivisors_iff_ne_zero.mpr h0⟩
  have hx : ClassGroup.mk0 J ^ 2 = 1 := (class_pow_zero J 2).mpr h
  have hc := hall (ClassGroup.mk0 J)
  rw [show 3=2+1 by decide,pow_succ,hx,one_mul] at hc
  exact (ClassGroup.mk0_eq_one_iff J.2).mp hc

theorem class_cube (θ : 𝓞 K) (hθ : θ^3 = 7) (P : PowerBasis ℚ K)
    (hP : P.gen = (θ : K)) (hd : P.dim = 3) (C : ClassGroup (𝓞 K)) : C^3=1 := by
  classical
  obtain ⟨I,rfl,hI⟩ := exists_ideal_in_class_of_norm_le C
  have hb : Ideal.absNorm (I : Ideal (𝓞 K)) < 11 := by
    exact_mod_cast lt_of_le_of_lt hI (minkowski_lt θ hθ P hP hd)
  rw [class_pow_zero]
  rw [← Ideal.prod_normalizedFactors_eq_self (nonZeroDivisors.coe_ne_zero I)]
  apply principal_prod
  intro J hJ
  obtain ⟨hpr,hle⟩ := (Ideal.mem_normalizedFactors_iff (nonZeroDivisors.coe_ne_zero I)).mp hJ
  have hn : J ≠ ⊥ := by
    intro hzero
    rw [hzero] at hle
    exact nonZeroDivisors.coe_ne_zero I (bot_unique hle)
  apply small_prime θ hθ P hP hd J hn hpr
  have h := Nat.le_of_dvd (Ideal.absNorm_pos_of_nonZeroDivisors I)
    (Ideal.absNorm_dvd_absNorm_of_le hle)
  omega

theorem principal_of_square (θ : 𝓞 K) (hθ : θ^3 = 7) (P : PowerBasis ℚ K)
    (hP : P.gen = (θ : K)) (hd : P.dim = 3) (I : Ideal (𝓞 K))
    (h : Submodule.IsPrincipal (I^2)) : Submodule.IsPrincipal I :=
  class_odd_principal (class_cube θ hθ P hP hd) I h

end FctCubeSeven.C4

/-!
Projection of the fourth quartic of Poonen, Schaefer and Stoll
to its elliptic quotient over the pure cubic field. We retain the
rational line intercept as well as the trace and square norm conditions.
-/
namespace FctCubeSeven.C4

open NumberField Module Matrix

def E {k : Type} [Field k] (x y : k) : Prop :=
  y^2 + x*y = x^3 - 37*x^2 + 343*x

theorem short {k : Type} [Field k] {x y : k} (h : E x y) :
    (8*y+4*x)^2 = (4*x)*((4*x)^2-147*(4*x)+5488) := by
  unfold E at h
  linear_combination 64*h

theorem cubic {k : Type} [Field k] {x y u : k} (h : E x y) (he : y+4*x=u) :
    x^3-49*x^2+7*(u+49)*x-u^2 = 0 := by
  subst u
  unfold E at h
  linear_combination -h

section
variable {K : Type} [Field K] [CharZero K]

noncomputable def lin (r : K) (a b c : ℚ) : K :=
  a + (b:K)*r + (c:K)*r^2

noncomputable def basis (P : PowerBasis ℚ K) (hd : P.dim = 3) : Basis (Fin 3) ℚ K :=
  P.basis.reindex (finCongr hd)

theorem basis_apply {r : K} (P : PowerBasis ℚ K) (hp : P.gen = r)
    (hd : P.dim = 3) (i : Fin 3) : basis P hd i = r^i.val := by
  rw [basis, Basis.reindex_apply, P.basis_eq_pow, hp]
  rfl

theorem coords {r : K} (P : PowerBasis ℚ K) (hp : P.gen = r)
    (hd : P.dim = 3) (a b c : ℚ) (i : Fin 3) :
    (basis P hd).repr (lin r a b c) i = ![a,b,c] i := by
  let e := basis P hd
  have he : lin r a b c = a • e 0 + b • e 1 + c • e 2 := by
    simp [e, basis_apply P hp, Rat.smul_def, lin]
  rw [he]
  change e.repr _ i = _
  simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply,
    Basis.repr_self_apply, smul_eq_mul]
  fin_cases i <;> norm_num

theorem expand {r : K} (P : PowerBasis ℚ K) (hp : P.gen = r)
    (hd : P.dim = 3) (x : K) : ∃ a b c : ℚ, x = lin r a b c := by
  let e := basis P hd
  refine ⟨e.repr x 0,e.repr x 1,e.repr x 2,?_⟩
  simpa [e, Fin.sum_univ_three, basis_apply P hp, lin, Rat.smul_def]
    using (e.sum_repr x).symm

theorem mul_matrix {r : K} (hr : r^3=7) (P : PowerBasis ℚ K) (hp : P.gen = r)
    (hd : P.dim = 3) (a b c : ℚ) : Algebra.leftMulMatrix (basis P hd) (lin r a b c) =
      !![a,7*c,7*b;b,a,7*c;c,b,a] := by
  have h1 : lin r a b c * r = lin r (7*c) a b := by
    unfold lin
    push_cast
    linear_combination (c:K)*hr
  have h2 : lin r a b c * r^2 = lin r (7*b) (7*c) a := by
    unfold lin
    push_cast
    linear_combination ((b:K)+(c:K)*r)*hr
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul, basis_apply P hp]
  fin_cases j
  · change (basis P hd).repr (_ * r^0) i = _
    rw [pow_zero,mul_one,coords P hp hd]
    fin_cases i <;> rfl
  · change (basis P hd).repr (_ * r^1) i = _
    rw [pow_one,h1,coords P hp hd]
    fin_cases i <;> rfl
  · change (basis P hd).repr (_ * r^2) i = _
    rw [h2,coords P hp hd]
    fin_cases i <;> rfl

theorem norm_lin {r : K} (hr : r^3=7) (P : PowerBasis ℚ K) (hp : P.gen = r)
    (hd : P.dim = 3) (a b c : ℚ) : Algebra.norm ℚ (lin r a b c) =
      a^3+7*b^3+49*c^3-21*a*b*c := by
  rw [Algebra.norm_eq_matrix_det (basis P hd),mul_matrix hr P hp hd]
  simp [Matrix.det_fin_three]
  ring

theorem trace_lin {r : K} (hr : r^3=7) (P : PowerBasis ℚ K) (hp : P.gen = r)
    (hd : P.dim = 3) (a b c : ℚ) : Algebra.trace ℚ K (lin r a b c) =
      3*a := by
  rw [Algebra.trace_eq_matrix_trace (basis P hd),mul_matrix hr P hp hd]
  simp [Matrix.trace,Fin.sum_univ_three]
  ring

noncomputable def imageX (r : K) (a b : ℚ) : K :=
  lin r (49/3) (-7*b/3) (-7*a/3)

def intercept (a b : ℚ) : ℚ := (196-49*a*b)/3

theorem project {r : K} (hr : r^3=7) {a b : ℚ}
    (h : 7*a^3+3*a^2*b^2-3*a*b+b^3-1=0) :
    E (imageX r a b) ((intercept a b : K)-4*imageX r a b) := by
  have hk : 7*(a:K)^3+3*(a:K)^2*(b:K)^2-3*(a:K)*(b:K)+(b:K)^3-1=0 := by
    have hh := congrArg (fun x : ℚ => (x : K)) h
    push_cast at hh
    simpa only [Rat.cast_pow] using hh
  unfold E imageX intercept lin
  push_cast
  linear_combination 343*((a:K)^3*r^3+7*(a:K)^3+3*(a:K)^2*(b:K)*r^2+
    3*(a:K)*(b:K)^2*r+(b:K)^3)*hr/27 + 2401*hk/27

theorem imageX_eq {r : K} (P : PowerBasis ℚ K) (hp : P.gen = r)
    (hd : P.dim = 3) {a b : ℚ} (he : imageX r a b = 7*(7-r)/3) :
    a = 0 ∧ b = 1 := by
  have h : lin r (49/3) (-7*b/3) (-7*a/3) = lin r (49/3) (-7/3) 0 := by
    change imageX r a b = _
    rw [he]
    unfold lin
    push_cast
    ring
  have h1 := congrArg (fun x => (basis P hd).repr x 1) h
  have h2 := congrArg (fun x => (basis P hd).repr x 2) h
  simp only [coords P hp hd] at h1 h2
  change -7*b/3 = -7/3 at h1
  change -7*a/3 = 0 at h2
  constructor <;> linarith

theorem projection {r : K} (hr : r^3=7) (P : PowerBasis ℚ K) (hp : P.gen = r)
    (hd : P.dim = 3) {a b : ℚ} (h : 7*a^3+3*a^2*b^2-3*a*b+b^3-1=0) :
    E (imageX r a b) ((intercept a b : K)-4*imageX r a b) ∧
      Algebra.trace ℚ K (imageX r a b) = 49 ∧
      Algebra.norm ℚ (imageX r a b) = (intercept a b)^2 ∧ imageX r a b ≠ 0 := by
  have ht : Algebra.trace ℚ K (imageX r a b) = 49 := by
    rw [imageX, trace_lin hr P hp hd]
    norm_num
  refine ⟨project hr h,ht,?_,?_⟩
  · rw [imageX, norm_lin hr P hp hd, intercept]
    linear_combination -2401*h/27
  · intro hz
    rw [hz,map_zero] at ht
    norm_num at ht

end

theorem exceptional {K : Type} [Field K] [NumberField K]
    (θ : 𝓞 K) (hθ : θ^3=7) (P : PowerBasis ℚ K) (hp : P.gen = (θ:K))
    (hd : P.dim = 3) {a b c : ℚ} (hn : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)
    (h : Quartic 3 a b c = 0) :
    KnownPoint 3 a b c ∨ ∃ x y : K, ∃ u : ℚ, E x y ∧ y+4*x=(u:K) ∧
      Algebra.trace ℚ K x=49 ∧ Algebra.norm ℚ x=u^2 ∧ x ≠ 0 ∧ x ≠ 7*(7-(θ:K))/3 := by
  change 7*a^3*c+3*a^2*b^2-3*a*b*c^2+b^3*c-c^4 = 0 at h
  by_cases hc : c = 0
  · subst c
    have hm : a^2*b^2 = 0 := by linarith
    rcases mul_eq_zero.mp hm with ha | hb
    · have ha' := eq_zero_of_pow_eq_zero ha
      subst a
      have hb : b ≠ 0 := by simpa using hn
      exact Or.inl ⟨0,1,0,(0,1),by decide +kernel,b,hb,by ring,by ring,by ring⟩
    · have hb' := eq_zero_of_pow_eq_zero hb
      subst b
      have ha : a ≠ 0 := by simpa using hn
      exact Or.inl ⟨1,0,0,(0,1),by decide +kernel,a,ha,by ring,by ring,by ring⟩
  have hr : (θ:K)^3=7 := by
    change algebraMap (𝓞 K) K θ ^ 3 = _
    rw [← map_pow,hθ,map_ofNat]
  have ha : 7*(a/c)^3+3*(a/c)^2*(b/c)^2-3*(a/c)*(b/c)+(b/c)^3-1=0 := by
    field_simp
    linear_combination h
  obtain ⟨he,ht,hu,hz⟩ := projection hr P hp hd ha
  by_cases hx : imageX (θ:K) (a/c) (b/c) = 7*(7-(θ:K))/3
  · obtain ⟨h1,h2⟩ := imageX_eq P hp hd hx
    have ha' := (div_eq_zero_iff.mp h1).resolve_right hc
    have hb := (div_eq_one_iff_eq hc).mp h2
    subst a
    subst b
    exact Or.inl ⟨0,1,1,(-64000,9),by decide +kernel,c,hc,by ring,by ring,by ring⟩
  exact Or.inr ⟨_,_,_,he,sub_add_cancel _ _,ht,hu,hz,hx⟩

end FctCubeSeven.C4

/-!
The two descent on the fourth twist of Poonen, Schaefer and Stoll.
Dirichlet gives rank one. Reduction at the linear factor modulo sixteen
certifies that two minus the cubic radical generates the free units modulo
squares. The specialization follows the power order argument of SepticEval.
-/

namespace FctCubeSeven.C4

open NumberField NumberField.InfinitePlace Polynomial

variable {K : Type} [Field K] [NumberField K]

set_option maxHeartbeats 1200000 in
noncomputable def cube_eval (θ : 𝓞 K) (hθ : θ^3 = 7) (P : PowerBasis ℚ K)
    (hP : P.gen = (θ : K)) (hd : P.dim = 3) (r : ZMod 16) (hr : r^3 = 7) :
    {f : 𝓞 K →+* ZMod 16 // f θ = r} := by
  have hint : IsIntegral ℤ P.gen := by
    rw [hP]
    exact θ.2
  let A := Algebra.adjoin ℤ ({P.gen} : Set K)
  let B : PowerBasis ℤ A := Algebra.adjoin.powerBasis' hint
  have hB : (B.gen : K) = P.gen := by
    dsimp only [B]
    rw [Algebra.adjoin.powerBasis'_gen]
  have hm : minpoly ℤ B.gen = X^3 - C 7 := by
    have hinj : Function.Injective (algebraMap A K) := Subtype.val_injective
    rw [← minpoly.algebraMap_eq hinj]
    change minpoly ℤ (B.gen : K) = X^3 - C 7
    rw [hB]
    apply Polynomial.map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
    rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint, cube_minpoly θ hθ P hP,
      Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, map_ofNat, map_ofNat, map_ofNat]
  have hroot : aeval r (minpoly ℤ B.gen) = 0 := by
    rw [hm, map_sub, map_pow, aeval_X, aeval_C, hr, map_ofNat, sub_self]
  let φ : A →ₐ[ℤ] ZMod 16 := B.lift r hroot
  have hφ : φ B.gen = r := B.lift_gen r hroot
  let M : A := 13 * (-1323)
  have hM : φ M = 1 := by
    dsimp only [M]
    rw [map_mul, map_neg, map_ofNat, map_ofNat]
    decide +kernel
  have hmem (x : 𝓞 K) : (M : K) * (x : K) ∈ A := by
    have hh := Algebra.discr_mul_isIntegral_mem_adjoin ℚ hint (show IsIntegral ℤ (x : K) from x.2)
    rw [power_discr θ hθ P hP hd, Algebra.smul_def, map_neg, map_ofNat] at hh
    have hm' : (M : K) = 13 * (-1323) := by
      change algebraMap A K M = _
      dsimp only [M]
      rw [map_mul, map_neg, map_ofNat, map_ofNat]
    rw [hm', mul_assoc]
    exact A.mul_mem (show (13 : K) ∈ A by simpa only [Nat.cast_ofNat] using A.natCast_mem 13) hh
  let s : 𝓞 K → A := fun x => ⟨(M : K) * (x : K), hmem x⟩
  have hs (x : 𝓞 K) : (s x : K) = (M : K) * (x : K) := rfl
  have hs0 : s 0 = 0 := by
    apply Subtype.ext
    rw [hs]
    simp
  have hs1 : s 1 = M := by
    apply Subtype.ext
    rw [hs]
    simp
  have hsa (x y : 𝓞 K) : s (x+y) = s x + s y := by
    apply Subtype.ext
    change (s (x+y) : K) = (s x : K) + (s y : K)
    rw [hs, hs, hs]
    change (M : K) * ((x : K) + (y : K)) = _
    rw [mul_add]
  have hsm (x y : 𝓞 K) : M * s (x*y) = s x * s y := by
    apply Subtype.ext
    change (M : K) * (s (x*y) : K) = (s x : K) * (s y : K)
    rw [hs, hs, hs]
    change (M : K) * ((M : K) * ((x : K) * (y : K))) = _
    ring
  have hst : s θ = M * B.gen := by
    apply Subtype.ext
    change (s θ : K) = (M : K) * (B.gen : K)
    rw [hs, hB, hP]
  let f : 𝓞 K →+* ZMod 16 :=
    { toFun := fun x => φ (s x)
      map_zero' := by rw [hs0, map_zero]
      map_one' := by rw [hs1,hM]
      map_add' := fun x y => by rw [hsa,map_add]
      map_mul' := fun x y => by
        have h := congrArg φ (hsm x y)
        rwa [map_mul,hM,one_mul,map_mul] at h }
  refine ⟨f, ?_⟩
  change φ (s θ) = r
  rw [hst, map_mul, hM, one_mul, hφ]


theorem cube_rank (θ : 𝓞 K) (hθ : θ^3 = 7) (pb : PowerBasis ℚ K)
    (hpb : pb.gen = (θ : K)) : NumberField.Units.rank K = 1 := by
  have hg : pb.gen ^ 3 = 7 := by
    rw [hpb]
    simpa only [map_pow, map_ofNat] using congrArg (algebraMap (𝓞 K) K) hθ
  have hreal : nrRealPlaces K ≤ 1 := by
    classical
    apply Fintype.card_le_one_iff.mpr
    intro v w
    let f := embedding_of_isReal v.2
    let g := embedding_of_isReal w.2
    have hgen : f pb.gen = g pb.gen := by
      apply (show Odd 3 from ⟨1, rfl⟩).pow_injective
      change f pb.gen ^ 3 = g pb.gen ^ 3
      rw [← map_pow, ← map_pow, hg, map_ofNat, map_ofNat]
    have hfg : f = g := by
      have he : f.toRatAlgHom = g.toRatAlgHom := pb.algHom_ext hgen
      exact congrArg AlgHom.toRingHom he
    apply Subtype.ext
    apply InfinitePlace.ext
    intro k
    rw [← norm_embedding_of_isReal v.2, ← norm_embedding_of_isReal w.2]
    change ‖f k‖ = ‖g k‖
    rw [hfg]
  have hd : Module.finrank ℚ K = 3 := by
    rw [pb.finrank, ← pb.natDegree_minpoly, cube_minpoly θ hθ pb hpb, natDegree_X_pow_sub_C]
  have hp := card_add_two_mul_card_eq_rank K
  rw [NumberField.Units.rank, card_eq_nrRealPlaces_add_nrComplexPlaces]
  omega

theorem radical_absNorm (θ : 𝓞 K) (hθ : θ^3 = 7) (P : PowerBasis ℚ K)
    (hP : P.gen = (θ : K)) (hd : P.dim = 3) :
    Ideal.absNorm (Ideal.span {θ}) = 7 := by
  have hn : Algebra.norm ℤ θ = 7 := by
    apply Int.cast_injective (α:=ℚ)
    rw [Algebra.coe_norm_int]
    simpa using shifted_norm θ hθ P hP hd 0
  rw [Ideal.absNorm_span_singleton,hn]
  rfl

theorem prime_radical (θ : 𝓞 K) (hθ : θ^3 = 7) (P : PowerBasis ℚ K)
    (hP : P.gen = (θ : K)) (hd : P.dim = 3) : Prime θ := by
  apply Ideal.prime_of_irreducible_absNorm_span
  rw [radical_absNorm θ hθ P hP hd]
  exact (Nat.irreducible_iff_nat_prime _).mpr (by decide)

private theorem fundamental (hr : NumberField.Units.rank K = 1)
    (hd : Module.finrank ℚ K = 3) :
    ∃ g : (𝓞 K)ˣ, ∀ u : (𝓞 K)ˣ, ∃ m : ℤ, u=g^m ∨ u= -(g^m) := by
  let i : Fin (NumberField.Units.rank K) := ⟨0,by omega⟩
  refine ⟨NumberField.Units.fundSystem K i, ?_⟩
  intro u
  obtain ⟨p,hp,_⟩ := NumberField.Units.exist_unique_eq_mul_prod K u
  have ho : Odd (Module.finrank ℚ K) := by rw [hd]; exact ⟨1,rfl⟩
  refine ⟨p.2 i,?_⟩
  have hprod : (∏ j, NumberField.Units.fundSystem K j ^ p.2 j) =
      NumberField.Units.fundSystem K i ^ p.2 i := by
    apply Finset.prod_eq_single_of_mem i (Finset.mem_univ i)
    intro j _ hj
    exact (hj (Fin.ext (by have := i.isLt;have := j.isLt;omega))).elim
  rw [hp,hprod]
  rcases NumberField.Units.torsion_eq_one_or_neg_one_of_odd_finrank ho p.1 with h|h
  · left;rw [h,one_mul]
  · right;rw [h,neg_one_mul]

omit [NumberField K] in
private theorem parity (g e : (𝓞 K)ˣ) (n : ℤ) (he : e=g^n ∨ e= -(g^n))
    (f : 𝓞 K →+* ZMod 16) (hf : f e = 2-7) : n % 2 = 1 := by
  by_contra hn
  have hn' : n = (n/2)*(2:ℕ) := by omega
  have hpow : g^n = (g^(n/2))^2 := by
    conv => lhs;rw [hn',zpow_mul,zpow_natCast]
  have hno : ∀ x : ZMod 16, x^2 ≠ 2-7 ∧ -(x^2) ≠ 2-7 := by decide +kernel
  rw [hpow] at he
  rcases he with rfl|rfl
  · rw [Units.val_pow_eq_pow_val,map_pow] at hf
    exact (hno _).1 hf
  · rw [Units.val_neg,Units.val_pow_eq_pow_val,map_neg,map_pow] at hf
    exact (hno _).2 hf

omit [NumberField K] in
private theorem unit_split (g e : (𝓞 K)ˣ) (n : ℤ) (he : e=g^n ∨ e= -(g^n))
    (hn : n % 2=1) (u : (𝓞 K)ˣ) (m : ℤ) (hu : u=g^m ∨ u= -(g^m)) :
    ∃ i : Fin 2, ∃ y : (𝓞 K)ˣ, u=e^i.val*y^2 ∨ u= -(e^i.val*y^2) := by
  by_cases hm : m % 2 = 0
  · refine ⟨0,g^(m/2),?_⟩
    have h : (g^(m/2))^2 = g^m := by
      rw [← zpow_natCast,← zpow_mul,show m/2*(↑(2:ℕ):ℤ)=m by omega]
    simpa only [Fin.val_zero,pow_zero,one_mul,h] using hu
  refine ⟨1,g^((m-n)/2),?_⟩
  have h : g^n*(g^((m-n)/2))^2 = g^m := by
    rw [← zpow_natCast,← zpow_mul,← zpow_add,show n+(m-n)/2*(↑(2:ℕ):ℤ)=m by omega]
  rw [show (1:Fin 2).val=1 by rfl,pow_one]
  rcases he with he|he
  · rw [he,h];exact hu
  · rw [he,neg_mul,h,neg_neg]
    exact hu.symm

theorem unit_mod_square (θ : 𝓞 K) (hθ : θ^3 = 7) (P : PowerBasis ℚ K)
    (hP : P.gen = (θ : K)) (hd : P.dim = 3) (u : (𝓞 K)ˣ) :
    ∃ i : Fin 2, ∃ y : 𝓞 K, (u : 𝓞 K)=(2-θ)^i.val*y^2 ∨
      (u : 𝓞 K)= -((2-θ)^i.val*y^2) := by
  obtain ⟨g,hg⟩ := fundamental (cube_rank θ hθ P hP) (P.finrank.trans hd)
  let e : (𝓞 K)ˣ := ⟨2-θ, θ^2+2*θ+4, by linear_combination -hθ, by linear_combination -hθ⟩
  obtain ⟨n,he⟩ := hg e
  obtain ⟨f,hf⟩ := cube_eval θ hθ P hP hd 7 (by decide)
  have hf' : f e = 2-7 := by
    change f (2-θ) = _
    rw [map_sub,map_ofNat,hf]
  obtain ⟨m,hu⟩ := hg u
  obtain ⟨i,y,hy⟩ := unit_split g e n he (parity g e n he f hf') u m hu
  refine ⟨i,y,?_⟩
  rcases hy with rfl|rfl
  · left;rw [Units.val_mul,Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val]
  · right;rw [Units.val_neg,Units.val_mul,Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val]

end FctCubeSeven.C4

/-!
A single local valuation argument handles all primes away from the
cubic radical, including every place above two. The square class
deduction uses the class group computation and explicit units.
Source: two descent on the elliptic quotients of the fourth twist of
Poonen, Schaefer and Stoll.
-/

namespace FctCubeSeven.C4

open NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped Classical nonZeroDivisors

private theorem split_square {A : Type} [DecidableEq A] [CommMonoid A]
    (l : Multiset A) (p : A)
    (h : ∀ q ∈ l, q ≠ p → Even (l.count q)) :
    ∃ i : Fin 2, ∃ d : A, l.prod = p^i.val*d^2 := by
  let r := l.count p % 2
  let t := ∑ q ∈ l.toFinset, Multiset.replicate (l.count q / 2) q
  have ht (q : A) : t.count q = l.count q / 2 := by
    by_cases hq : q ∈ l
    · simp [t,Multiset.count_sum',Multiset.count_replicate,hq]
    · simp [t,Multiset.count_sum',Multiset.count_replicate,hq]
  have he : l = Multiset.replicate r p + (t+t) := by
    apply Multiset.ext.mpr
    intro q
    rw [Multiset.count_add,Multiset.count_add,Multiset.count_replicate,ht]
    by_cases hqp : q = p
    · subst q
      rw [ite_eq_left rfl]
      unfold r
      omega
    rw [ite_eq_right (Ne.symm hqp)]
    by_cases hq : q ∈ l
    · obtain ⟨a,ha⟩ := h q hq hqp
      omega
    · rw [Multiset.count_eq_zero_of_notMem hq]
  refine ⟨⟨r,Nat.mod_lt _ (by decide)⟩,t.prod,?_⟩
  conv => lhs;rw [he,Multiset.prod_add,Multiset.prod_add,Multiset.prod_replicate]
  rw [sq]

variable {K : Type} [Field K] [NumberField K]

private theorem even_of_square (x : 𝓞 K) (hx : x≠0) (v : HeightOneSpectrum (𝓞 K))
    (h : IsSquare (v.intValuation x)) :
    Even ((normalizedFactors (Ideal.span {x} : Ideal (𝓞 K))).count v.asIdeal) := by
  have hz : Ideal.span {x} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hx
  rw [HeightOneSpectrum.count_normalizedFactors_eq_multiplicity hz v]
  obtain ⟨b,hb⟩ := h
  rw [v.intValuation_eq_exp_neg_multiplicity hx,← sq] at hb
  have hh := congrArg WithZero.log hb
  rw [WithZero.log_exp,WithZero.log_pow,two_nsmul] at hh
  exact ⟨(-WithZero.log b).toNat,by omega⟩

set_option maxHeartbeats 1200000 in
private theorem square_ideal (θ : 𝓞 K) (hθ : θ^3 = 7) (P : PowerBasis ℚ K)
    (hP : P.gen = (θ : K)) (hd : P.dim = 3) (x : 𝓞 K) (hx : x ≠ 0)
    (h : ∀ v : HeightOneSpectrum (𝓞 K), θ ∉ v.asIdeal → IsSquare (v.intValuation x)) :
    ∃ i : Fin 2, ∃ y : 𝓞 K, Associated (θ^i.val*y^2) x := by
  classical
  let T := Ideal.span {θ}
  let X := Ideal.span {x}
  have ht : T.IsMaximal := (prime_radical θ hθ P hP hd).isMaximal_span_singleton
  have hx0 : X ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hx
  have hev : ∀ J ∈ normalizedFactors X, J ≠ T → Even ((normalizedFactors X).count J) := by
    intro J hJ hne
    have ⟨hp,hl⟩ := (Ideal.mem_normalizedFactors_iff hx0).mp hJ
    have hb : J ≠ ⊥ := by intro e;rw [e] at hl;exact hx0 (bot_unique hl)
    let v : HeightOneSpectrum (𝓞 K) := ⟨J,hp,hb⟩
    have hn : θ ∉ J := fun hθ' => hne (ht.eq_of_le hp.ne_top
      ((Ideal.span_singleton_le_iff_mem J).mpr hθ')).symm
    exact even_of_square x hx v (h v hn)
  obtain ⟨i,D,hD⟩ := split_square (normalizedFactors X) T hev
  rw [Ideal.prod_normalizedFactors_eq_self hx0] at hD
  have hclass : Submodule.IsPrincipal (D^2) := by
    have ht' : θ^i.val ≠ 0 := pow_ne_zero _ (prime_radical θ hθ P hP hd).ne_zero
    have hn : Ideal.span {θ^i.val} ≠ (0:Ideal (𝓞 K)) := mt Ideal.span_singleton_eq_bot.mp ht'
    unfold T X at hD
    rw [Ideal.span_singleton_pow] at hD
    obtain ⟨w,hw⟩ := Ideal.span_singleton_dvd_span_singleton_iff_dvd.mp ⟨D^2,hD⟩
    rw [hw,← Ideal.span_singleton_mul_span_singleton] at hD
    exact ⟨w,(mul_left_cancel₀ hn hD).symm⟩
  obtain ⟨⟨y,hy⟩⟩ := principal_of_square θ hθ P hP hd D hclass
  change D = Ideal.span {y} at hy
  rw [hy] at hD
  refine ⟨i,y,Ideal.span_singleton_eq_span_singleton.mp ?_⟩
  unfold T X at hD
  rw [Ideal.span_singleton_pow,Ideal.span_singleton_pow,Ideal.span_singleton_mul_span_singleton] at hD
  exact hD.symm

theorem descent (θ : 𝓞 K) (hθ : θ^3 = 7) (P : PowerBasis ℚ K)
    (hP : P.gen = (θ : K)) (hd : P.dim = 3) (X : K) (hX : X ≠ 0)
    (h : ∀ v : HeightOneSpectrum (𝓞 K), θ ∉ v.asIdeal → IsSquare (v.valuation K X)) :
    ∃ i j : Fin 2, ∃ z : K, X=(2-(θ:K))^i.val*(θ:K)^j.val*z^2 ∨
      X= -((2-(θ:K))^i.val*(θ:K)^j.val*z^2) := by
  obtain ⟨a,b,hb,he⟩ := IsFractionRing.div_surjective (𝓞 K) X
  have hb' : algebraMap (𝓞 K) K b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr (nonZeroDivisors.ne_zero hb)
  have hmul : algebraMap (𝓞 K) K (a*b) = X*(algebraMap (𝓞 K) K b)^2 := by
    rw [map_mul,←he]
    field_simp
  have hn : a*b ≠ 0 := by
    intro h0
    rw [h0,map_zero] at hmul
    exact mul_ne_zero hX (pow_ne_zero 2 hb') hmul.symm
  have hv (v : HeightOneSpectrum (𝓞 K)) (hv : θ ∉ v.asIdeal) :
      IsSquare (v.intValuation (a*b)) := by
    rw [← v.valuation_of_algebraMap (K:=K)]
    change IsSquare (v.valuation K (algebraMap (𝓞 K) K (a*b)))
    rw [hmul,map_mul,map_pow]
    exact (h v hv).mul (IsSquare.sq _)
  obtain ⟨j,y,u,hu⟩ := square_ideal θ hθ P hP hd _ hn hv
  obtain ⟨i,z,hz⟩ := unit_mod_square θ hθ P hP hd u
  refine ⟨i,j,algebraMap (𝓞 K) K (y*z) / algebraMap (𝓞 K) K b,?_⟩
  rw [← hu] at hmul
  rcases hz with hz|hz
  · left
    rw [hz,map_mul,map_mul,map_pow,map_pow,map_mul,map_pow,map_pow,map_sub,map_ofNat] at hmul
    rw [map_mul]
    field_simp
    linear_combination -hmul
  · right
    rw [hz,map_mul,map_mul,map_pow,map_pow,map_neg,map_mul,map_pow,map_pow,map_sub,map_ofNat] at hmul
    rw [map_mul]
    field_simp
    linear_combination -hmul

omit [NumberField K] in
private theorem square_dominant (v : Valuation K (WithZero (Multiplicative ℤ))) (t y : K) (q : (WithZero (Multiplicative ℤ)))
    (ht : v (2*t) ≤ q) (h : q^2 < v (y^2-t^2)) : IsSquare (v (y^2-t^2)) := by
  rw [show y^2-t^2=(y-t)^2+(2*t)*(y-t) by ring] at h ⊢
  have hq : q < v (y-t) := by
    by_contra! he
    apply h.not_ge
    apply v.map_add_le
    · rw [map_pow,sq,sq]
      exact mul_le_mul' he he
    · rw [map_mul,sq]
      exact mul_le_mul' ht he
  have hr : v ((2*t)*(y-t)) < v ((y-t)^2) := by
    rw [map_mul,map_pow,sq]
    exact mul_lt_mul_of_pos_right (ht.trans_lt hq) (lt_of_le_of_lt (zero_le) hq)
  rw [v.map_add_eq_of_lt_left hr,map_pow]
  exact IsSquare.sq _

omit [NumberField K] in
private theorem local_case (v : Valuation K (WithZero (Multiplicative ℤ))) (X Y t A B : K)
    (q : (WithZero (Multiplicative ℤ))) (hq : 0<q) (hx : X ≠ 0) (ht : v (2*t) ≤ q)
    (ha : v A ≤ q^2) (hb : v B = q^4) (he : Y^2-t^2 = X + A + B/X) :
    IsSquare (v X) := by
  have hv : 0 < v X := pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr hx)
  rcases lt_trichotomy (v X) (q^2) with hl|hl|hl
  · have hy : q^2 < v (B/X) := by
      rw [v.map_div,hb,lt_div_iff₀ hv,show q^4=q^2*q^2 by rw [←pow_add]]
      exact mul_lt_mul_of_pos_left hl (pow_pos hq _)
    have hv' : v (Y^2-t^2) = v (B/X) := by
      rw [he,v.map_add_eq_of_lt_right ((v.map_add_le hl.le ha).trans_lt hy)]
    have h₁ := square_dominant v t Y q ht (by rw [hv'];exact hy)
    rw [hv'] at h₁
    have h₂ : IsSquare (v B) := by rw [hb,show q^4=(q^2)^2 by rw [←pow_mul]];exact IsSquare.sq _
    have hb' : B ≠ 0 := v.ne_zero_iff.mp (by rw [hb]; exact (pow_pos hq 4).ne')
    have h₃ := h₂.div h₁
    rwa [← v.map_div,div_div_cancel₀ hb'] at h₃
  · rw [hl];exact IsSquare.sq _
  · have hy : v (B/X) < q^2 := by
      rw [v.map_div,hb,div_lt_iff₀ hv,show q^4=q^2*q^2 by rw [←pow_add]]
      exact mul_lt_mul_of_pos_left hl (pow_pos hq _)
    have h₁ : v (X+A) = v X := v.map_add_eq_of_lt_left (ha.trans_lt hl)
    have hv' : v (Y^2-t^2) = v X := by
      rw [he,v.map_add_eq_of_lt_left (show v (B/X) < v (X+A) by rw [h₁]; exact hy.trans hl),h₁]
    rw [← hv']
    exact square_dominant v t Y q ht (by rw [hv'];exact hl)

private theorem seven_unit (θ : 𝓞 K) (hθ : θ^3 = 7) (v : HeightOneSpectrum (𝓞 K))
    (hn : θ ∉ v.asIdeal) : v.valuation K 7 = 1 := by
  have h : v.valuation K (algebraMap (𝓞 K) K θ) = 1 :=
    (v.valuation_eq_one_iff_notMem (K:=K)).mpr hn
  rw [← map_ofNat (algebraMap (𝓞 K) K) 7, ← hθ,map_pow,map_pow,h,one_pow]

theorem descent_E (θ : 𝓞 K) (hθ : θ^3 = 7) (P : PowerBasis ℚ K)
    (hP : P.gen = (θ : K)) (hd : P.dim = 3) (X Y : K) (hx : X ≠ 0)
    (he : Y^2+X*Y = X^3-37*X^2+343*X) :
    ∃ i j : Fin 2, ∃ z : K, X=(2-(θ:K))^i.val*(θ:K)^j.val*z^2 ∨
      X= -((2-(θ:K))^i.val*(θ:K)^j.val*z^2) := by
  apply descent θ hθ P hP hd X hx
  intro p hn
  let v := p.valuation K
  have h7 : v 7 = 1 := seven_unit θ hθ p hn
  have h2 : 0 < v 2 := pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr (by norm_num))
  have ha : v (-(2^2*37)) ≤ (v 2)^2 := by
    have h37 : v 37 ≤ 1 := by
      simpa only [map_ofNat] using p.valuation_le_one (K:=K) (37:𝓞 K)
    rw [v.map_neg,map_mul,map_pow]
    exact mul_le_of_le_one_right (zero_le) h37
  have hb : v (2^4*7^3) = (v 2)^4 := by rw [map_mul,map_pow,map_pow,h7,one_pow,mul_one]
  have hc : (2*Y/X+1)^2 - (1:K)^2 = 4*X + -(2^2*37) + (2^4*7^3)/(4*X) := by
    calc
      _ = 4*(Y^2+X*Y)/X^2 := by field_simp;ring
      _ = _ := by rw [he];field_simp;ring
  have hs := local_case v (4*X) (2*Y/X+1) 1 _ _ _ h2 (mul_ne_zero (by norm_num) hx)
    (by rw [mul_one]) ha hb hc
  have hf : IsSquare (v 4) := by
    rw [show (4:K)=2^2 by norm_num,map_pow]
    exact IsSquare.sq _
  have hu := hs.div hf
  rw [map_mul,mul_div_cancel_left₀ _ (v.ne_zero_iff.mpr (by norm_num))] at hu
  exact hu

theorem descent_dual (θ : 𝓞 K) (hθ : θ^3 = 7) (P : PowerBasis ℚ K)
    (hP : P.gen = (θ : K)) (hd : P.dim = 3) (X Y : K) (hx : X ≠ 0)
    (he : Y^2 = X^3+294*X^2-343*X) :
    ∃ i j : Fin 2, ∃ z : K, X=(2-(θ:K))^i.val*(θ:K)^j.val*z^2 ∨
      X= -((2-(θ:K))^i.val*(θ:K)^j.val*z^2) := by
  apply descent θ hθ P hP hd X hx
  intro p hn
  let v := p.valuation K
  have h7 : v 7 = 1 := seven_unit θ hθ p hn
  have ha : v 294 ≤ (1:(WithZero (Multiplicative ℤ)))^2 := by
    simpa only [map_ofNat,one_pow] using p.valuation_le_one (K:=K) (294:𝓞 K)
  have hb : v (-(7^3)) = (1:(WithZero (Multiplicative ℤ)))^4 := by rw [v.map_neg,map_pow,h7,one_pow,one_pow]
  have hc : (Y/X)^2-(0:K)^2 = X+294 + -(7^3)/X := by
    rw [div_pow,he]
    field_simp
    ring
  exact local_case v X (Y/X) 0 294 (-(7^3)) 1 zero_lt_one hx
    (by rw [mul_zero,map_zero];exact zero_le) ha hb hc

open NumberField.InfinitePlace

private theorem positive_class (θ : 𝓞 K) (hθ : θ^3 = 7) (P : PowerBasis ℚ K)
    (hP : P.gen = (θ : K)) (hd : P.dim = 3) (X Y : K) (hx : X ≠ 0)
    (he : Y^2+X*Y = X^3-37*X^2+343*X) :
    ∃ i j : Fin 2, ∃ z : K, X=(2-(θ:K))^i.val*(θ:K)^j.val*z^2 := by
  obtain ⟨i,j,z,hz⟩ := descent_E θ hθ P hP hd X Y hx he
  refine ⟨i,j,z,hz.resolve_right ?_⟩
  intro h
  have ho : Odd (Module.finrank ℚ K) := by rw [P.finrank,hd]; exact ⟨1,rfl⟩
  obtain ⟨σ⟩ := Fintype.card_pos_iff.mp (nrRealPlaces_pos_of_odd_finrank ho)
  let f := embedding_of_isReal σ.2
  have hr : f (θ:K)^3 = 7 := by
    rw [←map_pow]
    have ht : (θ:K)^3 = 7 := by
      simpa only [map_pow,map_ofNat] using congrArg (algebraMap (𝓞 K) K) hθ
    rw [ht,map_ofNat]
  have hl : 0 ≤ f (θ:K) := by
    by_contra! hn
    have hh := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (f (θ:K))) hn.le
    rw [← pow_succ,hr] at hh
    norm_num at hh
  have hu : 0 ≤ 2 - f (θ:K) := by
    apply sub_nonneg.mpr
    by_contra! hn
    have hh := pow_le_pow_left₀ (show (0:ℝ) ≤ 2 by norm_num) hn.le 3
    rw [hr] at hh
    norm_num at hh
  have hm : f X ≤ 0 := by
    rw [h,map_neg,map_mul,map_mul,map_pow,map_pow,map_pow,map_sub,map_ofNat]
    exact neg_nonpos.mpr (mul_nonneg (mul_nonneg (pow_nonneg hu _) (pow_nonneg hl _)) (sq_nonneg _))
  have hx' : f X < 0 := lt_of_le_of_ne hm ((map_ne_zero_iff f f.injective).mpr hx)
  have hg := congrArg f he
  simp only [map_pow,map_add,map_mul,map_sub,map_ofNat] at hg
  have hv : (8*f Y+4*f X)^2 = f X*((8*f X-147)^2+343) := by linear_combination 64*hg
  exact (sq_nonneg _).not_gt (hv.trans_lt (mul_neg_of_neg_of_pos hx' (by positivity)))

theorem marked_square (r : K) (hr : r^3=7) :
    7*(7-r)/3 = (2-r)*((7+7*r+4*r^2)/3)^2 := by
  linear_combination ((16*r^2+24*r-7)/9)*hr

private theorem classes (r : K) (hr : r^3=7) (i j : Fin 2) (z X : K)
    (hx : X=(2-r)^i.val*r^j.val*z^2) :
    (IsSquare X ∨ IsSquare (X*(7*(7-r)/3))) ∨
      (j.val=1 ∧ (IsSquare (X*343) ∨ IsSquare (X*(343*(7*(7-r)/3))))) := by
  let v := (7+7*r+4*r^2)/3
  have hp : 7*(7-r)/3 = (2-r)*v^2 := marked_square r hr
  have h7 : r*343=(r^5)^2 := by
    rw [← pow_mul,show 5*2=1+3*3 by decide,pow_add,pow_mul,hr]
    ring
  rw [hx,hp]
  have hi : i=0 ∨ i=1 := by omega
  have hj : j=0 ∨ j=1 := by omega
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
    simp only [Fin.val_zero,Fin.val_one,pow_one,pow_zero,one_mul,mul_one]
  · exact Or.inl (Or.inl (IsSquare.sq _))
  · refine Or.inr ⟨trivial,Or.inl ⟨r^5*z,?_⟩⟩
    linear_combination z^2*h7
  · refine Or.inl (Or.inr ⟨(2-r)*v*z,?_⟩)
    ring
  · refine Or.inr ⟨trivial,Or.inr ⟨r^5*(2-r)*v*z,?_⟩⟩
    linear_combination ((2-r)^2*v^2*z^2)*h7

theorem kummer_E (θ : 𝓞 K) (hθ : θ^3 = 7) (P : PowerBasis ℚ K)
    (hP : P.gen = (θ : K)) (hd : P.dim = 3) (X Y : K) (hx : X ≠ 0)
    (he : Y^2+X*Y = X^3-37*X^2+343*X) :
    IsSquare X ∨ IsSquare (X*343) ∨ IsSquare (X*(7*(7-(θ:K))/3)) ∨
      IsSquare (X*(343*(7*(7-(θ:K))/3))) := by
  obtain ⟨i,j,z,hz⟩ := positive_class θ hθ P hP hd X Y hx he
  have ht : (θ:K)^3=7 := by
    simpa only [map_pow,map_ofNat] using congrArg (algebraMap (𝓞 K) K) hθ
  rcases classes (θ:K) ht i j z X hz with (h|h)|⟨_,h|h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr h))

theorem kernel_E (θ : 𝓞 K) (hθ : θ^3 = 7) (P : PowerBasis ℚ K)
    (hP : P.gen = (θ : K)) (hd : P.dim = 3) (X Y : K) (hx : X ≠ 0)
    (he : Y^2+X*Y = X^3-37*X^2+343*X) (hn : IsSquare (Algebra.norm ℚ X)) :
    IsSquare X ∨ IsSquare (X*(7*(7-(θ:K))/3)) := by
  obtain ⟨i,j,z,hz⟩ := positive_class θ hθ P hP hd X Y hx he
  have ht : (θ:K)^3=7 := by
    simpa only [map_pow,map_ofNat] using congrArg (algebraMap (𝓞 K) K) hθ
  rcases classes (θ:K) ht i j z X hz with h|⟨hj,_⟩
  · exact h
  have hr : Algebra.norm ℚ (θ:K) = 7 := by simpa using shifted_norm θ hθ P hP hd 0
  have hu : Algebra.norm ℚ (2-(θ:K)) = 1 := by
    rw [show 2-(θ:K) = algebraMap ℚ K (-1)*((θ:K)-algebraMap ℚ K 2) by
      rw [map_neg,map_one,map_ofNat];ring]
    rw [map_mul,Algebra.norm_algebraMap,P.finrank,hd,shifted_norm θ hθ P hP hd]
    norm_num
  have hz' : z ≠ 0 := by
    intro h0
    rw [h0,zero_pow (by decide : 2 ≠ 0),mul_zero] at hz
    exact hx hz
  have hq : Algebra.norm ℚ z ≠ 0 := Algebra.norm_ne_zero_iff.mpr hz'
  rw [hz,map_mul,map_mul,map_pow,map_pow,map_pow,hu,hr,hj,one_pow,one_mul,pow_one] at hn
  have hs := hn.div (IsSquare.sq (Algebra.norm ℚ z))
  rw [mul_div_cancel_right₀ _ (pow_ne_zero 2 hq)] at hs
  exact ((show ¬ IsSquare (7:ℚ) by norm_num) hs).elim

theorem not_square_343 (P : PowerBasis ℚ K) (hd : P.dim = 3) :
    ¬ IsSquare (343:K) := by
  rintro ⟨z,hz⟩
  have hn : Algebra.norm ℚ (343:K) = 343^3 := by
    simpa [P.finrank,hd] using (Algebra.norm_natCast (R:=ℚ) (S:=K) 343)
  rw [hz,map_mul] at hn
  exact (show ¬ IsSquare ((343:ℚ)^3) by norm_num) ⟨_,hn.symm⟩

end FctCubeSeven.C4

/-!
Separation by repeated doubling on the elliptic quotient of C4 in
Poonen, Schaefer and Stoll. At the linear place above two the reduced
affine curve has just one point. Every nonzero double has a strictly
larger pole depth, proving separation without a finite generation
hypothesis or height lower bound.
-/

namespace FctCubeSeven.C4

open IsDedekindDomain NumberField WeierstrassCurve WeierstrassCurve.Affine

variable {K : Type} [Field K]

private structure LinearTwo (v : Valuation K (WithZero (Multiplicative ℤ))) : Prop where
  two : v 2 < 1
  small : ∀ x : K, v x ≤ 1 → v x < 1 ∨ v (x-1) < 1

private theorem place [NumberField K] (f : 𝓞 K →+* ZMod 2) :
    ∃ v : Valuation K (WithZero (Multiplicative ℤ)), LinearTwo v := by
  let J := RingHom.ker f
  have h2 : (2 : 𝓞 K) ∈ J := by
    apply RingHom.mem_ker.mpr
    rw [map_ofNat]
    decide
  have hJ : J ≠ ⊥ := by
    intro he
    rw [he,Ideal.mem_bot] at h2
    norm_num at h2
  let p : HeightOneSpectrum (𝓞 K) := ⟨J,RingHom.ker_isPrime f,hJ⟩
  let v := p.valuation K
  have hv (a : 𝓞 K) : v (algebraMap (𝓞 K) K a) < 1 ↔ f a = 0 :=
    (p.valuation_lt_one_iff_mem (K:=K) a).trans RingHom.mem_ker
  refine ⟨v,?_,?_⟩
  · rw [← map_ofNat (algebraMap (𝓞 K) K) 2,hv,map_ofNat]
    decide
  intro x hx
  obtain ⟨a,ha⟩ := p.exists_valuation_sub_lt_of_integer hx 1
  change v (algebraMap (𝓞 K) K a - x) < 1 at ha
  rcases (show ∀ r : ZMod 2, r = 0 ∨ r = 1 by decide) (f a) with h|h
  · left
    have hu := v.map_sub_lt ((hv a).mpr h) ha
    rwa [sub_sub_cancel] at hu
  · right
    have ht : v (algebraMap (𝓞 K) K (a-1)) < 1 := by rw [hv,map_sub,map_one,h,sub_self]
    rw [map_sub,map_one] at ht
    have hu := v.map_sub_lt ht ha
    rwa [sub_sub_sub_cancel_left] at hu

private theorem small_nat (v : Valuation K (WithZero (Multiplicative ℤ))) (n : ℕ) : v n ≤ 1 := by
  induction n with
  | zero => rw [Nat.cast_zero,map_zero];exact zero_le
  | succ n ih => rw [Nat.cast_succ]; exact v.map_add_le ih (map_one v).le

private theorem times_small (v : Valuation K (WithZero (Multiplicative ℤ))) {x y : K} (hx : v x < 1) (hy : v y ≤ 1) :
    v (x*y) < 1 := by
  rw [map_mul]
  exact (mul_le_of_le_one_right zero_le hy).trans_lt hx

private theorem odd_norm {v : Valuation K (WithZero (Multiplicative ℤ))} (hv : LinearTwo v) : v 343 = 1 := by
  have hn : v 171 ≤ 1 := small_nat v 171
  rw [show (343:K)=1+2*171 by norm_num]
  exact v.map_one_add_of_lt (times_small v hv.two hn)

private theorem integral_point {v : Valuation K (WithZero (Multiplicative ℤ))} (hv : LinearTwo v) (x y : K)
    (he : y^2+x*y = x^3-37*x^2+343*x) (hx : v x ≤ 1) :
    v x < 1 ∧ v y ≤ 1 := by
  have hy : v y ≤ 1 := by
    by_contra! hy
    have h37 : v 37 ≤ 1 := small_nat v 37
    have hu : v (x^3-37*x^2+343*x) ≤ 1 := by
      apply v.map_add_le
      · apply v.map_sub_le
        · rw [map_pow]
          exact pow_le_one₀ zero_le hx
        · rw [map_mul,map_pow]
          simpa only [one_mul] using mul_le_mul' h37 (pow_le_one₀ zero_le hx (n := 2))
      · rw [map_mul,odd_norm hv,one_mul]
        exact hx
    have hh : v (x*y) < v (y^2) := by
      rw [map_mul,map_pow,sq]
      exact mul_lt_mul_of_pos_right (hx.trans_lt hy) (zero_lt_one.trans hy)
    rw [← he,v.map_add_eq_of_lt_left hh,map_pow] at hu
    exact hu.not_gt (one_lt_pow₀ hy (by decide))
  refine ⟨?_,hy⟩
  by_contra! hx'
  have hu := le_antisymm hx hx'
  have hs : v (x-1)<1 := (hv.small x hx).resolve_left hx'.not_gt
  have h36 : v (2*18) < 1 := times_small v hv.two (small_nat v 18)
  have hr : v (x^3-37*x^2+343*x) = 1 := by
    rw [show x^3-37*x^2+343*x=x*(((x-1)-2*18)*x+343) by ring,map_mul,hu,one_mul]
    have hh := times_small v (v.map_sub_lt hs h36) hx
    rw [v.map_add_eq_of_lt_right (hh.trans_eq (odd_norm hv).symm),odd_norm hv]
  have hl : v (y^2+x*y) < 1 := by
    rw [show y^2+x*y=y*(y+x) by ring]
    rcases hv.small y hy with hy'|hy'
    · exact times_small v hy' (v.map_add_le hy hx)
    · rw [mul_comm,show y+x=(y-1)+(x-1)+2 by ring]
      exact times_small v (v.map_add_lt (v.map_add_lt hy' hs) hv.two) hy
  rw [he,hr] at hl
  exact lt_irrefl _ hl

private theorem pole {v : Valuation K (WithZero (Multiplicative ℤ))} (hv : LinearTwo v) (x y : K)
    (he : y^2+x*y = x^3-37*x^2+343*x) (hd : 2*y+x ≠ 0) :
    max 1 (v x) < v ((x^2-343)^2/(2*y+x)^2) := by
  have hD : 0 < v ((2*y+x)^2) := pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr (pow_ne_zero _ hd))
  rw [v.map_div,lt_div_iff₀ hD,map_pow v (x^2-343)]
  rcases le_or_gt (v x) 1 with hx|hx
  · obtain ⟨hx',hy⟩ := integral_point hv x y he hx
    have hd' := v.map_add_lt (times_small v hv.two hy) hx'
    have hu : v (x^2) < v 343 := by
      rw [odd_norm hv,sq]
      exact times_small v hx' hx
    rw [max_eq_left hx,one_mul,v.map_sub_eq_of_lt_right hu,odd_norm hv,one_pow,sq]
    exact times_small v hd' hd'.le
  have h₁ : v 343 < v (x^2) := by rw [odd_norm hv,map_pow]; exact one_lt_pow₀ hx (by decide)
  have hn : v (x^2-343) = (v x)^2 := by
    rw [v.map_sub_eq_of_lt_left h₁,map_pow]
  have h₂ : v ((2*y+x)^2) < (v x)^3 := by
    rw [show (2*y+x)^2=4*x^3-147*x^2+1372*x by linear_combination 4*he]
    apply v.map_add_lt
    · apply v.map_sub_lt
      · have h₄ : v 4 < 1 := by
          rw [show (4:K)=2*2 by norm_num]
          exact times_small v hv.two hv.two.le
        rw [map_mul,map_pow]
        exact mul_lt_of_lt_one_left (pow_pos (zero_lt_one.trans hx) _) h₄
      · have h₀ : v 147 ≤ 1 := small_nat v 147
        rw [map_mul,map_pow]
        exact (mul_le_of_le_one_left zero_le h₀).trans_lt (pow_lt_pow_right₀ hx (by decide))
    · have h₀ : v 1372 ≤ 1 := small_nat v 1372
      rw [map_mul]
      apply (mul_le_of_le_one_left zero_le h₀).trans_lt
      exact lt_of_eq_of_lt (pow_one _).symm (pow_lt_pow_right₀ hx (by decide))
  rw [max_eq_right hx.le,hn,show ((v x)^2)^2 = v x*(v x)^3 by
    rw [← pow_mul,← pow_succ']]
  exact mul_lt_mul_of_pos_left h₂ (zero_lt_one.trans hx)

section
variable [CharZero K] [DecidableEq K]

private abbrev W (K : Type) [Field K] := Kummer.curve (1/2:K) (-147/4) 343

private def xcoord : (W K).Point → K
  | .zero => 0
  | .some x _ _ => x

private theorem pole_step {v : Valuation K (WithZero (Multiplicative ℤ))} (hv : LinearTwo v) (Q : (W K).Point)
    (hn : (2:ℕ) • Q ≠ 0) :
    max 1 (v (xcoord Q)) < max 1 (v (xcoord ((2:ℕ) • Q))) := by
  cases Q with
  | zero => exact (hn (by rw [← Point.zero_def,smul_zero])).elim
  | some x y p =>
    rw [two_smul] at hn ⊢
    have ht : y ≠ (W K).negY x y := by
      intro he
      exact hn (Point.add_self_of_Y_eq he)
    have hd : 2*y+x ≠ 0 := by
      intro h
      apply ht
      dsimp only [W,Kummer.curve,negY]
      linear_combination h
    have he : y^2+x*y=x^3-37*x^2+343*x := by
      have hh := Kummer.equation.mp p.1
      linear_combination hh
    have hX : (W K).addX x x ((W K).slope x x y y) = (x^2-343)^2/(2*y+x)^2 := by
      rw [addX_self_of_Y_ne p.1 ht]
      dsimp only [W,Kummer.curve,b₂,b₄,b₆,b₈]
      congr 1
      · ring
      · linear_combination -4*he
    rw [Point.add_self_of_Y_ne ht]
    dsimp only [xcoord]
    rw [hX]
    exact (pole hv x y he hd).trans_le (le_max_right _ _)

private theorem binary_separation {v : Valuation K (WithZero (Multiplicative ℤ))} (hv : LinearTwo v) :
    Binary.Separated ((W K).Point) := by
  let h (Q : (W K).Point) : ℤ := WithZero.log (max 1 (v (xcoord Q)))
  have hpos (Q : (W K).Point) : max 1 (v (xcoord Q)) ≠ 0 :=
    ne_of_gt (zero_lt_one.trans_le (le_max_left _ _))
  have hb (i : ℕ) (Q : (W K).Point) (hn : (2^i:ℕ) • Q ≠ 0) :
      (i:ℤ) ≤ h ((2^i:ℕ) • Q) := by
    induction i with
    | zero =>
      rw [pow_zero,one_smul, Nat.cast_zero]
      exact (show WithZero.log (1:(WithZero (Multiplicative ℤ))) ≤ h Q from
        (WithZero.log_le_log one_ne_zero (hpos Q)).mpr (le_max_left _ _))
    | succ i ih =>
      rw [pow_succ',mul_smul] at hn ⊢
      have hne : (2^i:ℕ) • Q ≠ 0 := fun he => hn (by rw [he,smul_zero])
      have ht : h ((2^i:ℕ) • Q) < h ((2:ℕ) • ((2^i:ℕ) • Q)) :=
        (WithZero.log_lt_log (hpos _) (hpos _)).mpr (pole_step hv _ hn)
      have hi := ih hne
      omega
  intro Q hQ
  by_contra hn
  obtain ⟨R,hr⟩ := hQ ((h Q).toNat+1)
  have hn' := hb ((h Q).toNat+1) R (by rw [←hr];exact hn)
  rw [← hr] at hn'
  omega

end

theorem separated [NumberField K] [DecidableEq K] (θ : 𝓞 K) (hθ : θ^3=7) (P : PowerBasis ℚ K)
    (hp : P.gen=(θ:K)) (hd : P.dim=3) :
    Binary.Separated ((Kummer.curve (1/2:K) (-147/4) 343).Point) := by
  let f := (cube_eval θ hθ P hp hd 7 (by decide)).1
  obtain ⟨v,hv⟩ := place ((ZMod.castHom (show 2∣16 by decide) (ZMod 2)).comp f)
  exact binary_separation hv

end FctCubeSeven.C4

/-!
The semilocal order at two of the pure cubic field of discriminant
minus 1323. Three independent integer coefficients and an odd
denominator describe the integral chart. The change of coordinates
for the two factors of two will be used to choose a primitive pair.
Source: elementary arithmetic of the cubic elliptic quotient of the
fourth quartic in Poonen, Schaefer and Stoll, Table 2.
-/
namespace FctCubeSeven.C4.Dyadic

structure Raw (A : Type) where
  a : A
  b : A
  c : A

namespace Raw
variable {R : Type} [CommRing R]

def scalar (k : R) (u : Raw R) : Raw R := ⟨k*u.a,k*u.b,k*u.c⟩
def sub (u v : Raw R) : Raw R := ⟨u.a-v.a,u.b-v.b,u.c-v.c⟩
def mul (u v : Raw R) : Raw R :=
  ⟨u.a*v.a+7*(u.b*v.c+u.c*v.b),u.a*v.b+u.b*v.a+7*u.c*v.c,u.a*v.c+u.b*v.b+u.c*v.a⟩
def sharp (u : Raw R) : Raw R := ⟨u.a^2-7*u.b*u.c,7*u.c^2-u.a*u.b,u.b^2-u.a*u.c⟩
def size (u : Raw R) := u.a^3+7*u.b^3+49*u.c^3-21*u.a*u.b*u.c
def image (u : Raw ℤ) : Raw (ZMod 2) := ⟨u.a,u.b,u.c⟩

variable {K : Type} [Field K] [CharZero K] {r : K}

def atRoot (r : K) (u : Raw ℤ) : K := u.a + (u.b:K)*r + (u.c:K)*r^2

omit [CharZero K] in
theorem atRoot_scalar (k : ℤ) (u : Raw ℤ) :
    atRoot r (scalar k u) = k*atRoot r u := by
  unfold atRoot scalar
  push_cast
  ring

omit [CharZero K] in
theorem atRoot_sub (u v : Raw ℤ) :
    atRoot r (sub u v) = atRoot r u - atRoot r v := by
  unfold atRoot sub
  push_cast
  ring

omit [CharZero K] in
theorem atRoot_mul (hr : r^3=7) (u v : Raw ℤ) :
    atRoot r (mul u v) = atRoot r u * atRoot r v := by
  unfold atRoot mul
  push_cast
  linear_combination -((u.b:K)*v.c + u.c*v.b + u.c*v.c*r)*hr

omit [CharZero K] in
theorem atRoot_sharp (hr : r^3=7) (u : Raw ℤ) :
    atRoot r u * atRoot r (sharp u) = size u := by
  rw [←atRoot_mul hr]
  unfold atRoot mul sharp size
  push_cast
  ring

theorem size_norm (hr : r^3=7) (P : PowerBasis ℚ K) (hp : P.gen=r)
    (hd : P.dim=3) (u : Raw ℤ) :
    Algebra.norm ℚ (atRoot r u) = ((size u:ℤ):ℚ) := by
  have he : atRoot r u = lin r u.a u.b u.c := by simp [atRoot,lin]
  rw [he,norm_lin hr P hp hd]
  simp [size]

theorem trace_value (hr : r^3=7) (P : PowerBasis ℚ K) (hp : P.gen=r)
    (hd : P.dim=3) (u : Raw ℤ) :
    Algebra.trace ℚ K (atRoot r u) = 3*(u.a:ℚ) := by
  have he : atRoot r u = lin r u.a u.b u.c := by simp [atRoot,lin]
  rw [he,trace_lin hr P hp hd]

end Raw
open Raw
variable {K : Type} [Field K] [CharZero K] {r : K}

def Integral (r x : K) : Prop :=
  ∃ u : Raw ℤ, ∃ d : ℤ, Odd d ∧ (d:K)*x = atRoot r u

omit [CharZero K] in
theorem integral_sub {x y : K} (h : Integral r x) (g : Integral r y) : Integral r (x-y) := by
  obtain ⟨u,d,hd,hu⟩ := h
  obtain ⟨v,e,he,hv⟩ := g
  refine ⟨sub (scalar e u) (scalar d v),d*e,hd.mul he,?_⟩
  rw [atRoot_sub,atRoot_scalar,atRoot_scalar,←hu,←hv,Int.cast_mul]
  ring

omit [CharZero K] in
theorem integral_mul (hr : r^3=7) {x y : K}
    (h : Integral r x) (g : Integral r y) : Integral r (x*y) := by
  obtain ⟨u,d,hd,hu⟩ := h
  obtain ⟨v,e,he,hv⟩ := g
  refine ⟨mul u v,d*e,hd.mul he,?_⟩
  rw [atRoot_mul hr,←hu,←hv,Int.cast_mul]
  ring

omit [CharZero K] in
theorem integral_word (r : K) (u : Raw ℤ) : Integral r (atRoot r u) :=
  ⟨u,1,by decide,by simp⟩

omit [CharZero K] in
theorem integral_int (r : K) (n : ℤ) : Integral r n :=
  ⟨⟨n,0,0⟩,1,by decide,by simp [atRoot]⟩

omit [CharZero K] in
def order (hr : r^3=7) : Subring K := by
  refine ⟨⟨⟨⟨{x | Integral r x},fun h g => integral_mul hr h g⟩,?_⟩,?_,?_⟩,?_⟩
  · simpa using integral_int r 1
  · intro x y h g
    simpa using integral_sub (show Integral r x from h)
      (integral_sub (integral_int r 0) (show Integral r y from g))
  · simpa using integral_int r 0
  · intro x h
    simpa using integral_sub (integral_int r 0) (show Integral r x from h)

theorem odd_inv (hr : r^3=7) {d : ℤ} (hd : Odd d) : (d:K)⁻¹ ∈ order hr :=
  ⟨⟨1,0,0⟩,d,hd,by rw [mul_inv_cancel₀ (Int.cast_ne_zero.mpr (show d≠0 by obtain ⟨k,h⟩:=hd;omega))]; simp [atRoot]⟩

theorem trace_odd (hr : r^3=7) (P : PowerBasis ℚ K) (hp : P.gen=r)
    (hd : P.dim=3) {x : K} (hx : x ∈ order hr) :
    ∃ d a : ℤ, Odd d ∧ (d:ℚ)*Algebra.trace ℚ K x = a := by
  obtain ⟨u,d,h,e⟩ := hx
  refine ⟨d,3*u.a,h,?_⟩
  have hs := congrArg (Algebra.trace ℚ K) e
  rw [trace_value hr P hp hd,←zsmul_eq_mul,map_zsmul,zsmul_eq_mul] at hs
  simpa using hs

theorem has_pair (P : PowerBasis ℚ K) (hp : P.gen=r) (hd : P.dim=3) (x : K) :
    ∃ u v : Raw ℤ, atRoot r v ≠ 0 ∧ x*atRoot r v=atRoot r u := by
  obtain ⟨a,b,c,rfl⟩ := expand P hp hd x
  let d : ℤ := a.den*b.den*c.den
  let u : Raw ℤ := ⟨a.num*b.den*c.den,b.num*a.den*c.den,c.num*a.den*b.den⟩
  refine ⟨u,⟨d,0,0⟩,?_,?_⟩
  · simp only [atRoot,d,Int.cast_mul,Int.cast_natCast,Int.cast_zero,zero_mul,add_zero]
    exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr a.den_ne_zero)
      (Nat.cast_ne_zero.mpr b.den_ne_zero)) (Nat.cast_ne_zero.mpr c.den_ne_zero)
  · have h (q : ℚ) : (q:K)*(q.den:K) = (q.num:K) := by
      exact_mod_cast q.mul_den_eq_num
    dsimp only [atRoot,lin,u,d]
    push_cast
    rw [←h a,←h b,←h c]
    ring
end FctCubeSeven.C4.Dyadic

namespace FctCubeSeven.C4.Dyadic
open Raw
variable {K : Type} [Field K] [CharZero K] {r : K}

omit [CharZero K] in
theorem integral_root (hr : r^3=7) : r ∈ order hr := by
  have h : Integral r (atRoot r ⟨0,1,0⟩) := integral_word r _
  change Integral r r
  simpa [atRoot] using h

theorem inv_unit (hr : r^3=7) {x:K} (h:x∈order hr) : (1+2*x)⁻¹∈order hr := by
  obtain ⟨u,d,hd,he⟩ := h
  let t : Raw ℤ := ⟨d+2*u.a,2*u.b,2*u.c⟩
  have ho : Odd (size t) := by
    dsimp only [size,t]
    have h : Even (2:ℤ) := ⟨1,by decide⟩
    exact (((hd.add_even (h.mul_right _)).pow.add_even
      (((h.mul_right _).pow_of_ne_zero (by decide)).mul_left 7)).add_even
      (((h.mul_right _).pow_of_ne_zero (by decide)).mul_left 49)).sub_even
      ((h.mul_right _).mul_left _)
  have hd' : (d:K)≠0 := Int.cast_ne_zero.mpr (by obtain ⟨k,hk⟩:=hd;omega)
  have ht : (d:K)*(1+2*x)=atRoot r t := by
    dsimp only [atRoot,t] at he ⊢
    push_cast
    linear_combination 2*he
  have h0 : (size t : ℤ) ≠ 0 := by obtain ⟨k,hk⟩:=ho;omega
  have hf := atRoot_sharp hr t
  have ha : 1+2*x≠0 := fun hz => by
    rw [←ht,hz,mul_zero,zero_mul] at hf
    exact h0 (Int.cast_eq_zero.mp hf.symm)
  refine ⟨scalar d (sharp t),size t,ho,?_⟩
  rw [atRoot_scalar,←hf,←ht]
  field_simp

omit [CharZero K] in
theorem fourth (hr : r^3=7) {x : K} (h:x∈order hr) :
    ∃ t:K, t∈order hr ∧ x^4=x+2*t := by
  let S := order hr
  let ok := fun x : K => x ∈ S ∧ ∃ t:K, t∈S ∧ x^4=x+2*t
  have plus (a b : K) (ha : ok a) (hb : ok b) : ok (a+b) := by
    obtain ⟨ha,t,ht,he⟩ := ha
    obtain ⟨hb,u,hu,hf⟩ := hb
    refine ⟨S.add_mem ha hb, t+u+(2*a^3*b+3*a^2*b^2+2*a*b^3),
      S.add_mem (S.add_mem ht hu) (S.add_mem (S.add_mem
        (S.mul_mem (S.mul_mem (ofNat_mem S 2) (S.pow_mem ha 3)) hb)
        (S.mul_mem (S.mul_mem (ofNat_mem S 3) (S.pow_mem ha 2)) (S.pow_mem hb 2)))
        (S.mul_mem (S.mul_mem (ofNat_mem S 2) ha) (S.pow_mem hb 3))),?_⟩
    linear_combination he+hf
  have times (a b : K) (ha : ok a) (hb : ok b) : ok (a*b) := by
    obtain ⟨ha,t,ht,he⟩ := ha
    obtain ⟨hb,u,hu,hf⟩ := hb
    refine ⟨S.mul_mem ha hb,t*b^4+a*u,S.add_mem (S.mul_mem ht (S.pow_mem hb 4))
      (S.mul_mem ha hu),?_⟩
    linear_combination b^4*he+a*hf
  have num (n : ℤ) : ok (n:K) := by
    have he : Even (n^4-n) := by
      by_cases hn : Even n
      · exact (hn.pow_of_ne_zero (by decide)).sub hn
      · have ho : Odd n := by rw [Int.odd_iff]; rw [Int.even_iff] at hn; omega
        exact ho.pow.sub_odd ho
    obtain ⟨k,hk⟩ := he
    refine ⟨intCast_mem S n,k,intCast_mem S k,?_⟩
    simpa only [Int.cast_pow,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using congrArg (Int.cast (R:=K)) (show n^4=n+2*k by omega)
  have hroot : ok r := ⟨integral_root hr,3*r,S.mul_mem (ofNat_mem S 3)
    (integral_root hr),by linear_combination r*hr⟩
  obtain ⟨u,d,hd,hx⟩ := h
  have hh : ok ((d:K)*x) := by
    rw [hx]
    simp only [atRoot,pow_two]
    exact plus _ _ (plus _ _ (num _) (times _ _ (num _) hroot))
      (times _ _ (num _) (times _ _ hroot hroot))
  obtain ⟨k,hk⟩ := hd
  have hxx : x ∈ S := show Integral r x from ⟨u,d,⟨k,hk⟩,hx⟩
  obtain ⟨_,t,ht,he⟩ := hh
  have hdk : (d:K) = 2*k+1 := by
    simpa only [Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_one] using congrArg (Int.cast (R:=K)) hk
  let y := (k:K)*x
  have hy : y ∈ S := S.mul_mem (intCast_mem S _) hxx
  let w := (x+2*y)^3+(x+2*y)^2*x+(x+2*y)*x^2+x^3
  have hs := S.add_mem hxx (S.mul_mem (ofNat_mem S 2) hy)
  have hw : w∈S := S.add_mem (S.add_mem (S.add_mem (S.pow_mem hs 3)
    (S.mul_mem (S.pow_mem hs 2) hxx)) (S.mul_mem hs (S.pow_mem hxx 2))) (S.pow_mem hxx 3)
  refine ⟨t+y-y*w,S.sub_mem (S.add_mem ht hy) (S.mul_mem hy hw),?_⟩
  rw [hdk] at he
  dsimp [w,y]
  linear_combination he

omit [CharZero K] in
theorem half_root (hr:r^3=7) {x y:K} (hx:x∈order hr) (hy:y∈order hr)
    (he:x^2=2*y) : ∃ z:K, z∈order hr ∧ x=2*z := by
  obtain ⟨t,ht,ht'⟩ := fourth hr hx
  refine ⟨y*x^2-t,(order hr).sub_mem ((order hr).mul_mem hy ((order hr).pow_mem hx 2)) ht,?_⟩
  linear_combination -ht'+x^2*he

theorem clear_pow (hr:r^3=7) (P:PowerBasis ℚ K) (hp:P.gen=r)
    (hd:P.dim=3) (x:K) : ∃ k:ℕ, 2^k*x∈order hr := by
  obtain ⟨a,b,c,rfl⟩ := expand P hp hd x
  let n := a.den*b.den*c.den
  have hn : n≠0 := mul_ne_zero (mul_ne_zero a.den_ne_zero b.den_ne_zero) c.den_ne_zero
  have hnum : (n:K)*lin r a b c∈order hr := by
    let u : Raw ℤ := ⟨a.num*b.den*c.den,b.num*a.den*c.den,c.num*a.den*b.den⟩
    have hi (q : ℚ) : (q:K)*(q.den:K)=(q.num:K) := by exact_mod_cast q.mul_den_eq_num
    have he : (n:K)*lin r a b c=atRoot r u := by
      dsimp [n,u,atRoot,lin]
      push_cast
      rw [←hi a,←hi b,←hi c]
      ring
    rw [he]
    exact integral_word _ _
  obtain ⟨k,m,hm,he⟩ := Nat.exists_eq_two_pow_mul_odd hn
  rw [he,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm _ (m:K),mul_assoc] at hnum
  have hi : Odd (m:ℤ) := by exact_mod_cast hm
  have hj := odd_inv hr hi
  rw [Int.cast_natCast] at hj
  have hm0 : (m:K)≠0 := Nat.cast_ne_zero.mpr (right_ne_zero_of_mul (he ▸ hn))
  exact ⟨k,by simpa only [inv_mul_cancel_left₀ hm0] using (order hr).mul_mem hj hnum⟩

theorem monic (hr:r^3=7) (P:PowerBasis ℚ K) (hp:P.gen=r) (hd:P.dim=3)
    {x a b:K} (ha:a∈order hr) (hb:b∈order hr) (he:x^2+a*x=b) : x∈order hr := by
  obtain ⟨k,hk⟩ := clear_pow hr P hp hd x
  let S := order hr
  induction k with
  | zero => simpa using hk
  | succ k ih =>
    have h2 : (2:K)∈S := ofNat_mem S 2
    have ht : (2:K)^k∈S := S.pow_mem h2 k
    have hu := S.sub_mem (S.mul_mem (S.mul_mem (S.pow_mem ht 2) h2) hb)
      (S.mul_mem (S.mul_mem ht ha) hk)
    obtain ⟨z,hz,hx⟩ := half_root hr hk hu (by
      rw [pow_succ]
      linear_combination 4*((2:K)^k)^2*he)
    apply ih
    rw [pow_succ',mul_assoc] at hx
    rwa [mul_left_cancel₀ (by norm_num : (2:K)≠0) hx]

end FctCubeSeven.C4.Dyadic

/-!
The marked point and the two local coordinate systems used for the
elliptic quotient of the fourth quartic of Poonen, Schaefer and Stoll.
-/

namespace FctCubeSeven.C4

open NumberField WeierstrassCurve WeierstrassCurve.Affine

abbrev cubicW (K : Type) [Field K] := Kummer.curve (1/2:K) (-147/4) 343

section

variable {K : Type} [Field K] [CharZero K]

theorem b_ne : (343:K) ≠ 0 := by norm_num

theorem d_ne : (-147/4:K)^2-4*343 ≠ 0 := by norm_num

theorem smooth {x y : K} (he : E x y) : (cubicW K).Nonsingular x y := by
  have hΔ : (cubicW K).Δ ≠ 0 := by
    norm_num [cubicW,Kummer.curve,Δ,b₂,b₄,b₆,b₈]
  apply (equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp
  apply Kummer.equation.mpr
  unfold E at he
  linear_combination he

theorem mark_x_ne (r : K) (hr : r^3=7) : 7*(7-r)/3 ≠ 0 := by
  intro hx
  have h : r=7 := by linear_combination -(3/7)*hx
  rw [h] at hr
  norm_num at hr

theorem mark_eq (r : K) (hr : r^3=7) : E (7*(7-r)/3) (28*r/3) := by
  unfold E
  linear_combination 343*hr/27

def mark (r : K) (hr : r^3=7) : (cubicW K).Point :=
  .some _ _ (smooth (mark_eq r hr))

end

variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
theorem radical_cube (θ : 𝓞 K) (hθ : θ^3=7) : (θ:K)^3=7 := by
  change algebraMap (𝓞 K) K θ ^ 3 = _
  rw [← map_pow,hθ,map_ofNat]

def trace49 (Q : (cubicW K).Point) : Prop :=
  match Q with
  | .zero => False
  | .some x _ _ => Algebra.trace ℚ K x = 49

variable [DecidableEq K]

def Isolation (r : K) (hr : r^3=7) : Prop :=
  ∀ Q, trace49 Q → Binary.Avoid (mark r hr) 0 Q 1 ∧
    Binary.Avoid (mark r hr) (mark r hr) Q 3 ∧ Binary.AvoidThree (mark r hr) Q

end FctCubeSeven.C4

namespace FctCubeSeven.C4.Dyadic

variable {K : Type} [Field K] [CharZero K] {r : K}

def Near (hr : r^3=7) (m : ℕ) (Q : (cubicW K).Point) : Prop :=
  Q=0 ∨ ∃ x y : K, ∃ p : (cubicW K).Nonsingular x y, Q=.some x y p ∧ x ≠ 0 ∧
    ∃ d u : K, d ∈ order hr ∧ u ∈ order hr ∧ 1/x=(2^m)^2*d ∧ y/x^2=2^m*u

variable [DecidableEq K]

def AllNear (hr : r^3=7) : Prop :=
  ∀ (j : ℕ) (S : (cubicW K).Point), Near hr (j+1) ((2^(j+3):ℕ) • S)

def MarkNear (hr : r^3=7) : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ x y : K, ∃ p : (cubicW K).Nonsingular x y,
    (2^n:ℕ) • mark r hr = .some x y p ∧ x ≠ 0 ∧
    ∃ d u : K, d ∈ order hr ∧ u ∈ order hr ∧
      1/x=(2^(n+1))^2*d ∧ y/x^2=2^(n+1)*(r+r^2+2*u)

def MarkFar (hr : r^3=7) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ x y : K, ∃ p : (cubicW K).Nonsingular x y,
    (2^n:ℕ) • mark r hr = .some x y p ∧
    ∃ w : K, w ∈ order hr ∧ (2^(n+2))^2*x=1+r+r^2+2*w

end FctCubeSeven.C4.Dyadic

/-!
Two descent for the elliptic quotient of the fourth quartic of
Poonen, Schaefer and Stoll. The arithmetic classes give a binary
expansion around the marked point. The trace condition leaves three
explicit families for the local isolation calculation.
-/

namespace FctCubeSeven.C4

open NumberField WeierstrassCurve WeierstrassCurve.Affine

variable {K : Type} [Field K] [NumberField K]

theorem dual (θ : 𝓞 K) (hθ : θ^3=7) (P : PowerBasis ℚ K)
    (hp : P.gen=(θ:K)) (hd : P.dim=3) :
    Kummer.Dual (-147/4:K) 343 := by
  intro x y hx he
  have hx' : 4*x ≠ 0 := mul_ne_zero (by norm_num) hx
  have he' : (8*y)^2=(4*x)^3+294*(4*x)^2-343*(4*x) := by
    linear_combination 64*he
  obtain ⟨f,hf⟩ := cube_eval θ hθ P hp hd 7 (by decide)
  obtain ⟨z,hz|hz⟩ := dual_local θ hθ f hf (radical_absNorm θ hθ P hp hd)
    hx' he' (descent_dual θ hθ P hp hd _ _ hx' he')
  · refine Or.inl ⟨z/2,?_⟩
    linear_combination hz/4
  · refine Or.inr ⟨343*z/8,?_⟩
    linear_combination -343*hz/64

variable [DecidableEq K]

theorem binary_digits (θ : 𝓞 K) (hθ : θ^3=7) (P : PowerBasis ℚ K)
    (hp : P.gen=(θ:K)) (hd : P.dim=3) :
    Binary.Digits (mark (θ:K) (radical_cube θ hθ)) := by
  apply Kummer.digits b_ne d_ne (dual θ hθ P hp hd) (not_square_343 P hd)
    (smooth (mark_eq _ (radical_cube θ hθ))) (mark_x_ne _ (radical_cube θ hθ))
  intro x y hx he
  exact kummer_E θ hθ P hp hd x y hx (by linear_combination he)

theorem joint (θ : 𝓞 K) (hθ : θ^3=7) (P : PowerBasis ℚ K)
    (hp : P.gen=(θ:K)) (hd : P.dim=3)
    (ha : Isolation (θ:K) (radical_cube θ hθ))
    {a b c : ℚ} (hn : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) (h : Quartic 3 a b c = 0) :
    KnownPoint 3 a b c := by
  rcases exceptional θ hθ P hp hd hn h with h|⟨x,y,u,he,_,ht,hu,hx,hx'⟩
  · exact h
  let p := smooth he
  let q := smooth (mark_eq _ (radical_cube θ hθ))
  let Q : (cubicW K).Point := .some x y p
  have hsq : IsSquare (Algebra.norm ℚ x) := hu.symm ▸ IsSquare.sq u
  have hs := Kummer.binary_start b_ne d_ne (dual θ hθ P hp hd)
    (not_square_343 P hd) q (mark_x_ne _ (radical_cube θ hθ)) p hx
    (kernel_E θ hθ P hp hd x y hx he hsq)
  obtain ⟨h₀,h₁,h₃⟩ := ha Q ht
  obtain ⟨_,h₁',h₃'⟩ := ha (-Q) ht
  have hh := Binary.isolate_pair (binary_digits θ hθ P hp hd)
    (separated θ hθ P hp hd) (Point.some_ne_zero p) hs h₀ h₁ h₁' h₃ h₃'
  exact (hx' (Point.X_eq_iff.mpr hh)).elim

end FctCubeSeven.C4

/-!
The formal neighbourhood at the two primes above 2 of the cubic
field. Simultaneous primitive binary coordinates replace separate
reductions at those places. The calculation is for the quotient of
curve four of Poonen, Schaefer and Stoll, Table 2.
-/
namespace FctCubeSeven.C4.Dyadic
open Raw WeierstrassCurve WeierstrassCurve.Affine

private def first (u : Raw ℤ) : Prop := Even (u.a+u.b+u.c)
private def second (u : Raw ℤ) : Prop := Even (u.a-u.b) ∧ Even (u.b-u.c)
private def outside (u v : Raw ℤ) : Prop := ¬(first u ∧ first v) ∧ ¬(second u ∧ second v)

private theorem even_triple (u:Raw ℤ) (hu : Even u.a ∧ Even u.b ∧ Even u.c) :
    ∃ w : Raw ℤ, u = scalar 2 w := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩ := hu
  refine ⟨⟨a,b,c⟩,?_⟩
  simp [scalar,two_mul,←ha,←hb,←hc]

private theorem first_half (u:Raw ℤ) (hu:first u) :
    ∃ w : Raw ℤ, mul u ⟨1,1,1⟩ = scalar 2 w := by
  apply even_triple
  rw [first,Int.even_iff] at hu
  dsimp only [mul]
  simp only [Int.even_iff,mul_one]
  omega

private theorem second_half (u:Raw ℤ) (hu:second u) :
    ∃ w : Raw ℤ, mul u ⟨-1,1,0⟩ = scalar 2 w := by
  apply even_triple
  simp only [second,Int.even_iff] at hu
  dsimp only [mul]
  simp only [Int.even_iff,mul_neg,mul_one,mul_zero]
  omega

variable {K:Type} [Field K] [CharZero K] {r:K}

set_option maxHeartbeats 800000 in
private theorem lower (hr:r^3=7) (P:PowerBasis ℚ K) (hp:P.gen=r) (hd:P.dim=3)
    (x:K) (u v t:Raw ℤ) (hv:atRoot r v ≠ 0) (he:x*atRoot r v=atRoot r u)
    (hu':∃ w, mul u t=scalar 2 w) (hv':∃ w, mul v t=scalar 2 w)
    (ht:size t=6 ∨ size t=36) :
    ∃ a b:Raw ℤ, atRoot r b ≠ 0 ∧ x*atRoot r b=atRoot r a ∧
      padicValInt 2 (size b)<padicValInt 2 (size v) := by
  obtain ⟨a,ha⟩ := hu'
  obtain ⟨b,hb⟩ := hv'
  let : Module.Finite ℚ K := P.finite
  have nz (s:Raw ℤ) : size s ≠ 0 ↔ atRoot r s ≠ 0 := by
    rw [←Algebra.norm_ne_zero_iff (R:=ℚ) (x:=atRoot r s),size_norm hr P hp hd]
    exact Int.cast_ne_zero.symm
  have htn : size t ≠ 0 := by omega
  have hvn := (nz v).mpr hv
  have hmul : size v * size t = 8*size b := by
    calc
      _ = size (mul v t) := by dsimp only [size,mul]; ring
      _ = _ := by rw [hb];dsimp only [size,scalar];ring
  have hbn : size b ≠ 0 := right_ne_zero_of_mul
    (show 8*size b≠0 by rw [←hmul];exact mul_ne_zero hvn htn)
  refine ⟨a,b,(nz b).mp hbn,?_,?_⟩
  · have heq : x*atRoot r (mul v t)=atRoot r (mul u t) := by
      rw [atRoot_mul hr,atRoot_mul hr,←mul_assoc,he]
    rw [ha,hb,atRoot_scalar,atRoot_scalar,Int.cast_ofNat] at heq
    linear_combination heq/2
  · have heq := congrArg (padicValInt 2) hmul
    rw [padicValInt.mul hvn htn,padicValInt.mul (by decide : (8:ℤ)≠0) hbn] at heq
    have hlt : padicValInt 2 (size t) < padicValInt 2 8 := by
      have hn : ¬((2:ℕ):ℤ)^3 ∣ size t := by rcases ht with h|h <;> rw [h] <;> decide
      rw [padicValInt_dvd_iff (p:=2)] at hn
      have hl := (padicValInt_dvd_iff (p:=2) 3 8).mp (by decide)
      omega
    omega

private theorem choose_pair (hr:r^3=7) (P:PowerBasis ℚ K) (hp:P.gen=r) (hd:P.dim=3) (x:K) :
    ∃ a b:Raw ℤ, atRoot r b≠0 ∧ x*atRoot r b=atRoot r a ∧ outside a b := by
  classical
  let s := fun n => ∃ u v:Raw ℤ, atRoot r v≠0 ∧ x*atRoot r v=atRoot r u ∧
      padicValInt 2 (size v)=n
  have hs : ∃ n, s n := by
    obtain ⟨u,v,hv,he⟩ := has_pair P hp hd x
    exact ⟨_,u,v,hv,he,rfl⟩
  obtain ⟨u,v,hv,he,hm⟩ := Nat.find_spec hs
  have hb (t:Raw ℤ) (hu':∃ w, mul u t=scalar 2 w)
      (hv':∃ w, mul v t=scalar 2 w) (ht:size t=6 ∨ size t=36) : False := by
    obtain ⟨a,b,hn,hq,hl⟩ := lower hr P hp hd x u v t hv he hu' hv' ht
    rw [hm] at hl
    exact Nat.find_min hs hl ⟨a,b,hn,hq,rfl⟩
  exact ⟨u,v,hv,he,fun h=>hb _ (first_half _ h.1) (first_half _ h.2) (by decide),
    fun h=>hb _ (second_half _ h.1) (second_half _ h.2) (by decide)⟩

namespace Raw
variable {A:Type} [CommRing A]
def sq (u:Raw A) := mul u u
def top (u v:Raw A) := sq (sub (sq u) (scalar 343 (sq v)))
def bot (u v:Raw A) := mul (mul u v)
  (sub (scalar 4 (sq u)) (sub (scalar 147 (mul u v)) (scalar 1372 (sq v))))

private theorem image_mul (a b:Raw ℤ) : image (mul a b)=mul (image a) (image b) := by
  simp [mul,image]
private theorem image_scalar (d:ℤ) (a:Raw ℤ) :
    image (scalar d a)=scalar (d:ZMod 2) (image a) := by simp [scalar,image]
private theorem image_sub (a b:Raw ℤ) : image (sub a b)=sub (image a) (image b) := by
  simp [sub,image]
private theorem image_top (a b:Raw ℤ) : image (top a b)=top (image a) (image b) := by
  simp only [top,sq,image_mul,image_sub,image_scalar,Int.cast_ofNat]
private theorem image_bot (a b:Raw ℤ) : image (bot a b)=bot (image a) (image b) := by
  simp only [bot,sq,image_mul,image_sub,image_scalar,Int.cast_ofNat]

private def advance (w:Raw A × Raw A) : Raw A × Raw A := (top w.1 w.2,bot w.1 w.2)
private def reduce2 (w:Raw (ZMod 2) × Raw (ZMod 2)) : Prop :=
  size w.1≠0 ∧ w.2.a=0 ∧ w.2.b=0 ∧ w.2.c=0

set_option maxHeartbeats 3000000 in
private theorem finite_grid : ∀ a b c d e f : ZMod 2,
    ¬(a+b+c=0 ∧ d+e+f=0) → ¬((a-b=0 ∧ b-c=0) ∧ (d-e=0 ∧ e-f=0)) →
    let w : Raw (ZMod 2) × Raw (ZMod 2) := (⟨a,b,c⟩,⟨d,e,f⟩)
    size (advance (advance (advance w))).1 ≠ 0 ∧
      (advance (advance (advance w))).2.a = 0 ∧
      (advance (advance (advance w))).2.b = 0 ∧
      (advance (advance (advance w))).2.c = 0 := by decide +kernel

private theorem chart (u v:Raw ℤ) (h:outside u v) :
    let w := advance (advance (advance (u,v)))
    Odd (size w.1) ∧ ∃ z, w.2=scalar 2 z := by
  have h0 : ¬((image u).a+(image u).b+(image u).c=0 ∧
      (image v).a+(image v).b+(image v).c=0) := by
    simpa only [first,image,←Int.cast_add,ZMod.intCast_eq_zero_iff_even] using h.1
  have h1 : ¬(((image u).a-(image u).b=0 ∧ (image u).b-(image u).c=0) ∧
      ((image v).a-(image v).b=0 ∧ (image v).b-(image v).c=0)) := by
    simpa only [second,image,←Int.cast_sub,ZMod.intCast_eq_zero_iff_even] using h.2
  have e := finite_grid _ _ _ _ _ _ h0 h1
  let w := advance (advance (advance (u,v)))
  have he : reduce2 (image w.1,image w.2) := by
    dsimp only [reduce2,w,advance]
    simp only [image_top,image_bot]
    exact e
  have ho : ¬Even (size w.1) := by
    rw [←ZMod.intCast_eq_zero_iff_even]
    have eq : ((size w.1 : ℤ):ZMod 2) = size (image w.1) := by
      simp [size,image]
    rw [eq]
    exact he.1
  refine ⟨?_,even_triple _ ?_⟩
  · exact Int.not_even_iff_odd.mp ho
  · exact ⟨ZMod.intCast_eq_zero_iff_even.mp he.2.1,ZMod.intCast_eq_zero_iff_even.mp he.2.2.1,
      ZMod.intCast_eq_zero_iff_even.mp he.2.2.2⟩
end Raw

variable [DecidableEq K]

private def HasX (Q:(cubicW K).Point) (a b:K) : Prop :=
  Q=0 ∨ ∃ x y : K, ∃ p : (cubicW K).Nonsingular x y, Q=.some x y p ∧ x*b=a

private theorem nextX {Q:(cubicW K).Point} {a b:K} (h:HasX Q a b) :
    HasX ((2:ℕ) • Q) ((a^2-343*b^2)^2) (a*b*(4*a^2-147*a*b+1372*b^2)) := by
  rcases h with h | ⟨x,y,p,rfl,rfl⟩
  · exact Or.inl (by rw [h,smul_zero])
  rw [two_smul]
  by_cases ht : y=(cubicW K).negY x y
  · exact Or.inl (Point.add_self_of_Y_eq ht)
  have hn : 2*y+x ≠ 0 := by
    intro h0
    apply ht
    dsimp only [cubicW,Kummer.curve,negY]
    linear_combination h0
  have he : y^2+x*y=x^3-37*x^2+343*x := by linear_combination Kummer.equation.mp p.1
  have hX : (cubicW K).addX x x ((cubicW K).slope x x y y) =
      (x^2-343)^2/(2*y+x)^2 := by
    rw [addX_self_of_Y_ne p.1 ht]
    dsimp only [cubicW,Kummer.curve,b₂,b₄,b₆,b₈]
    congr 1
    · ring
    · linear_combination -4*he
  rw [Point.add_self_of_Y_ne ht]
  refine Or.inr ⟨_,_,_,rfl,?_⟩
  rw [hX]
  have hd : x*b*b*(4*(x*b)^2-147*(x*b)*b+1372*b^2) = (2*y+x)^2*b^4 := by
    linear_combination -4*b^4*he
  rw [hd,←mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ hn)]
  ring

private theorem raw_next (hr:r^3=7) {Q:(cubicW K).Point} (w:Raw ℤ × Raw ℤ)
    (h:HasX Q (atRoot r w.1) (atRoot r w.2)) :
    HasX ((2:ℕ) • Q) (atRoot r (Raw.advance w).1) (atRoot r (Raw.advance w).2) := by
  dsimp only [Raw.advance,Raw.top,Raw.bot,Raw.sq]
  simp only [atRoot_mul hr,atRoot_scalar,atRoot_sub,Int.cast_ofNat]
  convert nextX h using 1
  · ring
  · ring

omit [DecidableEq K] in
private theorem near_at (hr:r^3=7) (P:PowerBasis ℚ K) (hp:P.gen=r)
    (hd:P.dim=3) {x y:K} (p:(cubicW K).Nonsingular x y)
    (hx:x≠0) (m:ℕ) {d:K} (hi:d∈order hr) (he:1/x=((2:K)^m)^2*d) :
    Near hr m (.some x y p) := by
  let S := order hr
  let t := (2:K)^m
  let u := y/x^2/t
  have ht : t≠0 := pow_ne_zero _ (by norm_num)
  have ht' : t∈S := S.pow_mem (ofNat_mem S 2) _
  have h0 : y^2+x*y=x^3-37*x^2+343*x := by linear_combination Kummer.equation.mp p.1
  have h1 : u^2+t*d*u=d-37*t^2*d^2+343*t^4*d^3 := by
    change 1/x=t^2*d at he
    have hi : d=1/x/t^2 := (eq_div_iff (pow_ne_zero 2 ht)).mpr (by rw [he,mul_comm])
    unfold u
    rw [hi]
    field_simp
    linear_combination h0
  have hu := monic hr P hp hd (S.mul_mem ht' hi)
    (S.add_mem (S.sub_mem hi (S.mul_mem (S.mul_mem (ofNat_mem S 37) (S.pow_mem ht' 2))
      (S.pow_mem hi 2))) (S.mul_mem (S.mul_mem (ofNat_mem S 343) (S.pow_mem ht' 4))
      (S.pow_mem hi 3))) h1
  exact Or.inr ⟨x,y,p,rfl,hx,d,u,hi,hu,he,(mul_div_cancel₀ _ ht).symm⟩

private theorem base_step (hr:r^3=7) (P:PowerBasis ℚ K) (hp:P.gen=r)
    (hd:P.dim=3) (Q:(cubicW K).Point) : Near hr 1 ((8:ℕ) • Q) := by
  let S := order hr
  cases Q with
  | zero => exact Or.inl (by rw [←Point.zero_def,smul_zero])
  | some x y p =>
    obtain ⟨a,b,_,he,hg⟩ := choose_pair hr P hp hd x
    let w := Raw.advance (Raw.advance (Raw.advance (a,b)))
    have h0 : HasX (.some _ _ p) (atRoot r a) (atRoot r b) := Or.inr ⟨_,_,_,rfl,he⟩
    have h := raw_next hr (Raw.advance (Raw.advance (a,b)))
      (raw_next hr (Raw.advance (a,b)) (raw_next hr (a,b) h0))
    rw [←mul_smul,←mul_smul] at h
    change HasX ((8:ℕ) • Point.some _ _ p) (atRoot r w.1) (atRoot r w.2) at h
    rcases h with h|⟨X,Y,hp',hq,hx⟩
    · exact Or.inl h
    rw [hq]
    obtain ⟨ho,z,hz⟩ := Raw.chart a b hg
    have han : (size w.1:ℤ)≠0 := by change Odd (size w.1) at ho; obtain ⟨k,hk⟩:=ho;omega
    have ham := atRoot_sharp hr w.1
    have hu : atRoot r w.1 ≠ 0 := left_ne_zero_of_mul
      (ham.symm ▸ Int.cast_ne_zero.mpr han : atRoot r w.1 * atRoot r (sharp w.1)≠0)
    have hX : X≠0 := left_ne_zero_of_mul (hx.symm ▸ hu : X*atRoot r w.2≠0)
    let k := atRoot r z * atRoot r (sharp w.1) * ((size w.1:ℤ):K)⁻¹
    have hk : k∈S := S.mul_mem (S.mul_mem (integral_word _ _) (integral_word _ _)) (odd_inv hr ho)
    have hd0 : 1/X=2*k := by
      have hn : ((size w.1:ℤ):K)≠0 := Int.cast_ne_zero.mpr han
      change w.2=scalar 2 z at hz
      rw [hz,atRoot_scalar,Int.cast_ofNat] at hx
      unfold k
      field_simp
      linear_combination -atRoot r (sharp w.1)*hx - ham
    have hY : Y^2+X*Y=X^3-37*X^2+343*X := by linear_combination Kummer.equation.mp hp'.1
    let u := Y/X^2
    have hu0 : u^2+2*k*u=2*k-37*(2*k)^2+343*(2*k)^3 := by
      rw [←hd0]
      dsimp only [u]
      field_simp
      linear_combination hY
    have h2 : (2:K)∈S := ofNat_mem S 2
    have hku := S.mul_mem h2 hk
    have hu1 := monic hr P hp hd hku (S.add_mem (S.sub_mem hku
      (S.mul_mem (ofNat_mem S 37) (S.pow_mem hku 2))) (S.mul_mem (ofNat_mem S 343)
      (S.pow_mem hku 3))) hu0
    have hkv := S.sub_mem (S.add_mem (S.sub_mem hk
      (S.mul_mem (ofNat_mem S 74) (S.pow_mem hk 2))) (S.mul_mem (ofNat_mem S 1372)
      (S.pow_mem hk 3))) (S.mul_mem hk hu1)
    obtain ⟨v,hv,huv⟩ := half_root hr hu1 hkv (by linear_combination hu0)
    let d := v^2 + k*v + 37*k^2-686*k^3
    have hid : d∈S := S.sub_mem (S.add_mem (S.add_mem (S.pow_mem hv 2) (S.mul_mem hk hv))
      (S.mul_mem (ofNat_mem S 37) (S.pow_mem hk 2))) (S.mul_mem (ofNat_mem S 686) (S.pow_mem hk 3))
    apply near_at hr P hp hd hp' hX 1 hid
    dsimp only [d]
    rw [huv] at hu0
    linear_combination hd0-hu0

private theorem next_near (hr:r^3=7) (P:PowerBasis ℚ K) (hp:P.gen=r)
    (hd:P.dim=3) (j:ℕ) (Q:(cubicW K).Point) (h:Near hr (j+1) Q) :
    Near hr (j+2) ((2:ℕ) • Q) := by
  rcases h with h|⟨x,y,p,rfl,hx,d,_,hi,_,he,_⟩
  · exact Or.inl (by rw [h,smul_zero])
  let S := order hr
  let t := (2:K)^j
  let b := (2*t)^2*d
  have hb : 1/x=b := by
    dsimp only [b,t]
    rw [←pow_succ']
    exact he
  have hs : HasX (.some _ _ p) 1 b := Or.inr ⟨_,_,_,rfl,by rw [←hb,mul_div_cancel₀ _ hx]⟩
  rcases nextX hs with h|⟨X,Y,p',hq,heq⟩
  · exact Or.inl h
  rw [hq]
  have h2 : (2:K)∈S := ofNat_mem S 2
  have ht := S.pow_mem h2 j
  have htd : t^2*d∈S := S.mul_mem (S.pow_mem ht 2) hi
  have hi' : b∈S := S.mul_mem (S.pow_mem (S.mul_mem h2 ht) 2) hi
  let a := 1-343*b^2
  let l := -(2744*(t^2*d)^2)
  have hl : l∈S := S.neg_mem (S.mul_mem (ofNat_mem S 2744) (S.pow_mem htd 2))
  have ha : a = 1+2*l := by dsimp [a,l,b]; ring
  have hn : a≠0 := by
    intro h0
    have heven : (1:K) = 2*(-l) := by linear_combination ha.symm+h0
    obtain ⟨d,m,ho,hq⟩ := trace_odd hr P hp hd (S.neg_mem hl)
    have heq' : Algebra.trace ℚ K (1:K)=3 := by
      simpa [atRoot] using trace_value hr P hp hd ⟨1,0,0⟩
    rw [show 2*(-l)=(-l)+(-l) by ring] at heven
    rw [heven,map_add] at heq'
    have he' : (3:ℚ)*d=2*m := by linear_combination -(d:ℚ)*heq'+2*hq
    have : 3*d=2*m := by exact_mod_cast he'
    obtain ⟨k,hk⟩ := ho
    omega
  have hu : a⁻¹∈S := by rw [ha]; exact inv_unit hr hl
  let f := 1-147*(t^2*d)+343*b^2
  have hf : f∈S := S.add_mem (S.sub_mem S.one_mem (S.mul_mem (ofNat_mem S 147) htd))
    (S.mul_mem (ofNat_mem S 343) (S.pow_mem hi' 2))
  have hh : X * ((2^(j+2):K)^2*(d*f))=a^2 := by
    rw [show (2^(j+2):K)=4*t by unfold t; rw [pow_add]; ring]
    dsimp only [a,f,b] at heq ⊢
    linear_combination heq
  have hX : X≠0 := left_ne_zero_of_mul (hh.symm ▸ pow_ne_zero 2 hn : X * ((2^(j+2):K)^2*(d*f))≠0)
  apply near_at hr P hp hd p' hX (j+2) (S.mul_mem (S.mul_mem hi hf) (S.pow_mem hu 2))
  field_simp
  linear_combination -hh

theorem all_near (hr:r^3=7) (P:PowerBasis ℚ K) (hp:P.gen=r)
    (hd:P.dim=3) : AllNear hr := by
  intro j Q
  induction j with
  | zero => exact base_step hr P hp hd Q
  | succ j ih =>
    rw [show j+1+3=j+3+1 by omega,pow_succ',mul_smul]
    exact next_near hr P hp hd j _ ih

end FctCubeSeven.C4.Dyadic

/-!
The trace test for the elliptic quotient of the fourth quartic of
Poonen, Schaefer and Stoll. Weighted integral coordinates allow us
to translate by a point close to infinity in both branches at two,
even when the point being translated has a pole in just one branch.
-/

namespace FctCubeSeven.C4.Dyadic

open NumberField WeierstrassCurve WeierstrassCurve.Affine

variable {K : Type} [Field K] [NumberField K] {r : K}

private theorem trace_mul (n : ℕ) (x : K) :
    Algebra.trace ℚ K ((n:K)*x)=(n:ℚ)*Algebra.trace ℚ K x := by
  rw [← nsmul_eq_mul,map_nsmul,nsmul_eq_mul]

private theorem trace_power (n : ℕ) (x : K) :
    Algebra.trace ℚ K (2^n*x) = 2^n*Algebra.trace ℚ K x := by
  simpa using trace_mul (2^n) x

theorem no_half (hr : r^3=7) (P : PowerBasis ℚ K) (hp : P.gen=r)
    (hd : P.dim=3) {z : K} (hz : z ∈ order hr) : 1+2*z ≠ 0 := by
  intro he
  have ho : Algebra.trace ℚ K 1 = 3 := by
    simpa [lin] using trace_lin hr P hp hd 1 0 0
  have hh := congrArg (Algebra.trace ℚ K) he
  rw [map_add,ho,show (2:K)=2^1 by rw [pow_one],trace_power,map_zero] at hh
  obtain ⟨d,a,⟨k,hk⟩,ha⟩ := trace_odd hr P hp hd hz
  have he' : 3*d+2*a= (0:ℤ) := by
    suffices 3*(d:ℚ)+2*(a:ℚ)=0 by exact_mod_cast this
    linear_combination (d:ℚ)*hh - 2*ha
  omega

theorem coordinate {x y : K} (p : (cubicW K).Nonsingular x y) :
    y^2+x*y=x^3-37*x^2+343*x := by
  have h := Kummer.equation.mp p.1
  linear_combination h

private theorem translate_x [DecidableEq K] {x y X Y : K}
    (p : (cubicW K).Nonsingular x y) (q : (cubicW K).Nonsingular X Y)
    (hX : X ≠ 0) (hne : x ≠ X) :
    (1-x*(1/X))^2*(cubicW K).addX x X ((cubicW K).slope x X y Y) =
      x-(x+2*y)*(Y/X^2)+(x^2-74*x-y+343)*(1/X)+343*x*(1/X)^2 := by
  rw [slope_of_X_ne hne]
  have hh : (x-X)^2*((y-Y)^2/(x-X)^2+(y-Y)/(x-X)+37-x-X) =
      x*X^2-(x+2*y)*Y+(x^2-74*x-y+343)*X+343*x := by
    have h := sub_ne_zero.mpr hne
    field_simp
    linear_combination coordinate p + coordinate q
  rw [show (cubicW K).addX x X ((y-Y)/(x-X)) =
      (y-Y)^2/(x-X)^2+(y-Y)/(x-X)+37-x-X by
    dsimp only [addX,cubicW,Kummer.curve];rw [div_pow];ring]
  rw [show 1-x*(1/X) = -(x-X)/X by field_simp;ring,div_pow,neg_sq,
    div_mul_eq_mul_div,hh]
  field_simp


private theorem monic_y (hr : r^3=7) (P : PowerBasis ℚ K) (hp : P.gen=r)
    (hd : P.dim=3) {x y l : K} (p : (cubicW K).Nonsingular x y)
    (hl : l ∈ order hr) (hX : l^2*x ∈ order hr) : l^3*y ∈ order hr := by
  have h : l^2*x*l ∈ order hr := mul_mem hX hl
  have hb : (l^2*x)^3-37*l^2*(l^2*x)^2+343*l^4*(l^2*x) ∈ order hr := by
    repeat' first | assumption | exact ofNat_mem _ _ | apply add_mem | apply sub_mem |
      apply mul_mem | apply pow_mem
  exact monic hr P hp hd h hb (by linear_combination l^6*coordinate p)

omit [NumberField K] in
private theorem divide_square (x B t U H : K) (h : 1-t^2*B ≠ 0)
    (he : (1-t^2*B)^2*x=U+t^2*H) :
    x = U + t^2*((H+(2-t^2*B)*B*U)*((1-t^2*B)⁻¹)^2) := by
  field_simp
  linear_combination he

variable [DecidableEq K]

set_option maxHeartbeats 1600000 in
private theorem translate (hr : r^3=7) (P : PowerBasis ℚ K) (hp : P.gen=r)
    (hd : P.dim=3) {x y X Y l t d u : K}
    (p : (cubicW K).Nonsingular x y) (q : (cubicW K).Nonsingular X Y)
    (hX : X ≠ 0) (hD : 1/X=(l*t)^2*d) (hU : Y/X^2=l*t*u)
    (hl : l ∈ order hr) (ht : ∃ t' : K,t'∈order hr ∧ t=2*t')
    (ha : l^2*x∈order hr) (hd' : d ∈ order hr) (hu : u ∈ order hr) :
    ∃ x' y' : K, ∃ p' : (cubicW K).Nonsingular x' y',
      Point.some x y p + Point.some X Y q = .some x' y' p' ∧
      ∃ w : K, w ∈ order hr ∧ l^2*x' = l^2*x - t*(l*(l^2*x)+2*(l^3*y))*u + t^2*w := by
  obtain ⟨t',ht',he⟩ := ht
  have ht : t ∈ order hr := by rw [he]; exact mul_mem (ofNat_mem _ _) ht'
  let a := l^2*x
  let b := l^3*y
  have hb : b ∈ order hr := monic_y hr P hp hd p hl ha
  have hz : -(t'*t*(a*d)) ∈ order hr := neg_mem (mul_mem (mul_mem ht' ht) (mul_mem ha hd'))
  have hz' : 1-t^2*(a*d) = 1+2*(-(t'*t*(a*d))) := by rw [he]; ring
  have hn : 1-t^2*(a*d) ≠ 0 := by rw [hz'];exact no_half hr P hp hd hz
  have hi : (1-t^2*(a*d))⁻¹ ∈ order hr := by rw [hz'];exact inv_unit hr hz
  have hden : 1-x*(1/X) = 1-t^2*(a*d) := by rw [hD];unfold a;ring
  have hne : x ≠ X := by
    intro h
    apply hn
    rw [← hden,h,mul_one_div,div_self hX,sub_self]
  rw [Point.add_of_X_ne hne]
  refine ⟨_,_,_,rfl,?_⟩
  let U := a - t*(l*a+2*b)*u
  let H := (a^2-74*l^2*a-l*b+343*l^4)*d+343*l^4*a*t^2*d^2
  have hU' : U ∈ order hr := by
    change a ∈ order hr at ha
    unfold U
    repeat' first | assumption | exact ofNat_mem _ _ | apply add_mem | apply sub_mem |
      apply mul_mem
  have hH : H ∈ order hr := by
    change a ∈ order hr at ha
    unfold H
    repeat' first | assumption | exact ofNat_mem _ _ | apply add_mem | apply sub_mem |
      apply mul_mem | apply pow_mem
  refine ⟨(H+(2-t^2*(a*d))*(a*d)*U)*((1-t^2*(a*d))⁻¹)^2,?_,?_⟩
  · change a ∈ order hr at ha
    repeat' first | assumption | exact ofNat_mem _ _ | apply add_mem | apply sub_mem |
      apply mul_mem | apply pow_mem
  · apply divide_square _ _ _ _ _ hn
    have hh := translate_x p q hX hne
    rw [hden,hU,hD] at hh
    dsimp only [H, a, b]
    dsimp only [a] at hh
    linear_combination l^2*hh

omit [DecidableEq K] [NumberField K] in
theorem scaled_mem (hr : r^3=7) (n : ℕ) : (2:K)^n ∈ order hr :=
  pow_mem (ofNat_mem _ _) _

def Window (hr : r^3=7) (k m : ℕ) (a : K) (Q : (cubicW K).Point) : Prop :=
  ∃ x y : K, ∃ p : (cubicW K).Nonsingular x y, Q = .some x y p ∧
    (2^k)^2*x ∈ order hr ∧ ∃ w : K, w ∈ order hr ∧ (2^k)^2*x=a+2^m*w

omit [DecidableEq K] [NumberField K] in
private theorem shrink {hr : r^3=7} {m n : ℕ} {Q : (cubicW K).Point}
    (h : Near hr n Q) (hle : m ≤ n) : Near hr m Q := by
  rcases h with h|⟨x,y,p,hp,hx,d,u,hd,hu,hD,hU⟩
  · exact Or.inl h
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hle
  refine Or.inr ⟨x,y,p,hp,hx,(2^j)^2*d,2^j*u,mul_mem (pow_mem (scaled_mem hr j) _) hd,
    mul_mem (scaled_mem hr j) hu,?_,?_⟩
  · rw [hD,pow_add];ring
  · rw [hU,pow_add];ring

private theorem step (hr : r^3=7) (P : PowerBasis ℚ K) (hp : P.gen=r)
    (hd : P.dim=3) {k m : ℕ} {a : K} {Q T : (cubicW K).Point}
    (hm : 1 ≤ m) (h : Window hr k m a Q) (hn : Near hr (k+m) T) :
    Window hr k m a (Q+T) := by
  rcases hn with rfl|⟨X,Y,q,rfl,hX,d,u,hd',hu,hD,hU⟩
  · rwa [add_zero]
  obtain ⟨x,y,p,rfl,ha,z,hz,hz'⟩ := h
  have ht : ∃ t' : K, t' ∈ order hr ∧ (2:K)^m=2*t' :=
    ⟨2^(m-1),scaled_mem hr _,by rw [←pow_succ',Nat.sub_add_cancel hm]⟩
  rw [pow_add] at hD hU
  obtain ⟨x',y',p',he,w,hw,hw'⟩ := translate hr P hp hd p q hX hD hU
    (scaled_mem hr k) ht ha hd' hu
  have hy := monic_y hr P hp hd p (scaled_mem hr k) ha
  have hv := scaled_mem hr m
  have hl := scaled_mem hr k
  have hδ := mul_mem (add_mem (mul_mem hl ha) (mul_mem (ofNat_mem _ 2) hy)) hu
  refine ⟨x',y',p',he,?_,z-((2^k)*((2^k)^2*x)+2*((2^k)^3*y))*u+2^m*w,
    (order hr).add_mem (sub_mem hz hδ) (mul_mem hv hw),?_⟩
  · rw [hw']
    exact add_mem (sub_mem ha (by rw [mul_assoc];exact mul_mem hv hδ))
      (mul_mem (pow_mem hv _) hw)
  · linear_combination hw' + hz'

private theorem steps (hr : r^3=7) (P : PowerBasis ℚ K) (hp : P.gen=r)
    (hd : P.dim=3) {k m : ℕ} {a : K} {Q T : (cubicW K).Point}
    (hm : 1 ≤ m) (h : Window hr k m a Q) (hn : Near hr (k+m) T) (j : ℕ) :
    Window hr k m a (Q+j • T) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [succ_nsmul,← add_assoc]
    exact step hr P hp hd hm ih hn

private theorem near_mark {hr : r^3=7} (hm : MarkNear hr) {n : ℕ}
    (hn : 3 ≤ n) : Near hr (n+1) ((2^n:ℕ) • mark r hr) := by
  obtain ⟨x,y,p,hp,hx,d,u,hd,hu,hD,hU⟩ := hm n hn
  have hh : r ∈ order hr := by
    change Integral r r
    simpa [Raw.atRoot] using integral_word r ⟨0,1,0⟩
  exact Or.inr ⟨x,y,p,hp,hx,d,_,hd,add_mem (add_mem hh (pow_mem hh 2))
    (mul_mem (ofNat_mem _ _) hu),hD,hU⟩

omit [DecidableEq K] in
private theorem check_trace (hr : r^3=7) (P : PowerBasis ℚ K) (hp : P.gen=r)
    (hd : P.dim=3) {k m : ℕ} {a : K} {Q : (cubicW K).Point}
    (h : Window hr k m a Q) (ht : trace49 Q) :
    ∃ d b : ℤ, Odd d ∧ (d:ℚ)*((2^k)^2*49-Algebra.trace ℚ K a)=2^m*(b:ℚ) := by
  obtain ⟨x,y,p,rfl,_,w,hw,he⟩ := h
  change Algebra.trace ℚ K x = 49 at ht
  obtain ⟨d,b,ho,hb⟩ := trace_odd hr P hp hd hw
  refine ⟨d,b,ho,?_⟩
  have hh := congrArg (Algebra.trace ℚ K) he
  rw [←pow_mul,trace_power,ht,map_add,trace_power,pow_mul] at hh
  linear_combination (d:ℚ)*hh + (2:ℚ)^m*hb

omit [NumberField K] in
private theorem move (n k j : ℕ) (Q : (cubicW K).Point) :
    (2^n:ℕ) • ((j*2^k) • Q) = j • ((2^(n+k):ℕ) • Q) := by
  rw [←mul_smul,←mul_smul,pow_add,show 2^n*(j*2^k)=j*(2^n*2^k) by ring]

private theorem far_zero (hr : r^3=7) (P : PowerBasis ℚ K) (hp : P.gen=r)
    (hd : P.dim=3) (hbase : AllNear hr) (hm : MarkNear hr) (hf : MarkFar hr)
    {Q : (cubicW K).Point} (ht : trace49 Q) :
    Binary.Avoid (mark r hr) 0 Q 1 := by
  intro n hn i _ hi S he
  let M := mark r hr
  let a := 1+r+r^2
  let A := (2^n:ℕ) • M
  have h₀ : Window hr (n+2) 1 a A := by
    obtain ⟨x,y,p,hq,w,hw,he⟩ := hf n hn
    have hx : r ∈ order hr := by
      change Integral r r
      simpa [Raw.atRoot] using integral_word r ⟨0,1,0⟩
    refine ⟨x,y,p,hq,?_,w,hw,by rw [pow_one]; exact he⟩
    rw [he]
    exact add_mem (add_mem (add_mem (one_mem _) hx) (pow_mem hx _)) (mul_mem (ofNat_mem _ _) hw)
  have h₁ : Window hr (n+2) 1 a (-A) := by
    obtain ⟨x,y,p,hq,hx,hw⟩ := h₀
    rw [hq,Point.neg_some]
    exact ⟨_,_,_,rfl,hx,hw⟩
  have h₂ : Near hr ((n+2)+1) ((2^(n+2):ℕ) • M) := near_mark hm (by omega)
  have h₃ : Near hr ((n+2)+1) ((2^(n+8):ℕ) • S) :=
    shrink (hbase (n+5) S) (by omega)
  have hQ : Window hr (n+2) 1 a Q := by
    rw [he,zero_add,smul_add,←mul_smul (2^n:ℕ) (256:ℕ),
      show 2^n*256=2^(n+8) by rw [pow_add];rfl]
    apply step hr P hp hd (by decide) _ h₃
    obtain ⟨j,hj|hj⟩ : ∃ j : ℕ,i=1+j*2^2 ∨ i+1=j*2^2 := by
      obtain ⟨s,hs⟩ := hi
      by_cases h : i % 4 = 1
      · exact ⟨i/4, Or.inl (by omega)⟩
      · exact ⟨(i+1)/4,Or.inr (by omega)⟩
    · rw [hj,add_smul,one_smul,smul_add,move]
      exact steps hr P hp hd (by decide) h₀ h₂ j
    · have hm' : (2^n:ℕ) • (i • M) = -A + j • ((2^(n+2):ℕ) • M) := by
        rw [←move,←hj,add_smul,one_smul,smul_add]
        unfold A
        abel
      change Window hr (n+2) 1 a ((2^n:ℕ) • (i • M))
      rw [hm']
      exact steps hr P hp hd (by decide) h₁ h₂ j
  obtain ⟨d,b,⟨j,hj⟩,hh⟩ := check_trace hr P hp hd hQ ht
  have htr : Algebra.trace ℚ K a = 3 := by
    simpa [lin,a] using trace_lin hr P hp hd 1 1 1
  rw [htr,pow_one,pow_succ' (2:ℚ) (n+1)] at hh
  have hh' : d*((2*2^(n+1))^2*49-3) = 2*b := by exact_mod_cast hh
  have hδ : 2*(d*(2^(n+1))^2*98-b)=3*d := by linear_combination hh'
  omega

omit [DecidableEq K] in
private theorem rational_mem (hr : r^3=7) {u : K} (hu : u ∈ order hr)
    (n : ℕ) (ho : Odd (n:ℤ)) : u/(n:K) ∈ order hr := by
  rw [div_eq_mul_inv]
  apply mul_mem hu
  simpa only [Int.cast_natCast] using odd_inv hr ho

private theorem near_center (hr : r^3=7) (P : PowerBasis ℚ K) (hp : P.gen=r)
    (hd : P.dim=3) (hbase : AllNear hr) (hm : MarkNear hr)
    {Q : (cubicW K).Point} (ht : trace49 Q) :
    Binary.Avoid (mark r hr) (mark r hr) Q 3 := by
  intro n hn i _ hi S he
  let x := 7*(7-r)/3
  let y := 28*r/3
  let a := x-2^(n+1)*((x+2*y)*(r+r^2))
  have hr' : r ∈ order hr := by
    change Integral r r
    simpa [Raw.atRoot] using integral_word r ⟨0,1,0⟩
  have hx : x ∈ order hr := rational_mem hr
    (mul_mem (ofNat_mem _ _) (sub_mem (ofNat_mem _ _) hr')) 3 (by decide)
  have hy : y ∈ order hr := rational_mem hr (mul_mem (ofNat_mem _ _) hr') 3 (by decide)
  have h₀ : Window hr 0 (n+2) a (mark r hr + (2^n:ℕ) • mark r hr) := by
    obtain ⟨X,Y,q,hq,hX,d,u,hd',hu,hD,hU⟩ := hm n hn
    rw [hq]
    have hv : r+r^2+2*u ∈ order hr :=
      (order hr).add_mem (add_mem hr' (pow_mem hr' _)) (mul_mem (ofNat_mem _ _) hu)
    have hD' : 1/X=(1*2^(n+1))^2*d := by rw [one_mul,hD]
    have hU' : Y/X^2=1*2^(n+1)*(r+r^2+2*u) := by rw [one_mul,hU]
    have hX' : 1^2*x ∈ order hr := by simpa using hx
    obtain ⟨x',y',p',hQ,w,hw,hw'⟩ :=
      translate hr P hp hd (smooth (mark_eq _ hr)) q hX hD' hU' (one_mem _)
        ⟨2^n,scaled_mem hr n,pow_succ' _ _⟩ hX' hd' hv
    change (1:K)^2*x' = (1:K)^2*x-2^(n+1)*(1*(1^2*x)+2*(1^3*y))*(r+r^2+2*u)+
      (2^(n+1))^2*w at hw'
    simp only [one_pow,one_mul] at hw'
    refine ⟨x',y',p',hQ,?_,2^n*w-(x+2*y)*u,
      sub_mem (mul_mem (scaled_mem hr n) hw)
        (mul_mem (add_mem hx (mul_mem (ofNat_mem _ _) hy)) hu),?_⟩
    · rw [pow_zero,one_pow,one_mul,hw']
      exact add_mem (sub_mem hx (mul_mem
        (mul_mem (scaled_mem hr _) (add_mem hx (mul_mem (ofNat_mem _ _) hy))) hv))
        (mul_mem (pow_mem (scaled_mem hr _) _) hw)
    · unfold a
      rw [pow_zero,one_pow,one_mul]
      rw [hw']
      rw [pow_succ (2:K) (n+1),pow_succ (2:K) n]
      ring
  obtain ⟨j,hj⟩ := hi
  have h₂ := near_mark hm (show 3 ≤ n+1 by omega)
  have h₃ : Near hr (0+(n+2)) ((2^(n+8):ℕ) • S) :=
    shrink (hbase (n+5) S) (by omega)
  have hQ : Window hr 0 (n+2) a Q := by
    have hj' : i=1+j*2^1 := by omega
    rw [he,hj',smul_add,←mul_smul (2^n:ℕ) (256:ℕ),
      show 2^n*256=2^(n+8) by rw [pow_add];rfl,←add_assoc,add_smul,
      one_smul,smul_add,move,←add_assoc]
    apply step hr P hp hd (by omega) _ h₃
    exact steps hr P hp hd (by omega) h₀ (by simpa using h₂) j
  obtain ⟨d,b,⟨j,hj⟩,hh⟩ := check_trace hr P hp hd hQ ht
  have htx : Algebra.trace ℚ K x = 49 := by
    have he' : x = lin r (49/3) (-7/3) 0 := by unfold x lin;push_cast;ring
    rw [he',trace_lin hr P hp hd]
    norm_num
  have hty : Algebra.trace ℚ K ((x+2*y)*(r+r^2)) = 343 := by
    have he' : (x+2*y)*(r+r^2) = lin r (343/3) (49/3) (98/3) := by
      unfold x y lin;push_cast;linear_combination 49*hr/3
    rw [he',trace_lin hr P hp hd]
    norm_num
  unfold a at hh
  rw [map_sub,trace_power,hty,htx,pow_succ (2:ℚ) (n+1),pow_zero] at hh
  have he' : (d:ℚ)*343=2*b := by
    apply mul_left_cancel₀ (by positivity : (2:ℚ)^(n+1) ≠ 0)
    linear_combination hh
  have he'' : d*343=2*b := by exact_mod_cast he'
  omega

omit [DecidableEq K] [NumberField K] in
theorem set_xy {x y u v : K} (p : (cubicW K).Nonsingular x y)
    (he : x=u) (hv : y=v) :
    ∃ q : (cubicW K).Nonsingular u v, Point.some x y p = .some u v q := by
  subst u
  subst v
  exact ⟨p,rfl⟩

set_option maxHeartbeats 500000 in
theorem double_mark (hr : r^3=7) :
    ∃ p : (cubicW K).Nonsingular ((4753-553*r-63*r^2)/192)
      ((28861-24885*r-2835*r^2)/1536),
    (2:ℕ) • mark r hr = .some _ _ p := by
  let x := 7*(7-r)/3
  let y := 28*r/3
  let m := (-39+7*r+r^2)/8
  have hy : y ≠ (cubicW K).negY x y := by
    intro he
    have hh : (y-(cubicW K).negY x y)*((3-3*r+3*r^2)/392)=1 := by
      dsimp only [x,y,cubicW,Kummer.curve,negY]
      linear_combination hr/8
    rw [sub_eq_zero.mpr he,zero_mul] at hh
    exact zero_ne_one hh
  have hm : (cubicW K).slope x x y y = m := by
    rw [slope_of_Y_ne rfl hy]
    apply (div_eq_iff (sub_ne_zero.mpr hy)).mpr
    dsimp only [x,y,m,cubicW,Kummer.curve,negY]
    linear_combination -49*hr/24
  have ht : (cubicW K).addX x x ((cubicW K).slope x x y y) =
      (4753-553*r-63*r^2)/192 := by
    rw [hm]
    dsimp only [x,m,cubicW,Kummer.curve,addX]
    linear_combination (r/64+7/32)*hr
  rw [two_smul,mark,Point.add_self_of_Y_ne hy]
  apply set_xy _ ht
  unfold addY negAddY
  rw [ht,hm]
  dsimp only [x,y,m,cubicW,Kummer.curve,negY]
  linear_combination (21*r/512+91/256)*hr

set_option maxHeartbeats 500000 in
private theorem triple_mark (hr : r^3=7) :
    Window hr 0 4 ((9751-2968*r+5649*r^2)/675) ((3:ℕ) • mark r hr) := by
  let x := 7*(7-r)/3
  let y := 28*r/3
  let t := (4753-553*r-63*r^2)/192
  let v := (28861-24885*r-2835*r^2)/1536
  let m := (443-1099*r-133*r^2)/360
  have hx : t ≠ x := by
    intro he
    have hh : (t-x)*((91+7*r+4*r^2)/735)=1 := by
      dsimp only [x,t]
      linear_combination (-r/560-41/6720)*hr
    rw [sub_eq_zero.mpr he,zero_mul] at hh
    exact zero_ne_one hh
  have hm : (cubicW K).slope t x v y = m := by
    rw [slope_of_X_ne hx]
    apply (div_eq_iff (sub_ne_zero.mpr hx)).mpr
    dsimp only [x,y,t,v,m]
    linear_combination -(931*r/7680+13867/11520)*hr
  have ht : (cubicW K).addX t x ((cubicW K).slope t x v y) =
      (9751-2968*r+5649*r^2)/675 := by
    rw [hm]
    dsimp only [x,t,m,cubicW,Kummer.curve,addX]
    linear_combination (17689*r/129600+146167/64800)*hr
  obtain ⟨p,hp⟩ := double_mark hr
  rw [show (3:ℕ)=2+1 by decide,succ_nsmul,hp]
  change Window hr 0 4 _ (Point.some t v p + Point.some x y (smooth (mark_eq r hr)))
  rw [Point.add_of_X_ne hx]
  refine ⟨_,_,_,rfl,?_,0,zero_mem _,?_⟩
  · rw [ht,pow_zero,one_pow,one_mul]
    have hh : r ∈ order hr := by
      change Integral r r
      simpa [Raw.atRoot] using integral_word r ⟨0,1,0⟩
    exact rational_mem hr (add_mem
      (sub_mem (ofNat_mem _ _) (mul_mem (ofNat_mem _ _) hh))
      (mul_mem (ofNat_mem _ _) (pow_mem hh _))) 675 (by decide)
  · rw [ht,pow_zero,one_pow,one_mul,mul_zero,add_zero]

private theorem three (hr : r^3=7) (P : PowerBasis ℚ K) (hp : P.gen=r)
    (hd : P.dim=3) (hbase : AllNear hr) (hm : MarkNear hr)
    {Q : (cubicW K).Point} (ht : trace49 Q) : Binary.AvoidThree (mark r hr) Q := by
  intro i _ S he
  have h₂ := near_mark hm (show 3 ≤ 3 by decide)
  have h₃ : Near hr (0+4) ((2^11:ℕ) • S) := shrink (hbase 8 S) (by decide)
  have hQ : Window hr 0 4 ((9751-2968*r+5649*r^2)/675) Q := by
    rw [he,smul_add,←mul_smul (8:ℕ) (256:ℕ),show (8:ℕ)*256=2^11 by decide,
      ←add_assoc,smul_comm (8:ℕ) i]
    apply step hr P hp hd (by decide) _ h₃
    exact steps hr P hp hd (by decide) (triple_mark hr) h₂ i
  obtain ⟨d,b,⟨j,hj⟩,hh⟩ := check_trace hr P hp hd hQ ht
  have hc : (9751-2968*r+5649*r^2)/675 = lin r (9751/675) (-2968/675) (5649/675) := by
    unfold lin;push_cast;ring
  rw [hc,trace_lin hr P hp hd] at hh
  have hg : 637*d = 1800*b := by
    suffices 637*(d:ℚ) = 1800*b by exact_mod_cast this
    linear_combination (225/2)*hh
  omega

theorem isolate (hr : r^3=7) (P : PowerBasis ℚ K) (hp : P.gen=r)
    (hd : P.dim=3) (hbase : AllNear hr) (hm : MarkNear hr) (hf : MarkFar hr) :
    Isolation r hr := by
  intro Q ht
  exact ⟨far_zero hr P hp hd hbase hm hf ht, near_center hr P hp hd hbase hm ht,
    three hr P hp hd hbase hm ht⟩

end FctCubeSeven.C4.Dyadic

/-!
Successive doubles of the marked point in the cubic elliptic quotient
of the fourth twist of Poonen, Schaefer and Stoll. We keep both the
scaled pole and the reciprocal coordinate. The two unit corrections
preserve their leading terms. No choice of local branch is needed.
-/

namespace FctCubeSeven.C4.Dyadic

open NumberField WeierstrassCurve WeierstrassCurve.Affine

variable {K : Type} [Field K] [NumberField K] {r : K}

private def x₂ (r : K) : K := (4753-553*r-63*r^2)/192

private def x₄ (r : K) : K :=
  (2105882197153-581290075513*r-235812210543*r^2)/(256*668445987)

private def x₈ (r : K) : K :=
  (5039631614313736106030151082005314233+3287321222215306396033750679172946427*r+
    1441682217723572111294646721864393437*r^2)/(1024*133590314242000253478025302096243)

private def d₈ (r : K) : K :=
  (-13045905447684944075434333148608025876818214-
    3384771122781015555529412868458231016414953*r+
    5939894447298080754687588024100327078999753*r^2)/
    68828866497540647927844489586559978293403040049

private def Twice (x t : K) : Prop :=
  (x^2-343)^2=(4*x^3-147*x^2+1372*x)*t

set_option maxHeartbeats 1000000 in
private theorem cert₄ (hr : r^3=7) : Twice (x₂ r) (x₄ r) := by
  unfold Twice x₂ x₄
  linear_combination (-2401*(160390735983*r^5 + 4554907795332*r^4 + 27839790893529*r^3 - 163631338272344*r^2 - 1268677370039093*r + 2085276200159698)/2102749257793536)*hr

set_option maxHeartbeats 1000000 in
private theorem cert₈ (hr : r^3=7) : Twice (x₄ r) (x₈ r) := by
  unfold Twice x₄ x₈
  linear_combination (2401*(122654567130563266470368288193986984783256859802160667086057*r^5 + 1187445217670048602417458414176586791911091884047173905902228*r^4 + 4571429674790232522615459346091627901263727585950926755584991*r^3 + 9747013923370987653445739694230260963777301794258460653701824*r^2 + 11001251570555209469403872694542861455869390332621548371553853*r + 6123804865559921261850227334816165287181748858316455261316342)/2585065773835816364935395485894080443159707893538173596205056)*hr

private theorem cert_inv (hr : r^3=7) : 256*x₈ r*d₈ r=1 := by
  unfold x₈ d₈
  linear_combination ((10110319008057412855208802845339165013522074575658446834634579383589940989163*r + 17292298389072253827456882389261612013452085259292026592435740833988905989810)/43423234495051421598366918931709171126132785442971689657255524037937702863924)*hr

omit [NumberField K] in
private theorem shape (hr : r^3=7) {x : K} (a b c d : ℤ) (ho : Odd d)
    (he : d*x=a+(b:K)*r+(c:K)*r^2) : x ∈ order hr :=
  ⟨⟨a,b,c⟩,d,ho,he⟩

private def Congr (hr : r^3=7) (x a : K) : Prop :=
  ∃ w : K, w ∈ order hr ∧ x=a+2*w

private def Far (hr : r^3=7) (n : ℕ) (x : K) : Prop :=
  Congr hr ((2^(n+2))^2*x) (1+r+r^2)

private def Close (hr : r^3=7) (n : ℕ) (x : K) : Prop :=
  ∃ d : K, Congr hr d (r+r^2) ∧ 1/x=(2^(n+1))^2*d

private theorem far₂ (hr : r^3=7) : Far hr 1 (x₂ r) := by
  refine ⟨_,shape hr (x := ((2^(1+2))^2*x₂ r-(1+r+r^2))/2)
    2375 (-278) (-33) 3 (by decide) ?_,?_⟩
  · unfold x₂;push_cast;ring
  · ring

private theorem far₄ (hr : r^3=7) : Far hr 2 (x₄ r) := by
  refine ⟨_,shape hr (x := ((2^(2+2))^2*x₄ r-(1+r+r^2))/2)
    1052606875583 (-290979260750) (-118240328265) 668445987 (by decide) ?_,?_⟩
  · unfold x₄;push_cast;ring
  · ring

private theorem far₈ (hr : r^3=7) : Far hr 3 (x₈ r) := by
  refine ⟨_,shape hr (x := ((2^(3+2))^2*x₈ r-(1+r+r^2))/2)
    2519749011999747052888336528351608995 1643593815950532197890136326935425092
    720774313704665055520584348281148597 133590314242000253478025302096243
    (by decide) ?_,?_⟩
  · unfold x₈;push_cast;ring
  · ring

private theorem close₈ (hr : r^3=7) (hx : x₈ r ≠ 0) : Close hr 3 (x₈ r) := by
  refine ⟨d₈ r,⟨_,shape hr (x := (d₈ r-(r+r^2))/2)
    (-6522952723842472037717166574304012938409107)
    (-34416125634331714471700009499714218262209727501)
    (-34411463301546674923544900999267938983162020148)
    68828866497540647927844489586559978293403040049 (by decide) ?_,?_⟩,?_⟩
  · unfold d₈;push_cast;ring
  · ring
  · apply (div_eq_iff hx).mpr
    linear_combination -cert_inv hr

variable [DecidableEq K]

private theorem lift_double (P : PowerBasis ℚ K) (hd : P.dim=3) {x y t : K}
    (p : (cubicW K).Nonsingular x y) (hc : Twice x t) :
    t ≠ 0 ∧ ∃ v : K, ∃ q : (cubicW K).Nonsingular t v,
      (2:ℕ) • Point.some x y p = .some t v q := by
  have hne : x^2-343 ≠ 0 := by
    intro h
    exact not_square_343 P hd ((sub_eq_zero.mp h) ▸ IsSquare.sq x)
  have hm : (4*x^3-147*x^2+1372*x)*t ≠ 0 := by
    unfold Twice at hc;rw [← hc];exact pow_ne_zero 2 hne
  have ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hm
  have ht : y ≠ (cubicW K).negY x y := by
    intro he
    dsimp only [cubicW,Kummer.curve,negY] at he
    apply h₁
    linear_combination (2*y+x)*he-4*coordinate p
  have he : (cubicW K).addX x x ((cubicW K).slope x x y y)=t := by
    rw [addX_self_of_Y_ne p.1 ht]
    dsimp only [cubicW,Kummer.curve,b₂,b₄,b₆,b₈]
    apply (div_eq_iff ?_).mpr
    · unfold Twice at hc
      linear_combination hc
    · intro h
      apply h₁
      linear_combination h
  rw [two_smul,Point.add_self_of_Y_ne ht]
  subst t
  exact ⟨h₂,_,_,rfl⟩

theorem four_mark (hr : r^3=7) (P : PowerBasis ℚ K) (hd : P.dim=3) :
    x₄ r ≠ 0 ∧ ∃ y : K, ∃ p : (cubicW K).Nonsingular (x₄ r) y,
      (2^2:ℕ) • mark r hr = .some _ _ p := by
  obtain ⟨p,hp⟩ := double_mark hr
  rw [sq,mul_smul,hp]
  exact lift_double P hd p (cert₄ hr)

theorem eight_mark (hr : r^3=7) (P : PowerBasis ℚ K) (hd : P.dim=3) :
    x₈ r ≠ 0 ∧ ∃ y : K, ∃ p : (cubicW K).Nonsingular (x₈ r) y,
      (2^3:ℕ) • mark r hr = .some _ _ p := by
  obtain ⟨_,y,p,hp⟩ := four_mark hr P hd
  rw [pow_succ',mul_smul,hp]
  exact lift_double P hd p (cert₈ hr)

omit [DecidableEq K] [NumberField K] in
private theorem Congr.mem {hr : r^3=7} {x a : K} (h : Congr hr x a) (ha : a∈order hr) :
    x∈order hr := by
  obtain ⟨w,hw,rfl⟩ := h
  exact add_mem ha (mul_mem (ofNat_mem _ _) hw)

omit [DecidableEq K] [NumberField K] in
private theorem Congr.times {hr : r^3=7} {x y a : K} (h : Congr hr x a)
    (ha : a∈order hr) (hu : Congr hr y 1) : Congr hr (x*y) a := by
  have hx := h.mem ha
  obtain ⟨w,hw,he⟩ := h
  obtain ⟨v,hv,rfl⟩ := hu
  refine ⟨w+x*v,add_mem hw (mul_mem hx hv),?_⟩
  linear_combination he

omit [DecidableEq K] in
private theorem inverse_one (hr : r^3=7) (P : PowerBasis ℚ K) (hp : P.gen=r)
    (hd : P.dim=3) {x : K} (h : Congr hr x 1) :
    x ≠ 0 ∧ Congr hr x⁻¹ 1 := by
  obtain ⟨w,hw,rfl⟩ := h
  have hh := no_half hr P hp hd hw
  refine ⟨hh,-w*(1+2*w)⁻¹,mul_mem (neg_mem hw) (inv_unit hr hw),?_⟩
  field_simp
  ring

omit [DecidableEq K] in
private theorem factors {hr : r^3=7} {n : ℕ} (hn : 3 ≤ n)
    {x d : K} (hd : d ∈ order hr) (he : 1/x=(2^(n+1))^2*d) :
    Congr hr (1-147*(1/x)/4+343*(1/x)^2) 1 ∧ Congr hr (1-343*(1/x)^2) 1 := by
  have hu : ∃ u : K, u∈order hr ∧ 1/x=8*u := by
    refine ⟨2^(n-1)*2^n*d,mul_mem (mul_mem (scaled_mem hr _) (scaled_mem hr _)) hd,?_⟩
    rw [he,←pow_mul,←pow_add,show (n+1)*2=3+(n-1+n) by omega,pow_add]
    ring
  obtain ⟨u,hu,he'⟩ := hu
  rw [he']
  constructor
  · refine ⟨-147*u+10976*u^2,add_mem (mul_mem (neg_mem (ofNat_mem _ _)) hu)
      (mul_mem (ofNat_mem _ _) (pow_mem hu _)),?_⟩
    ring
  · refine ⟨-(10976*u^2),neg_mem (mul_mem (ofNat_mem _ _) (pow_mem hu _)),?_⟩
    ring

omit [DecidableEq K] in
private theorem pair_step (hr : r^3=7) (P : PowerBasis ℚ K) (hp : P.gen=r)
    (hd : P.dim=3) {n : ℕ} (hn : 3 ≤ n)
    {x : K} (hx : x ≠ 0) (hf : Far hr n x) (hc : Close hr n x) :
    ∃ t : K, Twice x t ∧ Far hr (n+1) t ∧ Close hr (n+1) t := by
  obtain ⟨d,hde,he⟩ := hc
  have hh := integral_root hr
  have hB := add_mem hh (pow_mem hh 2)
  have hA := add_mem (add_mem (one_mem (order hr)) hh) (pow_mem hh 2)
  let u := 1-147*(1/x)/4+343*(1/x)^2
  let v := 1-343*(1/x)^2
  obtain ⟨hu,hv⟩ : Congr hr u 1 ∧ Congr hr v 1 := factors hn (hde.mem hB) he
  obtain ⟨hu',hi⟩ := inverse_one hr P hp hd hu
  have h₂ : Congr hr (v^2) 1 := by rw [sq]; exact hv.times (one_mem _) hv
  obtain ⟨hv',hj⟩ := inverse_one hr P hp hd h₂
  refine ⟨(x/4)*(v^2)*u⁻¹,?_,?_,?_⟩
  · unfold Twice
    field_simp
    unfold u v
    field_simp
    ring
  · unfold Far
    rw [show (2^((n+1)+2))^2*((x/4)*(v^2)*u⁻¹)=
      ((2^(n+2))^2*x)*(v^2)*u⁻¹ by
      rw [show n+1+2=n+2+1 by omega,pow_succ (2:K) (n+2)]
      ring]
    exact (Congr.times hf hA h₂).times hA hi
  · refine ⟨d*u*(v^2)⁻¹,(hde.times hB hu).times hB hj,?_⟩
    calc
      _ = (4*(1/x))*u*(v^2)⁻¹ := by field_simp
      _ = _ := by rw [he,pow_succ (2:K) (n+1)];ring

private theorem marked_data (hr : r^3=7) (P : PowerBasis ℚ K) (hp : P.gen=r)
    (hd : P.dim=3) (n : ℕ) (hn : 3 ≤ n) :
    ∃ x y : K, ∃ p : (cubicW K).Nonsingular x y,
       (2^n:ℕ) • mark r hr = .some x y p ∧ x ≠ 0 ∧ Far hr n x ∧ Close hr n x := by
  induction n,hn using Nat.le_induction with
  | base =>
    obtain ⟨hx,y,p,h⟩ := eight_mark hr P hd
    exact ⟨_,_,_,h,hx,far₈ hr,close₈ hr hx⟩
  | succ n hn ih =>
    obtain ⟨x,y,p,hp',hx,hf,hc⟩ := ih
    obtain ⟨t,ht,hf',hc'⟩ := pair_step hr P hp hd hn hx hf hc
    obtain ⟨ht',v,q,hq⟩ := lift_double P hd p ht
    rw [pow_succ' (2:ℕ),mul_smul,hp']
    exact ⟨t,v,q,hq,ht',hf',hc'⟩

theorem all_far (hr : r^3=7) (P : PowerBasis ℚ K) (hp : P.gen=r)
    (hd : P.dim=3) : MarkFar hr := by
  intro n hn
  rcases (show n=1 ∨ n=2 ∨ 3 ≤ n by omega) with rfl|rfl|hn'
  · obtain ⟨p,hp'⟩ := double_mark hr
    rw [pow_one]
    exact ⟨_,_,_,hp',far₂ hr⟩
  · obtain ⟨_,y,p,hp'⟩ := four_mark hr P hd
    exact ⟨_,y,p,hp',far₄ hr⟩
  · obtain ⟨x,y,p,hp',_,hf,_⟩ := marked_data hr P hp hd n hn'
    exact ⟨x,y,p,hp',hf⟩

omit [DecidableEq K] in
private theorem lift_y (hr : r^3=7) (P : PowerBasis ℚ K) (hp : P.gen=r)
    (hd : P.dim=3) {n : ℕ} {x y d : K} (p : (cubicW K).Nonsingular x y)
    (hx : x ≠ 0) (hd' : Congr hr d (r+r^2)) (hD : 1/x=(2^(n+1))^2*d) :
    ∃ w : K, w ∈ order hr ∧ y/x^2=2^(n+1)*(r+r^2+2*w) := by
  let B := r+r^2
  let l : K := 2^(n+1)
  let u := (y/x^2)/l
  have hL : l ≠ 0 := pow_ne_zero _ (by norm_num)
  have hU : y/x^2=l*u := (mul_div_cancel₀ _ hL).symm
  have hE : u^2+l*d*u=d-37*l^2*d^2+343*l^4*d^3 := by
    have hE' : (y/x^2)^2+(1/x)*(y/x^2)=(1/x)-37*(1/x)^2+343*(1/x)^3 := by
      field_simp
      linear_combination coordinate p
    rw [hU,hD] at hE'
    apply mul_left_cancel₀ (pow_ne_zero 2 hL)
    change (l*u)^2+l^2*d*(l*u)=l^2*d-37*(l^2*d)^2+343*(l^2*d)^3 at hE'
    linear_combination hE'
  have hr' := integral_root hr
  have hB : B ∈ order hr := add_mem hr' (pow_mem hr' 2)
  have hdm := hd'.mem hB
  have hl : l ∈ order hr := scaled_mem hr _
  have hu : u ∈ order hr := by
    apply monic hr P hp hd (mul_mem hl hdm) _ hE
    repeat' first | assumption | exact ofNat_mem _ _ | apply add_mem | apply sub_mem |
      apply mul_mem | apply pow_mem
  obtain ⟨w,hw,hw'⟩ := hd'
  let a : K := 2^n
  have ha : a ∈ order hr := scaled_mem hr _
  let z := w-a*d*u-74*a^2*d^2+2744*a^4*d^3+7+3*r+B-u*B
  have hz : z ∈ order hr := by
    unfold z
    repeat' first | assumption | exact ofNat_mem _ _ | apply add_mem | apply sub_mem |
      apply mul_mem | apply pow_mem
  have he : (u-B)^2=2*z := by
    rw [show l=2*a by exact pow_succ' _ _] at hE
    unfold z B
    linear_combination hE + hw' + (2+r)*hr
  obtain ⟨v,hv,hv'⟩ := half_root hr (sub_mem hu hB) hz he
  refine ⟨v,hv,?_⟩
  change y/x^2=l*(B+2*v)
  linear_combination hU + l*hv'

theorem all_close (hr : r^3=7) (P : PowerBasis ℚ K) (hp : P.gen=r)
    (hd : P.dim=3) : MarkNear hr := by
  intro n hn
  obtain ⟨x,y,p,hp',hx,_,d,hd',hD⟩ := marked_data hr P hp hd n hn
  obtain ⟨w,hw,hU⟩ := lift_y hr P hp hd p hx hd' hD
  have hh := integral_root hr
  exact ⟨x,y,p,hp',hx,d,w,hd'.mem (add_mem hh (pow_mem hh _)),hw,hD,hU⟩

theorem isolate_of_depth (hr : r^3=7) (P : PowerBasis ℚ K) (hp : P.gen=r)
    (hd : P.dim=3) (hbase : AllNear hr) : Isolation r hr :=
  isolate hr P hp hd hbase (all_close hr P hp hd) (all_far hr P hp hd)

end FctCubeSeven.C4.Dyadic

/-!
Rational points on the fourth quartic of Poonen, Schaefer and Stoll.
The degree three field trace separates all the binary residue families
on the elliptic quotient, with both places over two handled at once.
-/
namespace FctCubeSeven.C4

theorem complete {a b c:ℚ} (hn:a≠0 ∨ b≠0 ∨ c≠0) (h:Quartic 3 a b c=0) :
    KnownPoint 3 a b c := by
  classical
  apply with_cube_field
  intro K _ _ θ hθ P hp hd
  have hr := radical_cube θ hθ
  exact joint θ hθ P hp hd (Dyadic.isolate_of_depth hr P hp hd
    (Dyadic.all_near hr P hp hd)) hn h

end FctCubeSeven.C4

end

section

/- Primitive representatives of the projective quartics in
   Poonen, Schaefer and Stoll, Tables 2 and 3. Minimality after
   clearing denominators gives a single valid representative for
   all the local conditions, not a separate choice at each place. -/
namespace FctCubeSeven

def PrimitiveRep (x y z : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → (x : ZMod p) ≠ 0 ∨ (y : ZMod p) ≠ 0 ∨ (z : ZMod p) ≠ 0

private theorem clear_rat (x y z : ℚ) :
    ∃ a b c : ℤ, ∃ d : ℚ, d ≠ 0 ∧ x = d*a ∧ y = d*b ∧ z = d*c := by
  let D := (x.den:ℚ)*y.den*z.den
  have hd : D ≠ 0 := by
    dsimp only [D]
    exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr x.den_ne_zero)
      (Nat.cast_ne_zero.mpr y.den_ne_zero)) (Nat.cast_ne_zero.mpr z.den_ne_zero)
  refine ⟨x.num*y.den*z.den,y.num*x.den*z.den,z.num*x.den*y.den,D⁻¹,inv_ne_zero hd,?_⟩
  rw [eq_inv_mul_iff_mul_eq₀ hd,eq_inv_mul_iff_mul_eq₀ hd,eq_inv_mul_iff_mul_eq₀ hd]
  dsimp only [D]
  push_cast
  rw [← Rat.mul_den_eq_num, ← Rat.mul_den_eq_num, ← Rat.mul_den_eq_num]
  constructor
  · ring
  constructor <;> ring

theorem primitive_rep {x y z : ℚ} (hn : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    ∃ a b c : ℤ, ∃ d : ℚ, d ≠ 0 ∧ x = d*a ∧ y = d*b ∧ z = d*c ∧ PrimitiveRep a b c := by
  classical
  let P (n : ℕ) := ∃ a b c : ℤ, ∃ d : ℚ, d ≠ 0 ∧ x = d*a ∧ y = d*b ∧
    z = d*c ∧ n = a.natAbs+b.natAbs+c.natAbs
  have ex : ∃ n, P n := by
    obtain ⟨a,b,c,d,hd,hx,hy,hz⟩ := clear_rat x y z
    exact ⟨_,a,b,c,d,hd,hx,hy,hz,rfl⟩
  obtain ⟨a,b,c,d,hd,hx,hy,hz,hm⟩ := Nat.find_spec ex
  refine ⟨a,b,c,d,hd,hx,hy,hz,?_⟩
  intro p hp
  by_contra! bad
  obtain ⟨u,hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp bad.1
  obtain ⟨v,hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp bad.2.1
  obtain ⟨w,hw⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp bad.2.2
  have hl : Nat.find ex ≤ u.natAbs+v.natAbs+w.natAbs := by
    apply Nat.find_min' ex
    refine ⟨u,v,w,d*p,mul_ne_zero hd (Nat.cast_ne_zero.mpr hp.ne_zero),?_,?_,?_,rfl⟩
    · rw [hx,hu,Int.cast_mul,Int.cast_natCast,mul_assoc]
    · rw [hy,hv,Int.cast_mul,Int.cast_natCast,mul_assoc]
    · rw [hz,hw,Int.cast_mul,Int.cast_natCast,mul_assoc]
  have ho : 0 < u.natAbs+v.natAbs+w.natAbs := by
    by_contra! hh
    have hu0 : u = 0 := by omega
    have hv0 : v = 0 := by omega
    have hw0 : w = 0 := by omega
    simp [hx,hy,hz,hu,hv,hw,hu0,hv0,hw0] at hn
  rw [hm,hu,hv,hw,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,
    ← Nat.mul_add, ← Nat.mul_add] at hl
  exact (not_lt_of_ge hl) (by simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt ho)

theorem quartic_scale (i : Fin 10) (r x y z : ℚ) :
    Quartic i (r*x) (r*y) (r*z) = r^4*Quartic i x y z := by
  unfold Quartic
  split <;> ring

theorem integral_twist {i : Fin 10} {x y z : ℚ} (hn : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0)
    (hf : Quartic i x y z = 0) :
    ∃ a b c : ℤ, ∃ d : ℚ, d ≠ 0 ∧ x = d*a ∧ y = d*b ∧ z = d*c ∧
      PrimitiveRep a b c ∧ Quartic i a b c = 0 ∧ TwistJ i x y z = TwistJ i a b c := by
  obtain ⟨a,b,c,d,hd,hx,hy,hz,hp⟩ := primitive_rep hn
  refine ⟨a,b,c,d,hd,hx,hy,hz,hp,?_,?_⟩
  · rw [hx,hy,hz,quartic_scale] at hf
    exact (mul_eq_zero.mp hf).resolve_left (pow_ne_zero _ hd)
  rw [hx,hy,hz,TwistJ_scale _ hd]

end FctCubeSeven

end
