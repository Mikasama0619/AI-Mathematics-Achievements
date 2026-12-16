import Conjectures.Goldbach.FctCube7.SepticField
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
Specialization of the pure septic at each seventh root of two modulo
631. The discriminant kills the index of the power order, and 94 times
that discriminant is one in the residue field. Thus the map on the
power order extends to every algebraic integer without an integral
basis computation.
-/
namespace FctCubeSeven.Septic631

open NumberField Polynomial

variable {K : Type} [Field K] [NumberField K]

set_option maxHeartbeats 1200000 in
noncomputable def septic_eval (θ : 𝓞 K) (hθ : θ^7 = 2) (P : PowerBasis ℚ K)
    (hP : P.gen = (θ : K)) (hd : P.dim = 7) (r : ZMod 631) (hr : r^7 = 2) :
    {f : 𝓞 K →+* ZMod 631 // f θ = r} := by
  have hint : IsIntegral ℤ P.gen := by
    rw [hP]
    exact θ.2
  let A := Algebra.adjoin ℤ ({P.gen} : Set K)
  let B : PowerBasis ℤ A := Algebra.adjoin.powerBasis' hint
  have hB : (B.gen : K) = P.gen := by
    dsimp only [B]
    rw [Algebra.adjoin.powerBasis'_gen]
  have hm : minpoly ℤ B.gen = X^7 - C 2 := by
    have hinj : Function.Injective (algebraMap A K) := Subtype.val_injective
    rw [← minpoly.algebraMap_eq hinj]
    change minpoly ℤ (B.gen : K) = X^7 - C 2
    rw [hB]
    apply Polynomial.map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
    rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint, septic_minpoly θ hθ P hP,
      Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, map_ofNat, map_ofNat, map_ofNat]
  have hroot : aeval r (minpoly ℤ B.gen) = 0 := by
    rw [hm, map_sub, map_pow, aeval_X, aeval_C, hr, map_ofNat, sub_self]
  let φ : A →ₐ[ℤ] ZMod 631 := B.lift r hroot
  have hφ : φ B.gen = r := B.lift_gen r hroot
  let M : A := 94 * (-52706752)
  have hM : φ M = 1 := by
    dsimp only [M]
    rw [map_mul, map_neg, map_ofNat, map_ofNat]
    decide +kernel
  have hmem (x : 𝓞 K) : (M : K) * (x : K) ∈ A := by
    have hh := Algebra.discr_mul_isIntegral_mem_adjoin ℚ hint (show IsIntegral ℤ (x : K) from x.2)
    rw [power_discr θ hθ P hP hd, Algebra.smul_def, map_neg, map_ofNat] at hh
    have hm' : (M : K) = 94 * (-52706752) := by
      change algebraMap A K M = _
      dsimp only [M]
      rw [map_mul, map_neg, map_ofNat, map_ofNat]
    rw [hm', mul_assoc]
    exact A.mul_mem (show (94 : K) ∈ A by simpa only [Nat.cast_ofNat] using A.natCast_mem 94) hh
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
  let f : 𝓞 K →+* ZMod 631 :=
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

end FctCubeSeven.Septic631
