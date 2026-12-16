import Conjectures.Goldbach.FctCube7.OcticSlope
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.Tactic.FieldSimp

/- Source: the X₀(7) quotient in Poonen, Schaefer and Stoll, sections 5
   and 6. We compute its power discriminant by the derivative identity
   and one quadratic resultant. The norm and resultant comparison follows
   Mathlib RingTheory.Norm.Basic, norm_eq_prod_embeddings_gen. -/

noncomputable section
namespace FctCubeSeven.Octic
open Polynomial

def B : ℚ[X] := X ^ 2 + 5 * X + 1
def D : ℚ[X] := X ^ 2 + 13 * X + 49
def A : ℚ[X] := X ^ 4 + 14 * X ^ 3 + 63 * X ^ 2 + 70 * X - 7

theorem poly_eq (j : ℚ) : poly j = C (-j) * X + B * (D * B ^ 2) := by
  simp only [poly, num, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add,
    Polynomial.map_X, Polynomial.map_ofNat, Polynomial.map_one, ← C_mul_X_pow_eq_monomial,
    pow_one, B, D]
  ring

theorem quadratic_resultant (j : ℚ) : (poly j).resultant B 8 2 = j ^ 2 := by
  have hB : B.natDegree = 2 := by unfold B; compute_degree!
  have hM : B.Monic := by unfold B; monicity!
  have h2 : B.coeff 2 = 1 := hB ▸ hM.coeff_natDegree
  have h0 : B.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero]; simp [B]
  have h6 : (D * B ^ 2).natDegree + 2 ≤ 8 := by
    have hD : D.natDegree = 2 := by unfold D; compute_degree!
    have h := natDegree_mul_le (p := D) (q := B ^ 2)
    rw [natDegree_pow, hB, hD] at h
    omega
  have hX : (X : ℚ[X]).resultant B 1 2 = 1 := by
    have hx := resultant_X_pow_left B 1 2 hB.le
    rw [show (X : ℚ[X]) ^ 1 = X from pow_one _, h0, one_pow] at hx
    exact hx
  rw [poly_eq, resultant_add_mul_left _ _ _ _ _ h6 hB.le, resultant_C_mul_left,
    resultant_add_left_deg _ _ 1 2 7 (by simp), h2, hX]
  ring

theorem derivative_identity (j : ℚ) :
    X * (poly j).derivative = poly j + 7 * B ^ 2 * A := by
  rw [poly_eq]
  simp only [D, B, A, derivative_add, derivative_mul, derivative_pow, derivative_ofNat,
    derivative_C, derivative_X, derivative_one]
  norm_num
  rw [map_ofNat]
  ring

theorem square_identity (j : ℚ) :
    A ^ 2 = poly j + C (j - 1728) * X := by
  rw [poly_eq, map_sub, map_ofNat, map_neg]
  unfold A B D
  ring

variable {K : Type} [Field K] [NumberField K]

theorem norm_resultant (P : PowerBasis ℚ K) (g : ℚ[X]) :
    Algebra.norm ℚ (aeval P.gen g) = (minpoly ℚ P.gen).resultant g := by
  classical
  let E := AlgebraicClosure ℚ
  let φ := algebraMap ℚ E
  let f := minpoly ℚ P.gen
  have hf : (f.map φ).Monic := (minpoly.monic P.isIntegral_gen).map φ
  have hn : ((f.map φ).roots).Nodup :=
    nodup_roots (Polynomial.Separable.map (Algebra.IsSeparable.isSeparable ℚ P.gen))
  apply φ.injective
  have hr := resultant_eq_prod_eval (f.map φ) (g.map φ) _ le_rfl (IsAlgClosed.splits _)
  rw [resultant_map_map, natDegree_map_eq_of_injective φ.injective,
    natDegree_map_eq_of_injective φ.injective, hf.leadingCoeff, one_pow, one_mul] at hr
  refine Eq.trans ?_ hr.symm
  rw [Algebra.norm_eq_prod_embeddings ℚ E]
  rw [Fintype.prod_equiv P.liftEquiv' (fun σ : K →ₐ[ℚ] E => σ (aeval P.gen g))
    (fun y => (g.map φ).eval y.val) ?_]
  · rw [Finset.prod_mem_multiset, Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
      Multiset.dedup_eq_self.mpr hn]
    intro y
    rfl
  · intro σ
    rw [PowerBasis.liftEquiv'_apply_coe, eval_map_algebraMap, aeval_algHom_apply]

set_option maxHeartbeats 1200000 in
theorem power_discriminant (P : PowerBasis ℚ K) {j : ℚ}
    (hm : minpoly ℚ P.gen = poly j) :
    (Algebra.discr ℚ P.basis) ^ 2 = (7 ^ 7 * j ^ 4 * (j - 1728) ^ 4) ^ 2 := by
  have hd : P.dim = 8 := by rw [← P.natDegree_minpoly, hm, degree_eight]
  have hf := P.finrank.trans hd
  have h0 : aeval P.gen (poly j) = 0 := hm ▸ minpoly.aeval ℚ P.gen
  have hn : Algebra.norm ℚ P.gen = 49 := by
    rw [Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly P, hm, hd,
      coeff_zero_eq_eval_zero, poly_eq]
    norm_num [B, D]
  have hB : Algebra.norm ℚ (aeval P.gen B) = j ^ 2 := by
    rw [norm_resultant, hm, degree_eight, show B.natDegree = 2 by unfold B; compute_degree!]
    exact quadratic_resultant j
  have ha := congrArg (aeval P.gen) (square_identity j)
  rw [map_pow, map_add, h0, zero_add, map_mul, aeval_C, aeval_X] at ha
  have hA := congrArg (Algebra.norm ℚ) ha
  rw [map_pow, map_mul, Algebra.norm_algebraMap, hf, hn] at hA
  have he := congrArg (aeval P.gen) (derivative_identity j)
  rw [map_mul, aeval_X, map_add, h0, zero_add, map_mul, map_mul, map_ofNat, map_pow] at he
  have hv := congrArg (Algebra.norm ℚ) he
  have h7 : Algebra.norm ℚ (7 : K) = 7 ^ 8 := by
    simpa only [hf, Nat.cast_ofNat] using (Algebra.norm_natCast (R := ℚ) (S := K) 7)
  rw [map_mul, hn, map_mul, map_mul, h7, map_pow, hB] at hv
  rw [Algebra.discr_powerBasis_eq_norm ℚ P, hm, hf]
  have hh := congrArg (fun q : ℚ => q ^ 2) hv
  rw [mul_pow, mul_pow, hA] at hh
  linear_combination hh / 2401

end FctCubeSeven.Octic
end
