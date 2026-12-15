import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect

/- Arithmetic port of Anon16Fermat5p13 A010 at f3ac09af5d4b to exponent seventeen. -/

/- Adapted from Anon16Fermat5p11.Part010 by bangbangcow. -/
/-! Signed norms and the resultant identity over the rational numbers. -/
noncomputable section
namespace F517Norm
open Polynomial


theorem resultant_prod {P : ℚ[X]} (hp : P.Monic) (Q : ℚ[X]) {n : ℕ}
    (hq : Q.natDegree ≤ n) :
    algebraMap ℚ (AlgebraicClosure ℚ) (resultant P Q P.natDegree n) =
      ((P.aroots (AlgebraicClosure ℚ)).map (fun z => aeval z Q)).prod := by
  let ι := algebraMap ℚ (AlgebraicClosure ℚ)
  have he := resultant_eq_prod_eval (P.map ι) (Q.map ι) n (natDegree_map_le.trans hq)
    (IsAlgClosed.splits _)
  rw [hp.natDegree_map,resultant_map_map,(hp.map ι).leadingCoeff,one_pow,one_mul] at he
  simpa only [ι,aroots_def,eval_map_algebraMap] using he

theorem norm_resultant {f : ℚ[X]} [Fact (Irreducible f)] (hf : f.Monic) (A : ℚ[X]) {n : ℕ} (ha : A.natDegree ≤ n) :
    Algebra.norm ℚ (AdjoinRoot.mk f A) = resultant f A f.natDegree n := by
  classical
  let pb := AdjoinRoot.powerBasis hf.ne_zero
  let _ : FiniteDimensional ℚ (AdjoinRoot f) := pb.finite
  have he : minpoly ℚ pb.gen = f := by
    rw [show pb.gen = AdjoinRoot.root f from AdjoinRoot.powerBasis_gen _]
    have h := AdjoinRoot.minpoly_root hf.ne_zero
    rw [hf.leadingCoeff,inv_one,C_1,mul_one] at h
    exact h
  apply (algebraMap ℚ (AlgebraicClosure ℚ)).injective
  rw [Algebra.norm_eq_prod_embeddings,resultant_prod hf _ ha]
  let e : (AdjoinRoot f →ₐ[ℚ] (AlgebraicClosure ℚ)) ≃ {z // z ∈ (minpoly ℚ pb.gen).aroots (AlgebraicClosure ℚ)} := pb.liftEquiv'
  rw [Fintype.prod_equiv e (fun σ => σ (AdjoinRoot.mk f A)) (fun z => aeval z.val A) ?_]
  · rw [Finset.prod_mem_multiset _ _ (fun z => aeval z A) (by intro z; rfl),
      Finset.prod_eq_multiset_prod,Multiset.toFinset_val,he,Multiset.dedup_eq_self.mpr]
    exact nodup_roots (Fact.out : Irreducible f).separable.map
  · intro σ
    rw [show (e σ).val = σ pb.gen from pb.liftEquiv'_apply_coe _,
      aeval_algHom_apply,show pb.gen = AdjoinRoot.root f from AdjoinRoot.powerBasis_gen _]
    exact congrArg σ (AdjoinRoot.aeval_eq A).symm

theorem resultant_square {f A V : ℚ[X]} (ha : A.Monic) (hv : A ∣ f - V^2) :
    resultant A f = (resultant A V)^2 := by
  apply (algebraMap ℚ (AlgebraicClosure ℚ)).injective
  rw [map_pow,resultant_prod ha _ le_rfl,resultant_prod ha _ le_rfl,←Multiset.prod_map_pow]
  congr 1
  apply Multiset.map_congr rfl
  intro z hz
  have hzero : aeval z A = 0 := by
    rw [aroots_def,mem_roots (ha.map _).ne_zero,IsRoot.def,eval_map_algebraMap] at hz
    exact hz
  obtain ⟨W,hw⟩ := hv
  have hm := congrArg (aeval z) hw
  rw [map_sub,map_pow,map_mul,hzero,zero_mul] at hm
  exact sub_eq_zero.mp hm

theorem signed_norm_square {f : ℚ[X]} [Fact (Irreducible f)] (hf : f.Monic)
    {A V : ℚ[X]} (ha : A.Monic) (hv : A ∣ f - V^2) :
    IsSquare (Algebra.norm ℚ (AdjoinRoot.mk f ((-1)^A.natDegree*A))) := by
  have hd : (C ((-1:ℚ)^A.natDegree)*A).natDegree ≤ A.natDegree := natDegree_C_mul_le _ _
  rw [show ((-1:ℚ[X])^A.natDegree*A)=C ((-1:ℚ)^A.natDegree)*A by
    rw [map_pow,map_neg,map_one],norm_resultant hf _ hd,resultant_C_mul_right,
    resultant_comm f A,← pow_mul,Nat.mul_comm A.natDegree,←mul_assoc,←sq,←pow_mul,
    mul_comm _ 2,pow_mul,neg_one_sq,one_pow,one_mul,resultant_square ha hv]
  exact ⟨_,sq _⟩

end F517Norm
