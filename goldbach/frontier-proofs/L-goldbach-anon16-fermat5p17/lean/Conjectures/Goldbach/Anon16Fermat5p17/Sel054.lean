import Conjectures.Goldbach.Anon16Fermat5p17.Sel043
import Conjectures.Goldbach.Anon16Fermat5p17.Sel030

/- Source: adapted from Conjectures.Goldbach.Anon16Fermat5p13.A054 and Stoll section 8. -/

/- Adapted from Anon16Fermat5p11.Part054 by bangbangcow. -/
namespace Fermat517.NormCert
open NumberField
variable {K : Type*} [Field K] [NumberField K]

theorem norm_coefficient (pb : PowerBasis ℚ K) (hd : pb.dim = 17)
    (hx : pb.gen^17 = 2) (u : List ℤ) (hu : u.length ≤ 17)
    (hn : (List.range 17).all (newtonOk u) = true) :
    (coeff u 17 : ℚ) = - Algebra.norm ℚ (valAt pb.gen u) := by
  classical
  let x := fun s : K →ₐ[ℚ] ℂ => s (valAt pb.gen u)
  have ht : ∀ k : ℕ, (directTrace u k : ℂ) = ∑ s, x s ^ k := by
    intro k
    have hh := congrArg (algebraMap ℚ ℂ) (trace_eq pb hd hx u hu k)
    rw [map_intCast,trace_eq_sum_embeddings ℂ] at hh
    simpa only [map_pow,x] using hh
  have hc : Fintype.card (K →ₐ[ℚ] ℂ) = 17 := by rw [AlgHom.card,pb.finrank,hd]
  apply (algebraMap ℚ ℂ).injective
  rw [map_intCast,map_neg, Algebra.norm_eq_prod_embeddings ℚ ℂ]
  exact coeff_matches_prod hn x ht hc

theorem witness_norm (pb : PowerBasis ℚ K) (hd : pb.dim = 17)
    (b : 𝓞 K) (hgen : pb.gen = (b:K)) (hb : b^17 = 2)
    (u : ℕ × List ℤ) (hv : validNorm u = true) :
    0 < u.1 ∧ (Algebra.norm ℤ (valAt b u.2)).natAbs = u.1 := by
  simp only [validNorm,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hv
  have hx : pb.gen^17 = 2 := by
    rw [hgen, RingOfIntegers.coe_eq_algebraMap, ← map_pow,hb,map_ofNat]
  have hc := norm_coefficient pb hd hx u.2 hv.1.1.1.le hv.2
  have hn : coeff u.2 17 = - Algebra.norm ℤ (valAt b u.2) := by
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_neg,Algebra.coe_norm_int, RingOfIntegers.coe_eq_algebraMap, valAt_map]
    rw [hgen,RingOfIntegers.coe_eq_algebraMap] at hc
    exact hc
  rw [← hv.1.2,hn,Int.natAbs_neg]
  exact ⟨by rw [←Int.natAbs_neg, ←hn, hv.1.2]; exact hv.1.1.2, rfl⟩

end Fermat517.NormCert
