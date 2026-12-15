import Conjectures.Goldbach.Anon16Fermat5p17.Sel029
import Conjectures.Goldbach.Anon16Fermat5p17.Sel063
import Conjectures.Goldbach.Anon16Fermat5p17.Sel010

/- Arithmetic port of Anon16Fermat5p13 A071 at f3ac09af5d4b to exponent seventeen. -/

/- Adapted from Anon16Fermat5p11.Part071 by bangbangcow. -/
namespace F517Good
open NumberField Polynomial IsDedekindDomain Fermat517.NormCert
open scoped NumberField
noncomputable section

variable {F : ℚ[X]} [Fact (Irreducible F)]

theorem c17_parity_except_five (hf : F = X^17-C (-(5^17/4))) {A V : ℚ[X]} (ha : A.Monic)
    (hp : A ∣ F - V^2) (v : HeightOneSpectrum (𝓞 (AdjoinRoot F)))
    (hv : (5:𝓞 (AdjoinRoot F)) ∉ v.asIdeal) :
    ∃ z : AdjoinRoot F, v.valuation (AdjoinRoot F) (AdjoinRoot.mk F ((-1)^A.natDegree*A)) =
      v.valuation (AdjoinRoot F) z ^ 2 := by
  let K := AdjoinRoot F
  by_cases h : (170:𝓞 K) ∈ v.asIdeal
  · have hm : F.Monic := by rw [hf]; monicity!
    have hd : Module.finrank ℚ K = 17 := by
      have hdeg : F.natDegree = 17 := by rw [hf,natDegree_X_pow_sub_C]
      exact (AdjoinRoot.powerBasis hm.ne_zero).finrank.trans
        ((AdjoinRoot.powerBasis_dim hm.ne_zero).trans hdeg)
    have hn := F517Norm.signed_norm_square hm ha hp
    have hβ := twist_to_pure (twist_equality hf)
    let b : 𝓞 K := ⟨_,integral_generator hβ⟩
    have hb : b^17 = 2 := by
      apply RingOfIntegers.ext
      rw [RingOfIntegers.coe_eq_algebraMap,RingOfIntegers.coe_eq_algebraMap,map_pow,map_ofNat]
      exact hβ
    rw [show (170:𝓞 K) = 2*(5*17) by ring] at h
    rcases v.isPrime.mem_or_mem h with h2|hrest
    · have h2a : Associated (b^17) (↑(2:ℕ):𝓞 K) := by rw [hb,Nat.cast_ofNat]
      exact (witness_uniformizer hd (by decide : Nat.Prime 2) h2a).parity v h2 _ hn
    rcases v.isPrime.mem_or_mem hrest with h5|h17
    · exact (hv h5).elim
    · exact (witness_uniformizer hd (by decide : Nat.Prime 17)
        (uniformizer_seventeen hb)).parity v h17 _ hn
  · exact c17_good hf ha hp v h
end
end F517Good
