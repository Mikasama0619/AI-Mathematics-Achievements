import Conjectures.Goldbach.Anon16Fermat5p17.BRam
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.Analysis.Complex.Polynomial.Basic

/- Adapted from Goldbach Anon16Fermat5p13 BReal at f3ac09af5d4b. -/
noncomputable section
namespace F517Real
open NumberField
open scoped ComplexConjugate

set_option maxHeartbeats 2400000 in
private theorem real_root (t : ℂ)
    (ht : t^8-17*t^7+119*t^6-442*t^5+935*t^4-1122*t^3+714*t^2-204*t+17=0) : conj t = t := by
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq ((2-t)^2-4) (by decide : 0 < 2)
  let u := (2-t+v)/2
  have hu : u^2+(t-2)*u+1=0 := by
    unfold u
    linear_combination hv/4
  have h0 : u ≠ 0 := by intro he; rw [he] at hu; norm_num at hu
  have htu : t=2-u-u⁻¹ := by
    field_simp
    linear_combination hu
  have hpow : u^17=1 := by
    have he : u^17-1=(u-1)*u^8*
        (t^8-17*t^7+119*t^6-442*t^5+935*t^4-1122*t^3+714*t^2-204*t+17) := by
      rw [htu]
      field_simp
      ring
    rw [ht,mul_zero] at he
    exact sub_eq_zero.mp he
  have hn := Complex.norm_eq_one_of_pow_eq_one hpow (by decide)
  have hc : conj u=u⁻¹ := by
    apply mul_left_cancel₀ h0
    rw [Complex.mul_conj',hn,mul_inv_cancel₀ h0]
    norm_num
  rw [htu,map_sub,map_sub,map_ofNat,map_inv₀,hc,inv_inv]
  ring

theorem real_embed (φ : K →+* ℂ) : ComplexEmbedding.IsReal φ := by
  apply ComplexEmbedding.isReal_iff.mpr
  suffices (ComplexEmbedding.conjugate φ).toRatAlgHom = φ.toRatAlgHom from
    congrArg AlgHom.toRingHom this
  apply AdjoinRoot.algHom_ext
  apply real_root (φ L)
  simpa only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero] using congrArg φ L_eq

instance realK : IsTotallyReal K where
  isReal _ := InfinitePlace.isReal_iff.mpr (real_embed _)

end F517Real
