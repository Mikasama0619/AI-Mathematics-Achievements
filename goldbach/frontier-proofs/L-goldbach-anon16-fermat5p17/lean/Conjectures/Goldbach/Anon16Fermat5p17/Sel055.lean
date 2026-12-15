import Conjectures.Goldbach.Anon16Fermat5p17.Sel033
import Mathlib.Tactic.FieldSimp

/- Arithmetic port of Anon16Fermat5p13 A055 at f3ac09af5d4b to exponent seventeen. -/

/- Adapted from Anon16Fermat5p11.Part055 by bangbangcow. -/
namespace Fermat517.NormCert
open NumberField Polynomial
variable {K : Type*} [Field K] [NumberField K]

theorem has_power_basis (hd : Module.finrank ℚ K = 17) {x : K} (hx : x^17=2) :
    ∃ pb : PowerBasis ℚ K, pb.dim = 17 ∧ pb.gen = x := by
  have hr : genBasis.gen ^ 17 = 2 := by
    rw [genBasis,AdjoinRoot.powerBasis_gen,root_pow]
  have hh : aeval x (minpoly ℚ genBasis.gen) = 0 := by
    rw [pb_minpoly genBasis genBasis_dim hr,map_sub,map_pow,aeval_X,hx,aeval_C,
      map_ofNat,sub_self]
  let f := genBasis.lift x hh
  have hfd : Module.finrank ℚ (AdjoinRoot binomial) = Module.finrank ℚ K := by
    rw [genBasis.finrank,genBasis_dim,hd]
  have hi : Function.Injective f := f.toRingHom.injective
  have hs : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfd
      (f:=f.toLinearMap)).mp hi
  let e := AlgEquiv.ofBijective f ⟨hi,hs⟩
  refine ⟨genBasis.map e, (genBasis.map_dim e).trans genBasis_dim, ?_⟩
  rw [PowerBasis.map_gen]
  change f genBasis.gen = x
  exact genBasis.lift_gen x hh

theorem twist_to_pure {x : K} (hx : x^17 = -(5^17/4)) :
    (2 * x^8 / 5^8)^17 = 2 := by
  rw [div_pow,mul_pow,←pow_mul,mul_comm 8 17,pow_mul,hx]
  norm_num

theorem pure_to_twist {b : K} (hb : b^17 = 2) : (-5 / b^2)^17 = -(5^17/4) := by
  rw [div_pow,←pow_mul,mul_comm 2 17,pow_mul,hb]
  norm_num

theorem twist_roundtrip {x : K} (hx : x^17 = -(5^17/4)) :
    -5 / (2 * x^8 / 5^8)^2 = x := by
  have hx0 : x ≠ 0 := by intro h; rw [h,zero_pow (by decide : 17 ≠ 0)] at hx; norm_num at hx
  field_simp
  linear_combination -4*hx

end Fermat517.NormCert
