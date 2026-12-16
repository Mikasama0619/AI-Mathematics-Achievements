import Conjectures.Goldbach.FctCube7.C9DyadicOrder
import Conjectures.Goldbach.FctCube7.SmoothUnits

/-! The original C9 power basis maps into the explicit degree-eight
dyadic field. The induced comparison uses every global embedding. -/
namespace FctCubeSeven.C9.Dyadic

open Polynomial NumberField C5.Octic.Row
noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

variable {K : Type} [Field K] [NumberField K]

theorem uniformRoot_eq : uniformRoot^8=value uniformRoot octic := by
  have h := congrArg (algebraMap LocalOrder LocalField) gen_eq
  rw [map_pow,value_map] at h
  exact h

theorem global_minpoly (θ : 𝓞 K) (hθ : θ^8=value θ (Smooth.original 2))
    (P : PowerBasis ℚ K) (hp : P.gen=(θ:K)) :
    Smooth.form ℚ (Smooth.original 2)=minpoly ℚ P.gen := by
  apply minpoly.eq_of_irreducible_of_monic (Smooth.irreducible_form 2)
  · have h := congrArg (algebraMap (𝓞 K) K) hθ
    rw [map_pow,value_map] at h
    rw [Smooth.form_eval,hp,sub_eq_zero]
    exact h
  · exact Smooth.form_monic _ _

private theorem local_root (θ : 𝓞 K) (hθ : θ^8=value θ (Smooth.original 2))
    (P : PowerBasis ℚ K) (hp : P.gen=(θ:K)) :
    aeval uniformRoot (minpoly ℚ P.gen)=0 := by
  rw [←global_minpoly θ hθ P hp,Smooth.form_eval,sub_eq_zero]
  exact uniformRoot_eq

def globalEmbedding (θ : 𝓞 K) (hθ : θ^8=value θ (Smooth.original 2))
    (P : PowerBasis ℚ K) (hp : P.gen=(θ:K)) : K →ₐ[ℚ] LocalField :=
  P.lift uniformRoot (local_root θ hθ P hp)

theorem globalEmbedding_gen (θ : 𝓞 K) (hθ : θ^8=value θ (Smooth.original 2))
    (P : PowerBasis ℚ K) (hp : P.gen=(θ:K)) :
    globalEmbedding θ hθ P hp (θ:K)=uniformRoot := by
  show P.lift uniformRoot _ (θ:K)=uniformRoot
  rw [←hp,PowerBasis.lift_gen]


end
end FctCubeSeven.C9.Dyadic
