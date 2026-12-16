import Conjectures.Goldbach.FctCube7.C7DyadicOrder
import Conjectures.Goldbach.FctCube7.Pack0026

/-! The original C7 power basis maps into the explicit degree-eight
dyadic field. The induced comparison uses every global embedding. -/
namespace FctCubeSeven.C7.Dyadic

open Polynomial NumberField C5.Octic.Row
noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

variable {K : Type} [Field K] [NumberField K]

theorem uniformRoot_eq : uniformRoot^8=value uniformRoot octic := by
  have h := congrArg (algebraMap LocalOrder LocalField) gen_eq
  rw [map_pow,value_map] at h
  exact h

theorem global_minpoly (θ : 𝓞 K) (hθ : θ^8=value θ (Smooth.original 0))
    (P : PowerBasis ℚ K) (hp : P.gen=(θ:K)) :
    Smooth.form ℚ (Smooth.original 0)=minpoly ℚ P.gen := by
  apply minpoly.eq_of_irreducible_of_monic (Smooth.irreducible_form 0)
  · have h := congrArg (algebraMap (𝓞 K) K) hθ
    rw [map_pow,value_map] at h
    rw [Smooth.form_eval,hp,sub_eq_zero]
    exact h
  · exact Smooth.form_monic _ _

private theorem local_root (θ : 𝓞 K) (hθ : θ^8=value θ (Smooth.original 0))
    (P : PowerBasis ℚ K) (hp : P.gen=(θ:K)) :
    aeval uniformRoot (minpoly ℚ P.gen)=0 := by
  rw [←global_minpoly θ hθ P hp,Smooth.form_eval,sub_eq_zero]
  exact uniformRoot_eq

def globalEmbedding (θ : 𝓞 K) (hθ : θ^8=value θ (Smooth.original 0))
    (P : PowerBasis ℚ K) (hp : P.gen=(θ:K)) : K →ₐ[ℚ] LocalField :=
  P.lift uniformRoot (local_root θ hθ P hp)

theorem globalEmbedding_gen (θ : 𝓞 K) (hθ : θ^8=value θ (Smooth.original 0))
    (P : PowerBasis ℚ K) (hp : P.gen=(θ:K)) :
    globalEmbedding θ hθ P hp (θ:K)=uniformRoot := by
  show P.lift uniformRoot _ (θ:K)=uniformRoot
  rw [←hp,PowerBasis.lift_gen]

theorem all_labels (θ : 𝓞 K) (hθ : θ^8=value θ (Smooth.original 0))
    (P : PowerBasis ℚ K) (hp : P.gen=(θ:K)) (hd : P.dim=8)
    (L : Type) [Field L] [CharZero L] [Algebra ℚ_[2] L] [IsAlgClosure ℚ_[2] L] :
    Function.Bijective (fun σ : LocalField →ₐ[ℚ_[2]] L =>
      (σ.toRingHom.comp (globalEmbedding θ hθ P hp).toRingHom).toRatAlgHom) := by
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed ℚ_[2]
  exact C5.Octic.restrict_bijective θ P hp hd (globalEmbedding θ hθ P hp).toRingHom
    dyadicBasis (basis_gen.trans (globalEmbedding_gen θ hθ P hp).symm) basis_dim

theorem label_transitive (θ : 𝓞 K) (hθ : θ^8=value θ (Smooth.original 0))
    (P : PowerBasis ℚ K) (hp : P.gen=(θ:K)) (hd : P.dim=8)
    (L : Type) [Field L] [CharZero L] [Algebra ℚ_[2] L] [IsAlgClosure ℚ_[2] L]
    (s t : K →ₐ[ℚ] L) :
    ∃ g : Gal(L/ℚ_[2]), (g.toRingHom.comp s.toRingHom).toRatAlgHom=t := by
  obtain ⟨σ,rfl⟩ := (all_labels θ hθ P hp hd L).2 s
  obtain ⟨τ,rfl⟩ := (all_labels θ hθ P hp hd L).2 t
  obtain ⟨g,rfl⟩ := C5.Octic.conjugate_emb σ τ
  exact ⟨g,rfl⟩

end
end FctCubeSeven.C7.Dyadic
