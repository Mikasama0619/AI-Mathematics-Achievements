import Conjectures.Goldbach.FctCube7.C9DyadicBase
import Conjectures.Goldbach.FctCube7.Pack0026

/-! The original C9 power basis maps into the explicit degree-eight
dyadic field. The induced comparison uses every global embedding. -/
namespace FctCubeSeven.C9.Dyadic

open Polynomial NumberField C5.Octic.Row
noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

variable {K : Type} [Field K] [NumberField K]

theorem all_labels (θ : 𝓞 K) (hθ : θ^8=value θ (Smooth.original 2))
    (P : PowerBasis ℚ K) (hp : P.gen=(θ:K)) (hd : P.dim=8)
    (L : Type) [Field L] [CharZero L] [Algebra ℚ_[2] L] [IsAlgClosure ℚ_[2] L] :
    Function.Bijective (fun σ : LocalField →ₐ[ℚ_[2]] L =>
      (σ.toRingHom.comp (globalEmbedding θ hθ P hp).toRingHom).toRatAlgHom) := by
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed ℚ_[2]
  exact C5.Octic.restrict_bijective θ P hp hd (globalEmbedding θ hθ P hp).toRingHom
    dyadicBasis (basis_gen.trans (globalEmbedding_gen θ hθ P hp).symm) basis_dim

theorem label_transitive (θ : 𝓞 K) (hθ : θ^8=value θ (Smooth.original 2))
    (P : PowerBasis ℚ K) (hp : P.gen=(θ:K)) (hd : P.dim=8)
    (L : Type) [Field L] [CharZero L] [Algebra ℚ_[2] L] [IsAlgClosure ℚ_[2] L]
    (s t : K →ₐ[ℚ] L) :
    ∃ g : Gal(L/ℚ_[2]), (g.toRingHom.comp s.toRingHom).toRatAlgHom=t := by
  obtain ⟨σ,rfl⟩ := (all_labels θ hθ P hp hd L).2 s
  obtain ⟨τ,rfl⟩ := (all_labels θ hθ P hp hd L).2 t
  obtain ⟨g,rfl⟩ := C5.Octic.conjugate_emb σ τ
  exact ⟨g,rfl⟩

end
end FctCubeSeven.C9.Dyadic
