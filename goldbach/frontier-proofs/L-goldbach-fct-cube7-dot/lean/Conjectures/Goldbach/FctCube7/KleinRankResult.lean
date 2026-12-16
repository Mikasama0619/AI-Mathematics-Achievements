import Conjectures.Goldbach.FctCube7.ReductionRank
import Conjectures.Goldbach.FctCube7.ReductionIndex

/-!
A relation involving four rational points and an origin.  The
coordinates used at all auxiliary primes are the same signed word
of points, so the resulting congruences concern the very same four
integers.
-/
namespace FctCubeSeven.C5.Realization
open Matrix NumberField FctCubeSeven.Octic FctCubeSeven.Octic.Flex KleinTensor
open Cyclic Cyclic.Family Cyclic.Special KleinDiv.Fibre
open scoped Classical
noncomputable section

section
variable {K k L : Type} [Field K] [NumberField K]
    [Field k] [CharZero k] [IsAlgClosure ℚ k]
    [NormedField L] [CharZero L] [NormedAlgebra ℚ_[2] L] [IsAlgClosure ℚ_[2] L]
    [IsUltrametricDist L] {θ : 𝓞 K} {ζ : k}

set_option maxHeartbeats 1600000 in
theorem rank_witness (hθ : Octic.Rel θ) (P : PowerBasis ℚ K) (hp : P.gen=(θ:K))
    (hd : P.dim=8) (hz : IsPrimitiveRoot ζ 7) (φ : k →ₐ[ℚ] L) :
    ∃ (N : Pull.M k) (σ : (K →ₐ[ℚ] k) ≃ Idx), Geometry θ ζ N σ ∧
      ∃ s : ∀ g : Gal(k/ℚ), Motion ζ g (Passport.move N g),
        Finite ((globalGroup s) ⧸ (nsmulAddMonoidHom (α:=globalGroup s) 2).range) ∧
        Nat.card (ModN (globalGroup s) 2)≤8 := by
  let : IsAlgClosed k := IsAlgClosure.isAlgClosed ℚ
  let : IsAlgClosed L := IsAlgClosure.isAlgClosed ℚ_[2]
  have hz' := hz.map_of_injective φ.injective
  obtain ⟨N,σ,τ,hg,hl,hc⟩ := simultaneous hθ P hp hd hz φ
  let s := fun g : Gal(k/ℚ) => Classical.choice (hg.has_motion hz g)
  let t := fun g : Gal(L/ℚ_[2]) => Classical.choice (hl.has_motion hz' (restrictionQ g))
  have hv : Above (N.map φ *ᵥ Pull.incl record5.anchor) (97336/81:L) := by
    rw [anchor_eq]
    exact hl.base
  have hor : ∀ i l, ∃ g, (t g).label i=l :=
    single_orbit (τ:=τ) (p:=fun g => (t g).label) hθ P hp hd
      (fun g => hl.local_action hz' g (t g))
  obtain ⟨hf,ha⟩ := KleinTangent.Deep.local_index hz' hl.base_ok.2 _ hv t hor
    (localGroup t) (fun _ => Iff.rfl)
  exact ⟨N,σ,hg,s,hg.control hl hc hz hθ P hp hd s t hf ha⟩

end

theorem primitive_relation {R : Prop}
    (o p A B C : V0)
    (hs : ∀ v : V0, v=o ∨ v=p ∨ v=A ∨ v=B ∨ v=C →
      Two.F (v 0) (v 1) (v 2)=0 ∧ v≠0)
    (use_relation : ∀ {k : Type} [Field k] [CharZero k] [IsAlgClosure ℚ k],
      ∀ (ζ : k) (N : Pull.M k), IsPrimitiveRoot ζ 7 → Pull.Compatible 4 N 1 → N.det≠0 →
        Above (N *ᵥ Pull.incl record5.anchor) (97336/81:k) →
        ∀ m x y z:ℤ, ¬(2∣m ∧ 2∣x ∧ 2∣y ∧ 2∣z) → ¬(7∣m ∧ 7∣x ∧ 7∣y ∧ 7∣z) →
          periods ζ (push (fun Q=>N *ᵥ Pull.incl Q) (marks o p A B C m x y z))=0 → R) : R := by
  apply Octic.with_field
  intro K _ _ θ hθ P hp hd
  apply with_dyadic
  intro k _ _ _ L _ _ _ _ _ ζ hz φ
  obtain ⟨N,σ,hg,s,hfin,h8⟩ := rank_witness hθ P hp hd hz φ
  obtain ⟨m,x,y,z,h₂,h₇,h⟩ := hg.primitive_marks hz hθ P hp s hfin h8 o p A B C hs
  refine use_relation ζ N hz hg.base_ok.1 hg.base_ok.2 ?_ m x y z h₂ h₇ h
  rw [anchor_eq]
  exact hg.base

end
end FctCubeSeven.C5.Realization
