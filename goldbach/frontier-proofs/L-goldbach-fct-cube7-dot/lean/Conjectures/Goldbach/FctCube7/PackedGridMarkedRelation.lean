import Conjectures.Goldbach.FctCube7.PackedJointGrid
import Conjectures.Goldbach.FctCube7.PackedJointOddBase

section JoinGridMarkedRelation

/-! The fixed-period index yields a primitive relation on every marked
lane. No local row is assumed in this step. -/
namespace FctCubeSeven.GridFrames
open Matrix NumberField Octic Octic.Flex Cyclic Cyclic.Family Cyclic.Special KleinTensor
open KleinDiv.Fibre Smooth.OddFrame
open scoped Classical
noncomputable section

private theorem lift_prim_ne {k : Type} [Field k] [CharZero k] (w : Pull.V ℤ)
    (hp : PrimitiveRep (w 0) (w 1) (w 2)) :
    (Pull.incl (castVec ℚ w) : Pull.V k) ≠ 0 := by
  intro he
  have h0 : (w 0:k)=0 := by simpa [castVec,Pull.incl] using congrFun he 0
  have h1 : (w 1:k)=0 := by simpa [castVec,Pull.incl] using congrFun he 1
  have h2 : (w 2:k)=0 := by simpa [castVec,Pull.incl] using congrFun he 2
  norm_cast at h0 h1 h2
  have H := hp 2 (by decide)
  simp [h0,h1,h2] at H

variable {K k : Type} [Field K] [NumberField K] [Field k] [CharZero k]

private theorem primitive_valid (i : Fin 4) {t : k} {N : Pull.M k}
    (hN : (Marks.entry i).Represents t N) (w : Pull.V ℤ)
    (hp : PrimitiveRep (w 0) (w 1) (w 2))
    (hq : Quartic (Marks.curve i) (w 0) (w 1) (w 2)=0) :
    Clean (N *ᵥ Pull.incl (castVec ℚ w)) ∧ N *ᵥ Pull.incl (castVec ℚ w)≠0 := by
  constructor
  · have he := hN.compatible (Marks.entry_registered i) (castVec ℚ w)
    have hq' : Pull.fi (Marks.curve i) (castVec ℚ w)=0 := hq
    rw [hq',Rat.cast_zero,one_mul] at he
    exact he.symm
  intro hv
  have hh := congrArg (N⁻¹ *ᵥ ·) hv
  rw [mulVec_mulVec,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hN.unit),one_mulVec,mulVec_zero] at hh
  exact lift_prim_ne w hp hh

theorem relation_at_marks [IsAlgClosure ℚ k] (i : Fin 4) {ζ t : k} {N : Pull.M k}
    (hz : IsPrimitiveRoot ζ 7) (hN : (Marks.entry i).Represents t N)
    (s : ∀ σ:Gal(k/ℚ), Motion ζ σ (Passport.move N σ))
    (lab : (K →ₐ[ℚ] k) ≃ Idx)
    (ho : ∀ g:Gal(k/ℚ),∀ t,(s g).label (lab t)=lab (g.toAlgHom.comp t))
    (θ : 𝓞 K) (hθ : θ^8=C5.Octic.Row.value θ (Smooth.original i))
    (P : PowerBasis ℚ K) (hp : P.gen=(θ:K))
    (hfin : Finite ((fixedPeriods s) ⧸ (nsmulAddMonoidHom (α:=fixedPeriods s) 2).range))
    (h₂ : Nat.card (ModN (fixedPeriods s) 2)≤4)
    (w : Pull.V ℤ) (hprim : PrimitiveRep (w 0) (w 1) (w 2))
    (hq : Quartic (Marks.curve i) (w 0) (w 1) (w 2)=0) :
    ∃ a h b : ℤ, (¬3∣a ∨ ¬3∣h ∨ ¬3∣b) ∧ (¬7∣a ∨ ¬7∣h ∨ ¬7∣b) ∧
      GlobalRelation ζ N i (castVec ℚ w) (castVec ℚ (Marks.point i 0))
        (castVec ℚ (Marks.point i 1)) (castVec ℚ (Marks.point i 2)) a h b := by
  have hQ := primitive_valid i hN w hprim hq
  have hM (j : Fin 3) := primitive_valid i hN (Marks.point i j)
    (Marks.mark_primitive i j) (Marks.mark_quartic i j)
  refine primitive_global_relation hz hN.unit (Marks.entry i).anchor
    (hN.above (Marks.entry_registered i)) s lab ho i θ hθ P hp hfin h₂ (castVec ℚ w)
    (castVec ℚ (Marks.point i 0)) (castVec ℚ (Marks.point i 1)) (castVec ℚ (Marks.point i 2)) ?_
  intro v hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact hQ
  · exact hM 0
  · exact hM 1
  · exact hM 2

end
end FctCubeSeven.GridFrames

end JoinGridMarkedRelation
