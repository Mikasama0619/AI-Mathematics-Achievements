import Conjectures.Goldbach.FctCube7.C10DyadicActualPolysDraft
import Conjectures.Goldbach.FctCube7.Pack0025
import Conjectures.Goldbach.FctCube7.Pack0046

/-! The exact C10 arithmetic and local divisors force the C10 period
quotient to have order at most four, retaining the odd sign ambiguity. -/
namespace FctCubeSeven.GridFrames.C10Dyadic

open NumberField Polynomial IntermediateField Octic Octic.Pull
open Cyclic Cyclic.Special KleinDiv.Fibre KleinTensor C5.Realization
open scoped Classical BigOperators

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

variable {K k L:Type} [Field K] [NumberField K] [Field k] [CharZero k]
    [IsAlgClosed k] [IsAlgClosure ℚ k] [NormedField L] [CharZero L]
    [NormedAlgebra ℚ_[2] L] [IsUltrametricDist L] [IsAlgClosure ℚ_[2] L] [IsAlgClosed L]
    {θ:𝓞 K} {ζ:k} {φ:k→ₐ[ℚ]L}

def divisorAt (m:C10Pair θ ζ φ) (b:Bool) (z:ℤ_[2]) : Divisor L :=
  relativeSource (m.N.map φ) (sourcePoint b z) base

theorem c10_sep (m:C10Pair θ ζ φ) (hz:IsPrimitiveRoot ζ 7)
    (hθ:θ^8=C5.Octic.Row.value θ (Smooth.original 3))
    (P:PowerBasis ℚ K) (hp:P.gen=(θ:K))
    (z₁ z₂:ℤ_[2]) (hz₁:(f 1).aeval z₁=0) (hz₂:(f 2).aeval z₂=0)
    (hM₁:modData z₁=pointSeed false) (hM₂:modData z₂=pointSeed true)
    (x:K) (q:ℚ) (e:Fin 4→Bool) (z:K) (hx:x≠0) (hq:q≠0) (he0:e 0=false)
    (hxe:x=(q:K)*(∏ j,if e j then Smooth.unitVal 3 θ hθ j else 1)*z^2)
    (b c:Bool) (hLift:ProductLift (φ ζ) m.loc (divisorAt m false z₁) (divisorAt m true z₂) x b c) :
    b=false ∧ c=false ∧ ∀ j,e j=false := by
  obtain ⟨Z,_,_,heZ,hG⟩ := hLift
  refine actual_separation m.loc hθ P hp (pointPoly false z₁) (pointPoly true z₂)
    (point_poly_mod false hM₁) (point_poly_mod true hM₂) x q e z hx hq he0 hxe b c Z ?_ hG
  intro s t hst
  obtain ⟨_,_,_,_,hOne⟩ := local_source m hz false z₁ hz₁
  obtain ⟨_,_,_,_,hTwo⟩ := local_source m hz true z₂ hz₂
  rw [point_eval,point_eval,point_eval,point_eval,←hOne s t hst,←hTwo s t hst]
  exact heZ s t hst

theorem c10_rank (m:C10Pair θ ζ φ) (hz:IsPrimitiveRoot ζ 7)
    (hθ:θ^8=C5.Octic.Row.value θ (Smooth.original 3))
    (P:PowerBasis ℚ K) (hp:P.gen=(θ:K)) (hd:P.dim=8) :
    Finite ((fixedPeriods m.s) ⧸ (nsmulAddMonoidHom (α:=fixedPeriods m.s) 2).range) ∧
      Nat.card (ModN (fixedPeriods m.s) 2)≤4 := by
  obtain ⟨z₁,hz₁,hm₁⟩ := exact_root 1
  obtain ⟨z₂,hz₂,hm₂⟩ := exact_root 2
  have h₁ : modData z₁=pointSeed false := hm₁.trans (by decide +kernel)
  have h₂ : modData z₂=pointSeed true := hm₂.trans (by decide +kernel)
  have ho := c10_orbits hθ P hp m.loc (p:=fun g=>(m.u g).label) (m.local_action hz)
  obtain ⟨hU,wU,iU,_,_⟩ := local_source m hz false z₁ hz₁
  obtain ⟨hV,wV,iV,_,_⟩ := local_source m hz true z₂ hz₂
  exact c10_rank_of_separation m hz hθ P hp hd ho (divisorAt m false z₁) (divisorAt m true z₂)
    hU hV wU wV iU iV (c10_sep m hz hθ P hp z₁ z₂ hz₁ hz₂ h₁ h₂)

end
end FctCubeSeven.GridFrames.C10Dyadic
