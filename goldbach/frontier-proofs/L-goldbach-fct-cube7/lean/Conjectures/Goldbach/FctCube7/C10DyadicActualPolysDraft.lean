import Conjectures.Goldbach.FctCube7.Pack0035
import Conjectures.Goldbach.FctCube7.Pack0025
import Conjectures.Goldbach.FctCube7.SmoothUnits

/-! Bind the three stored global generators and the two actual local
contact cubics to the five polynomials checked in the residue table. -/
namespace FctCubeSeven.GridFrames.C10Dyadic

open NumberField Octic Octic.Pull KleinTensor
open scoped Classical BigOperators

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

def pointIndex (b:Bool) : Fin 5 := if b then 4 else 3

def pointPoly {R:Type} [CommRing R] (b:Bool) (z:R) (j:Fin 8) : R :=
  Form3.val (fun r:C5.Octic.Row=>(rowCoeff r j:R)) record10.N (if b then 0 else -1) 1 z

def pointSeed (b:Bool) : Base := betaSeed (if b then 1 else 0)

theorem point_poly_mod (b:Bool) {z:ℤ_[2]} (hz:modData z=pointSeed b) :
    modData ∘ pointPoly b z=poly (pointIndex b) := by
  funext j
  change modData (pointPoly b z j)=_
  have hm : modData (pointPoly b z j)=pointPoly b (pointSeed b) j := by
    cases b <;>
      simp only [pointPoly,Form3.val,Bool.false_eq_true,ite_eq_right,not_false_eq_true,ite_true,
        map_add,map_mul,map_pow,map_zero,map_one,map_neg,map_intCast,hz]
  rw [hm]
  cases b <;> fin_cases j <;> decide +kernel

variable {K L:Type} [Field K] [NumberField K] [NormedField L] [CharZero L]
    [NormedAlgebra ℚ_[2] L] [IsUltrametricDist L]

private theorem ambient_int (a:ℤ) : (ambient (a:ℤ_[2]):L)=(a:L) := map_intCast _ a

set_option maxHeartbeats 1400000 in
theorem point_eval (b:Bool) (z:ℤ_[2]) (t:L) :
    eval8 ambient t (pointPoly b z)=record10.cub t (sourcePoint b z) := by
  have hz : (algebraMap ℚ_[2] L (z:ℚ_[2]))=ambient z := rfl
  cases b <;>
    simp [eval8,Fin.sum_univ_succ,pointPoly,Entry.cub,Form3.val,
      sourcePoint,localX,hz,C5.Octic.Row.value,rowCoeff,ambient_int] <;> ring

end
end FctCubeSeven.GridFrames.C10Dyadic
