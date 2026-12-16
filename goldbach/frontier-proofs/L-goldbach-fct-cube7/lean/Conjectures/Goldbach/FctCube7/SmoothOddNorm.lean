import Mathlib.NumberTheory.Padics.Complex
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.NormNum.Prime

/-! Give the global field itself the induced 251-adic norm.
The curve, the frame, and the integer relation never have to be
reselected in another field. -/
noncomputable section
namespace FctCubeSeven.Smooth.OddNorm

open scoped NNReal
local instance : Fact (Nat.Prime 251) := ⟨by norm_num⟩

variable (K : Type) [Field K] [CharZero K] [IsAlgClosure ℚ K]

def embedding : K →ₐ[ℚ] PadicAlgCl 251 := IsAlgClosed.lift

abbrev fieldAt251 : NormedField K :=
  NormedField.induced K (PadicAlgCl 251) (embedding K) (embedding K).injective

theorem ultra :
    letI : NormedField K := fieldAt251 K
    IsUltrametricDist K := by
  letI : NormedField K := fieldAt251 K
  apply IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
  intro a b
  change ‖embedding K (a+b)‖ ≤ max ‖embedding K a‖ ‖embedding K b‖
  rw [map_add]
  exact IsUltrametricDist.norm_add_le_max _ _

theorem radius :
    letI : NormedField K := fieldAt251 K
    ‖(251 : K)‖ = 1 / 251 := by
  letI : NormedField K := fieldAt251 K
  change ‖embedding K (251 : K)‖ = _
  rw [map_ofNat]
  have hv := congrArg (fun x : ℝ≥0 => (x : ℝ)) (PadicAlgCl.valuation_p 251)
  rw [PadicAlgCl.valuation_coe] at hv
  norm_num at hv ⊢
  exact hv

end FctCubeSeven.Smooth.OddNorm

