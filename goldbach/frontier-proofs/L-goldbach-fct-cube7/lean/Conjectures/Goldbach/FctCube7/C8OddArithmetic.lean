import Conjectures.Goldbach.FctCube7.Pack0012
import Conjectures.Goldbach.FctCube7.KleinMore8
import Conjectures.Goldbach.FctCube7.Pack0037
import Conjectures.Goldbach.FctCube7.Pack0017

/-!
The standalone C8 main-prime model lifts the frozen packed grid.
These finite checks give actual anchor digits and determinant units
only when combined with the valuation-ring transport and soundness
lemmas. No finite computation classifies any rational points.
-/
namespace FctCubeSeven.Smooth.C8Actual

open Matrix Octic Grid251

/-- The C8 frame in the recovered GridSeeds file, isolated so it does
not require the unrelated C7, C9, or C10 checked models. -/
def frame8 : Pull.M ℤ := !![45295, 55680, 37313; 28832, 43066, 29556; 7942, 2494, 31149]

set_option maxHeartbeats 8000000 in
theorem seed8 : Good.Seeds.Matches KleinTensor.record8 251 17349 22111 47002 11188 frame8 := by
  decide +kernel

section
variable {K F : Type} [Field K] [CharZero K] [IsAlgClosed K] [Field F] [CharP F 251]
    {V : ValuationSubring K} {ζ t : K} {N : Pull.M K}

theorem actual_frame (ρ : V →+* F) [IsLocalHom ρ] (hζ : IsPrimitiveRoot ζ 7)
    (hN : KleinTensor.record8.Represents t N) : Nonempty (OddFrame.ActualFrame V ζ N 7 frame8) :=
  OddFrame.realize ρ hζ KleinTensor.record8_ok KleinTensor.record8_registered hN seed8

end

def markFrame (b : Bool) : Pull.V ℤ :=
  if b then ![34910, 14598, 13390] else ![37313, 29556, 31149]

theorem frame_mul_mark (b : Bool) : frame8 *ᵥ markZ b = markFrame b := by
  funext j
  cases b <;> fin_cases j <;> decide +kernel

def normalized8 (b : Bool) : Triple R :=
  if b then (1, 4245, 36184) else (1, 14979, 26165)

theorem normalize_marks (b : Bool) :
    normalize (((markFrame b 0 : ℤ) : R), ((markFrame b 1 : ℤ) : R), ((markFrame b 2 : ℤ) : R)) =
      some (normalized8 b) := by
  cases b <;> decide +kernel

def anchorDigits8 (b : Bool) : Triple S :=
  if b then (⟨124,151⟩, ⟨124,100⟩, ⟨230,3⟩)
  else (⟨160,192⟩, ⟨160,59⟩, ⟨103,94⟩)

def tangentDigits8 (b : Bool) : Triple S :=
  if b then (⟨205,231⟩, ⟨205,20⟩, ⟨134,193⟩)
  else (⟨35,207⟩, ⟨35,44⟩, ⟨86,125⟩)

def trial8 (b : Bool) : Triple R :=
  let (x,y,z) := normalized8 b
  (x, y + 251 * (y^3 + 3*z^2), z - 251 * (1 + 3*y^2*z))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
theorem anchor_certificate8 (b : Bool) :
    vectorAnchor 252 252 (normalized8 b) = some (anchorDigits8 b) := by
  cases b <;> decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
theorem tangent_certificate8 (b : Bool) :
    vectorTangent (trial8 b) (normalized8 b) = some (tangentDigits8 b) := by
  cases b <;> decide +kernel

def matrix8 (b : Bool) : Matrix (Fin 3) (Fin 3) S :=
  fun i j => (![tripleAt (Grid251.sub (anchorDigits8 true) (anchorDigits8 false)) i,
    -4 * tripleAt (anchorDigits8 false) i, tripleAt (tangentDigits8 b) i] : Fin 3 → S) j

theorem matrix_unit8 (b : Bool) : IsUnit (matrix8 b).det := by
  cases b
  · refine IsUnit.of_mul_eq_one (⟨240,154⟩ : S) ?_
    rw [Matrix.det_fin_three]
    decide +kernel
  · refine IsUnit.of_mul_eq_one (⟨185,171⟩ : S) ?_
    rw [Matrix.det_fin_three]
    decide +kernel

end FctCubeSeven.Smooth.C8Actual
