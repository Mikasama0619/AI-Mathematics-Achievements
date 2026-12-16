import Conjectures.Goldbach.FctCube7.C8OddArithmetic
import Conjectures.Goldbach.FctCube7.Pack0038

/-!
The C8 origin and second mark now give actual group leading data
for two of the three columns at the main prime. The unknown-point
column must still be derived from its own actual tangent.
-/
open scoped Classical
noncomputable section

namespace FctCubeSeven.Smooth.C8Actual
open Matrix Octic Grid251 OddFrame NormResidue

variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K]
    {ζ : K} {N : Pull.M K}
variable (M : ActualFrame (integers K) ζ N 7 frame8)

theorem mark_chart_match (hr : ‖(251 : K)‖ < 1) (b : Bool) :
    M.raw (mark b) 0 ≠ 0 ∧
      MatchTriple q251 M.coefficients (coordsTriple (M.chart (mark b))) (normalized8 b) := by
  have hN : normalize (coordsTriple (castVec R (frame8 *ᵥ markZ b))) = some (normalized8 b) := by
    rw [frame_mul_mark]
    exact normalize_marks b
  exact M.chart_match hr (markZ b) hN

theorem actual_mark_digit (hr : 0 < ‖(251 : K)‖) (hr' : ‖(251 : K)‖ ≤ 1 / 4)
    (h₂ : ‖(2 : K)‖ = 1) (b : Bool) (j : Fin 3) :
    M.AnchorFit ((252 : ℕ) • M.proj (mark b) j) (tripleAt (anchorDigits8 b) j) := by
  have hsmall : ‖(251 : K)‖ < 1 := by linarith
  obtain ⟨h0, hmatch⟩ := mark_chart_match M hsmall b
  exact M.anchor_vector_sound hr hr' h₂ (mark_quartic b) h0 hmatch (anchor_certificate8 b) j

def anchorColumns (j : Fin 3) : Fin 2 → (Cyclic.E K).Point :=
  ![(252 : ℕ) • (M.proj (mark true) j - M.proj (mark false) j),
    (252 : ℕ) • (-((4 : ℕ) • M.proj (mark false) j))]

theorem actual_anchor_U (hr : 0 < ‖(251 : K)‖) (hr' : ‖(251 : K)‖ ≤ 1 / 4)
    (h₂ : ‖(2 : K)‖ = 1) (b : Bool) (j : Fin 3) :
    M.AnchorFit (anchorColumns M j 0) (matrix8 b j 0) := by
  have hA := actual_mark_digit M hr hr' h₂ true j
  have hO := actual_mark_digit M hr hr' h₂ false j
  have hfit := M.anchor_fit_sub hr hr' hA hO
  have he := (nsmulAddMonoidHom (α := (Cyclic.E K).Point) (252 : ℕ)).map_sub
    (M.proj (mark true) j) (M.proj (mark false) j)
  change (252 : ℕ) • (M.proj (mark true) j - M.proj (mark false) j) = _ at he
  have hd : matrix8 b j 0 =
      tripleAt (anchorDigits8 true) j - tripleAt (anchorDigits8 false) j := by
    fin_cases j <;> rfl
  rw [hd]
  change M.AnchorFit ((252 : ℕ) • (M.proj (mark true) j - M.proj (mark false) j)) _
  rw [he]
  exact hfit

theorem actual_anchor_V (hr : 0 < ‖(251 : K)‖) (hr' : ‖(251 : K)‖ ≤ 1 / 4)
    (h₂ : ‖(2 : K)‖ = 1) (b : Bool) (j : Fin 3) :
    M.AnchorFit (anchorColumns M j 1) (matrix8 b j 1) := by
  have hO := actual_mark_digit M hr hr' h₂ false j
  have hfit := M.anchor_fit_zsmul hr hr' hO (-4)
  let f : (Cyclic.E K).Point →+ (Cyclic.E K).Point := nsmulAddMonoidHom (252 : ℕ)
  have he : f (-((4 : ℕ) • M.proj (mark false) j)) =
      (-4 : ℤ) • f (M.proj (mark false) j) := by
    rw [map_neg, map_nsmul, show (-4 : ℤ) = -((4 : ℕ) : ℤ) by rfl, neg_zsmul, natCast_zsmul]
  change M.AnchorFit (f (-((4 : ℕ) • M.proj (mark false) j))) _
  rw [he]
  exact hfit

end FctCubeSeven.Smooth.C8Actual
