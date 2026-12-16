import Mathlib.Algebra.Algebra.Rat
import Conjectures.Goldbach.FctCube7.Points
import Conjectures.Goldbach.FctCube7.PrimeGrid
import Conjectures.Goldbach.FctCube7.PackedJointOddBase
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Conjectures.Goldbach.FctCube7.PackedJointOddLift
import Conjectures.Goldbach.FctCube7.PackedJointGrid
import Conjectures.Goldbach.FctCube7.SmoothPrepared
import Conjectures.Goldbach.FctCube7.PackedOcticTwoStack
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Conjectures.Goldbach.FctCube7.PackedJointModels
import Conjectures.Goldbach.FctCube7.SmoothUnits
import Conjectures.Goldbach.FctCube7.ReductionRank
import Conjectures.Goldbach.FctCube7.PackedThreeOutsideCosets
import Conjectures.Goldbach.FctCube7.ReductionIndex
import Conjectures.Goldbach.FctCube7.Smooth9D
import Conjectures.Goldbach.FctCube7.PrimitiveRep

section JoinC9Protected

/-! The C9 survivor tags and their rational representatives. The two
prime trails below must use the same three integral coefficients. -/
namespace FctCubeSeven.C9.Odd

open Grid Grid.Sieve

abbrev lane : Fin 4 := 2

def mark (s : Bool) : Fin 3 → ℚ := if s then ![1,1,0] else ![0,0,1]
def pivotCoord (s : Bool) : Fin 3 := if s then 0 else 2
def mainRow (s : Bool) : ℕ := if s then 60 else 150
def auxRow (s : Bool) : ℕ := if s then 29 else 111

def markRatio (s : Bool) : ℤ × ℕ :=
  if s then (2136119224668486943257,126521958545506730696) else (8,9)

theorem mark_pivot (s : Bool) : mark s (pivotCoord s) = 1 := by
  cases s <;> decide +kernel

theorem mark_curve (s : Bool) : Quartic 8 (mark s 0) (mark s 1) (mark s 2) = 0 := by
  cases s <;> decide +kernel

theorem mark_table (s : Bool) :
    ((8 : Fin 10),mark s 0,mark s 1,mark s 2,markRatio s) ∈ PointTable := by
  cases s <;> decide +kernel

theorem main_marks (s : Bool) :
    (if s then (main lane).A else (main lane).o) = mainRow s := by
  cases s <;> decide +kernel

theorem aux_marks (s : Bool) :
    (if s then (aux lane).A else (aux lane).o) = auxRow s := by
  cases s <;> decide +kernel

theorem c9_aux_prime : (aux lane).g.p = 167 := by decide +kernel

theorem protected_from_trails {r b : ℕ} {a h k : ℤ}
    (h3 : ¬ 3 ∣ a ∨ ¬ 3 ∣ h ∨ ¬ 3 ∣ k)
    (h7 : ¬ 7 ∣ a ∨ ¬ 7 ∣ h ∨ ¬ 7 ∣ k)
    (hr : r ≤ 251) (hb : b ≤ 167)
    (hm : (main lane).holds lane r a h k)
    (hx : (aux lane).holds lane b a h k) :
    a ≠ 0 ∧ ∃ s : Bool, r = mainRow s := by
  have hb' : b ≤ (aux lane).g.p := by simpa only [c9_aux_prime] using hb
  obtain ⟨ha,hrow⟩ := rows h3 h7 hr hb' hm hx
  refine ⟨ha,?_⟩
  rcases hrow with ho | hp | ⟨hi,_⟩
  · exact ⟨false,ho.trans (main_marks false)⟩
  · exact ⟨true,hp.trans (main_marks true)⟩
  · exact ((by decide : lane ≠ 0) hi).elim

/-- Actual projective proportionality over the comparison field suffices.
The rational multiplier is the already rational pivot coordinate. -/
theorem known_of_field_scale {K : Type} [Field K] [CharZero K]
    (s : Bool) (q : Fin 3 → ℚ) {u v : K} (hu : u ≠ 0) (hv : v ≠ 0)
    (he : ∀ i : Fin 3, u * (q i : K) = v * (mark s i : K)) :
    KnownPoint 8 (q 0) (q 1) (q 2) := by
  have hs : u * (q (pivotCoord s) : K) = v := by
    simpa only [mark_pivot,Rat.cast_one,mul_one] using he (pivotCoord s)
  have hq : q (pivotCoord s) ≠ 0 := by
    intro hz
    rw [hz,Rat.cast_zero,mul_zero] at hs
    exact hv hs.symm
  have hloc (i : Fin 3) : (q i : K) = (q (pivotCoord s) : K) * (mark s i : K) := by
    apply mul_left_cancel₀ hu
    rw [←mul_assoc,hs]
    exact he i
  have hrat (i : Fin 3) : q i = q (pivotCoord s) * mark s i := by
    exact_mod_cast hloc i
  exact ⟨mark s 0,mark s 1,mark s 2,markRatio s,mark_table s,
    q (pivotCoord s),hq,hrat 0,hrat 1,hrat 2⟩

end FctCubeSeven.C9.Odd

end JoinC9Protected

section JoinC9OddFinite

/-! C9 finite 251² option certificates for its two actual mark vectors.
The values here become geometric leading digits only by a separate
soundness and chart comparison theorem. -/
namespace FctCubeSeven.C9.Odd

open Matrix Smooth.Grid251

def rawMark251 (s : Bool) : Triple R :=
  if s then (60734,47305,41758) else (40952,47559,61193)

def normMark251 (s : Bool) : Triple R :=
  if s then (1,62202,57091) else (1,42229,56995)

def anchorDigits251 (s : Bool) : Triple S :=
  if s then (⟨50,229⟩,⟨50,22⟩,⟨167,132⟩) else (⟨49,241⟩,⟨49,10⟩,⟨93,215⟩)

def tangentDigits251 (s : Bool) : Triple S :=
  if s then (⟨179,58⟩,⟨179,193⟩,⟨153,241⟩) else (⟨71,151⟩,⟨71,100⟩,⟨202,206⟩)

def trial251 (s : Bool) : Triple R :=
  let (x,y,z) := normMark251 s
  (x,y+251*(y^3+3*z^2),z-251*(1+3*y^2*z))

theorem normalize_marks : ∀ s : Bool, normalize (rawMark251 s) = some (normMark251 s) := by
  intro s
  cases s <;> decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
theorem anchor_certificate251 (s : Bool) :
    vectorAnchor 252 252 (normMark251 s) = some (anchorDigits251 s) := by
  cases s <;> decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
theorem tangent_certificate251 (s : Bool) :
    vectorTangent (trial251 s) (normMark251 s) = some (tangentDigits251 s) := by
  cases s <;> decide +kernel

private def comp (v : Triple S) (i : Fin 3) : S := ![v.1,v.2.1,v.2.2] i

def leadingMatrix251 (s : Bool) : Matrix (Fin 3) (Fin 3) S :=
  fun i j => (![comp (Smooth.Grid251.sub (anchorDigits251 true) (anchorDigits251 false)) i,
    -4*comp (anchorDigits251 false) i,comp (tangentDigits251 s) i] : Fin 3 → S) j

def literalMatrix251 (s : Bool) : Matrix (Fin 3) (Fin 3) S :=
  if s then
    !![⟨1,239⟩,⟨55,40⟩,⟨179,58⟩;
       ⟨1,12⟩,⟨55,211⟩,⟨179,193⟩;
       ⟨74,168⟩,⟨130,144⟩,⟨153,241⟩]
  else
    !![⟨1,239⟩,⟨55,40⟩,⟨71,151⟩;
       ⟨1,12⟩,⟨55,211⟩,⟨71,100⟩;
       ⟨74,168⟩,⟨130,144⟩,⟨202,206⟩]

theorem matrix_literal (s : Bool) : leadingMatrix251 s = literalMatrix251 s := by
  funext i j
  cases s <;> fin_cases i <;> fin_cases j <;> decide +kernel

theorem finite_matrix_unit (s : Bool) : IsUnit (leadingMatrix251 s).det := by
  rw [matrix_literal]
  cases s
  · refine IsUnit.of_mul_eq_one (⟨97,148⟩ : S) ?_
    rw [Matrix.det_fin_three]
    decide +kernel
  · refine IsUnit.of_mul_eq_one (⟨38,221⟩ : S) ?_
    rw [Matrix.det_fin_three]
    decide +kernel

end FctCubeSeven.C9.Odd

end JoinC9OddFinite

section JoinC9OddRadius

/-! The C9 protected rays control the actual 251-adic chart radius.
The bound uses divisibility of an integer cross numerator, not a
discreteness assumption on the norm of the ambient field. -/
open scoped Classical
noncomputable section

namespace FctCubeSeven.C9.Odd

open Matrix Octic Smooth.Grid251 Grid Grid.Sieve GridFrames Smooth.OddFrame Smooth.NormResidue

local instance : Fact (Nat.Prime 251) := ⟨Marks.prime251⟩

def mainFrame9 : Pull.M ℤ := !![12205,48529,40952;61860,48446,47559;5613,36145,61193]
def markZ (s : Bool) : Pull.V ℤ := if s then ![1,1,0] else ![0,0,1]

theorem mark_cast (s : Bool) : castVec ℚ (markZ s) = mark s := by
  funext j
  cases s <;> fin_cases j <;> norm_num [castVec,markZ,mark]

theorem mark_fi (s : Bool) : Pull.fi 8 (mark s) = 0 := mark_curve s

theorem frame_mul_mark (s : Bool) :
    coordsTriple (castVec R (mainFrame9 *ᵥ markZ s)) = rawMark251 s := by
  cases s <;> decide +kernel

theorem mark_row (s : Bool) :
    RowAt (ZMod 251) mainFrame9 (main lane).g (mainRow s) (markZ s) := by
  cases s
  · exact Marks.mark_main lane 0
  · exact Marks.mark_main lane 1

theorem anchor_to_row {r : ℕ} (hr : Grid.Sieve.anchor lane r) : ∃ s : Bool, r = mainRow s := by
  rcases hr with ho | ha | ⟨hi,_⟩
  · exact ⟨false, ho.trans (main_marks false)⟩
  · exact ⟨true, ha.trans (main_marks true)⟩
  · exact ((by decide : lane ≠ 0) hi).elim

private theorem seed_coords (w : Pull.V ℤ) :
    coordinates (ZMod 251) mainFrame9 (w 0) (w 1) (w 2) =
      castVec (ZMod 251) (mainFrame9 *ᵥ w) := by
  let f := Int.castRingHom (ZMod 251)
  have hw : f ∘ w = vint (ZMod 251) (w 0) (w 1) (w 2) := by
    funext j
    fin_cases j <;> rfl
  funext j
  have he := (RingHom.map_mulVec f mainFrame9 w j).symm
  rw [hw] at he
  exact he

private theorem seed_ray {s : Bool} {w : Pull.V ℤ}
    (hw : RowAt (ZMod 251) mainFrame9 (main lane).g (mainRow s) w) :
    ∃ d : ZMod 251, d ≠ 0 ∧ ∀ j : Fin 3,
      ((mainFrame9 *ᵥ w) j : ZMod 251) = d * rowPoint (ZMod 251) (main lane).g (mainRow s) j := by
  obtain ⟨d, hd, hv⟩ := hw
  rw [seed_coords] at hv
  exact ⟨d, hd, fun j => congrFun hv j⟩

private theorem row_first (s : Bool) : rowPoint (ZMod 251) (main lane).g (mainRow s) 0 = 1 := by
  cases s <;> decide +kernel

variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K] {ζ : K} {N : Pull.M K}

theorem actual_row_disk (M : ActualFrame (integers K) ζ N 8 mainFrame9)
    {s : Bool} (w : Pull.V ℤ) (hr : ‖(251 : K)‖ < 1)
    (hw : RowAt (ZMod 251) mainFrame9 (main lane).g (mainRow s) w) :
    M.raw (castVec ℚ w) 0 ≠ 0 ∧
      ∀ j : Fin 3, ‖M.chart (castVec ℚ w) j - M.chart (mark s) j‖ ≤ ‖(251 : K)‖ := by
  obtain ⟨a, ha, hRow⟩ := seed_ray hw
  obtain ⟨b, hb, hMark⟩ := seed_ray (mark_row s)
  have hw0 := hRow 0
  have hm0 := hMark 0
  rw [row_first, mul_one] at hw0 hm0
  have hW : ((mainFrame9 *ᵥ w) 0 : ZMod 251) ≠ 0 := by rw [hw0]; exact ha
  have hM : ((mainFrame9 *ᵥ markZ s) 0 : ZMod 251) ≠ 0 := by rw [hm0]; exact hb
  have h1 := M.first_unit hr w hW
  refine ⟨norm_pos_iff.mp (by rw [h1]; exact zero_lt_one), ?_⟩
  intro j
  rw [← mark_cast s]
  apply M.chart_close_of_cross hr w (markZ s) hW hM j
  rw [hRow j, hMark j, hw0, hm0]
  ring

end FctCubeSeven.C9.Odd

end
end JoinC9OddRadius

section JoinC9OddAnchors

/-! Real chart comparison for the two protected C9 marks, and the
first two leading columns on the common choice of projections. -/
open scoped Classical
noncomputable section

namespace FctCubeSeven.C9.Odd
open Matrix Octic Smooth.Grid251 Smooth.OddFrame Smooth.NormResidue

variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K]
    {ζ : K} {N : Pull.M K}
variable (M : ActualFrame (integers K) ζ N 8 mainFrame9)

theorem mark_chart_match (hr : ‖(251:K)‖ < 1) (s : Bool) :
    M.raw (mark s) 0 ≠ 0 ∧
      MatchTriple q251 M.coefficients (coordsTriple (M.chart (mark s))) (normMark251 s) := by
  have hN : normalize (coordsTriple (castVec R (mainFrame9 *ᵥ markZ s))) = some (normMark251 s) := by
    rw [frame_mul_mark]
    exact normalize_marks s
  simpa only [mark_cast] using M.chart_match hr (markZ s) hN

theorem actual_mark_digit (hr : 0 < ‖(251:K)‖) (hs : ‖(251:K)‖ ≤ 1/4)
    (h₂ : ‖(2:K)‖ = 1) (s : Bool) (j : Fin 3) :
    M.AnchorFit ((252:ℕ) • M.proj (mark s) j) (tripleAt (anchorDigits251 s) j) := by
  have hsmall : ‖(251:K)‖ < 1 := by linarith
  obtain ⟨h0,hM⟩ := mark_chart_match M hsmall s
  exact M.anchor_vector_sound hr hs h₂ (mark_fi s) h0 hM (anchor_certificate251 s) j

theorem actual_anchor_U (hr : 0 < ‖(251:K)‖) (hs : ‖(251:K)‖ ≤ 1/4)
    (h₂ : ‖(2:K)‖ = 1) (s : Bool) (j : Fin 3) :
    M.AnchorFit ((252:ℕ) • (M.proj (mark true) j-M.proj (mark false) j)) (leadingMatrix251 s j 0) := by
  have hA := actual_mark_digit M hr hs h₂ true j
  have hO := actual_mark_digit M hr hs h₂ false j
  have hfit := M.anchor_fit_sub hr hs hA hO
  have he := (nsmulAddMonoidHom (α := (Cyclic.E K).Point) (252:ℕ)).map_sub
    (M.proj (mark true) j) (M.proj (mark false) j)
  change (252:ℕ) • (M.proj (mark true) j-M.proj (mark false) j) = _ at he
  have hd : leadingMatrix251 s j 0 = tripleAt (anchorDigits251 true) j - tripleAt (anchorDigits251 false) j := by
    fin_cases j <;> rfl
  rw [he,hd]
  exact hfit

theorem actual_anchor_V (hr : 0 < ‖(251:K)‖) (hs : ‖(251:K)‖ ≤ 1/4)
    (h₂ : ‖(2:K)‖ = 1) (s : Bool) (j : Fin 3) :
    M.AnchorFit ((252:ℕ) • (-((4:ℕ) • M.proj (mark false) j))) (leadingMatrix251 s j 1) := by
  have hO := actual_mark_digit M hr hs h₂ false j
  have hfit := M.anchor_fit_zsmul hr hs hO (-4)
  let f : (Cyclic.E K).Point →+ (Cyclic.E K).Point := nsmulAddMonoidHom (252:ℕ)
  have he : f (-((4:ℕ) • M.proj (mark false) j)) = (-4:ℤ) • f (M.proj (mark false) j) := by
    rw [map_neg,map_nsmul,show (-4:ℤ) = -((4:ℕ):ℤ) by rfl,neg_zsmul,natCast_zsmul]
  have hd : leadingMatrix251 s j 1 = (-4:S)*tripleAt (anchorDigits251 false) j := by
    fin_cases j <;> rfl
  change M.AnchorFit (f (-((4:ℕ) • M.proj (mark false) j))) _
  rw [he,hd]
  rw [Int.cast_neg,Int.cast_ofNat] at hfit
  exact hfit

end FctCubeSeven.C9.Odd

end
end JoinC9OddAnchors

section JoinC9OddDigits

/-! Unit determinants for the two specific C9 leading matrices.
The identities concern the literal digit matrices, not all points. -/
namespace FctCubeSeven.C9.Odd

open Matrix FctCubeSeven.C5.Formal
noncomputable section

variable {K : Type} [NormedField K] [IsUltrametricDist K]

private def pairVal (I : K) (a b : ℤ) : K := (a : K)+(b : K)*I

def digits (s : Bool) (I : K) : Matrix (Fin 3) (Fin 3) K :=
  if s then
    !![pairVal I 1 239,pairVal I 55 40,pairVal I 179 58;
       pairVal I 1 12,pairVal I 55 211,pairVal I 179 193;
       pairVal I 74 168,pairVal I 130 144,pairVal I 153 241]
  else
    !![pairVal I 1 239,pairVal I 55 40,pairVal I 71 151;
       pairVal I 1 12,pairVal I 55 211,pairVal I 71 100;
       pairVal I 74 168,pairVal I 130 144,pairVal I 202 206]

omit [IsUltrametricDist K] in
private theorem sqrt_norm {I : K} (hI : I^2 = -1) : ‖I‖ = 1 := by
  have h := congrArg (fun z : K => ‖z‖) hI
  rw [norm_pow,norm_neg,norm_one] at h
  have h' : ‖I‖^2 = (1:ℝ)^2 := h.trans (by norm_num)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h' with h₁ | h₁
  · exact h₁
  · linarith [norm_nonneg I]

private theorem pair_bound {I : K} (hI : ‖I‖ = 1) (a b : ℤ) : ‖pairVal I a b‖ ≤ 1 :=
  sum (IsUltrametricDist.norm_intCast_le_one K a)
    (times (IsUltrametricDist.norm_intCast_le_one K b) hI.le)

theorem digit_entries {I : K} (hI : I^2 = -1) (s : Bool) : ∀ i j, ‖digits s I i j‖ ≤ 1 := by
  intro i j
  cases s <;> fin_cases i <;> fin_cases j <;> exact pair_bound (sqrt_norm hI) _ _

omit [IsUltrametricDist K] in
private theorem det_origin {I : K} (hI : I^2 = -1) :
    (digits false I).det = pairVal I (-2939248) (-3066246) := by
  rw [Matrix.det_fin_three]
  simp [digits,pairVal]
  linear_combination ((2939248:K)+2428174*I)*hI

omit [IsUltrametricDist K] in
private theorem det_next {I : K} (hI : I^2 = -1) :
    (digits true I).det = pairVal I 5313573 (-9815709) := by
  rw [Matrix.det_fin_three]
  simp [digits,pairVal]
  linear_combination ((-5313573:K)+4736621*I)*hI

private theorem unit_from_inverse_error {x y z : K}
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1)
    (hp : ‖(251:K)‖ < 1) (he : x*y=1+251*z) : ‖x‖=1 := by
  have hz₀ : ‖(251:K)*z‖ < ‖(1:K)‖ := by
    rw [norm_mul,norm_one]
    exact (mul_le_of_le_one_right (norm_nonneg _) hz).trans_lt hp
  have h : ‖x‖*‖y‖=1 := by
    rw [←norm_mul,he,IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hz₀.ne',
      max_eq_left hz₀.le,norm_one]
  refine le_antisymm hx ?_
  rw [←h]
  exact mul_le_of_le_one_right (norm_nonneg _) hy

theorem determinant_unit {I : K} (hI : I^2 = -1) (hp : ‖(251:K)‖ < 1) (s : Bool) :
    ‖(digits s I).det‖=1 := by
  have hi := sqrt_norm hI
  cases s
  · have he : (digits false I).det * pairVal I 97 148 = 1+251*pairVal I 672101 (-2918066) := by
      rw [det_origin hI]
      simp [pairVal]
      linear_combination (-453804408:K)*hI
    apply unit_from_inverse_error _ (pair_bound hi 97 148) (pair_bound hi 672101 (-2918066)) hp he
    rw [det_origin hI]
    exact pair_bound hi (-2939248) (-3066246)
  · have he : (digits true I).det * pairVal I 38 221 = 1+251*pairVal I 9446962 3192441 := by
      rw [det_next hI]
      simp [pairVal]
      linear_combination (-2169271689:K)*hI
    apply unit_from_inverse_error _ (pair_bound hi 38 221) (pair_bound hi 9446962 3192441) hp he
    rw [det_next hI]
    exact pair_bound hi 5313573 (-9815709)

end
end FctCubeSeven.C9.Odd

end JoinC9OddDigits

section JoinC9OddJets

/-! The same C9 period relation is recentered at its protected mark.
The actual leading-entry comparison is a separate obligation. -/
open scoped BigOperators Classical
noncomputable section

namespace FctCubeSeven.C9.Odd

open Matrix Octic Cyclic Cyclic.Family C5.Formal
open Smooth.OddFrame

variable {K : Type} [Field K] [CharZero K]
variable {V : ValuationSubring K} {ζ : K} {N : Pull.M K} {D : Pull.M ℤ}
variable (M : ActualFrame V ζ N 8 D)

abbrev SharedRelation (q : Pull.V ℚ) (a h k : ℤ) : Prop :=
  GridFrames.GlobalRelation ζ N lane q (mark false) (mark true) (mark false) a h k

def firstCoeff (s : Bool) (a h : ℤ) : ℤ := if s then h-a else h

def coeffs (s : Bool) (a h k : ℤ) : Fin 3 → ℤ := ![firstCoeff s a h,k,-a]

private theorem at_projection {q : Pull.V ℚ} {a h k : ℤ}
    (hR : SharedRelation (ζ:=ζ) (N:=N) q a h k) (i : Fin 3) :
    a • (M.proj q i-M.proj (mark false) i) =
      h • (M.proj (mark true) i-M.proj (mark false) i) + k • (-((4:ℕ) • M.proj (mark false) i)) := by
  have hne : lane ≠ 0 := by decide
  simp only [SharedRelation,GridFrames.GlobalRelation,GridFrames.AtPoint,ite_eq_right hne] at hR
  let d := direction i
  let J := M.J d.1 d.2
  have h := congrFun (congrFun hR J.1) J.2
  simpa only [ActualFrame.proj,d,J,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Pi.neg_apply] using h

theorem recentered {q : Pull.V ℚ} {a h k : ℤ}
    (hR : SharedRelation (ζ:=ζ) (N:=N) q a h k) (s : Bool) (i : Fin 3) :
    a • (M.proj q i-M.proj (mark s) i) = firstCoeff s a h •
      (M.proj (mark true) i-M.proj (mark false) i) + k • (-((4:ℕ) • M.proj (mark false) i)) := by
  have h₀ := at_projection M hR i
  cases s
  · simpa [firstCoeff] using h₀
  · change a • (M.proj q i-M.proj (mark true) i) = (h-a) •
      (M.proj (mark true) i-M.proj (mark false) i) + k • (-((4:ℕ) • M.proj (mark false) i))
    calc
      a • (M.proj q i-M.proj (mark true) i) =
          a • (M.proj q i-M.proj (mark false) i) - a • (M.proj (mark true) i-M.proj (mark false) i) := by
        rw [←smul_sub]
        congr 1
        abel
      _ = _ := by rw [h₀,sub_smul]; abel

def columns (s : Bool) (q : Pull.V ℚ) (i j : Fin 3) : (Cyclic.E K).Point :=
  (252:ℕ) • (![M.proj (mark true) i-M.proj (mark false) i,
    -((4:ℕ) • M.proj (mark false) i),
    M.proj q i-M.proj (mark s) i] : Fin 3 → (Cyclic.E K).Point) j

theorem projected_relation {q : Pull.V ℚ} {a h k : ℤ}
    (hR : SharedRelation (ζ:=ζ) (N:=N) q a h k) (s : Bool) (i : Fin 3) :
    ∑ j, coeffs s a h k j • columns M s q i j = 0 := by
  let f : (Cyclic.E K).Point →+ (Cyclic.E K).Point := nsmulAddMonoidHom (252:ℕ)
  have hh : firstCoeff s a h • (M.proj (mark true) i-M.proj (mark false) i) +
      k • (-((4:ℕ) • M.proj (mark false) i)) + (-a) • (M.proj q i-M.proj (mark s) i) = 0 := by
    rw [←recentered M hR s i,neg_smul,add_neg_cancel]
  have he := congrArg f hh
  rw [Fin.sum_univ_three]
  change firstCoeff s a h • f (M.proj (mark true) i-M.proj (mark false) i) +
    k • f (-((4:ℕ) • M.proj (mark false) i)) + (-a) • f (M.proj q i-M.proj (mark s) i) = 0
  simpa only [map_add,map_zsmul,map_zero] using he

theorem known_of_chart_eq {q : Pull.V ℚ} (s : Bool)
    (hq : M.raw q 0 ≠ 0) (hm : M.raw (mark s) 0 ≠ 0) (he : M.chart q = M.chart (mark s)) :
    KnownPoint 8 (q 0) (q 1) (q 2) := by
  apply known_of_field_scale s q (inv_ne_zero hq) (inv_ne_zero hm)
  intro i
  have h := congrFun (M.chart_eq_projective he) i
  simpa only [Pi.smul_apply,smul_eq_mul,Pull.incl] using h

section Norm
variable {L : Type} [NormedField L] [IsUltrametricDist L] [CharZero L]
variable {W : ValuationSubring L} {η : L} {A : Pull.M L} {F : Pull.M ℤ}
variable (B : ActualFrame W η A 8 F)

def scale (d : L) : Fin 3 → L := ![251,251,d]

def Fits (s : Bool) (q : Pull.V ℚ) (d : L) : Prop :=
  d ≠ 0 ∧ ‖d‖ ≤ ‖(251:L)‖ ∧ ∀ i j,
    Near ‖scale d j‖ (columns B s q i j) ∧
    ‖t (columns B s q i j) / scale d j - digits s (W.subtype B.I) i j‖ < 1

theorem incompatible_of_actual_leading {q : Pull.V ℚ} {a h k : ℤ}
    (h251 : 0 < ‖(251:L)‖) (hsmall : ‖(251:L)‖ ≤ 1 / 4)
    (ha : a ≠ 0) (hR : SharedRelation (ζ:=η) (N:=A) q a h k)
    (s : Bool) {d : L} (hf : Fits B s q d) : False := by
  classical
  have hi : (W.subtype B.I)^2 = -1 := by
    simpa only [map_pow,map_neg,map_one] using congrArg W.subtype B.I_sq
  have hnz : ∀ j, scale d j ≠ 0 := by
    intro j
    fin_cases j
    · exact norm_pos_iff.mp h251
    · exact norm_pos_iff.mp h251
    · exact hf.1
  have hrad : ∀ j, ‖scale d j‖ ≤ ‖(251:L)‖ := by
    intro j
    fin_cases j
    · exact le_rfl
    · exact le_rfl
    · exact hf.2.1
  have hcoeff : ∃ j : Fin 3, (coeffs s a h k j : L) ≠ 0 := by
    refine ⟨2,?_⟩
    change ((-a:ℤ):L) ≠ 0
    exact_mod_cast (neg_ne_zero.mpr ha)
  have hdet := determinant_unit hi (by linarith : ‖(251:L)‖ < 1) s
  exact Smooth.Leading.excludes_relation 251 h251 hsmall (columns B s q) (scale d)
    (digits s (W.subtype B.I)) hnz hrad (fun i j => (hf.2.2 i j).1) (fun i j => (hf.2.2 i j).2)
    (Smooth.Anchor.independent_of_unit_det _ (digit_entries hi s) hdet) _ hcoeff (projected_relation B hR s)

theorem known_of_actual_leading {q : Pull.V ℚ} {a h k : ℤ} (s : Bool)
    (h251 : 0 < ‖(251:L)‖) (hsmall : ‖(251:L)‖ ≤ 1 / 4)
    (hq : B.raw q 0 ≠ 0) (hm : B.raw (mark s) 0 ≠ 0)
    (ha : a ≠ 0) (hR : SharedRelation (ζ:=η) (N:=A) q a h k)
    (hcert : B.chart q ≠ B.chart (mark s) → ∃ d : L, Fits B s q d) :
    KnownPoint 8 (q 0) (q 1) (q 2) := by
  apply known_of_chart_eq B s hq hm
  by_contra he
  obtain ⟨d,hd⟩ := hcert he
  exact incompatible_of_actual_leading B h251 hsmall ha hR s hd

end Norm
end FctCubeSeven.C9.Odd

end
end JoinC9OddJets

section JoinC9OddDiskFit

/-! Apply the shared true tangent comparison to the two C9 disks.
Disk proximity of the unknown point and the original common global
period relation are explicit inputs, not finite-table conclusions. -/
open scoped Classical
noncomputable section

namespace FctCubeSeven.C9.Odd
open Matrix Octic Smooth.Grid251 Smooth.OddFrame Smooth.NormResidue C5.Formal

private def dyInverse251 (s : Bool) : R := if s then ⟨33565,0⟩ else ⟨28231,0⟩

private theorem dy_check (s : Bool) :
    unitInv (1+3*(normMark251 s).2.1^2*(normMark251 s).2.2) = some (dyInverse251 s) := by
  cases s <;> decide +kernel

variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K]
    {ζ : K} {N : Pull.M K}
variable (M : ActualFrame (integers K) ζ N 8 mainFrame9)

private theorem last_digit (s : Bool) (i : Fin 3) :
    leadingMatrix251 s i 2 = tripleAt (tangentDigits251 s) i := by
  fin_cases i <;> rfl

def FitsFinite (s : Bool) (q : Pull.V ℚ) (d : K) : Prop :=
  d ≠ 0 ∧ ‖d‖ ≤ ‖(251:K)‖ ∧ ∀ i j,
    Near ‖scale d j‖ (columns M s q i j) ∧
    ‖t (columns M s q i j) / scale d j - (M.digitVal (leadingMatrix251 s i j) : K)‖ < 1

theorem fit_of_actual_disk (hr : 0 < ‖(251:K)‖) (hr' : ‖(251:K)‖ ≤ 1/4)
    (h₂ : ‖(2:K)‖ = 1) (s : Bool) {q : Pull.V ℚ}
    (hq : Pull.fi 8 q = 0) (hq0 : M.raw q 0 ≠ 0)
    (hne : M.chart q ≠ M.chart (mark s))
    (hy : ‖M.chart q 1-M.chart (mark s) 1‖ ≤ ‖(251:K)‖)
    (hz : ‖M.chart q 2-M.chart (mark s) 2‖ ≤ ‖(251:K)‖) :
    ∃ d : K, FitsFinite M s q d := by
  have hr₁ : ‖(251:K)‖ < 1 := by linarith
  let _ : IsLocalHom (q251 (K:=K)) := q251_local hr₁
  obtain ⟨hm0,hm⟩ := mark_chart_match M hr₁ s
  have hdy : ‖Smooth.KleinJet.dy (M.chart (mark s) 1) (M.chart (mark s) 2)‖ = 1 :=
    M.dy_unit_of_inverse hm (dy_check s)
  have htrial : vectorTangent (trialSource (normMark251 s)) (normMark251 s) = some (tangentDigits251 s) :=
    tangent_certificate251 s
  obtain ⟨d,hd,hd',hTan⟩ := M.tangent_vector_of_disk hr hr' h₂ hq (mark_fi s)
    hq0 hm0 hne hy hz hm (Or.inl hdy) htrial
  refine ⟨d,hd,hd',?_⟩
  intro i j
  fin_cases j
  · exact actual_anchor_U M hr hr' h₂ s i
  · exact actual_anchor_V M hr hr' h₂ s i
  · change Near ‖d‖ (columns M s q i 2) ∧
      ‖t (columns M s q i 2) / d - (M.digitVal (leadingMatrix251 s i 2) : K)‖ < 1
    rw [last_digit]
    exact hTan i

theorem known_on_actual_disk (hr : 0 < ‖(251:K)‖) (hr' : ‖(251:K)‖ ≤ 1/4)
    (h₂ : ‖(2:K)‖ = 1) (s : Bool) {q : Pull.V ℚ} {a h k : ℤ}
    (hq : Pull.fi 8 q = 0) (hq0 : M.raw q 0 ≠ 0)
    (hy : ‖M.chart q 1-M.chart (mark s) 1‖ ≤ ‖(251:K)‖)
    (hz : ‖M.chart q 2-M.chart (mark s) 2‖ ≤ ‖(251:K)‖)
    (ha : a ≠ 0) (hR : SharedRelation (ζ:=ζ) (N:=N) q a h k) :
    KnownPoint 8 (q 0) (q 1) (q 2) := by
  classical
  have hr₁ : ‖(251:K)‖ < 1 := by linarith
  have hm0 := (mark_chart_match M hr₁ s).1
  by_cases he : M.chart q = M.chart (mark s)
  · exact known_of_chart_eq M s hq0 hm0 he
  exfalso
  obtain ⟨d,hd,hd',hFit⟩ := fit_of_actual_disk M hr hr' h₂ s hq hq0 he hy hz
  have hne : ∀ j, scale d j ≠ 0 := by
    intro j
    fin_cases j
    · exact norm_pos_iff.mp hr
    · exact norm_pos_iff.mp hr
    · exact hd
  have hdepth : ∀ j, ‖scale d j‖ ≤ ‖(251:K)‖ := by
    intro j
    fin_cases j
    · exact le_rfl
    · exact le_rfl
    · exact hd'
  have hc : ∃ j : Fin 3, (coeffs s a h k j : K) ≠ 0 := by
    refine ⟨2,?_⟩
    change ((-a:ℤ):K) ≠ 0
    exact_mod_cast (neg_ne_zero.mpr ha)
  let A := M.digits (leadingMatrix251 s)
  have hA : Smooth.Leading.ResidueIndependent A :=
    Smooth.Anchor.independent_of_unit_det A (M.digit_entry_norm _) (M.digit_det_norm hr₁ _ (finite_matrix_unit s))
  exact Smooth.Leading.excludes_relation 251 hr hr' (columns M s q) (scale d) A hne hdepth
    (fun i j => (hFit i j).1) (fun i j => (hFit i j).2) hA _ hc (projected_relation M hR s)

end FctCubeSeven.C9.Odd

end
end JoinC9OddDiskFit

section JoinC9OddEndpoint

/-! From a single primitive global C9 relation to its two actual
protected disks. This lemma does not construct the rank bound that
supplies the relation. -/
open scoped Classical
noncomputable section

namespace FctCubeSeven.C9.Odd

open Matrix Octic Grid Grid.Sieve GridFrames Smooth.OddFrame Smooth.NormResidue

local instance : Fact (Nat.Prime 251) := ⟨Marks.prime251⟩

private theorem toRat_cast (w : Pull.V ℤ) : toRat w = castVec ℚ w := by
  funext j
  fin_cases j <;> rfl

private theorem shared_to_sieve {K : Type} [Field K] [CharZero K] {ζ : K} {N : Pull.M K}
    {w : Pull.V ℤ} {a h k : ℤ} (hR : SharedRelation (ζ:=ζ) (N:=N) (castVec ℚ w) a h k) :
    GlobalRelation ζ N lane (toRat w) (toRat (Marks.point lane 0))
      (toRat (Marks.point lane 1)) (toRat (Marks.point lane 2)) a h k := by
  have ho : toRat (Marks.point lane 0) = mark false := (toRat_cast _).trans (mark_cast false)
  have hA : toRat (Marks.point lane 1) = mark true := (toRat_cast _).trans (mark_cast true)
  have hB : toRat (Marks.point lane 2) = mark false := (toRat_cast _).trans (mark_cast false)
  rw [ho, hA, hB, toRat_cast]
  exact hR

variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K] [IsAlgClosed K]
    {ζ t₀ : K} {N : Pull.M K}

theorem known_of_global (hζ : IsPrimitiveRoot ζ 7) (hN : KleinTensor.record9.Represents t₀ N)
    (hsmall : ‖(251 : K)‖ ≤ 1 / 4) (w : Pull.V ℤ)
    (hprim : PrimitiveRep (w 0) (w 1) (w 2)) (hq : Quartic 8 (w 0) (w 1) (w 2) = 0)
    {a h k : ℤ} (h3 : ¬3 ∣ a ∨ ¬3 ∣ h ∨ ¬3 ∣ k) (h7 : ¬7 ∣ a ∨ ¬7 ∣ h ∨ ¬7 ∣ k)
    (hR : SharedRelation (ζ:=ζ) (N:=N) (castVec ℚ w) a h k) :
    KnownPoint 8 (w 0) (w 1) (w 2) := by
  have hr : 0 < ‖(251 : K)‖ := norm_pos_iff.mpr (by norm_num)
  have hr₁ : ‖(251 : K)‖ < 1 := by linarith
  let V := integers K
  let F := IsLocalRing.ResidueField V
  let _ : CharP F 251 := residue_char K Marks.prime251 (by simpa only [Nat.cast_ofNat] using hr₁)
  let ρ : V →+* F := IsLocalRing.residue V
  have h2F : (2 : F) ≠ 0 := fun he =>
    (by decide : ¬ (251 : ℕ) ∣ 2) ((CharP.cast_eq_zero_iff F 251 2).mp he)
  have h₂ : ‖(2 : K)‖ = 1 := by
    have he : ρ (2 : V) ≠ 0 := by simpa only [map_ofNat] using h2F
    have hh := (norm_one_iff K (2 : V)).mpr he
    change ‖V.subtype (2 : V)‖ = 1 at hh
    rwa [map_ofNat] at hh
  have seed : Good.Seeds.Matches KleinTensor.record9 251 17394 60180 21783 48377 mainFrame9 :=
    GridSeeds.matches9_251
  obtain ⟨M⟩ := Smooth.OddFrame.realize ρ hζ KleinTensor.record9_ok KleinTensor.record9_registered hN seed
  obtain ⟨ha, r, hr', hrow⟩ := two_lane_filter hζ lane hN w hprim hq h3 h7 (shared_to_sieve hR)
  obtain ⟨s, hs⟩ := anchor_to_row hr'
  have hrow' : RowAt (ZMod 251) mainFrame9 (main lane).g (mainRow s) w := by
    rw [← hs]
    exact hrow
  obtain ⟨hw0, hd⟩ := actual_row_disk M w hr₁ hrow'
  have hq' : Pull.fi 8 (castVec ℚ w) = 0 := by
    simpa only [Pull.fi, castVec] using hq
  exact known_on_actual_disk M hr hsmall h₂ s hq' hw0 (hd 1) (hd 2) ha hR

end FctCubeSeven.C9.Odd

end
end JoinC9OddEndpoint

section JoinC9OddEmbedding

/-! Preserve the exact rank relation into the normed 251-adic image.
The integer coefficients and the rational marks are unchanged. -/
open scoped Classical
noncomputable section

namespace FctCubeSeven.C9.Odd

open Matrix Octic Cyclic Cyclic.Family Cyclic.Special GridFrames Smooth.OddEmbedding Smooth.OddFrame

section Algebraic

variable {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]
    {ζ t₀ : K} {N : Pull.M K}

private theorem marked_clean (hN : KleinTensor.record9.Represents t₀ N)
    {q : Pull.V ℚ} (hq : Pull.fi 8 q = 0) : Clean (N *ᵥ Pull.incl q) := by
  have he := (hN.compatible KleinTensor.record9_registered) q
  rw [hq, Rat.cast_zero, one_mul] at he
  exact he.symm

theorem map_shared_relation (φ : K →ₐ[ℚ] L) (hζ : IsPrimitiveRoot ζ 7)
    (hN : KleinTensor.record9.Represents t₀ N) {q : Pull.V ℚ} (hq : Pull.fi 8 q = 0)
    {a h k : ℤ} (hR : SharedRelation (ζ:=ζ) (N:=N) q a h k) :
    SharedRelation (ζ:=φ ζ) (N:=N.map φ) q a h k := by
  have hq₀ := marked_clean hN hq
  have ho := marked_clean hN (mark_curve false : Pull.fi 8 (mark false) = 0)
  have hA := marked_clean hN (mark_curve true : Pull.fi 8 (mark true) = 0)
  unfold SharedRelation GlobalRelation at hR ⊢
  rw [ite_eq_right (by decide : lane ≠ 0)] at hR ⊢
  funext i j
  have he := congrArg (pointMap φ) (congrFun (congrFun hR i) j)
  simpa only [AtPoint, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply,
    map_add, map_sub, map_neg, map_zsmul, map_nsmul, projection_of_embedding φ hζ hq₀,
    projection_of_embedding φ hζ ho, projection_of_embedding φ hζ hA] using he

end Algebraic

theorem known_from_algebraic_relation {K : Type} [Field K] [CharZero K] [IsAlgClosure ℚ K]
    {ζ t₀ : K} {N : Pull.M K} (hζ : IsPrimitiveRoot ζ 7) (hN : KleinTensor.record9.Represents t₀ N)
    (w : Pull.V ℤ) (hprim : PrimitiveRep (w 0) (w 1) (w 2))
    (hq : Quartic 8 (w 0) (w 1) (w 2) = 0)
    {a h k : ℤ} (h3 : ¬3 ∣ a ∨ ¬3 ∣ h ∨ ¬3 ∣ k) (h7 : ¬7 ∣ a ∨ ¬7 ∣ h ∨ ¬7 ∣ k)
    (hR : SharedRelation (ζ:=ζ) (N:=N) (castVec ℚ w) a h k) :
    KnownPoint 8 (w 0) (w 1) (w 2) := by
  apply with_odd_image (k:=K)
  intro L _ _ _ _ φ hSurj hrad
  have hζ' := hζ.map_of_injective φ.injective
  have hN' := represents_of_surjective φ.toRingHom hSurj hN
  have hq' : Pull.fi 8 (castVec ℚ w) = 0 := by
    simpa only [Pull.fi, castVec] using hq
  have hR' := map_shared_relation φ hζ hN hq' hR
  exact known_of_global hζ' hN' (by rw [hrad]; norm_num) w hprim hq h3 h7 hR'

end FctCubeSeven.C9.Odd

end
end JoinC9OddEmbedding

section JoinC9DyadicResidueGrid

/-!
Explicit arithmetic in the C9 dyadic beta generator. The seven
normalized rows here are finite inputs; their identities with
actual global units and local contact cubics require the separate
DVR and geometric transport. This file makes no rank assertion.
-/
namespace FctCubeSeven.C9.Dyadic

open C5.Octic C5.Octic.Row

def betaOctic : Row := ⟨4333019,29548214,32847458,-70861910,-25969643,-3665606,-174412,-88⟩

def etaRow : Row := ⟨2166510,14774109,16423734,-35430947,-12984812,-1832795,-87201,-42⟩

def betaQuot : Row := ⟨-100218173,45066591,22304124,3491195,174324,87,1,0⟩

def etaQuot : Row := ⟨50109087,-22533294,-11152059,-1745594,-87159,-42,0,0⟩

theorem ramification {A : Type} [CommRing A] {t : A} (h : t^8 = value t betaOctic) :
    (t^2+t+1)^4 = 2*value t etaRow := by
  simp only [betaOctic,etaRow,value,Int.cast_neg,Int.cast_ofNat,Int.cast_zero] at h ⊢
  linear_combination h

theorem beta_remainder {A : Type} [CommRing A] (t : A) :
    t^8-value t betaOctic =
      (t^2+t+1)*value t betaQuot+2*(12801684*t+47942577) := by
  simp only [betaOctic,betaQuot,value,Int.cast_neg,Int.cast_ofNat,Int.cast_zero,Int.cast_one]
  ring

theorem eta_remainder {A : Type} [CommRing A] (t : A) :
    value t etaRow = (t^2+t+1)*value t etaQuot-12801684*t-47942577 := by
  simp only [etaRow,etaQuot,value,Int.cast_neg,Int.cast_ofNat,Int.cast_zero]
  ring

def mulResidue (u v : Row) : Row := rem (Smooth.product betaOctic u v) 4

theorem value_mulResidue {A : Type} [CommRing A] [CharP A 4] {t : A}
    (h : t^8 = value t betaOctic) (u v : Row) :
    value t (mulResidue u v) = value t u*value t v := by
  rw [mulResidue,value_rem,Smooth.product_value h]

def generators : Fin 7 → Row :=
  ![⟨3,3,2,2,3,1,1,1⟩, ⟨0,0,0,1,3,2,0,3⟩, ⟨2,0,1,3,1,0,1,3⟩, ⟨3,2,1,3,1,1,3,2⟩,
    ⟨0,2,1,3,3,0,1,3⟩, ⟨0,1,2,1,1,3,3,3⟩, ⟨1,2,0,2,3,2,2,1⟩]

def includeRow (b : Bool) (x : Row) : Row := if b then x else scalar 1

def selected (n : Fin 128) : Row :=
  (List.finRange 7).foldl (fun u j => mulResidue u (includeRow (n.val.testBit j.val) (generators j))) (scalar 1)

/-- The global valuation vector is 1,0,0,0 and the contact
product valuation vector is 35,32,28. -/
def evenMask (n : Fin 128) : Bool := !(n.val.testBit 0 ^^ n.val.testBit 4)

def scalarCorrection (n : Fin 128) (b c : Bool) : Row :=
  mulResidue (mulResidue (selected n) (includeRow b (rem etaRow 4)))
    (includeRow c (scalar 3))

def code (u : Row) : ℕ :=
  u.a.toNat+4*(u.b.toNat+4*(u.c.toNat+4*(u.d.toNat+4*(u.e.toNat+
    4*(u.f.toNat+4*(u.g.toNat+4*u.h.toNat))))))

def squareCodes : List ℕ := [
  0, 1, 3, 16, 25, 48, 59, 256, 258, 289, 291, 400, 441, 443, 513, 515,
  546, 768, 770, 801, 803, 921, 923, 944, 2186, 2200, 2232, 2321, 2323, 2362, 2472, 2473,
  2474, 2475, 2705, 2728, 2739, 2842, 2865, 2867, 2984, 2985, 2986, 2987, 4096, 4128, 4225, 4259,
  4281, 4395, 4488, 4522, 4624, 4656, 4737, 4761, 4771, 4875, 5009, 5043, 6193, 6298, 6330, 6400,
  6434, 6546, 6561, 6578, 6673, 6792, 6824, 6939, 6969, 7041, 7056, 7088, 8194, 8208, 8240, 8626,
  8633, 8635, 8729, 8736, 8763, 9106, 9113, 9115, 10376, 10385, 10392, 10409, 10411, 10419, 10424, 10513,
  10515, 10520, 10921, 10922, 10923, 11057, 11059, 11064, 12288, 12320, 12419, 12443, 12449, 12553, 12689, 12723,
  12816, 12848, 12931, 12961, 12987, 13097, 13192, 13226, 14355, 14490, 14522, 14619, 14649, 14723, 14736, 14768,
  14899, 14984, 15016, 15104, 15138, 15250, 15267, 15282, 32777, 32779, 32794, 32810, 32826, 33064, 33066, 33176,
  33288, 33289, 33291, 33297, 33331, 33576, 33578, 33720, 34962, 34969, 34976, 34994, 35003, 35122, 35200, 35202,
  35458, 35602, 35712, 35714, 36872, 36890, 36904, 36922, 37003, 37009, 37033, 37136, 37153, 37168, 37515, 37545,
  37553, 37633, 37650, 37682, 37762, 37785, 37792, 37819, 38937, 39339, 39481, 39552, 39568, 39584, 39600, 39690,
  39699, 39720, 39729, 39819, 40977, 40986, 41000, 41011, 41018, 41257, 41259, 41402, 41482, 41769, 41771, 41882,
  43154, 43169, 43170, 43171, 43186, 43280, 43425, 43427, 43648, 43673, 43681, 43683, 43707, 43824, 43937, 43939,
  45064, 45082, 45096, 45114, 45193, 45227, 45235, 45315, 45330, 45362, 45442, 45465, 45472, 45499, 45705, 45715,
  45739, 45840, 45859, 45872, 47163, 47370, 47379, 47400, 47409, 47497, 47643, 47744, 47760, 47776, 47792, 48041
]

theorem square_residue (r : Fin 256) :
    squareCodes.contains (code (mulResidue (digits 2 r.val) (digits 2 r.val))) = true := by
  exact (by decide +kernel : ∀ x : Fin 256,
    squareCodes.contains (code (mulResidue (digits 2 x.val) (digits 2 x.val))) = true) r

theorem nontrivial_excluded (n : Fin 128) (b c : Bool) (hp : evenMask n = true) (hn : n ≠ 0) :
    squareCodes.contains (code (scalarCorrection n b c)) = false := by
  exact (by decide +kernel : ∀ x : Fin 128, ∀ b c : Bool, evenMask x = true → x ≠ 0 →
    squareCodes.contains (code (scalarCorrection x b c)) = false) n b c hp hn

theorem residue_obstruction (n : Fin 128) (b c : Bool) (r : Fin 256)
    (hp : evenMask n = true)
    (h : scalarCorrection n b c = mulResidue (digits 2 r.val) (digits 2 r.val)) : n = 0 := by
  by_contra hn
  have hf := nontrivial_excluded n b c hp hn
  rw [h, square_residue] at hf
  contradiction

end FctCubeSeven.C9.Dyadic

end JoinC9DyadicResidueGrid

section JoinC9DyadicProfile

/-! A concrete degree-eight dyadic order for C9. Its beta generator is
the fifth indexed element of the archived lattice. The inverse row
returns beta from the original theta, without an implicit basis change. -/
namespace FctCubeSeven.C9.Dyadic
open C5.Octic C5.Octic.Row

theorem eta_char {A : Type} [CommRing A] (x : A) (h2 : (2:A)=0)
    (h : x^2+x+1=0) : value x etaRow=1 := by
  rw [eta_remainder, h, zero_mul]
  linear_combination (-6400842*x-23971289)*h2

def profile : OcticTwo.Profile where
  octic := betaOctic
  etaRow := etaRow
  ram := by
    intro A _ x hx
    exact ramification hx
  etaChar := by
    intro A _ x h2 hx
    exact eta_char x h2 hx

def thetaRow : Row :=
  ⟨625738495519063118329241807129224877,1737745599182450451987686786121259708,
    -2323092299495719904631479037397255539,-899588057785481215548578811192772181,
    -129891283259793194317542668587556602,-6251356910541921260910491862486708,
    -3145867199319055456515181475011,-35846823784874591010987638834⟩

def thetaDen : ℤ := 9089112058907238060495475947836229
def betaBack : Row := ⟨35016,-85961,-314126,-252158,-32708,29265,3961,-1981⟩

def thetaDatum : Smooth.Datum :=
  ⟨thetaRow,thetaDen,Smooth.original 2,betaBack,127⟩

theorem thetaDen_odd : ¬ (2:ℤ) ∣ thetaDen := by decide +kernel

theorem theta_valid : Smooth.Valid profile.octic thetaDatum = true := by decide +kernel

theorem theta_root {A : Type} [Field A] [CharZero A] {t : A}
    (ht : t^8 = value t betaOctic) :
    (value t thetaRow / (thetaDen:A))^8 =
      value (value t thetaRow / (thetaDen:A)) (Smooth.original 2) :=
  Smooth.root_eq ht (u:=thetaRow) (d:=thetaDen) (c:=Smooth.original 2)
    (Bool.and_eq_true_iff.mp theta_valid).1

theorem beta_recovered {A : Type} [Field A] [CharZero A] {t : A}
    (ht : t^8 = value t betaOctic) :
    value (value t thetaRow / (thetaDen:A)) betaBack / ((127:ℤ):A) = t :=
  Smooth.recover_eq ht (u:=thetaRow) (d:=thetaDen) (r:=betaBack) (b:=127)
    (by decide +kernel) (Bool.and_eq_true_iff.mp theta_valid).2

end FctCubeSeven.C9.Dyadic

end JoinC9DyadicProfile

section JoinC9DyadicPoints

/-! For the ninth curve, x is fixed at two. The second chart has
two distinct simple roots at the prime two. The resulting points
are later compared to the registered mark with coordinates 1,1,0. -/
namespace FctCubeSeven.C9.Dyadic

open Polynomial

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

def chartX : Fin 3 → ℤ := ![2,2,2]
def chartY : Fin 3 → ℤ := ![-2,1,1]
def chartZ : Fin 3 → ℤ := ![0,0,0]
def stride : Fin 3 → ℤ := ![1,2,2]
def factor : Fin 3 → ℤ := ![4,4,4]

def curve {R : Type} [CommRing R] (x y z : R) : R :=
  2*x^4 + 4*x^3*y - 4*x^3*z - 3*x^2*y^2 - 6*x^2*y*z + 6*x^2*z^2
    - x*y^3 - 6*x*y*z^2 - 2*y^4 + 2*y^3*z - 3*y^2*z^2 + 6*y*z^3

def cubic : Fin 3 → ℤ[X] :=
  ![C (-24 : ℤ) + C (9 : ℤ)*X^2 + C (-3 : ℤ)*X^3,
    C (12 : ℤ) + C (-27 : ℤ)*X + C (9 : ℤ)*X^2 + C (12 : ℤ)*X^3,
    C (12 : ℤ) + C (-27 : ℤ)*X + C (9 : ℤ)*X^2 + C (12 : ℤ)*X^3]

def centre : Fin 3 → ℤ := ![4152558267,2577903892,974101587]

private def shifted : Fin 3 → ℤ[X] :=
  ![C (-200063835011208854688 : ℤ) + C (-155193661372724340795 : ℤ)*X
      + C (-40128979381210054656 : ℤ)*X^2 + C (-3458764513820540928 : ℤ)*X^3,
    C (191461537810755082140 : ℤ) + C (239241185196397185933 : ℤ)*X
      + C (99648116185003720704 : ℤ)*X^2 + C (13835058055282163712 : ℤ)*X^3,
    C (10329852711192613680 : ℤ) + C (34159460482186897023 : ℤ)*X
      + C (37653610141983965184 : ℤ)*X^2 + C (13835058055282163712 : ℤ)*X^3]
private def constant : Fin 3 → ℤ :=
  ![-200063835011208854688,191461537810755082140,10329852711192613680]
private def linear : Fin 3 → ℤ :=
  ![-155193661372724340795,239241185196397185933,34159460482186897023]

theorem chart_equation {R : Type} [CommRing R] (i : Fin 3) (w : R) :
    curve (chartX i : R) (chartY i : R) ((chartZ i : R)+(stride i : R)*w)
      = (factor i : R)*(cubic i).aeval w := by
  fin_cases i <;>
    simp [curve,chartX,chartY,chartZ,stride,factor,cubic,aeval_X,map_ofNat] <;> ring

private theorem scaled (j : Fin 3) :
    (cubic j).comp (C (centre j)+C ((2:ℤ)^30)*X)=C ((2:ℤ)^30)*shifted j := by
  fin_cases j <;> simp [cubic,shifted,centre,add_comp,mul_comp,pow_comp] <;> ring

private theorem atZero (j : Fin 3) : (shifted j).aeval (0:ℤ_[2])=(constant j:ℤ_[2]) := by
  fin_cases j <;> simp [shifted,constant,map_ofNat]

private theorem derivZero (j : Fin 3) :
    (shifted j).derivative.aeval (0:ℤ_[2])=(linear j:ℤ_[2]) := by
  fin_cases j <;> simp [shifted,linear,derivative_mul,derivative_pow,map_ofNat]

private theorem constant_even (j : Fin 3) : (2:ℤ)∣constant j := by
  fin_cases j <;> decide +kernel

private theorem linear_odd (j : Fin 3) : ¬ (2:ℤ)∣linear j := by
  fin_cases j <;> decide +kernel

theorem root_near (j : Fin 3) :
    ∃ w : ℤ_[2], (cubic j).aeval ((centre j:ℤ_[2])+2^30*w)=0 := by
  have hB : ‖(linear j:ℤ_[2])‖=1 := le_antisymm (PadicInt.norm_le_one _)
    (le_of_not_gt (mt (PadicInt.norm_int_lt_one_iff_dvd (linear j)).mp (linear_odd j)))
  have h : ‖(shifted j).aeval (0:ℤ_[2])‖ < ‖(shifted j).derivative.aeval (0:ℤ_[2])‖^2 := by
    rw [atZero,derivZero,hB,one_pow]
    exact (PadicInt.norm_int_lt_one_iff_dvd _).mpr (constant_even j)
  obtain ⟨u,hu,_⟩ := hensels_lemma h
  have he := congrArg (fun p : ℤ[X] => p.aeval u) (scaled j)
  have harg : (C (centre j)+C ((2:ℤ)^30)*X : ℤ[X]).aeval u =
      (centre j:ℤ_[2])+2^30*u := by
    rw [map_add,map_mul,aeval_C,aeval_C,aeval_X]
    change (centre j:ℤ_[2])+(((2:ℤ)^30:ℤ):ℤ_[2])*u=_
    simp only [Int.cast_pow,Int.cast_ofNat]
  rw [aeval_comp,harg,map_mul,hu,mul_zero] at he
  exact ⟨u,he⟩

def seed (i : Fin 3) : ℤ := chartZ i+stride i*centre i

theorem point_near (i : Fin 3) :
    ∃ w : ℤ_[2], curve (chartX i : ℤ_[2]) (chartY i : ℤ_[2])
      ((seed i : ℤ_[2])+((stride i : ℤ_[2])*2^30)*w) = 0 := by
  obtain ⟨w,hw⟩ := root_near i
  refine ⟨w,?_⟩
  have hz : (seed i : ℤ_[2])+((stride i : ℤ_[2])*2^30)*w =
      (chartZ i:ℤ_[2])+(stride i:ℤ_[2])*((centre i:ℤ_[2])+2^30*w) := by
    simp only [seed,Int.cast_add,Int.cast_mul]
    ring
  rw [hz,chart_equation,hw,mul_zero]

end
end FctCubeSeven.C9.Dyadic

end JoinC9DyadicPoints

section JoinC9DyadicData

/-! Exact cleared coordinates. Each of the four global rows uses
the original to global and then the dyadic to original change of
basis. The anchor of the local contact product is not the origin
of the odd sieve. It is the second rational mark. -/
namespace FctCubeSeven.C9.Dyadic
open C5.Octic C5.Octic.Row KleinTensor

open OcticTwo

def globalNum (i : Fin 4) : Row :=
  OcticTwo.transform betaOctic thetaRow thetaDen
    (OcticTwo.transform (Smooth.original 2) (Smooth.genData 2).num (Smooth.genData 2).den
      (Smooth.markers 2 (Smooth.markIndex 2 i)).num)

def globalDen : ℤ := thetaDen^8*((Smooth.genData 2).den^8*126)
def globalOdd : ℤ := globalDen/2

def globalRow (i : Fin 4) : Row := generators (Fin.castLE (by decide : (4:ℕ) ≤ 7) i)
def globalOrd (i : Fin 4) : ℕ := ![1,0,0,0] i
def globalRem (i : Fin 4) : ℕ := ![3,0,0,0] i
def globalK (i : Fin 4) : ℕ := ![1,0,0,0] i

theorem globalDen_twos : globalDen = 2^1*globalOdd := by decide +kernel
theorem globalOdd_unit : ¬ (2:ℤ)∣globalOdd := by decide +kernel

theorem global_exponents (i : Fin 4) : globalOrd i+globalRem i=4*globalK i := by
  fin_cases i <;> decide

theorem global_rows (i : Fin 4) :
    rem (Smooth.product betaOctic (globalNum i) (rowPower betaOctic parameterRow (globalRem i)))
      (2^(1+globalK i+2)) =
    rem (scaleRow (globalDen*2^globalK i)
      (Smooth.product betaOctic (rowPower betaOctic etaRow (globalK i)) (globalRow i))) (2^(1+globalK i+2)) := by
  apply matched
  fin_cases i <;> decide +kernel

def seedNum (i : Fin 3) : Row :=
  Smooth.product (Smooth.original 2)
    (contactRow record9.N (chartX i) (chartY i) (seed i))
    (contactRow record9.N 1 1 0)

def testNum (i : Fin 3) : Row := OcticTwo.transform betaOctic thetaRow thetaDen (seedNum i)
def testDen : ℤ := thetaDen^8
def testRow (i : Fin 3) : Row := generators (Fin.natAdd 4 i)
def testOrd (i : Fin 3) : ℕ := ![35,32,28] i
def testRem (i : Fin 3) : ℕ := ![1,0,0] i
def testK (i : Fin 3) : ℕ := ![9,8,7] i

theorem testDen_odd : ¬ (2:ℤ) ∣ testDen := by decide +kernel

theorem test_exponents (i : Fin 3) : testOrd i+testRem i=4*testK i := by
  fin_cases i <;> decide

theorem test_margin (i : Fin 3) : testK i + 2 ≤ 30 := by fin_cases i <;> decide

theorem test_rows (i : Fin 3) :
    rem (Smooth.product betaOctic (testNum i) (rowPower betaOctic parameterRow (testRem i))) (2^(testK i+2)) =
    rem (scaleRow (testDen*2^testK i)
      (Smooth.product betaOctic (rowPower betaOctic etaRow (testK i)) (testRow i))) (2^(testK i+2)) := by
  apply matched
  fin_cases i <;> decide +kernel

def globalInverse (i : Fin 4) : Row :=
  ![⟨2,2,1,1,2,2,1,1⟩,⟨3,3,1,0,0,1,0,1⟩,⟨3,1,0,0,2,0,1,0⟩,⟨1,0,2,1,1,2,0,0⟩] i

def testInverse (i : Fin 3) : Row :=
  ![⟨3,1,2,2,2,0,3,0⟩,⟨0,2,3,0,0,0,2,1⟩,⟨3,3,1,3,0,1,3,3⟩] i

theorem global_inverse (i : Fin 4) : mulResidue (globalRow i) (globalInverse i)=scalar 1 := by
  apply matched
  fin_cases i <;> decide +kernel

theorem test_inverse (i : Fin 3) : mulResidue (testRow i) (testInverse i)=scalar 1 := by
  apply matched
  fin_cases i <;> decide +kernel

end FctCubeSeven.C9.Dyadic

end JoinC9DyadicData

section JoinC9DyadicLink

/-! The original C9 labels, not merely the beta power basis,
are transported to the same dyadic factor. -/
namespace FctCubeSeven.C9.Dyadic
open C5.Octic.Row NumberField

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

def link : OcticTwo.Link profile 2 := ⟨thetaDatum,theta_valid,rfl⟩

theorem origin_eq : link.origin^8 = value link.origin (Smooth.original 2) :=
  link.origin_eq

variable {K : Type} [Field K] [NumberField K]
variable (θ : 𝓞 K) (hθ : θ^8=value θ (Smooth.original 2))
    (P : PowerBasis ℚ K) (hp : P.gen=(θ:K)) (hd : P.dim=8)
    (L : Type) [Field L] [CharZero L] [Algebra ℚ_[2] L] [IsAlgClosure ℚ_[2] L]

include hp hθ hd in
theorem all_labels :
    Function.Bijective (fun σ : OcticTwo.LocalField profile →ₐ[ℚ_[2]] L =>
      (σ.toRingHom.comp (link.globalEmbedding θ hθ P hp).toRingHom).toRatAlgHom) :=
  link.all_labels θ hθ P hp hd L

include hp hθ hd in
theorem label_transitive (s t : K →ₐ[ℚ] L) :
    ∃ g : Gal(L/ℚ_[2]), (g.toRingHom.comp s.toRingHom).toRatAlgHom=t :=
  link.label_transitive θ hθ P hp hd L s t

end
end FctCubeSeven.C9.Dyadic

end JoinC9DyadicLink

section JoinC9DyadicMarkers

/-! Interpret the seven integer numerators in the actual local field.
In particular one never evaluates a global marker on the beta root. -/
namespace FctCubeSeven.C9.Dyadic
open C5.Octic C5.Octic.Row NumberField KleinTensor

noncomputable section
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

abbrev Field9 := OcticTwo.LocalField profile
abbrev root9 : Field9 := OcticTwo.uniformRoot profile

theorem root9_eq : root9^8 = value root9 betaOctic := OcticTwo.uniformRoot_eq profile

private theorem hd : thetaDen ≠ 0 := by decide +kernel
private theorem hd' : (thetaDen:Field9) ≠ 0 := by exact_mod_cast hd
private theorem hg : (Smooth.genData 2).den ≠ 0 := by decide +kernel
private theorem hg' : ((Smooth.genData 2).den:Field9) ≠ 0 := by exact_mod_cast hg

private theorem marker_den (i : Fin 4) :
    (Smooth.markers 2 (Smooth.markIndex 2 i)).den = 126 := by
  fin_cases i <;> rfl

private theorem marker_value (i : Fin 4) :
    value root9 (globalNum i) / (globalDen:Field9) =
      value (value link.origin (Smooth.genData 2).num/((Smooth.genData 2).den:Field9))
        (Smooth.markers 2 (Smooth.markIndex 2 i)).num / ((126:ℤ):Field9) := by
  rw [globalNum,OcticTwo.value_transform root9_eq _ hd]
  change (thetaDen:Field9)^8 * value link.origin _ / (globalDen:Field9) = _
  rw [OcticTwo.value_transform origin_eq _ hg,globalDen,Int.cast_mul,Int.cast_pow,
    Int.cast_mul,Int.cast_pow,mul_div_mul_left _ _ (pow_ne_zero _ hd'),
    mul_div_mul_left _ _ (pow_ne_zero _ hg')]

theorem value_global_mark {K : Type} [Field K] [NumberField K]
    (θ : 𝓞 K) (hθ : θ^8=value θ (Smooth.original 2))
    (P : PowerBasis ℚ K) (hp : P.gen=(θ:K)) (i : Fin 4) :
    link.globalEmbedding θ hθ P hp (Smooth.unitVal 2 θ hθ i) =
      value root9 (globalNum i)/(globalDen:Field9) := by
  let j := link.globalEmbedding θ hθ P hp
  have hjv (t : K) (u : Row) : j (value t u)=value (j t) u := value_map j.toRingHom t u
  have hj : j (θ:K)=link.origin := link.globalEmbedding_gen θ hθ P hp
  have hα : j (Smooth.generator 2 θ hθ:K)=
      value link.origin (Smooth.genData 2).num/((Smooth.genData 2).den:Field9) := by
    change j (value (θ:K) (Smooth.genData 2).num/((Smooth.genData 2).den:K))=_
    rw [map_div₀,hjv,hj,map_intCast]
  have hfalse : ¬ ((2:Fin 4)=3 ∧ i=0) := fun h => (by decide : (2:Fin 4)≠3) h.1
  unfold Smooth.unitVal
  rw [if_neg hfalse]
  change j (value (Smooth.generator 2 θ hθ:K) (Smooth.markers 2 (Smooth.markIndex 2 i)).num/
    ((Smooth.markers 2 (Smooth.markIndex 2 i)).den:K))=_
  rw [map_div₀,hjv,map_intCast,hα,marker_den,marker_value]

theorem value_seed_product (i : Fin 3) :
    value root9 (testNum i)/(testDen:Field9) =
      record9.cub link.origin ![(chartX i:Field9),(chartY i:Field9),(seed i:Field9)] *
        record9.cub link.origin ![1,1,0] := by
  rw [testNum,OcticTwo.value_transform root9_eq _ hd,testDen,Int.cast_pow,
    mul_div_cancel_left₀ _ (pow_ne_zero _ hd')]
  change value link.origin (seedNum i) = _
  rw [seedNum,Smooth.product_value origin_eq,OcticTwo.value_contactRow,
    OcticTwo.value_contactRow,Int.cast_one,Int.cast_zero]
  rfl

def contact (i : Fin 3) (w : ℤ_[2]) : Field9 :=
  record9.cub link.origin ![(chartX i:Field9),(chartY i:Field9),
    (seed i:Field9)+((stride i:Field9)*2^30)*algebraMap ℚ_[2] Field9 (w:ℚ_[2])] *
    record9.cub link.origin ![1,1,0]

end
end FctCubeSeven.C9.Dyadic

end JoinC9DyadicMarkers

section JoinC9DyadicWitness

/-! Four global marker images and all three moving contact products in
the actual dyadic field. The valuation of the first point is odd. -/
namespace FctCubeSeven.C9.Dyadic
open C5.Octic C5.Octic.Row KleinTensor
noncomputable section
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

theorem global_num_witness (i : Fin 4) :
    OcticTwo.Witness profile (globalOrd i) (globalRow i)
      (value root9 (globalNum i)/(globalDen:Field9)) := by
  exact OcticTwo.global_witness profile (N:=globalNum i) (U:=globalRow i) (V:=globalInverse i)
    (global_exponents i) globalDen_twos globalOdd_unit (global_inverse i) (global_rows i)

theorem test_num_witness (i : Fin 3) :
    OcticTwo.Witness profile (testOrd i) (testRow i)
      (value root9 (testNum i)/(testDen:Field9)) := by
  refine OcticTwo.global_witness profile (N:=testNum i) (U:=testRow i) (V:=testInverse i)
    (d:=0) (D:=testDen) (odd:=testDen) (test_exponents i) (by simp) testDen_odd (test_inverse i) ?_
  rw [zero_add]
  exact test_rows i

theorem test_contact_witness (i : Fin 3) (w : ℤ_[2]) :
    OcticTwo.Witness profile (testOrd i) (testRow i) (contact i w) := by
  have h := test_num_witness i
  rw [value_seed_product] at h
  have hk : testOrd i≤4*testK i := by have e := test_exponents i; omega
  have hs := OcticTwo.contact_witness link record9 hk (test_margin i)
    (chartX i) (chartY i) (seed i) 0 0 (stride i) 1 1 0 w
    (by simpa only [Int.cast_zero,Int.cast_one] using h)
  simpa only [contact,Int.cast_zero,Int.cast_one,zero_mul,add_zero] using hs

end
end FctCubeSeven.C9.Dyadic

end JoinC9DyadicWitness

section JoinC9DyadicPair

/-! Paired global and dyadic models for C9. This stage uses the
actual registered curve and is independent of the arithmetic
classification and the separate odd-prime reduction grids. -/
namespace FctCubeSeven.GridFrames

open Matrix NumberField Octic Octic.Flex Cyclic Cyclic.Special KleinTensor
open C5.Realization
open scoped Classical

noncomputable section

variable {K k L:Type} [Field K] [NumberField K] [Field k] [CharZero k] [IsAlgClosed k]
    [Field L] [CharZero L] [Algebra ℚ_[2] L] [IsAlgClosed L]

structure C9Pair (θ:𝓞 K) (ζ:k) (φ:k→ₐ[ℚ]L) where
  N : Pull.M k
  t : k
  lab : (K→ₐ[ℚ]k)≃Idx
  loc : (K→ₐ[ℚ]L)≃Idx
  globalRep : record9.Represents t N
  localRep : record9.Represents (φ t) (N.map φ)
  globalLabels : ∀ t, record9.Linked 8 ζ N (t (θ:K)) (lab t)
  localLabels : ∀ t, record9.Linked 8 (φ ζ) (N.map φ) (t (θ:K)) (loc t)
  labelAgreement : ∀ t, loc (φ.comp t)=lab t
  s : ∀ g:Gal(k/ℚ), Motion ζ g (Cyclic.Passport.move N g)
  u : ∀ g:Gal(L/ℚ_[2]), Motion (φ ζ) (restrictionQ g) (Cyclic.Passport.move (N.map φ) (restrictionQ g))

theorem c9_pair (θ:𝓞 K) (hθ:θ^8=C5.Octic.Row.value θ (Smooth.original 2))
    (P:PowerBasis ℚ K) (hp:P.gen=(θ:K)) (hd:P.dim=8) {ζ:k} (hz:IsPrimitiveRoot ζ 7)
    (φ:k→ₐ[ℚ]L) : Nonempty (C9Pair θ ζ φ) := by
  have hθ' : (θ:K)^8=C5.Octic.Row.value (θ:K) record9.T := by
    rw [show record9.T=Smooth.original 2 from rfl]
    simpa only [map_pow,C5.Octic.Row.value_map] using
      congrArg (algebraMap (𝓞 K) K) hθ
  obtain ⟨N,t,lab,loc,hN,hL,hG,hD,hC⟩ := record9_registered.paired record9_ok hθ' P hp hd hz φ
  let s := fun g:Gal(k/ℚ) => Classical.choice (motions hz (hN.compatible record9_registered)
    hN.unit record9.anchor (hN.above record9_registered) g)
  let u := fun g:Gal(L/ℚ_[2]) => Classical.choice
    (motions (hz.map_of_injective φ.injective) (hL.compatible record9_registered)
      hL.unit record9.anchor (hL.above record9_registered) (restrictionQ g))
  exact ⟨⟨N,t,lab,loc,hN,hL,hG,hD,hC,s,u⟩⟩

variable {θ:𝓞 K} {ζ:k} {φ:k→ₐ[ℚ]L}

theorem C9Pair.global_action (m:C9Pair θ ζ φ) (hz:IsPrimitiveRoot ζ 7)
    (g:Gal(k/ℚ)) (t:K→ₐ[ℚ]k) : (m.s g).label (m.lab t)=m.lab (g.toAlgHom.comp t) :=
  Entry.Linked.motion record9_registered record9_ok hz m.globalRep m.globalLabels g (m.s g) t

theorem C9Pair.local_action (m:C9Pair θ ζ φ) (hz:IsPrimitiveRoot ζ 7)
    (g:Gal(L/ℚ_[2])) (t:K→ₐ[ℚ]L) :
    (m.u g).label (m.loc t)=m.loc (translate g t) :=
  Entry.Linked.motion record9_registered record9_ok
    (hz.map_of_injective φ.injective)
    m.localRep m.localLabels (restrictionQ g) (m.u g) t

theorem C9Pair.restrict [IsAlgClosure ℚ k] (m:C9Pair θ ζ φ) (hz:IsPrimitiveRoot ζ 7) :
    Nonempty (Restriction φ (fun g:Gal(k/ℚ)=>g) (fun g=>(m.s g).label)
      restrictionQ (fun g=>(m.u g).label)) := by
  obtain ⟨r,hr,hr'⟩ := restrict_motion hz m.globalRep.unit record9.anchor
    (m.globalRep.above record9_registered) φ restrictionQ m.s m.u
  exact ⟨⟨r,hr,hr'⟩⟩


end
end FctCubeSeven.GridFrames

end JoinC9DyadicPair

section JoinC9DyadicAway

/-! The three C9 charts lie away from the flex contacts and the
scale denominator. Integer Bezout identities prove nonvanishing
on the entire three exact univariate zero loci. -/
namespace FctCubeSeven.C9.Dyadic

open FctCubeSeven.Octic FctCubeSeven.Octic.Pull Matrix Cyclic.Family KleinTensor
open scoped Classical

noncomputable section

variable {L : Type} [Field L] [CharZero L]

def hessian (x y z : L) : Pull.M L :=
  sym (24*x^2+24*x*y-24*x*z-6*y^2-12*y*z+12*z^2)
    (-6*x^2-6*x*y-24*y^2+12*y*z-6*z^2)
    (12*x^2-12*x*y-6*y^2+36*y*z)
    (12*x^2-12*x*y-12*x*z-3*y^2-6*z^2)
    (-12*x^2-12*x*y+24*x*z-12*y*z)
    (-6*x^2-12*x*z+6*y^2-12*y*z+18*z^2)

theorem curve_agrees (v : Pull.V L) :
    record9.form v=curve (v 0) (v 1) (v 2) := by
  norm_num [KleinTensor.Entry.form,Form4.val,record9,curve]
  ring

theorem hessian_pull {t : L} {N : Pull.M L} (hN : record9.Represents t N) (v : Pull.V L) :
    hessian (v 0) (v 1) (v 2)=Octic.Pull.mat N (D (N *ᵥ v)) 1 := by
  unfold hessian
  apply ext_m (symm _ _ _ _ _ _) (self_adjoint N _ 1 (symm _ _ _ _ _ _))
  intro q
  rw [form_mat,one_mul]
  change form (sym _ _ _ _ _ _) (incl q)=form (D (N *ᵥ v)) (N *ᵥ incl q)
  rw [D_formula,←mulVec_add,←mulVec_sub]
  simp only [hN.quartic,curve_agrees,Pi.add_apply,Pi.sub_apply,form_sym,curve]
  ring

theorem away_at {t : L} {N : Pull.M L} (hN : record9.Represents t N)
    (j : Fin 3) {z : L} (hq : curve (chartX j : L) (chartY j : L) z=0) :
    Pull.H (N *ᵥ ![(chartX j : L),(chartY j : L),z]) ≠ 0 := by
  intro hh
  have hr := congrArg (fun A : Pull.M L => six A)
    (hessian_pull hN ![(chartX j : L),(chartY j : L),z])
  simp only [six_mat,six_D,one_pow,one_mul,hh,mul_zero,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] at hr
  have he : (hessian (chartX j : L) (chartY j : L) z).det=0 := by
    unfold six at hr
    simpa using (div_eq_iff (by norm_num : (54:L)≠0)).mp hr
  fin_cases j <;> norm_num [chartX,chartY,curve,hessian,det_fin_three,sym] at hq he
  · have h0 : (2661351552 : L)=0 := by
      linear_combination (63504*z^5 + 30132*z^4 + 134784*z^3 - 5184000*z^2 - 2962656*z - 27234144)*hq+(-196*z^2 + 495*z - 137)*he
    norm_num at h0
  · have h0 : (2274584184306 : L)=0 := by
      linear_combination (362268288*z^5 - 2307599280*z^4 + 10602021312*z^3 - 18212418432*z^2 - 26081985744*z + 71247631752)*hq+(559056*z^2 + 631810*z - 6992845)*he
    norm_num at h0
  · have h0 : (2274584184306 : L)=0 := by
      linear_combination (362268288*z^5 - 2307599280*z^4 + 10602021312*z^3 - 18212418432*z^2 - 26081985744*z + 71247631752)*hq+(559056*z^2 + 631810*z - 6992845)*he
    norm_num at h0

theorem scale_at (j : Fin 3) {z : L} (hq : curve (chartX j : L) (chartY j : L) z=0) :
    record9.scale ![(chartX j : L),(chartY j : L),z] ≠ 0 := by
  intro he
  fin_cases j <;> norm_num [chartX,chartY,curve,KleinTensor.Entry.scale,Form3.val,record9] at hq he
  · have h0 : (1521252224096619785736923083289531928497939170780445185662808199530777084772702568045355971807950618462208 : L)=0 := by
      linear_combination (63385509337359157739038461803730497020747465449185216069283674980449045198862607001889832158664609102592 - 21128503112453052579679487267910165673582488483061738689761224993483015066287535667296610719554869700864*z)*hq+(-z^2 + 4*z - 6)*he
    norm_num at h0
  · have h0 : (3042504448193239571473846166579063856995878341560890371325616399061554169545405136090711943615901236924416 : L)=0 := by
      linear_combination (42257006224906105159358974535820331347164976966123477379522449986966030132575071334593221439109739401728*z + 105642515562265262898397436339550828367912442415308693448806124967415075331437678336483053597774348504320)*hq+(2*z^2 + 3*z - 2)*he
    norm_num at h0
  · have h0 : (3042504448193239571473846166579063856995878341560890371325616399061554169545405136090711943615901236924416 : L)=0 := by
      linear_combination (42257006224906105159358974535820331347164976966123477379522449986966030132575071334593221439109739401728*z + 105642515562265262898397436339550828367912442415308693448806124967415075331437678336483053597774348504320)*hq+(2*z^2 + 3*z - 2)*he
    norm_num at h0

end
end FctCubeSeven.C9.Dyadic

end JoinC9DyadicAway

section JoinC9DyadicSources

/-! Three invariant local degree-zero sources for the actual C9 frame.
The contact-ratio formula is kept separate from integral normalization. -/
namespace FctCubeSeven.C9.Dyadic

open Matrix Octic Octic.Pull NumberField Cyclic.Special KleinDiv.Fibre KleinTensor
open GridFrames C5.Realization
open scoped Classical
noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

variable {K k L : Type} [Field K] [NumberField K] [Field k] [CharZero k] [IsAlgClosed k]
    [Field L] [CharZero L] [Algebra ℚ_[2] L] [IsAlgClosed L]
    {θ : 𝓞 K} {ζ : k} {φ : k→ₐ[ℚ]L}

def sourceX (i : Fin 3) (w : ℤ_[2]) : Pull.V L :=
  ![(chartX i:L),(chartY i:L),(seed i:L)+((stride i:L)*2^30)*algebraMap ℚ_[2] L (w:ℚ_[2])]

def sourceBase : Pull.V L := Pull.incl record9.anchor

omit [CharZero L] [Algebra ℚ_[2] L] [IsAlgClosed L] in
theorem sourceBase_vector : (sourceBase : Pull.V L)=![1,1,0] := by
  rw [sourceBase,Entry.anchor_eq]
  change KleinTensor.embed (⟨1,1,0⟩ : Form1 ℤ)=(![1,1,0] : Pull.V L)
  simp [KleinTensor.embed]

def chartOK (i : Fin 3) (w : ℤ_[2]) : Prop :=
  curve (chartX i:ℤ_[2]) (chartY i:ℤ_[2]) ((seed i:ℤ_[2])+((stride i:ℤ_[2])*2^30)*w)=0

theorem exists_chart (i : Fin 3) : ∃ w : ℤ_[2], chartOK i w := point_near i

omit [CharZero L] [IsAlgClosed L] in
private theorem form_source (i : Fin 3) (w : ℤ_[2]) (hw : chartOK i w) :
    curve ((sourceX (L:=L) i w) 0) ((sourceX (L:=L) i w) 1) ((sourceX (L:=L) i w) 2)=0 := by
  let f := (algebraMap ℚ_[2] L).comp (algebraMap ℤ_[2] ℚ_[2])
  unfold chartOK at hw
  have h := congrArg f hw
  change curve (chartX i:L) (chartY i:L)
    ((seed i:L)+((stride i:L)*2^30)*algebraMap ℚ_[2] L (w:ℚ_[2]))=0
  simpa only [curve,map_add,map_sub,map_mul,map_pow,map_intCast,map_ofNat,
    map_neg,map_zero,RingHom.comp_apply,PadicInt.algebraMap_apply,f] using h

private theorem fixed_sourceX (g : Gal(L/ℚ_[2])) (i : Fin 3) (w : ℤ_[2]) :
    restrictionQ g ∘ sourceX (L:=L) i w=sourceX i w := by
  have hw : restrictionQ g (algebraMap ℚ_[2] L (w:ℚ_[2]))=algebraMap ℚ_[2] L (w:ℚ_[2]) :=
    g.commutes _
  funext j
  fin_cases j <;> simp [Function.comp_apply,sourceX,hw,map_ofNat]

def divisorAt (m : C9Pair θ ζ φ) (i : Fin 3) (w : ℤ_[2]) : Divisor L :=
  relativeSource (m.N.map φ) (sourceX i w) sourceBase

theorem local_source (m : C9Pair θ ζ φ) (hz : IsPrimitiveRoot ζ 7)
    (i : Fin 3) (w : ℤ_[2]) (hi : chartOK i w) :
    let D := divisorAt m i w
    Away D ∧ weight D=0 ∧
      (∀ g : Gal(L/ℚ_[2]), push (Cyclic.Passport.move (m.N.map φ) (restrictionQ g)) D=D) ∧
      (∀ s : K→ₐ[ℚ]L, record9.cub (s (θ:K)) (sourceX i w)≠0 ∧
        record9.cub (s (θ:K)) sourceBase≠0) ∧
      ∀ s t : K→ₐ[ℚ]L, s≠t →
        dpair (φ ζ) (m.loc s) (m.loc t) D=
          (record9.cub (t (θ:K)) (sourceX i w)/record9.cub (t (θ:K)) sourceBase)/
            (record9.cub (s (θ:K)) (sourceX i w)/record9.cub (s (θ:K)) sourceBase) := by
  let N := m.N.map φ
  let X := sourceX (L:=L) i w
  let Y := sourceBase (L:=L)
  have hN : record9.Represents (φ m.t) N := m.localRep
  have hreg : record9.Registered 8 := record9_registered
  have hη := hz.map_of_injective φ.injective
  have hh : curve (X 0) (X 1) (X 2)=0 := form_source i w hi
  have hX : record9.form X=0 := (curve_agrees X).trans hh
  have hY : record9.form Y=0 := by
    rw [show Y=Pull.incl record9.anchor from rfl,record9.form_eq,hreg.agrees,hreg.on_curve,Rat.cast_zero]
  have hXH : Pull.H (N *ᵥ X)≠0 := away_at hN i (z:=X 2) hh
  have hYH : Pull.H (N *ᵥ Y)≠0 := (hN.above hreg).six
  have hXS : record9.scale X≠0 := scale_at i (z:=X 2) hh
  have hYS : record9.scale Y≠0 := by
    have e : record9.scale Y=(record9.scale record9.anchor:ℚ) := by
      simp only [Y,sourceBase,KleinTensor.Entry.scale,Form3.val,Pull.incl]
      push_cast
      rfl
    rw [e]
    exact_mod_cast record9_scale_anchor
  have hc (s : K→ₐ[ℚ]L) : record9.cub (s (θ:K)) X≠0 ∧ record9.cub (s (θ:K)) Y≠0 :=
    ⟨cub_nonzero (m.localLabels s) hX hXH hXS,cub_nonzero (m.localLabels s) hY hYH hYS⟩
  refine ⟨?_,source_weight N X Y,?_,hc,?_⟩
  · intro v hv
    simp only [divisorAt,relativeSource,List.mem_cons,List.mem_nil_iff,or_false] at hv
    rcases hv with rfl|rfl
    · exact ⟨(hN.quartic X).trans hX,hXH⟩
    · exact ⟨(hN.quartic Y).trans hY,hYH⟩
  · intro g
    have h1 : restrictionQ g ∘ X=X := fixed_sourceX g i w
    have h2 : restrictionQ g ∘ Y=Y := by
      funext j
      exact map_ratCast (restrictionQ g) _
    have hX' : Cyclic.Passport.move N (restrictionQ g) (N *ᵥ X)=N *ᵥ X := by
      rw [Cyclic.Passport.move_vec (restrictionQ g) hN.unit X,h1]
    have hY' : Cyclic.Passport.move N (restrictionQ g) (N *ᵥ Y)=N *ᵥ Y := by
      rw [Cyclic.Passport.move_vec (restrictionQ g) hN.unit Y,h2]
    simp only [divisorAt,relativeSource,push,List.map_cons,List.map_nil]
    change [(Cyclic.Passport.move N (restrictionQ g) (N *ᵥ X),true),
      (Cyclic.Passport.move N (restrictionQ g) (N *ᵥ Y),false)]=[(N *ᵥ X,true),(N *ᵥ Y,false)]
    rw [hX',hY']
  intro s t hst
  exact sourceContact hη (m.loc.injective.ne hst) hN (m.localLabels s)
    (m.localLabels t) hreg record9_scale_anchor X Y hX hY hXH hYH hXS hYS

end
end FctCubeSeven.C9.Dyadic

end JoinC9DyadicSources

section JoinC9DyadicRatio

/-! The contact quotient attached to a local source differs from
its integral product by the square at the second rational mark. -/
namespace FctCubeSeven.C9.Dyadic
open Matrix Octic Octic.Pull KleinTensor
noncomputable section
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

variable {L : Type} [Field L] [CharZero L] [Algebra ℚ_[2] L] [IsAlgClosed L]

def cubStart : Field9 := record9.cub link.origin ![1,1,0]

def cubEnd (i : Fin 3) (w : ℤ_[2]) : Field9 :=
  record9.cub link.origin ![(chartX i:Field9),(chartY i:Field9),
    (seed i:Field9)+((stride i:Field9)*2^30)*algebraMap ℚ_[2] Field9 (w:ℚ_[2])]

def quotientContact (i : Fin 3) (w : ℤ_[2]) : Field9 :=
  cubEnd i w/cubStart

private theorem map_cubic {A B : Type} [CommRing A] [CommRing B] (f : A→+*B)
    (t x y z : A) :
    f (record9.cub t ![x,y,z])=record9.cub (f t) ![f x,f y,f z] := by
  change f (Form3.val (C5.Octic.Row.value t) record9.N x y z)=
    Form3.val (C5.Octic.Row.value (f t)) record9.N (f x) (f y) (f z)
  simp only [Form3.val,map_add,map_mul,map_pow,C5.Octic.Row.value_map]

theorem contact_product (i : Fin 3) (w : ℤ_[2]) :
    contact i w=cubEnd i w*cubStart := rfl

theorem cubStart_ne_zero : cubStart≠0 := by
  intro hz
  have hh := test_contact_witness 0 0
  rw [contact_product,hz,mul_zero] at hh
  exact hh.ne_zero rfl

theorem quotient_ne_zero (i : Fin 3) (w : ℤ_[2]) : quotientContact i w≠0 := by
  have hh := (test_contact_witness i w).ne_zero
  rw [contact_product] at hh
  exact div_ne_zero (fun h => hh (by rw [h,zero_mul])) cubStart_ne_zero

theorem ratio_of_exact_cubic (i : Fin 3) (w : ℤ_[2]) :
    quotientContact i w*cubStart^2=contact i w := by
  rw [quotientContact,contact_product,sq,←mul_assoc,div_mul_cancel₀ _ cubStart_ne_zero]

theorem image_quotient (σ : Field9 →ₐ[ℚ_[2]] L) (i : Fin 3) (w : ℤ_[2]) :
    σ (quotientContact i w)=record9.cub (σ link.origin) (sourceX i w)/
      record9.cub (σ link.origin) sourceBase := by
  have hw : σ.toRingHom (algebraMap ℚ_[2] Field9 (w:ℚ_[2]))=
      algebraMap ℚ_[2] L (w:ℚ_[2]) := σ.commutes _
  rw [sourceBase_vector (L:=L)]
  change σ.toRingHom (cubEnd i w/cubStart)=_
  rw [map_div₀,cubEnd,cubStart,map_cubic,map_cubic]
  simp only [sourceX,map_mul,map_pow,map_add,map_ofNat,map_zero,map_one,map_intCast,hw]
  <;> rfl

end
end FctCubeSeven.C9.Dyadic

end JoinC9DyadicRatio

section JoinC9DyadicSeparate

/-! The explicit local characters exclude all seven imported bits,
including both scalar corrections, once genuine cyclic root ratios exist. -/
namespace FctCubeSeven.C9.Dyadic

open C5.Octic C5.Octic.Row NumberField GridFrames
noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

def pick {A : Type} [One A] (b : Bool) (x : A) : A := if b then x else 1

def pointProd {A : Type} [Monoid A] (f : Fin 3→A) (b c d : Bool) : A :=
  pick b (f 0)*pick c (f 1)*pick d (f 2)

def unitProd {K : Type} [Field K] [NumberField K] (θ : 𝓞 K)
    (hθ : θ^8=value θ (Smooth.original 2)) (e : Fin 4→Bool) : K :=
  ∏ i, pick (e i) (Smooth.unitVal 2 θ hθ i)

private def allOrders : Fin 7→ℕ := ![1,0,0,0,35,32,28]

private theorem even_mask_of_order :
    ∀ n, Nat.mod (OcticTwo.selectedOrder allOrders n) 2=0 → evenMask n=true := by
  decide +kernel

theorem unit_and_contact_bits {K : Type} [Field K] [NumberField K]
    (θ : 𝓞 K) (hθ : θ^8=value θ (Smooth.original 2))
    (P : PowerBasis ℚ K) (hp : P.gen=(θ:K)) (e : Fin 4→Bool)
    (w : Fin 3→ℤ_[2]) (b c d : Bool)
    (h : ScalarSquare (link.globalEmbedding θ hθ P hp (unitProd θ hθ e)*
      pointProd (fun i => contact i (w i)) b c d)) :
    b=false ∧ c=false ∧ d=false ∧ ∀ i,e i=false := by
  let j := link.globalEmbedding θ hθ P hp
  let A (i : Fin 4) := j (Smooth.unitVal 2 θ hθ i)
  let T (i : Fin 3) := contact i (w i)
  have hv (i : Fin 4) : OcticTwo.Witness profile (globalOrd i) (globalRow i) (A i) := by
    dsimp only [A,j]
    rw [value_global_mark]
    exact global_num_witness i
  have ht (i : Fin 3) : OcticTwo.Witness profile (testOrd i) (testRow i) (T i) :=
    test_contact_witness i (w i)
  have hga (i : Fin 4) : allOrders (Fin.castLE (by decide : (4:ℕ)≤7) i) = globalOrd i := by
    fin_cases i <;> rfl
  have hta (i : Fin 3) : allOrders (Fin.natAdd 4 i) = testOrd i := by
    fin_cases i <;> rfl
  refine OcticTwo.seven_bits profile generators allOrders evenMask even_mask_of_order
    residue_obstruction A T ?_ ?_ e b c d ?_
  · intro i
    rw [hga]
    exact hv i
  · intro i
    rw [hta]
    exact ht i
  · change ScalarSquare (j (unitProd θ hθ e)*pointProd T b c d) at h
    rw [unitProd,map_prod] at h
    simp only [pointProd,pick,apply_ite j,map_one] at h
    exact h

private theorem prod_scaled {F : Type} [Field F] (U V : Fin 3→F) (t : F)
    (hu : ∀ i, U i=V i*t^2) (b c d : Bool) :
    pointProd U b c d=pointProd V b c d*(pointProd (fun _=>t) b c d)^2 := by
  have he (i : Fin 3) (a : Bool) : pick a (U i)=pick a (V i)*(pick a t)^2 := by
    cases a
    · simp [pick]
    · exact hu i
  simp only [pointProd,he,mul_pow]
  ac_rfl

private theorem cancel_scaled {F : Type} [Field F] [CharZero F] [Algebra ℚ_[2] F]
    (q : ℚ) (r : ℚ_[2]) (x u z p v : F) (hz : z≠0) (hj : x=(q:F)*u*z^2)
    (hs : IsSquare (x*p*algebraMap ℚ_[2] F r)) :
    IsSquare (u*(p*v^2)*algebraMap ℚ_[2] F (r*(q:ℚ_[2]))) := by
  have e : x*p*algebraMap ℚ_[2] F r =
      (u*p*algebraMap ℚ_[2] F (r*(q:ℚ_[2])))*z^2 := by
    rw [hj,map_mul,map_ratCast]
    ring
  rw [e] at hs
  have hs' : IsSquare (u*p*algebraMap ℚ_[2] F (r*(q:ℚ_[2]))) :=
    IsSquare.of_mul_right (pow_ne_zero _ hz) hs (IsSquare.sq _)
  rw [show u*(p*v^2)*algebraMap ℚ_[2] F (r*(q:ℚ_[2]))=
    (u*p*algebraMap ℚ_[2] F (r*(q:ℚ_[2])))*v^2 by ring]
  exact hs'.mul (IsSquare.sq v)

theorem remove_global_square {K : Type} [Field K] [NumberField K]
    (θ : 𝓞 K) (hθ : θ^8=value θ (Smooth.original 2))
    (P : PowerBasis ℚ K) (hp : P.gen=(θ:K)) (e : Fin 4→Bool)
    (q : ℚ) (hq : q≠0) (x z : K) (hx : x≠0)
    (hxval : x=(q:K)*unitProd θ hθ e*z^2)
    (w : Fin 3→ℤ_[2]) (b c d : Bool)
    (h : ScalarSquare (link.globalEmbedding θ hθ P hp x*pointProd (fun i => quotientContact i (w i)) b c d)) :
    b=false ∧ c=false ∧ d=false ∧ ∀ i,e i=false := by
  let j := link.globalEmbedding θ hθ P hp
  let p := pointProd (fun i=>quotientContact i (w i)) b c d
  let p' := pointProd (fun i=>contact i (w i)) b c d
  let v := pointProd (fun _=>cubStart) b c d
  have hV : p'=p*v^2 :=
    prod_scaled (fun i => contact i (w i))
      (fun i=>quotientContact i (w i)) cubStart
      (fun i=>(ratio_of_exact_cubic i (w i)).symm) b c d
  have hz : z≠0 := by
    rintro rfl
    apply hx
    rw [hxval]
    simp
  have hjz : j z≠0 := (map_ne_zero j).mpr hz
  obtain ⟨r,hr,hs⟩ := h
  have hq2 : (q:ℚ_[2])≠0 := by exact_mod_cast hq
  refine unit_and_contact_bits θ hθ P hp e w b c d ⟨r*(q:ℚ_[2]),mul_ne_zero hr hq2,?_⟩
  have hj : j x=(q:Field9)*j (unitProd θ hθ e)*(j z)^2 := by
    rw [hxval,map_mul,map_mul,map_ratCast,map_pow]
  change IsSquare (j (unitProd θ hθ e)*p'*algebraMap ℚ_[2] Field9 (r*(q:ℚ_[2])))
  rw [hV]
  exact cancel_scaled q r (j x) (j (unitProd θ hθ e)) (j z) p v hjz hj hs

end
end FctCubeSeven.C9.Dyadic

end JoinC9DyadicSeparate

section JoinC9DyadicRankCore

/-! Refine the C9 fixed-period mod-two index by the three actual local
sources. The global kernel vanishes by reflection along the single
dyadic embedding orbit, not by an extra rank assumption. -/
namespace FctCubeSeven.C9.Dyadic

open C5.Octic.Row NumberField GridFrames KleinTensor
open Octic Octic.Flex Cyclic Cyclic.Special KleinDiv.Fibre C5.Realization
open scoped Classical
noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

variable {K k L : Type} [Field K] [NumberField K] [Field k] [CharZero k]
    [IsAlgClosure ℚ k] [IsAlgClosed k] [NormedField L] [CharZero L]
    [NormedAlgebra ℚ_[2] L] [IsAlgClosure ℚ_[2] L] [IsAlgClosed L]
    {θ : 𝓞 K} {ζ : k} {φ : k→ₐ[ℚ]L}

omit [NormedAlgebra ℚ_[2] L] [IsAlgClosure ℚ_[2] L] [IsAlgClosed L] in
private theorem choose_ratio (b : Bool) (x y : L) :
    pick b x/pick b y=pick b (x/y) := by cases b <;> simp [pick]

theorem roots_to_scalar (m : C9Pair θ ζ φ) (hz : IsPrimitiveRoot ζ 7)
    (hθ : θ^8=value θ (Smooth.original 2)) (P : PowerBasis ℚ K) (hp : P.gen=(θ:K)) (hd : P.dim=8)
    (w : Fin 3→ℤ_[2]) (hw : ∀ i, chartOK i (w i)) (x : K) (hx : x≠0)
    (b c d : Bool)
    (h : Roots restrictionQ (fun g=>(m.u g).label) (fun i l =>
      φ (m.lab.symm l x/m.lab.symm i x)*
      (if b then dpair (φ ζ) i l (divisorAt m 0 (w 0)) else 1)*
      (if c then dpair (φ ζ) i l (divisorAt m 1 (w 1)) else 1)*
      (if d then dpair (φ ζ) i l (divisorAt m 2 (w 2)) else 1))) :
    C5.Octic.ScalarSquare (link.globalEmbedding θ hθ P hp x*
      pointProd (fun i=>quotientContact i (w i)) b c d) := by
  let j := link.globalEmbedding θ hθ P hp
  let s (σ : Field9 →ₐ[ℚ_[2]] L) : K→ₐ[ℚ]L := (σ.toRingHom.comp j.toRingHom).toRatAlgHom
  let l (σ : Field9 →ₐ[ℚ_[2]] L) := m.loc (s σ)
  let Q (i : Fin 3) := quotientContact i (w i)
  let z := j x*pointProd Q b c d
  have hp0 (i : Fin 3) : Q i≠0 := quotient_ne_zero i _
  have hbit (e : Bool) (i : Fin 3) : pick e (Q i)≠0 := by
    cases e <;> simp [pick,hp0]
  have hz0 : z≠0 := mul_ne_zero ((map_ne_zero j).mpr hx)
    (mul_ne_zero (mul_ne_zero (hbit b 0) (hbit c 1)) (hbit d 2))
  have hs : Function.Injective s := (all_labels θ hθ P hp hd L).1
  have hθs (σ : Field9 →ₐ[ℚ_[2]] L) : s σ (θ:K)=σ link.origin := by
    change σ (j (θ:K))=_
    rw [show j (θ:K)=link.origin from link.globalEmbedding_gen θ hθ P hp]
  have hmove (g : Gal(L/ℚ_[2])) (σ : Field9 →ₐ[ℚ_[2]] L) :
      (m.u g).label (l σ)=l (g.toAlgHom.comp σ) := by
    dsimp only [l]
    exact m.local_action hz g (s σ)
  have hpair (σ τ : Field9 →ₐ[ℚ_[2]] L) (hστ : σ≠τ) (i : Fin 3) :
      dpair (φ ζ) (l σ) (l τ) (divisorAt m i (w i))=τ (Q i)/σ (Q i) := by
    obtain ⟨_,_,_,_,he⟩ := local_source m hz i (w i) (hw i)
    have e := he (s σ) (s τ) (hs.ne hστ)
    simpa only [l,Q,hθs,image_quotient] using e
  obtain ⟨u,hu₀,hu₁,hu₂,hu₃⟩ := h
  let U (σ τ : Field9 →ₐ[ℚ_[2]] L) := u (l σ) (l τ)
  have hU₀ (σ : Field9→ₐ[ℚ_[2]]L) : U σ σ=1 := hu₀ (l σ)
  have hU₁ (σ τ ρ : Field9→ₐ[ℚ_[2]]L) : U σ τ*U τ ρ=U σ ρ := hu₁ (l σ) (l τ) (l ρ)
  have hU₂ (σ τ : Field9→ₐ[ℚ_[2]]L) : (U σ τ)^2=τ z/σ z := by
    by_cases hστ : σ=τ
    · subst τ
      rw [hU₀,one_pow,div_self ((map_ne_zero σ).mpr hz0)]
    have h := hu₂ (l σ) (l τ) ((m.loc.injective.comp hs).ne hστ)
    dsimp only at h
    have entry (ρ : Field9→ₐ[ℚ_[2]]L) : φ (m.lab.symm (l ρ) x)=ρ (j x) :=
      matching_entry m.labelAgreement (s ρ) x
    rw [hpair σ τ hστ 0,hpair σ τ hστ 1,hpair σ τ hστ 2,
      map_div₀,entry τ,entry σ] at h
    have bitMap (ρ : Field9→ₐ[ℚ_[2]]L) (i : Fin 3) (t : Bool) :
        ρ (pick t (Q i))=pick t (ρ (Q i)) := by cases t <;> simp [pick]
    rw [show U σ τ=u (l σ) (l τ) from rfl,h]
    simp only [z,pointProd,map_mul,bitMap,mul_div_mul_comm,choose_ratio,mul_assoc]
    <;> rfl
  have hU₃ (g : Gal(L/ℚ_[2])) (σ τ : Field9→ₐ[ℚ_[2]]L) :
      g (U σ τ)=U (g.toAlgHom.comp σ) (g.toAlgHom.comp τ) := by
    change restrictionQ g (u (l σ) (l τ))=_
    rw [hu₃]
    change u ((m.u g).label (l σ)) ((m.u g).label (l τ))=_
    rw [hmove,hmove] <;> rfl
  have hUn (σ τ : Field9→ₐ[ℚ_[2]]L) : U σ τ≠0 := by
    intro he
    have hh := hU₁ σ τ σ
    rw [he,zero_mul,hU₀] at hh
    exact zero_ne_one hh
  let σ₀ : Field9→ₐ[ℚ_[2]]L := IsAlgClosed.lift
  let a (σ : Field9→ₐ[ℚ_[2]]L) := U σ₀ σ
  have ha (σ τ : Field9→ₐ[ℚ_[2]]L) : U σ τ=a τ/a σ := by
    apply (eq_div_iff (hUn σ₀ σ)).mpr
    rw [mul_comm]
    exact hU₁ σ₀ σ τ
  apply (C5.Octic.base_ratio_descent ℚ_[2] L z hz0).mpr
  refine ⟨a,?_,?_⟩
  · intro σ τ
    rw [←ha τ σ,hU₂]
  · intro g σ τ
    rw [←ha τ σ,hU₃,ha]

variable [IsUltrametricDist L]

theorem rank_four_of_covered (m : C9Pair θ ζ φ) (hz : IsPrimitiveRoot ζ 7)
    (hθ : θ^8=value θ (Smooth.original 2)) (P : PowerBasis ℚ K) (hp : P.gen=(θ:K)) (hd : P.dim=8)
    (hcov : Smooth.Covered (Smooth.cfg 2) 5 (Smooth.cfg 2).bound) :
    Finite ((fixedPeriods m.s) ⧸ (nsmulAddMonoidHom (α:=fixedPeriods m.s) 2).range) ∧
      Nat.card (ModN (fixedPeriods m.s) 2)≤4 := by
  let G := fixedPeriods m.s
  let H := localGroup m.u
  have hG := m.globalRep.above record9_registered
  have hH := m.localRep.above record9_registered
  have hζ := hz.map_of_injective φ.injective
  have hOrb (i l : Idx) : ∃ g : Gal(L/ℚ_[2]), (m.u g).label i=l := by
    obtain ⟨s,rfl⟩ := m.loc.surjective i
    obtain ⟨t,rfl⟩ := m.loc.surjective l
    obtain ⟨g,hg⟩ := label_transitive θ hθ P hp hd L s t
    exact ⟨g,(m.local_action hz g s).trans (congrArg m.loc hg)⟩
  obtain ⟨F⟩ := m.restrict hz
  obtain ⟨finH,capH⟩ := KleinTangent.Deep.local_index hζ m.localRep.unit
    record9.anchor hH m.u hOrb H (fun _=>Iff.rfl)
  let _ : Finite (ModN H 2) := finH
  choose w hw using exists_chart
  let D (i : Fin 3) := divisorAt m i (w i)
  obtain ⟨hu,wu,iu,_,_⟩ := local_source m hz 0 (w 0) (hw 0)
  obtain ⟨hv,wv,iv,_,_⟩ := local_source m hz 1 (w 1) (hw 1)
  obtain ⟨ht,wt,it,_,_⟩ := local_source m hz 2 (w 2) (hw 2)
  let f : G→+ModN H 2 := (ModN.mkQ 2).comp (F.transport hz)
  let loc (i : Fin 3) := located (φ ζ) restrictionQ (fun g=>(m.u g).label) (D i)
  have huL : periods (φ ζ) (D 0)∈H :=
    ⟨effective.periods hu.valid wu _,Preserved.location m.u hζ hH hu.valid iu⟩
  have hvL : periods (φ ζ) (D 1)∈H :=
    ⟨effective.periods hv.valid wv _,Preserved.location m.u hζ hH hv.valid iv⟩
  have htL : periods (φ ζ) (D 2)∈H :=
    ⟨effective.periods ht.valid wt _,Preserved.location m.u hζ hH ht.valid it⟩
  apply eight_cosets f (loc 0) (loc 1) (loc 2) capH two_zero
  intro X b c d h
  obtain ⟨R,hR,hRf,he⟩ := three_locations F hz huL hvL htL X b c d h
  obtain ⟨W,x,hW,hx,hn,hvs,hLift⟩ := global_supported hz m.globalRep.unit record9.anchor hG
    m.s X.property.1 X.property.2 m.lab (m.global_action hz) (P.finrank.trans hd)
    (Smooth.outside 2 θ hθ P hp hd)
  obtain ⟨q,hq,e,_,v,hxval⟩ := Smooth.global_of_class 2 θ hθ P hp hd
    (Smooth.smooth_class 2 θ hθ P hp hd hcov) x hx hn hvs
  have hsq := roots_to_scalar m hz hθ P hp hd w hw x hx b c d
    (Restriction.four_roots m.u F hz hH hW X.property.2 hLift hu wu iu hv wv iv ht wt it
      b c d hR hRf he)
  obtain ⟨hb,hc,hdel,hebit⟩ := remove_global_square θ hθ P hp e q hq x v hx
    (by simpa only [unitProd,pick] using hxval) w b c d hsq
  refine ⟨hb,hc,hdel,?_⟩
  have hxq : IsSquare (x*(q:K)) := by
    refine ⟨(q:K)*v,?_⟩
    simp only [hebit,Bool.false_eq_true,ite_false,Finset.prod_const_one,mul_one] at hxval
    rw [hxval]
    ring
  rw [hb,hc,hdel] at he
  simp only [Bool.false_eq_true,ite_false,add_zero] at he
  obtain ⟨Z,hZ,hZsum,hZfixed⟩ := recover_half m.s F hz hG hH
    (fun g => ⟨(m.u g).label_inj,(m.u g).label_surj⟩) hOrb (m.global_action hz)
    hW X.property.2 hLift hR hRf he hx q hq hxq
  exact ⟨⟨Z,hZ,hZfixed⟩,Subtype.ext hZsum⟩

end
end FctCubeSeven.C9.Dyadic

end JoinC9DyadicRankCore

section JoinC9DyadicRank

/-! Supply the archived, kernel-computed prime-ideal covering to the
dyadic bound. The statement has no rank or covering assumption. -/
namespace FctCubeSeven.C9.Dyadic

open C5.Octic.Row NumberField GridFrames KleinTensor
open Octic Octic.Flex Cyclic Cyclic.Special KleinDiv.Fibre C5.Realization
open scoped Classical
noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

variable {K k L : Type} [Field K] [NumberField K] [Field k] [CharZero k]
    [IsAlgClosure ℚ k] [IsAlgClosed k] [NormedField L] [CharZero L]
    [NormedAlgebra ℚ_[2] L] [IsAlgClosure ℚ_[2] L] [IsAlgClosed L]
    {θ : 𝓞 K} {ζ : k} {φ : k→ₐ[ℚ]L}

variable [IsUltrametricDist L]

theorem rank_four (m : C9Pair θ ζ φ) (hz : IsPrimitiveRoot ζ 7)
    (hθ : θ^8=value θ (Smooth.original 2)) (P : PowerBasis ℚ K) (hp : P.gen=(θ:K)) (hd : P.dim=8) :
    Finite ((fixedPeriods m.s) ⧸ (nsmulAddMonoidHom (α:=fixedPeriods m.s) 2).range) ∧
      Nat.card (ModN (fixedPeriods m.s) 2)≤4 := by
  exact rank_four_of_covered m hz hθ P hp hd Smooth.field9_covered

end
end FctCubeSeven.C9.Dyadic

end JoinC9DyadicRank

section JoinC9RankRelation

/-! A single global relation links the dyadic index bound and both
odd sieve lanes. The geometric anchor is the second rational mark,
while the index relation is based at the first mark. -/
namespace FctCubeSeven.C9.Odd
open Matrix NumberField Octic Octic.Flex Cyclic Cyclic.Family Cyclic.Special KleinTensor
open KleinDiv.Fibre GridFrames Smooth.OddFrame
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

private theorem lift_mark_ne {k : Type} [Field k] [CharZero k] (s : Bool) :
    (Pull.incl (mark s) : Pull.V k) ≠ 0 := by
  intro he
  have h : (1:k)=0 := by
    simpa only [Pull.incl,mark_pivot,Rat.cast_one,Pi.zero_apply] using congrFun he (pivotCoord s)
  exact one_ne_zero h

private theorem valid9 {k : Type} [Field k] [CharZero k] {t : k} {N : Pull.M k}
    (hN : record9.Represents t N) (q : Pull.V ℚ) (hq : Pull.fi 8 q=0)
    (hn : (Pull.incl q : Pull.V k)≠0) :
    Clean (N *ᵥ Pull.incl q) ∧ N *ᵥ Pull.incl q≠0 := by
  refine ⟨?_,fun hh=>hn (Matrix.eq_zero_of_mulVec_eq_zero hN.unit hh)⟩
  have he := hN.compatible record9_registered q
  rw [hq,Rat.cast_zero,one_mul] at he
  exact he.symm

variable {K k L : Type} [Field K] [NumberField K] [Field k] [CharZero k]
    [IsAlgClosure ℚ k] [IsAlgClosed k] [Field L] [CharZero L]
    [Algebra ℚ_[2] L] [IsAlgClosed L]
    {θ : 𝓞 K} {ζ : k} {φ : k→ₐ[ℚ]L}

theorem shared_of_index (m : C9Pair θ ζ φ) (hz : IsPrimitiveRoot ζ 7)
    (hθ : θ^8=C5.Octic.Row.value θ (Smooth.original 2)) (P : PowerBasis ℚ K) (hp : P.gen=(θ:K))
    (hfin : Finite ((fixedPeriods m.s) ⧸ (nsmulAddMonoidHom (α:=fixedPeriods m.s) 2).range))
    (h₂ : Nat.card (ModN (fixedPeriods m.s) 2)≤4)
    (w : Pull.V ℤ) (hprim : PrimitiveRep (w 0) (w 1) (w 2))
    (hq : Quartic 8 (w 0) (w 1) (w 2)=0) :
    ∃ a h b : ℤ, (¬3∣a ∨ ¬3∣h ∨ ¬3∣b) ∧ (¬7∣a ∨ ¬7∣h ∨ ¬7∣b) ∧
      SharedRelation (ζ:=ζ) (N:=m.N) (castVec ℚ w) a h b := by
  have hQ := valid9 m.globalRep (castVec ℚ w) hq (lift_prim_ne w hprim)
  have hM (s : Bool) := valid9 m.globalRep (mark s) (mark_curve s) (lift_mark_ne s)
  refine primitive_global_relation hz m.globalRep.unit record9.anchor
    (m.globalRep.above record9_registered) m.s m.lab (m.global_action hz)
    2 θ hθ P hp hfin h₂ (castVec ℚ w) (mark false) (mark true) (mark false) ?_
  intro v hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact hQ
  · exact hM false
  · exact hM true
  · exact hM false

end
end FctCubeSeven.C9.Odd

end JoinC9RankRelation

section JoinC9GridGlue

/-! C9 uses a single global model at all places and exactly the
same three coefficients in the two finite lanes and the tangent disk. -/
namespace FctCubeSeven.GridFrames
open Matrix Octic
open scoped Classical
noncomputable section

theorem c9_known (w : Pull.V ℤ) (hprim : PrimitiveRep (w 0) (w 1) (w 2))
    (hq : Quartic 8 (w 0) (w 1) (w 2)=0) :
    KnownPoint 8 (w 0) (w 1) (w 2) := by
  apply Smooth.with_field 2
  intro K _ _ θ hθ P hp hd
  apply C5.Realization.with_dyadic
  intro k L _ _ _ _ _ _ _ _ ζ hz φ
  let _ : IsAlgClosed k := IsAlgClosure.isAlgClosed ℚ
  let _ : IsAlgClosed L := IsAlgClosure.isAlgClosed ℚ_[2]
  obtain ⟨m⟩ := c9_pair θ hθ P hp hd hz φ
  obtain ⟨hfin,h₂⟩ := C9.Dyadic.rank_four m hz hθ P hp hd
  obtain ⟨a,h,b,h3,h7,hR⟩ := C9.Odd.shared_of_index m hz hθ P hp hfin h₂ w hprim hq
  exact C9.Odd.known_from_algebraic_relation hz m.globalRep w hprim hq h3 h7 hR

theorem c9_onCurve :
    ∀ (a b c : ℤ), PrimitiveRep a b c → Quartic 8 a b c = 0 → IsListed (TwistJ 8 a b c) := by
  intro a b c hp hq
  exact listed_of_known (c9_known (![a,b,c] : Pull.V ℤ) hp hq)

end
end FctCubeSeven.GridFrames

end JoinC9GridGlue
