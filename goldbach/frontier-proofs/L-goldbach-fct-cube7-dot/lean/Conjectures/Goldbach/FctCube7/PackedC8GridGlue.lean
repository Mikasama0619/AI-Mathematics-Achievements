import Conjectures.Goldbach.FctCube7.OcticTensor
import Conjectures.Goldbach.FctCube7.PrimitiveRep
import Mathlib.Tactic.Abel
import Conjectures.Goldbach.FctCube7.PackedJointModels
import Conjectures.Goldbach.FctCube7.PackedJointOddBase
import Conjectures.Goldbach.FctCube7.PackedJointOddLift
import Mathlib.Tactic.NormNum.Prime
import Conjectures.Goldbach.FctCube7.SmoothPrepared
import Conjectures.Goldbach.FctCube7.PackedOcticTwoStack
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Conjectures.Goldbach.FctCube7.SmoothUnits
import Conjectures.Goldbach.FctCube7.ReductionRank
import Conjectures.Goldbach.FctCube7.PackedJointGrid
import Conjectures.Goldbach.FctCube7.PackedThreeOutsideCosets
import Conjectures.Goldbach.FctCube7.ReductionIndex
import Conjectures.Goldbach.FctCube7.Smooth8D
import Conjectures.Goldbach.FctCube7.PackedGridMarkedRelation

section JoinC8ProtectedMarks

/-! The exact rational points centered in the two surviving C8 disks,
with rational descent of their projective equivalence. -/
namespace FctCubeSeven.Smooth.C8Actual

open Octic

def markZ (b : Bool) : Fin 3 → ℤ :=
  if b then ![2, -1, 0] else ![0, 0, 1]

def mark (b : Bool) : Pull.V ℚ :=
  fun j => (markZ b j : ℚ)

def ratio (b : Bool) : ℤ × ℕ :=
  if b then (47115753283486929654647, 61177882701934324623816) else (-8, 1)

theorem mark_quartic (b : Bool) : Pull.fi 7 (mark b) = 0 := by
  cases b <;> decide +kernel

theorem mark_primitive (b : Bool) :
    PrimitiveRep (markZ b 0) (markZ b 1) (markZ b 2) := by
  intro p hp
  letI : Fact p.Prime := ⟨hp⟩
  cases b
  · right
    right
    simpa only [markZ, Bool.false_eq_true, if_false, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Int.cast_one]
      using (one_ne_zero : (1 : ZMod p) ≠ 0)
  · right
    left
    simpa only [markZ, if_true, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Int.cast_neg, Int.cast_one]
      using (neg_ne_zero.mpr (one_ne_zero : (1 : ZMod p) ≠ 0))

theorem mark_mem (b : Bool) : (7, mark b 0, mark b 1, mark b 2, ratio b) ∈ PointTable := by
  cases b <;> decide +kernel

theorem mark_ne (b : Bool) : mark b ≠ 0 := by
  intro h
  cases b
  · have he : (1 : ℚ) = 0 := by simpa [mark, markZ] using congrFun h 2
    exact one_ne_zero he
  · have he : (-1 : ℚ) = 0 := by simpa [mark, markZ] using congrFun h 1
    exact neg_ne_zero.mpr one_ne_zero he

theorem known_of_rat_smul {q : Pull.V ℚ} (b : Bool) {c₀ : ℚ} (hc₀ : c₀ ≠ 0)
    (h : q = c₀ • mark b) : KnownPoint 7 (q 0) (q 1) (q 2) := by
  subst q
  exact ⟨_, _, _, _, mark_mem b, c₀, hc₀, rfl, rfl, rfl⟩

/-- A field extension cannot produce a new projective identification
    between rational points. -/
theorem rational_smul_of_incl {K : Type} [Field K] [CharZero K]
    {q o : Pull.V ℚ} (ho : o ≠ 0) {c : K} (hc : c ≠ 0)
    (h : (Pull.incl q : Pull.V K) = c • Pull.incl o) :
    ∃ r : ℚ, r ≠ 0 ∧ q = r • o := by
  classical
  obtain ⟨j, hj⟩ : ∃ j : Fin 3, o j ≠ 0 := by
    by_contra! he
    exact ho (funext he)
  let r := q j / o j
  have hj' : (o j : K) ≠ 0 := by exact_mod_cast hj
  have hr : (r : K) = c := by
    change ((q j / o j : ℚ) : K) = c
    rw [Rat.cast_div, div_eq_iff hj']
    exact congrFun h j
  refine ⟨r, ?_, ?_⟩
  · intro hr₀
    apply hc
    rw [← hr, hr₀, Rat.cast_zero]
  · funext i
    have hi : (q i : K) = (r : K) * (o i : K) := by
      rw [hr]
      exact congrFun h i
    change q i = r * o i
    exact_mod_cast hi

theorem known_of_equal_incl_rays {K : Type} [Field K] [CharZero K]
    {q : Pull.V ℚ} (b : Bool) {c d : K} (hc : c ≠ 0) (hd : d ≠ 0)
    (h : c • (Pull.incl q : Pull.V K) = d • Pull.incl (mark b)) :
    KnownPoint 7 (q 0) (q 1) (q 2) := by
  have hh := congrArg (fun v : Pull.V K => c⁻¹ • v) h
  have he : (Pull.incl q : Pull.V K) = (c⁻¹ * d) • Pull.incl (mark b) := by
    simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using hh
  obtain ⟨r, hr, hrq⟩ :=
    rational_smul_of_incl (mark_ne b) (mul_ne_zero (inv_ne_zero hc) hd) he
  exact known_of_rat_smul b hr hrq

/-- The original coefficients are recentered at either surviving mark
without selecting any new local relation. -/
theorem center_relation {G : Type} [AddCommGroup G] {P O A : G} {a h k : ℤ}
    (hR : a • (P - O) = h • (A - O) + k • (-((4 : ℕ) • O))) (b : Bool) :
    (if b then a - h else -h) • (A - O) + (-k) • (-((4 : ℕ) • O)) +
      a • (P - if b then A else O) = 0 := by
  have hz : a • (P - O) - (h • (A - O) + k • (-((4 : ℕ) • O))) = 0 :=
    sub_eq_zero.mpr hR
  cases b
  · change (-h) • (A - O) + (-k) • (-((4 : ℕ) • O)) + a • (P - O) = 0
    rw [← hz]
    simp only [neg_zsmul]
    abel
  · change (a - h) • (A - O) + (-k) • (-((4 : ℕ) • O)) + a • (P - A) = 0
    rw [← hz]
    simp only [sub_zsmul, neg_zsmul, zsmul_sub]
    abel

end FctCubeSeven.Smooth.C8Actual

end JoinC8ProtectedMarks

section JoinC8OddArithmetic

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

end JoinC8OddArithmetic

section JoinC8OddAnchors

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
  rw [Int.cast_neg,Int.cast_ofNat] at hfit
  let f : (Cyclic.E K).Point →+ (Cyclic.E K).Point := nsmulAddMonoidHom (252 : ℕ)
  have he : f (-((4 : ℕ) • M.proj (mark false) j)) =
      (-4 : ℤ) • f (M.proj (mark false) j) := by
    rw [map_neg, map_nsmul, show (-4 : ℤ) = -((4 : ℕ) : ℤ) by rfl, neg_zsmul, natCast_zsmul]
  change M.AnchorFit (f (-((4 : ℕ) • M.proj (mark false) j))) _
  rw [he]
  exact hfit

end FctCubeSeven.Smooth.C8Actual

end
end JoinC8OddAnchors

section JoinC8OddUnique

/-!
The two actual C8 protected disks. A single specialized integral
relation, with nonzero unknown-point coefficient, makes either disk
contain only its listed mark. The rank and two-prime sieve before
this step are not replaced by any finite point enumeration.
-/
open scoped Classical
noncomputable section
namespace FctCubeSeven.Smooth.C8Actual

open Matrix Octic Grid GridFrames Grid251 OddFrame NormResidue C5.Formal
local instance : Fact (Nat.Prime 251) := ⟨by norm_num⟩

def row8 (b : Bool) : ℕ := if b then 215 else 170

theorem mark_row8 (b : Bool) : RowAt (ZMod 251) frame8 g251 (row8 b) (markZ b) := by
  cases b
  · exact Marks.mark_main 1 0
  · exact Marks.mark_main 1 1

private theorem seed_coords (w : Pull.V ℤ) :
    coordinates (ZMod 251) frame8 (w 0) (w 1) (w 2) =
      castVec (ZMod 251) (frame8 *ᵥ w) := by
  let f := Int.castRingHom (ZMod 251)
  have hw : f ∘ w = vint (ZMod 251) (w 0) (w 1) (w 2) := by
    funext j
    fin_cases j <;> rfl
  funext j
  have he := (RingHom.map_mulVec f frame8 w j).symm
  rw [hw] at he
  exact he

private theorem seed_ray {b : Bool} {w : Pull.V ℤ}
    (h : RowAt (ZMod 251) frame8 g251 (row8 b) w) :
    ∃ a : ZMod 251, a ≠ 0 ∧ ∀ j : Fin 3,
      ((frame8 *ᵥ w) j : ZMod 251) = a * rowPoint (ZMod 251) g251 (row8 b) j := by
  obtain ⟨a, ha, hv⟩ := h
  rw [seed_coords] at hv
  exact ⟨a, ha, fun j => congrFun hv j⟩

private theorem seed_first (b : Bool) : rowPoint (ZMod 251) g251 (row8 b) 0 = 1 := by
  cases b <;> decide +kernel

private theorem finite_dy_inverse (b : Bool) :
    ∃ c : R, unitInv (1+3*(normalized8 b).2.1^2*(normalized8 b).2.2) = some c := by
  refine ⟨conjInv (1+3*(normalized8 b).2.1^2*(normalized8 b).2.2), ?_⟩
  cases b <;> decide +kernel

variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K]
    {ζ : K} {N : Pull.M K}
variable (M : ActualFrame (integers K) ζ N 7 frame8)

theorem actual_row_disk {b : Bool} (w : Pull.V ℤ) (hr : ‖(251 : K)‖ < 1)
    (h : RowAt (ZMod 251) frame8 g251 (row8 b) w) :
    M.raw (castVec ℚ w) 0 ≠ 0 ∧
      ∀ j : Fin 3, ‖M.chart (castVec ℚ w) j - M.chart (mark b) j‖ ≤ ‖(251 : K)‖ := by
  obtain ⟨a, ha, hw⟩ := seed_ray h
  obtain ⟨c, hc, ho⟩ := seed_ray (mark_row8 b)
  have hw0 := hw 0
  have ho0 := ho 0
  rw [seed_first, mul_one] at hw0 ho0
  have hW : ((frame8 *ᵥ w) 0 : ZMod 251) ≠ 0 := by rw [hw0]; exact ha
  have hM : ((frame8 *ᵥ markZ b) 0 : ZMod 251) ≠ 0 := by rw [ho0]; exact hc
  have h1 := M.first_unit hr w hW
  refine ⟨norm_pos_iff.mp (by rw [h1]; exact zero_lt_one), ?_⟩
  intro j
  change ‖M.chart (castVec ℚ w) j - M.chart (castVec ℚ (markZ b)) j‖ ≤ _
  apply M.chart_close_of_cross hr w (markZ b) hW hM j
  rw [hw j, ho j, hw0, ho0]
  ring

def localColumns (q : Pull.V ℚ) (b : Bool) (j : Fin 3) : Fin 3 → (Cyclic.E K).Point :=
  ![anchorColumns M j 0, anchorColumns M j 1, (252 : ℕ) • (M.proj q j - M.proj (mark b) j)]

def recentered (b : Bool) (a h k : ℤ) : Fin 3 → ℤ :=
  ![if b then a-h else -h, -k, a]

def scales (d : K) : Fin 3 → K := ![251,251,d]

def SameRelation (q : Pull.V ℚ) (a h k : ℤ) : Prop :=
  ∀ j : Fin 3, a • (M.proj q j - M.proj (mark false) j) =
    h • (M.proj (mark true) j - M.proj (mark false) j) + k • (-((4 : ℕ) • M.proj (mark false) j))

private theorem same_relation_sum {q : Pull.V ℚ} {a h k : ℤ}
    (hR : SameRelation M q a h k) (b : Bool) (j : Fin 3) :
    ∑ l, recentered b a h k l • localColumns M q b j l = 0 := by
  let f : (Cyclic.E K).Point →+ (Cyclic.E K).Point := nsmulAddMonoidHom (252 : ℕ)
  have hp : M.proj (mark b) j = (if b then M.proj (mark true) j else M.proj (mark false) j) := by
    cases b <;> rfl
  have hZ := center_relation (hR j) b
  rw [← hp] at hZ
  have he := congrArg f hZ
  rw [Fin.sum_univ_three]
  change (if b then a-h else -h) • f (M.proj (mark true) j - M.proj (mark false) j) +
    (-k) • f (-((4 : ℕ) • M.proj (mark false) j)) +
    a • f (M.proj q j - M.proj (mark b) j) = 0
  simpa only [map_add, map_zsmul, map_zero] using he

theorem protected_known
    (hr : 0 < ‖(251 : K)‖) (hr' : ‖(251 : K)‖ ≤ 1 / 4) (h₂ : ‖(2 : K)‖ = 1)
    (w : Pull.V ℤ) (hq : Quartic 7 (w 0) (w 1) (w 2) = 0)
    (b : Bool) (hrow : RowAt (ZMod 251) frame8 g251 (row8 b) w)
    {a h k : ℤ} (ha : a ≠ 0) (hR : SameRelation M (castVec ℚ w) a h k) :
    KnownPoint 7 (w 0) (w 1) (w 2) := by
  let q := castVec ℚ w
  have hr₁ : ‖(251 : K)‖ < 1 := by linarith
  let _ : IsLocalHom (q251 (K := K)) := q251_local hr₁
  obtain ⟨hq0, hdist⟩ := actual_row_disk M w hr₁ hrow
  obtain ⟨ho0, hmatch⟩ := mark_chart_match M hr₁ b
  have hq' : Pull.fi 7 q = 0 := hq
  by_contra hN
  have hne : M.chart q ≠ M.chart (mark b) := by
    intro he
    exact hN (known_of_equal_incl_rays b (inv_ne_zero hq0) (inv_ne_zero ho0) (M.chart_eq_projective he))
  obtain ⟨c, hc⟩ := finite_dy_inverse b
  have hdy : ‖KleinJet.dy (M.chart (mark b) 1) (M.chart (mark b) 2)‖ = 1 :=
    M.dy_unit_of_inverse hmatch hc
  have hT : vectorTangent (trialSource (normalized8 b)) (normalized8 b) = some (tangentDigits8 b) :=
    tangent_certificate8 b
  obtain ⟨d, hd, hd', hfit⟩ := M.tangent_vector_of_disk hr hr' h₂ hq' (mark_quartic b)
    hq0 ho0 hne (hdist 1) (hdist 2) hmatch (.inl hdy) hT
  have hD : ∀ l : Fin 3, scales d l ≠ 0 := by
    intro l
    fin_cases l
    · exact norm_pos_iff.mp hr
    · exact norm_pos_iff.mp hr
    · exact hd
  have hD' : ∀ l : Fin 3, ‖scales d l‖ ≤ ‖(251 : K)‖ := by
    intro l
    fin_cases l
    · exact le_rfl
    · exact le_rfl
    · exact hd'
  have hAll (j l : Fin 3) :
      Near ‖scales d l‖ (localColumns M q b j l) ∧
      ‖t (localColumns M q b j l) / scales d l - M.digits (matrix8 b) j l‖ < 1 := by
    fin_cases l
    · exact actual_anchor_U M hr hr' h₂ b j
    · exact actual_anchor_V M hr hr' h₂ b j
    · exact hfit j
  have hp : ∃ l : Fin 3, (recentered b a h k l : K) ≠ 0 := by
    refine ⟨2, ?_⟩
    change (a : K) ≠ 0
    exact_mod_cast ha
  exact Leading.excludes_relation 251 hr hr' (localColumns M q b) (scales d)
    (M.digits (matrix8 b)) hD hD' (fun j l => (hAll j l).1) (fun j l => (hAll j l).2)
    (Anchor.independent_of_unit_det _ (M.digit_entry_norm (matrix8 b))
      (M.digit_det_norm hr₁ (matrix8 b) (matrix_unit8 b)))
    (recentered b a h k) hp (same_relation_sum M hR b)

end FctCubeSeven.Smooth.C8Actual

end
end JoinC8OddUnique

section JoinC8OddEndpoint

/-!
Use the two-prime sieve and the chosen actual 251-adic chart with
one fixed global integer relation. No replacement tuple is selected
in the local fields.
-/
open scoped Classical
noncomputable section

namespace FctCubeSeven.Smooth.C8Actual
open Matrix Octic GridFrames Grid Grid.Sieve Grid251 OddFrame NormResidue

variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K] [IsAlgClosed K]
    {ζ t : K} {N : Pull.M K}

omit [IsAlgClosed K] in
theorem same_of_global (M : ActualFrame (integers K) ζ N 7 frame8)
    {q : Pull.V ℚ} {a h k : ℤ}
    (hR : GlobalRelation ζ N 1 q (mark false) (mark true) (mark false) a h k) :
    SameRelation M q a h k := by
  unfold GlobalRelation at hR
  rw [ite_eq_right (by decide : (1 : Fin 4) ≠ 0)] at hR
  intro j
  let p := M.J (direction j).1 (direction j).2
  have he := congrFun (congrFun hR p.1) p.2
  simpa only [AtPoint, ActualFrame.proj, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, p]
    using he

theorem known_of_global (hζ : IsPrimitiveRoot ζ 7) (hN : KleinTensor.record8.Represents t N)
    (hsmall : ‖(251 : K)‖ ≤ 1 / 4) (w : Pull.V ℤ)
    (hprim : PrimitiveRep (w 0) (w 1) (w 2)) (hq : Quartic 7 (w 0) (w 1) (w 2) = 0)
    {a h k : ℤ} (h3 : ¬ 3∣a ∨ ¬ 3∣h ∨ ¬ 3∣k) (h7 : ¬ 7∣a ∨ ¬ 7∣h ∨ ¬ 7∣k)
    (hR : GlobalRelation ζ N 1 (castVec ℚ w) (mark false) (mark true) (mark false) a h k) :
    KnownPoint 7 (w 0) (w 1) (w 2) := by
  have h251 : 0 < ‖(251 : K)‖ := norm_pos_iff.mpr (by norm_num)
  have hr₁ : ‖(251 : K)‖ < 1 := by linarith
  let V := integers K
  let F := IsLocalRing.ResidueField V
  let _ : CharP F 251 := residue_char K Marks.prime251 hr₁
  let ρ : V →+* F := IsLocalRing.residue V
  have h2F : (2 : F) ≠ 0 := fun he =>
    (by decide : ¬ (251 : ℕ) ∣ 2) ((CharP.cast_eq_zero_iff F 251 2).mp he)
  have h2 : ‖(2 : K)‖ = 1 := by
    have he : ρ (2 : V) ≠ 0 := by simpa only [map_ofNat] using h2F
    have hh : ‖V.subtype (2 : V)‖ = 1 := (norm_one_iff K (2 : V)).mpr he
    rwa [map_ofNat] at hh
  obtain ⟨M⟩ := actual_frame ρ hζ hN
  have hRat (v : Pull.V ℤ) : toRat v = castVec ℚ v := by
    funext j
    fin_cases j <;> rfl
  have hR' : GlobalRelation ζ N 1 (toRat w) (toRat (Marks.point 1 0))
      (toRat (Marks.point 1 1)) (toRat (Marks.point 1 2)) a h k := by
    rw [hRat,hRat,hRat,hRat]
    exact hR
  obtain ⟨ha, r, hAnchor, hRow⟩ := two_lane_filter hζ 1 hN w hprim hq h3 h7 hR'
  have hs := same_of_global M hR
  rcases hAnchor with hO | hA | ⟨hi, _⟩
  · subst r
    exact protected_known M h251 hsmall h2 w hq false hRow ha hs
  · subst r
    exact protected_known M h251 hsmall h2 w hq true hRow ha hs
  · exact ((by decide : (1 : Fin 4) ≠ 0) hi).elim

end FctCubeSeven.Smooth.C8Actual

end
end JoinC8OddEndpoint

section JoinC8GlobalToOdd

/-!
Carry the unchanged C8 global relation into the actual normed image
over the main prime, keeping its integer coefficients. This does not
construct the dyadic rank hypothesis that supplies the relation.
-/
open scoped Classical
noncomputable section
namespace FctCubeSeven.Smooth.C8Actual

open Matrix Octic Cyclic Cyclic.Family Cyclic.Special GridFrames OddFrame OddEmbedding

section Pure
variable {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]
    {ζ t : K} {N : Pull.M K}

private theorem marked_clean (hN : KleinTensor.record8.Represents t N)
    (q : Pull.V ℚ) (hq : Pull.fi 7 q = 0) : Clean (N *ᵥ Pull.incl q) := by
  have hh := (hN.compatible KleinTensor.record8_registered) q
  rw [hq, Rat.cast_zero, one_mul] at hh
  exact hh.symm

theorem map_exact_relation (φ : K →ₐ[ℚ] L) (hζ : IsPrimitiveRoot ζ 7)
    (hN : KleinTensor.record8.Represents t N) (q : Pull.V ℚ) (hq : Pull.fi 7 q = 0)
    {a h k : ℤ}
    (hR : GlobalRelation ζ N 1 q (mark false) (mark true) (mark false) a h k) :
    GlobalRelation (φ ζ) (N.map φ) 1 q (mark false) (mark true) (mark false) a h k := by
  have hq₀ := marked_clean hN q hq
  have ho := marked_clean hN (mark false) (mark_quartic false)
  have hA := marked_clean hN (mark true) (mark_quartic true)
  unfold GlobalRelation at hR ⊢
  rw [ite_eq_right (by decide : (1 : Fin 4) ≠ 0)] at hR ⊢
  funext i j
  have hh := congrArg (pointMap φ) (congrFun (congrFun hR i) j)
  simpa only [AtPoint, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply,
    map_add, map_sub, map_neg, map_zsmul, map_nsmul, projection_of_embedding φ hζ hq₀,
    projection_of_embedding φ hζ ho, projection_of_embedding φ hζ hA] using hh

end Pure

theorem known_from_algebraic_relation {K : Type} [Field K] [CharZero K] [IsAlgClosure ℚ K]
    {ζ t : K} {N : Pull.M K} (hζ : IsPrimitiveRoot ζ 7) (hN : KleinTensor.record8.Represents t N)
    (w : Pull.V ℤ) (hprim : PrimitiveRep (w 0) (w 1) (w 2))
    (hq : Quartic 7 (w 0) (w 1) (w 2) = 0)
    {a h k : ℤ} (h3 : ¬ 3∣a ∨ ¬ 3∣h ∨ ¬ 3∣k) (h7 : ¬ 7∣a ∨ ¬ 7∣h ∨ ¬ 7∣k)
    (hR : GlobalRelation ζ N 1 (castVec ℚ w) (mark false) (mark true) (mark false) a h k) :
    KnownPoint 7 (w 0) (w 1) (w 2) := by
  apply with_odd_image (k := K)
  intro L _ _ _ _ φ hSurj hrad
  have hζ' := hζ.map_of_injective φ.injective
  have hN' := represents_of_surjective φ.toRingHom hSurj hN
  have hR' := map_exact_relation φ hζ hN (castVec ℚ w) hq hR
  exact known_of_global hζ' hN' (by rw [hrad]; norm_num) w hprim hq h3 h7 hR'

end FctCubeSeven.Smooth.C8Actual

end
end JoinC8GlobalToOdd

section JoinC8DyadicResidueGrid

/-!
Explicit arithmetic in the C8 dyadic beta generator. The seven
normalized rows here are finite inputs; their identities with
actual global units and local contact cubics require the separate
DVR and geometric transport. This file makes no rank assertion.
-/
namespace FctCubeSeven.C8.Dyadic

open C5.Octic C5.Octic.Row

def betaOctic : Row := ⟨1086687,-2592894,2087918,-869358,239505,-41258,1932,0⟩

def etaRow : Row := ⟨543344,-1296445,1043964,-434671,119762,-20621,971,2⟩

def betaQuot : Row := ⟨-2914085,1106931,-280764,43191,-1932,-1,1,0⟩

def etaQuot : Row := ⟨1457043,-553464,140385,-21592,969,2,0,0⟩

theorem ramification {A : Type} [CommRing A] {t : A} (h : t^8 = value t betaOctic) :
    (t^2+t+1)^4 = 2*value t etaRow := by
  simp only [betaOctic,etaRow,value,Int.cast_neg,Int.cast_ofNat,Int.cast_zero] at h ⊢
  linear_combination h

theorem beta_remainder {A : Type} [CommRing A] (t : A) :
    t^8-value t betaOctic =
      (t^2+t+1)*value t betaQuot+2*(2200024*t+913699) := by
  simp only [betaOctic,betaQuot,value,Int.cast_neg,Int.cast_ofNat,Int.cast_zero,Int.cast_one]
  ring

theorem eta_remainder {A : Type} [CommRing A] (t : A) :
    value t etaRow = (t^2+t+1)*value t etaQuot-2200024*t-913699 := by
  simp only [etaRow,etaQuot,value,Int.cast_neg,Int.cast_ofNat,Int.cast_zero]
  ring

def mulResidue (u v : Row) : Row := rem (Smooth.product betaOctic u v) 4

theorem value_mulResidue {A : Type} [CommRing A] [CharP A 4] {t : A}
    (h : t^8 = value t betaOctic) (u v : Row) :
    value t (mulResidue u v) = value t u*value t v := by
  rw [mulResidue,value_rem,Smooth.product_value h]

def generators : Fin 7 → Row :=
  ![⟨2,2,3,0,0,2,1,2⟩, ⟨3,2,3,1,2,0,0,3⟩, ⟨1,1,0,0,3,2,1,3⟩, ⟨0,1,1,3,3,1,2,1⟩,
    ⟨3,2,3,3,3,0,0,0⟩, ⟨2,2,3,3,0,3,2,2⟩, ⟨0,1,1,2,3,3,1,2⟩]

def includeRow (b : Bool) (x : Row) : Row := if b then x else scalar 1

def selected (n : Fin 128) : Row :=
  (List.finRange 7).foldl (fun u j => mulResidue u (includeRow (n.val.testBit j.val) (generators j))) (scalar 1)

/-- The first global generator and the first and third local generators
each have odd valuation. All others have even valuation. -/
def evenMask (n : Fin 128) : Bool := !(n.val.testBit 0 ^^ (n.val.testBit 4 ^^ n.val.testBit 6))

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

end FctCubeSeven.C8.Dyadic

end JoinC8DyadicResidueGrid

section JoinC8DyadicLink

/-! Actual C8 original generator in the integral beta model, together
with the reverse change of coordinates. -/
namespace FctCubeSeven.C8.Dyadic
open OcticTwo C5.Octic.Row
noncomputable section

theorem eta_char {A : Type} [CommRing A] (x : A) (h2 : (2:A)=0) (hp : x^2+x+1=0) :
    value x etaRow=1 := by
  rw [eta_remainder,hp,zero_mul]
  linear_combination -(1100012*x+456850)*h2

def profile : Profile := ⟨betaOctic,etaRow,ramification,eta_char⟩

def thetaNum : C5.Octic.Row :=
  ⟨-2777844331230626133,3975336662352549081,-1510565719711959983,
    407546341989942224,-70839344207868008,3348744700604428,-574408306513,-1738666384496⟩

def thetaDen : ℤ := 1924175525262678639

def thetaData : Smooth.Datum :=
  ⟨thetaNum,thetaDen,Smooth.original 1,⟨21,15,22,6,3,1,0,0⟩,24⟩

theorem theta_valid : Smooth.Valid betaOctic thetaData=true := by decide +kernel

def link : Link profile 1 := ⟨thetaData,theta_valid,rfl⟩

theorem old_root : link.origin^8=value link.origin (Smooth.original 1) := link.origin_eq

theorem denominator_odd : ¬ (2:ℤ)∣thetaDen := by decide

theorem full_degree : link.originalBasis.dim=8 := link.dim_original

end
end FctCubeSeven.C8.Dyadic

end JoinC8DyadicLink

section JoinC8DyadicPoints

/-! The eighth quartic has three exact dyadic sections. The second coordinate
changes by `2^40 w`; the other two are fixed integers. -/
namespace FctCubeSeven.C8.Dyadic

open Polynomial
noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

def chartZ : Fin 3 → ℤ := ![-1,0,1]
def chartY : Fin 3 → ℤ := ![-1,0,-1]
def factor : Fin 3 → ℤ := ![4,2,4]
def centre : Fin 3 → ℤ := ![78871014610,651337291755,370285951524]

def curve {R : Type} [CommRing R] (x y z : R) : R :=
  2*x^4-x^3*y-12*x^2*y^2+3*x^2*z^2-5*x*y^3-6*x*y^2*z+2*x*z^3
    -2*y^4+6*y^3*z+3*y^2*z^2+2*y*z^3

def chartPoly : Fin 3 → ℤ[X] := ![(C (-2 : ℤ) + C (17 : ℤ)*X^1 + C (-24 : ℤ)*X^2 + C (14 : ℤ)*X^3 + C (-8 : ℤ)*X^4),
  (C (1 : ℤ) + C (1 : ℤ)*X^1 + C (-24 : ℤ)*X^2 + C (20 : ℤ)*X^3 + C (-16 : ℤ)*X^4),
  (C (-4 : ℤ) + C (25 : ℤ)*X^1 + C (-48 : ℤ)*X^2 + C (38 : ℤ)*X^3 + C (-8 : ℤ)*X^4)]
private def shifted : Fin 3 → ℤ[X] := ![(C (-563105626617323729386490797333464 : ℤ) + C (-15700094317203623506683517529505063 : ℤ)*X^1 + C (-164151903691109102870115396618289152 : ℤ)*X^2 + C (-762793647845621897295213195914379264 : ℤ)*X^3 + C (-1329227995784915872903807060280344576 : ℤ)*X^4),
  (C (-5238101721015258005789213882743887238 : ℤ) + C (-17684704446183907083905009500071610739 : ℤ)*X^1 + C (-22389941147056848757244692725982298112 : ℤ)*X^2 + C (-12598695508481734961809629633524531200 : ℤ)*X^3 + C (-2658455991569831745807614120560689152 : ℤ)*X^4),
  (C (-273570395205920071210613030731609496 : ℤ) + C (-1624656994450698518415600154126758983 : ℤ)*X^1 + C (-3618141430696634581435820601224724480 : ℤ)*X^2 + C (-3581185979491991580285558729075589120 : ℤ)*X^3 + C (-1329227995784915872903807060280344576 : ℤ)*X^4)]
private def constant : Fin 3 → ℤ := ![-563105626617323729386490797333464,-5238101721015258005789213882743887238,-273570395205920071210613030731609496]
private def linear : Fin 3 → ℤ := ![-15700094317203623506683517529505063,-17684704446183907083905009500071610739,-1624656994450698518415600154126758983]

theorem chart_equation {R : Type} [CommRing R] (i : Fin 3) (w : R) :
    curve (-1 : R) ((chartY i : R)+2*w) (chartZ i : R)
      = (factor i : R)*(chartPoly i).aeval w := by
  fin_cases i <;>
    simp [curve,chartY,chartZ,factor,chartPoly,aeval_X,map_ofNat] <;> ring

private theorem scaled (j : Fin 3) :
    (chartPoly j).comp (C (centre j)+C ((2:ℤ)^39)*X)=C ((2:ℤ)^39)*shifted j := by
  fin_cases j <;> simp [chartPoly,shifted,centre,add_comp,mul_comp,pow_comp] <;> ring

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
    ∃ w : ℤ_[2], (chartPoly j).aeval ((centre j:ℤ_[2])+2^39*w)=0 := by
  have hB : ‖(linear j:ℤ_[2])‖=1 := le_antisymm (PadicInt.norm_le_one _)
    (le_of_not_gt (mt (PadicInt.norm_int_lt_one_iff_dvd (linear j)).mp (linear_odd j)))
  have h : ‖(shifted j).aeval (0:ℤ_[2])‖ < ‖(shifted j).derivative.aeval (0:ℤ_[2])‖^2 := by
    rw [atZero,derivZero,hB,one_pow]
    exact (PadicInt.norm_int_lt_one_iff_dvd _).mpr (constant_even j)
  obtain ⟨u,hu,_⟩ := hensels_lemma h
  have he := congrArg (fun p : ℤ[X] => p.aeval u) (scaled j)
  have harg : (C (centre j)+C ((2:ℤ)^39)*X : ℤ[X]).aeval u =
      (centre j:ℤ_[2])+2^39*u := by
    rw [map_add,map_mul,aeval_C,aeval_C,aeval_X]
    change (centre j:ℤ_[2])+(((2:ℤ)^39:ℤ):ℤ_[2])*u=_
    simp only [Int.cast_pow,Int.cast_ofNat]
  rw [aeval_comp,harg,map_mul,hu,mul_zero] at he
  exact ⟨u,he⟩

def seed (i : Fin 3) : ℤ := chartY i+2*centre i

theorem point_near (i : Fin 3) :
    ∃ w : ℤ_[2], curve (-1:ℤ_[2]) ((seed i:ℤ_[2])+2^40*w) (chartZ i:ℤ_[2])=0 := by
  obtain ⟨w,hw⟩ := root_near i
  refine ⟨w,?_⟩
  have hy : (seed i:ℤ_[2])+2^40*w = (chartY i:ℤ_[2])+2*((centre i:ℤ_[2])+2^39*w) := by
    simp only [seed,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
    norm_num
    ring
  rw [hy,chart_equation,hw,mul_zero]

end
end FctCubeSeven.C8.Dyadic

end JoinC8DyadicPoints

section JoinC8DyadicData

/-! Cleared integral congruences in the beta model. All three contact
products are based at the actual anchor (2 : -1 : 0). -/
namespace FctCubeSeven.C8.Dyadic
open C5.Octic C5.Octic.Row KleinTensor OcticTwo

def globalNum (i : Fin 4) : Row :=
  transform betaOctic thetaNum thetaDen (Smooth.markers 1 (Smooth.markIndex 1 i)).num

def globalDen (i : Fin 4) : ℤ :=
  thetaDen^8*(Smooth.markers 1 (Smooth.markIndex 1 i)).den

def globalOdd (i : Fin 4) : ℤ := globalDen i / 8
def globalRow (i : Fin 4) : Row := generators (Fin.castLE (by decide : (4:ℕ) ≤ 7) i)
def globalOrd (i : Fin 4) : ℕ := ![1,0,0,0] i
def globalRem (i : Fin 4) : ℕ := ![3,0,0,0] i
def globalK (i : Fin 4) : ℕ := ![1,0,0,0] i

theorem globalDen_twos (i : Fin 4) : globalDen i=2^3*globalOdd i := by
  fin_cases i <;> decide +kernel

theorem globalOdd_unit (i : Fin 4) : ¬ (2:ℤ)∣globalOdd i := by
  fin_cases i <;> decide +kernel

theorem global_exponents (i : Fin 4) : globalOrd i+globalRem i=4*globalK i := by
  fin_cases i <;> decide

theorem global_rows (i : Fin 4) :
    rem (Smooth.product betaOctic (globalNum i) (rowPower betaOctic parameterRow (globalRem i)))
      (2^(3+globalK i+2)) =
    rem (scaleRow (globalDen i*2^globalK i)
      (Smooth.product betaOctic (rowPower betaOctic etaRow (globalK i)) (globalRow i)))
      (2^(3+globalK i+2)) := by
  apply matched
  fin_cases i <;> decide +kernel

def seedNum (i : Fin 3) : Row :=
  Smooth.product (Smooth.original 1) (contactRow record8.N (-1) (seed i) (chartZ i))
    (contactRow record8.N 2 (-1) 0)

def testNum (i : Fin 3) : Row := transform betaOctic thetaNum thetaDen (seedNum i)
def testDen : ℤ := thetaDen^8
def testRow (i : Fin 3) : Row := generators (Fin.natAdd 4 i)
def testOrd (i : Fin 3) : ℕ := ![121,116,121] i
def testRem (i : Fin 3) : ℕ := ![3,0,3] i
def testK (i : Fin 3) : ℕ := ![31,29,31] i

theorem testDen_odd : ¬ (2:ℤ)∣testDen := by decide +kernel

theorem test_exponents (i : Fin 3) : testOrd i+testRem i=4*testK i := by
  fin_cases i <;> decide

theorem test_margin (i : Fin 3) : testK i+2≤40 := by fin_cases i <;> decide

theorem test_rows (i : Fin 3) :
    rem (Smooth.product betaOctic (testNum i) (rowPower betaOctic parameterRow (testRem i)))
      (2^(testK i+2)) =
    rem (scaleRow (testDen*2^testK i)
      (Smooth.product betaOctic (rowPower betaOctic etaRow (testK i)) (testRow i)))
      (2^(testK i+2)) := by
  apply matched
  fin_cases i <;> decide +kernel

def globalInverse (i : Fin 4) : Row :=
  ![⟨0,2,3,0,0,2,0,0⟩,⟨2,1,0,0,3,1,2,1⟩,⟨1,0,3,3,2,3,1,3⟩,⟨0,3,3,2,0,3,0,0⟩] i

def testInverse (i : Fin 3) : Row :=
  ![⟨1,3,1,2,3,3,0,2⟩,⟨0,3,2,2,3,2,3,0⟩,⟨2,2,3,3,1,2,3,2⟩] i

theorem global_inverse (i : Fin 4) : mulResidue (globalRow i) (globalInverse i)=scalar 1 := by
  apply matched
  fin_cases i <;> decide +kernel

theorem test_inverse (i : Fin 3) : mulResidue (testRow i) (testInverse i)=scalar 1 := by
  apply matched
  fin_cases i <;> decide +kernel

end FctCubeSeven.C8.Dyadic

end JoinC8DyadicData

section JoinC8DyadicMarkers

/-! Identify the four global markers and all three seed products
in the actual original model, not in the beta coordinates. -/
namespace FctCubeSeven.C8.Dyadic
open C5.Octic C5.Octic.Row KleinTensor OcticTwo NumberField
noncomputable section

abbrev Field8 := LocalField profile
def root8 : Field8 := uniformRoot profile

theorem thetaDen_ne : thetaDen≠0 := by decide

theorem transformed_ratio (u : Row) (d : ℤ) :
    value root8 (transform betaOctic thetaNum thetaDen u)/((thetaDen^8*d:ℤ):Field8)=
    value link.origin u/(d:Field8) := by
  have ht : root8^8=value root8 betaOctic := uniformRoot_eq profile
  have hd : (thetaDen:Field8)≠0 := by exact_mod_cast thetaDen_ne
  rw [value_transform ht thetaNum thetaDen_ne,Int.cast_mul,Int.cast_pow,
    mul_div_mul_left _ _ (pow_ne_zero _ hd)]
  rfl

theorem value_global_mark {K : Type} [Field K] [NumberField K]
    (θ : 𝓞 K) (hθ : θ^8=value θ (Smooth.original 1))
    (P : PowerBasis ℚ K) (hp : P.gen=(θ:K)) (i : Fin 4) :
    link.globalEmbedding θ hθ P hp (Smooth.unitVal 1 θ hθ i)=
      value root8 (globalNum i)/(globalDen i:Field8) := by
  let j := link.globalEmbedding θ hθ P hp
  have hjv (t : K) (u : Row) : j (value t u)=value (j t) u := value_map j.toRingHom t u
  have hj : j (θ:K)=link.origin := link.globalEmbedding_gen θ hθ P hp
  have hα : j (Smooth.generator 1 θ hθ:K)=link.origin := by
    change j (value (θ:K) point/((1:ℤ):K))=_
    rw [value_point,Int.cast_one,div_one,hj]
  have hfalse : ¬ ((1:Fin 4)=3 ∧ i=0) := fun h => (by decide : (1:Fin 4)≠3) h.1
  unfold Smooth.unitVal
  rw [if_neg hfalse]
  change j (value (Smooth.generator 1 θ hθ:K) (Smooth.markers 1 (Smooth.markIndex 1 i)).num/
    ((Smooth.markers 1 (Smooth.markIndex 1 i)).den:K))=_
  rw [map_div₀,hjv,map_intCast,hα,globalNum,globalDen,transformed_ratio]

theorem value_seed_product (i : Fin 3) :
    value root8 (testNum i)/(testDen:Field8)=
      record8.cub link.origin ![-1,(seed i:Field8),(chartZ i:Field8)]*
      record8.cub link.origin ![2,-1,0] := by
  have h := transformed_ratio (seedNum i) 1
  rw [mul_one,Int.cast_one,div_one,seedNum,Smooth.product_value old_root,
    value_contactRow,value_contactRow,Int.cast_zero,Int.cast_neg,Int.cast_one,Int.cast_ofNat] at h
  exact h

end
end FctCubeSeven.C8.Dyadic

end JoinC8DyadicMarkers

section JoinC8DyadicWitness

/-! Actual normalized images for the four markers and three local
sections in the C8 beta model. -/
namespace FctCubeSeven.C8.Dyadic
open C5.Octic C5.Octic.Row KleinTensor OcticTwo
noncomputable section
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

def cubStart : Field8 := record8.cub link.origin ![2,-1,0]

def cubEnd (i : Fin 3) (w : ℤ_[2]) : Field8 :=
  record8.cub link.origin ![-1,(seed i:Field8)+2^40*algebraMap ℚ_[2] Field8 (w:ℚ_[2]),(chartZ i:Field8)]

def contact (i : Fin 3) (w : ℤ_[2]) : Field8 := cubEnd i w*cubStart

theorem global_num_witness (i : Fin 4) :
    Witness profile (globalOrd i) (globalRow i) (value root8 (globalNum i)/(globalDen i:Field8)) :=
  global_witness profile (N:=globalNum i) (U:=globalRow i) (V:=globalInverse i)
    (global_exponents i) (globalDen_twos i) (globalOdd_unit i) (global_inverse i) (global_rows i)

theorem test_num_witness (i : Fin 3) :
    Witness profile (testOrd i) (testRow i) (value root8 (testNum i)/(testDen:Field8)) := by
  refine global_witness profile (N:=testNum i) (U:=testRow i) (V:=testInverse i)
    (d:=0) (D:=testDen) (odd:=testDen) (test_exponents i) (by simp) testDen_odd (test_inverse i) ?_
  rw [zero_add]
  exact test_rows i

theorem test_contact_witness (i : Fin 3) (w : ℤ_[2]) :
    Witness profile (testOrd i) (testRow i) (contact i w) := by
  have h := test_num_witness i
  rw [value_seed_product] at h
  have hk : testOrd i≤4*testK i := by have e := test_exponents i; omega
  have hs := contact_witness link record8 (U:=testRow i) hk (test_margin i)
    (-1) (seed i) (chartZ i) 0 1 0 2 (-1) 0 w
    (by simpa only [Int.cast_neg,Int.cast_ofNat,Int.cast_one,Int.cast_zero] using h)
  simpa only [contact,cubStart,cubEnd,Int.cast_zero,Int.cast_one,Int.cast_neg,Int.cast_ofNat,
    one_mul,zero_mul,add_zero] using hs

end
end FctCubeSeven.C8.Dyadic

end JoinC8DyadicWitness

section JoinC8DyadicPair

/-! Paired global and dyadic models for C8. This stage uses the
actual registered curve and is independent of the arithmetic
classification and the separate odd-prime reduction grids. -/
namespace FctCubeSeven.GridFrames

open Matrix NumberField Octic Octic.Flex Cyclic Cyclic.Special KleinTensor
open C5.Realization
open scoped Classical

noncomputable section

variable {K k L:Type} [Field K] [NumberField K] [Field k] [CharZero k] [IsAlgClosed k]
    [Field L] [CharZero L] [Algebra ℚ_[2] L] [IsAlgClosed L]

structure C8Pair (θ:𝓞 K) (ζ:k) (φ:k→ₐ[ℚ]L) where
  N : Pull.M k
  t : k
  lab : (K→ₐ[ℚ]k)≃Idx
  loc : (K→ₐ[ℚ]L)≃Idx
  globalRep : record8.Represents t N
  localRep : record8.Represents (φ t) (N.map φ)
  globalLabels : ∀ t, record8.Linked 7 ζ N (t (θ:K)) (lab t)
  localLabels : ∀ t, record8.Linked 7 (φ ζ) (N.map φ) (t (θ:K)) (loc t)
  labelAgreement : ∀ t, loc (φ.comp t)=lab t
  s : ∀ g:Gal(k/ℚ), Motion ζ g (Cyclic.Passport.move N g)
  u : ∀ g:Gal(L/ℚ_[2]), Motion (φ ζ) (restrictionQ g) (Cyclic.Passport.move (N.map φ) (restrictionQ g))

theorem c8_pair (θ:𝓞 K) (hθ:θ^8=C5.Octic.Row.value θ (Smooth.original 1))
    (P:PowerBasis ℚ K) (hp:P.gen=(θ:K)) (hd:P.dim=8) {ζ:k} (hz:IsPrimitiveRoot ζ 7)
    (φ:k→ₐ[ℚ]L) : Nonempty (C8Pair θ ζ φ) := by
  have hθ' : (θ:K)^8=C5.Octic.Row.value (θ:K) record8.T := by
    rw [show record8.T=Smooth.original 1 from rfl]
    simpa only [map_pow,C5.Octic.Row.value_map] using
      congrArg (algebraMap (𝓞 K) K) hθ
  obtain ⟨N,t,lab,loc,hN,hL,hG,hD,hC⟩ := record8_registered.paired record8_ok hθ' P hp hd hz φ
  let s := fun g:Gal(k/ℚ) => Classical.choice (motions hz (hN.compatible record8_registered)
    hN.unit record8.anchor (hN.above record8_registered) g)
  let u := fun g:Gal(L/ℚ_[2]) => Classical.choice
    (motions (hz.map_of_injective φ.injective) (hL.compatible record8_registered)
      hL.unit record8.anchor (hL.above record8_registered) (restrictionQ g))
  exact ⟨⟨N,t,lab,loc,hN,hL,hG,hD,hC,s,u⟩⟩

variable {θ:𝓞 K} {ζ:k} {φ:k→ₐ[ℚ]L}

omit [IsAlgClosed k] [IsAlgClosed L] in
theorem C8Pair.global_action (m:C8Pair θ ζ φ) (hz:IsPrimitiveRoot ζ 7)
    (g:Gal(k/ℚ)) (t:K→ₐ[ℚ]k) : (m.s g).label (m.lab t)=m.lab (g.toAlgHom.comp t) :=
  Entry.Linked.motion record8_registered record8_ok hz m.globalRep m.globalLabels g (m.s g) t

omit [IsAlgClosed k] [IsAlgClosed L] in
theorem C8Pair.local_action (m:C8Pair θ ζ φ) (hz:IsPrimitiveRoot ζ 7)
    (g:Gal(L/ℚ_[2])) (t:K→ₐ[ℚ]L) :
    (m.u g).label (m.loc t)=m.loc (translate g t) :=
  Entry.Linked.motion record8_registered record8_ok
    (hz.map_of_injective φ.injective)
    m.localRep m.localLabels (restrictionQ g) (m.u g) t

omit [IsAlgClosed k] [IsAlgClosed L] in
theorem C8Pair.restrict [IsAlgClosure ℚ k] (m:C8Pair θ ζ φ) (hz:IsPrimitiveRoot ζ 7) :
    Nonempty (Restriction φ (fun g:Gal(k/ℚ)=>g) (fun g=>(m.s g).label)
      restrictionQ (fun g=>(m.u g).label)) := by
  obtain ⟨r,hr,hr'⟩ := restrict_motion hz m.globalRep.unit record8.anchor
    (m.globalRep.above record8_registered) φ restrictionQ m.s m.u
  exact ⟨⟨r,hr,hr'⟩⟩


end
end FctCubeSeven.GridFrames

end JoinC8DyadicPair

section JoinC8DyadicAway

/-! The three C8 charts lie away from the flex contacts and the
scale denominator. Integer Bezout identities prove nonvanishing
on the entire three exact univariate zero loci. -/
namespace FctCubeSeven.C8.Dyadic

open FctCubeSeven.Octic FctCubeSeven.Octic.Pull Matrix Cyclic.Family KleinTensor
open scoped Classical

noncomputable section

variable {L : Type} [Field L] [CharZero L]

def hessian (x y z : L) : Pull.M L := sym ((24*x^2)+(-6*x*y)+(-24*y^2)+(6*z^2)) ((-24*x^2)+(-30*x*y)+(-12*x*z)+(-24*y^2)+(36*y*z)+(6*z^2)) ((6*x^2)+(12*x*z)+(6*y^2)+(12*y*z)) ((-3*x^2)+(-48*x*y)+(-15*y^2)+(-12*y*z)) ((12*x*z)+(-6*y^2)+(6*z^2)) ((-12*x*y)+(18*y^2)+(12*y*z)+(6*z^2))

theorem curve_agrees (v : Pull.V L) :
    record8.form v=curve (v 0) (v 1) (v 2) := by
  norm_num [KleinTensor.Entry.form,Form4.val,record8,curve]
  ring

theorem hessian_pull {t : L} {N : Pull.M L} (hN : record8.Represents t N) (v : Pull.V L) :
    hessian (v 0) (v 1) (v 2)=Octic.Pull.mat N (D (N *ᵥ v)) 1 := by
  unfold hessian
  apply ext_m (symm _ _ _ _ _ _) (self_adjoint N _ 1 (symm _ _ _ _ _ _))
  intro q
  rw [form_mat,one_mul]
  change form (sym _ _ _ _ _ _) (incl q)=form (D (N *ᵥ v)) (N *ᵥ incl q)
  rw [D_formula,←mulVec_add,←mulVec_sub]
  simp only [hN.quartic,curve_agrees,Pi.add_apply,Pi.sub_apply,form_sym,curve]
  ring

theorem away_at {t : L} {N : Pull.M L} (hN : record8.Represents t N)
    (j : Fin 3) {y : L} (hq : curve (-1:L) y (chartZ j:L)=0) :
    Pull.H (N *ᵥ ![-1,y,(chartZ j:L)]) ≠ 0 := by
  intro hh
  have hr := congrArg (fun A : Pull.M L => six A)
    (hessian_pull hN ![-1,y,(chartZ j:L)])
  simp only [six_mat,six_D,one_pow,one_mul,hh,mul_zero,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] at hr
  have he : (hessian (-1:L) y (chartZ j:L)).det=0 := by
    unfold six at hr
    simpa using (div_eq_iff (by norm_num : (54:L)≠0)).mp hr
  fin_cases j <;> norm_num [chartZ,curve,hessian,det_fin_three,sym] at hq he
  · have h0 : (3186208003799232 : L)=0 := by linear_combination ((-312595296159636*y^5)+(-37050598889046*y^4)+(1220250995106264*y^3)+(-1610662344114996*y^2)+(591842783672460*y)+(123570595335186))*hq+((-44701172052*y^3)+(-53537536648*y^2)+(-367872494293*y)+(-277325428489))*he
    norm_num at h0
  · have h0 : (418563786528432 : L)=0 := by linear_combination ((-30757684934592*y^5)+(-76052875762962*y^4)+(22290091961688*y^3)+(105976670317308*y^2)+(77528782680120*y)+(113960752197246))*hq+((-4398353344*y^3)+(935450094*y^2)+(-3574264491*y)+(-54314040494))*he
    norm_num at h0
  · have h0 : (60265686598848 : L)=0 := by linear_combination ((-3099528061308*y^5)+(-5407444019070*y^4)+(-2518259892840*y^3)+(7855190318412*y^2)+(14534677308276*y)+(19499924304954))*hq+((-443232956*y^3)+(2085501732*y^2)+(656767143*y)+(3633567251))*he
    norm_num at h0

theorem scale_at (j : Fin 3) {y : L} (hq : curve (-1:L) y (chartZ j:L)=0) :
    record8.scale ![-1,y,(chartZ j:L)] ≠ 0 := by
  intro he
  fin_cases j <;> norm_num [chartZ,curve,KleinTensor.Entry.scale,Form3.val,record8] at hq he
  · have h0 : (7368451645673427066224063059316682723623619324571863030821792870840723722568104886649961277253306882993954362256945687899215936560868176094388765196111839232 : L)=0 := by linear_combination ((2061655058294294682211385800909259812972714620740336759167903364089438082842932525747975084317889534651174178425308524237597203988612519458938183561087287296*y^2)+(1335624717959570911097309091742672063828854481302212980475893719009390940370008883321864683296198904011891272027761162888575796535983304880866290382332231680*y)+(2268570364166813763679129803212112416967850434376597206154594725269002802580706618890129138077229845026766417786979096387639845337544977392562789399662690304))*hq+((-33938*y^3)+(-31683*y^2)+(-276690*y)+(-140113))*he
    norm_num at h0
  · have h0 : (60192281236916174519157505346331655467443778189871344222610044085956502793323034435011555461761707535339838619827500248823376269605147348388217342463574016 : L)=0 := by linear_combination ((142757068389168262808555502155010918748478972206370186341109461536041590390738742280268178683099782144801087845467471034190389220733084469577014890935091200*y^2)+(53744347995995079123002080537749703331874180843407329119178777829343803604245898537489412193582793363085297083706993806367238932765956967786653691158724608*y)+(55202292524224882658068179283162580799943753325514939532875214883328909208236421862904916997154876244564116704256448829695140780126635277263184907066146816))*hq+((-2350*y^3)+(6501*y^2)+(-15969*y)+(5786))*he
    norm_num at h0
  · have h0 : (3759414104935421972563297479243205471236540471720338281031526974918736593146992289107123100639442287241813450131094738724089763551463355150198349589852979200 : L)=0 := by linear_combination ((1732888567178473985053980533818655943923026026025070610879356808415796769143069515866778751112384844877700353991406416477155337408779560671980394373963579392*y^2)+(1501778324730331735397163416621689635279211830959548152979655527554622082596214595157610248589003063826138179498236555011409182069123465078709544309495955456*y)+(1525105437182008591958220996548295674768324990673269919598798520418383772260062968364258325446156389929799293427027835384655611626894318030334043764014710784))*hq+((-28526*y^3)+(162735*y^2)+(-81834*y)+(94017))*he
    norm_num at h0

end
end FctCubeSeven.C8.Dyadic

end JoinC8DyadicAway

section JoinC8DyadicSources

/-! Three invariant local degree-zero sources for the actual C8 frame.
The contact-ratio formula is kept separate from integral normalization. -/
namespace FctCubeSeven.C8.Dyadic

open Matrix Octic Octic.Pull NumberField Cyclic.Special KleinDiv.Fibre KleinTensor
open GridFrames C5.Realization
open scoped Classical
noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

variable {K k L : Type} [Field K] [NumberField K] [Field k] [CharZero k] [IsAlgClosed k]
    [Field L] [CharZero L] [Algebra ℚ_[2] L] [IsAlgClosed L]
    {θ : 𝓞 K} {ζ : k} {φ : k→ₐ[ℚ]L}

def sourceX (i : Fin 3) (w : ℤ_[2]) : Pull.V L :=
  ![-1,(seed i:L)+2^40*algebraMap ℚ_[2] L (w:ℚ_[2]),(chartZ i:L)]

def sourceBase : Pull.V L := Pull.incl record8.anchor

omit [CharZero L] [Algebra ℚ_[2] L] [IsAlgClosed L] in
theorem sourceBase_vector : (sourceBase : Pull.V L)=![2,-1,0] := by
  rw [sourceBase,Entry.anchor_eq]
  change KleinTensor.embed (⟨2,-1,0⟩ : Form1 ℤ)=(![2,-1,0] : Pull.V L)
  simp [KleinTensor.embed]

def chartOK (i : Fin 3) (w : ℤ_[2]) : Prop :=
  curve (-1:ℤ_[2]) ((seed i:ℤ_[2])+2^40*w) (chartZ i:ℤ_[2])=0

theorem exists_chart (i : Fin 3) : ∃ w : ℤ_[2], chartOK i w := point_near i

omit [CharZero L] [IsAlgClosed L] in
private theorem form_source (i : Fin 3) (w : ℤ_[2]) (hw : chartOK i w) :
    curve ((sourceX (L:=L) i w) 0) ((sourceX (L:=L) i w) 1) ((sourceX (L:=L) i w) 2)=0 := by
  let f := (algebraMap ℚ_[2] L).comp (algebraMap ℤ_[2] ℚ_[2])
  unfold chartOK at hw
  have h := congrArg f hw
  change curve (-1:L) ((seed i:L)+2^40*algebraMap ℚ_[2] L (w:ℚ_[2])) (chartZ i:L)=0
  simpa only [curve,map_add,map_sub,map_mul,map_pow,map_intCast,map_ofNat,
    map_neg,map_one,map_zero,RingHom.comp_apply,PadicInt.algebraMap_apply,f] using h

omit [IsAlgClosed L] in
private theorem fixed_sourceX (g : Gal(L/ℚ_[2])) (i : Fin 3) (w : ℤ_[2]) :
    restrictionQ g ∘ sourceX (L:=L) i w=sourceX i w := by
  have hw : restrictionQ g (algebraMap ℚ_[2] L (w:ℚ_[2]))=algebraMap ℚ_[2] L (w:ℚ_[2]) :=
    g.commutes _
  funext j
  fin_cases j <;> simp [Function.comp_apply,sourceX,hw,map_ofNat]

def divisorAt (m : C8Pair θ ζ φ) (i : Fin 3) (w : ℤ_[2]) : Divisor L :=
  relativeSource (m.N.map φ) (sourceX i w) sourceBase

omit [IsAlgClosed k] in
theorem local_source (m : C8Pair θ ζ φ) (hz : IsPrimitiveRoot ζ 7)
    (i : Fin 3) (w : ℤ_[2]) (hi : chartOK i w) :
    let D := divisorAt m i w
    Away D ∧ weight D=0 ∧
      (∀ g : Gal(L/ℚ_[2]), push (Cyclic.Passport.move (m.N.map φ) (restrictionQ g)) D=D) ∧
      (∀ s : K→ₐ[ℚ]L, record8.cub (s (θ:K)) (sourceX i w)≠0 ∧
        record8.cub (s (θ:K)) sourceBase≠0) ∧
      ∀ s t : K→ₐ[ℚ]L, s≠t →
        dpair (φ ζ) (m.loc s) (m.loc t) D=
          (record8.cub (t (θ:K)) (sourceX i w)/record8.cub (t (θ:K)) sourceBase)/
            (record8.cub (s (θ:K)) (sourceX i w)/record8.cub (s (θ:K)) sourceBase) := by
  let N := m.N.map φ
  let X := sourceX (L:=L) i w
  let Y := sourceBase (L:=L)
  have hN : record8.Represents (φ m.t) N := m.localRep
  have hreg : record8.Registered 7 := record8_registered
  have hη := hz.map_of_injective φ.injective
  have hh : curve (X 0) (X 1) (X 2)=0 := form_source i w hi
  have hX : record8.form X=0 := (curve_agrees X).trans hh
  have hY : record8.form Y=0 := by
    rw [show Y=Pull.incl record8.anchor from rfl,record8.form_eq,hreg.agrees,hreg.on_curve,Rat.cast_zero]
  have hXH : Pull.H (N *ᵥ X)≠0 := away_at hN i (y:=X 1) hh
  have hYH : Pull.H (N *ᵥ Y)≠0 := (hN.above hreg).six
  have hXS : record8.scale X≠0 := scale_at i (y:=X 1) hh
  have hYS : record8.scale Y≠0 := by
    have e : record8.scale Y=(record8.scale record8.anchor:ℚ) := by
      simp only [Y,sourceBase,KleinTensor.Entry.scale,Form3.val,Pull.incl]
      push_cast
      rfl
    rw [e]
    exact_mod_cast record8_scale_anchor
  have hc (s : K→ₐ[ℚ]L) : record8.cub (s (θ:K)) X≠0 ∧ record8.cub (s (θ:K)) Y≠0 :=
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
    (m.localLabels t) hreg record8_scale_anchor X Y hX hY hXH hYH hXS hYS

end
end FctCubeSeven.C8.Dyadic

end JoinC8DyadicSources

section JoinC8DyadicRatio

/-! The contact quotient attached to a local source differs from
its integral product by the square at the registered anchor. -/
namespace FctCubeSeven.C8.Dyadic
open Matrix Octic Octic.Pull KleinTensor
noncomputable section
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

variable {L : Type} [Field L] [CharZero L] [Algebra ℚ_[2] L]

def quotientContact (i : Fin 3) (w : ℤ_[2]) : Field8 :=
  cubEnd i w/cubStart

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

theorem image_quotient (σ : Field8 →ₐ[ℚ_[2]] L) (i : Fin 3) (w : ℤ_[2]) :
    σ (quotientContact i w)=record8.cub (σ link.origin) (sourceX i w)/
      record8.cub (σ link.origin) sourceBase := by
  have hw : σ.toRingHom (algebraMap ℚ_[2] Field8 (w:ℚ_[2]))=
      algebraMap ℚ_[2] L (w:ℚ_[2]) := σ.commutes _
  rw [sourceBase_vector (L:=L)]
  change σ.toRingHom (cubEnd i w/cubStart)=_
  rw [map_div₀,cubEnd,cubStart,OcticTwo.map_cubic,OcticTwo.map_cubic]
  simp only [sourceX,map_mul,map_pow,map_add,map_ofNat,map_zero,map_one,map_neg,map_intCast,hw]
  rfl

end
end FctCubeSeven.C8.Dyadic

end JoinC8DyadicRatio

section JoinC8DyadicSeparate

/-! The explicit local characters exclude all seven imported bits,
including both scalar corrections, once genuine cyclic root ratios exist. -/
namespace FctCubeSeven.C8.Dyadic

open C5.Octic C5.Octic.Row NumberField GridFrames
noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

def pick {A : Type} [One A] (b : Bool) (x : A) : A := if b then x else 1

def pointProd {A : Type} [Monoid A] (f : Fin 3→A) (b c d : Bool) : A :=
  pick b (f 0)*pick c (f 1)*pick d (f 2)

def unitProd {K : Type} [Field K] [NumberField K] (θ : 𝓞 K)
    (hθ : θ^8=value θ (Smooth.original 1)) (e : Fin 4→Bool) : K :=
  ∏ i, pick (e i) (Smooth.unitVal 1 θ hθ i)

private def allOrders : Fin 7→ℕ := ![1,0,0,0,121,116,121]

private theorem even_mask_of_order :
    ∀ n, Nat.mod (OcticTwo.selectedOrder allOrders n) 2=0 → evenMask n=true := by
  decide +kernel

theorem unit_and_contact_bits {K : Type} [Field K] [NumberField K]
    (θ : 𝓞 K) (hθ : θ^8=value θ (Smooth.original 1))
    (P : PowerBasis ℚ K) (hp : P.gen=(θ:K)) (e : Fin 4→Bool)
    (w : Fin 3→ℤ_[2]) (b c d : Bool)
    (h : ScalarSquare (link.globalEmbedding θ hθ P hp (unitProd θ hθ e)*
      pointProd (fun i => contact i (w i)) b c d)) :
    b=false ∧ c=false ∧ d=false ∧ ∀ i,e i=false := by
  let j := link.globalEmbedding θ hθ P hp
  let A (i : Fin 4) := j (Smooth.unitVal 1 θ hθ i)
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
    (θ : 𝓞 K) (hθ : θ^8=value θ (Smooth.original 1))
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
  have hj : j x=(q:Field8)*j (unitProd θ hθ e)*(j z)^2 := by
    rw [hxval,map_mul,map_mul,map_ratCast,map_pow]
  change IsSquare (j (unitProd θ hθ e)*p'*algebraMap ℚ_[2] Field8 (r*(q:ℚ_[2])))
  rw [hV]
  exact cancel_scaled q r (j x) (j (unitProd θ hθ e)) (j z) p v hjz hj hs

end
end FctCubeSeven.C8.Dyadic

end JoinC8DyadicSeparate

section JoinC8DyadicRankCore

/-! Refine the C8 fixed-period mod-two index by the three actual local
sources. The global kernel vanishes by reflection along the single
dyadic embedding orbit, not by an extra rank assumption. -/
namespace FctCubeSeven.C8.Dyadic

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

omit [IsAlgClosure ℚ k] in
theorem roots_to_scalar (m : C8Pair θ ζ φ) (hz : IsPrimitiveRoot ζ 7)
    (hθ : θ^8=value θ (Smooth.original 1)) (P : PowerBasis ℚ K) (hp : P.gen=(θ:K)) (hd : P.dim=8)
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
  let s (σ : Field8 →ₐ[ℚ_[2]] L) : K→ₐ[ℚ]L := (σ.toRingHom.comp j.toRingHom).toRatAlgHom
  let l (σ : Field8 →ₐ[ℚ_[2]] L) := m.loc (s σ)
  let Q (i : Fin 3) := quotientContact i (w i)
  let z := j x*pointProd Q b c d
  have hp0 (i : Fin 3) : Q i≠0 := quotient_ne_zero i _
  have hbit (e : Bool) (i : Fin 3) : pick e (Q i)≠0 := by
    cases e <;> simp [pick,hp0]
  have hz0 : z≠0 := mul_ne_zero ((map_ne_zero j).mpr hx)
    (mul_ne_zero (mul_ne_zero (hbit b 0) (hbit c 1)) (hbit d 2))
  have hs : Function.Injective s := (link.all_labels θ hθ P hp hd L).1
  have hθs (σ : Field8 →ₐ[ℚ_[2]] L) : s σ (θ:K)=σ link.origin := by
    change σ (j (θ:K))=_
    rw [show j (θ:K)=link.origin from link.globalEmbedding_gen θ hθ P hp]
  have hmove (g : Gal(L/ℚ_[2])) (σ : Field8 →ₐ[ℚ_[2]] L) :
      (m.u g).label (l σ)=l (g.toAlgHom.comp σ) := by
    dsimp only [l]
    exact m.local_action hz g (s σ)
  have hpair (σ τ : Field8 →ₐ[ℚ_[2]] L) (hστ : σ≠τ) (i : Fin 3) :
      dpair (φ ζ) (l σ) (l τ) (divisorAt m i (w i))=τ (Q i)/σ (Q i) := by
    obtain ⟨_,_,_,_,he⟩ := local_source m hz i (w i) (hw i)
    have e := he (s σ) (s τ) (hs.ne hστ)
    simpa only [l,Q,hθs,image_quotient] using e
  obtain ⟨u,hu₀,hu₁,hu₂,hu₃⟩ := h
  let U (σ τ : Field8 →ₐ[ℚ_[2]] L) := u (l σ) (l τ)
  have hU₀ (σ : Field8→ₐ[ℚ_[2]]L) : U σ σ=1 := hu₀ (l σ)
  have hU₁ (σ τ ρ : Field8→ₐ[ℚ_[2]]L) : U σ τ*U τ ρ=U σ ρ := hu₁ (l σ) (l τ) (l ρ)
  have hU₂ (σ τ : Field8→ₐ[ℚ_[2]]L) : (U σ τ)^2=τ z/σ z := by
    by_cases hστ : σ=τ
    · subst τ
      rw [hU₀,one_pow,div_self ((map_ne_zero σ).mpr hz0)]
    have h := hu₂ (l σ) (l τ) ((m.loc.injective.comp hs).ne hστ)
    dsimp only at h
    have entry (ρ : Field8→ₐ[ℚ_[2]]L) : φ (m.lab.symm (l ρ) x)=ρ (j x) :=
      matching_entry m.labelAgreement (s ρ) x
    rw [hpair σ τ hστ 0,hpair σ τ hστ 1,hpair σ τ hστ 2,
      map_div₀,entry τ,entry σ] at h
    have bitMap (ρ : Field8→ₐ[ℚ_[2]]L) (i : Fin 3) (t : Bool) :
        ρ (pick t (Q i))=pick t (ρ (Q i)) := by cases t <;> simp [pick]
    rw [show U σ τ=u (l σ) (l τ) from rfl,h]
    simp only [z,pointProd,map_mul,bitMap,mul_div_mul_comm,choose_ratio,mul_assoc]
    rfl
  have hU₃ (g : Gal(L/ℚ_[2])) (σ τ : Field8→ₐ[ℚ_[2]]L) :
      g (U σ τ)=U (g.toAlgHom.comp σ) (g.toAlgHom.comp τ) := by
    change restrictionQ g (u (l σ) (l τ))=_
    exact (hu₃ g (l σ) (l τ)).trans (congrArg₂ u (hmove g σ) (hmove g τ))
  have hUn (σ τ : Field8→ₐ[ℚ_[2]]L) : U σ τ≠0 := by
    intro he
    have hh := hU₁ σ τ σ
    rw [he,zero_mul,hU₀] at hh
    exact zero_ne_one hh
  let σ₀ : Field8→ₐ[ℚ_[2]]L := IsAlgClosed.lift
  let a (σ : Field8→ₐ[ℚ_[2]]L) := U σ₀ σ
  have ha (σ τ : Field8→ₐ[ℚ_[2]]L) : U σ τ=a τ/a σ := by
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

theorem rank_four_of_covered (m : C8Pair θ ζ φ) (hz : IsPrimitiveRoot ζ 7)
    (hθ : θ^8=value θ (Smooth.original 1)) (P : PowerBasis ℚ K) (hp : P.gen=(θ:K)) (hd : P.dim=8)
    (hcov : Smooth.Covered (Smooth.cfg 1) 5 (Smooth.cfg 1).bound) :
    Finite ((fixedPeriods m.s) ⧸ (nsmulAddMonoidHom (α:=fixedPeriods m.s) 2).range) ∧
      Nat.card (ModN (fixedPeriods m.s) 2)≤4 := by
  let G := fixedPeriods m.s
  let H := localGroup m.u
  have hG := m.globalRep.above record8_registered
  have hH := m.localRep.above record8_registered
  have hζ := hz.map_of_injective φ.injective
  have hOrb (i l : Idx) : ∃ g : Gal(L/ℚ_[2]), (m.u g).label i=l := by
    obtain ⟨s,rfl⟩ := m.loc.surjective i
    obtain ⟨t,rfl⟩ := m.loc.surjective l
    obtain ⟨g,hg⟩ := link.label_transitive θ hθ P hp hd L s t
    exact ⟨g,(m.local_action hz g s).trans (congrArg m.loc hg)⟩
  obtain ⟨F⟩ := m.restrict hz
  obtain ⟨finH,capH⟩ := KleinTangent.Deep.local_index hζ m.localRep.unit
    record8.anchor hH m.u hOrb H (fun _=>Iff.rfl)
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
  obtain ⟨W,x,hW,hx,hn,hvs,hLift⟩ := global_supported hz m.globalRep.unit record8.anchor hG
    m.s X.property.1 X.property.2 m.lab (m.global_action hz) (P.finrank.trans hd)
    (Smooth.outside 1 θ hθ P hp hd)
  obtain ⟨q,hq,e,_,v,hxval⟩ := Smooth.global_of_class 1 θ hθ P hp hd
    (Smooth.smooth_class 1 θ hθ P hp hd hcov) x hx hn hvs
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
end FctCubeSeven.C8.Dyadic

end JoinC8DyadicRankCore

section JoinC8DyadicRank

/-! Supply the archived, kernel-computed prime-ideal covering to the
dyadic bound. The statement has no rank or covering assumption. -/
namespace FctCubeSeven.C8.Dyadic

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

theorem rank_four (m : C8Pair θ ζ φ) (hz : IsPrimitiveRoot ζ 7)
    (hθ : θ^8=value θ (Smooth.original 1)) (P : PowerBasis ℚ K) (hp : P.gen=(θ:K)) (hd : P.dim=8) :
    Finite ((fixedPeriods m.s) ⧸ (nsmulAddMonoidHom (α:=fixedPeriods m.s) 2).range) ∧
      Nat.card (ModN (fixedPeriods m.s) 2)≤4 := by
  exact rank_four_of_covered m hz hθ P hp hd Smooth.field8_covered

end
end FctCubeSeven.C8.Dyadic

end JoinC8DyadicRank

section JoinC8GridGlue

/-! C8 uses a single global model at all places and exactly the
same three coefficients in the two finite lanes and the tangent disk. -/
namespace FctCubeSeven.GridFrames
open Matrix Octic
open scoped Classical
noncomputable section

theorem c8_known (w : Pull.V ℤ) (hprim : PrimitiveRep (w 0) (w 1) (w 2))
    (hq : Quartic 7 (w 0) (w 1) (w 2)=0) :
    KnownPoint 7 (w 0) (w 1) (w 2) := by
  apply Smooth.with_field 1
  intro K _ _ θ hθ P hp hd
  apply C5.Realization.with_dyadic
  intro k L _ _ _ _ _ _ _ _ ζ hz φ
  let _ : IsAlgClosed k := IsAlgClosure.isAlgClosed ℚ
  let _ : IsAlgClosed L := IsAlgClosure.isAlgClosed ℚ_[2]
  obtain ⟨m⟩ := c8_pair θ hθ P hp hd hz φ
  obtain ⟨hfin,h₂⟩ := C8.Dyadic.rank_four m hz hθ P hp hd
  obtain ⟨a,h,b,h3,h7,hR⟩ := relation_at_marks 1 hz m.globalRep m.s m.lab
    (m.global_action hz) θ hθ P hp hfin h₂ w hprim hq
  exact Smooth.C8Actual.known_from_algebraic_relation hz m.globalRep w hprim hq h3 h7 hR

theorem c8_onCurve : ∀ (a b c : ℤ), PrimitiveRep a b c → Quartic 7 a b c = 0 → IsListed (TwistJ 7 a b c) := by
  intro a b c hp hq
  exact listed_of_known (c8_known (![a,b,c] : Pull.V ℤ) hp hq)

end
end FctCubeSeven.GridFrames

end JoinC8GridGlue
