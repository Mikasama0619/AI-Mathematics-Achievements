import Conjectures.Goldbach.FctCube7.C9OddJets
import Conjectures.Goldbach.FctCube7.Pack0017
import Conjectures.Goldbach.FctCube7.Pack0038
import Conjectures.Goldbach.FctCube7.Pack0015
import Mathlib.Tactic.NormNum.Prime
import Conjectures.Goldbach.FctCube7.Pack0036

section

/-!
The C9 origin and second mark now give actual group leading data
for two of the three columns at the main prime. The unknown-point
column must still be derived from its own actual tangent.
-/
open scoped Classical
noncomputable section

namespace FctCubeSeven.C9.Odd
open Matrix Octic Smooth.Grid251 Smooth.OddFrame Smooth.NormResidue

/-- Comparison with the registered grid is made at the global endpoint. -/
def mainFrame9 : Pull.M ℤ :=
  !![12205,48529,40952;61860,48446,47559;5613,36145,61193]

def markZ (s : Bool) : Pull.V ℤ := if s then ![1,1,0] else ![0,0,1]

theorem mark_cast (s : Bool) : castVec ℚ (markZ s) = mark s := by
  funext j
  cases s <;> fin_cases j <;> norm_num [castVec,markZ,mark]

theorem frame_mul_mark (s : Bool) :
    coordsTriple (castVec R (mainFrame9 *ᵥ markZ s)) = rawMark251 s := by
  cases s <;> decide +kernel

variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K]
    {ζ : K} {N : Pull.M K}
variable (M : ActualFrame (integers K) ζ N 8 mainFrame9)

theorem mark_chart_match (hr : ‖(251 : K)‖ < 1) (b : Bool) :
    M.raw (mark b) 0 ≠ 0 ∧
      MatchTriple q251 M.coefficients (coordsTriple (M.chart (mark b))) (normMark251 b) := by
  have hN : normalize (coordsTriple (castVec R (mainFrame9 *ᵥ markZ b))) = some (normMark251 b) := by
    rw [frame_mul_mark]
    exact normalize_marks b
  rw [←mark_cast b]
  exact M.chart_match hr (markZ b) hN

theorem actual_mark_digit (hr : 0 < ‖(251 : K)‖) (hr' : ‖(251 : K)‖ ≤ 1 / 4)
    (h₂ : ‖(2 : K)‖ = 1) (b : Bool) (j : Fin 3) :
    M.AnchorFit ((252 : ℕ) • M.proj (mark b) j) (tripleAt (anchorDigits251 b) j) := by
  have hsmall : ‖(251 : K)‖ < 1 := by linarith
  obtain ⟨h0, hmatch⟩ := mark_chart_match M hsmall b
  exact M.anchor_vector_sound hr hr' h₂ (mark_curve b) h0 hmatch (anchor_certificate251 b) j

def anchorColumns (j : Fin 3) : Fin 2 → (Cyclic.E K).Point :=
  ![(252 : ℕ) • (M.proj (mark true) j - M.proj (mark false) j),
    (252 : ℕ) • (-((4 : ℕ) • M.proj (mark false) j))]

theorem actual_anchor_U (hr : 0 < ‖(251 : K)‖) (hr' : ‖(251 : K)‖ ≤ 1 / 4)
    (h₂ : ‖(2 : K)‖ = 1) (b : Bool) (j : Fin 3) :
    M.AnchorFit (anchorColumns M j 0) (leadingMatrix251 b j 0) := by
  have hA := actual_mark_digit M hr hr' h₂ true j
  have hO := actual_mark_digit M hr hr' h₂ false j
  have hfit := M.anchor_fit_sub hr hr' hA hO
  have he := (nsmulAddMonoidHom (α := (Cyclic.E K).Point) (252 : ℕ)).map_sub
    (M.proj (mark true) j) (M.proj (mark false) j)
  change (252 : ℕ) • (M.proj (mark true) j - M.proj (mark false) j) = _ at he
  have hd : leadingMatrix251 b j 0 =
      tripleAt (anchorDigits251 true) j - tripleAt (anchorDigits251 false) j := by
    fin_cases j <;> rfl
  rw [hd]
  change M.AnchorFit ((252 : ℕ) • (M.proj (mark true) j - M.proj (mark false) j)) _
  rw [he]
  exact hfit

theorem actual_anchor_V (hr : 0 < ‖(251 : K)‖) (hr' : ‖(251 : K)‖ ≤ 1 / 4)
    (h₂ : ‖(2 : K)‖ = 1) (b : Bool) (j : Fin 3) :
    M.AnchorFit (anchorColumns M j 1) (leadingMatrix251 b j 1) := by
  have hO := actual_mark_digit M hr hr' h₂ false j
  have hfit := M.anchor_fit_zsmul hr hr' hO (-4)
  let f : (Cyclic.E K).Point →+ (Cyclic.E K).Point := nsmulAddMonoidHom (252 : ℕ)
  have he : f (-((4 : ℕ) • M.proj (mark false) j)) =
      (-4 : ℤ) • f (M.proj (mark false) j) := by
    rw [map_neg, map_nsmul, show (-4 : ℤ) = -((4 : ℕ) : ℤ) by rfl, neg_zsmul, natCast_zsmul]
  change M.AnchorFit (f (-((4 : ℕ) • M.proj (mark false) j))) _
  rw [he]
  change M.AnchorFit _ ((-4:S)*tripleAt (anchorDigits251 false) j)
  simp only [Int.cast_neg, Int.cast_ofNat] at hfit
  exact hfit

end FctCubeSeven.C9.Odd

end
end

section

/-! The actual charts at rows 150 and 60 share one global relation.
The two tangents have nonzero determinant modulo the main prime. -/
open scoped BigOperators Classical
noncomputable section
namespace FctCubeSeven.C9.Odd

open Matrix Octic Smooth Smooth.Grid251 Smooth.OddFrame Smooth.NormResidue C5.Formal

private theorem finite_dy_inverse (b : Bool) :
    ∃ c : R, unitInv (1+3*(normMark251 b).2.1^2*(normMark251 b).2.2) = some c := by
  refine ⟨conjInv (1+3*(normMark251 b).2.1^2*(normMark251 b).2.2), ?_⟩
  cases b <;> decide +kernel

variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K]
    {ζ : K} {N : Pull.M K}
variable (M : ActualFrame (integers K) ζ N 8 mainFrame9)

def scales (d : K) : Fin 3 → K := ![251,251,d]

set_option maxHeartbeats 1800000 in
theorem chart_eq_on_actual_disk
    (hr : 0 < ‖(251 : K)‖) (hr' : ‖(251 : K)‖ ≤ 1 / 4) (h₂ : ‖(2 : K)‖ = 1)
    (b : Bool) {q : Pull.V ℚ} (hq : Pull.fi 8 q = 0) (hq0 : M.raw q 0 ≠ 0)
    (hyq : ‖M.chart q 1-M.chart (mark b) 1‖ ≤ ‖(251 : K)‖)
    (hzq : ‖M.chart q 2-M.chart (mark b) 2‖ ≤ ‖(251 : K)‖)
    {a h k : ℤ} (ha : a ≠ 0) (hR : SharedRelation (ζ:=ζ) (N:=N) q a h k) :
    M.chart q = M.chart (mark b) := by
  have hr₁ : ‖(251 : K)‖ < 1 := by linarith
  letI : IsLocalHom (q251 (K := K)) := q251_local hr₁
  obtain ⟨ho0, hmatch⟩ := mark_chart_match M hr₁ b
  by_contra hne
  obtain ⟨c, hc⟩ := finite_dy_inverse b
  have hdy : ‖KleinJet.dy (M.chart (mark b) 1) (M.chart (mark b) 2)‖ = 1 :=
    M.dy_unit_of_inverse hmatch hc
  have hT : vectorTangent (trialSource (normMark251 b)) (normMark251 b) = some (tangentDigits251 b) :=
    tangent_certificate251 b
  obtain ⟨d, hd, hd', hfit⟩ := M.tangent_vector_of_disk hr hr' h₂ hq (mark_curve b)
    hq0 ho0 hne hyq hzq hmatch (.inl hdy) hT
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
      Near ‖scales d l‖ (columns M b q j l) ∧
      ‖t (columns M b q j l) / scales d l - M.digits (leadingMatrix251 b) j l‖ < 1 := by
    fin_cases l
    · exact actual_anchor_U M hr hr' h₂ b j
    · exact actual_anchor_V M hr hr' h₂ b j
    · exact hfit j
  have hp : ∃ l : Fin 3, (coeffs b a h k l : K) ≠ 0 := by
    refine ⟨2, ?_⟩
    change ((-a:ℤ) : K) ≠ 0
    exact_mod_cast (neg_ne_zero.mpr ha)
  exact Leading.excludes_relation 251 hr hr' (columns M b q) (scales d)
    (M.digits (leadingMatrix251 b)) hD hD' (fun j l => (hAll j l).1) (fun j l => (hAll j l).2)
    (Anchor.independent_of_unit_det _ (M.digit_entry_norm (leadingMatrix251 b))
      (M.digit_det_norm hr₁ (leadingMatrix251 b) (finite_matrix_unit b)))
    (coeffs b a h k) hp (projected_relation M hR b)

end FctCubeSeven.C9.Odd

end
end

section

/-! The C9 protected rays control the actual 251-adic chart radius.
The bound uses divisibility of an integer cross numerator, not a
discreteness assumption on the norm of the ambient field. -/
open scoped Classical
noncomputable section

namespace FctCubeSeven.C9.Odd

open Matrix Octic Grid Grid.Sieve GridFrames Smooth.OddFrame Smooth.NormResidue

local instance : Fact (Nat.Prime 251) := ⟨by norm_num⟩

theorem mark_row (s : Bool) :
    RowAt (ZMod 251) mainFrame9 (main lane).g (mainRow s) (markZ s) := by
  refine ⟨if s then 243 else 39, ?_, ?_⟩
  · cases s <;> decide +kernel
  · funext j
    cases s <;> fin_cases j <;> decide +kernel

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
  have hW : ((mainFrame9 *ᵥ w) 0 : ZMod 251) ≠ 0 := hw0.symm ▸ ha
  have hM : ((mainFrame9 *ᵥ markZ s) 0 : ZMod 251) ≠ 0 := hm0.symm ▸ hb
  have h1 := M.first_unit hr w hW
  refine ⟨norm_pos_iff.mp (by rw [h1]; exact zero_lt_one), ?_⟩
  intro j
  rw [← mark_cast s]
  apply M.chart_close_of_cross hr w (markZ s) hW hM j
  rw [hRow j, hMark j, hw0, hm0]
  ring

end FctCubeSeven.C9.Odd

end
end

section

/-!
For a fixed actual global relation, row 150 is precisely the ray
of the first mark and row 60 is precisely the ray of the second.
The integer coefficient of the unknown point is nonzero.
-/
open scoped Classical
noncomputable section
namespace FctCubeSeven.C9.Odd

open Matrix Octic Grid Grid.Sieve GridFrames Smooth.OddFrame Smooth.NormResidue

local instance : Fact (Nat.Prime 251) := ⟨by norm_num⟩

variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K]
    {ζ : K} {N : Pull.M K}

private theorem norm_two (hr₁ : ‖(251 : K)‖ < 1) : ‖(2 : K)‖ = 1 := by
  let V := integers K
  let F := IsLocalRing.ResidueField V
  letI : CharP F 251 := residue_char K (by norm_num : Nat.Prime 251) hr₁
  let ρ : V →+* F := IsLocalRing.residue V
  have h2F : (2 : F) ≠ 0 := by
    have h := mt (CharP.cast_eq_zero_iff F 251 2).mp (by decide)
    simpa only [Nat.cast_ofNat] using h
  have he : ρ (2 : V) ≠ 0 := by simpa only [map_ofNat] using h2F
  have hn : ‖V.subtype (2 : V)‖ = 1 := (norm_one_iff K (2 : V)).mpr he
  rw [map_ofNat] at hn
  exact hn

private theorem rational_ray (M : ActualFrame (integers K) ζ N 8 mainFrame9)
    (s : Bool) {q : Pull.V ℚ} (hq : M.raw q 0 ≠ 0) (hm : M.raw (mark s) 0 ≠ 0)
    (he : M.chart q = M.chart (mark s)) :
    ∃ r : ℚ, r ≠ 0 ∧ q = r • mark s := by
  let u := (M.raw q 0)⁻¹
  let v := (M.raw (mark s) 0)⁻¹
  have hu : u ≠ 0 := inv_ne_zero hq
  have hv : v ≠ 0 := inv_ne_zero hm
  have h (i : Fin 3) : u * (q i : K) = v * (mark s i : K) := by
    simpa only [u,v,Pi.smul_apply,smul_eq_mul,Pull.incl] using congrFun (M.chart_eq_projective he) i
  have hs : u * (q (pivotCoord s) : K) = v := by
    simpa only [mark_pivot,Rat.cast_one,mul_one] using h (pivotCoord s)
  have hn : q (pivotCoord s) ≠ 0 := by
    intro hz
    rw [hz,Rat.cast_zero,mul_zero] at hs
    exact hv hs.symm
  refine ⟨q (pivotCoord s),hn,?_⟩
  funext i
  change q i = q (pivotCoord s) * mark s i
  have hel : (q i : K) = (q (pivotCoord s) : K) * (mark s i : K) := by
    apply mul_left_cancel₀ hu
    rw [←mul_assoc,hs]
    exact h i
  exact_mod_cast hel

set_option maxHeartbeats 1800000 in
theorem unique_on_actual_row (M : ActualFrame (integers K) ζ N 8 mainFrame9)
    (hsmall : ‖(251 : K)‖ ≤ 1 / 4) (w : Pull.V ℤ)
    (hq : Quartic 8 (w 0) (w 1) (w 2) = 0) (s : Bool)
    (hrow : RowAt (ZMod 251) mainFrame9 (main lane).g (mainRow s) w)
    {a h k : ℤ} (ha : a ≠ 0) (hR : SharedRelation (ζ:=ζ) (N:=N) (castVec ℚ w) a h k) :
    (∃ r : ℚ, r ≠ 0 ∧ castVec ℚ w = r • mark s) ∧ KnownPoint 8 (w 0) (w 1) (w 2) := by
  have hr : 0 < ‖(251 : K)‖ := norm_pos_iff.mpr (by norm_num)
  have hr₁ : ‖(251 : K)‖ < 1 := by linarith
  obtain ⟨hw0, hd⟩ := actual_row_disk M w hr₁ hrow
  have hq' : Pull.fi 8 (castVec ℚ w) = 0 := hq
  have hm := (mark_chart_match M hr₁ s).1
  have he := chart_eq_on_actual_disk M hr hsmall (norm_two hr₁) s hq' hw0 (hd 1) (hd 2) ha hR
  exact ⟨rational_ray M s hw0 hm he,known_of_chart_eq M s hw0 hm he⟩

end FctCubeSeven.C9.Odd

end
end

section

/-! From a single primitive global C9 relation to its two actual
protected disks. This lemma does not construct the rank bound that
supplies the relation. -/
open scoped Classical
noncomputable section

namespace FctCubeSeven.C9.Odd

open Matrix Octic Grid Grid.Sieve GridFrames Smooth.OddFrame Smooth.NormResidue

local instance : Fact (Nat.Prime 251) := ⟨Marks.prime251⟩

theorem registered_main_frame : mainFrame9 = GridSeeds.frame9_251 := rfl

theorem shared_global_iff {K : Type} [Field K] [CharZero K] {ζ : K} {N : Pull.M K}
    {q : Pull.V ℚ} {a h k : ℤ} :
    SharedRelation (ζ:=ζ) (N:=N) q a h k ↔
    GlobalRelation ζ N lane q (mark false) (mark true) (mark false) a h k := by
  unfold GlobalRelation
  rw [if_neg (by decide : lane ≠ 0)]
  rfl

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
  exact shared_global_iff.mp hR

variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K] [IsAlgClosed K]
    {ζ t₀ : K} {N : Pull.M K}

theorem known_of_global (hζ : IsPrimitiveRoot ζ 7) (hN : KleinTensor.record9.Represents t₀ N)
    (hsmall : ‖(251 : K)‖ ≤ 1 / 4) (w : Pull.V ℤ)
    (hprim : PrimitiveRep (w 0) (w 1) (w 2)) (hq : Quartic 8 (w 0) (w 1) (w 2) = 0)
    {a h k : ℤ} (h3 : ¬3 ∣ a ∨ ¬3 ∣ h ∨ ¬3 ∣ k) (h7 : ¬7 ∣ a ∨ ¬7 ∣ h ∨ ¬7 ∣ k)
    (hR : SharedRelation (ζ:=ζ) (N:=N) (castVec ℚ w) a h k) :
    KnownPoint 8 (w 0) (w 1) (w 2) := by
  have hr₁ : ‖(251 : K)‖ < 1 := by linarith
  let V := integers K
  let F := IsLocalRing.ResidueField V
  letI : CharP F 251 := residue_char K Marks.prime251 hr₁
  let ρ : V →+* F := IsLocalRing.residue V
  have seed : Good.Seeds.Matches KleinTensor.record9 251 17394 60180 21783 48377 mainFrame9 :=
    by rw [registered_main_frame]; exact GridSeeds.matches9_251
  obtain ⟨M⟩ := Smooth.OddFrame.realize ρ hζ KleinTensor.record9_ok KleinTensor.record9_registered hN seed
  obtain ⟨ha, r, hr', hrow⟩ := two_lane_filter hζ lane hN w hprim hq h3 h7 (shared_to_sieve hR)
  obtain ⟨s, hs⟩ := anchor_to_row hr'
  have hrow' : RowAt (ZMod 251) mainFrame9 (main lane).g (mainRow s) w := by
    rw [← hs]
    exact hrow
  exact (unique_on_actual_row M hsmall w hq s hrow' ha hR).2

end FctCubeSeven.C9.Odd

end
end
