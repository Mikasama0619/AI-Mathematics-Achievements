import Conjectures.Goldbach.FctCube7.Pack0037
import Conjectures.Goldbach.FctCube7.Pack0017
import Conjectures.Goldbach.FctCube7.Pack0038
import Conjectures.Goldbach.FctCube7.Pack0036

/-!
Normalized Klein charts on both surviving C10 rows. The chart is the
actual global one, equipped with the same 251-adic valuation as the
rank relation. Equality of the charts is descended directly at the
unit first coordinate of each mark.
-/
namespace FctCubeSeven.GridFrames.C10Odd
open Matrix Octic Cyclic C5.Formal Grid Grid.Sieve
open Smooth Smooth.Grid251 Smooth.OddFrame Smooth.NormResidue Smooth.C10Odd
open scoped Classical

noncomputable section

local instance : Fact (Nat.Prime 251) := ⟨Marks.prime251⟩
variable {L : Type} [NormedField L] [IsUltrametricDist L] [CharZero L]
    {ζ : L} {N : Pull.M L}
variable (M : ActualFrame (integers L) ζ N 9 frame10)

def mark (b : Bool) : Fin 3 := if b then 1 else 0
def chosen (b : Bool) : Pull.V ℚ := if b then next10 else origin10

private theorem chosen_curve (b : Bool) : Pull.fi 9 (chosen b) = 0 := by
  cases b
  · exact origin_curve
  · exact next_curve

private theorem toRat_cast (w : Pull.V ℤ) : toRat w = castVec ℚ w := by
  funext j
  fin_cases j <;> rfl

private theorem chosen_cast (b : Bool) : castVec ℚ (Marks.point 3 (mark b)) = chosen b := by
  cases b <;> funext j <;> fin_cases j <;>
    norm_num [mark, Marks.point, castVec, chosen, origin10, next10]

private theorem seed_ray {b : Bool} {w : Pull.V ℤ}
    (h : RowAt (ZMod 251) (Marks.mainFrame 3) (main 3).g
      (Marks.label (main 3) (mark b)) w) :
    ∃ a : ZMod 251, a ≠ 0 ∧ ∀ j : Fin 3,
      ((frame10 *ᵥ w) j : ZMod 251) =
        a * rowPoint (ZMod 251) (main 3).g (Marks.label (main 3) (mark b)) j := by
  obtain ⟨a, ha, hv⟩ := h
  let f := Int.castRingHom (ZMod 251)
  have hw : f ∘ w = vint (ZMod 251) (w 0) (w 1) (w 2) := by
    funext j
    fin_cases j <;> rfl
  refine ⟨a, ha, fun j => ?_⟩
  have he := RingHom.map_mulVec f frame10 w j
  rw [hw] at he
  exact he.trans (congrFun hv j)

private theorem seed_first (b : Bool) :
    rowPoint (ZMod 251) (main 3).g (Marks.label (main 3) (mark b)) 0 = 1 := by
  cases b <;> decide +kernel

private theorem row_disk (b : Bool) (w : Pull.V ℤ) (hr : ‖(251 : L)‖ < 1)
    (h : RowAt (ZMod 251) (Marks.mainFrame 3) (main 3).g
      (Marks.label (main 3) (mark b)) w) :
    M.raw (toRat w) 0 ≠ 0 ∧ ∀ j : Fin 3,
      ‖M.chart (toRat w) j - M.chart (chosen b) j‖ ≤ ‖(251 : L)‖ := by
  obtain ⟨a, ha, hw⟩ := seed_ray (b:=b) h
  obtain ⟨c, hc, ho⟩ := seed_ray (b:=b) (Marks.mark_main 3 (mark b))
  have hw0 := hw 0
  have ho0 := ho 0
  rw [seed_first, mul_one] at hw0 ho0
  have hw' : ((frame10 *ᵥ w) 0 : ZMod 251) ≠ 0 := fun hz => ha (hw0.symm.trans hz)
  have ho' : ((frame10 *ᵥ Marks.point 3 (mark b)) 0 : ZMod 251) ≠ 0 :=
    fun hz => hc (ho0.symm.trans hz)
  have h1 := M.first_unit hr w hw'
  rw [toRat_cast, ← chosen_cast]
  refine ⟨norm_pos_iff.mp (by rw [h1]; exact zero_lt_one), fun j => ?_⟩
  apply M.chart_close_of_cross hr w (Marks.point 3 (mark b)) hw' ho'
  rw [hw j, ho j, hw0, ho0]
  ring

private theorem mark_match (b : Bool) (hr : ‖(251 : L)‖ < 1) :
    M.raw (chosen b) 0 ≠ 0 ∧
    MatchTriple q251 M.coefficients (coordsTriple (M.chart (chosen b))) (normalized10 b) := by
  have he : coordsTriple (castVec R (frame10 *ᵥ Marks.point 3 (mark b))) = c10RawAnchor b := by
    cases b <;> decide +kernel
  have ha : normalize (coordsTriple (castVec R (frame10 *ᵥ Marks.point 3 (mark b)))) =
      some (normalized10 b) := by
    rw [he]
    exact normalize_chart10 b
  have hh := M.chart_match hr (Marks.point 3 (mark b)) ha
  rwa [chosen_cast] at hh

private theorem fitted_anchor (hr : 0 < ‖(251 : L)‖) (hr' : ‖(251 : L)‖ ≤ 1 / 4)
    (h₂ : ‖(2 : L)‖ = 1) (b : Bool) (j : Fin 3) :
    M.AnchorFit ((252 : ℕ) • M.proj (chosen b) j) (tripleAt (c10AnchorTop b) j) := by
  have hS : ‖(251 : L)‖ < 1 := hr'.trans_lt (by norm_num)
  letI : IsLocalHom (q251 (K:=L)) := q251_local hS
  obtain ⟨h0, hm⟩ := mark_match M b hS
  have hp := M.projection_matches_view (chosen_curve b) h0 hm j (norm_view10 b j)
  obtain ⟨hN, hD⟩ := anchorDigit_sound M.coefficients hr hr' h₂ hp (c10_anchor_digit b j)
  exact ⟨hN, (M.digitVal_close hr hS.le hD).trans_lt hS⟩

private theorem projective_of_chart {q : Pull.V ℚ} (b : Bool)
    (h0 : M.raw q 0 ≠ 0) (h1 : M.raw (chosen b) 0 ≠ 0)
    (he : M.chart q = M.chart (chosen b)) :
    q 0 ≠ 0 ∧ q = q 0 • chosen b := by
  have hh := M.chart_eq_projective he
  have hscale : (M.raw (chosen b) 0)⁻¹ = (M.raw q 0)⁻¹ * (q 0 : L) := by
    have hh0 := congrFun hh 0
    change (M.raw q 0)⁻¹ * (q 0 : L) = (M.raw (chosen b) 0)⁻¹ * (chosen b 0 : L) at hh0
    rw [show chosen b 0 = 1 by cases b <;> rfl, Rat.cast_one, mul_one] at hh0
    exact hh0.symm
  constructor
  · intro hx
    apply inv_ne_zero h1
    rw [hscale, hx, Rat.cast_zero, mul_zero]
  · funext j
    have hf : (q j : L) = (q 0 : L) * (chosen b j : L) := by
      apply mul_left_cancel₀ (inv_ne_zero h0)
      rw [← mul_assoc, ← hscale]
      exact congrFun hh j
    change q j = q 0 * chosen b j
    exact_mod_cast hf

def centeredCoeff (b : Bool) (a h : ℤ) : ℤ := if b then h-a else h

theorem relation_centered {q : Pull.V ℚ} {a h k : ℤ}
    (hR : SameRelation M q a h k) (b : Bool) (i : Fin 3) :
    a • (M.proj q i - M.proj (chosen b) i) =
      centeredCoeff b a h • (M.proj next10 i - M.proj origin10 i) +
        k • (-((4 : ℕ) • M.proj origin10 i)) := by
  cases b
  · exact hR i
  change a • (M.proj q i - M.proj next10 i) =
    (h-a) • (M.proj next10 i - M.proj origin10 i) +
      k • (-((4 : ℕ) • M.proj origin10 i))
  rw [show M.proj q i - M.proj next10 i =
      (M.proj q i - M.proj origin10 i) - (M.proj next10 i - M.proj origin10 i) by abel,
    zsmul_sub,hR i,sub_zsmul]
  abel

def oddColumns (q : Pull.V ℚ) (b : Bool) (i j : Fin 3) : (Cyclic.E L).Point :=
  (252 : ℕ) • (![M.proj next10 i - M.proj origin10 i,
    -((4 : ℕ) • M.proj origin10 i),
    M.proj q i - M.proj (chosen b) i] : Fin 3 → (Cyclic.E L).Point) j

private theorem columns_relation {q : Pull.V ℚ} {a h k : ℤ}
    (hR : SameRelation M q a h k) (b : Bool) (i : Fin 3) :
    ∑ j, (![centeredCoeff b a h,k,-a] : Fin 3 → ℤ) j • oddColumns M q b i j = 0 := by
  let f : (Cyclic.E L).Point →+ (Cyclic.E L).Point := nsmulAddMonoidHom (252 : ℕ)
  have hZ : centeredCoeff b a h • (M.proj next10 i - M.proj origin10 i) +
      k • (-((4 : ℕ) • M.proj origin10 i)) + (-a) • (M.proj q i - M.proj (chosen b) i) = 0 := by
    rw [←relation_centered M hR b i,neg_zsmul,add_neg_cancel]
  have he := congrArg f hZ
  rw [Fin.sum_univ_three]
  change centeredCoeff b a h • f (M.proj next10 i - M.proj origin10 i) +
    k • f (-((4 : ℕ) • M.proj origin10 i)) + (-a) • f (M.proj q i - M.proj (chosen b) i) = 0
  simpa only [map_add,map_zsmul,map_zero] using he

set_option maxHeartbeats 1400000 in
private theorem excludes_neighbor
    (hr : 0 < ‖(251 : L)‖) (hr' : ‖(251 : L)‖ ≤ 1 / 4) (h₂ : ‖(2 : L)‖ = 1)
    (b : Bool) {q : Pull.V ℚ} {d : L} (hd0 : d ≠ 0) (hd' : ‖d‖ ≤ ‖(251 : L)‖)
    (ht : ∀ i : Fin 3,
      let T := (252 : ℕ) • (M.proj q i - M.proj (chosen b) i)
      Near ‖d‖ T ∧ ‖t T / d - (M.digitVal (tripleAt (tangentDigits10 b) i) : L)‖ < 1)
    {a h k : ℤ} (ha : a ≠ 0) (hR : SameRelation M q a h k) : False := by
  have hr₁ : ‖(251 : L)‖ < 1 := hr'.trans_lt (by norm_num)
  let D : Matrix (Fin 3) (Fin 3) L := M.digits (normalizedMatrix10 b)
  let scale : Fin 3 → L := ![251,251,d]
  have hdP : (251 : L) ≠ 0 := norm_pos_iff.mp hr
  have hn (j : Fin 3) : scale j ≠ 0 := by
    fin_cases j
    · exact hdP
    · exact hdP
    · exact hd0
  have hSmall (j : Fin 3) : ‖scale j‖ ≤ ‖(251 : L)‖ := by
    fin_cases j
    · exact le_rfl
    · exact le_rfl
    · exact hd'
  have hFit (i j : Fin 3) : Near ‖scale j‖ (oddColumns M q b i j) ∧
      ‖t (oddColumns M q b i j) / scale j - D i j‖ < 1 := by
    have hO := fitted_anchor M hr hr' h₂ false i
    have hA := fitted_anchor M hr hr' h₂ true i
    fin_cases j
    · have hh := M.anchor_fit_sub hr hr' hA hO
      rw [c10_u_entry] at hh
      have hcol : oddColumns M q b i 0 =
          (252 : ℕ) • M.proj next10 i - (252 : ℕ) • M.proj origin10 i := by
        change (252 : ℕ) • (M.proj next10 i - M.proj origin10 i) = _
        rw [smul_sub]
      change M.AnchorFit (oddColumns M q b i 0) (tripleAt c10SourceU i)
      rw [hcol]
      exact hh
    · have hh := M.anchor_fit_zsmul hr hr' hO (-4)
      have hvC : (((-4 : ℤ) : S) * tripleAt (c10AnchorTop false) i) =
          tripleAt c10SourceV i := by
        simpa only [Int.cast_neg,Int.cast_ofNat] using c10_v_entry i
      rw [hvC] at hh
      have hcol : oddColumns M q b i 1 = (-4 : ℤ) • ((252 : ℕ) • M.proj origin10 i) := by
        change (252 : ℕ) • (-((4 : ℕ) • M.proj origin10 i)) = _
        let f : (Cyclic.E L).Point →+ (Cyclic.E L).Point := nsmulAddMonoidHom (252 : ℕ)
        change f (-((4 : ℕ) • M.proj origin10 i)) = (-4 : ℤ) • f (M.proj origin10 i)
        rw [map_neg, map_nsmul, show (-4 : ℤ) = -((4 : ℕ) : ℤ) by rfl,
          neg_zsmul, natCast_zsmul]
      change M.AnchorFit (oddColumns M q b i 1) (tripleAt c10SourceV i)
      rw [hcol]
      exact hh
    · exact ht i
  have hdD : ‖D.det‖ = 1 := M.digit_det_norm hr₁ _ (normalizedMatrix10_unit b)
  have hInd := Anchor.independent_of_unit_det D (M.digit_entry_norm (normalizedMatrix10 b)) hdD
  let coeff : Fin 3 → ℤ := ![centeredCoeff b a h,k,-a]
  have hCoeff : ∃ j : Fin 3, (coeff j : L) ≠ 0 := by
    refine ⟨2, ?_⟩
    change ((-a : ℤ) : L) ≠ 0
    exact_mod_cast (neg_ne_zero.mpr ha)
  exact Leading.excludes_relation 251 hr hr' (oddColumns M q b) scale D hn hSmall
    (fun i j => (hFit i j).1) (fun i j => (hFit i j).2) hInd coeff hCoeff
    (columns_relation M hR b)

set_option maxHeartbeats 1400000 in
theorem projective_of_row_and_relation
    (hr : 0 < ‖(251 : L)‖) (hr' : ‖(251 : L)‖ ≤ 1 / 4)
    (b : Bool) (w : Fin 3 → ℤ) (hq : Quartic 9 (w 0) (w 1) (w 2) = 0)
    (hRow : RowAt (ZMod 251) (Marks.mainFrame 3) (main 3).g
      (Marks.label (main 3) (mark b)) w)
    {a h k : ℤ} (ha : a ≠ 0) (hR : SameRelation M (toRat w) a h k) :
    w 0 ≠ 0 ∧ toRat w = (w 0 : ℚ) • toRat (Marks.point 3 (mark b)) := by
  have hr₁ : ‖(251 : L)‖ < 1 := hr'.trans_lt (by norm_num)
  letI : IsLocalHom (q251 (K:=L)) := q251_local hr₁
  have h₂ : ‖(2 : L)‖ = 1 := by
    let V := integers L
    let F := IsLocalRing.ResidueField V
    letI : CharP F 251 := residue_char L Marks.prime251 hr₁
    have h2F : (2 : F) ≠ 0 := fun he =>
      (by decide : ¬ (251 : ℕ) ∣ 2) ((CharP.cast_eq_zero_iff F 251 2).mp he)
    have he : IsLocalRing.residue V (2 : V) ≠ 0 := by rw [map_ofNat]; exact h2F
    have hu := (norm_one_iff L (2 : V)).mpr he
    change ‖V.subtype (2 : V)‖ = 1 at hu
    rwa [map_ofNat] at hu
  obtain ⟨hw0, hd⟩ := row_disk M b w hr₁ hRow
  obtain ⟨ho0, hm⟩ := mark_match M b hr₁
  by_cases he : M.chart (toRat w) = M.chart (chosen b)
  · obtain ⟨hx, hp⟩ := projective_of_chart M b hw0 ho0 he
    change (w 0 : ℚ) ≠ 0 at hx
    refine ⟨by exact_mod_cast hx, ?_⟩
    have hcast : toRat (Marks.point 3 (mark b)) = chosen b :=
      (toRat_cast _).trans (chosen_cast b)
    rw [hcast]
    exact hp
  · obtain ⟨c, hc⟩ := chart_dy_unit10 b
    have hdy : ‖KleinJet.dy (M.chart (chosen b) 1) (M.chart (chosen b) 2)‖ = 1 :=
      M.dy_unit_of_inverse hm hc
    have hq' : Pull.fi 9 (toRat w) = 0 := hq
    have ht : vectorTangent (trialSource (normalized10 b)) (normalized10 b) =
        some (tangentDigits10 b) := chart_tangent10 b
    obtain ⟨d, hd0, hd', hfit⟩ := M.tangent_vector_of_disk hr hr' h₂ hq' (chosen_curve b)
      hw0 ho0 he (hd 1) (hd 2) hm (.inl hdy) ht
    exact (excludes_neighbor M hr hr' h₂ b hd0 hd' hfit ha hR).elim

theorem known_of_row_and_relation
    (hr : 0 < ‖(251 : L)‖) (hr' : ‖(251 : L)‖ ≤ 1 / 4)
    (b : Bool) (w : Fin 3 → ℤ) (hq : Quartic 9 (w 0) (w 1) (w 2) = 0)
    (hRow : RowAt (ZMod 251) (Marks.mainFrame 3) (main 3).g
      (Marks.label (main 3) (mark b)) w)
    {a h k : ℤ} (ha : a ≠ 0) (hR : SameRelation M (toRat w) a h k) :
    KnownPoint 9 (w 0) (w 1) (w 2) := by
  obtain ⟨h0, he⟩ := projective_of_row_and_relation M hr hr' b w hq hRow ha hR
  exact known_of_mark 3 (mark b) w (r := (w 0 : ℚ)) (by exact_mod_cast h0) he

end
end FctCubeSeven.GridFrames.C10Odd
