import Mathlib.Tactic.NormNum.Prime
import Conjectures.Goldbach.FctCube7.C8OddAnchors
import Conjectures.Goldbach.FctCube7.Pack0038
import Conjectures.Goldbach.FctCube7.Pack0015
import Conjectures.Goldbach.FctCube7.Pack0036

section

/-!
The two actual C8 protected disks. A single specialized integral
relation, with nonzero unknown-point coefficient, makes either disk
contain only its listed mark. The rank and two-prime sieve before
this step are not replaced by any finite point enumeration.
-/
open scoped BigOperators Classical
noncomputable section
namespace FctCubeSeven.Smooth.C8Actual

open Matrix Octic Grid GridFrames Grid251 OddFrame NormResidue C5.Formal
local instance : Fact (Nat.Prime 251) := ⟨by norm_num⟩

def row8 (b : Bool) : ℕ := if b then 215 else 170

theorem mark_row8 (b : Bool) : RowAt (ZMod 251) frame8 g251 (row8 b) (markZ b) := by
  refine ⟨if b then 21 else 165, ?_, ?_⟩
  · cases b <;> decide +kernel
  · funext i
    cases b <;> fin_cases i <;> decide +kernel

private theorem seed_coords (w : Pull.V ℤ) :
    coordinates (ZMod 251) frame8 (w 0) (w 1) (w 2) =
      castVec (ZMod 251) (frame8 *ᵥ w) := by
  let f := Int.castRingHom (ZMod 251)
  have hw : f ∘ w = vint (ZMod 251) (w 0) (w 1) (w 2) := by
    funext j
    fin_cases j <;> rfl
  funext j
  change ((frame8.map f) *ᵥ vint (ZMod 251) (w 0) (w 1) (w 2)) j =
    f ((frame8 *ᵥ w) j)
  rw [RingHom.map_mulVec, hw]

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
  have h1 := M.first_unit hr w (hw0.symm ▸ ha)
  refine ⟨norm_pos_iff.mp (by rw [h1]; exact zero_lt_one), ?_⟩
  intro j
  change ‖M.chart (castVec ℚ w) j - M.chart (castVec ℚ (markZ b)) j‖ ≤ _
  apply M.chart_close_of_cross hr w (markZ b) (hw0.symm ▸ ha) (ho0.symm ▸ hc)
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
  letI : IsLocalHom (q251 (K := K)) := q251_local hr₁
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
end

section

/-!
Use the two-prime sieve and the chosen actual 251-adic chart with
one fixed global integer relation. No replacement tuple is selected
in the local fields.
-/
open scoped Classical
noncomputable section

namespace FctCubeSeven.Smooth.C8Actual
open Matrix Octic GridFrames Grid Grid.Sieve OddFrame NormResidue

variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K] [IsAlgClosed K]
    {ζ t : K} {N : Pull.M K}

omit [IsAlgClosed K] in
theorem same_of_global (M : ActualFrame (integers K) ζ N 7 frame8)
    {q : Pull.V ℚ} {a h k : ℤ}
    (hR : GlobalRelation ζ N 1 q (mark false) (mark true) (mark false) a h k) :
    SameRelation M q a h k := by
  unfold GlobalRelation at hR
  rw [if_neg (by decide : (1 : Fin 4) ≠ 0)] at hR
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
  letI : CharP F 251 :=
    residue_char K (by norm_num : Nat.Prime 251) (by simpa only [Nat.cast_ofNat] using hr₁)
  let ρ : V →+* F := IsLocalRing.residue V
  have h2F : (2 : F) ≠ 0 := fun he =>
    (by decide : ¬ (251 : ℕ) ∣ 2) ((CharP.cast_eq_zero_iff F 251 2).mp he)
  have h2 : ‖(2 : K)‖ = 1 := by
    have he : ρ (2 : V) ≠ 0 := by rwa [map_ofNat]
    have hu := (norm_one_iff K (2 : V)).mpr he
    change ‖V.subtype (2 : V)‖ = 1 at hu
    rw [map_ofNat] at hu
    exact hu
  obtain ⟨M⟩ := actual_frame ρ hζ hN
  have hRat : toRat w = castVec ℚ w := by
    funext j
    fin_cases j <;> rfl
  have hR' : GlobalRelation ζ N 1 (toRat w) (toRat (Marks.point 1 0))
      (toRat (Marks.point 1 1)) (toRat (Marks.point 1 2)) a h k := by
    rw [hRat]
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
end
