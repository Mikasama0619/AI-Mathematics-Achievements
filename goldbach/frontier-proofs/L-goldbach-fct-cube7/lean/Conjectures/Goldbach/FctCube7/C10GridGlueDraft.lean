import Conjectures.Goldbach.FctCube7.C10DyadicFinishDraft
import Conjectures.Goldbach.FctCube7.C10OddExclusionDraft
import Conjectures.Goldbach.FctCube7.SmoothOddNorm

/-! C10 closes by keeping the very same primitive relation across
the dyadic rank computation, the two residue lanes, and the odd
infinitesimal exclusion at both possible marked rows. -/
namespace FctCubeSeven.GridFrames

open Matrix NumberField Octic Octic.Flex Cyclic Cyclic.Family Cyclic.Special KleinTensor
open Grid Grid.Sieve Smooth.OddFrame Smooth.NormResidue
open scoped Classical

noncomputable section

local instance : Fact (Nat.Prime 251) := ⟨Marks.prime251⟩

private theorem lift_prim_ne {k:Type} [Field k] [CharZero k] (w:Fin 3→ℤ)
    (hp:PrimitiveRep (w 0) (w 1) (w 2)) :
    (Pull.incl (toRat w):Pull.V k)≠0 := by
  intro he
  have h0 : (w 0:k)=0 := by simpa [toRat,vint,Pull.incl] using congrFun he 0
  have h1 : (w 1:k)=0 := by simpa [toRat,vint,Pull.incl] using congrFun he 1
  have h2 : (w 2:k)=0 := by simpa [toRat,vint,Pull.incl] using congrFun he 2
  have H := hp 2 (by decide)
  norm_cast at h0 h1 h2
  simpa only [h0,h1,h2,Int.cast_zero,ne_eq,not_true_eq_false,or_self] using H

private theorem valid10 {k:Type} [Field k] [CharZero k] {t:k} {N:Pull.M k}
    (hN:record10.Represents t N) (w:Fin 3→ℤ) (hp:PrimitiveRep (w 0) (w 1) (w 2))
    (hq:Quartic 9 (w 0) (w 1) (w 2)=0) :
    Clean (N *ᵥ Pull.incl (toRat w)) ∧ N *ᵥ Pull.incl (toRat w)≠0 := by
  have hq' : Pull.fi 9 (toRat w)=0 := by
    simpa [Pull.fi,toRat,vint,Matrix.head_cons,Matrix.tail_cons] using hq
  refine ⟨?_,fun hh=>lift_prim_ne (k:=k) w hp (Matrix.eq_zero_of_mulVec_eq_zero hN.unit hh)⟩
  change Pull.F (N *ᵥ Pull.incl (toRat w))=0
  have he := hN.compatible record10_registered (toRat w)
  rw [hq',Rat.cast_zero,one_mul] at he
  exact he.symm

private theorem projected_relation {k : Type} [NormedField k] [CharZero k]
    [IsUltrametricDist k] {ζ : k} {N : Pull.M k}
    (M : ActualFrame (integers k) ζ N 9 Smooth.C10Odd.frame10)
    {q B : Pull.V ℚ} {a h c : ℤ}
    (hR : GlobalRelation ζ N 3 q Smooth.C10Odd.origin10 Smooth.C10Odd.next10 B a h c) :
    Smooth.C10Odd.SameRelation M q a h c := by
  unfold GlobalRelation at hR
  rw [if_neg (by decide : (3 : Fin 4) ≠ 0)] at hR
  intro j
  let p := M.J (direction j).1 (direction j).2
  have he := congrFun (congrFun hR p.1) p.2
  simpa only [AtPoint, ActualFrame.proj, Pi.smul_apply, Pi.add_apply,
    Pi.sub_apply, Pi.neg_apply, p] using he

set_option maxHeartbeats 1600000 in
private theorem projective_of_global {k : Type} [Field k] [CharZero k] [IsAlgClosure ℚ k]
    {ζ u : k} {N : Pull.M k} (hz : IsPrimitiveRoot ζ 7) (hn : record10.Represents u N)
    (w : Pull.V ℤ) (hprim : PrimitiveRep (w 0) (w 1) (w 2))
    (hq : Quartic 9 (w 0) (w 1) (w 2) = 0) {a h c : ℤ}
    (h3 : ¬3 ∣ a ∨ ¬3 ∣ h ∨ ¬3 ∣ c) (h7 : ¬7 ∣ a ∨ ¬7 ∣ h ∨ ¬7 ∣ c)
    (hrel : GlobalRelation ζ N 3 (toRat w) (toRat (Marks.point 3 0))
      (toRat (Marks.point 3 1)) (toRat (Marks.point 3 2)) a h c) :
    ∃ b : Bool, w 0 ≠ 0 ∧ toRat w = (w 0 : ℚ) • toRat (Marks.point 3 (C10Odd.mark b)) := by
  letI : IsAlgClosed k := IsAlgClosure.isAlgClosed ℚ
  letI : NormedField k := Smooth.OddNorm.fieldAt251 k
  letI : IsUltrametricDist k := Smooth.OddNorm.ultra k
  have hp₀ : 0 < ‖(251 : k)‖ := by rw [Smooth.OddNorm.radius k]; norm_num
  have hp₁ : ‖(251 : k)‖ ≤ 1 / 4 := by rw [Smooth.OddNorm.radius k]; norm_num
  let V := integers k
  let F := IsLocalRing.ResidueField V
  letI : CharP F 251 := residue_char k Marks.prime251 (hp₁.trans_lt (by norm_num))
  let ρ : V →+* F := IsLocalRing.residue V
  obtain ⟨M⟩ := Smooth.C10Odd.actual_frame ρ hz hn
  obtain ⟨ha, r, hr, hv⟩ := two_lane_filter hz 3 hn w hprim hq h3 h7 hrel
  have hO : toRat (Marks.point 3 0) = Smooth.C10Odd.origin10 := by
    funext f
    fin_cases f <;> norm_num [toRat, vint, Marks.point, Smooth.C10Odd.origin10]
  have hA : toRat (Marks.point 3 1) = Smooth.C10Odd.next10 := by
    funext f
    fin_cases f <;> norm_num [toRat, vint, Marks.point, Smooth.C10Odd.next10]
  rw [hO, hA] at hrel
  have hLoc := projected_relation M hrel
  rcases hr with h₀ | h₁ | ⟨h₂, _⟩
  · rw [h₀] at hv
    exact ⟨false, C10Odd.projective_of_row_and_relation M hp₀ hp₁ false w hq hv ha hLoc⟩
  · rw [h₁] at hv
    exact ⟨true, C10Odd.projective_of_row_and_relation M hp₀ hp₁ true w hq hv ha hLoc⟩
  · exact ((by decide : (3 : Fin 4) ≠ 0) h₂).elim

set_option maxHeartbeats 2400000 in
theorem c10_projective (w:Fin 3→ℤ) (hprim:PrimitiveRep (w 0) (w 1) (w 2))
    (hq:Quartic 9 (w 0) (w 1) (w 2)=0) :
    ∃ b : Bool, w 0 ≠ 0 ∧ toRat w = (w 0 : ℚ) • toRat (Marks.point 3 (C10Odd.mark b)) := by
  apply Smooth.with_field 3
  intro K _ _ θ hθ P hp hd
  apply C5.Realization.with_dyadic
  intro k L _ _ _ _ _ _ _ _ ζ hz φ
  letI : IsAlgClosed k := IsAlgClosure.isAlgClosed ℚ
  letI : IsAlgClosed L := IsAlgClosure.isAlgClosed ℚ_[2]
  obtain ⟨m⟩ := c10_pair θ hθ P hp hd hz φ
  obtain ⟨hFin,hRank⟩ := C10Dyadic.c10_rank m hz hθ P hp hd
  let q := toRat w
  let o := toRat (Marks.point 3 0)
  let A := toRat (Marks.point 3 1)
  let B := toRat (Marks.point 3 2)
  have hQ := valid10 m.globalRep w hprim hq
  have hMarks (n:Fin 3) := valid10 m.globalRep (Marks.point 3 n)
    (Marks.mark_primitive 3 n) (Marks.mark_quartic 3 n)
  have hV (v:Pull.V ℚ) (hv:v=q ∨ v=o ∨ v=A ∨ v=B) :
      Clean (m.N *ᵥ Pull.incl v) ∧ m.N *ᵥ Pull.incl v≠0 := by
    rcases hv with rfl|rfl|rfl|rfl
    · exact hQ
    · exact hMarks 0
    · exact hMarks 1
    · exact hMarks 2
  obtain ⟨a,h,j,h3,h7,hrel⟩ := primitive_global_relation hz m.globalRep.unit record10.anchor
    (m.globalRep.above record10_registered) m.s m.lab (m.global_action hz)
    3 θ hθ P hp hFin hRank q o A B hV
  exact projective_of_global hz m.globalRep w hprim hq h3 h7 hrel

theorem c10_known (w:Fin 3→ℤ) (hprim:PrimitiveRep (w 0) (w 1) (w 2))
    (hq:Quartic 9 (w 0) (w 1) (w 2)=0) :
    KnownPoint 9 (w 0) (w 1) (w 2) := by
  obtain ⟨b, hx, he⟩ := c10_projective w hprim hq
  exact known_of_mark 3 (C10Odd.mark b) w (r := (w 0 : ℚ)) (by exact_mod_cast hx) he

theorem c10_onCurve : ∀ a b c : ℤ, PrimitiveRep a b c → Quartic 9 a b c = 0 →
    IsListed (TwistJ 9 a b c) := by
  intro a b c hp hq
  exact listed_of_known (c10_known (![a,b,c] : Fin 3 → ℤ) hp hq)

end
end FctCubeSeven.GridFrames
