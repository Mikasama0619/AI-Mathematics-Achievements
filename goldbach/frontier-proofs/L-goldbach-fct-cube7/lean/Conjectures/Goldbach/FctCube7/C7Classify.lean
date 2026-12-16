import Conjectures.Goldbach.FctCube7.Pack0045
import Conjectures.Goldbach.FctCube7.Pack0048

/-! Join the actual dyadic index estimate to the three marked rays
on the seventh curve. The relation is constructed on a single paired model.
Reference: Poonen, Schaefer and Stoll, sections 11 and 12. -/
open scoped Classical
noncomputable section
namespace FctCubeSeven.C7

open Matrix NumberField Octic GridFrames KleinTensor Cyclic.Family
open Smooth.OddFrame Smooth.C7Actual

private theorem primitive_ne (w : Pull.V ℤ) (hw : PrimitiveRep (w 0) (w 1) (w 2)) :
    castVec ℚ w ≠ 0 := by
  intro h
  have he (j : Fin 3) : w j = 0 := by
    have hv : (w j : ℚ) = 0 := congrFun h j
    exact_mod_cast hv
  have h₂ := hw 2 (by decide)
  simp only [he, Int.cast_zero, ne_eq, not_true_eq_false, or_self] at h₂

private theorem mark_ne (s : Fin 3) : mark s ≠ 0 := by
  intro h
  obtain ⟨j,hj⟩ := unit_mark s
  rw [h] at hj
  exact zero_ne_one hj

private theorem curve_ray {k : Type} [Field k] [CharZero k] {u : k} {N : Pull.M k}
    (hN : record7.Represents u N) (v : Pull.V ℚ) (hf : Pull.fi 6 v = 0) (hn : v ≠ 0) :
    Clean (N *ᵥ Pull.incl v) ∧ N *ᵥ Pull.incl v ≠ 0 := by
  constructor
  · have he := hN.compatible record7_registered v
    rw [hf, Rat.cast_zero, one_mul] at he
    exact he.symm
  · intro h
    have hh : (Pull.incl v : Pull.V k) = 0 :=
      Matrix.eq_zero_of_mulVec_eq_zero hN.unit h
    apply hn
    funext i
    have hi : (v i : k) = 0 := congrFun hh i
    exact_mod_cast hi

set_option maxHeartbeats 2400000 in
private theorem classify_fixed {K k L : Type}
    [Field K] [NumberField K] [Field k] [CharZero k] [IsAlgClosure ℚ k]
    [NormedField L] [CharZero L] [NormedAlgebra ℚ_[2] L]
    [IsAlgClosure ℚ_[2] L] [IsUltrametricDist L]
    (θ : 𝓞 K) (hθ : θ^8 = C5.Octic.Row.value θ (Smooth.original 0))
    (P : PowerBasis ℚ K) (hp : P.gen = (θ:K)) (hd : P.dim = 8)
    (ζ : k) (hz : IsPrimitiveRoot ζ 7) (φ : k →ₐ[ℚ] L)
    (w : Pull.V ℤ) (hw : PrimitiveRep (w 0) (w 1) (w 2))
    (hf : Quartic 6 (w 0) (w 1) (w 2) = 0) :
    KnownPoint 6 (w 0) (w 1) (w 2) := by
  letI : IsAlgClosed k := IsAlgClosure.isAlgClosed ℚ
  letI : IsAlgClosed L := IsAlgClosure.isAlgClosed ℚ_[2]
  obtain ⟨m⟩ := c7_pair θ hθ P hp hd hz φ
  obtain ⟨hfin, h₂⟩ := Dyadic.rank_four m hz hθ P hp hd
  let q := castVec ℚ w
  have hq : Pull.fi 6 q = 0 := hf
  have hs : ∀ v : Pull.V ℚ,
      v = q ∨ v = mark 0 ∨ v = mark 1 ∨ v = mark 2 →
      Clean (m.N *ᵥ Pull.incl v) ∧ m.N *ᵥ Pull.incl v ≠ 0 := by
    intro v hv
    have hm (s : Fin 3) := curve_ray m.globalRep (mark s) (mark_quartic s) (mark_ne s)
    rcases hv with rfl | rfl | rfl | rfl
    · exact curve_ray m.globalRep _ hq (primitive_ne w hw)
    · exact hm 0
    · exact hm 1
    · exact hm 2
  obtain ⟨a,h,c,h3,h7,hR⟩ := primitive_global_relation hz m.globalRep.unit
    record7.anchor (m.globalRep.above record7_registered) m.s m.lab (m.global_action hz)
    0 θ hθ P hp hfin h₂ q (mark 0) (mark 1) (mark 2) hs
  exact known_from_algebraic_relation hz m.globalRep w hw hf h3 h7 hR

theorem classify (w : Pull.V ℤ) (hw : PrimitiveRep (w 0) (w 1) (w 2))
    (hf : Quartic 6 (w 0) (w 1) (w 2) = 0) :
    KnownPoint 6 (w 0) (w 1) (w 2) := by
  apply Smooth.with_field 0
  intro K _ _ θ hθ P hp hd
  apply C5.Realization.with_dyadic
  intro k L _ _ _ _ _ _ _ _ ζ hz φ
  exact classify_fixed θ hθ P hp hd ζ hz φ w hw hf

theorem onCurve : ∀ a b c : ℤ, PrimitiveRep a b c → Quartic 6 a b c = 0 →
    IsListed (TwistJ 6 a b c) := by
  intro a b c hp hf
  exact listed_of_known (classify ![a,b,c] hp hf)

end FctCubeSeven.C7

