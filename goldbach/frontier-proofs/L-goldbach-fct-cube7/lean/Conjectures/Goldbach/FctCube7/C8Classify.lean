import Conjectures.Goldbach.FctCube7.Pack0048
import Conjectures.Goldbach.FctCube7.Pack0043

/-! The C8 arithmetic and exact odd geometry on the same model. -/
noncomputable section
namespace FctCubeSeven.C8

open scoped Classical

set_option maxHeartbeats 1500000 in
theorem classify : ∀ x y z : ℤ, PrimitiveRep x y z → Quartic 7 x y z = 0 →
    KnownPoint 7 x y z := by
  apply Smooth.with_field 1
  intro K _ _ θ hθ P hp hd
  apply C5.Realization.with_dyadic
  intro k L _ _ _ _ _ _ _ _ ζ hz φ
  letI : IsAlgClosed k := IsAlgClosure.isAlgClosed ℚ
  letI : IsAlgClosed L := IsAlgClosure.isAlgClosed ℚ_[2]
  obtain ⟨m⟩ := GridFrames.c8_pair θ hθ P hp hd hz φ
  obtain ⟨hfin,hcap⟩ := Dyadic.rank_four m hz hθ P hp hd
  exact Smooth.C8Actual.known_point_of_rank_bound m hz hθ P hp hfin hcap

theorem onCurve : ∀ x y z : ℤ, PrimitiveRep x y z → Quartic 7 x y z = 0 →
    IsListed (TwistJ 7 x y z) := by
  intro x y z hp hq
  exact listed_of_known (classify x y z hp hq)

end FctCubeSeven.C8
