import Conjectures.Goldbach.FctCube7.C5HKAdapter
import Conjectures.Goldbach.FctCube7.C7Classify
import Conjectures.Goldbach.FctCube7.C8Classify
import Conjectures.Goldbach.FctCube7.C9Classify
import Conjectures.Goldbach.FctCube7.C10GridGlueDraft

/-!
Reference: Poonen, Schaefer and Stoll, Twists of X(7) and primitive
solutions to x² + y³ = z⁷, especially the descent, the local
calculations and the rational points on twists in sections 11 and 12.
The inherited formal reduction, exact certificates and draft modules
come from the contributor-supplied FctCube7 recovery archive.
-/

theorem Conjectures.Goldbach.FctCube7 : (by
  classical
  exact
    let cut := fun (j k : ℕ) =>
      ∀ x y z : ℕ, 1 < x → 1 < y → 1 < z → Nat.Coprime x y → Nat.Coprime x z → Nat.Coprime y z →
      (x^2+y^j=z^k ∨ x^2+z^k=y^j ∨ y^j+z^k=x^2) →
      max (x^2) (max (y^j) (z^k)) ≤ 902576261010649
    cut 3 7) := by
  exact FctCubeSeven.HK.of_checked_five
    FctCubeSeven.C7.onCurve FctCubeSeven.C8.onCurve
    FctCubeSeven.C9.onCurve FctCubeSeven.GridFrames.c10_onCurve

