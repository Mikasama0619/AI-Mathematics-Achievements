import Conjectures.Goldbach.FctCube7.FiveRequired
import Conjectures.Goldbach.FctCube7.PackedC5ExcludeCore
import Conjectures.Goldbach.FctCube7.PackedC7Terminal
import Conjectures.Goldbach.FctCube7.PackedC8GridGlue
import Conjectures.Goldbach.FctCube7.PackedC9GridGlue
import Conjectures.Goldbach.FctCube7.PackedC10GridGlueDraft

/- Poonen, Schaefer and Stoll, Twists of X(7) and primitive solutions to x² + y³ = z⁷, arXiv:math/0508174. -/
theorem Conjectures.Goldbach.FctCube7 : (by
  classical
  exact
    let cut := fun (j k : ℕ) =>
      ∀ x y z : ℕ, 1 < x → 1 < y → 1 < z → Nat.Coprime x y → Nat.Coprime x z → Nat.Coprime y z →
      (x^2+y^j=z^k ∨ x^2+z^k=y^j ∨ y^j+z^k=x^2) →
      max (x^2) (max (y^j) (z^k)) ≤ 902576261010649
    cut 3 7) := by
  exact FctCubeSeven.HK.of_local_five FctCubeSeven.C5.Realization.excludeCore
    FctCubeSeven.GridFrames.c7_onCurve FctCubeSeven.GridFrames.c8_onCurve
    FctCubeSeven.GridFrames.c9_onCurve FctCubeSeven.GridFrames.c10_onCurve
