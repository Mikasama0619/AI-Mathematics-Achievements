import Conjectures.Goldbach.Anon16Fermat5p17.Sel118
import Conjectures.Goldbach.Anon16Fermat5p17.Sel070
import Conjectures.Goldbach.Anon16Fermat5p17.Transfer

/- Source: Stoll, Chabauty without the Mordell-Weil group, section 8.
   The global ideal bound here is supplied by the verified Zimmert argument. -/
namespace F517Half.COverlap
open Polynomial NumberField
local instance : Fact (Irreducible c17f) := ⟨F517C17.irreducible_twisted⟩

theorem c17 : Fermat517.Cprime17Affine := by
  have ht : θ^17 = -(5^17/4) := F517Good.twist_equality (F:=c17f) rfl
  have hc : classNumber T = 1 := Fermat517.NormCert.class_one_of_twist cd ht
  intro x y hy
  exact c17_of_class_one hc hy

end F517Half.COverlap
