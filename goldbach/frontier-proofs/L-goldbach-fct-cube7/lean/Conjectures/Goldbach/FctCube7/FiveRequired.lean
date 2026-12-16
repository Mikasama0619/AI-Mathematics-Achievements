import Conjectures.Goldbach.FctCube7.ReductionFinal

/-! Use the unreduced conditions at two and three, before turning
them into characters of numerator and denominator cuts. -/
namespace FctCubeSeven.HK
open Octic Octic.Pull

def ExcludeFive : Prop := ∀ x y z : ℤ, PrimitiveRep x y z →
    Quartic 4 x y z = 0 → (x : ZMod 2) = 1 → (y : ZMod 2) = (z : ZMod 2) →
    (x : ZMod 3) = 0 → (y : ZMod 3) ≠ 0 → (z : ZMod 3) = 0 → False

theorem of_local_five (h5 : ExcludeFive) (h7 : OnCurve 6) (h8 : OnCurve 7)
    (h9 : OnCurve 8) (h10 : OnCurve 9) : Goal := by
  apply of_listed
  intro a b c hs
  obtain ⟨i,hi,x,y,z,hp,hq,hj⟩ := signed_seven hs
  change IsListed (invj b c)
  rw [←hj]
  by_cases he : i = 4
  · subst i
    obtain ⟨⟨hx,hy⟩,hx',hy',hz'⟩ := C5.Local.subset hs hq hj (hp 2 (by decide)) (hp 3 (by decide))
    exact (h5 x y z hp hq hx hy hx' hy' hz').elim
  have h4 := on_curve_of_complete C4.complete
  have h6 := on_curve_of_complete C6.complete
  have HH : OnCurve i := by
    fin_cases i <;> first | exact h4 | exact h6 | exact h7 | exact h8 | exact h9 | exact h10 | exact (he rfl).elim | simp at hi
  exact HH x y z hp hq

end FctCubeSeven.HK
