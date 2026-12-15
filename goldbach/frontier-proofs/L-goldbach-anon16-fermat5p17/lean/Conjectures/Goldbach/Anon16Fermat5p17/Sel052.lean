import Conjectures.Goldbach.Anon16Fermat5p17.Sel041
import Mathlib.RingTheory.Localization.Submodule

/- Source: adapted from Conjectures.Goldbach.Anon16Fermat5p13.A052 and Stoll section 8. -/

/- Adapted from Anon16Fermat5p11.Part052 by bangbangcow. -/
namespace F517Half.LocalTwo
open Polynomial GoodTwo
noncomputable section

def translate {D E : Type*} [CommRing D] [CommRing E] (φ : D →+* E)
    {A B : D} {F G : E} (c : E)
    (ha : φ A = F+G*c-c^2) (hb : φ B = G-2*c) :
    QuadraticAlgebra D A B →+* QuadraticAlgebra E F G where
  toFun z := ⟨φ z.re-c*φ z.im,φ z.im⟩
  map_zero' := by apply QuadraticAlgebra.ext <;> simp
  map_one' := by
    apply QuadraticAlgebra.ext
    · change φ 1-c*φ 0 = 1
      rw [map_one,map_zero,mul_zero,sub_zero]
    · exact map_zero _
  map_add' x y := by apply QuadraticAlgebra.ext <;> simp; ring
  map_mul' x y := by apply QuadraticAlgebra.ext <;> simp [ha,hb] <;> ring

abbrev Fiber := GoodTwo.Curve (X^17+1)
end
end F517Half.LocalTwo
