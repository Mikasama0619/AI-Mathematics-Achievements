import Conjectures.Goldbach.FctCube7.Pack0034
import Conjectures.Goldbach.FctCube7.Pack0009
import Conjectures.Goldbach.FctCube7.FiveParity
import Conjectures.Goldbach.FctCube7.Pack0033

/-!
The literal expansion of the recovered HK.ExcludeFive interface, kept
separate so that unrelated global reductions are not verification dependencies.
Every local relation is evaluated on the same global signed-divisor tuple.
-/
namespace FctCubeSeven.C5.Realization

open Matrix FctCubeSeven.Octic FctCubeSeven.Octic.Flex KleinTensor Cyclic Cyclic.Special
open scoped Classical
noncomputable section

theorem excludeCore : ∀ x y z : ℤ, PrimitiveRep x y z →
    Quartic 4 x y z = 0 → (x : ZMod 2) = 1 → (y : ZMod 2) = (z : ZMod 2) →
    (x : ZMod 3) = 0 → (y : ZMod 3) ≠ 0 → (z : ZMod 3) = 0 → False := by
  intro X Y Z hprim hP hX hYZ hX3 hY3 hZ3
  have hKnown (q : V0) (h : q = regularOrigin ∨ q = regularA ∨ q = regularB ∨ q = regularC) :
      Two.F (q 0) (q 1) (q 2) = 0 ∧ q ≠ 0 := by
    exact C5.five_mark q h
  have hP₀ : regularP X Y Z ≠ 0 := by
    intro he
    have hx : (X:ℚ) = 0 := congrFun he 0
    have hx' : X = 0 := by exact_mod_cast hx
    rw [hx',Int.cast_zero] at hX
    exact zero_ne_one hX
  have hP' : Two.F ((regularP X Y Z) 0) ((regularP X Y Z) 1) ((regularP X Y Z) 2)=0 := by
    simpa [regularP,Two.original] using hP
  apply primitive_relation regularOrigin (regularP X Y Z) regularA regularB regularC
  · intro q hq
    rcases hq with ho | hp | ha | hb | hc
    · exact hKnown q (.inl ho)
    · rw [hp]; exact ⟨hP',hP₀⟩
    · exact hKnown q (.inr (.inl ha))
    · exact hKnown q (.inr (.inr (.inl hb)))
    · exact hKnown q (.inr (.inr (.inr hc)))
  · intro k _ _ _ ζ N hz hN _ hbase m x y z hn₂ hn₇ hrel
    letI : IsAlgClosed k := IsAlgClosure.isAlgClosed ℚ
    obtain ⟨a₂,b,b₂⟩ := C5.five_dyadic_characters hz hN hbase hP hX hYZ hrel
    have d₇ : (coeff 7 m x y z).vanishes 1 1 0 3 :=
      Third.vanishes_at_three hz hN hbase X Y Z
        ((ZMod.intCast_zmod_eq_zero_iff_dvd X 3).mp hX3)
        (mt (ZMod.intCast_zmod_eq_zero_iff_dvd Y 3).mpr hY3)
        ((ZMod.intCast_zmod_eq_zero_iff_dvd Z 3).mp hZ3) hP hrel
    obtain ⟨i13,h13⟩ := actual_relation13 hz hN hbase hprim hP hrel
    obtain ⟨i97,h97⟩ := actual_relation97 hz hN hbase hprim hP hrel
    exact finite_finish hn₂ hn₇ a₂ b b₂ d₇ i13 h13 i97 h97

end
end FctCubeSeven.C5.Realization
