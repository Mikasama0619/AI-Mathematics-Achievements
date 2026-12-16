import Conjectures.Goldbach.FctCube7.Pack0039
import Conjectures.Goldbach.FctCube7.SmoothOddNorm
import Conjectures.Goldbach.FctCube7.Pack0044
import Conjectures.Goldbach.FctCube7.Pack0030
import Conjectures.Goldbach.FctCube7.Pack0040

section

/-! Equip the global algebraic closure itself with the 251-adic norm.
The points and coefficients of the relation are not reselected. -/
noncomputable section
namespace FctCubeSeven.Smooth.C7Actual

open Smooth.OddFrame Octic GridFrames

set_option maxHeartbeats 1200000 in
theorem known_from_algebraic_relation {K : Type} [Field K] [CharZero K] [IsAlgClosure ℚ K]
    {ζ t₀ : K} {N : Pull.M K} (hζ : IsPrimitiveRoot ζ 7) (hN : KleinTensor.record7.Represents t₀ N)
    (w : Pull.V ℤ) (hprim : PrimitiveRep (w 0) (w 1) (w 2))
    (hq : Quartic 6 (w 0) (w 1) (w 2) = 0)
    {a h k : ℤ} (h3 : ¬3 ∣ a ∨ ¬3 ∣ h ∨ ¬3 ∣ k) (h7 : ¬7 ∣ a ∨ ¬7 ∣ h ∨ ¬7 ∣ k)
    (hR : GlobalRelation ζ N 0 (castVec ℚ w) (mark 0) (mark 1) (mark 2) a h k) :
    KnownPoint 6 (w 0) (w 1) (w 2) := by
  letI : IsAlgClosed K := IsAlgClosure.isAlgClosed ℚ
  letI : NormedField K := Smooth.OddNorm.fieldAt251 K
  letI : IsUltrametricDist K := Smooth.OddNorm.ultra K
  have hsmall : ‖(251 : K)‖ ≤ 1 / 4 := by
    rw [Smooth.OddNorm.radius K]
    norm_num
  exact known_of_global hζ hN hsmall w hprim hq h3 h7 hR

end FctCubeSeven.Smooth.C7Actual

end
end

section

/-! Apply the odd disk comparison without changing the global field
or choosing a new tuple of coefficients. -/
noncomputable section
namespace FctCubeSeven.Smooth.C8Actual

open Octic Grid GridFrames OddFrame

variable {K : Type} [Field K] [CharZero K] [IsAlgClosure ℚ K]
    {ζ t : K} {N : Pull.M K}

set_option maxHeartbeats 1200000 in
theorem known_of_global_on_same_field (hζ : IsPrimitiveRoot ζ 7)
    (hN : KleinTensor.record8.Represents t N) (w : Pull.V ℤ)
    (hprim : PrimitiveRep (w 0) (w 1) (w 2)) (hq : Quartic 7 (w 0) (w 1) (w 2) = 0)
    {a h k : ℤ} (h3 : ¬ 3 ∣ a ∨ ¬ 3 ∣ h ∨ ¬ 3 ∣ k)
    (h7 : ¬ 7 ∣ a ∨ ¬ 7 ∣ h ∨ ¬ 7 ∣ k)
    (hR : GlobalRelation ζ N 1 (castVec ℚ w) (mark false) (mark true) (mark false) a h k) :
    KnownPoint 7 (w 0) (w 1) (w 2) := by
  letI : IsAlgClosed K := IsAlgClosure.isAlgClosed ℚ
  letI : NormedField K := OddNorm.fieldAt251 K
  letI : IsUltrametricDist K := OddNorm.ultra K
  have hsmall : ‖(251 : K)‖ ≤ 1 / 4 := by
    rw [OddNorm.radius K]
    norm_num
  exact known_of_global hζ hN hsmall w hprim hq h3 h7 hR

end FctCubeSeven.Smooth.C8Actual

end
end

section

/-! The valence bound supplies one primitive relation across all
places. The odd endpoint uses it on the same registered model. -/
noncomputable section
namespace FctCubeSeven.Smooth.C8Actual

open Matrix NumberField Octic Octic.Flex Cyclic Cyclic.Family Cyclic.Special KleinTensor
open GridFrames OddFrame C5.Octic.Row
open scoped Classical

variable {K k L : Type} [Field K] [NumberField K] [Field k] [CharZero k]
    [IsAlgClosure ℚ k] [IsAlgClosed k] [Field L] [CharZero L] [Algebra ℚ_[2] L] [IsAlgClosed L]
    {θ : 𝓞 K} {ζ : k} {φ : k →ₐ[ℚ] L}

private theorem clean_nonzero_of_model {t : k} {N : Pull.M k}
    (hn : record8.Represents t N) (q : Pull.V ℚ) (hq : Pull.fi 7 q = 0) (hne : q ≠ 0) :
    Clean (N *ᵥ Pull.incl q) ∧ N *ᵥ Pull.incl q ≠ 0 := by
  constructor
  · have h := hn.compatible record8_registered q
    rw [hq, Rat.cast_zero, one_mul] at h
    exact h.symm
  · intro h
    apply hne
    have hI : (Pull.incl q : Pull.V k) = 0 := Matrix.eq_zero_of_mulVec_eq_zero hn.unit h
    funext j
    have hj : (q j : k) = 0 := congrFun hI j
    exact_mod_cast hj

private theorem primitive_nonzero {x y z : ℤ} (hp : PrimitiveRep x y z) :
    (castVec ℚ (![x,y,z] : Pull.V ℤ) : Pull.V ℚ) ≠ 0 := by
  intro h
  have hx : (x : ℚ) = 0 := congrFun h 0
  have hy : (y : ℚ) = 0 := congrFun h 1
  have hz : (z : ℚ) = 0 := congrFun h 2
  have hx' : x = 0 := by exact_mod_cast hx
  have hy' : y = 0 := by exact_mod_cast hy
  have hz' : z = 0 := by exact_mod_cast hz
  subst x
  subst y
  subst z
  simpa using hp 2 (by decide)

set_option maxHeartbeats 2500000 in
theorem known_point_of_rank_bound (m : C8Pair θ ζ φ) (hz : IsPrimitiveRoot ζ 7)
    (hθ : θ ^ 8 = C5.Octic.Row.value θ (Smooth.original 1)) (P : PowerBasis ℚ K) (hp : P.gen = (θ : K))
    (hfin : Finite ((fixedPeriods m.s) ⧸ (nsmulAddMonoidHom (α := fixedPeriods m.s) 2).range))
    (h₂ : Nat.card (ModN (fixedPeriods m.s) 2) ≤ 4) :
    ∀ x y z : ℤ, PrimitiveRep x y z → Quartic 7 x y z = 0 →
      KnownPoint 7 x y z := by
  intro x y z hprim hq
  let w : Pull.V ℤ := ![x,y,z]
  let q := castVec ℚ w
  have hq' : Pull.fi 7 q = 0 := hq
  have hGood (p : Pull.V ℚ) : p = q ∨ p = mark false ∨ p = mark true ∨ p = mark false →
      Clean (m.N *ᵥ Pull.incl p) ∧ m.N *ᵥ Pull.incl p ≠ 0 := by
    rintro (rfl | rfl | rfl | rfl)
    · exact clean_nonzero_of_model m.globalRep q hq' (primitive_nonzero hprim)
    · exact clean_nonzero_of_model m.globalRep _ (mark_quartic false) (mark_ne false)
    · exact clean_nonzero_of_model m.globalRep _ (mark_quartic true) (mark_ne true)
    · exact clean_nonzero_of_model m.globalRep _ (mark_quartic false) (mark_ne false)
  obtain ⟨a,b,c,h3,h7,hRel⟩ := primitive_global_relation hz m.globalRep.unit
    record8.anchor (m.globalRep.above record8_registered) m.s m.lab (m.global_action hz)
    1 θ hθ P hp hfin h₂ q (mark false) (mark true) (mark false) hGood
  exact known_of_global_on_same_field hz m.globalRep w hprim hq h3 h7 hRel

end FctCubeSeven.Smooth.C8Actual

end
end

section

/-! Equip the global algebraic closure itself with the 251-adic norm.
The points and coefficients of the relation are not reselected. -/
noncomputable section
namespace FctCubeSeven.C9.Odd

open Smooth.OddFrame Octic GridFrames

set_option maxHeartbeats 1200000 in
theorem known_from_algebraic_relation {K : Type} [Field K] [CharZero K] [IsAlgClosure ℚ K]
    {ζ t₀ : K} {N : Pull.M K} (hζ : IsPrimitiveRoot ζ 7) (hN : KleinTensor.record9.Represents t₀ N)
    (w : Pull.V ℤ) (hprim : PrimitiveRep (w 0) (w 1) (w 2))
    (hq : Quartic 8 (w 0) (w 1) (w 2) = 0)
    {a h k : ℤ} (h3 : ¬3 ∣ a ∨ ¬3 ∣ h ∨ ¬3 ∣ k) (h7 : ¬7 ∣ a ∨ ¬7 ∣ h ∨ ¬7 ∣ k)
    (hR : SharedRelation (ζ:=ζ) (N:=N) (castVec ℚ w) a h k) :
    KnownPoint 8 (w 0) (w 1) (w 2) := by
  letI : IsAlgClosed K := IsAlgClosure.isAlgClosed ℚ
  letI : NormedField K := Smooth.OddNorm.fieldAt251 K
  letI : IsUltrametricDist K := Smooth.OddNorm.ultra K
  have hsmall : ‖(251 : K)‖ ≤ 1 / 4 := by
    rw [Smooth.OddNorm.radius K]
    norm_num
  exact known_of_global hζ hN hsmall w hprim hq h3 h7 hR

end FctCubeSeven.C9.Odd

end
end
