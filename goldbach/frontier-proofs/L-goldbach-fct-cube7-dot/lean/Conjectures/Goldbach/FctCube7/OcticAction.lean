import Conjectures.Goldbach.FctCube7.OcticDistinct
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.FinCases

/-!
Covariant actions on all triples. The projective line labels
are the flex triangles of Poonen, Schaefer and Stoll, section 7.
The diagonal and cycle give translations and square dilations.
-/

namespace FctCubeSeven.Octic.Flex

open Matrix

abbrev Idx := Option (ZMod 7)

variable {k : Type} [Field k]

def atLabel (ζ : k) (v : Fin 3 → k) : Idx → k
  | none => triangleValue (v 0) (v 1) (v 2)
  | some i => companionValue (ζ^i.val) (v 0) (v 1) (v 2)

structure CompanionCompatible (ζ : k) (M : Matrix (Fin 3) (Fin 3) k) (σ : Idx → Idx) : Prop where
  unit : IsUnit M
  quartic : ∀ v : Fin 3 → k, klein ((M *ᵥ v) 0) ((M *ᵥ v) 1) ((M *ᵥ v) 2) = klein (v 0) (v 1) (v 2)
  six : ∀ v : Fin 3 → k, phi6 ((M *ᵥ v) 0) ((M *ᵥ v) 1) ((M *ᵥ v) 2) = phi6 (v 0) (v 1) (v 2)
  fourteen : ∀ v : Fin 3 → k, phi14 ((M *ᵥ v) 0) ((M *ᵥ v) 1) ((M *ᵥ v) 2) = phi14 (v 0) (v 1) (v 2)
  perm : ∀ v i, atLabel ζ (M *ᵥ v) i = atLabel ζ v (σ i)

theorem CompanionCompatible.comp {ζ : k} {M N : Matrix (Fin 3) (Fin 3) k} {σ τ : Idx → Idx}
    (h : CompanionCompatible ζ M σ) (g : CompanionCompatible ζ N τ) :
    CompanionCompatible ζ (N * M) (σ ∘ τ) := by
  refine ⟨g.unit.mul h.unit,?_,?_,?_,?_⟩
  · intro v
    rw [← mulVec_mulVec,g.quartic,h.quartic]
  · intro v
    rw [← mulVec_mulVec,g.six,h.six]
  · intro v
    rw [← mulVec_mulVec,g.fourteen,h.fourteen]
  · intro v i
    rw [← mulVec_mulVec,g.perm,h.perm]
    rfl

theorem compatible_id (ζ : k) : CompanionCompatible ζ 1 id := by
  exact ⟨isUnit_one,fun _ => by simp,fun _ => by simp,fun _ => by simp,fun _ _ => by simp⟩

theorem pow_seven (ζ : k) (hζ : ζ^7 = 1) (i : ℕ) : (ζ^i)^7 = 1 := by
  rw [←pow_mul,Nat.mul_comm,pow_mul,hζ,one_pow]

theorem pow_residue (ζ : k) (hζ : IsPrimitiveRoot ζ 7) (n : ℕ) :
    ζ^(n % 7) = ζ^n := by
  rw [hζ.eq_orderOf,pow_mod_orderOf]

def shift (a : ZMod 7) : Idx → Idx := Option.map (· + a)
def twice : Idx → Idx := Option.map (· * 2)

def diagonalM (l : k) : Matrix (Fin 3) (Fin 3) k := !![l,0,0; 0,l^4,0; 0,0,l^2]

theorem diagonal_vec (l : k) (v : Fin 3 → k) :
    diagonalM l *ᵥ v = ![l*v 0,l^4*v 1,l^2*v 2] := by
  ext i
  fin_cases i <;> simp [diagonalM,mulVec,dotProduct,Fin.sum_univ_succ]

theorem triangle_diagonal (l x y z : k) (hl : l^7 = 1) :
    triangleValue (l*x) (l^4*y) (l^2*z) = triangleValue x y z := by
  have h : (l*x)*(l^4*y)*(l^2*z) = x*y*z := by linear_combination (x*y*z)*hl
  unfold triangleValue
  rw [h,(diagonal l hl x y z).2.1]

theorem compatible_shift (ζ : k) (hζ : IsPrimitiveRoot ζ 7) (a : ZMod 7) :
    CompanionCompatible ζ (diagonalM (ζ^a.val)) (shift a) := by
  have hl := pow_seven ζ hζ.pow_eq_one a.val
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply (isUnit_iff_isUnit_det _).mpr
    have h : (diagonalM (ζ^a.val)).det = 1 := by
      rw [det_fin_three]
      simp [diagonalM]
      linear_combination hl
    rw [h]
    exact isUnit_one
  · intro v
    rw [diagonal_vec]
    exact (diagonal _ hl _ _ _).1
  · intro v
    rw [diagonal_vec]
    exact (diagonal _ hl _ _ _).2.1
  · intro v
    rw [diagonal_vec]
    exact (diagonal _ hl _ _ _).2.2
  · intro v i
    rw [diagonal_vec]
    cases i with
    | none => exact triangle_diagonal _ _ _ _ hl
    | some b =>
      change companionValue (ζ^b.val) (ζ^a.val*v 0) ((ζ^a.val)^4*v 1) ((ζ^a.val)^2*v 2) =
        companionValue (ζ^(b+a).val) (v 0) (v 1) (v 2)
      rw [value_mul _ _ _ _ _ hl,ZMod.val_add,pow_residue ζ hζ,pow_add]

def cycleM (k : Type) [Field k] : Matrix (Fin 3) (Fin 3) k := !![0,1,0; 0,0,1; 1,0,0]

theorem cycle_vec (v : Fin 3 → k) :
    cycleM k *ᵥ v = ![v 1,v 2,v 0] := by
  ext i
  fin_cases i <;> simp [cycleM,mulVec,dotProduct,Fin.sum_univ_succ]

theorem compatible_twice (ζ : k) (hζ : IsPrimitiveRoot ζ 7) :
    CompanionCompatible ζ (cycleM k) twice := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply (isUnit_iff_isUnit_det _).mpr
    simp [det_fin_three,cycleM]
  · intro v
    rw [cycle_vec]
    simp [klein]
    ring
  · intro v
    rw [cycle_vec]
    simp [phi6]
    ring
  · intro v
    rw [cycle_vec]
    simp [phi14]
    ring
  · intro v i
    rw [cycle_vec]
    cases i with
    | none =>
      change triangleValue (v 1) (v 2) (v 0) = triangleValue (v 0) (v 1) (v 2)
      unfold triangleValue phi6
      congr 1 <;> ring
    | some a =>
      change companionValue (ζ^a.val) (v 1) (v 2) (v 0) = companionValue (ζ^(a*2).val) _ _ _
      rw [value_cycle _ _ _ _ (pow_seven ζ hζ.pow_eq_one _),ZMod.val_mul,
        pow_residue ζ hζ,show (2:ZMod 7).val=2 by decide,pow_mul]

end FctCubeSeven.Octic.Flex
