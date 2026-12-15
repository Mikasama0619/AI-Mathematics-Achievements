import Mathlib.Tactic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Data.Nat.Prime.Int

/- Adapted from Goldbach Anon16Fermat5p13 BField at f3ac09af5d4b. -/
noncomputable section
namespace F517Real
open Polynomial NumberField Module
open scoped NumberField

def fZ : ℤ[X] := X^8-17*X^7+119*X^6-442*X^5+935*X^4-1122*X^3+714*X^2-204*X+17
def f : ℚ[X] := fZ.map (Int.castRingHom ℚ)
theorem fZ_mon : fZ.Monic := by unfold fZ; monicity!
theorem fZ_deg : fZ.natDegree = 8 := by unfold fZ; compute_degree!
theorem f_mon : f.Monic := fZ_mon.map _
theorem f_deg : f.natDegree = 8 := (fZ_mon.natDegree_map _).trans fZ_deg
theorem f_rat : f = X^8-17*X^7+119*X^6-442*X^5+935*X^4-1122*X^3+714*X^2-204*X+17 := by
  unfold f fZ
  simp

theorem p17 : Prime (17:ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 17)

set_option maxHeartbeats 1200000 in
theorem f_irred : Irreducible f := by
  unfold f
  rw [← IsPrimitive.Int.irreducible_iff_irreducible_map_cast fZ_mon.isPrimitive]
  apply irreducible_of_eisenstein_criterion (Ideal.isPrime_span_singleton_of_prime p17)
  · rw [fZ_mon.leadingCoeff,Ideal.mem_span_singleton]
    decide
  · intro n hn
    have hl := coe_lt_degree.mp hn
    rw [fZ_deg] at hl
    rw [Ideal.mem_span_singleton]
    interval_cases n <;> norm_num [fZ, coeff_add,coeff_sub,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_X]
  · rw [← natDegree_pos_iff_degree_pos,fZ_deg]
    decide
  · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    norm_num [fZ]
  · exact fZ_mon.isPrimitive

instance hir : Fact (Irreducible f) := ⟨f_irred⟩
abbrev K := AdjoinRoot f
abbrev R := 𝓞 K
def L : K := AdjoinRoot.root f
theorem degree : finrank ℚ K = 8 :=
  (AdjoinRoot.powerBasis f_mon.ne_zero).finrank.trans
    ((AdjoinRoot.powerBasis_dim f_mon.ne_zero).trans f_deg)

theorem L_eq : L^8-17*L^7+119*L^6-442*L^5+935*L^4-1122*L^3+714*L^2-204*L+17=0 := by
  have h := (congrArg (AdjoinRoot.mk f) f_rat.symm).trans AdjoinRoot.mk_self
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,AdjoinRoot.mk_X] at h
  exact h

theorem L_int : IsIntegral ℤ L := by
  refine ⟨fZ, fZ_mon, ?_⟩
  simpa only [fZ,eval₂_add,eval₂_sub,eval₂_mul,eval₂_ofNat,eval₂_pow,eval₂_X] using L_eq

def lam : R := ⟨L,L_int⟩
theorem lam_eq : lam^8-17*lam^7+119*lam^6-442*lam^5+935*lam^4-1122*lam^3+714*lam^2-204*lam+17=0 := by
  apply Subtype.ext
  exact L_eq

end F517Real
