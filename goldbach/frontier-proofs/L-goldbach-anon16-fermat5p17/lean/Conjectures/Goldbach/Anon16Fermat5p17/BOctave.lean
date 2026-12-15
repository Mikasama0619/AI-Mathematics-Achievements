import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/- Sources: the real cyclotomic descent of Goldbach Anon16Fermat5p13,
   and the elementary Frobenius splitting criterion for conductor seventeen.
   A root in a finite field either vanishes or has trace parameter of order seventeen. -/
namespace F517Real
open Polynomial

set_option maxHeartbeats 1500000 in
private theorem root17 {F : Type*} [Field F] [IsAlgClosed F] (t : F)
    (ht : t^8-17*t^7+119*t^6-442*t^5+935*t^4-1122*t^3+714*t^2-204*t+17=0)
    (ht0 : t ≠ 0) :
    ∃ u : F, u^17=1 ∧ u ≠ 1 ∧ u^2+(t-2)*u+1=0 := by
  have hd : (X^2+C (t-2)*X+1 : F[X]).degree ≠ 0 := by
    have hm : (X^2+C (t-2)*X+1 : F[X]).natDegree = 2 := by compute_degree!
    exact (natDegree_pos_iff_degree_pos.mp (by omega : 0 < (X^2+C (t-2)*X+1 : F[X]).natDegree)).ne'
  obtain ⟨u,h⟩ := IsAlgClosed.exists_root _ hd
  have hu : u^2+(t-2)*u+1=0 := by
    simpa only [IsRoot.def,eval_add,eval_mul,eval_pow,eval_X,eval_C,eval_one] using h
  have h0 : u ≠ 0 := by intro he; rw [he] at hu; simp at hu
  have h1 : u ≠ 1 := by
    intro e
    rw [e] at hu
    apply ht0
    linear_combination hu
  refine ⟨u,?_,h1,hu⟩
  have htu : t=2-u-u⁻¹ := by
    field_simp
    linear_combination hu
  have he : u^17-1=(u-1)*u^8*
      (t^8-17*t^7+119*t^6-442*t^5+935*t^4-1122*t^3+714*t^2-204*t+17) := by
    rw [htu]
    field_simp
    ring
  rw [ht,mul_zero] at he
  exact sub_eq_zero.mp he

private theorem card16 {n : ℕ} (hl : 1 < n) (hu : n ≤ 48) (hp : IsPrimePow n)
    (hd : 17 ∣ n-1 ∨ 17 ∣ n+1) : n=16 := by
  have h : n=16 ∨ n=18 ∨ n=33 ∨ n=35 := by omega
  rcases h with h|rfl|rfl|rfl
  · exact h
  · exact False.elim ((by decide +kernel : ¬ IsPrimePow 18) hp)
  · exact False.elim ((by decide +kernel : ¬ IsPrimePow 33) hp)
  · exact False.elim ((by decide +kernel : ¬ IsPrimePow 35) hp)

theorem tiny {F : Type*} [Field F] [Fintype F] (t : F)
    (ht : t^8-17*t^7+119*t^6-442*t^5+935*t^4-1122*t^3+714*t^2-204*t+17=0)
    (ht0 : t ≠ 0) (hq : Fintype.card F ≤ 48) : Fintype.card F = 16 := by
  let E := AlgebraicClosure F
  let ι := algebraMap F E
  have h : (ι t)^8-17*(ι t)^7+119*(ι t)^6-442*(ι t)^5+935*(ι t)^4-
      1122*(ι t)^3+714*(ι t)^2-204*(ι t)+17=0 := by
    simpa only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero] using congrArg ι ht
  obtain ⟨u,hu,h1,hf⟩ := root17 _ h ((map_ne_zero_iff ι ι.injective).mpr ht0)
  have h0 : u ≠ 0 := by intro e; rw [e] at hf; simp at hf
  let φ := FiniteField.frobeniusAlgHom F E
  have hφ : (φ u)^2+(ι t-2)*φ u+1=0 := by
    have hh : φ (ι t)=ι t := φ.commutes t
    simpa only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_one,map_zero,hh] using congrArg φ hf
  have hmul : (φ u-u)*(φ u*u-1)=0 := by linear_combination u*hφ-(φ u)*hf
  have hcard := Fintype.one_lt_card (α:=F)
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  have ho : orderOf u = 17 := orderOf_eq_prime hu h1
  apply card16 hcard hq (FiniteField.isPrimePow_card F)
  rw [← ho]
  rcases mul_eq_zero.mp hmul with hq|hq
  · left
    apply orderOf_dvd_of_pow_eq_one
    apply mul_right_cancel₀ h0
    rw [← pow_succ,Nat.sub_add_cancel hcard.le,one_mul]
    exact sub_eq_zero.mp hq
  · right
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_succ]
    exact sub_eq_zero.mp hq

end F517Real
