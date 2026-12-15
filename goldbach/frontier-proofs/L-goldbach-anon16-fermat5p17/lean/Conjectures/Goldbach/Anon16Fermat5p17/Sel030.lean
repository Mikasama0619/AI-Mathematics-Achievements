import Conjectures.Goldbach.Anon16Fermat5p17.Sel011
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.Tactic.Ring

/- Source: adapted from Conjectures.Goldbach.Anon16Fermat5p13.A030 and Stoll section 8. -/

/- Adapted from Anon16Fermat5p11.Part030 by bangbangcow. -/
namespace Fermat517.NormCert
open Finset
variable {σ A : Type*} [Fintype σ] [Field A] [CharZero A]

noncomputable def signed (x : σ → A) (k : ℕ) : A :=
  (-1)^k * MvPolynomial.eval x (MvPolynomial.esymm σ A k)

omit [CharZero A] in
theorem unsigned_newton (x : σ → A) (k : ℕ) :
    (k:A) * MvPolynomial.eval x (MvPolynomial.esymm σ A k) =
    (-1)^(k+1) * ∑ i ∈ range k, signed x i * ∑ j, (x j)^(k-i) := by
  classical
  have h := congrArg (MvPolynomial.eval x) (MvPolynomial.mul_esymm_eq_sum σ A k)
  simp only [map_mul, map_pow, map_natCast, map_neg, map_one, map_sum,
    MvPolynomial.psum, MvPolynomial.eval_X] at h
  rw [h, Finset.sum_filter, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ]
  simp only [lt_self_iff_false,ite_false,add_zero]
  congr 1
  refine sum_congr rfl ?_
  intro i hi
  simp only [signed,ite_eq_left (mem_range.mp hi)]

omit [CharZero A] in
theorem signed_newton (x : σ → A) (k : ℕ) :
    (k:A) * signed x k = -(∑ i ∈ range k, signed x i * ∑ j, (x j)^(k-i)) := by
  rw [signed, mul_left_comm, unsigned_newton, ← mul_assoc, pow_succ]
  rw [← mul_assoc,← mul_pow]
  simp

theorem newtonRec {a : List ℤ} (h : (List.range 17).all (newtonOk a) = true)
    (k : ℕ) (hpos : 0 < k) (hk : k ≤ 17) :
    (k:ℤ) * coeff a k = -(∑ i ∈ range k, coeff a i * directTrace a (k-i)) := by
  cases k with
  | zero => omega
  | succ k =>
    have hv := List.all_eq_true.mp h k (List.mem_range.mpr (by omega))
    simp only [newtonOk, beq_iff_eq, ← List.sum_toFinset _ List.nodup_range,
      List.toFinset_range] at hv
    exact eq_neg_of_add_eq_zero_left hv

theorem coeff_matches {a : List ℤ} (h : (List.range 17).all (newtonOk a) = true)
    (x : σ → A) (ht : ∀ d : ℕ, (directTrace a d : A) = ∑ j, x j ^ d)
    (k : ℕ) (hk : k ≤ 17) :
    (coeff a k : A) = signed x k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hz : k = 0
    · subst k
      have h0 : coeff a 0 = 1 := by rfl
      rw [h0,signed,MvPolynomial.esymm_zero]
      simp
    apply mul_left_cancel₀ (Nat.cast_ne_zero (R:=A) |>.mpr hz)
    have hrec := congrArg (Int.cast (R:=A)) (newtonRec h k (Nat.pos_of_ne_zero hz) hk)
    simp only [Int.cast_mul, Int.cast_natCast, Int.cast_neg, Int.cast_sum] at hrec
    rw [hrec,signed_newton]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hi' := mem_range.mp hi
    rw [ih i hi' (by omega),ht]

theorem coeff_matches_prod {a : List ℤ} (h : (List.range 17).all (newtonOk a) = true)
    (x : σ → A) (ht : ∀ d : ℕ, (directTrace a d : A) = ∑ j, x j ^ d)
    (hc : Fintype.card σ = 17) : (coeff a 17 : A) = -(∏ j, x j) := by
  classical
  rw [coeff_matches h x ht _ (le_refl _),signed,MvPolynomial.esymm]
  have hp : powersetCard 17 (univ : Finset σ) = {univ} := by
    simpa only [card_univ,hc] using powersetCard_self (univ : Finset σ)
  rw [hp,sum_singleton, map_prod]
  simp; ring

end Fermat517.NormCert
