import Mathlib.Algebra.Polynomial.Splits
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Push

/-!
A finite Newton estimate over algebraically closed valued fields.
The root is found by comparing the derivative against the product
with each of its linear factors omitted in turn.
-/
noncomputable section
namespace FctCubeSeven.Cyclic.Local
open Polynomial

theorem close_root {k Γ : Type} [Field k] [IsAlgClosed k] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation k Γ) (f:k[X]) (hf:f.Monic) (a:k) (g:Γ)
    (hd:0<v (f.derivative.eval a)) (hm:v (f.eval a) ≤ g * v (f.derivative.eval a)) :
    ∃ x, f.eval x = 0 ∧ v (a-x) ≤ g := by
  classical
  have H := IsAlgClosed.splits f
  let q := fun x => ((f.roots.erase x).map (a - ·)).prod
  have eq : f.derivative.eval a = (f.roots.map q).sum := by
    rw [H.eval_derivative,hf.leadingCoeff,one_mul]
  by_contra! hn
  have hq (x:k) (hx:x ∈ f.roots) : v (q x) < v (f.derivative.eval a) := by
    have hp : f.eval a = (a-x) * q x := by
      rw [H.eval_eq_prod_roots_of_monic hf]
      unfold q
      rw [← Multiset.prod_cons, ← Multiset.map_cons, Multiset.cons_erase hx]
    rw [hp,map_mul] at hm
    by_contra! he
    exact (not_lt_of_ge hm) <| (mul_lt_mul_of_pos_right
      (hn x ((mem_roots hf.ne_zero).mp hx)) hd).trans_le <| mul_le_mul_of_nonneg_left he zero_le
  have hu (s:Multiset k) (hs:∀ x ∈ s,v (q x) < v (f.derivative.eval a)) :
      v (s.map q).sum < v (f.derivative.eval a) := by
    induction s using Multiset.induction_on with
    | empty => simpa using hd
    | cons a s ih =>
      rw [Multiset.map_cons,Multiset.sum_cons]
      rw [Multiset.forall_mem_cons] at hs
      exact v.map_add_lt hs.1 (ih hs.2)
  exact (ne_of_lt (hu f.roots hq)) (congrArg v eq.symm)

end FctCubeSeven.Cyclic.Local
