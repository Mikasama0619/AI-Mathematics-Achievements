import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.Multiplicity
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

import Mathlib.Tactic.LinearCombination

namespace MaynardReduction
open Finset
namespace FactorRow

def phase (a : ℤ) (b : FactorRow) (h : ℤ × ℤ) :=
  a * (h.1*b.k*b.m*b.v - h.2*b.j*b.n*b.u)

def choices (H : Finset ℤ) (a l : ℤ) (b : FactorRow) :=
  (H ×ˢ H).filter fun h => phase a b h = l

abbrev Witness := Σ _ : ℤ × FactorRow, (ℤ × ℤ) × (ℤ × ℤ)

def witnesses (L H : Finset ℤ) (a : ℤ) (S : Finset FactorRow) : Finset Witness :=
  (L ×ˢ S).sigma fun p => choices H a p.1 p.2 ×ˢ choices H a p.1 p.2

def pack (w : Witness) : Collision :=
  ⟨w.2.1.1,w.2.1.2,w.2.2.1,w.2.2.2,w.1.2.n,w.1.2.k,w.1.2.m,w.1.2.j,w.1.2.q⟩

variable {L H N K Q : Finset ℤ} {a : ℤ} {S : Finset FactorRow} {D : ℕ}

theorem pack_inj : Set.InjOn pack (witnesses L H a S : Set Witness) := by
  rintro ⟨⟨l,⟨n,k,m,j,q⟩⟩,⟨x,y⟩,⟨z,t⟩⟩ hw ⟨⟨l',⟨n',k',m',j',q'⟩⟩,⟨x',y'⟩,⟨z',t'⟩⟩ hw' he
  simp only [pack,Collision.mk.injEq] at he
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := he
  have h := (mem_filter.mp (mem_product.mp (mem_sigma.mp hw).2).1).2
  have h' := (mem_filter.mp (mem_product.mp (mem_sigma.mp hw').2).1).2
  have hl : l = l' := h.symm.trans h'
  subst l'
  rfl

theorem pack_valid (ha : a ≠ 0) (hg : ∀ b ∈ S, b.Good)
    {w : Witness} (hw : w ∈ witnesses L H a S) : (pack w).Valid := by
  obtain ⟨h,hc⟩ := mem_sigma.mp hw
  have hb := hg w.1.2 (mem_product.mp h).2
  obtain ⟨hx,hy⟩ := mem_product.mp hc
  have he := mul_left_cancel₀ ha (((mem_filter.mp hx).2).trans ((mem_filter.mp hy).2).symm)
  refine ⟨hb.q.ne',hb.j,hb.n,hb.u,hb.m.ne',hb.v.ne',hb.cop,?_⟩
  dsimp only [pack, Collision.fixed]
  dsimp only [u,v] at he
  linear_combination he

theorem witness_card :
    (witnesses L H a S).card =
      ∑ l ∈ L, ∑ b ∈ S, (choices H a l b).card^2 := by
  simp only [witnesses,card_sigma,card_product,sum_product,sq]


structure Ranges (b : FactorRow) (N K Q : Finset ℤ) : Prop where
  n : b.n ∈ N
  m : b.m ∈ N
  k : b.k ∈ K
  j : b.j ∈ K
  q : b.q ∈ Q

theorem pack_box (hr : ∀ b ∈ S, b.Ranges N K Q)
    {w : Witness} (hw : w ∈ witnesses L H a S) : (pack w).InBox H N K Q := by
  obtain ⟨h,hc⟩ := mem_sigma.mp hw
  have hb := hr w.1.2 (mem_product.mp h).2
  obtain ⟨hx,hy⟩ := mem_product.mp hc
  obtain ⟨hx₁,hx₂⟩ := mem_product.mp (mem_filter.mp hx).1
  exact ⟨hx₁,hx₂,(mem_product.mp (mem_filter.mp hy).1).1,hb.n,hb.m,hb.k,hb.j,hb.q⟩

theorem second_moment (L : Finset ℤ) (ha : a ≠ 0) (hg : ∀ b ∈ S, b.Good)
    (hr : ∀ b ∈ S, b.Ranges N K Q)
    (hd : ∀ b ∈ S, ∀ x ∈ H, ∀ y ∈ H, x ≠ y →
      ((x-y)*b.m*b.v).natAbs.divisors.card ≤ D) :
    ∑ l ∈ L, ∑ b ∈ S, (choices H a l b).card^2 ≤
      H.card^2 * N.card^2 * K.card^2 * Q.card +
      H.card^3 * N.card * K.card * Q.card * D^2 := by
  rw [← witness_card, ← card_image_of_injOn pack_inj]
  apply Collision.count
  · intro c hc
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hc
    exact pack_valid ha hg hw
  · intro c hc
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hc
    exact pack_box hr hw
  intro c hc
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hc
  obtain ⟨h,hc⟩ := mem_sigma.mp hw
  obtain ⟨hx,hy⟩ := mem_product.mp hc
  exact hd w.1.2 (mem_product.mp h).2 _ (mem_product.mp (mem_filter.mp hx).1).1
    _ (mem_product.mp (mem_filter.mp hy).1).1

def groupRows (S : Finset FactorRow) (p : ℤ × ℤ) := S.filter fun b => b.st = p

def energy (L H : Finset ℤ) (a : ℤ) (S : Finset FactorRow) :=
  ∑ l ∈ L, ∑ p ∈ S.image st, (∑ b ∈ groupRows S p, (choices H a l b).card)^2

theorem energy_cs (L H : Finset ℤ) (a : ℤ)
    (hm : ∀ p ∈ S.image st, (groupRows S p).card ≤ D) :
    energy L H a S ≤ D * ∑ l ∈ L, ∑ b ∈ S, (choices H a l b).card^2 := by
  unfold energy
  rw [mul_sum]
  apply sum_le_sum
  intro l _
  have hf : ∑ p ∈ S.image st, ∑ b ∈ groupRows S p, (choices H a l b).card^2 =
      ∑ b ∈ S, (choices H a l b).card^2 :=
    sum_fiberwise_of_maps_to (fun _ => mem_image_of_mem _) _
  rw [← hf,mul_sum]
  apply sum_le_sum
  intro p hp
  have hc := sum_mul_sq_le_sq_mul_sq (groupRows S p)
    (fun _ => (1 : ℕ)) (fun b => (choices H a l b).card)
  simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one] at hc
  exact hc.trans (Nat.mul_le_mul_right _ (hm p hp))


theorem energy_bound (L : Finset ℤ) (ha : a ≠ 0) (hg : ∀ b ∈ S, b.Good)
    (hr : ∀ b ∈ S, b.Ranges N K Q)
    (ht : ∀ b ∈ S, b.st.2.natAbs.divisors.card ≤ D)
    (hs : ∀ b ∈ S, b.st.1.natAbs.divisors.card ≤ D)
    (hq : ∀ b ∈ S, (b.u-b.n).natAbs.divisors.card ≤ D)
    (hd : ∀ b ∈ S, ∀ x ∈ H, ∀ y ∈ H, x ≠ y →
      ((x-y)*b.m*b.v).natAbs.divisors.card ≤ D) :
    energy L H a S ≤ D^3 * (H.card^2 * N.card^2 * K.card^2 * Q.card +
      H.card^3 * N.card * K.card * Q.card * D^2) := by
  have hm : ∀ p ∈ S.image st, (groupRows S p).card ≤ D^3 := by
    intro p hp
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hp
    rw [pow_succ,sq]
    exact (multiplicity (S := groupRows S b.st) (b := b)
      (fun c hc => hg c (mem_filter.mp hc).1)
      (fun _ hc => (mem_filter.mp hc).2)
      (fun c hc => hq c (mem_filter.mp hc).1)).trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul (ht b hb) (hs b hb)))
  exact (energy_cs L H a hm).trans (Nat.mul_le_mul_left _ (second_moment L ha hg hr hd))

end FactorRow

end MaynardReduction
