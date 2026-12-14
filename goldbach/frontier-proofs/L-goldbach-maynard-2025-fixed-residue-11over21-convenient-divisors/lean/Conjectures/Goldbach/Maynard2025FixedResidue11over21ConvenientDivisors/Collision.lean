import Mathlib.NumberTheory.Divisors
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Ring

namespace MaynardReduction
open Finset

structure Collision where
  h₁ : ℤ
  h₂ : ℤ
  h₃ : ℤ
  h₄ : ℤ
  n : ℤ
  k : ℤ
  m : ℤ
  j : ℤ
  q : ℤ
  deriving DecidableEq

namespace Collision

def base (c : Collision) := (c.h₁,c.h₃,c.h₂,c.m,c.j,c.q)
def pair (c : Collision) := (c.n.natAbs,(c.n+c.k*c.q).natAbs)
def fixed (c : Collision) := (c.h₁-c.h₃)*c.m*(c.m+c.j*c.q)

structure Valid (c : Collision) : Prop where
  modulus : c.q ≠ 0
  step : c.j ≠ 0
  left : 0 < c.n
  right : 0 < c.n+c.k*c.q
  other : c.m ≠ 0
  shifted : c.m+c.j*c.q ≠ 0
  cop : IsCoprime c.n c.k
  eqn : c.fixed*c.k = (c.h₂-c.h₄)*c.j*(c.n*(c.n+c.k*c.q))

theorem Valid.divides {c : Collision} (h : c.Valid) :
    c.n*(c.n+c.k*c.q) ∣ c.fixed := by
  apply (h.cop.mul_left (h.cop.add_mul_left_left c.q)).dvd_of_dvd_mul_right
  rw [h.eqn]
  exact dvd_mul_left _ _

theorem Valid.diag {c : Collision} (h : c.Valid) (he : c.h₁ = c.h₃) :
    c.h₂ = c.h₄ := by
  have hzero := h.eqn.symm
  simp only [fixed, he, sub_self, zero_mul] at hzero
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right
    (mul_ne_zero h.left.ne' h.right.ne'))).resolve_right h.step)

theorem Valid.pair_mem {c : Collision} (h : c.Valid) (hne : c.h₁ ≠ c.h₃) :
    c.pair ∈ c.fixed.natAbs.divisors ×ˢ c.fixed.natAbs.divisors := by
  have hz : c.fixed.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr
    (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hne) h.other) h.shifted)
  exact mem_product.mpr ⟨Nat.mem_divisors.mpr
    ⟨Int.natAbs_dvd_natAbs.mpr (dvd_of_mul_right_dvd h.divides), hz⟩,
    Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr (dvd_of_mul_left_dvd h.divides), hz⟩⟩

theorem recover {c d : Collision} (hc : c.Valid) (hd : d.Valid)
    (hb : c.base = d.base) (hp : c.pair = d.pair) : c = d := by
  cases c
  cases d
  simp only [base, Prod.mk.injEq] at hb
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := hb
  simp only [pair, Prod.mk.injEq] at hp
  have hn := hc.left
  have hm := hd.left
  have hs := hc.right
  have ht := hd.right
  dsimp only at hn hm hs ht
  obtain ⟨ha,hb⟩ := hp
  have heq : ∀ a b : ℤ, 0 < a → 0 < b → a.natAbs = b.natAbs → a = b := by
    intros
    omega
  cases heq _ _ hn hm ha
  cases mul_right_cancel₀ hc.modulus (add_left_cancel (heq _ _ hs ht hb))
  have hh := hc.eqn.symm.trans hd.eqn
  have he := mul_right_cancel₀ hc.step
    (mul_right_cancel₀ (mul_ne_zero hc.left.ne' hc.right.ne') hh)
  dsimp only at he
  cases sub_right_injective he
  rfl


structure InBox (c : Collision) (H N K Q : Finset ℤ) : Prop where
  a : c.h₁ ∈ H
  b : c.h₂ ∈ H
  d : c.h₃ ∈ H
  n : c.n ∈ N
  m : c.m ∈ N
  k : c.k ∈ K
  j : c.j ∈ K
  q : c.q ∈ Q

variable {S : Finset Collision} {H N K Q : Finset ℤ}

theorem diagonal (hv : ∀ c ∈ S, c.Valid) (hb : ∀ c ∈ S, c.InBox H N K Q)
    (hd : ∀ c ∈ S, c.h₁ = c.h₃) :
    S.card ≤ H.card^2 * N.card^2 * K.card^2 * Q.card := by
  let f := fun c : Collision => (c.h₁,c.h₂,c.n,c.m,c.k,c.j,c.q)
  let T := H ×ˢ H ×ˢ N ×ˢ N ×ˢ K ×ˢ K ×ˢ Q
  have he : T.card = H.card^2 * N.card^2 * K.card^2 * Q.card := by
    simp only [T, card_product]
    ring
  rw [← he]
  apply card_le_card_of_injOn f
  · intro c hc
    obtain ⟨a,b,_,n,m,k,j,q⟩ := hb c hc
    exact mem_product.mpr ⟨a,mem_product.mpr ⟨b,mem_product.mpr ⟨n,
      mem_product.mpr ⟨m,mem_product.mpr ⟨k,mem_product.mpr ⟨j,q⟩⟩⟩⟩⟩⟩
  intro c hc d hd' heq
  have ha := hd c hc
  have hb' := hd d hd'
  have hx := (hv c hc).diag ha
  have hy := (hv d hd').diag hb'
  cases c
  cases d
  simp only [f, Prod.mk.injEq] at heq
  dsimp only at ha hb' hx hy
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := heq
  subst_vars
  rfl

theorem fibre (hv : ∀ c ∈ S, c.Valid) (hd : ∀ c ∈ S, c.h₁ ≠ c.h₃)
    (d : Collision) : (S.filter fun c => c.base = d.base).card ≤
      d.fixed.natAbs.divisors.card^2 := by
  rw [sq, ← card_product]
  apply card_le_card_of_injOn pair
  · intro c hc
    obtain ⟨hs,he⟩ := mem_filter.mp hc
    have he' : c.fixed = d.fixed := by
      simp only [base, Prod.mk.injEq] at he
      simp only [fixed,he.1,he.2.1,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2]
    rw [← he']
    exact (hv c hs).pair_mem (hd c hs)
  intro a ha b hb hp
  obtain ⟨hs,he⟩ := mem_filter.mp ha
  obtain ⟨ht,hf⟩ := mem_filter.mp hb
  exact recover (hv a hs) (hv b ht) (he.trans hf.symm) hp

theorem off_diagonal {D : ℕ} (hv : ∀ c ∈ S, c.Valid) (hb : ∀ c ∈ S, c.InBox H N K Q)
    (hd : ∀ c ∈ S, c.h₁ ≠ c.h₃) (ht : ∀ c ∈ S, c.fixed.natAbs.divisors.card ≤ D) :
    S.card ≤ H.card^3 * N.card * K.card * Q.card * D^2 := by
  have hsize : (S.image base).card ≤ H.card^3 * N.card * K.card * Q.card := by
    have hsub : S.image base ⊆ H ×ˢ H ×ˢ H ×ˢ N ×ˢ K ×ˢ Q := by
      intro x hx
      obtain ⟨c,hc,rfl⟩ := mem_image.mp hx
      obtain ⟨a,b,d,_,m,_,j,q⟩ := hb c hc
      exact mem_product.mpr ⟨a,mem_product.mpr ⟨d,mem_product.mpr
        ⟨b,mem_product.mpr ⟨m,mem_product.mpr ⟨j,q⟩⟩⟩⟩⟩
    apply (card_le_card hsub).trans
    simp only [card_product]
    exact le_of_eq (by ring)
  calc
    S.card = ∑ x ∈ S.image base, (S.filter fun c => c.base = x).card :=
      card_eq_sum_card_fiberwise fun _ => mem_image_of_mem _
    _ ≤ ∑ _x ∈ S.image base, D^2 := by
      apply sum_le_sum
      intro x hx
      obtain ⟨c,hc,rfl⟩ := mem_image.mp hx
      exact (fibre hv hd c).trans (Nat.pow_le_pow_left (ht c hc) 2)
    _ = (S.image base).card * D^2 := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hsize


theorem count {D : ℕ} (hv : ∀ c ∈ S, c.Valid) (hb : ∀ c ∈ S, c.InBox H N K Q)
    (ht : ∀ c ∈ S, c.h₁ ≠ c.h₃ → c.fixed.natAbs.divisors.card ≤ D) :
    S.card ≤ H.card^2 * N.card^2 * K.card^2 * Q.card +
      H.card^3 * N.card * K.card * Q.card * D^2 := by
  let P := fun c : Collision => c.h₁ = c.h₃
  rw [← card_filter_add_card_filter_not (s := S) P]
  apply Nat.add_le_add
  · exact diagonal (fun c hc => hv c (mem_filter.mp hc).1)
      (fun c hc => hb c (mem_filter.mp hc).1) (fun _ hc => (mem_filter.mp hc).2)
  · exact off_diagonal (fun c hc => hv c (mem_filter.mp hc).1)
      (fun c hc => hb c (mem_filter.mp hc).1) (fun _ hc => (mem_filter.mp hc).2)
      (fun c hc => ht c (mem_filter.mp hc).1 (mem_filter.mp hc).2)

end Collision

end MaynardReduction
