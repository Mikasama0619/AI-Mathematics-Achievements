import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.Collision

namespace MaynardReduction
open Finset

theorem fibre_bound {α β : Type*} [DecidableEq β] {S : Finset α} {f : α → β}
    {D : ℕ} (h : ∀ a ∈ S, (S.filter fun b => f b = f a).card ≤ D) :
    S.card ≤ (S.image f).card * D := by
  calc
    S.card = ∑ x ∈ S.image f, (S.filter fun b => f b = x).card :=
      card_eq_sum_card_fiberwise fun _ => mem_image_of_mem _
    _ ≤ ∑ _x ∈ S.image f, D := by
      apply sum_le_sum
      intro x hx
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      exact h a ha
    _ = _ := by simp

structure FactorRow where
  n : ℤ
  k : ℤ
  m : ℤ
  j : ℤ
  q : ℤ
  deriving DecidableEq

namespace FactorRow

def u (a : FactorRow) := a.n+a.k*a.q
def v (a : FactorRow) := a.m+a.j*a.q
def st (a : FactorRow) := (a.u*a.v,a.n*a.m)
def code (a : FactorRow) := (a.n.natAbs,a.u.natAbs)

structure Good (a : FactorRow) : Prop where
  n : 0 < a.n
  m : 0 < a.m
  q : 0 < a.q
  u : 0 < a.u
  v : 0 < a.v
  k : a.k ≠ 0
  j : a.j ≠ 0
  cop : IsCoprime a.n a.k

variable {a b : FactorRow}

theorem decode (ha : a.Good) (hb : b.Good) (hc : a.code = b.code) :
    a.n = b.n ∧ a.u = b.u := by
  have hn := ha.n
  have hm := hb.n
  have hu := ha.u
  have hv := hb.u
  simp only [code,Prod.mk.injEq] at hc
  constructor <;> omega

theorem identify (ha : a.Good) (hb : b.Good) (hst : a.st = b.st) (hc : a.code = b.code)
    (hq : a.q.natAbs = b.q.natAbs) : a = b := by
  obtain ⟨hn,hu⟩ := decode ha hb hc
  have hq' : a.q = b.q := by
    have := ha.q
    have := hb.q
    omega
  simp only [st,Prod.mk.injEq,hn,hu] at hst
  have hm := mul_left_cancel₀ hb.n.ne' hst.2
  have hv := mul_left_cancel₀ hb.u.ne' hst.1
  simp only [u,hn,hq',add_right_inj] at hu
  simp only [v,hm,hq',add_right_inj] at hv
  have hk := mul_right_cancel₀ hb.q.ne' hu
  have hj := mul_right_cancel₀ hb.q.ne' hv
  cases a
  cases b
  dsimp only at hn hm hk hj hq'
  subst_vars
  rfl

theorem modulus_mem (ha : a.Good) : a.q.natAbs ∈ (a.u-a.n).natAbs.divisors := by
  rw [u,add_sub_cancel_left]
  exact Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr (dvd_mul_left _ _),
    Int.natAbs_ne_zero.mpr (mul_ne_zero ha.k ha.q.ne')⟩

theorem code_mem (ha : a.Good) :
    a.code ∈ a.st.2.natAbs.divisors ×ˢ a.st.1.natAbs.divisors := by
  exact mem_product.mpr
    ⟨Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr (dvd_mul_right _ _),
      Int.natAbs_ne_zero.mpr (mul_ne_zero ha.n.ne' ha.m.ne')⟩,
     Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr (dvd_mul_right _ _),
      Int.natAbs_ne_zero.mpr (mul_ne_zero ha.u.ne' ha.v.ne')⟩⟩

theorem multiplicity {S : Finset FactorRow} {D : ℕ} (hg : ∀ a ∈ S, a.Good)
    (ht : ∀ a ∈ S, a.st = b.st)
    (hd : ∀ a ∈ S, (a.u-a.n).natAbs.divisors.card ≤ D) :
    S.card ≤ b.st.2.natAbs.divisors.card * b.st.1.natAbs.divisors.card * D := by
  have hsub : S.image code ⊆ b.st.2.natAbs.divisors ×ˢ b.st.1.natAbs.divisors := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    rw [← ht a ha]
    exact code_mem (hg a ha)
  rw [← card_product]
  refine le_trans (fibre_bound (f := code) (D := D) ?_) (Nat.mul_le_mul_right _ (card_le_card hsub))
  intro a ha
  apply le_trans _ (hd a ha)
  apply card_le_card_of_injOn fun c => c.q.natAbs
  · intro c hc
    obtain ⟨hs,he⟩ := mem_filter.mp hc
    obtain ⟨hn,hu⟩ := decode (hg c hs) (hg a ha) he
    rw [← hn,← hu]
    exact modulus_mem (hg c hs)
  intro c hc d hD he
  obtain ⟨hs,hec⟩ := mem_filter.mp hc
  obtain ⟨hs',hed⟩ := mem_filter.mp hD
  exact identify (hg c hs) (hg d hs') ((ht c hs).trans (ht d hs').symm)
    (hec.trans hed.symm) he

end FactorRow

end MaynardReduction
