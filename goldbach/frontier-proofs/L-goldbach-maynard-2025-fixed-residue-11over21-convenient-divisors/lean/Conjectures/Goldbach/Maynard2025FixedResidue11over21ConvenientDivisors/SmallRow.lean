import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PacketScale

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

abbrev SmallRow := ℤ × ℤ × ℤ × ℤ

namespace SmallRow

def n (p : SmallRow) := p.1
def u (p : SmallRow) := p.2.1
def r (p : SmallRow) := p.2.2.1
def h (p : SmallRow) := p.2.2.2
def base (p : SmallRow) := n p*r p
def den (p : SmallRow) := base p*u p
def num (p : SmallRow) := h p*(n p-u p)
def cross (p z : SmallRow) := num p*den z-num z*den p

structure Valid (p : SmallRow) (N R H : ℝ) : Prop where
  np : 0 < n p
  up : 0 < u p
  rp : 0 < r p
  hp : h p ≠ 0
  bn : ((n p).natAbs:ℝ) ≤ 2*N
  bu : ((u p).natAbs:ℝ) ≤ 2*N
  br : ((r p).natAbs:ℝ) ≤ 2*R
  bh : ((h p).natAbs:ℝ) ≤ H
  diff : n p ≠ u p
  cop : IsCoprime (n p) (u p)

theorem cross_phase {N R H : ℝ} {p z : SmallRow} (hp : Valid p N R H) (hz : Valid z N R H)
    {q : ℤ} (hq : 0 < q) (a d y : ℤ)
    (hcop : IsCoprime (u p*u z*(d*y)) (base p*base z*q)) :
    exponential (a*num p) (u p*(d*y)) (base p*q).natAbs /
      exponential (a*num z) (u z*(d*y)) (base z*q).natAbs =
      exponential (a*cross p z) (u p*u z*(d*y)) (base p*base z*q).natAbs := by
  rw [quotient_phase (n := base p) (m := base z) (mul_pos hp.np hp.rp) (mul_pos hz.np hz.rp) hq hcop]
  unfold cross den
  ring_nf

theorem population {N R H : ℝ} (hn : 0 ≤ N) (hr : 0 ≤ R) (hh : 0 ≤ H)
    {P : Finset SmallRow} (hp : ∀ p ∈ P, Valid p N R H) :
    (P.card:ℝ) ≤ 16*N^2*R*H := by
  have hs : P ⊆ positives (2*N) ×ˢ positives (2*N) ×ˢ positives (2*R) ×ˢ signed H := by
    intro p h
    have v := hp p h
    exact mem_product.mpr ⟨pos_mem v.np v.bn,mem_product.mpr ⟨pos_mem v.up v.bu,
      mem_product.mpr ⟨pos_mem v.rp v.br,signed_mem v.hp v.bh⟩⟩⟩
  apply (Nat.cast_le.mpr (card_le_card hs)).trans
  simp only [card_product,pos_card,signed_card,Nat.cast_mul,Nat.cast_ofNat]
  apply le_trans (b := 2*N*(2*N*(2*R*(2*H))))
  · gcongr <;> apply Nat.floor_le <;> positivity
  exact le_of_eq (by ring)

end SmallRow

end FactorRow
end MaynardReduction
