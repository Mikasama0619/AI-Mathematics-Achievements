import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.SmallRow

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

namespace SmallRow

variable {N R H : ℝ} {p z : SmallRow}

theorem heights (hp : Valid p N R H) :
    ((base p).natAbs:ℝ) ≤ 4*N*R ∧ ((den p).natAbs:ℝ) ≤ 8*N^2*R ∧
      ((num p).natAbs:ℝ) ≤ 4*H*N := by
  have hb : ((base p).natAbs:ℝ) ≤ 4*N*R := by
    rw [base,Int.natAbs_mul,Nat.cast_mul]
    exact (mul_le_mul hp.bn hp.br (by positivity) ((Nat.cast_nonneg _).trans hp.bn)).trans
      (le_of_eq (by ring))
  refine ⟨hb,?_,?_⟩
  · rw [den,Int.natAbs_mul,Nat.cast_mul]
    exact (mul_le_mul hb hp.bu (by positivity) ((Nat.cast_nonneg _).trans hb)).trans
      (le_of_eq (by ring))
  · have h₁ : (((n p-u p).natAbs):ℝ) ≤ 4*N := by
      have h₂ := Int.natAbs_sub_le (n p) (u p)
      have h₃ := Nat.cast_le (α := ℝ) |>.mpr h₂
      rw [Nat.cast_add] at h₃
      linarith only [h₃,hp.bn,hp.bu]
    rw [num,Int.natAbs_mul,Nat.cast_mul]
    exact (mul_le_mul hp.bh h₁ (by positivity) ((Nat.cast_nonneg _).trans hp.bh)).trans
      (le_of_eq (by ring))

theorem pair_heights (hp : Valid p N R H) (hz : Valid z N R H) (a : ℤ) :
    ((base p*base z).natAbs:ℝ) ≤ 16*N^2*R^2 ∧
      ((a*cross p z).natAbs:ℝ) ≤ 64*(a.natAbs:ℝ)*H*N^3*R := by
  obtain ⟨pb,pd,pn⟩ := heights hp
  obtain ⟨zb,zd,zn⟩ := heights hz
  constructor
  · rw [Int.natAbs_mul,Nat.cast_mul]
    exact (mul_le_mul pb zb (by positivity) ((Nat.cast_nonneg _).trans pb)).trans
      (le_of_eq (by ring))
  have h₁ := mul_le_mul pn zd (by positivity) ((Nat.cast_nonneg _).trans pn)
  have h₂ := mul_le_mul zn pd (by positivity) ((Nat.cast_nonneg _).trans zn)
  have h₃ := Nat.cast_le (α := ℝ) |>.mpr (Int.natAbs_sub_le (num p*den z) (num z*den p))
  rw [Nat.cast_add,Int.natAbs_mul,Int.natAbs_mul,Nat.cast_mul,Nat.cast_mul] at h₃
  rw [Int.natAbs_mul,Nat.cast_mul,cross]
  apply (mul_le_mul_of_nonneg_left (h₃.trans (add_le_add h₁ h₂)) (Nat.cast_nonneg a.natAbs)).trans
  exact le_of_eq (by ring)

end SmallRow

end FactorRow
end MaynardReduction
