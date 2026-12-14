import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.StripProduct

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

structure InStrip (a : ℤ) (N L : ℝ) (p : Point) : Prop where
  good : p.1.Good
  first : p.2.1 ≠ 0
  second : p.2.2 ≠ 0
  left : N ≤ (p.1.m:ℝ)
  right : N ≤ (p.1.v:ℝ)
  small : |(label a p:ℝ)| ≤ L

theorem strip_cross {a : ℤ} {b : FactorRow} {N L Y : ℝ} {p z : Node}
    (ha : a ≠ 0) (hn : 0 < N) (hp : InStrip a N L (b,p))
    (hz : InStrip a N L (b,z)) (hy : |(z.2:ℝ)| ≤ Y) (hm : |p.2| ≤ |z.2|) :
    |(b.k:ℝ)| * |(det z p:ℝ)| * N^2 ≤ 2*Y*L := by
  have he : a*b.k*det z p*(b.m*b.v) = p.2*label a (b,z)-z.2*label a (b,p) := by
    simp only [label,phase,det]
    ring
  have he' := congrArg (fun u : ℤ => |(u:ℝ)|) he
  simp only [Int.cast_mul,Int.cast_sub,abs_mul] at he'
  have h₁ : (1:ℝ) ≤ |(a:ℝ)| := by exact_mod_cast (show (1:ℤ) ≤ |a| by
    have := abs_pos.mpr ha
    omega)
  have h₂ : N ≤ |(b.m:ℝ)| := hp.left.trans (le_abs_self _)
  have h₃ : N ≤ |(b.v:ℝ)| := hp.right.trans (le_abs_self _)
  have h₄ : |(p.2:ℝ)| ≤ Y := le_trans (by exact_mod_cast hm : |(p.2:ℝ)| ≤ |(z.2:ℝ)|) hy
  have h₅ : 0 ≤ Y := (abs_nonneg _).trans hy
  have h₆ : 0 ≤ L := (abs_nonneg _).trans hp.small
  calc
    _ ≤ |(a:ℝ)| * |(b.k:ℝ)| * |(det z p:ℝ)| * (|(b.m:ℝ)| * |(b.v:ℝ)|) := by
      rw [sq]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left
        (abs_nonneg _) h₁) (abs_nonneg _)) (mul_le_mul h₂ h₃ hn.le (abs_nonneg _))
          (by positivity) (by positivity)
    _ ≤ _ := by
      rw [he']
      apply (abs_sub _ _).trans
      rw [abs_mul,abs_mul,two_mul,add_mul]
      exact add_le_add (mul_le_mul h₄ hz.small (abs_nonneg _) h₅)
        (mul_le_mul hy hp.small (abs_nonneg _) h₅)

theorem strip_weight {a : ℤ} {b : FactorRow} {N L Y K G : ℝ} {p z : Node}
    (ha : a ≠ 0) (hn : 0 < N) (hp : InStrip a N L (b,p))
    (hz : InStrip a N L (b,z)) (hy : |(z.2:ℝ)| ≤ Y) (hm : |p.2| ≤ |z.2|)
    (hk : |(b.k:ℝ)| ≤ K) (hg : (content z:ℝ) ≤ G) :
    ((b.k*stripCode z p).natAbs:ℝ) ≤ 6*Y*L/N^2+K*G := by
  have h := (le_div_iff₀ (sq_pos_of_pos hn)).mpr (strip_cross ha hn hp hz hy hm)
  have hs : |(stripCode z p:ℝ)| ≤ 3* |(det z p:ℝ)|+(content z:ℝ) := by
    exact_mod_cast strip_size z p hz.second hm
  rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,Int.cast_mul,abs_mul]
  apply (mul_le_mul_of_nonneg_left hs (abs_nonneg _)).trans
  rw [mul_add]
  apply add_le_add _ (mul_le_mul hk hg (by positivity) ((abs_nonneg _).trans hk))
  rw [div_eq_mul_inv] at h ⊢
  linarith only [h]

end FactorRow
end MaynardReduction
