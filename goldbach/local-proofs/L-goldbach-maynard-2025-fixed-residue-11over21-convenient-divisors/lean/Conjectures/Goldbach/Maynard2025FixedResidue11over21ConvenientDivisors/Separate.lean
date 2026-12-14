import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.SplitPrimes
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.RectangleEstimate
import Mathlib.RingTheory.Int.Basic

namespace MaynardReduction
namespace FactorRow
open Finset Real

abbrev Coloring := ℤ → ℤ × ℤ → ℕ

def piece (T : Family) (f : Coloring) (i : ℕ) : Family :=
  fun q => (T q).filter fun p => f q p = i

structure Candidates (T : Family) (V U K : Finset ℤ) (X k m : ℕ) : Prop where
  modulus : ∀ q ∈ V, 0 < q
  size : ∀ q ∈ V, (T q).card ≤ m
  members : ∀ q ∈ V, ∀ p ∈ T q, p.1 ∈ U ∧ p.2 ∈ K ∧ 0 < p.1 ∧ p.2 ≠ 0 ∧
    0 < shifted q p ∧ p.1.natAbs ≤ X ∧ p.2.natAbs ≤ X ∧ (shifted q p).natAbs ≤ X
  cop : ∀ q ∈ V, ∀ p ∈ T q, IsCoprime (shifted q p) p.1
  count : ∀ q ∈ V, ∀ p ∈ T q,
    (shifted q p).natAbs.primeFactors.card + p.1.natAbs.primeFactors.card ≤ k

variable {T : Family} {V U K : Finset ℤ} {X k m : ℕ}

theorem Candidates.color (h : Candidates T V U K X k m) :
    ∃ f : Coloring, (∀ q ∈ V, ∀ p ∈ T q, f q p < colorCount k m) ∧
      ∀ i, Regular (piece T f i) V U K X := by
  have hq (q : ℤ) : ∃ F : ℤ × ℤ → ℕ, q ∈ V →
      (∀ p ∈ T q, F p < colorCount k m) ∧
      ∀ p ∈ T q, ∀ z ∈ T q, F p = F z → IsCoprime (shifted q p) z.1 := by
    by_cases hv : q ∈ V
    · obtain ⟨F,hf,he⟩ := prime_split (S := T q)
        (a := fun p => (shifted q p).natAbs) (b := fun p => p.1.natAbs)
        (fun p hp => Int.natAbs_ne_zero.mpr (h.members q hv p hp).2.2.2.2.1.ne')
        (fun p hp => Int.natAbs_ne_zero.mpr (h.members q hv p hp).2.2.1.ne')
        (fun p hp => Int.isCoprime_iff_nat_coprime.mp (h.cop q hv p hp)) (h.count q hv)
      refine ⟨F,fun _ => ⟨?_,fun p hp z hz eq => Int.isCoprime_iff_nat_coprime.mpr (he p hp z hz eq)⟩⟩
      intro p hp
      exact lt_of_lt_of_le (hf p hp) (Nat.mul_le_mul_left _
        (Nat.add_le_add_right (Nat.log_mono_right (h.size q hv)) 1))
    exact ⟨fun _ => 0,fun ha => (hv ha).elim⟩
  choose f hf using hq
  refine ⟨f,fun q hv => (hf q hv).1,?_⟩
  intro i
  refine ⟨?_,h.modulus,fun q hv p hp => h.members q hv p (mem_filter.mp hp).1⟩
  intro q hv p hp z hz
  obtain ⟨hp,he⟩ := mem_filter.mp hp
  obtain ⟨hz,he'⟩ := mem_filter.mp hz
  exact (hf q hv).2 p hp z hz (he.trans he'.symm)

theorem weighted_pieces {f : Coloring} {J : ℕ}
    (hf : ∀ q ∈ V, ∀ p ∈ T q, f q p < J)
    {P : Finset Triple} (hp : ∀ z ∈ P, z.2.2 ∈ V)
    (H : Finset ℤ) (a : ℤ) (w : InputWeight) (u : Coef) :
    weighted P u (innerSum T H a w) =
      ∑ i ∈ range J, weighted P u (innerSum (piece T f i) H a w) := by
  unfold weighted innerSum piece
  rw [sum_comm]
  apply sum_congr rfl
  intro z hz
  rw [← mul_sum]
  congr 1
  exact (sum_fiberwise_of_maps_to (g := f z.2.2)
    (fun p h => mem_range.mpr (hf _ (hp z hz) p h)) _).symm

theorem piece_rows (T : Family) (V : Finset ℤ) (f : Coloring) (i : ℕ) :
    rows V (piece T f i) ⊆ rows V T := by
  intro b hb
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hb
  obtain ⟨hq,hp⟩ := mem_sigma.mp hz
  obtain ⟨ha,hb⟩ := mem_product.mp hp
  exact mem_image_of_mem row (mem_sigma.mpr ⟨hq,mem_product.mpr
    ⟨(mem_filter.mp ha).1,(mem_filter.mp hb).1⟩⟩)

theorem support_mono {S S' : Finset FactorRow} (he : S ⊆ S') (H : Finset ℤ) (a : ℤ) :
    support (frequencies S H a) S ⊆ support (frequencies S' H a) S' := by
  intro z hz
  obtain ⟨hf,hp⟩ := mem_product.mp hz
  apply mem_product.mpr
  refine ⟨?_,image_mono st he hp⟩
  obtain ⟨hne,hm⟩ := mem_erase.mp hf
  obtain ⟨⟨b,y⟩,hb,hl⟩ := mem_image.mp hm
  exact mem_erase.mpr ⟨hne,mem_image.mpr ⟨(b,y),mem_product.mpr
    ⟨he (mem_product.mp hb).1,(mem_product.mp hb).2⟩,hl⟩⟩

theorem Window.restrict {S S' : Finset FactorRow} {H : Finset ℤ} {a : ℤ} {x N Q R B : ℝ}
    (h : Window S' H a x N Q R B) (he : S ⊆ S') : Window S H a x N Q R B :=
  {h with rows := fun b hb => h.rows b (he hb)}

theorem Candidates.bound (h : Candidates T V U K X k m)
    {P : Finset Triple} {H : Finset ℤ} {a : ℤ} {w : InputWeight} {u : Coef}
    {Y : ℝ} (hp : ∀ z ∈ P, z.2.2 ∈ V)
    (hgap : ∀ T' : Family, Regular T' V U K X → rows V T' ⊆ rows V T →
      ‖weighted P u (innerSum T' H a w)‖ ≤ Y) :
    ‖weighted P u (innerSum T H a w)‖ ≤ (colorCount k m : ℝ)*Y := by
  obtain ⟨f,hf,hr⟩ := h.color
  rw [weighted_pieces hf hp]
  apply (norm_sum_le _ _).trans
  have hb := sum_le_sum (s := range (colorCount k m))
    (fun i _ => hgap _ (hr i) (piece_rows T V f i))
  simpa using hb

end FactorRow
end MaynardReduction
