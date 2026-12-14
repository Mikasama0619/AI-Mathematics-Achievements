import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.Linarith

namespace MaynardReduction
open Finset

theorem scales {δ η u v : ℝ} (hη : 0 < η)
    (hl : 2*δ + η/2 ≤ u)
    (hu : u ≤ min (1/10 - 7*δ/5 - η) (1/2 - 19*δ - η))
    (hv : u + v ≤ 1/2 + δ) :
    let ε := η/400
    0 < ε ∧ u + 2*v < 1 - 100*ε ∧ 12*u + 7*v < 4 - 100*ε ∧
      20*u + 19*v < 10 - 100*ε := by
  obtain ⟨ha,hb⟩ := le_min_iff.mp hu
  dsimp
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem factor_majorant (S : Finset ℕ) (F : Finset (ℕ × ℕ)) (w : ℕ → ℝ)
    (hw : ∀ q, 0 ≤ w q)
    (hc : ∀ q ∈ S, ∃ d ∈ q.divisors, (d,q/d) ∈ F) :
    ∑ q ∈ S, w q ≤ ∑ p ∈ F, w (p.1*p.2) := by
  classical
  let f : ℕ × ℕ → ℕ := fun p => p.1*p.2
  have hs : S ⊆ F.image f := by
    intro q hq
    obtain ⟨d,hd,hm⟩ := hc q hq
    exact mem_image.mpr ⟨(d,q/d),hm,Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1⟩
  refine (sum_le_sum_of_subset_of_nonneg hs (fun q _ _ => hw q)).trans ?_
  exact sum_image_le_of_nonneg (g := f) (fun q _ => hw q)

theorem rough_margin {δ : ℝ} (hd : δ < 1/55) :
    (4 + 1/1000 : ℝ) * (2 + 1/200) <
      (88/5) * (499/1000 - (2+1/200)*δ) := by
  linarith

theorem budget (I E : Finset ℕ) (δ Q T : ℝ) (w : ℕ → ℝ)
    (ht : 0 < T) (hw : ∀ q ∈ I, 0 ≤ w q)
    (he : (E.card : ℝ) ≤ (88/5)*δ*Q)
    (hs : ∑ q ∈ I \ E, w q ≤ (2/5)*δ*Q*T) :
    ∃ B ⊆ I, (B.card : ℝ) ≤ 18*δ*Q ∧ ∀ q ∈ I, q ∉ B → w q ≤ T := by
  let H := (I \ E).filter fun q => T < w q
  have hb : (H.card : ℝ)*T ≤ (2/5)*δ*Q*T := by
    calc
      _ = ∑ _q ∈ H, T := by simp
      _ ≤ ∑ q ∈ H, w q := sum_le_sum fun _ h => (mem_filter.mp h).2.le
      _ ≤ _ := (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun q h _ => hw q (mem_sdiff.mp h).1)).trans hs
  refine ⟨I ∩ E ∪ H, union_subset inter_subset_left
    (Subset.trans (filter_subset _ _) sdiff_subset), ?_, ?_⟩
  · have hcard : ((I ∩ E ∪ H).card : ℝ) ≤ (E.card : ℝ) + H.card := by
      exact_mod_cast (card_union_le (I ∩ E) H).trans
        (Nat.add_le_add_right (card_le_card inter_subset_right) _)
    linarith [le_of_mul_le_mul_right hb ht]
  · intro q hq h
    by_contra! htq
    apply h
    by_cases heq : q ∈ E
    · exact mem_union_left _ (mem_inter.mpr ⟨hq,heq⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hq,heq⟩,htq⟩)

end MaynardReduction
