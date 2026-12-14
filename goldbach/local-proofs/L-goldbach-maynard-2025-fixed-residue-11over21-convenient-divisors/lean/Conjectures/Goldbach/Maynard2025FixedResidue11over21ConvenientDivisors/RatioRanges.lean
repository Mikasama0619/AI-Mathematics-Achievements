import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.SeparatedMass

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

def RowRange (n r t : ℝ) :=
  r + 4*n + 2*t ≤ 1 ∨ 3*r + 2*t ≤ 1 + 2*n

theorem row_range_of_exponents {n q r t : ℝ} (hf : FouvryRange n q r t) (hq : 0 ≤ q)
    (h : n ≤ 1/9 ∨ 2/21 ≤ q ∨ 2*n ≤ 3*q ∨ r + 6*t/7 ≤ 3/7) : RowRange n r t := by
  unfold RowRange
  rcases h with h|h|h|h
  · left
    linarith [hf.collision,hf.pos]
  · by_contra! hn
    linarith [hf.a,hf.pos]
  · left
    linarith [hf.a,hf.pos]
  · by_cases he : r+4*n+2*t ≤ 1
    · exact Or.inl he
    right
    linarith [hf.a,hf.pos]

theorem room_left {i : Block} {R : ℝ} (hr : 0 < R) (hl : scale i.2.1 ≤ R) :
    Room R i := by
  have h₀ : 0 ≤ scale i.2.2.1*√(scale i.2.2.2) := by unfold scale; positivity
  unfold Room
  apply (mul_le_mul_of_nonneg_right hl hr.le).trans
  rw [← sq]
  exact pow_le_pow_left₀ hr.le (le_add_of_nonneg_right h₀) _

theorem room_right {i : Block} {N R : ℝ} (hr : 0 < R)
    (hs : N^2 ≤ 2*scale i.2.2.1) (ht : N^2 ≤ 2*scale i.2.2.2)
    (hl : 8*scale i.2.1*R ≤ N^6) : Room R i := by
  have hs' : 0 < scale i.2.2.1 := by unfold scale; positivity
  have ht' : 0 < scale i.2.2.2 := by unfold scale; positivity
  have hh := mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) hs 2) ht
    (sq_nonneg _) (sq_nonneg _)
  unfold Room
  apply le_trans (b := (scale i.2.2.1*√(scale i.2.2.2))^2)
  · rw [mul_pow,sq_sqrt ht'.le]
    linarith only [hh,hl]
  exact pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left hr.le) _

theorem eventual_room {t : ℝ} (ht : 0 < t) :
    ∀ᶠ x : ℝ in atTop, ∀ {n r : ℝ} {i : Block},
      RowRange n r t →
      scale i.2.1 ≤ 8*(x^r)^2*(x^n)^4*x^t/x →
      (x^n)^2 ≤ 2*scale i.2.2.1 → (x^n)^2 ≤ 2*scale i.2.2.2 →
      Room (x^r) i := by
  filter_upwards [eventually_gt_atTop (1:ℝ),(tendsto_rpow_atTop ht).eventually
    (eventually_ge_atTop 64)] with x hx hconst
  intro n r i he hL hs hb
  have hx₀ : 0 < x := by linarith
  have hR : 0 < x^r := by positivity
  rcases he with he | he
  · apply room_left hR
    apply hL.trans
    rw [div_le_iff₀ hx₀]
    calc
      _ ≤ x^t*(x^r)^2*(x^n)^4*x^t := by
        have h : 8 ≤ x^t := by linarith
        gcongr
      _ ≤ _ := by
        conv_rhs => rhs; rw [← Real.rpow_one x]
        rw [← Real.rpow_mul_natCast hx₀.le,← Real.rpow_mul_natCast hx₀.le,
          ← Real.rpow_add hx₀,← Real.rpow_add hx₀,← Real.rpow_add hx₀,← Real.rpow_add hx₀]
        apply Real.rpow_le_rpow_of_exponent_le hx.le
        push_cast
        linarith
  apply room_right hR hs hb
  have h₁ : 64*(x^r)^3*(x^n)^4*x^t ≤ (x^n)^6*x := by
    apply le_trans (b := x^t*(x^r)^3*(x^n)^4*x^t)
    · gcongr
    conv_rhs => rhs; rw [← Real.rpow_one x]
    rw [← Real.rpow_mul_natCast hx₀.le,← Real.rpow_mul_natCast hx₀.le,
      ← Real.rpow_mul_natCast hx₀.le,← Real.rpow_add hx₀,← Real.rpow_add hx₀,
      ← Real.rpow_add hx₀,← Real.rpow_add hx₀]
    apply Real.rpow_le_rpow_of_exponent_le hx.le
    push_cast
    linarith
  apply le_of_mul_le_mul_right _ hx₀
  linarith only [h₁,mul_le_mul_of_nonneg_right ((le_div_iff₀ hx₀).mp hL) hR.le]

theorem no_rare_rows {t : ℝ} (ht : 0 < t) :
    ∀ᶠ x : ℝ in atTop, ∀ {n q r : ℝ} {i : Block},
      FouvryRange n q r t → 0 ≤ q →
      (n ≤ 1/9 ∨ 2/21 ≤ q ∨ 2*n ≤ 3*q ∨ r + 6*t/7 ≤ 3/7) →
      scale i.2.1 ≤ 8*(x^r)^2*(x^n)^4*x^t/x →
      (x^n)^2 ≤ 2*scale i.2.2.1 → (x^n)^2 ≤ 2*scale i.2.2.2 →
      rareSet (x^r) i = ∅ := by
  filter_upwards [eventual_room ht,eventually_gt_atTop (0:ℝ)] with x hu hx
  intro n q r i hf hq he hL hs hb
  exact rare_empty (by positivity) (hu (row_range_of_exponents hf hq he) hL hs hb)

theorem pair_apart {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ {n q r : ℝ} {i : Block},
      FouvryRange n q r t → 0 ≤ q → 1/2-t ≤ q+r →
      RowRange n r t →
      scale i.2.1 ≤ 8*(x^r)^2*(x^n)^4*x^t/x →
      (x^n)^2 ≤ 2*scale i.2.2.1 → scale i.2.2.1 ≤ (2*x^n)^2 →
      (x^n)^2 ≤ 2*scale i.2.2.2 → scale i.2.2.2 ≤ (2*x^n)^2 →
      (∑ p ∈ productPairs i, (pairCorrelation (x^r) p.1 p.2 i.2.1).re) ≤
        C*x^(t/2)*tileCost (x^r) (x^r) i + 2*farMass i (x^r) (x^(t/32)) (proximity x t) := by
  obtain ⟨C,hC,h⟩ := critical_separated ht
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventual_room ht,eventually_gt_atTop (1:ℝ),
    (tendsto_rpow_atTop ht).eventually (eventually_ge_atTop 4)] with x hu hr hx h₄
  intro n q r i hf hq hqr he hL hs hs' hb hb'
  have hx' : 0 < x := by linarith
  have hroom := hr he hL hs hb
  have hh := hu hf hq hqr hL hs hs' hb hb'
  rw [rareKernel,rare_empty (by positivity : 0 < x^r) hroom,sum_empty,zero_add] at hh
  have hn : 4 ≤ x^n := h₄.trans
    (Real.rpow_le_rpow_of_exponent_le hx.le (by linarith [hf.short]))
  have hj : 2 ≤ i.2.2.2 := by
    by_contra! h₁
    have hs₁ : scale i.2.2.2 ≤ (2:ℝ)^2 := pow_le_pow_right₀ (by norm_num) h₁.le
    nlinarith
  rw [← correlation_eq (by positivity : 0 < x^r) hj]
  apply le_trans _ hh
  unfold correlation rectMass
  apply sum_le_sum
  rintro ⟨l,s,b⟩ _
  rw [smooth_sum,diagonal_identity]
  exact le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)

end FactorRow
end MaynardReduction
