import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.ChargedEnergy

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

noncomputable def chargeCap (x N R B : ℝ) := √(8*R*N^4*B/x)

theorem cap_coeff {t : ℝ} (ht : 0 < t) :
    ∀ᶠ x : ℝ in atTop, ∀ {n q r : ℝ}, FouvryRange n q r t → 0 ≤ q →
      chargeCap x (x^n) (x^r) (x^t) * (signed (x^q*(x^r)^2*x^n*x^t/x)).card ≤
        ((positives (2*x^n)).card:ℝ)*(signed (x^n/x^q)).card := by
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (tendsto_rpow_atTop ht).eventually (eventually_ge_atTop 32)] with x hx hconst
  intro n q r hf hq
  have hx' : 0 < x := by linarith
  have hN := Real.one_le_rpow hx.le (show 0 ≤ n by linarith [hf.short])
  have hnq : 1 ≤ x^n/x^q := (one_le_div (by positivity)).mpr
    (Real.rpow_le_rpow_of_exponent_le hx.le (by linarith [hf.short]))
  have hpow : 32*(x^q)^4*(x^r)^5*(x^n)^2*(x^t)^3 ≤ x^3 := by
    apply le_trans (b := x^t*(x^q)^4*(x^r)^5*(x^n)^2*(x^t)^3)
    · gcongr
    rw [← Real.rpow_mul_natCast hx'.le,← Real.rpow_mul_natCast hx'.le,
      ← Real.rpow_mul_natCast hx'.le,← Real.rpow_mul_natCast hx'.le,
      ← Real.rpow_add hx',← Real.rpow_add hx',← Real.rpow_add hx',← Real.rpow_add hx',
      ← Real.rpow_natCast x 3]
    apply Real.rpow_le_rpow_of_exponent_le hx.le
    push_cast
    linarith only [hf.d,hf.level,ht,hf.short,hq]
  rw [signed_card,pos_card,signed_card]
  push_cast
  have hU : x^n ≤ (⌊2*x^n⌋₊:ℝ) := by linarith [Nat.lt_floor_add_one (2*x^n)]
  have hK : x^n/x^q ≤ 2*(⌊x^n/x^q⌋₊:ℝ) := by
    have h₁ : 1 ≤ ⌊x^n/x^q⌋₊ := Nat.le_floor (by simpa using hnq)
    have h₂ : (1:ℝ) ≤ ⌊x^n/x^q⌋₊ := by exact_mod_cast h₁
    linarith [Nat.lt_floor_add_one (x^n/x^q)]
  apply le_trans _ (mul_le_mul hU hK (by positivity) (by positivity))
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Nat.floor_le
    (by positivity : 0 ≤ x^q*(x^r)^2*x^n*x^t/x)) (by positivity))
    (Real.sqrt_nonneg _)).trans
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  field_simp
  linarith only [hpow]

theorem cap_content {t : ℝ} (ht : 0 < t) :
    ∀ᶠ x : ℝ in atTop, ∀ {n q r : ℝ} {i : Block},
      FouvryRange n q r t → 0 ≤ q → (x^n)^2 ≤ 2*scale i.2.2.2 →
      ∀ z ∈ rareSet (x^r) i,
        (chargeCap x (x^n) (x^r) (x^t))^2 ≤ (content (z.1,z.2.1):ℝ) := by
  classical
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (tendsto_rpow_atTop ht).eventually (eventually_ge_atTop 16)] with x hx hconst
  intro n q r i hf hq hb z hz
  have hx' : 0 < x := by linarith
  have hpow : 16*x^r*(x^n)^3*x^t ≤ x := by
    apply le_trans (b := x^t*x^r*(x^n)^3*x^t)
    · gcongr
    rw [← Real.rpow_mul_natCast hx'.le,← Real.rpow_add hx',← Real.rpow_add hx',
      ← Real.rpow_add hx']
    apply le_trans _ (Real.rpow_one x).le
    apply Real.rpow_le_rpow_of_exponent_le hx.le
    push_cast
    linarith [hf.a]
  have h₁ : x^n/2 ≤ √(scale i.2.2.2) := by apply le_sqrt_of_sq_le; nlinarith
  have h₂ := not_le.mp (mt Or.inl (show ¬ GoodRatio (x^r) (scale i.2.1) (scale i.2.2.1)
    (scale i.2.2.2) (z.1,z.2.1) from (mem_filter.mp hz).2))
  unfold chargeCap
  rw [Real.sq_sqrt (by positivity)]
  apply le_trans _ h₂.le
  refine le_trans (le_trans ?_ h₁) ?_
  · rw [div_le_iff₀ hx']
    linarith only [mul_le_mul_of_nonneg_right hpow (by positivity : 0 ≤ x^n)]
  apply (le_div_iff₀ (by positivity : 0 < x^r)).mpr
  rw [mul_comm]
  unfold scale
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))

theorem cap_length {x N R B L : ℝ} (hx : 0 < x) (hN : 0 < N)
    (hR : 0 < R) (hB : 0 < B) (hl : L ≤ 8*R^2*N^4*B/x) :
    L ≤ (chargeCap x N R B)^2*R := by
  rw [chargeCap,Real.sq_sqrt (by positivity)]
  exact hl.trans (le_of_eq (by ring))

theorem cap_or_empty {R W : ℝ} {i : Block} (hr : 0 < R) (hw : 0 ≤ W)
    (hl : scale i.2.1 ≤ W^2*R) : 1 ≤ W ∨ rareSet R i = ∅ := by
  by_cases h : 1 ≤ W
  · exact Or.inl h
  right
  exact rare_empty hr (room_left hr (hl.trans (mul_le_of_le_one_left hr.le (by nlinarith))))

end FactorRow
end MaynardReduction
