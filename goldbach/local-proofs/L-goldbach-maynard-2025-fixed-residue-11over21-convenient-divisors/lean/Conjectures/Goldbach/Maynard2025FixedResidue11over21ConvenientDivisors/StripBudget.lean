import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PrimitiveStrip

namespace MaynardReduction
namespace FactorRow
open Finset Real

noncomputable def width (R : ℝ) (i : Block) :=
  ⌊(scale i.2.2.1*scale i.2.2.2 + R*√(scale i.2.2.2))/scale i.2.1⌋₊

theorem width_cost {R : ℝ} (hr : 0 ≤ R) (i : Block) :
    ((rectangle i).card : ℝ) * (2*R)^2 * width R i ≤ 4*tileCost R R i := by
  let S := scale i.2.2.1
  let T := scale i.2.2.2
  let L := scale i.2.1
  have hs : 0 < S := by unfold S scale; positivity
  have ht : 0 < T := by unfold T scale; positivity
  have hl : 0 < L := by unfold L scale; positivity
  have hc : ((rectangle i).card : ℝ) ≤ L*(S*T) := by
    unfold rectangle
    apply le_trans (Nat.cast_le.mpr (card_filter_le _ _))
    simp only [card_product,Nat.cast_mul,band_card]
    exact le_rfl
  have hw : (width R i : ℝ) ≤ (S*T+R*√T)/L := Nat.floor_le (by positivity)
  have h1 : R*T*(S*T)*(R*S) ≤ R*T*(S*T+L)*(R+R*S) := by
    have h₁ : S*T ≤ S*T+L := le_add_of_nonneg_right hl.le
    have h₂ : R*S ≤ R+R*S := le_add_of_nonneg_left hr
    gcongr
  have h2 : S*√T ≤ √((S*T+L)*S) := by
    apply le_sqrt_of_sq_le
    rw [mul_pow,sq_sqrt ht.le]
    nlinarith [mul_nonneg hl.le hs.le]
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ R^2*R*T by positivity)
  calc
    _ ≤ L*(S*T)*(2*R)^2*((S*T+R*√T)/L) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_right hc (sq_nonneg _)) hw
        (by positivity) (by positivity)
    _ = 4*(R*T*(S*T)*(R*S) + R^2*R*T*(S*√T)) := by field_simp; ring
    _ ≤ 4*spectralSize R R S T L := by
      unfold spectralSize
      exact mul_le_mul_of_nonneg_left ((add_le_add h1 h3).trans
        (le_add_of_nonneg_right (by positivity))) (by norm_num)

noncomputable def localPart (R : ℝ) (i : Block) (B : Finset Node → Node → Finset Node) :=
  ∑ z ∈ rectangle i, (restrictedSum (atoms R z.2.1 z.2.2) (B (atoms R z.2.1 z.2.2))
    (summand R z.1 z.2.1 z.2.2)).re

theorem partial_cost {R : ℝ} (hr : 2 ≤ R) (i : Block)
    (B : Finset Node → Node → Finset Node) {D : ℕ}
    (hb : ∀ s t : ℤ, ∀ p ∈ atoms R s t, (B (atoms R s t) p).card ≤ D) :
    |localPart R i B| ≤ (rectangle i).card * (2*R)^2 * D := by
  unfold localPart
  apply (abs_sum_le_sum_abs _ _).trans
  rw [mul_assoc,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro z _
  exact (Complex.abs_re_le_norm _).trans ((restricted_le (summand_unit _ _ _ _) (hb _ _)).trans
    (mul_le_mul_of_nonneg_right (atom_count hr _ _) (by positivity)))

theorem strip_budget {R : ℝ} (hr : 2 ≤ R) (i : Block) :
    |localPart R i (fun A => strip A (width R i))| ≤ 48*tileCost R R i := by
  have hr' : 0 < R := by linarith
  apply (partial_cost hr i _ (D := (2*width R i+1)*4)
    (fun _ _ _ hp => strip_count hr' hp _)).trans
  push_cast
  linarith only [width_cost hr'.le i,diagonal_cost hr'.le i]

theorem mass_partition (R : ℝ) (i : Block) (D : ℕ) :
    rectMass i (smoothKernel R) =
      localPart R i (fun A => strip A D) + localPart R i (fun A => outside A D) := by
  unfold rectMass localPart
  rw [← sum_add_distrib]
  apply sum_congr rfl
  rintro ⟨l,s,t⟩ _
  rw [smooth_sum]
  exact strip_identity _ _ _

open Filter

theorem width_growth {t : ℝ} (ht : 0 < t) :
    ∀ᶠ x : ℝ in atTop, ∀ {n q r : ℝ} {i : Block},
      FouvryRange n q r t → 0 ≤ q →
      scale i.2.1 ≤ 8*(x^r)^2*(x^n)^4*x^t/x →
      (x^n)^2 ≤ 2*scale i.2.2.2 →
      x^(2*t) ≤ (width (x^r) i : ℝ) := by
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (tendsto_rpow_atTop (show 0 < t/2 by positivity)).eventually (eventually_ge_atTop 32)]
    with x hx hconst
  intro n q r i hf hq hl hu
  have hx' : 0 < x := by linarith
  have he : r+3*n+7*t/2 ≤ 1 := by linarith [hf.b,hf.small]
  have hpow : 32*x^(2*t)*x^r*(x^n)^3*x^t ≤ x := by
    calc
      _ ≤ x^(t/2)*x^(2*t)*x^r*(x^n)^3*x^t := by gcongr
      _ ≤ x := by
        rw [← Real.rpow_mul_natCast hx'.le,← Real.rpow_add hx',← Real.rpow_add hx',
          ← Real.rpow_add hx',← Real.rpow_add hx']
        apply le_trans _ (Real.rpow_one x).le
        apply Real.rpow_le_rpow_of_exponent_le hx.le
        push_cast
        linarith only [he]
  have hT : 0 ≤ scale i.2.2.2 := by unfold scale; positivity
  have hS : 0 ≤ scale i.2.2.1 := by unfold scale; positivity
  have hL : 0 < scale i.2.1 := by unfold scale; positivity
  have hn : x^n/2 ≤ √(scale i.2.2.2) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith
  have hv : x^(2*t)+1 ≤ (scale i.2.2.1*scale i.2.2.2+
      x^r*√(scale i.2.2.2))/scale i.2.1 := by
    apply (le_div_iff₀ hL).mpr
    have hone : 1 ≤ x^(2*t) := Real.one_le_rpow hx.le (by positivity)
    calc
      _ ≤ (2*x^(2*t))*(8*(x^r)^2*(x^n)^4*x^t/x) :=
        mul_le_mul (by linarith) hl hL.le (by positivity)
      _ ≤ x^r*(x^n/2) := by
        rw [← mul_div_assoc]
        apply (div_le_iff₀ hx').mpr
        linarith only [mul_le_mul_of_nonneg_right hpow (by positivity : 0 ≤ x^r*x^n)]
      _ ≤ _ := (mul_le_mul_of_nonneg_left hn (by positivity)).trans
        (le_add_of_nonneg_left (by positivity))
  unfold width
  linarith only [hv,Nat.lt_floor_add_one
    ((scale i.2.2.1*scale i.2.2.2+x^r*√(scale i.2.2.2))/scale i.2.1)]

end FactorRow
end MaynardReduction
