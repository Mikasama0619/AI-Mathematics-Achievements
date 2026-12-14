import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.Square

namespace MaynardReduction
namespace FactorRow
open Finset Real

abbrev Triple := ℤ × ℤ × ℤ
abbrev Coef := Triple → ℂ

noncomputable def innerSum (T : Family) (H : Finset ℤ) (a : ℤ)
    (w : InputWeight) (p : Triple) : ℂ :=
  ∑ z ∈ T p.2.2, wave H w a p.1 p.2.1 p.2.2 z

noncomputable def weighted (P : Finset Triple) (u f : Coef) :=
  ∑ p ∈ P, u p * f p

theorem weighted_cs (P : Finset Triple) (u f : Coef) :
    ‖weighted P u f‖^2 ≤ (∑ p ∈ P, ‖u p‖^2) * (∑ p ∈ P, ‖f p‖^2) := by
  have h := norm_sum_le P (fun p => u p * f p)
  simp only [norm_mul] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (sum_mul_sq_le_sq_mul_sq P (fun p => ‖u p‖) (fun p => ‖f p‖))

theorem smooth_majorant {T : Family} {H V C D : Finset ℤ} {a : ℤ} {w : InputWeight}
    {P : Finset Triple} {G : ℤ → ℤ → ℝ}
    (hp : P ⊆ C ×ˢ D ×ˢ V) (hg : ∀ c ∈ C, ∀ d ∈ D, 0 ≤ G c d)
    (hm : ∀ p ∈ P, 1 ≤ G p.1 p.2.1) :
    ∑ p ∈ P, ‖innerSum T H a w p‖^2 ≤
      ‖squareSum T V H C D a w (fun c d => G c d)‖ := by
  let F := fun p : Triple => G p.1 p.2.1 * ‖innerSum T H a w p‖^2
  have ht : squareSum T V H C D a w (fun c d => G c d) =
      ((∑ p ∈ C ×ˢ D ×ˢ V, F p : ℝ) : ℂ) := by
    simp only [squareSum,F,innerSum,sum_product,mul_sum,Complex.ofReal_sum,Complex.ofReal_mul]
  rw [ht,Complex.norm_real,Real.norm_eq_abs]
  apply le_trans _ (le_abs_self _)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f := F) hp ?_)
  · exact sum_le_sum fun p h => le_mul_of_one_le_left (sq_nonneg _) (hm p h)
  intro p hh _
  obtain ⟨hc,hdv⟩ := mem_product.mp hh
  exact mul_nonneg (hg _ hc _ (mem_product.mp hdv).1) (sq_nonneg _)

theorem outer_norm {Q R : ℝ} {V C D : Finset ℤ} {P : Finset Triple} {u : Coef}
    (hq : 0 < Q) (hr : 0 < R) (hp : P ⊆ C ×ˢ D ×ˢ V)
    (hc : (C.card : ℝ) ≤ 2*R) (hd : (D.card : ℝ) ≤ 2*R)
    (hv : (V.card : ℝ) ≤ 4*Q) (hu : ∀ p ∈ P, ‖u p‖ ≤ 1/(Q*R^2)) :
    ∑ p ∈ P, ‖u p‖^2 ≤ 16/(Q*R^2) := by
  have ht : (P.card : ℝ) ≤ 2*R*(2*R*(4*Q)) := by
    apply le_trans (Nat.cast_le.mpr (card_le_card hp))
    simp only [card_product,Nat.cast_mul]
    gcongr
  calc
    _ ≤ ∑ _p ∈ P, (1/(Q*R^2))^2 :=
      sum_le_sum fun p h => pow_le_pow_left₀ (norm_nonneg _) (hu p h) 2
    _ = (P.card : ℝ)*(1/(Q*R^2))^2 := by simp
    _ ≤ 2*R*(2*R*(4*Q))*(1/(Q*R^2))^2 := by gcongr
    _ = _ := by field_simp; ring


theorem outer_estimate {T : Family} {H V C D : Finset ℤ} {a : ℤ} {w : InputWeight}
    {P : Finset Triple} {G : ℤ → ℤ → ℝ} {u : Coef} {A Q R N B : ℝ}
    (hA : 0 < A) (hq : 0 < Q) (hr : 0 < R) (hb : 0 < B)
    (hp : P ⊆ C ×ˢ D ×ˢ V) (hg : ∀ c ∈ C, ∀ d ∈ D, 0 ≤ G c d)
    (hm : ∀ p ∈ P, 1 ≤ G p.1 p.2.1)
    (hc : (C.card : ℝ) ≤ 2*R) (hd : (D.card : ℝ) ≤ 2*R)
    (hv : (V.card : ℝ) ≤ 4*Q) (hu : ∀ p ∈ P, ‖u p‖ ≤ 1/(Q*R^2))
    (hs : ‖squareSum T V H C D a w (fun c d => G c d)‖ ≤ A * target N Q R B) :
    ‖weighted P u (innerSum T H a w)‖ ≤ 4*√A*N^2/(Q*B^2) := by
  have he := (smooth_majorant hp hg hm).trans hs
  have hf := (weighted_cs P u (innerSum T H a w)).trans
    (mul_le_mul (outer_norm hq hr hp hc hd hv hu) he
      (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  have ht : 16/(Q*R^2)*(A*target N Q R B) = (4*√A*N^2/(Q*B^2))^2 := by
    unfold target
    rw [div_pow (4*√A*N^2),mul_pow (4*√A),mul_pow 4,Real.sq_sqrt hA.le]
    field_simp
    ring
  rw [ht] at hf
  exact le_of_sq_le_sq hf (by positivity)


/-- Estimate before the outer Cauchy step with the kernel moment isolated. -/
theorem weighted_bound (hdiv : DivisorInput) {t : ℝ} (ht : 0 < t) :
    ∃ A : ℝ, 0 < A ∧ ∀ {X : ℕ} {x n q r : ℝ}
      {L H U K V C D : Finset ℤ} {a : ℤ} {T : Family} {w : InputWeight}
      {G : ℤ → ℤ → ℝ} {P : Finset Triple} {u : Coef},
      1 < x → 2 ≤ X → (X : ℝ) ≤ x → FouvryRange n q r t →
      CardRanges H U K V x (x^n) (x^q) (x^r) (x^t) →
      a ≠ 0 → Regular T V U K X → (∀ c ∈ C, 0 < c) →
      (∀ b ∈ rows V T, ∀ h ∈ H ×ˢ H, phase a b h ∈ insert 0 L) →
      (∀ h ∈ H, h.natAbs ≤ X) → H.card ≤ U.card*K.card →
      (0 : ℤ) ∉ H → (0 : ℤ) ∉ L → (∀ i j k : ℤ, ∀ h ∈ H, ‖w i j k h‖ ≤ 1) →
      (∀ c ∈ C, ∀ d ∈ D, 0 ≤ G c d ∧ G c d ≤ 1) →
      (C.card : ℝ) ≤ 2*x^r → (D.card : ℝ) ≤ 2*x^r →
      P ⊆ C ×ˢ D ×ˢ V → (∀ p ∈ P, 1 ≤ G p.1 p.2.1) →
      (∀ p ∈ P, ‖u p‖ ≤ 1/(x^q*(x^r)^2)) →
      (mass L (rows V T) (kloosterman C D (fun c d => G c d)) ≤
        (x^t)^3 * sizeBound x (x^n) (x^r) ∨
        8 * (L.card : ℝ) * ((rows V T).image st).card * (x^r)^2 ≤ (x^n)^8) →
      ‖weighted P u (innerSum T H a w)‖ ≤ A*(x^n)^2/(x^q*(x^t)^2) := by
  obtain ⟨A,hA,h⟩ := square_bound hdiv ht
  refine ⟨4*√A,by positivity,?_⟩
  intro X x n q r L H U K V C D a T w G P u hx hX hXx hf hc ha hreg hp hcover hh hsmall hn hl hw hG hC hD hP hm hu hcase
  have hx' : 0 < x := by linarith
  apply outer_estimate hA (by positivity) (by positivity) (by positivity) hP
    (fun c hc d hd => (hG c hc d hd).1) hm hC hD hc.modulus hu
  apply h hx hX hXx hf hc ha hreg hp hcover hh hsmall hn hl hw _ hC hD hcase
  intro c hc d hd
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hG c hc d hd).1]
  exact (hG c hc d hd).2

end FactorRow

end MaynardReduction
