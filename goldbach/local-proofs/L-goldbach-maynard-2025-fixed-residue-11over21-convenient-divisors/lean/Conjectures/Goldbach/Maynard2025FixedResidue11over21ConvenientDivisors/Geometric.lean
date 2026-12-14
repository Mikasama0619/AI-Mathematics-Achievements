import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.Correlation

namespace MaynardReduction
namespace FactorRow
open Finset

theorem band_sum (i : ℕ) (f : ℤ → ℂ) :
    ∑ l ∈ band i, f l = ∑ j ∈ range (2^i), f ((2:ℤ)^i+j) := by
  symm
  apply sum_bij (fun (j : ℕ) _ => (2:ℤ)^i+j)
  · intro j hj
    rw [band,mem_Ico,pow_succ]
    have h : (j : ℤ) < 2^i := by exact_mod_cast mem_range.mp hj
    omega
  · intro j _ k _ he
    omega
  · intro l hl
    obtain ⟨ha,hb⟩ := mem_Ico.mp hl
    rw [pow_succ] at hb
    refine ⟨(l-2^i).toNat,mem_range.mpr ?_,?_⟩
    · have ht : ((l-2^i).toNat : ℤ) < 2^i := by omega
      exact_mod_cast ht
    · omega
  · intros; rfl

noncomputable def ratio (s t : ℤ) (p q : ℤ × ℤ) := root s t p / root s t q

noncomputable def geometric (z : ℂ) (M : ℕ) := z^M * ((z^M-1)/(z-1))

theorem geom_band (z : ℂ) (M : ℕ) (hz : z ≠ 1) :
    (∑ j ∈ range M, z^(M+j)) = geometric z M := by
  simp only [pow_add,← mul_sum,geometric]
  rw [← geom_sum_mul z M,mul_div_cancel_right₀ _ (sub_ne_zero.mpr hz)]

theorem ratio_ne {R : ℝ} {s t : ℤ} (hr : 0 < R) (ht : 3 ≤ t) {p q : ℤ × ℤ}
    (hp : p ∈ atoms R s t) (hq : q ∈ (atoms R s t).erase p) : ratio s t p q ≠ 1 := by
  have hu : ‖root s t q‖ = 1 := exponential_norm _ _ _
  have hn : root s t q ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  intro he
  obtain ⟨hne,hq⟩ := mem_erase.mp hq
  exact hne (root_injective hr ht hp hq ((div_eq_one_iff_eq hn).mp he)).symm

theorem summand_nat {R : ℝ} {s t : ℤ} (hr : 0 < R) (ht : 0 < t) {p : ℤ × ℤ}
    (hp : p ∈ atoms R s t) (l : ℕ) :
    summand R l s t p = smoothG R p.1 p.2 * (root s t p)^l := by
  have hc := box_pos hr (mem_product.mp (mem_filter.mp hp).1).1
  let _ : NeZero (t*p.1).natAbs := ⟨Int.natAbs_ne_zero.mpr (mul_pos ht hc).ne'⟩
  rw [summand,exp_nat,root]

theorem pair_band {R : ℝ} {s t : ℤ} (hr : 0 < R) (ht : 3 ≤ t) {p q : ℤ × ℤ}
    (hp : p ∈ atoms R s t) (hq : q ∈ (atoms R s t).erase p) (i : ℕ) :
    ∑ l ∈ band i, summand R l s t p * star (summand R l s t q) =
      (smoothG R p.1 p.2 : ℂ) * (smoothG R q.1 q.2 : ℂ) *
        geometric (ratio s t p q) (2^i) := by
  rw [band_sum,← geom_band _ _ (ratio_ne hr ht hp hq),mul_sum]
  apply sum_congr rfl
  intro j _
  have hu : ‖root s t q‖ = 1 := exponential_norm _ _ _
  have he : (2:ℤ)^i + j = ((2^i+j : ℕ) : ℤ) := by push_cast; rfl
  rw [he,summand_nat hr (by omega : 0 < t) hp,summand_nat hr (by omega : 0 < t)
    (mem_erase.mp hq).2,star_mul,star_pow,ratio,div_eq_mul_inv,Complex.inv_eq_conj hu]
  simp only [Complex.star_def,Complex.conj_ofReal,mul_pow]
  ring

noncomputable def pairCorrelation (R : ℝ) (s t : ℤ) (i : ℕ) :=
  ∑ p ∈ atoms R s t, ∑ q ∈ (atoms R s t).erase p,
    (smoothG R p.1 p.2 : ℂ) * (smoothG R q.1 q.2 : ℂ) *
      geometric (ratio s t p q) (2^i)

theorem exact_correlation {R : ℝ} {s t : ℤ} (hr : 0 < R) (ht : 3 ≤ t) (i : ℕ) :
    ∑ l ∈ band i, crossSum (atoms R s t) (summand R l s t) =
      pairCorrelation R s t i := by
  unfold crossSum pairCorrelation
  rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  rw [sum_comm]
  exact sum_congr rfl fun _ hq => pair_band hr ht hp hq i

def productPairs (i : Block) :=
  (band i.2.2.1 ×ˢ band i.2.2.2).filter (fun p => IsCoprime p.1 p.2)

theorem rectangle_eq (i : Block) :
    rectangle i = band i.2.1 ×ˢ productPairs i := by
  ext
  simp only [rectangle,productPairs,mem_filter,mem_product]
  tauto

theorem correlation_eq {R : ℝ} (hr : 0 < R) {i : Block} (ht : 2 ≤ i.2.2.2) :
    correlation R i =
      ∑ p ∈ productPairs i, (pairCorrelation R p.1 p.2 i.2.1).re := by
  rw [correlation,rectangle_eq,sum_product,sum_comm]
  apply sum_congr rfl
  intro p hp
  have hh : 3 ≤ p.2 := le_trans (by norm_num : (3:ℤ) ≤ 2^2)
    ((pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 2) ht).trans
      (mem_Ico.mp (mem_product.mp (mem_filter.mp hp).1).2).1)
  rw [← exact_correlation hr hh,Complex.re_sum]

def PairBound (x N R t J : ℝ) : Prop :=
  ∀ i : Block, scale i.2.1 ≤ 8*R^2*N^4*x^t/x →
    N^2 ≤ 2*scale i.2.2.1 → scale i.2.2.1 ≤ (2*N)^2 →
    N^2 ≤ 2*scale i.2.2.2 → scale i.2.2.2 ≤ (2*N)^2 →
    scale i.2.2.1*scale i.2.2.2 + scale i.2.1 < scale i.2.2.2*R^2 →
    (∑ p ∈ productPairs i, (pairCorrelation R p.1 p.2 i.2.1).re) ≤
      J*x^(t/2)*tileCost R R i

theorem PairBound.critical {x N R t J : ℝ} (h : PairBound x N R t J)
    (hx : 1 ≤ x) (hn : 4 ≤ N) (hr : 2 ≤ R) (ht : 0 < t) :
    CriticalEstimate x N R t (4+J) := by
  intro i hl hs hs' hu hu' hgap
  have hbig : 2 ≤ i.2.2.2 := by
    by_contra! he
    have hsm : scale i.2.2.2 ≤ (2:ℝ)^2 :=
      pow_le_pow_right₀ (by norm_num) he.le
    nlinarith
  have hsum := h i hl hs hs' hu hu' hgap
  rw [← correlation_eq (by linarith : 0 < R) hbig] at hsum
  have hest := correlation_suffices hr i hsum
  have hp : 1 ≤ x^(t/2) := Real.one_le_rpow hx (by positivity)
  have hc := cost_nonneg (by linarith : 0 ≤ R) (by linarith : 0 ≤ R) i
  intro b hb
  apply (hest b hb).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by linarith only [hp] : 4+J*x^(t/2) ≤ (4+J)*x^(t/2)) hc)
    (sum_nonneg fun _ _ => sq_nonneg _)

end FactorRow
end MaynardReduction
