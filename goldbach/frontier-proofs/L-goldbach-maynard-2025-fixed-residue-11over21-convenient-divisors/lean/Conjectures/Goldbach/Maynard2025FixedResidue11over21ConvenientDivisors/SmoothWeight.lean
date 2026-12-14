import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.Physical
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

namespace MaynardReduction
namespace FactorRow
open Real Finset
open scoped ContDiff

noncomputable def bump (x : ℝ) :=
  smoothTransition (4*x-3) * smoothTransition (9-4*x)

theorem bump_smooth : ContDiff ℝ ∞ bump := by
  unfold bump
  fun_prop

theorem bump_unit {x : ℝ} (hx : 1 ≤ x) (hy : x ≤ 2) : bump x = 1 := by
  unfold bump
  rw [smoothTransition.one_of_one_le (by linarith : 1 ≤ 4*x-3),
      smoothTransition.one_of_one_le (by linarith : 1 ≤ 9-4*x),one_mul]

theorem bump_support {x : ℝ} (h : bump x ≠ 0) : 3/4 < x ∧ x < 9/4 := by
  constructor
  · by_contra! hn
    exact h (by rw [bump,smoothTransition.zero_of_nonpos (by linarith : 4*x-3 ≤ 0),zero_mul])
  · by_contra! hn
    exact h (by rw [bump,smoothTransition.zero_of_nonpos (by linarith : 9-4*x ≤ 0),mul_zero])

theorem bump_bounds (x : ℝ) : 0 ≤ bump x ∧ bump x ≤ 1 :=
  ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
    (mul_le_of_le_one_left (smoothTransition.nonneg _) (smoothTransition.le_one _)).trans
      (smoothTransition.le_one _)⟩

noncomputable def smoothPair (z : ℝ × ℝ) := bump z.1 * bump z.2

theorem pair_smooth : ContDiff ℝ ∞ smoothPair :=
  (bump_smooth.comp contDiff_fst).mul (bump_smooth.comp contDiff_snd)

theorem pair_support : Function.support smoothPair ⊆
    Set.Icc (1/2 : ℝ) (5/2) ×ˢ Set.Icc (1/2 : ℝ) (5/2) := by
  intro z hz
  have hn : bump z.1 * bump z.2 ≠ 0 := hz
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hn
  obtain ⟨hx,hy⟩ := bump_support ha
  obtain ⟨hu,hv⟩ := bump_support hb
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

noncomputable def smoothBox (R : ℝ) : Finset ℤ := Icc ⌈3*R/4⌉ ⌊9*R/4⌋
noncomputable def smoothG (R : ℝ) (c d : ℤ) := smoothPair (c/R,d/R)

theorem box_mem {R : ℝ} {c : ℤ} :
    c ∈ smoothBox R ↔ 3*R/4 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 9*R/4 := by
  rw [smoothBox,mem_Icc,Int.ceil_le,Int.le_floor]

theorem box_card {R : ℝ} (hr : 2 ≤ R) : ((smoothBox R).card : ℝ) ≤ 2*R := by
  rw [smoothBox,Int.card_Icc]
  by_cases h : 0 ≤ ⌊9*R/4⌋ + 1 - ⌈3*R/4⌉
  · rw [← Int.cast_natCast,Int.toNat_of_nonneg h]
    push_cast
    linarith [Int.floor_le (9*R/4),Int.le_ceil (3*R/4)]
  · rw [Int.toNat_of_nonpos (by omega)]
    simp
    linarith

theorem box_pos {R : ℝ} (hr : 0 < R) {c : ℤ} (hc : c ∈ smoothBox R) : 0 < c := by
  have h := (box_mem.mp hc).1
  exact_mod_cast (show (0:ℝ) < c by linarith)

def central (R : ℝ) (c : ℤ) : Prop := R ≤ (c : ℝ) ∧ (c : ℝ) ≤ 2*R

theorem central_mem {R : ℝ} (hr : 0 < R) {c : ℤ} (hc : central R c) :
    c ∈ smoothBox R := by
  obtain ⟨hx,hy⟩ := hc
  exact box_mem.mpr ⟨by linarith,by linarith⟩

theorem central_one {R : ℝ} (hr : 0 < R) {c : ℤ} (hc : central R c) :
    bump (c/R) = 1 := by
  exact bump_unit ((one_le_div hr).mpr hc.1) ((div_le_iff₀ hr).mpr hc.2)

theorem smoothG_one {R : ℝ} (hr : 0 < R) {c d : ℤ} (hc : central R c) (hd : central R d) :
    smoothG R c d = 1 := by
  simp only [smoothG,smoothPair,central_one hr hc,central_one hr hd,one_mul]

theorem smoothG_support {R : ℝ} (hr : 0 < R) {c d : ℤ} (h : smoothG R c d ≠ 0) :
    c ∈ smoothBox R ∧ d ∈ smoothBox R := by
  have aux (z : ℤ) (hz : bump (z/R) ≠ 0) : z ∈ smoothBox R := by
    obtain ⟨hx,hy⟩ := bump_support hz
    have ha := (lt_div_iff₀ hr).mp hx
    have hb := (div_lt_iff₀ hr).mp hy
    exact box_mem.mpr ⟨by linarith,by linarith⟩
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp (show bump (c/R)*bump (d/R) ≠ 0 from h)
  exact ⟨aux _ ha,aux _ hb⟩

theorem smoothG_bounds (R : ℝ) (c d : ℤ) : 0 ≤ smoothG R c d ∧ smoothG R c d ≤ 1 := by
  obtain ⟨ha,hb⟩ := bump_bounds (c/R)
  obtain ⟨hc,hd⟩ := bump_bounds (d/R)
  exact ⟨mul_nonneg ha hc,(mul_le_of_le_one_left hc hb).trans hd⟩

noncomputable def smoothKernel (R : ℝ) :=
  kloosterman (smoothBox R) (smoothBox R) (fun c d => smoothG R c d)

open Filter

theorem smooth_estimate {t J : ℝ} (ht : 0 < t) (hJ : 0 ≤ J) {a : ℤ} (ha : a ≠ 0) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ x : ℝ in atTop, ∀ {n q r : ℝ}
      {H V : Finset ℤ} {T : Family} {w : InputWeight} {P : Finset Triple} {u : Coef},
      0 ≤ q → 2 ≤ x^r → FouvryRange n q r t → Reduced T V → LocalRanges T V (x^n) (x^q) →
      (V.card : ℝ) ≤ 4*x^q → (0 : ℤ) ∉ H →
      (∀ h ∈ H, (h.natAbs : ℝ) ≤ x^q*(x^r)^2*x^n*(Real.log x)^5/x) →
      (∀ i j k : ℤ, ∀ h ∈ H, ‖w i j k h‖ ≤ 1) →
      (∀ p ∈ P, central (x^r) p.1 ∧ central (x^r) p.2.1 ∧ p.2.2 ∈ V) →
      (∀ p ∈ P, ‖u p‖ ≤ 1/(x^q*(x^r)^2)) →
      KernelEstimate x (x^r) t J (smoothKernel (x^r)) →
      ‖weighted P u (innerSum T H a w)‖ ≤ A*(x^n)^2/(x^q*x^t) := by
  obtain ⟨A,hA,h⟩ := physical_estimate ht hJ ha
  refine ⟨A,hA,?_⟩
  filter_upwards [h] with x he
  intro n q r H V T w P u hq hr hf hT hl hv hz hh hw hp hu hg
  have hr' : 0 < x^r := by linarith
  apply he (G := smoothG (x^r)) hq hf hT hl hv hz hh (fun _ => box_pos hr') hw
    (fun c _ d _ => smoothG_bounds _ c d) (box_card hr) (box_card hr) _ _ hu hg
  · intro p h
    obtain ⟨hc,hd,hv⟩ := hp p h
    exact mem_product.mpr ⟨central_mem hr' hc,mem_product.mpr ⟨central_mem hr' hd,hv⟩⟩
  · intro p h
    obtain ⟨hc,hd,_⟩ := hp p h
    exact (smoothG_one hr' hc hd).ge

end FactorRow
end MaynardReduction
