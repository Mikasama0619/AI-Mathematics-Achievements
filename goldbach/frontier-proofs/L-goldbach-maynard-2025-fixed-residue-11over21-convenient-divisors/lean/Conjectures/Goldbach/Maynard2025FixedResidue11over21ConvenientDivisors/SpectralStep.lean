import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.Grouping

namespace MaynardReduction
namespace FactorRow
open Finset Real

variable {L H : Finset ℤ} {S : Finset FactorRow} {a : ℤ} {J : ℝ} {g : Kernel}

noncomputable def pairing (L : Finset ℤ) (S : Finset FactorRow) (b g : Kernel) :=
  ∑ l ∈ L, ∑ p ∈ S.image st, b l p * g l p

/-- The precise analytic input on one block, in squared form. -/
def BlockBound (L : Finset ℤ) (S : Finset FactorRow) (g : Kernel) (J : ℝ) : Prop :=
  ∀ b : Kernel, (∀ l ∈ L, ∀ p ∈ S.image st, ‖b l p‖ ≤ 1) →
    ‖pairing L S b g‖^2 ≤ J * mass L S b

theorem normalizer (L : Finset ℤ) (S : Finset FactorRow) (b : Kernel) :
    ∃ t : ℝ, 0 < t ∧ ∀ l ∈ L, ∀ p ∈ S.image st, ‖b l p‖ ≤ t := by
  let t := ∑ l ∈ L, ∑ p ∈ S.image st, ‖b l p‖
  have h : 0 ≤ t := sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨t+1,by positivity,?_⟩
  intro l hl p hp
  have h1 : ‖b l p‖ ≤ ∑ q ∈ S.image st, ‖b l q‖ :=
    single_le_sum (f := fun q => ‖b l q‖) (fun _ _ => norm_nonneg _) hp
  have h2 : ∑ q ∈ S.image st, ‖b l q‖ ≤ t :=
    single_le_sum (f := fun i => ∑ q ∈ S.image st, ‖b i q‖)
      (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) hl
  exact (h1.trans h2).trans (le_add_of_nonneg_right zero_le_one)

theorem BlockBound.unrestricted (h : BlockBound L S g J) (b : Kernel) :
    ‖pairing L S b g‖^2 ≤ J * mass L S b := by
  obtain ⟨t,ht,hu⟩ := normalizer L S b
  let c : Kernel := fun l p => b l p / (t : ℂ)
  have hn (l : ℤ) (p : ℤ × ℤ) : ‖c l p‖ = ‖b l p‖ / t := by
    simp only [c,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
  have h1 := h c (fun l hl p hp => by rw [hn]; exact (div_le_one ht).mpr (hu l hl p hp))
  have he : pairing L S c g = pairing L S b g / (t : ℂ) := by
    unfold pairing
    simp only [c,sum_div,div_mul_eq_mul_div]
  have hm : mass L S c = mass L S b / t^2 := by
    unfold mass
    simp only [hn,div_pow,sum_div]
  rw [he,hm,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,
    div_pow,← mul_div_assoc] at h1
  exact (div_le_div_iff_of_pos_right (by positivity : 0 < t^2)).mp h1

theorem BlockBound.phase (h : BlockBound L S g J) (w : Weight) :
    ‖phaseSum S H L a w g‖^2 ≤ J * mass L S (coeff S H a w) := by
  rw [group_phase]
  exact h.unrestricted _


theorem separate_zero (hz : (0 : ℤ) ∉ L) (w : Weight) :
    phaseSum S H (insert 0 L) a w g =
      phaseSum S H {0} a w g + phaseSum S H L a w g := by
  rw [group_phase,group_phase,group_phase,sum_insert hz,sum_singleton]

/-- A single block together with its zero phase. The analytic input is only applied
    to nonzero frequencies. -/
theorem block_estimate (hdiv : DivisorInput) {e : ℝ} (he : 0 < e) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : ℕ} {L H N K Q : Finset ℤ} {a : ℤ} {S : Finset FactorRow}
      {w : Weight} {g : Kernel} {B J : ℝ}, 2 ≤ X → a ≠ 0 → (∀ r ∈ S, r.Good) →
      (∀ r ∈ S, IsCoprime r.m r.j) → (∀ r ∈ S, r.Ranges N K Q) →
      (∀ r ∈ S, Height X r) → (∀ x ∈ H, x.natAbs ≤ X) → H.card ≤ N.card*K.card →
      (0 : ℤ) ∉ H → (0 : ℤ) ∉ L → Bounded S H w →
      0 ≤ B → (∀ r ∈ S, ‖g 0 r.st‖ ≤ B) → 0 ≤ J → BlockBound L S g J →
      ‖phaseSum S H (insert 0 L) a w g‖ ≤
        C * (X : ℝ)^e * Q.card * H.card * K.card * N.card * B +
        √(J * (C * (X : ℝ)^e * mainCount H N K Q)) := by
  obtain ⟨C₀,h₀,hz⟩ := zero_subpower hdiv he
  obtain ⟨C₁,h₁,hm⟩ := phase_mass hdiv he
  refine ⟨max C₀ C₁,lt_of_lt_of_le h₀ (le_max_left _ _),?_⟩
  intro X L H N K Q a S w g B J hx ha hg hc hr hs hh hsmall hn hl hw hB hzero hJ hblock
  rw [separate_zero hl]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · apply (phase_zero hw ha hzero).trans
    apply mul_le_mul_of_nonneg_right _ hB
    apply (hz hx hg hc hr hs hh hn).trans
    gcongr
    exact le_max_left _ _
  · apply Real.le_sqrt_of_sq_le
    apply (hblock.phase w).trans
    apply mul_le_mul_of_nonneg_left _ hJ
    apply (hm hx ha hg hr hs hh hsmall hw).trans
    gcongr
    exact le_max_right _ _

end FactorRow

end MaynardReduction
