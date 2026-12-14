import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.Mass

namespace MaynardReduction
namespace FactorRow
open Finset

variable {L H N K Q : Finset ℤ} {a : ℤ} {S : Finset FactorRow}

abbrev Weight := FactorRow → ℤ × ℤ → ℂ
abbrev Kernel := ℤ → ℤ × ℤ → ℂ

noncomputable def coeff (S : Finset FactorRow) (H : Finset ℤ) (a : ℤ) (w : Weight) : Kernel :=
  fun l p => ∑ b ∈ groupRows S p, ∑ h ∈ choices H a l b, w b h

noncomputable def phaseSum (S : Finset FactorRow) (H L : Finset ℤ) (a : ℤ)
    (w : Weight) (g : Kernel) :=
  ∑ b ∈ S, ∑ h ∈ (H ×ˢ H).filter (fun h => phase a b h ∈ L),
    w b h * g (phase a b h) b.st

theorem group_phase (S : Finset FactorRow) (H L : Finset ℤ) (a : ℤ)
    (w : Weight) (g : Kernel) :
    phaseSum S H L a w g =
      ∑ l ∈ L, ∑ p ∈ S.image st, coeff S H a w l p * g l p := by
  have step (b : FactorRow) :
      ∑ h ∈ (H ×ˢ H).filter (fun h => phase a b h ∈ L), w b h * g (phase a b h) b.st =
      ∑ l ∈ L, ∑ h ∈ choices H a l b, w b h * g l b.st := by
    let T := (H ×ˢ H).filter (fun h => phase a b h ∈ L)
    rw [← sum_fiberwise_of_maps_to (s := T) (t := L) (g := phase a b)
      (fun _ h => (mem_filter.mp h).2) (fun h => w b h * g (phase a b h) b.st)]
    apply sum_congr rfl
    intro l hl
    have he : T.filter (fun h => phase a b h = l) = choices H a l b := by
      ext h
      simp only [T,choices,mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.symm ▸ hl⟩,h.2⟩⟩
    rw [he]
    apply sum_congr rfl
    intro h hh
    rw [(mem_filter.mp hh).2]
  unfold phaseSum
  simp_rw [step]
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  rw [← sum_fiberwise_of_maps_to (s := S) (t := S.image st) (g := st)
    (fun _ => mem_image_of_mem _) (fun b => ∑ h ∈ choices H a l b, w b h * g l b.st)]
  apply sum_congr rfl
  intro p _
  rw [coeff,sum_mul]
  apply sum_congr rfl
  intro b hb
  rw [sum_mul,(mem_filter.mp hb).2]

def Bounded (S : Finset FactorRow) (H : Finset ℤ) (w : Weight) : Prop :=
  ∀ b ∈ S, ∀ h ∈ H ×ˢ H, ‖w b h‖ ≤ 1

theorem coeff_le {w : Weight} (hw : Bounded S H w) (a l : ℤ) (p : ℤ × ℤ) :
    ‖coeff S H a w l p‖ ≤ ↑(∑ b ∈ groupRows S p, (choices H a l b).card) := by
  unfold coeff
  rw [Nat.cast_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro b hb
  apply (norm_sum_le _ _).trans
  simpa using (sum_le_sum (s := choices H a l b)
    (fun h hh => hw b (mem_filter.mp hb).1 h (mem_filter.mp hh).1))


theorem phase_mass (hdiv : DivisorInput) {e : ℝ} (he : 0 < e) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : ℕ} {L H N K Q : Finset ℤ} {a : ℤ} {S : Finset FactorRow}
      {w : Weight}, 2 ≤ X → a ≠ 0 → (∀ r ∈ S, r.Good) →
      (∀ r ∈ S, r.Ranges N K Q) → (∀ r ∈ S, Height X r) →
      (∀ x ∈ H, x.natAbs ≤ X) → H.card ≤ N.card*K.card → Bounded S H w →
      mass L S (coeff S H a w) ≤ C * (X : ℝ)^e * mainCount H N K Q := by
  obtain ⟨C,hC,h⟩ := mass_subpower hdiv he
  refine ⟨C,hC,?_⟩
  intro X L H N K Q a S w hx ha hg hr hs hh hsmall hw
  exact h hx ha hg hr hs hh hsmall (fun l _ p _ => coeff_le hw a l p)

theorem phase_zero {w : Weight} (hw : Bounded S H w) (ha : a ≠ 0)
    {B : ℝ} {g : Kernel} (hg : ∀ r ∈ S, ‖g 0 r.st‖ ≤ B) :
    ‖phaseSum S H {0} a w g‖ ≤ (zeroSet H S).card * B := by
  have he : phaseSum S H {0} a w g =
      ∑ p ∈ zeroSet H S, w p.1 p.2 * g 0 p.1.st := by
    unfold phaseSum zeroSet
    rw [sum_filter, sum_product]
    apply sum_congr rfl
    intro r _
    rw [sum_filter]
    apply sum_congr rfl
    intro h _
    simp only [mem_singleton,phase,one_mul,mul_eq_zero,ha,false_or]
    split
    · next he => rw [he,mul_zero]
    · rfl
  rw [he]
  apply (norm_sum_le _ _).trans
  have hs : ∑ p ∈ zeroSet H S, ‖w p.1 p.2 * g 0 p.1.st‖ ≤ ∑ _p ∈ zeroSet H S, B := by
    apply sum_le_sum
    intro p hp
    obtain ⟨hr,hh⟩ := mem_product.mp (mem_filter.mp hp).1
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hw _ hr _ hh)).trans (hg _ hr)
  simpa using hs

end FactorRow

end MaynardReduction
