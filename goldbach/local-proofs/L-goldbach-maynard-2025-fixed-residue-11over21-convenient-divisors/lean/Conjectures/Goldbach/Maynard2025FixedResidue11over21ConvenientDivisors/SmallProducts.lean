import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.SmallOuter

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

namespace SmallRow

abbrev Factors := ℤ → Finset (ℤ × ℤ)

def products (L : Factors) (q : ℤ) := (L q).image fun z => z.1*z.2

noncomputable def grouped (L : Factors) (v : ℤ → ℤ × ℤ → ℂ) (q y : ℤ) :=
  ∑ z ∈ (L q).filter (fun z => z.1*z.2 = y), v q z

noncomputable def factoredForm (a d : ℤ) (P : Finset SmallRow) (I : Finset ℤ)
    (L : Factors) (w : ℤ → SmallRow → ℂ) (v : ℤ → ℤ × ℤ → ℂ) :=
  ∑ q ∈ I, ∑ z ∈ L q, v q z * ∑ p ∈ P, w q p*rowTerm a d q (z.1*z.2) p

theorem product_expansion (a d : ℤ) (P : Finset SmallRow) (I : Finset ℤ)
    (L : Factors) (w : ℤ → SmallRow → ℂ) (v : ℤ → ℤ × ℤ → ℂ) :
    factoredForm a d P I L w v = outerForm a d P I (products L) w (grouped L v) := by
  unfold factoredForm outerForm
  apply sum_congr rfl
  intro q _
  have h : ∀ z ∈ L q, z.1*z.2 ∈ products L q := fun z hz => mem_image_of_mem _ hz
  rw [← sum_fiberwise_of_maps_to (g := fun z => z.1*z.2) h]
  apply sum_congr rfl
  intro y _
  rw [grouped,sum_mul]
  apply sum_congr rfl
  intro z hz
  rw [(mem_filter.mp hz).2]

theorem grouped_bound {L : Factors} {v : ℤ → ℤ × ℤ → ℂ} {q y : ℤ}
    (hp : ∀ z ∈ L q, 0 < z.1 ∧ 0 < z.2) (hv : ∀ z ∈ L q, ‖v q z‖ ≤ 1) :
    ‖grouped L v q y‖ ≤ (y.natAbs.divisors.card:ℝ) := by
  let A := (L q).filter (fun z => z.1*z.2 = y)
  have hc : A.card ≤ y.natAbs.divisors.card := by
    apply card_le_card_of_injOn fun z => z.1.natAbs
    · intro z hz
      obtain ⟨h₀,h₁⟩ := mem_filter.mp hz
      obtain ⟨ha,hb⟩ := hp z h₀
      rw [← h₁]
      exact Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr (dvd_mul_right _ _),
        Int.natAbs_ne_zero.mpr (mul_pos ha hb).ne'⟩
    rintro ⟨x,b⟩ hz ⟨x',b'⟩ hz' he
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hz
    obtain ⟨h₃,h₄⟩ := mem_filter.mp hz'
    have ha := (hp _ h₁).1
    have hb := (hp _ h₃).1
    change 0 < x at ha
    change 0 < x' at hb
    change x.natAbs = x'.natAbs at he
    have hx : x = x' := by omega
    subst x'
    exact Prod.ext rfl (mul_left_cancel₀ ha.ne' (h₂.trans h₄.symm))
  apply (norm_sum_le A (v q)).trans
  apply (sum_le_sum fun z hz => hv z (mem_filter.mp hz).1).trans
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact Nat.cast_le.mpr hc

end SmallRow

end FactorRow
end MaynardReduction
