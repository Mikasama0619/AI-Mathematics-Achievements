import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PhaseLaw

namespace MaynardReduction
namespace FactorRow
open Finset

abbrev InputWeight := ℤ → ℤ → ℤ → ℤ → ℂ

noncomputable def pairWeight (w : InputWeight) : Weight :=
  fun b h => w b.q b.n b.k h.1 * star (w b.q b.m b.j h.2)

theorem pairWeight_bounded {H : Finset ℤ} {S : Finset FactorRow} {w : InputWeight}
    (hw : ∀ q n k : ℤ, ∀ h ∈ H, ‖w q n k h‖ ≤ 1) :
    Bounded S H (pairWeight w) := by
  intro b _ h hh
  obtain ⟨hx,hy⟩ := mem_product.mp hh
  rw [pairWeight,norm_mul,norm_star]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hw _ _ _ _ hx)).trans (hw _ _ _ _ hy)

noncomputable def term (w : InputWeight) (a c d q n k h : ℤ) :=
  w q n k h * exponential (a*h*k) ((n+k*q)*d) (n*c).natAbs

theorem cross_term {b : FactorRow} {c d : ℤ} (hb : b.Good) (hc : 0 < c)
    (hcop : IsCoprime (b.st.1*d) (b.st.2*c)) (a : ℤ) (h : ℤ × ℤ) (w : InputWeight) :
    term w a c d b.q b.n b.k h.1 * star (term w a c d b.q b.m b.j h.2) =
      pairWeight w b h * exponential (phase a b h) (b.st.1*d) (b.st.2*c).natAbs := by
  rw [← phase_identity hb hc hcop]
  unfold term pairWeight u v
  rw [star_mul,div_eq_mul_inv,Complex.inv_eq_conj (exponential_norm _ _ _)]
  simp only [Complex.star_def]
  ring

noncomputable def expanded (S : Finset FactorRow) (H L C D : Finset ℤ)
    (a : ℤ) (w : InputWeight) (G : ℤ → ℤ → ℂ) : ℂ := by
  classical
  exact ∑ c ∈ C, ∑ d ∈ D, G c d * ∑ b ∈ S,
    if IsCoprime (b.st.1*d) (b.st.2*c) then
      ∑ h ∈ (H ×ˢ H).filter (fun h => phase a b h ∈ L),
        term w a c d b.q b.n b.k h.1 * star (term w a c d b.q b.m b.j h.2)
    else 0

theorem expanded_eq {S : Finset FactorRow} {H L C D : Finset ℤ}
    (hg : ∀ b ∈ S, b.Good) (hc : ∀ c ∈ C, 0 < c)
    (a : ℤ) (w : InputWeight) (G : ℤ → ℤ → ℂ) :
    expanded S H L C D a w G = phaseSum S H L a (pairWeight w) (kloosterman C D G) := by
  classical
  let F := fun (b : FactorRow) (h : ℤ × ℤ) (c d : ℤ) =>
    pairWeight w b h * (if IsCoprime (b.st.1*d) (b.st.2*c) then
      G c d * exponential (phase a b h) (b.st.1*d) (b.st.2*c).natAbs else 0)
  let T := fun b => (H ×ˢ H).filter (fun h => phase a b h ∈ L)
  calc
    _ = ∑ c ∈ C, ∑ d ∈ D, ∑ b ∈ S, ∑ h ∈ T b, F b h c d := by
      unfold expanded
      apply sum_congr rfl
      intro c hC
      apply sum_congr rfl
      intro d _
      rw [mul_sum]
      apply sum_congr rfl
      intro b hb
      by_cases he : IsCoprime (b.st.1*d) (b.st.2*c)
      · rw [ite_eq_left he,mul_sum]
        apply sum_congr rfl
        intro h _
        rw [cross_term (hg b hb) (hc c hC) he a h w]
        simp only [F,ite_eq_left he]
        ring
      · simp [F,he]
    _ = ∑ c ∈ C, ∑ b ∈ S, ∑ h ∈ T b, ∑ d ∈ D, F b h c d := by
      apply sum_congr rfl
      intro c _
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      rw [sum_comm]
      unfold phaseSum
      apply sum_congr rfl
      intro b _
      rw [sum_comm]
      simp only [T,F,kloosterman,mul_sum]

end FactorRow

end MaynardReduction
