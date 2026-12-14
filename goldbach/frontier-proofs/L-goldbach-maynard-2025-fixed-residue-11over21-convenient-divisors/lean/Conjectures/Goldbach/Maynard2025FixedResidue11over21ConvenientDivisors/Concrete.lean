import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.Kernel

namespace MaynardReduction
namespace FactorRow
open Finset Real

theorem sparse_mass {C D : Finset ℤ} {G : ℤ → ℤ → ℂ} (L : Finset ℤ) (S : Finset FactorRow)
    (hg : ∀ c ∈ C, ∀ d ∈ D, ‖G c d‖ ≤ 1) :
    mass L S (kloosterman C D G) ≤
      (L.card : ℝ) * (S.image st).card * ((C.card : ℝ)*D.card)^2 := by
  unfold mass
  rw [mul_assoc,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro l _
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun p _ => pow_le_pow_left₀ (norm_nonneg _) (kloosterman_le hg l p) _

structure Admissible (b : FactorRow) : Prop where
  n : 0 < b.n
  m : 0 < b.m
  q : 0 < b.q
  u : 0 < b.u
  v : 0 < b.v
  k : b.k ≠ 0
  j : b.j ≠ 0
  cop : IsCoprime b.st.1 b.st.2

theorem Admissible.good {b : FactorRow} (h : b.Admissible) : b.Good :=
  ⟨h.n,h.m,h.q,h.u,h.v,h.k,h.j,(st_cop h.cop).1⟩

noncomputable def sizeBound (x N R : ℝ) :=
  2*R^2*N^8 + 3*R^4*N^8/x + R^3*N^5 + R^4*N^5/√x

theorem sparse_criterion {x N R B : ℝ} {C D L : Finset ℤ} {S : Finset FactorRow}
    {G : ℤ → ℤ → ℂ} (hx : 0 < x) (hn : 0 ≤ N) (hr : 0 ≤ R) (hb : 1 ≤ B)
    (hg : ∀ c ∈ C, ∀ d ∈ D, ‖G c d‖ ≤ 1)
    (hc : (C.card : ℝ) ≤ 2*R) (hd : (D.card : ℝ) ≤ 2*R)
    (hs : 8 * (L.card : ℝ) * (S.image st).card * R^2 ≤ N^8) :
    mass L S (kloosterman C D G) ≤ B^3 * sizeBound x N R := by
  apply (sparse_mass L S hg).trans
  have ht : 2*R^2*N^8 ≤ sizeBound x N R := by
    unfold sizeBound
    exact ((le_add_of_nonneg_right (by positivity)).trans
      (le_add_of_nonneg_right (by positivity))).trans (le_add_of_nonneg_right (by positivity))
  have ht' : 0 ≤ sizeBound x N R := by unfold sizeBound; positivity
  apply le_trans _ (le_mul_of_one_le_left ht' (one_le_pow₀ hb))
  apply le_trans _ ht
  calc
    _ ≤ (L.card : ℝ) * (S.image st).card * (2*R*(2*R))^2 := by gcongr
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*R^2 by positivity)]

theorem concrete_block (hdiv : DivisorInput) {t : ℝ} (ht : 0 < t) :
    ∃ A : ℝ, 0 < A ∧ ∀ {X : ℕ} {x n q r : ℝ}
      {L H U K V C D : Finset ℤ} {a : ℤ} {S : Finset FactorRow} {w : Weight} {G : ℤ → ℤ → ℂ},
      1 < x → 2 ≤ X → (X : ℝ) ≤ x → FouvryRange n q r t →
      CardRanges H U K V x (x^n) (x^q) (x^r) (x^t) →
      a ≠ 0 → (∀ b ∈ S, b.Admissible) →
      (∀ b ∈ S, b.Ranges U K V) → (∀ b ∈ S, Height X b) →
      (∀ h ∈ H, h.natAbs ≤ X) → H.card ≤ U.card*K.card →
      (0 : ℤ) ∉ H → (0 : ℤ) ∉ L → Bounded S H w →
      (∀ c ∈ C, ∀ d ∈ D, ‖G c d‖ ≤ 1) →
      (C.card : ℝ) ≤ 2*x^r → (D.card : ℝ) ≤ 2*x^r →
      (mass L S (kloosterman C D G) ≤ (x^t)^3 * sizeBound x (x^n) (x^r) ∨
        8 * (L.card : ℝ) * (S.image st).card * (x^r)^2 ≤ (x^n)^8) →
      ‖phaseSum S H (insert 0 L) a w (kloosterman C D G)‖ ≤
        A * target (x^n) (x^q) (x^r) (x^t) := by
  obtain ⟨A,hA,h⟩ := fouvry_block hdiv ht
  refine ⟨A,hA,?_⟩
  intro X x n q r L H U K V C D a S w G hx hX hXx hf hc ha hg hr hs hh hsmall hn hl hw hG hC hD hcase
  have hx' : 0 < x := by linarith
  have hj : 0 ≤ sizeBound x (x^n) (x^r) := by unfold sizeBound; positivity
  apply h hx hX hXx hf hc ha (fun b hb => (hg b hb).good)
    (fun b hb => (st_cop (hg b hb).cop).2) hr hs hh hsmall hn hl hw
    (fun b _ => kloosterman_zero hG hC hD b) hj le_rfl
  apply (block_iff_mass _ _ _ _ (by positivity)).mpr
  exact hcase.elim id (sparse_criterion hx' (by positivity) (by positivity)
    (Real.one_le_rpow hx.le ht.le) hG hC hD)

end FactorRow

end MaynardReduction
