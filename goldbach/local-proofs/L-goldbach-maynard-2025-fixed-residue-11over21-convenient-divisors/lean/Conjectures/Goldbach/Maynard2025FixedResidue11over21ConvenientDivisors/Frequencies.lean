import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.Dyadic

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

def frequencies (S : Finset FactorRow) (H : Finset ℤ) (a : ℤ) :=
  ((S ×ˢ (H ×ˢ H)).image fun p => phase a p.1 p.2).erase 0

variable {S : Finset FactorRow} {H V U K : Finset ℤ} {X : ℕ} {a : ℤ} {T : Family}

theorem frequencies_cover {b : FactorRow} {h : ℤ × ℤ}
    (hb : b ∈ S) (hh : h ∈ H ×ˢ H) :
    phase a b h ∈ insert 0 (frequencies S H a) := by
  by_cases he : phase a b h = 0
  · exact mem_insert.mpr (Or.inl he)
  exact mem_insert.mpr (Or.inr (mem_erase.mpr ⟨he,mem_image.mpr ⟨(b,h),mem_product.mpr ⟨hb,hh⟩,rfl⟩⟩))

theorem phase_size {b : FactorRow} {h : ℤ × ℤ} {H₀ K₀ N₀ : ℕ}
    (hx : h.1.natAbs ≤ H₀) (hy : h.2.natAbs ≤ H₀)
    (hk : b.k.natAbs ≤ K₀) (hj : b.j.natAbs ≤ K₀)
    (hn : b.n.natAbs ≤ N₀) (hm : b.m.natAbs ≤ N₀)
    (hu : b.u.natAbs ≤ N₀) (hv : b.v.natAbs ≤ N₀) :
    (phase a b h).natAbs ≤ 2*a.natAbs*H₀*K₀*N₀^2 := by
  have h1 : (h.1*b.k*b.m*b.v).natAbs ≤ H₀*K₀*N₀*N₀ := by
    simp only [Int.natAbs_mul]
    gcongr
  have h2 : (h.2*b.j*b.n*b.u).natAbs ≤ H₀*K₀*N₀*N₀ := by
    simp only [Int.natAbs_mul]
    gcongr
  rw [phase,Int.natAbs_mul]
  have he : (h.1*b.k*b.m*b.v-h.2*b.j*b.n*b.u).natAbs ≤ 2*(H₀*K₀*N₀*N₀) := by omega
  exact (Nat.mul_le_mul_left _ he).trans (le_of_eq (by ring))

theorem Regular.freq_height (h : Regular T V U K X) (hx : 2 ≤ X)
    (ha : a.natAbs ≤ X) (hh : ∀ x ∈ H, x.natAbs ≤ X) :
    ∀ l ∈ frequencies (rows V T) H a, l.natAbs ≤ X^6 := by
  intro l hl
  obtain ⟨⟨b,y⟩,hm,rfl⟩ := mem_image.mp (mem_erase.mp hl).2
  obtain ⟨hb,hy⟩ := mem_product.mp hm
  obtain ⟨hy₁,hy₂⟩ := mem_product.mp hy
  have ht := (h.row_facts hb).2.2
  have hj : b.j.natAbs ≤ X := by
    obtain ⟨⟨q,p,z⟩,hs,rfl⟩ := mem_image.mp hb
    obtain ⟨hq,hpz⟩ := mem_sigma.mp hs
    exact (h.members q hq z (mem_product.mp hpz).2).2.2.2.2.2.2.1
  apply (phase_size (a := a) (b := b) (h := y) (hh _ hy₁) (hh _ hy₂)
    ht.k hj ht.n ht.m ht.u ht.v).trans
  calc
    _ ≤ X*X*X*X*X^2 := by gcongr
    _ = _ := by ring

theorem Height.enlarge {b : FactorRow} {Y : ℕ} (h : Height X b) (he : X ≤ Y) :
    Height Y b :=
  ⟨h.n.trans he,h.m.trans he,h.k.trans he,h.u.trans he,h.v.trans he⟩

theorem regular_tiles {t : ℝ} (ht : 0 < t) :
    ∀ᶠ x : ℝ in atTop, ∀ {X : ℕ} {T : Family} {V U K H : Finset ℤ} {a : ℤ}
      {g : Kernel} {J : ℝ}, 2 ≤ X → (X : ℝ) ≤ x → a.natAbs ≤ X →
      Regular T V U K X → (∀ h ∈ H, h.natAbs ≤ X) → 0 ≤ J →
      let S := rows V T
      let L := frequencies S H a
      (∀ i ∈ (support L S).image indexOf, tileMass L S g i ≤ (x^t)^2 * J) →
      mass L S g ≤ (x^t)^3 * J := by
  filter_upwards [assemble_tiles ht] with x h
  intro X T V U K H a g J hx hX ha hr hh hj
  have he : X ≤ X^6 := by simpa using Nat.pow_le_pow_right (show 0 < X by omega) (show 1 ≤ 6 by decide)
  have hy : ((X^6 : ℕ) : ℝ) ≤ x^6 := by push_cast; gcongr
  exact h (by omega : 1 ≤ X^6) hy (hr.freq_height hx ha hh)
    (fun b hb => (hr.row_facts hb).2.2.enlarge he) hj


/-- Reduction of the weighted sum to individual dyadic kernel moments. -/
theorem weighted_tiles (hdiv : DivisorInput) {t : ℝ} (ht : 0 < t) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ x : ℝ in atTop, ∀ {X : ℕ} {n q r : ℝ}
      {H U K V C D : Finset ℤ} {a : ℤ} {T : Family} {w : InputWeight}
      {G : ℤ → ℤ → ℝ} {P : Finset Triple} {u : Coef},
      2 ≤ X → (X : ℝ) ≤ x → FouvryRange n q r t →
      CardRanges H U K V x (x^n) (x^q) (x^r) (x^t) →
      a ≠ 0 → a.natAbs ≤ X → Regular T V U K X → (∀ c ∈ C, 0 < c) →
      (∀ h ∈ H, h.natAbs ≤ X) → H.card ≤ U.card*K.card →
      (0 : ℤ) ∉ H → (∀ i j k : ℤ, ∀ h ∈ H, ‖w i j k h‖ ≤ 1) →
      (∀ c ∈ C, ∀ d ∈ D, 0 ≤ G c d ∧ G c d ≤ 1) →
      (C.card : ℝ) ≤ 2*x^r → (D.card : ℝ) ≤ 2*x^r →
      P ⊆ C ×ˢ D ×ˢ V → (∀ p ∈ P, 1 ≤ G p.1 p.2.1) →
      (∀ p ∈ P, ‖u p‖ ≤ 1/(x^q*(x^r)^2)) →
      let S := rows V T
      let L := frequencies S H a
      (∀ i ∈ (support L S).image indexOf,
        tileMass L S (kloosterman C D (fun c d => G c d)) i ≤
          (x^t)^2 * sizeBound x (x^n) (x^r)) →
      ‖weighted P u (innerSum T H a w)‖ ≤ A*(x^n)^2/(x^q*(x^t)^2) := by
  obtain ⟨A,hA,h⟩ := weighted_bound hdiv ht
  refine ⟨A,hA,?_⟩
  filter_upwards [regular_tiles ht,eventually_gt_atTop (1 : ℝ)] with x htile hx
  intro X n q r H U K V C D a T w G P u hX hXx hf hc ha ha' hreg hp hh hsmall hn hw hG hC hD hP hm hu
  dsimp only
  intro hmass
  have hx' : 0 < x := by linarith
  apply h (L := frequencies (rows V T) H a) hx hX hXx hf hc ha hreg hp
    (fun _ hb _ hy => frequencies_cover hb hy) hh hsmall hn (notMem_erase _ _) hw hG hC hD hP hm hu
  exact Or.inl (htile hX hXx ha' hreg hh (by unfold sizeBound; positivity) hmass)

end FactorRow

end MaynardReduction
