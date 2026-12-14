import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.Concrete
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.Expanded

namespace MaynardReduction
namespace FactorRow
open Finset

abbrev Family := ℤ → Finset (ℤ × ℤ)
abbrev Index := Σ _ : ℤ, (ℤ × ℤ) × (ℤ × ℤ)

def row (z : Index) : FactorRow :=
  ⟨z.2.1.1,z.2.1.2,z.2.2.1,z.2.2.2,z.1⟩

theorem row_inj : Function.Injective row := by
  rintro ⟨q,⟨n,k⟩,m,j⟩ ⟨q',⟨n',k'⟩,m',j'⟩ he
  simp only [row,FactorRow.mk.injEq] at he
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := he
  rfl

def rows (V : Finset ℤ) (T : Family) :=
  (V.sigma fun q => T q ×ˢ T q).image row

def shifted (q : ℤ) (p : ℤ × ℤ) := p.1+p.2*q

def Separated (T : Family) (V : Finset ℤ) : Prop :=
  ∀ q ∈ V, ∀ p ∈ T q, ∀ z ∈ T q, IsCoprime (shifted q p) z.1

def live (c d q : ℤ) (p : ℤ × ℤ) := IsCoprime (shifted q p*d) (p.1*c)

theorem cross_live {c d q : ℤ} {p z : ℤ × ℤ}
    (h₁ : IsCoprime (shifted q p) z.1) (h₂ : IsCoprime (shifted q z) p.1) :
    IsCoprime (shifted q p*shifted q z*d) (p.1*z.1*c) ↔
      live c d q p ∧ live c d q z := by
  simp only [live,IsCoprime.mul_left_iff,IsCoprime.mul_right_iff]
  grind

noncomputable def wave (H : Finset ℤ) (w : InputWeight) (a c d q : ℤ) (p : ℤ × ℤ) : ℂ := by
  classical
  exact if live c d q p then ∑ h ∈ H, term w a c d q p.1 p.2 h else 0

theorem wave_pair {q c d : ℤ} {p z : ℤ × ℤ}
    (h₁ : IsCoprime (shifted q p) z.1) (h₂ : IsCoprime (shifted q z) p.1)
    (H : Finset ℤ) (w : InputWeight) (a : ℤ) :
    let b := row ⟨q,p,z⟩
    wave H w a c d q p * star (wave H w a c d q z) =
    if IsCoprime (b.st.1*d) (b.st.2*c) then
      (∑ h ∈ H ×ˢ H, term w a c d q p.1 p.2 h.1 * star (term w a c d q z.1 z.2 h.2)) else 0 := by
  classical
  dsimp only [row,st,u,v]
  change _ = if IsCoprime (shifted q p*shifted q z*d) (p.1*z.1*c) then _ else _
  simp only [wave,cross_live h₁ h₂]
  by_cases hp : live c d q p
  · by_cases hz : live c d q z
    · simp only [hp,hz,ite_true,and_self,star_sum,sum_product,sum_mul,mul_sum]
      exact sum_comm
    · simp [hz]
  · simp [hp]


noncomputable def squareSum (T : Family) (V H C D : Finset ℤ) (a : ℤ)
    (w : InputWeight) (G : ℤ → ℤ → ℂ) :=
  ∑ c ∈ C, ∑ d ∈ D, G c d * ∑ q ∈ V,
    ((‖∑ p ∈ T q, wave H w a c d q p‖^2 : ℝ) : ℂ)

theorem square_expansion {T : Family} {V H L C D : Finset ℤ} {a : ℤ}
    (hs : Separated T V)
    (hl : ∀ b ∈ rows V T, ∀ h ∈ H ×ˢ H, phase a b h ∈ L)
    (w : InputWeight) (G : ℤ → ℤ → ℂ) :
    squareSum T V H C D a w G = expanded (rows V T) H L C D a w G := by
  unfold squareSum expanded
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro d _
  congr 1
  rw [rows,sum_image row_inj.injOn,sum_sigma]
  apply sum_congr rfl
  intro q hq
  rw [Complex.ofReal_pow,← Complex.mul_conj',← Complex.star_def,star_sum,sum_mul]
  simp_rw [mul_sum]
  rw [sum_product]
  apply sum_congr rfl
  intro p hp
  apply sum_congr rfl
  intro z hz
  have hm : row ⟨q,p,z⟩ ∈ rows V T :=
    mem_image_of_mem row (mem_sigma.mpr ⟨hq,mem_product.mpr ⟨hp,hz⟩⟩)
  have hf : (H ×ˢ H).filter (fun h => phase a (row ⟨q,p,z⟩) h ∈ L) = H ×ˢ H :=
    filter_eq_self.mpr (hl _ hm)
  rw [hf]
  exact wave_pair (hs q hq p hp z hz) (hs q hq z hz p hp) H w a


structure Regular (T : Family) (V U K : Finset ℤ) (X : ℕ) : Prop where
  sep : Separated T V
  modulus : ∀ q ∈ V, 0 < q
  members : ∀ q ∈ V, ∀ p ∈ T q, p.1 ∈ U ∧ p.2 ∈ K ∧ 0 < p.1 ∧ p.2 ≠ 0 ∧
    0 < shifted q p ∧ p.1.natAbs ≤ X ∧ p.2.natAbs ≤ X ∧ (shifted q p).natAbs ≤ X

theorem Regular.row_facts {T : Family} {V U K : Finset ℤ} {X : ℕ}
    (h : Regular T V U K X) {b : FactorRow} (hb : b ∈ rows V T) :
    b.Admissible ∧ b.Ranges U K V ∧ Height X b := by
  obtain ⟨⟨q,p,z⟩,hs,rfl⟩ := mem_image.mp hb
  obtain ⟨hq,hpz⟩ := mem_sigma.mp hs
  obtain ⟨hp,hz⟩ := mem_product.mp hpz
  obtain ⟨hn,hk,hn',hk',hu,hN,hK,hU⟩ := h.members q hq p hp
  obtain ⟨hm,hj,hm',hj',hv,hM,_,hV⟩ := h.members q hq z hz
  refine ⟨⟨hn',hm',h.modulus q hq,hu,hv,hk',hj',?_⟩,
    ⟨hn,hm,hk,hj,hq⟩,⟨hN,hM,hK,hU,hV⟩⟩
  exact ((h.sep q hq p hp p hp).mul_right (h.sep q hq p hp z hz)).mul_left
    ((h.sep q hq z hz p hp).mul_right (h.sep q hq z hz z hz))

theorem Regular.square_grouped {T : Family} {V U K H L C D : Finset ℤ} {X : ℕ} {a : ℤ}
    (h : Regular T V U K X) (hc : ∀ c ∈ C, 0 < c)
    (hl : ∀ b ∈ rows V T, ∀ h ∈ H ×ˢ H, phase a b h ∈ L)
    (w : InputWeight) (G : ℤ → ℤ → ℂ) :
    squareSum T V H C D a w G =
      phaseSum (rows V T) H L a (pairWeight w) (kloosterman C D G) := by
  rw [square_expansion h.sep hl]
  exact expanded_eq (fun _ hb => (h.row_facts hb).1.good) hc a w G


theorem square_bound (hdiv : DivisorInput) {t : ℝ} (ht : 0 < t) :
    ∃ A : ℝ, 0 < A ∧ ∀ {X : ℕ} {x n q r : ℝ}
      {L H U K V C D : Finset ℤ} {a : ℤ} {T : Family} {w : InputWeight} {G : ℤ → ℤ → ℂ},
      1 < x → 2 ≤ X → (X : ℝ) ≤ x → FouvryRange n q r t →
      CardRanges H U K V x (x^n) (x^q) (x^r) (x^t) →
      a ≠ 0 → Regular T V U K X → (∀ c ∈ C, 0 < c) →
      (∀ b ∈ rows V T, ∀ h ∈ H ×ˢ H, phase a b h ∈ insert 0 L) →
      (∀ h ∈ H, h.natAbs ≤ X) → H.card ≤ U.card*K.card →
      (0 : ℤ) ∉ H → (0 : ℤ) ∉ L → (∀ i j k : ℤ, ∀ h ∈ H, ‖w i j k h‖ ≤ 1) →
      (∀ c ∈ C, ∀ d ∈ D, ‖G c d‖ ≤ 1) →
      (C.card : ℝ) ≤ 2*x^r → (D.card : ℝ) ≤ 2*x^r →
      (mass L (rows V T) (kloosterman C D G) ≤ (x^t)^3 * sizeBound x (x^n) (x^r) ∨
        8 * (L.card : ℝ) * ((rows V T).image st).card * (x^r)^2 ≤ (x^n)^8) →
      ‖squareSum T V H C D a w G‖ ≤ A * target (x^n) (x^q) (x^r) (x^t) := by
  obtain ⟨A,hA,h⟩ := concrete_block hdiv ht
  refine ⟨A,hA,?_⟩
  intro X x n q r L H U K V C D a T w G hx hX hXx hf hc ha hreg hp hcover hh hsmall hn hl hw hG hC hD hcase
  rw [hreg.square_grouped hp hcover]
  exact h hx hX hXx hf hc ha (fun _ hb => (hreg.row_facts hb).1)
    (fun _ hb => (hreg.row_facts hb).2.1) (fun _ hb => (hreg.row_facts hb).2.2)
    hh hsmall hn hl (pairWeight_bounded hw) hG hC hD hcase

end FactorRow

end MaynardReduction
