import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.SpectralSize
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.SpectralStep

namespace MaynardReduction
open Real

theorem FouvryRange.qr {n q r t x : ℝ} (h : FouvryRange n q r t) (hx : 1 < x) :
    (x^q)^2*(x^r)^2*(x^t)^8 ≤ x*x^n := by
  have hp : 0 < x := by linarith
  rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_mul_natCast hp.le,
    ← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp,← Real.rpow_add hp]
  have hh : x*x^n = x^(1+n) := by rw [Real.rpow_add hp,Real.rpow_one]
  rw [hh]
  apply Real.rpow_le_rpow_of_exponent_le hx.le
  push_cast
  linarith only [h.collision]

namespace FactorRow

structure Scales (x N Q R B : ℝ) : Prop where
  x_pos : 0 < x
  n_pos : 0 < N
  q_pos : 0 < Q
  r_pos : 0 < R
  slack : 1 ≤ B
  level : Q^2*R^2*B^8 ≤ x*N

noncomputable def target (N Q R B : ℝ) := R^2*N^4/(Q*B^4)

variable {x N Q R B J C : ℝ}

theorem Scales.frequency (h : Scales x N Q R B) :
    Q*R^2*N*B/x ≤ N*(N/Q) := by
  obtain ⟨hx,hn,hq,hr,hb,hl⟩ := h
  have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb (show 1 ≤ 8 by decide))
    (show 0 ≤ Q^2*R^2 by positivity)
  rw [pow_one] at h1
  have h2 := mul_le_mul_of_nonneg_right (h1.trans hl) hn.le
  field_simp
  nlinarith only [h1.trans hl,h2]

theorem Scales.zero_cost (h : Scales x N Q R B) :
    B * Q * (Q*R^2*N*B/x) * (N/Q) * N * R^2 ≤ target N Q R B := by
  obtain ⟨hx,hn,hq,hr,hb,hl⟩ := h
  have hb' : 0 < B := by linarith
  have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb (show 6 ≤ 8 by decide))
    (show 0 ≤ Q^2*R^2 by positivity)
  unfold target
  field_simp
  linarith only [h1.trans hl]

theorem Scales.nonzero_cost (h : Scales x N Q R B)
    (hj : J * Q^3 * B^14 ≤ 7*x^2*N^2) :
    B^3*J * (B*(Q*R^2*N*B/x)^2*N^2*(N/Q)^2*Q) ≤ 7*(target N Q R B)^2 := by
  obtain ⟨hx,hn,hq,hr,hb,_⟩ := h
  have hb' : 0 < B := by linarith
  unfold target
  field_simp
  linarith only [hj]


theorem Fouvry_scales {n q r t x : ℝ} (h : FouvryRange n q r t) (hx : 1 < x) :
    Scales x (x^n) (x^q) (x^r) (x^t) := by
  have hx' : 0 < x := by linarith
  exact ⟨hx',by positivity,by positivity,by positivity,
    Real.one_le_rpow hx.le h.pos.le,h.qr hx⟩

structure CardRanges (H U K V : Finset ℤ) (x N Q R B : ℝ) : Prop where
  freq : (H.card : ℝ) ≤ 4 * (Q*R^2*N*B/x)
  first : (U.card : ℝ) ≤ 4*N
  step : (K.card : ℝ) ≤ 4*(N/Q)
  modulus : (V.card : ℝ) ≤ 4*Q

variable {H U K V : Finset ℤ}

theorem Scales.mass_cost (h : Scales x N Q R B) (hc : CardRanges H U K V x N Q R B)
    (hj : 0 ≤ J) (hs : J * Q^3 * B^14 ≤ 7*x^2*N^2) (hC : 0 ≤ C) :
    √(B^3*J * (C*B * mainCount H U K V)) ≤
      √(7 * 4^7 * C) * target N Q R B := by
  have ht := h.nonzero_cost hs
  obtain ⟨hx,hn,hq,hr,hb,_⟩ := h
  have hb' : 0 < B := by linarith
  obtain ⟨hf,hu,hk,hv⟩ := hc
  have hm : (mainCount H U K V : ℝ) ≤
      (4*(Q*R^2*N*B/x))^2*(4*N)^2*(4*(N/Q))^2*(4*Q) := by
    unfold mainCount
    push_cast
    gcongr
  have ht' : 0 ≤ target N Q R B := by unfold target; positivity
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm
    (show 0 ≤ C*B by positivity)) (show 0 ≤ B^3*J by positivity)).trans
  have hmul := mul_le_mul_of_nonneg_left ht (show 0 ≤ 4^7*C by positivity)
  linarith only [hmul]

theorem Scales.trivial_cost (h : Scales x N Q R B) (hc : CardRanges H U K V x N Q R B)
    (hC : 0 ≤ C) :
    C*B * V.card * H.card * K.card * U.card * (4*R^2) ≤
      4^5*C*target N Q R B := by
  have ht := h.zero_cost
  obtain ⟨hx,hn,hq,hr,hb,_⟩ := h
  have hb' : 0 < B := by linarith
  obtain ⟨hf,hu,hk,hv⟩ := hc
  calc
    _ ≤ C*B * (4*Q) * (4*(Q*R^2*N*B/x)) * (4*(N/Q)) * (4*N) * (4*R^2) := by gcongr
    _ = 4^5*C*(B * Q * (Q*R^2*N*B/x) * (N/Q) * N * R^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ht (by positivity)


/-- Reduction of a block of the expanded sum to a squared spectral estimate. -/
theorem fouvry_block (hdiv : DivisorInput) {t : ℝ} (ht : 0 < t) :
    ∃ A : ℝ, 0 < A ∧ ∀ {X : ℕ} {x n q r J : ℝ}
      {L H U K V : Finset ℤ} {a : ℤ} {S : Finset FactorRow} {w : Weight} {g : Kernel},
      1 < x → 2 ≤ X → (X : ℝ) ≤ x → FouvryRange n q r t →
      CardRanges H U K V x (x^n) (x^q) (x^r) (x^t) →
      a ≠ 0 → (∀ b ∈ S, b.Good) → (∀ b ∈ S, IsCoprime b.m b.j) →
      (∀ b ∈ S, b.Ranges U K V) → (∀ b ∈ S, Height X b) →
      (∀ h ∈ H, h.natAbs ≤ X) → H.card ≤ U.card*K.card →
      (0 : ℤ) ∉ H → (0 : ℤ) ∉ L → Bounded S H w →
      (∀ b ∈ S, ‖g 0 b.st‖ ≤ 4*(x^r)^2) → 0 ≤ J →
      J ≤ 2*(x^r)^2*(x^n)^8 + 3*(x^r)^4*(x^n)^8/x +
        (x^r)^3*(x^n)^5 + (x^r)^4*(x^n)^5/√x →
      BlockBound L S g ((x^t)^3*J) →
      ‖phaseSum S H (insert 0 L) a w g‖ ≤ A * target (x^n) (x^q) (x^r) (x^t) := by
  obtain ⟨C,hC,h⟩ := block_estimate hdiv ht
  refine ⟨4^5*C + √(7*4^7*C),by positivity,?_⟩
  intro X x n q r J L H U K V a S w g hx hX hXx hf hcard ha hg hc hr hs hh hsmall hn hl hw hzero hj hsize hblock
  have hx' : 0 < x := by linarith
  have hsc := Fouvry_scales hf hx
  have hbudget := hf.spectral hx hsize
  have hb : J*(x^q)^3*(x^t)^14 ≤ 7*x^2*(x^n)^2 := by
    have he : (x^t)^14 = x^(14*t) := by
      rw [← Real.rpow_mul_natCast hx'.le]
      push_cast
      ring_nf
    rw [he]
    exact hbudget
  have hp : (X : ℝ)^t ≤ x^t := Real.rpow_le_rpow (by positivity) hXx ht.le
  apply (h hX ha hg hc hr hs hh hsmall hn hl hw (by positivity) hzero (by positivity) hblock).trans
  rw [add_mul]
  apply add_le_add
  · apply le_trans _ (hsc.trivial_cost hcard hC.le)
    gcongr
  · apply le_trans _ (hsc.mass_cost hcard hj hb hC.le)
    gcongr

end FactorRow

end MaynardReduction
