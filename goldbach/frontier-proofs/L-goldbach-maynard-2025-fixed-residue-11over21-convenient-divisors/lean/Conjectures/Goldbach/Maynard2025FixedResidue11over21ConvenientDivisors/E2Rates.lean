import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleMass
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.Mass
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.DivisorBound

/-
Section 18. A common exponent certificate for both unequal-row bounds.
The ranges are those of TripleRoughBFIExp in Goldbach commit
10ed3398bc0117481174ea2782e043bb1e15d31a (Meredith2328), but we allow
small errors in dyadic coordinates and avoid enumerating all max branches.
In particular the second frequency never exceeds the varying level. The
shortness h ≤ 5(l+e)/7 simultaneously absorbs the two compressed penalties.
-/

namespace MaynardReduction.TripleSpectrum.Rate

open Real
open scoped BigOperators

noncomputable section

structure Range (ε q k l e h : ℝ) : Prop where
  pos : 0 < ε
  small : ε ≤ 1 / 1000
  qlo : 1 / 2 - ε / 2 ≤ q
  qhi : q ≤ 11 / 21
  order : l ≤ k
  product : q + ε ≤ k + l
  switch : e = max 0 (2 * k + l - (1 - ε / 2))
  hpos : 0 ≤ h
  hhi : h ≤ q + k + l - 1 + ε / 50
  region :
    (k + l ≤ 4 / 7 - ε ∧ k ≤ 3 / 4 * (k + l)) ∨
    (1 / 7 ≤ l ∧ k ≤ 3 / 7 + ε ∧ k + l ≤ 3 / 5 + ε ∧ k + 4 * l ≤ 26 / 21 + 2 * ε)

variable {ε q k l e h : ℝ}

theorem Range.switch_nonneg (R : Range ε q k l e h) : 0 ≤ e :=
  (le_max_left _ _).trans_eq R.switch.symm

theorem Range.switch_lower (R : Range ε q k l e h) :
    2 * k + l - (1 - ε / 2) ≤ e :=
  (le_max_right _ _).trans_eq R.switch.symm

theorem Range.product_hi (R : Range ε q k l e h) : k + l ≤ 3 / 5 + ε := by
  rcases R.region with ⟨hm, _⟩ | ⟨_, _, hm, _⟩
  · linarith only [hm, R.pos]
  · exact hm

theorem Range.long (R : Range ε q k l e h) : 1 / 8 ≤ l := by
  rcases R.region with ⟨_, hk⟩ | ⟨hl, _⟩
  · linarith only [R.qlo, R.product, R.pos, hk]
  · linarith only [hl]

theorem Range.frequency_gap (R : Range ε q k l e h) : h ≤ l - 1 / 25 := by
  have hk : k ≤ 3 / 7 + ε := by
    rcases R.region with ⟨hm, hk⟩ | ⟨_, hk, _⟩
    · linarith only [hm, hk, R.pos]
    · exact hk
  linarith only [R.hhi, R.qhi, hk, R.small]

theorem Range.frequency_short (R : Range ε q k l e h) : 7 * h ≤ 5 * (l + e) := by
  have hh : h ≤ 1 / 42 + (l + e) / 2 := by
    linarith only [R.hhi, R.qhi, R.switch_lower, R.pos]
  linarith only [hh, R.long, R.switch_nonneg]

theorem Range.endpoints (R : Range ε q k l e h) :
    e + k + 5 * l / 2 ≤ 1 - 7 * ε / 4 ∧
    e + k / 2 + 5 * l / 4 ≤ 1 / 2 - 7 * ε / 8 := by
  rcases R.region with ⟨hm, hk⟩ | ⟨_, hk, hm, hb⟩
  · have hz : e = 0 := by
      rw [R.switch, max_eq_left]
      linarith only [hm, hk, R.pos]
    constructor <;> linarith only [hz, R.order, hm]
  · rcases max_cases (0 : ℝ) (2 * k + l - (1 - ε / 2)) with ⟨he, _⟩ | ⟨he, _⟩
    · have hz := R.switch.trans he
      constructor <;> linarith only [hz, hm, hb, R.small]
    · have hz := R.switch.trans he
      constructor <;> linarith only [hz, hm, hk, R.order, R.small]

structure Exponents where
  pref : ℝ
  y : ℝ
  z₁ : ℝ
  z₂ : ℝ
  s₁ : ℝ
  s₂ : ℝ

def Exponents.debit (F : Exponents) : ℝ :=
  F.pref + max 0 ((2 * F.y - F.z₁ - F.z₂) / 4) + F.s₁ / 2 + F.s₂ / 2

theorem Exponents.debit_le (F : Exponents) (d : ℝ)
    (h₀ : F.pref + F.s₁ / 2 + F.s₂ / 2 ≤ d)
    (h₁ : F.pref + (2 * F.y - F.z₁ - F.z₂) / 4 + F.s₁ / 2 + F.s₂ / 2 ≤ d) :
    F.debit ≤ d := by
  unfold debit
  rcases le_total ((2 * F.y - F.z₁ - F.z₂) / 4) 0 with hr | hr
  · rw [max_eq_left hr, add_zero]
    exact h₀
  · rw [max_eq_right hr]
    exact h₁

-- r is the switched modulus; g,n,s denote the common e, common n,
-- and Mobius divisor exponents. p,m are the two dyadic frequencies.
structure SliceRange (ε q k l e h r g n s p m : ℝ) : Prop where
  rpos : 0 ≤ r
  rhi : r ≤ k + l - q - e + ε / 1000
  gpos : 0 ≤ g
  ghi : g ≤ e + ε / 1000
  npos : 0 ≤ n
  support : r + g + n ≤ l + ε / 1000
  spos : 0 ≤ s
  shi : s ≤ r + g + ε / 1000
  phi : p ≤ r + 2 * e - g + l + ε / 1000
  mhi : m ≤ h + (e - g + (l - n)) + ε / 1000

variable {r g n s p m : ℝ}

theorem SliceRange.levels (b : SliceRange ε q k l e h r g n s p m) (R : Range ε q k l e h) :
    let z := 2 * (e - g + (l - n)) + n + s
    m ≤ z ∧ max 0 (p - z) ≤ 2 * ε / 1000 := by
  intro z
  dsimp only [z]
  refine ⟨?_, max_le ?_ ?_⟩
  · linarith only [b.mhi, b.ghi, b.spos, R.frequency_gap, R.small]
  · linarith only [R.pos]
  · linarith only [b.phi, b.support, b.spos]

theorem SliceRange.compressed_penalties (b : SliceRange ε q k l e h r g n s p m)
    (R : Range ε q k l e h)
    (hb : m ≤ e - g + (l - n) + ε / 1000 ∨ e - g + (l - n) ≤ h + ε / 1000) :
    let u := e - g + (l - n)
    max 0 (h - u) ≤ n + ε / 1000 ∧
      m - u + max 0 (h - u) ≤ 5 * n / 2 + 4 * g + 4 * ε / 1000 := by
  intro u
  have h₁ : max 0 (h - u) ≤ n + ε / 1000 := by
    dsimp only [u]
    refine max_le ?_ ?_
    · linarith only [b.npos, R.pos]
    · linarith only [R.frequency_gap, b.ghi]
  refine ⟨h₁, ?_⟩
  dsimp only [u] at h₁ ⊢
  rcases hb with hm | hh
  · linarith only [hm, h₁, b.npos, b.gpos, R.pos]
  · rcases max_cases (0 : ℝ) (h - (e - g + (l - n))) with ⟨hv, _⟩ | ⟨hv, _⟩ <;>
      linarith only [hv, hh, b.mhi, R.frequency_short, b.gpos, R.pos]

def unequal (polar : Bool) (k l e h r g n s p m : ℝ) : Exponents :=
  let b := r + 2 * e - g
  let u := e - g + (l - n)
  let level := 2 * u + n
  let M := level + s
  ⟨r + k - b + level / 2, k + l + level / 2 - (p + m) / 2,
    M - b, if polar then s + n + u + h else max 0 (M - m),
    level + p + max 0 (p - M),
    max 0 (m - M) + n + m + h + u + if polar then s else max 0 (h - u)⟩

set_option maxHeartbeats 1400000 in
theorem unequal_debit (R : Range ε q k l e h) (b : SliceRange ε q k l e h r g n s p m)
    (polar : Bool)
    (hb : polar = false →
      m ≤ e - g + (l - n) + ε / 1000 ∨ e - g + (l - n) ≤ h + ε / 1000) :
    (unequal polar k l e h r g n s p m).debit ≤ 2 * k + 3 * l - 4 * ε / 5 := by
  have hz : m ≤ 2 * (e - g + (l - n)) + n + s ∧
      max 0 (p - (2 * (e - g + (l - n)) + n + s)) ≤ 2 * ε / 1000 := b.levels R
  have hm := max_eq_left (sub_nonpos.mpr hz.1)
  have hm' := max_eq_right (sub_nonneg.mpr hz.1)
  obtain ⟨h₀, h₁⟩ := R.endpoints
  cases polar
  · have he : max 0 (h - (e - g + (l - n))) ≤ n + ε / 1000 ∧
        m - (e - g + (l - n)) + max 0 (h - (e - g + (l - n))) ≤ 5 * n / 2 + 4 * g + 4 * ε / 1000 :=
      b.compressed_penalties R (hb rfl)
    apply Exponents.debit_le <;>
      simp only [unequal, Bool.false_eq_true, ↓reduceIte, hm, hm']
    · linarith only [h₀, hz.2, he.1, b.phi, b.mhi, b.rpos, b.rhi, R.hhi, b.gpos, b.npos, R.pos]
    · linarith only [h₁, hz.2, he.2, b.phi, b.rhi, R.hhi, b.spos, R.pos]
  · apply Exponents.debit_le <;>
      simp only [unequal, ↓reduceIte, hm]
    · linarith only [h₀, hz.2, b.phi, b.mhi, b.rhi, b.shi, R.hhi, b.gpos, b.npos, R.pos]
    · linarith only [h₁, hz.2, b.phi, b.mhi, b.rhi, R.hhi, b.gpos, b.npos, R.pos]

def equal (k l e h r g s p m : ℝ) : Exponents :=
  let b := r + 2 * e - g
  let level := l + 2 * (e - g)
  let M := level + s
  let idx := b + l
  ⟨r + k - b + level / 2, k + l + level / 2 - (p + m) / 2,
    max 0 (M - p), max 0 (M - m),
    max 0 (p - M) + idx + p,
    max 0 (m - M) + idx + 2 * h + max 0 (h - (e - g))⟩

set_option maxHeartbeats 1200000 in
theorem equal_debit (R : Range ε q k l e h)
    (hr : 0 ≤ r) (hrhi : r ≤ k + l - q - e + ε / 1000)
    (hg : 0 ≤ g) (hghi : g ≤ e + ε / 1000) (hs : 0 ≤ s)
    (hp : p ≤ r + 2 * e - g + l + ε / 1000)
    (hm : m ≤ h + (e - g) + ε / 1000) :
    (equal k l e h r g s p m).debit ≤ 2 * k + 3 * l - 1 / 50 := by
  let M := l + 2 * (e - g) + s
  have hm₀ : m ≤ M := by dsimp only [M]; linarith only [hm, hghi, hs, R.frequency_gap, R.small]
  have ht : max 0 (p - M) ≤ r + g + ε / 1000 := by
    dsimp only [M]
    refine max_le ?_ ?_
    · linarith only [hr, hg, R.pos]
    · linarith only [hp, hs]
  have hu : max 0 (h - (e - g)) ≤ h + ε / 1000 := by
    refine max_le ?_ ?_
    · linarith only [R.hpos, R.pos]
    · linarith only [hghi]
  have hpos : max 0 (M - p) = M - p + max 0 (p - M) := by
    rcases le_total p M with hpm | hpm
    · rw [max_eq_right (sub_nonneg.mpr hpm), max_eq_left (sub_nonpos.mpr hpm), add_zero]
    · rw [max_eq_left (sub_nonpos.mpr hpm), max_eq_right (sub_nonneg.mpr hpm)]
      ring
  have hm₁ := max_eq_left (sub_nonpos.mpr hm₀)
  have hm₂ := max_eq_right (sub_nonneg.mpr hm₀)
  dsimp only [M] at ht hpos hm₁ hm₂
  apply Exponents.debit_le <;> simp only [equal, hpos, hm₁, hm₂]
  · linarith only [ht, hu, hp, hrhi, R.hhi, R.product_hi, R.qlo, R.small, hg]
  · linarith only [ht, hu, hp, hrhi, R.hhi, R.product_hi, R.qlo, R.switch_lower, R.small, hg, hs, R.pos]

open Erdos287 Erdos287.PairPrimeMoment Erdos287.DIMellin
open MaynardReduction.TripleSpectrum.Raised.Additive
open scoped Classical

-- Pass directly from the finite real-valued packet prices to the exponent
-- ledger. These four scalar comparisons do not involve any spectral sums.
def front (A : SpectralWindow) (R : ℝ) : ℝ :=
  R * A.D / (A.Bmin * A.C) * A.high

def coefficient (A : SpectralWindow) (P Q : ℝ) : ℝ :=
  80 * A.weight * (10 ^ 20 * fixedSourceConstant ^ 8 * Real.exp 200) *
    (1 + Real.log (2 * A.cap P Q))

def load (A : SpectralWindow) (P E M : ℝ) : ℝ :=
  max ((1 + P / A.M) * E) (Real.exp 301000 * (1 + P / A.M) * E + M)

theorem coefficient_nonneg (A : SpectralWindow) (P Q : ℝ) : 0 ≤ coefficient A P Q := by
  have hw := A.wnn
  have hc : 1 ≤ A.cap P Q := le_max_left _ _
  have hl : 0 ≤ Real.log (2 * A.cap P Q) := Real.log_nonneg (by linarith only [hc])
  unfold coefficient
  positivity

theorem quartic {x z y t : ℝ} (hx : 1 ≤ x) (hz : 1 ≤ z)
    (hy : y ≤ z ^ 4 * x ^ t) :
    max 1 (Real.sqrt (Real.sqrt y)) ≤ z * x ^ (max 0 (t / 4)) := by
  have hx' := zero_lt_one.trans_le hx
  have hz' := zero_lt_one.trans_le hz
  refine max_le (one_le_mul_of_one_le_of_one_le hz
    (Real.one_le_rpow hx (le_max_left _ _))) ?_
  have hr : z ^ 4 * x ^ t = (z * x ^ (t / 4)) ^ 4 := by
    rw [mul_pow, ← Real.rpow_mul_natCast hx'.le, show t / 4 * ((4 : ℕ) : ℝ) = t by push_cast; ring]
  have hpos : 0 ≤ z * x ^ (t / 4) := by positivity
  have hs := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (hy.trans_eq hr))
  rw [show 4 = 2 * 2 by rfl, pow_mul, Real.sqrt_sq (sq_nonneg _), Real.sqrt_sq hpos] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx
    (le_max_right _ _)) hz'.le)

theorem root_scale {x z y t : ℝ} (hx : 0 < x) (hz : 0 ≤ z)
    (hy : y ≤ z ^ 2 * x ^ t) : Real.sqrt y ≤ z * x ^ (t / 2) := by
  have hr : z ^ 2 * x ^ t = (z * x ^ (t / 2)) ^ 2 := by
    rw [mul_pow, ← Real.rpow_mul_natCast hx.le, show t / 2 * ((2 : ℕ) : ℝ) = t by push_cast; ring]
  exact (Real.sqrt_le_sqrt (hy.trans_eq hr)).trans_eq (Real.sqrt_sq (by positivity))

structure Scale (A : SpectralWindow) (F : Exponents)
    (x R P Q Z₁ Z₂ EA EB MA MB U V W T : ℝ) : Prop where
  pref : front A R ≤ U * x ^ F.pref
  y : A.cap P Q ^ 2 / (Z₁ * Z₂) ≤ V ^ 4 * x ^ (2 * F.y - F.z₁ - F.z₂)
  firstLoad : load A P EA MA ≤ W ^ 2 * x ^ F.s₁
  secondLoad : load A Q EB MB ≤ T ^ 2 * x ^ F.s₂

set_option maxHeartbeats 1400000 in
theorem price_power {A : SpectralWindow} {F : Exponents}
    {x R P Q Z₁ Z₂ EA EB MA MB U V W T d : ℝ}
    (hx : 1 ≤ x) (hR : 0 ≤ R) (hV : 1 ≤ V) (hW : 0 ≤ W) (hT : 0 ≤ T)
    (hs : Scale A F x R P Q Z₁ Z₂ EA EB MA MB U V W T) (hd : F.debit ≤ d) :
    R * A.price P Q Z₁ Z₂ EA EB MA MB ≤
      coefficient A P Q * U * V * W * T * x ^ d := by
  let va := (1 + P / A.M) * EA
  let vb := (1 + Q / A.M) * EB
  let ea := Real.exp 301000 * (1 + P / A.M) * EA + MA
  let eb := Real.exp 301000 * (1 + Q / A.M) * EB + MB
  let g := A.loss P Q Z₁ Z₂
  let B := coefficient A P Q
  have hx' := zero_lt_one.trans_le hx
  have hg : 1 ≤ g := A.loss_one P Q Z₁ Z₂
  have hb : 0 ≤ B := coefficient_nonneg _ _ _
  have hf : 0 ≤ front A R :=
    mul_nonneg (div_nonneg (mul_nonneg hR A.Dpos.le) (mul_nonneg A.bpos.le A.Cpos.le)) A.high_nn
  have hu : 0 ≤ U := nonneg_of_mul_nonneg_left (hf.trans hs.pref) (Real.rpow_pos_of_pos hx' _)
  have hv := zero_lt_one.trans_le hV
  have h₀ := root_scale hx' hW ((show va ≤ load A P EA MA from le_max_left _ _).trans hs.firstLoad)
  have h₁ := root_scale hx' hT ((show vb ≤ load A Q EB MB from le_max_left _ _).trans hs.secondLoad)
  have h₂ := root_scale hx' hW ((show ea ≤ load A P EA MA from le_max_right _ _).trans hs.firstLoad)
  have h₃ := root_scale hx' hT ((show eb ≤ load A Q EB MB from le_max_right _ _).trans hs.secondLoad)
  let Z := max 0 ((2 * F.y - F.z₁ - F.z₂) / 4)
  have hg' : g ≤ V * x ^ Z := quartic hx hV hs.y
  let X := W * x ^ (F.s₁ / 2)
  let Y := T * x ^ (F.s₂ / 2)
  have hX : 0 ≤ X := by unfold X; positivity
  have hY : 0 ≤ Y := by unfold Y; positivity
  have hw : 0 ≤ g := zero_le_one.trans hg
  have ht : Real.sqrt va * Real.sqrt vb + g * Real.sqrt ea * Real.sqrt eb ≤
      2 * g * X * Y := by
    have hf₀ : Real.sqrt va * Real.sqrt vb ≤ g * X * Y := by
      rw [mul_assoc g]
      exact (mul_le_mul h₀ h₁ (Real.sqrt_nonneg _) hX).trans
        (le_mul_of_one_le_left (mul_nonneg hX hY) hg)
    have hf₁ : g * Real.sqrt ea * Real.sqrt eb ≤ g * X * Y :=
      mul_le_mul (mul_le_mul_of_nonneg_left h₂ hw) h₃ (Real.sqrt_nonneg _) (mul_nonneg hw hX)
    exact (add_le_add hf₀ hf₁).trans_eq (by ring)
  calc
    _ = B / 2 * front A R *
        (Real.sqrt va * Real.sqrt vb + g * Real.sqrt ea * Real.sqrt eb) := by
      dsimp only [B, coefficient, front, SpectralWindow.price, va, vb, ea, eb, g]
      ring
    _ ≤ B / 2 * front A R * (2 * g * X * Y) :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    _ = B * front A R * g * X * Y := by ring
    _ ≤ B * (U * x ^ F.pref) * (V * x ^ Z) * X * Y :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left hs.pref hb) hg' hw (by positivity)) hX) hY
    _ = B * U * V * W * T * x ^ F.debit := by
      dsimp only [X, Y, Exponents.debit, Z]
      rw [Real.rpow_add hx', Real.rpow_add hx', Real.rpow_add hx']
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx hd) (by positivity)

theorem natural_load (A : SpectralWindow) (P E : ℝ) (hp : 0 ≤ P) (he : 0 ≤ E) {M : ℝ}
    (hm : M ≤ A.naturalMass P E) :
    load A P E M ≤ (Real.exp 301000 + 100000000) * ((1 + P / A.M) * E) := by
  have h₀ := A.Mpos
  refine max_le ?_ ?_
  · exact le_mul_of_one_le_left (by positivity) (by linarith only [Real.exp_pos 301000])
  · unfold SpectralWindow.naturalMass at hm
    linarith only [hm]

-- Raising the first column costs only a divisor and a logarithmic factor
-- times the square of the Fourier truncation ratio. No power of B is lost.
def directPart (Z : ℝ) : ℝ :=
  2 * Real.exp 301200 * (1 + Real.log (2 * Z)) * 10000000000000

def additivePart (B : ℕ) (Z P C D : ℝ) : ℝ :=
  144 * density6Cost * (1 + raisedShift B P C D) ^ 2 *
    ((10 : ℝ) ^ 11 * divisorEnvelope B P Z ^ 2 * (1 + Real.log (10 ^ 8 * P * Z)) ^ 2)

def raisedShape (N B : ℕ) (P C D : ℝ) : ℝ :=
  let Z := (N : ℝ) / B
  64 * (16 * (directPart Z * 3 + additivePart B Z P C D * 2))

set_option maxHeartbeats 1200000 in
theorem raised_shape {N B : ℕ} {M P : ℝ} (hB : 0 < B) (hBN : B ≤ N)
    (hM : 0 < M) (hMN : M ≤ N) (hP : 0 ≤ P) (C D : ℝ) :
    raisedBudget N B P C D ≤ raisedShape N B P C D * ((1 + P / M) * P) := by
  let Z := (N : ℝ) / B
  have hZ : 1 ≤ Z := (one_le_div (Nat.cast_pos.mpr hB : (0 : ℝ) < B)).mpr
    (Nat.cast_le.mpr hBN)
  have hl := Real.log_nonneg (show 1 ≤ 2 * Z by linarith only [hZ])
  have h₁ : 0 ≤ directPart Z := by unfold directPart; positivity
  have h₂ : 0 ≤ additivePart B Z P C D := by
    have ht := density6Cost_nonneg
    unfold additivePart
    positivity
  have hp := div_le_div_of_nonneg_left hP hM hMN
  have ht : 1 + 2 * P / (N : ℝ) ≤ 2 * (1 + P / M) := by rw [mul_div_assoc]; linarith only [hp]
  calc
    _ = 64 * (16 * (directPart Z * 3 * ((1 + P / (N : ℝ)) * P) +
        additivePart B Z P C D * ((1 + 2 * P / (N : ℝ)) * P))) := by
      dsimp only [raisedBudget, directPart, additivePart, Z]
      ring
    _ ≤ 64 * (16 * (directPart Z * 3 * ((1 + P / M) * P) +
        additivePart B Z P C D * (2 * (1 + P / M) * P))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (add_le_add le_rfl hp) hP) (by positivity)) (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right ht hP) h₂)) (by norm_num)) (by norm_num)
    _ = _ := by dsimp only [raisedShape, Z]; ring

def roof {ι : Type*} (Idx : Finset ι) (f : ι → ℝ) : ℝ :=
  (insert 0 (Idx.image f)).sup' (Finset.insert_nonempty _ _) id

theorem roof_nonneg {ι : Type*} (Idx : Finset ι) (f : ι → ℝ) : 0 ≤ roof Idx f :=
  Finset.le_sup' (f := id) (Finset.mem_insert_self (0 : ℝ) (Idx.image f))

theorem roof_le {ι : Type*} {Idx : Finset ι} {f : ι → ℝ} {c : ℝ}
    (h : 0 ≤ c) (hc : ∀ i ∈ Idx, f i ≤ c) : roof Idx f ≤ c := by
  unfold roof
  refine Finset.sup'_le _ _ fun b hb => ?_
  rcases Finset.mem_insert.mp hb with rfl | hb
  · exact h
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb
    exact hc i hi

theorem le_roof {ι : Type*} {Idx : Finset ι} (f : ι → ℝ) {i : ι} (hi : i ∈ Idx) :
    f i ≤ roof Idx f :=
  Finset.le_sup' (f := id) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f hi))

def firstShape {ι : Type*} (Idx : Finset ι) (f : ι → CRTLabel) (A : SpectralWindow) (P : ℝ) : ℝ :=
  2 * (1 + Real.exp 301000) +
    roof Idx fun i => raisedShape ((f i).r₂ * (f i).S) (f i).B P A.C A.D

theorem first_energy {ι : Type*} (Idx : Finset ι) {P : ℝ} (hP : 0 ≤ P) :
    firstEnergy Idx P ≤ 2 * ((Idx.card : ℝ) * P) :=
  (mul_le_mul_of_nonneg_left (frequencyWindow_card hP) (Nat.cast_nonneg _)).trans_eq (by ring)

theorem first_shape {ι : Type*} (Idx : Finset ι) (f : ι → CRTLabel)
    (A : SpectralWindow) (w : ι → ℂ) {P : ℝ} (hP : 0 ≤ P)
    (hv : ∀ i ∈ Idx, (f i).Valid) (hfit : ∀ i ∈ Idx, A.Fits (f i) (w i)) :
    load A P (firstEnergy Idx P) (raisedEnergy Idx f A P) ≤
      firstShape Idx f A P * ((1 + P / A.M) * ((Idx.card : ℝ) * P)) := by
  let F := fun i => raisedShape ((f i).r₂ * (f i).S) (f i).B P A.C A.D
  let Z := (1 + P / A.M) * ((Idx.card : ℝ) * P)
  have hM := A.Mpos
  have hz : 0 ≤ Z := by unfold Z; positivity
  have hb := roof_nonneg Idx F
  have h₁ : raisedEnergy Idx f A P ≤ roof Idx F * Z := by
    calc
      _ ≤ ∑ _i ∈ Idx, roof Idx F * ((1 + P / A.M) * P) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hB := Nat.cast_pos.mp (A.bpos.trans_le (hfit i hi).bmin)
        exact (raised_shape hB (hv i hi).one_lt_and_scale.2 hM (hfit i hi).level hP A.C A.D).trans
          (mul_le_mul_of_nonneg_right (le_roof F hi) (by positivity))
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; unfold Z; ring
  have h₂ : (1 + P / A.M) * firstEnergy Idx P ≤ 2 * Z :=
    (mul_le_mul_of_nonneg_left (first_energy Idx hP) (by positivity)).trans_eq (by unfold Z; ring)
  change _ ≤ (2 * (1 + Real.exp 301000) + roof Idx F) * Z
  refine max_le (h₂.trans (mul_le_mul_of_nonneg_right
    (by linarith only [hb, Real.exp_pos 301000]) hz)) ?_
  rw [mul_assoc (Real.exp 301000)]
  exact (add_le_add (mul_le_mul_of_nonneg_left h₂ (Real.exp_pos 301000).le) h₁).trans
    (by linarith only [hz])

theorem polar_load (A : SpectralWindow) {Q E : ℝ} (hq : 0 ≤ Q) (he : 0 ≤ E) :
    load A Q E E ≤ (Real.exp 301000 + 100000000) * ((1 + Q / A.M) * E) := by
  refine natural_load A Q E hq he ?_
  have hm := A.Mpos
  exact le_mul_of_one_le_left he ((one_le_mul_of_one_le_of_one_le
    (by norm_num) (le_add_of_nonneg_right (by positivity))) :
      (1 : ℝ) ≤ 100000000 * (1 + Q / A.M))

-- Positive monomials with explicit costs. The lower convention keeps
-- reciprocals out of all costs until the square roots are taken.
structure Up (x y c i : ℝ) : Prop where
  xpos : 0 < x
  nonneg : 0 ≤ y
  le : y ≤ c * x ^ i

structure Lo (x y c i : ℝ) : Prop where
  xpos : 0 < x
  pos : 0 < y
  le : x ^ i ≤ c * y

section

variable {x y z c d i j : ℝ}

theorem Up.cnn (a : Up x y c i) : 0 ≤ c :=
  nonneg_of_mul_nonneg_left (a.nonneg.trans a.le) (Real.rpow_pos_of_pos a.xpos _)

theorem Lo.cpos (a : Lo x y c i) : 0 < c :=
  pos_of_mul_pos_left ((Real.rpow_pos_of_pos a.xpos _).trans_le a.le) a.pos.le

theorem Up.unit (hx : 0 < x) (hy : y = x ^ i) : Up x y 1 i :=
  ⟨hx, by rw [hy]; exact (Real.rpow_pos_of_pos hx _).le, by rw [hy, one_mul]⟩

theorem Lo.unit (hx : 0 < x) (hy : y = x ^ i) : Lo x y 1 i :=
  ⟨hx, by rw [hy]; exact Real.rpow_pos_of_pos hx _, by rw [hy, one_mul]⟩

theorem Up.tighten (a : Up x y c i) (hy : 0 ≤ z) (h : z ≤ y) : Up x z c i :=
  ⟨a.xpos, hy, h.trans a.le⟩

theorem Up.replace (a : Up x y c i) (hd : c ≤ d) (hj : i = j) : Up x y d j :=
  ⟨a.xpos, a.nonneg, a.le.trans (by
    rw [hj]
    exact mul_le_mul_of_nonneg_right hd (Real.rpow_pos_of_pos a.xpos _).le)⟩

theorem Lo.replace (a : Lo x y c i) (hd : c ≤ d) (hj : i = j) : Lo x y d j :=
  ⟨a.xpos, a.pos, by rw [← hj]; exact a.le.trans (mul_le_mul_of_nonneg_right hd a.pos.le)⟩

theorem Up.constLeft (a : Up x y c i) (h : 0 ≤ d) : Up x (d * y) (d * c) i :=
  ⟨a.xpos, mul_nonneg h a.nonneg,
    (mul_le_mul_of_nonneg_left a.le h).trans_eq (mul_assoc _ _ _).symm⟩

theorem Up.constRight (a : Up x y c i) (h : 0 ≤ d) : Up x (y * d) (c * d) i := by
  rw [mul_comm y, mul_comm c]
  exact a.constLeft h

theorem Up.mul (a : Up x y c i) (b : Up x z d j) : Up x (y * z) (c * d) (i + j) := by
  refine ⟨a.xpos, mul_nonneg a.nonneg b.nonneg, ?_⟩
  rw [Real.rpow_add a.xpos]
  exact (mul_le_mul a.le b.le b.nonneg (a.nonneg.trans a.le)).trans_eq (by ring)

theorem Lo.mul (a : Lo x y c i) (b : Lo x z d j) : Lo x (y * z) (c * d) (i + j) := by
  refine ⟨a.xpos, mul_pos a.pos b.pos, ?_⟩
  rw [Real.rpow_add a.xpos]
  exact (mul_le_mul a.le b.le (Real.rpow_pos_of_pos a.xpos _).le
    (mul_pos a.cpos a.pos).le).trans_eq (by ring)

theorem Up.div (a : Up x y c i) (b : Lo x z d j) : Up x (y / z) (c * d) (i - j) := by
  refine ⟨a.xpos, div_nonneg a.nonneg b.pos.le, ?_⟩
  rw [Real.rpow_sub a.xpos, ← mul_div_assoc, div_le_div_iff₀ b.pos
    (Real.rpow_pos_of_pos a.xpos _)]
  exact (mul_le_mul a.le b.le (Real.rpow_pos_of_pos a.xpos _).le
    (a.nonneg.trans a.le)).trans_eq (by ring)

theorem Lo.div (a : Lo x y c i) (b : Up x z d j) (hz : 0 < z) :
    Lo x (y / z) (c * d) (i - j) := by
  refine ⟨a.xpos, div_pos a.pos hz, ?_⟩
  rw [Real.rpow_sub a.xpos, ← mul_div_assoc, div_le_div_iff₀
    (Real.rpow_pos_of_pos a.xpos _) hz]
  exact (mul_le_mul a.le b.le hz.le (mul_pos a.cpos a.pos).le).trans_eq (by ring)

theorem Up.square (a : Up x y c i) : Up x (y ^ 2) (c ^ 2) (2 * i) := by
  rw [sq, sq, two_mul]
  exact a.mul a

theorem Lo.square (a : Lo x y c i) : Lo x (y ^ 2) (c ^ 2) (2 * i) := by
  rw [sq, sq, two_mul]
  exact a.mul a

theorem Up.root (a : Up x y c i) (h : 0 ≤ d) (hc : c ≤ d ^ 2) :
    Up x (Real.sqrt y) d (i / 2) :=
  ⟨a.xpos, Real.sqrt_nonneg _, root_scale a.xpos h (a.replace hc rfl).le⟩

theorem Lo.root (a : Lo x y c i) (h : 0 ≤ d) (hc : c ≤ d ^ 2) :
    Lo x (Real.sqrt y) d (i / 2) := by
  refine ⟨a.xpos, Real.sqrt_pos.mpr a.pos, ?_⟩
  have hx := a.xpos
  apply (sq_le_sq₀ (by positivity) (mul_nonneg h (Real.sqrt_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt a.pos.le, ← Real.rpow_mul_natCast hx.le,
    show i / 2 * ((2 : ℕ) : ℝ) = i by push_cast; ring]
  exact (a.replace hc rfl).le

theorem Up.add_one (a : Up x y c i) (hx : 1 ≤ x) : Up x (1 + y) (1 + c) (max 0 i) := by
  refine ⟨a.xpos, add_nonneg zero_le_one a.nonneg, ?_⟩
  rw [add_mul, one_mul]
  exact add_le_add (Real.one_le_rpow hx (le_max_left _ _))
    (a.le.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx (le_max_right _ _)) a.cnn))

theorem Lo.max_one (a : Lo x y c i) (hc : 1 ≤ c) :
    Lo x (max 1 y) c (max 0 i) := by
  have hp := zero_lt_one.trans_le (le_max_left (1 : ℝ) y)
  refine ⟨a.xpos, hp, ?_⟩
  rcases le_total i 0 with hi | hi
  · rw [max_eq_left hi, Real.rpow_zero]
    exact one_le_mul_of_one_le_of_one_le hc (le_max_left _ _)
  · rw [max_eq_right hi]
    exact a.le.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) a.cpos.le)

theorem Up.cap_one (a : Up x y c i) (hc : 1 ≤ c) (hx : 1 ≤ x) (hi : 0 ≤ i) :
    Up x (max 1 y) c i :=
  ⟨a.xpos, zero_le_one.trans (le_max_left _ _), max_le
    (one_le_mul_of_one_le_of_one_le hc (Real.one_le_rpow hx hi)) a.le⟩

end

open MaynardReduction.TripleSpectrum.Raised
open MaynardReduction.TripleSpectrum.Raised.Double

def charge (A : SpectralWindow) (P Q U V C D W T : ℝ) : ℝ :=
  coefficient A P Q * U * (1 + V ^ 2 * (C * D)) * Real.sqrt W * Real.sqrt T

theorem price_monomial {A : SpectralWindow} {F : Exponents}
    {x R P Q Z₁ Z₂ EA EB MA MB U V C D W T d : ℝ}
    (hx : 1 ≤ x) (hR : 0 ≤ R)
    (hf : Up x (front A R) U F.pref) (hy : Up x (A.cap P Q) V F.y)
    (h₁ : Lo x Z₁ C F.z₁) (h₂ : Lo x Z₂ D F.z₂)
    (hs₁ : Up x (load A P EA MA) W F.s₁)
    (hs₂ : Up x (load A Q EB MB) T F.s₂) (hd : F.debit ≤ d) :
    R * A.price P Q Z₁ Z₂ EA EB MA MB ≤ charge A P Q U V C D W T * x ^ d := by
  let Z := V ^ 2 * (C * D)
  have hz : 0 ≤ Z := mul_nonneg (sq_nonneg _) (mul_pos h₁.cpos h₂.cpos).le
  have ho : 1 ≤ 1 + Z := le_add_of_nonneg_right hz
  have hv : Z ≤ (1 + Z) ^ 4 := by
    exact (le_add_of_nonneg_left zero_le_one).trans
      ((pow_one (1 + Z)).symm.le.trans (pow_le_pow_right₀ ho (by decide : 1 ≤ (4 : ℕ))))
  refine price_power (F := F) hx hR ho (Real.sqrt_nonneg W) (Real.sqrt_nonneg T)
    ⟨hf.le, ((hy.square.div (h₁.mul h₂)).replace hv (by ring)).le, ?_, ?_⟩ hd
  · rw [Real.sq_sqrt hs₁.cnn]; exact hs₁.le
  · rw [Real.sq_sqrt hs₂.cnn]; exact hs₂.le

def natCharge (c d : ℝ) := (Real.exp 301000 + 100000000) * ((1 + c * 256) * d)

theorem nat_charge {A : SpectralWindow} {x P E M c d i j t : ℝ}
    (hx : 1 ≤ x) (hM : Lo x A.M 256 t) (hp : Up x P c i) (he : Up x E d j)
    (hm : M ≤ A.naturalMass P E) :
    Up x (load A P E M) (natCharge c d) (max 0 (i - t) + j) := by
  have hu := ((hp.div hM).add_one hx).mul he
  exact (hu.constLeft (show 0 ≤ Real.exp 301000 + 100000000 by positivity)).tighten
    (hu.nonneg.trans (le_max_left _ _)) (natural_load A P E hp.nonneg he.nonneg hm)

theorem firstShape_nn {ι : Type*} (Idx : Finset ι) (f : ι → CRTLabel)
    (A : SpectralWindow) (P : ℝ) : 0 ≤ firstShape Idx f A P :=
  add_nonneg (by positivity) (roof_nonneg _ _)

def firstCharge {ι : Type*} (Idx : Finset ι) (f : ι → CRTLabel) (A : SpectralWindow)
    (P c : ℝ) := firstShape Idx f A P * ((1 + 1 * 256) * (c * 1))

theorem first_charge {ι : Type*} (Idx : Finset ι) (f : ι → CRTLabel) (w : ι → ℂ)
    {A : SpectralWindow} {x P c i j t : ℝ} (hx : 1 ≤ x)
    (hM : Lo x A.M 256 t) (hp : Up x P 1 i) (hcard : Up x (Idx.card : ℝ) c j)
    (hv : ∀ a ∈ Idx, (f a).Valid) (hfit : ∀ a ∈ Idx, A.Fits (f a) (w a)) :
    Up x (load A P (firstEnergy Idx P) (raisedEnergy Idx f A P))
      (firstCharge Idx f A P c) (max 0 (i - t) + (j + i)) := by
  have hu := ((hp.div hM).add_one hx).mul (hcard.mul hp)
  refine (hu.constLeft (firstShape_nn Idx f A P)).tighten ?_
    (first_shape Idx f A w hp.nonneg hv hfit)
  apply le_trans _ (le_max_left _ _)
  have h₀ := hp.nonneg
  have h₁ := hM.pos
  unfold firstEnergy
  positivity

theorem natural_floor {A : SpectralWindow} {x Q c i t : ℝ}
    (hM : Lo x A.M 256 t) (hq : Up x Q c i) (hc : 1 ≤ c) (hQ : 0 < Q) :
    Lo x (A.natural Q) (256 * c) (max 0 (t - i)) :=
  (hM.div hq hQ).max_one (one_le_mul_of_one_le_of_one_le (by norm_num) hc)

-- A sector at the genuine physical sizes. No exceptional spectral quantity
-- occurs here. The factors 2 and 4 also cover the equal-row gcd endpoint.
structure Wave (S : Sector) (a H : ℕ) (x L R P Pm k l h r b u n s p m : ℝ) : Prop where
  large : 1 ≤ x
  apos : 0 < a
  hpos : 1 ≤ H
  rpos : 0 ≤ R
  ppos : 0 < P
  pmpos : 0 < Pm
  Lge : 1 ≤ L
  lp : Up x P 1 p
  mp : Up x Pm 1 m
  hh : Up x (H : ℝ) 1 h
  lh : Lo x (H : ℝ) 1 h
  lu : Up x L 2 u
  ll : Lo x L 2 u
  g₀ : Up x S.G₀ 2 n
  g : Up x S.G 1 (s + n)
  gl : Lo x S.G 4 (s + n)
  level : Lo x S.A.M 256 (2 * u + n + s)
  bmax : Up x S.A.Bmax 8 b
  pref : Up x (front S.A R) 32 (r + k - b + (2 * u + n) / 2)
  cap : Up x (S.A.cap P ((a : ℝ) * Pm)) 16 (k + l + (2 * u + n) / 2 - (p + m) / 2)

namespace Wave

variable {S : Sector} {a H : ℕ} {x L R P Pm k l h r b u n s p m : ℝ}
  (w : Wave S a H x L R P Pm k l h r b u n s p m)
include w

theorem one_a : (1 : ℝ) ≤ a := by exact_mod_cast Nat.succ_le_of_lt w.apos

theorem one_H : (1 : ℝ) ≤ H := by exact_mod_cast w.hpos

theorem qp : Up x ((a : ℝ) * Pm) (a : ℝ) m :=
  (w.mp.constLeft (Nat.cast_nonneg a)).replace (by rw [mul_one]) rfl

theorem qpos : 0 < (a : ℝ) * Pm :=
  mul_pos (Nat.cast_pos.mpr w.apos) w.pmpos

theorem raised : Lo x S.A.raisedFloor (256 * 8) (2 * u + n + s - b) :=
  w.level.div w.bmax S.A.Bpos

theorem gain : Lo x (polarGain a H S.G L) (8 * (a : ℝ)) (s + n + u + h) := by
  have ha : (0 : ℝ) < a := Nat.cast_pos.mpr w.apos
  have hm := (w.gl.mul w.ll).mul w.lh
  refine ⟨w.lp.xpos, div_pos hm.pos ha, ?_⟩
  exact hm.le.trans_eq (by unfold polarGain; field_simp; ring)

theorem gain_one (hr : PolarReady a H S.G L Pm) : 1 ≤ polarGain a H S.G L := by
  apply (one_le_div (Nat.cast_pos.mpr w.apos : (0 : ℝ) < a)).mpr
  exact ((le_mul_of_one_le_right (Nat.cast_nonneg a) w.one_H).trans hr.2.1).trans
    (le_mul_of_one_le_right (mul_pos S.Gpos w.ll.pos).le w.one_H)

theorem row_count {ι : Type*} (Idx : Finset ι) (f : ι → CRTLabel)
    (weight : ι → ℂ) (hinj : Set.InjOn f (Idx : Set ι))
    (hfit : ∀ i ∈ Idx, S.Fits L (f i) (weight i)) (hne : S.equal = false) :
    Up x (Idx.card : ℝ) ((CRTLabel.fiberTau S.G₀ L : ℝ) ^ 5 * 256) (2 * u + n) := by
  have hc := band_count Idx f hinj (fun i hi => (hfit i hi).nerow hne)
    (fun i hi => (hfit i hi).divisor) false true S.G₀pos w.Lge
    (fun i hi => (hfit i hi).ordinary true)
  have hu := ((w.g₀.constLeft (show (0 : ℝ) ≤ 32 by norm_num)).mul w.lu.square).replace
    (show (32 * 2 : ℝ) * 2 ^ 2 ≤ 256 by norm_num) (show n + 2 * u = 2 * u + n by ring)
  exact (hu.constLeft (show 0 ≤ (CRTLabel.fiberTau S.G₀ L : ℝ) ^ 5 by positivity)).tighten
    (Nat.cast_nonneg _) hc

theorem compressed :
    Up x (S.G₀ * Pm * H * L * (1 + (H : ℝ) / L)) 12 (n + m + h + u + max 0 (h - u)) := by
  have hu := (((w.g₀.mul w.mp).mul w.hh).mul w.lu).mul ((w.hh.div w.ll).add_one w.large)
  exact hu.replace (by norm_num) rfl

theorem peak (hr : PolarReady a H S.G L Pm) :
    Up x (S.G * Pm * H * L * (1 + (H : ℝ) / L)) 18 (n + m + h + u + s) := by
  have hm : 1 + (H : ℝ) / L ≤ 9 := by
    have hh := (div_le_iff₀ w.ll.pos).mpr hr.2.2.1
    linarith only [hh]
  have hu := ((w.g.mul w.mp).mul w.hh).mul w.lu
  have hn := hu.nonneg
  have hl := w.ll.pos
  exact ((hu.constRight (show (0 : ℝ) ≤ 9 by norm_num)).tighten
    (mul_nonneg hn (by positivity)) (mul_le_mul_of_nonneg_left hm hn)).replace (by norm_num) (by ring)

theorem same :
    Up x (lineBudget H L) (68 * positiveBudget ^ 4) (2 * h + max 0 (h - u)) := by
  have h₁ := (w.hh.constLeft (show (0 : ℝ) ≤ 2 by norm_num)).square
  have h₂ := ((w.hh.constLeft (show (0 : ℝ) ≤ 8 by norm_num)).div w.ll).add_one w.large
  exact (h₁.mul (h₂.constRight (show 0 ≤ positiveBudget ^ 4 by positivity))).replace
    (le_of_eq (by ring)) rfl

end Wave

def tickets (G L : ℝ) := (CRTLabel.fiberTau G L : ℝ) ^ 5

def folded (G L : ℝ) (H : ℕ) : ℝ :=
  200000 * polarEnvelope G L H 0 * positiveBudget ^ 4

def crest (G L Pm ω : ℝ) (a H : ℕ) : ℝ :=
  let U := polarWidth a H Pm L
  let V := polarGain a H G L
  let W := max 1 (|ω| * (H : ℝ))
  columnCost positiveBudget * polarEnvelope G L H U ^ 5 *
    (1 + Real.log (2 * V) + Real.log U) * (W + 5) ^ 6

theorem folded_nn (G L : ℝ) (H : ℕ) : 0 ≤ folded G L H := by
  unfold folded
  have hp := polarEnvelope_one G L H 0
  positivity

theorem crest_nn {G L Pm ω : ℝ} {a H : ℕ} (hV : 1 ≤ polarGain a H G L) :
    0 ≤ crest G L Pm ω a H := by
  have hu : 1 ≤ polarWidth a H Pm L := le_max_left _ _
  have hl := Real.log_nonneg hu
  have hv := Real.log_nonneg (show 1 ≤ 2 * polarGain a H G L by linarith only [hV])
  have hp := polarEnvelope_one G L H (polarWidth a H Pm L)
  have hc := columnCost_one positiveBudget
  dsimp only [crest]
  positivity

def peakEnergy {ι : Type*} (Idx : Finset ι) (f : ι → CRTLabel) (forward : Bool)
    (a H : ℕ) (G L Pm ω : ℝ) :=
  poleMultiplicity Idx (fun i => (f i).project forward) *
    columnBudget G L H Pm (polarWidth a H Pm L) (max 1 (|ω| * (H : ℝ)))
      positiveBudget (polarEnvelope G L H (polarWidth a H Pm L)) (polarGain a H G L)

namespace Wave

variable {S : Sector} {a H : ℕ} {x L R P Pm k l h r b u n s p m : ℝ}
  (w : Wave S a H x L R P Pm k l h r b u n s p m)
include w

theorem folded_energy :
    Up x (tickets S.G₀ L * ordinaryBudget S.G₀ L H Pm positiveBudget (polarEnvelope S.G₀ L H 0))
      (tickets S.G₀ L * (folded S.G₀ L H * 12)) (n + m + h + u + max 0 (h - u)) :=
  (w.compressed.constLeft (folded_nn S.G₀ L H)).constLeft
    (show 0 ≤ tickets S.G₀ L by unfold tickets; positivity)

theorem peak_energy {ι : Type*} (Idx : Finset ι) (f : ι → CRTLabel)
    (weight : ι → ℂ) (hinj : Set.InjOn f (Idx : Set ι))
    (hfit : ∀ i ∈ Idx, S.Fits L (f i) (weight i)) (hne : S.equal = false)
    (forward : Bool) (ω : ℝ) (hr : PolarReady a H S.G L Pm) :
    Up x (peakEnergy Idx f forward a H S.G L Pm ω)
      (tickets S.G L * (crest S.G L Pm ω a H * 18)) (n + m + h + u + s) := by
  have hm : poleMultiplicity Idx (fun i => (f i).project forward) ≤ tickets S.G L :=
    CRTLabel.multiplicity_bound Idx f hinj (fun i hi => (hfit i hi).nerow hne)
      (fun i hi => (hfit i hi).divisor) true forward S.Gpos w.Lge
      (fun i hi => (hfit i hi).polar hne forward)
  have hu := (w.peak hr).constLeft (crest_nn (Pm := Pm) (ω := ω) (w.gain_one hr))
  exact (hu.constLeft (poleMultiplicity_nonneg Idx (fun i => (f i).project forward))).replace
    (mul_le_mul_of_nonneg_right hm hu.cnn) rfl

end Wave

def unequalCharge {ι : Type*} (Idx : Finset ι) (f : ι → CRTLabel)
    (S : Sector) (a H : ℕ) (L P Pm ω : ℝ) (polar : Bool) :=
  let first := firstCharge Idx f S.A P (tickets S.G₀ L * 256)
  let second := if polar then tickets S.G L * (crest S.G L Pm ω a H * 18)
    else tickets S.G₀ L * (folded S.G₀ L H * 12)
  charge S.A P ((a : ℝ) * Pm) 32 16 (256 * 8)
    (if polar then 8 * (a : ℝ) else 256 * (a : ℝ)) first (natCharge (a : ℝ) second)

section

variable {ι : Type*} (Idx : Finset ι) (f : ι → CRTLabel) (weight : ι → ℂ)
    {S : Sector} {a H : ℕ} {x L R P Pm : ℝ}
    (reg : Range ε q k l e h) (slice : SliceRange ε q k l e h r g n s p m)
    (w : Wave S a H x L R P Pm k l h r (r + 2 * e - g) (e - g + (l - n)) n s p m)
    (hinj : Set.InjOn f (Idx : Set ι)) (hfit : ∀ i ∈ Idx, S.Fits L (f i) (weight i))
    (hne : S.equal = false)

include reg slice w hinj hfit hne

set_option maxHeartbeats 1200000 in
theorem folded_bound (ω : ℝ)
    (hb : m ≤ e - g + (l - n) + ε / 1000 ∨ e - g + (l - n) ≤ h + ε / 1000) :
    R * compressedCost Idx f S.A H S.G₀ L P Pm ((a : ℝ) * Pm) ≤
      unequalCharge Idx f S a H L P Pm ω false * x ^ (2 * k + 3 * l - 4 * ε / 5) := by
  have hc := w.row_count Idx f weight hinj hfit hne
  have h₁ := first_charge Idx f weight w.large w.level w.lp hc
    (fun i hi => (hfit i hi).nerow hne) (fun i hi => (hfit i hi).fits)
  have h₂ := nat_charge w.large w.level w.qp w.folded_energy le_rfl
  have hz := natural_floor w.level w.qp w.one_a w.qpos
  have hd := unequal_debit reg slice false (fun _ => hb)
  refine price_monomial (F := unequal false k l e h r g n s p m)
    w.large w.rpos w.pref w.cap w.raised hz ?_ ?_ hd
  · exact h₁.replace le_rfl (by dsimp only [unequal]; ring)
  · exact h₂.replace le_rfl (by simp [unequal]; ring)

set_option maxHeartbeats 1300000 in
theorem crest_bound (forward : Bool) (ω : ℝ) (hr : PolarReady a H S.G L Pm) :
    R * polarCost Idx f S.A forward a H S.G L P Pm ω ≤
      unequalCharge Idx f S a H L P Pm ω true * x ^ (2 * k + 3 * l - 4 * ε / 5) := by
  have hc := w.row_count Idx f weight hinj hfit hne
  have h₁ := first_charge Idx f weight w.large w.level w.lp hc
    (fun i hi => (hfit i hi).nerow hne) (fun i hi => (hfit i hi).fits)
  have hu := w.peak_energy Idx f weight hinj hfit hne forward ω hr
  have hv : peakEnergy Idx f forward a H S.G L Pm ω ≤
      S.A.naturalMass ((a : ℝ) * Pm) (peakEnergy Idx f forward a H S.G L Pm ω) := by
    have hm := w.level.pos
    have hq := w.qpos
    exact le_mul_of_one_le_left hu.nonneg (one_le_mul_of_one_le_of_one_le
      (by norm_num) (le_add_of_nonneg_right (by positivity)))
  have h₂ := nat_charge w.large w.level w.qp hu hv
  have hd := unequal_debit reg slice true (by intro he; contradiction)
  refine price_monomial (F := unequal true k l e h r g n s p m)
    w.large w.rpos w.pref w.cap w.raised w.gain ?_ ?_ hd
  · exact h₁.replace le_rfl (by dsimp only [unequal]; ring)
  · exact h₂.replace le_rfl (by simp [unequal]; ring)

end

def equalCharge (A : SpectralWindow) (a : ℕ) (P Pm T : ℝ) :=
  charge A P ((a : ℝ) * Pm) 32 16 (256 * 1) (256 * (a : ℝ))
    (natCharge 1 (2 * (T * 1))) (natCharge (a : ℝ) (T * (68 * positiveBudget ^ 4)))

set_option maxHeartbeats 1400000 in
theorem same_bound {ι : Type*} (Idx : Finset ι)
    {S : Sector} {a H : ℕ} {x L R P Pm T : ℝ}
    (reg : Range ε q k l e h)
    (w : Wave S a H x L R P Pm k l h r (r + 2 * e - g) (e - g) l s p m)
    (hr : 0 ≤ r) (hrhi : r ≤ k + l - q - e + ε / 1000)
    (hg : 0 ≤ g) (hghi : g ≤ e + ε / 1000) (hs : 0 ≤ s)
    (hp : p ≤ r + 2 * e - g + l + ε / 1000)
    (hm : m ≤ h + (e - g) + ε / 1000)
    (hcard : Up x (Idx.card : ℝ) T (r + 2 * e - g + l)) :
    R * equalCost Idx S.A H L P ((a : ℝ) * Pm) ≤
      equalCharge S.A a P Pm T * x ^ (2 * k + 3 * l - 4 * ε / 5) := by
  have hM := w.level.replace le_rfl
    (show 2 * (e - g) + l + s = l + 2 * (e - g) + s by ring)
  have hz₁ := natural_floor hM w.lp le_rfl w.ppos
  have hz₂ := natural_floor hM w.qp w.one_a w.qpos
  have hE := ((hcard.mul w.lp).constLeft (show (0 : ℝ) ≤ 2 by norm_num)).tighten
    (show 0 ≤ firstEnergy Idx P by unfold firstEnergy; positivity)
    (first_energy Idx w.ppos.le)
  have h₁ := nat_charge w.large hM w.lp hE le_rfl
  have h₂ := nat_charge w.large hM w.qp (hcard.mul w.same) le_rfl
  have hd := (equal_debit reg hr hrhi hg hghi hs hp hm).trans
    (show 2 * k + 3 * l - 1 / 50 ≤ 2 * k + 3 * l - 4 * ε / 5 by linarith only [reg.small])
  refine price_monomial (F := equal k l e h r g s p m)
    w.large w.rpos ?_ ?_ hz₁ hz₂ ?_ ?_ hd
  · exact w.pref.replace le_rfl (by dsimp only [equal]; ring)
  · exact w.cap.replace le_rfl (by dsimp only [equal]; ring)
  · exact h₁.replace le_rfl (by dsimp only [equal]; ring)
  · exact h₂.replace le_rfl (by dsimp only [equal]; ring)

theorem folded_regime {S : Sector} {a H : ℕ} {x L R P Pm b u : ℝ}
    (w : Wave S a H x L R P Pm k l h r b u n s p m)
    (he : 0 < ε) (ha : 16 * (a : ℝ) ≤ x ^ (ε / 1000)) (hg : 1 ≤ S.G)
    (hm : Pm = x ^ m) (hr : ¬ PolarReady a H S.G L Pm) :
    m ≤ u + ε / 1000 ∨ u ≤ h + ε / 1000 := by
  by_contra! hc
  have hx := w.large
  have hx' := w.lp.xpos
  have hH := w.one_H
  have h₁ : 16 * (a : ℝ) * H ≤ 2 * L := by
    calc
      _ ≤ x ^ (ε / 1000) * (1 * x ^ h) :=
        mul_le_mul ha w.hh.le w.hh.nonneg (Real.rpow_pos_of_pos hx' _).le
      _ = x ^ (h + ε / 1000) := by rw [Real.rpow_add hx', one_mul, mul_comm]
      _ ≤ x ^ u := Real.rpow_le_rpow_of_exponent_le hx hc.2.le
      _ ≤ 2 * L := w.ll.le
  have h₂ : x ^ u ≤ Pm := by
    rw [hm]
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith only [hc.1, he])
  have h₃ := le_mul_of_one_le_left w.ll.pos.le hg
  have h₄ := le_mul_of_one_le_right (Nat.cast_nonneg a : (0 : ℝ) ≤ a) hH
  have h₅ := le_mul_of_one_le_left (Nat.cast_nonneg H : (0 : ℝ) ≤ H) w.one_a
  apply hr
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith only [h₁, h₃, h₄]
  · linarith only [h₁, h₃, w.Lge]
  · linarith only [h₁, h₅, w.Lge]
  · linarith only [w.lu.le, h₂, w.pmpos]

def sectorCharge {ι : Type*} (Idx : Finset ι) (f : ι → CRTLabel)
    (S : Sector) (a H : ℕ) (L P Pm ω T : ℝ) :=
  if S.equal then equalCharge S.A a P Pm T
  else unequalCharge Idx f S a H L P Pm ω (decide (PolarReady a H S.G L Pm))

set_option maxHeartbeats 1400000 in
theorem different_bound {ι : Type*} (Idx : Finset ι) (f : ι → CRTLabel) (weight : ι → ℂ)
    {S : Sector} {a H : ℕ} {x L R P Pm : ℝ}
    (reg : Range ε q k l e h) (slice : SliceRange ε q k l e h r g n s p m)
    (w : Wave S a H x L R P Pm k l h r (r + 2 * e - g) (e - g + (l - n)) n s p m)
    (hinj : Set.InjOn f (Idx : Set ι))
    (hfit : ∀ i ∈ Idx, S.Fits L (f i) (weight i)) (hne : S.equal = false)
    (ha : 16 * (a : ℝ) ≤ x ^ (ε / 1000)) (hg : 1 ≤ S.G)
    (hm : Pm = x ^ m) (forward : Bool) (ω T : ℝ) :
    R * S.price Idx f forward a H L P Pm ω ≤
      sectorCharge Idx f S a H L P Pm ω T * x ^ (2 * k + 3 * l - 4 * ε / 5) := by
  by_cases hr : PolarReady a H S.G L Pm
  · simp only [Sector.price, sectorCharge, hne, Bool.false_eq_true, ↓reduceIte, hr, decide_true]
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) w.rpos).trans
      (crest_bound Idx f weight reg slice w hinj hfit hne forward ω hr)
  · simp only [Sector.price, sectorCharge, hne, Bool.false_eq_true, ↓reduceIte, hr, decide_false]
    exact folded_bound Idx f weight reg slice w hinj hfit hne ω
      (folded_regime w reg.pos ha hg hm hr)

end
end MaynardReduction.TripleSpectrum.Rate

/- Section 18. One common divisor majorant pays for all signed sectors.
The envelope is chosen before the row, the two frequencies and the twist.
The tenth power allows the product of the two fifth powers in the polar case. -/
namespace MaynardReduction.TripleSpectrum.Rate

open Real Filter Finset
noncomputable section

theorem tau_packet {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, ∃ D : ℕ, 1 ≤ D ∧ (D : ℝ)^10 ≤ x^δ ∧
      ∀ m : ℕ, (m : ℝ) ≤ x^16 → m.divisors.card ≤ D := by
  obtain ⟨C,hC,h⟩ := FactorRow.uniform_divisors FactorRow.divisor_bound
    (by positivity : 0 < δ/20)
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    (tendsto_rpow_atTop (by positivity : 0 < δ/2)).eventually
      (eventually_ge_atTop (C^2))] with x hx hc
  let X := ⌈x^4⌉₊
  have hx₁ : 1 ≤ x := by linarith
  have hx₀ : 0 < x := zero_lt_one.trans_le hx₁
  have h₄ : x ≤ x^4 := le_self_pow₀ hx₁ (by decide)
  have hX : x^4 ≤ (X : ℝ) := Nat.le_ceil _
  have hX₂ : 2 ≤ X := by exact_mod_cast hx.trans (h₄.trans hX)
  have hX₅ : (X : ℝ) ≤ x^5 := by
    calc
      _ ≤ x^4 + 1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ x^4)).le
      _ ≤ 2 * x^4 := by linarith only [hx₁,h₄]
      _ ≤ x * x^4 := mul_le_mul_of_nonneg_right hx (by positivity)
      _ = _ := by ring
  obtain ⟨D,hD,hd,hpow⟩ := h X hX₂
  refine ⟨D,hD,?_,?_⟩
  · have h₅ : (D : ℝ)^5 ≤ C * x^(δ/4) := by
      refine hpow.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
      apply (Real.rpow_le_rpow (Nat.cast_nonneg _) hX₅ (by positivity : 0 ≤ δ/20)).trans_eq
      rw [← Real.rpow_natCast_mul hx₀.le,
        show ((5 : ℕ) : ℝ) * (δ/20) = δ/4 by push_cast; ring]
    calc
      _ = ((D : ℝ)^5)^2 := by ring
      _ ≤ (C*x^(δ/4))^2 := pow_le_pow_left₀ (by positivity) h₅ 2
      _ = C^2 * x^(δ/2) := by
        rw [mul_pow, ← Real.rpow_mul_natCast hx₀.le,
          show δ/4 * ((2 : ℕ) : ℝ) = δ/2 by push_cast; ring]
      _ ≤ x^(δ/2) * x^(δ/2) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := by rw [← Real.rpow_add hx₀,add_halves]
  intro m hm
  apply hd m
  have hle : (m : ℝ) ≤ (X : ℝ)^4 := by
    rw [show x^16 = (x^4)^4 by ring] at hm
    exact hm.trans (pow_le_pow_left₀ (by positivity) hX 4)
  exact_mod_cast hle

theorem uniform_real_log {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, ∀ y : ℝ, 1 ≤ y → y ≤ x^16 → 1 + Real.log y ≤ x^δ := by
  have h := (isLittleO_log_rpow_rpow_atTop (1 : ℝ) hδ).bound
    (by norm_num : (0 : ℝ) < 1/17)
  filter_upwards [h,eventually_gt_atTop (1 : ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with x hb hx h₁
  intro y hy hyx
  have hx₀ := zero_lt_one.trans hx
  have hl := Real.log_le_log (zero_lt_one.trans_le hy) hyx
  rw [Real.log_pow] at hl
  push_cast at hl
  simp only [Real.rpow_one,Real.norm_eq_abs,abs_of_pos (Real.log_pos hx),
    abs_of_pos (Real.rpow_pos_of_pos hx₀ _)] at hb
  linarith only [hl,hb,h₁]

theorem uniform_dyadic_log {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, ∀ Y : ℕ, 1 ≤ Y → (Y : ℝ) ≤ x^16 →
      (Nat.log 2 Y : ℝ) + 1 ≤ x^δ := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hu : Real.log 2 ≤ 1 :=
    (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)).trans (by norm_num)
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    uniform_real_log (by positivity : 0 < δ/2),
    (tendsto_rpow_atTop (by positivity : 0 < δ/2)).eventually
      (eventually_ge_atTop (Real.log 2)⁻¹)] with x hx hl hc
  intro Y hY hYX
  have hb : (2:ℝ)^(Nat.log 2 Y) ≤ Y := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : Y ≠ 0)
  have ht := Real.log_le_log (by positivity) hb
  rw [Real.log_pow] at ht
  have hs : Real.log 2 * ((Nat.log 2 Y : ℝ) + 1) ≤ x^(δ/2) := by
    apply le_trans _ (hl Y (by exact_mod_cast hY) hYX)
    linarith only [ht,hu]
  calc
    _ = (Real.log 2)⁻¹ * (Real.log 2 * ((Nat.log 2 Y : ℝ) + 1)) :=
      (inv_mul_cancel_left₀ h₂.ne' _).symm
    _ ≤ x^(δ/2) * x^(δ/2) := mul_le_mul hc hs (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add hx,add_halves]

variable {x : ℝ} {D : ℕ}

theorem tau_packet_sup (hd : ∀ m : ℕ, (m : ℝ) ≤ x^16 → m.divisors.card ≤ D)
    {a : ℕ} {Y : ℝ} (hY : Y ≤ x^16) :
    (Icc a ⌊Y⌋₊).sup (fun m : ℕ => m.divisors.card) ≤ D := by
  apply Finset.sup_le_iff.mpr
  intro m hm
  apply hd
  have hn := (mem_Icc.mp hm).2.trans (Nat.floor_mono hY)
  exact (Nat.cast_le.mpr hn).trans (Nat.floor_le (by positivity : 0 ≤ x^16))

theorem tau_packet_limit {Y : ℝ} (hx : (10:ℝ)^12 ≤ x)
    (hY : Y ≤ (10:ℝ)^24 * x^12) : Y ≤ x^16 := by
  have h₁ : 1 ≤ x := le_trans (by norm_num) hx
  have h : (10:ℝ)^24 ≤ x^4 := by
    rw [show (10:ℝ)^24 = ((10:ℝ)^12)^2 by ring]
    exact (pow_le_pow_left₀ (by positivity) hx 2).trans (pow_le_pow_right₀ h₁ (by decide))
  exact hY.trans ((mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ x^12)).trans_eq (by ring))

theorem tau_packet_fiber (hx : (10:ℝ)^12 ≤ x) (_hD : 1 ≤ D)
    (hd : ∀ m : ℕ, (m : ℝ) ≤ x^16 → m.divisors.card ≤ D)
    {G L : ℝ} (_hg : 0 ≤ G) (hG : G ≤ x) (hl : 0 ≤ L) (hL : L ≤ x) :
    (CRTLabel.fiberTau G L : ℝ) ≤ D := by
  have h₁ : 1 ≤ x := le_trans (by norm_num) hx
  have h₀ := zero_lt_one.trans_le h₁
  unfold CRTLabel.fiberTau
  apply Nat.cast_le.mpr
  refine tau_packet_sup hd (tau_packet_limit hx ?_)
  calc
    _ ≤ 8*x*x + 4*x := by gcongr
    _ = 8*x^2 + 4*x := by ring
    _ ≤ 8*x^12 + 4*x^12 := add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₁ (by decide)) (by norm_num))
      (mul_le_mul_of_nonneg_left (le_self_pow₀ h₁ (by decide)) (by norm_num))
    _ = 12*x^12 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem tau_packet_polar (hx : (10:ℝ)^12 ≤ x) (hD : 1 ≤ D)
    (hd : ∀ m : ℕ, (m : ℝ) ≤ x^16 → m.divisors.card ≤ D)
    {G L H U : ℝ} (hg : 0 ≤ G) (hG : G ≤ x) (hl : 0 ≤ L) (hL : L ≤ x)
    (hh : 0 ≤ H) (hH : H ≤ x) (hu : 0 ≤ U) (hU : U ≤ x^3) :
    polarEnvelope G L H U ≤ D := by
  have h₁ : 1 ≤ x := le_trans (by norm_num) hx
  have h₀ := zero_lt_one.trans_le h₁
  unfold polarEnvelope
  apply Nat.cast_le.mpr
  refine max_le hD (tau_packet_sup hd (tau_packet_limit hx ?_))
  calc
    _ ≤ 2048*x^2*(x^3)^2*x^4 + 16*x*x := by gcongr
    _ = 2048*x^12 + 16*x^2 := by ring
    _ ≤ 2048*x^12 + 16*x^12 := add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₁ (by decide)) (by norm_num))
    _ = 2064*x^12 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem tau_packet_raised (hx : (10:ℝ)^12 ≤ x) (hD : 1 ≤ D)
    (hd : ∀ m : ℕ, (m : ℝ) ≤ x^16 → m.divisors.card ≤ D)
    {B : ℕ} {P Z : ℝ} (hB : (B:ℝ) ≤ x^2) (hp : 0 ≤ P) (hP : P ≤ x^2)
    (hz : 0 ≤ Z) (hZ : Z ≤ x^2) :
    divisorEnvelope B P Z ≤ D := by
  have h₀ : 0 < x := lt_of_lt_of_le (by norm_num) hx
  unfold divisorEnvelope
  apply Nat.cast_le.mpr
  refine max_le hD (tau_packet_sup hd (tau_packet_limit hx ?_))
  calc
    _ ≤ 10^24 * (x^2 * x^2 * x^2)^2 := by gcongr
    _ = _ := by ring

theorem tau_packet_row (hx : (10:ℝ)^12 ≤ x) (_hD : 1 ≤ D)
    (hd : ∀ m : ℕ, (m : ℝ) ≤ x^16 → m.divisors.card ≤ D)
    {a : ℤ} {H : ℕ} {L : ℝ} (ha : (a.natAbs:ℝ) ≤ x) (hH : (H:ℝ) ≤ x)
    (hl : 0 ≤ L) (hL : L ≤ x) :
    rowDivisors a H L ≤ D := by
  have h₁ : 1 ≤ x := le_trans (by norm_num) hx
  have h₀ := zero_lt_one.trans_le h₁
  unfold rowDivisors
  apply Nat.cast_le.mpr
  refine tau_packet_sup hd (tau_packet_limit hx ?_)
  calc
    _ ≤ 16*x*x*x := by gcongr
    _ = 16*x^3 := by ring
    _ ≤ 16*x^12 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₁ (by decide)) (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

end
end MaynardReduction.TripleSpectrum.Rate

/-
Section 18. Evaluate the actual signed off-diagonal packet bill. The Mobius
sectors are chosen after expansion. Common divisors and the actual two
frequencies are converted to logarithmic coordinates, not free parameters.
Both the equal-row and the unequal-row prices retain their finite overhead.
-/

namespace MaynardReduction.TripleSpectrum.Rate

open Finset Real
open MaynardReduction.TripleSpectrum.Raised
open MaynardReduction.TripleSpectrum.Raised.Additive
open MaynardReduction.TripleSpectrum.Cell
open scoped BigOperators Classical

noncomputable section

structure Grid (B : Cell) (a H K : ℕ) (x ε q k l e h r : ℝ) : Prop where
  reg : Range ε q k l e h
  large : 1 < x
  slack : 32 ≤ x ^ (ε / 1000)
  apos : 0 < a
  small : 16 * (a : ℝ) ≤ x ^ (ε / 1000)
  hpos : 1 ≤ H
  eh : (H : ℝ) = x ^ h
  er : B.R = x ^ r
  ee : B.E = x ^ e
  ed : B.D = x ^ k
  en : B.N = x ^ l
  ec : B.C = B.D * B.N
  rpos : 0 ≤ r
  rhi : r ≤ k + l - q - e + ε / 1000
  gpos : 1 ≤ B.E₀
  npos : 1 ≤ B.N₀
  dual : ((2 ^ (K + 1) : ℕ) : ℝ) ≤ x ^ (ε / 1000) * B.R * B.E ^ 2 / B.E₀ * B.N

variable {B : Cell} {a H K : ℕ} {x ε q k l e h r g n s p m u : ℝ}

theorem log_power {v : ℝ} (hx : 1 < x) (hv : 0 < v) : v = x ^ Real.logb x v :=
  (Real.rpow_logb (zero_lt_one.trans hx) hx.ne' hv).symm

theorem exponent_lower {v i : ℝ} (hx : 1 < x) (hv : 1 ≤ v) (hv' : v = x ^ i) : 0 ≤ i := by
  apply (Real.rpow_le_rpow_left_iff hx).mp
  rw [Real.rpow_zero, ← hv']
  exact hv

theorem radius_one (z : Bool × ℕ) : 1 ≤ radius z :=
  one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)

namespace Grid

variable (A : Grid B a H K x ε q k l e h r)

include A

theorem xpos : 0 < x := zero_lt_one.trans A.large

theorem one_E : 1 ≤ B.E := by rw [A.ee]; exact Real.one_le_rpow A.large.le A.reg.switch_nonneg

theorem block_eq (hg : B.E₀ = x ^ g) :
    B.R * B.E ^ 2 / B.E₀ = x ^ (r + 2 * e - g) := by
  rw [A.er, A.ee, hg, Real.rpow_sub A.xpos, Real.rpow_add A.xpos, two_mul,
    Real.rpow_add A.xpos, sq]

theorem block_hi {d : CRTLabel} (hd : B.Row d) (hg : B.E₀ = x ^ g) :
    g ≤ e + ε / 1000 := by
  have hc : d.e₀ ≤ d.e₁ := Nat.le_of_dvd hd.crt.h₁ (Nat.gcd_dvd_left _ _)
  apply (Real.rpow_le_rpow_left_iff A.large).mp
  rw [← hg, Real.rpow_add A.xpos, ← A.ee, mul_comm B.E]
  exact hd.e₀.1.trans ((Nat.cast_le.mpr hc).trans
    (hd.e₁.2.trans (mul_le_mul_of_nonneg_right
      ((by norm_num : (2 : ℝ) ≤ 32).trans A.slack) B.he.le)))

theorem p_hi {t : ℕ} (ht : t ∈ Finset.range (K + 1))
    (hg : B.E₀ = x ^ g) (hp : lScale t = x ^ p) : p ≤ r + 2 * e - g + l + ε / 1000 := by
  have hm : lScale t ≤ ((2 ^ (K + 1) : ℕ) : ℝ) := by
    calc
      _ ≤ 2 * ((2 ^ t : ℕ) : ℝ) := lScale_le t
      _ = ((2 ^ (t + 1) : ℕ) : ℝ) := by rw [pow_succ']; push_cast; rfl
      _ ≤ _ := Nat.cast_le.mpr (Nat.pow_le_pow_right (by norm_num) (Finset.mem_range.mp ht))
  apply (Real.rpow_le_rpow_left_iff A.large).mp
  rw [← hp, Real.rpow_add A.xpos, Real.rpow_add A.xpos, ← A.block_eq hg, ← A.en]
  exact (hm.trans A.dual).trans_eq (by ring)

theorem m_hi {j : ℕ} (hj : bandScale j ≤ 16 * (H : ℝ) * B.L)
    (hu : Up x B.L 2 u) (hm : bandScale j = x ^ m) : m ≤ h + u + ε / 1000 := by
  apply (Real.rpow_le_rpow_left_iff A.large).mp
  rw [← hm, Real.rpow_add A.xpos, Real.rpow_add A.xpos, ← A.eh]
  calc
    _ ≤ 16 * (H : ℝ) * (2 * x ^ u) :=
      hj.trans (mul_le_mul_of_nonneg_left hu.le (by positivity))
    _ = (H : ℝ) * x ^ u * 32 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left A.slack
      (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_pos_of_pos A.xpos _).le)

theorem gap (hp : p ≤ r + 2 * e - g + l + ε / 1000)
    (hm : m ≤ h + u + ε / 1000) (hu : u = e - g + (l - n)) :
    49 / 100 ≤ k + l + (2 * u + n) / 2 - (p + m) / 2 := by
  linarith only [hp, hm, hu, A.rhi, A.reg.hhi, A.reg.small]

set_option maxHeartbeats 1200000 in
theorem wave (z : Bool × ℕ) {P Pm : ℝ}
    (hp : P = x ^ p) (hm : Pm = x ^ m) (heg : B.E₀ = x ^ g)
    (hy : 49 / 100 ≤ k + l + (2 * u + n) / 2 - (p + m) / 2)
    (hul : Up x B.L 2 u) (hll : Lo x B.L 2 u)
    (hn : Up x B.N₀ 2 n) (huG : Up x (radius z) 1 (s + n))
    (hlG : Lo x (radius z) 4 (s + n)) :
    Wave (B.sector z) a H x B.L B.R P Pm k l h r (r + 2 * e - g) u n s p m := by
  have hP := Lo.unit A.xpos hp
  have hPm := Lo.unit A.xpos hm
  have hC : B.C = x ^ (k + l) := by rw [A.ec, A.ed, A.en, Real.rpow_add A.xpos]
  have hu := ((hn.constLeft (show (0 : ℝ) ≤ 32 by norm_num)).mul hul.square).root
    (show (0 : ℝ) ≤ 16 by norm_num) (by norm_num)
  have hhigh := hu.mul (Up.unit A.xpos hC)
  have hB := A.block_eq heg
  have hmin : Lo x (B.R * B.E ^ 2 / (2 * B.E₀)) 2 (r + 2 * e - g) := by
    have hr := B.hr
    have he := B.he
    have ho := B.he₀
    refine ⟨A.xpos, by positivity, ?_⟩
    rw [← hB]
    exact le_of_eq (by field_simp)
  refine ⟨A.large.le, A.apos, A.hpos, B.hr.le, hP.pos, hPm.pos, B.L_ge,
    Up.unit A.xpos hp, Up.unit A.xpos hm, Up.unit A.xpos A.eh, Lo.unit A.xpos A.eh,
    hul, hll, hn, huG, hlG, ?_, ?_, ?_, ?_⟩
  · have h := hlG.mul hll.square
    change Lo x (radius z * B.L ^ 2 / 16) 256 _
    refine ⟨A.xpos, div_pos h.pos (by norm_num), ?_⟩
    rw [show 2 * u + n + s = s + n + 2 * u by ring]
    exact h.le.trans_eq (by ring)
  · change Up x (8 * B.R * B.E ^ 2 / B.E₀) 8 _
    have hb := B.he₀
    have he := B.he
    have hr := B.hr
    refine ⟨A.xpos, by positivity, ?_⟩
    rw [← hB]
    exact le_of_eq (by ring)
  · have hf := (((Up.unit A.xpos A.er).mul (Up.unit A.xpos A.ed)).div hmin).mul hu
    have heq : front (B.window z) B.R =
        B.R * B.D / (B.R * B.E ^ 2 / (2 * B.E₀)) * Real.sqrt (32 * B.N₀ * B.L ^ 2) := by
      change B.R * B.D / (B.R * B.E ^ 2 / (2 * B.E₀) * B.C) *
        (Real.sqrt (32 * B.N₀ * B.L ^ 2) * B.C) = _
      rw [div_mul_eq_div_div, ← mul_assoc, mul_right_comm, div_mul_cancel₀ _ B.hc.ne']
    change Up x (front (B.window z) B.R) 32 _
    rw [heq]
    exact hf.replace (by norm_num) (by ring)
  · have ha : (1 : ℝ) ≤ a := by exact_mod_cast Nat.succ_le_of_lt A.apos
    have hQ : Lo x ((a : ℝ) * Pm) 1 m :=
      ⟨A.xpos, mul_pos (zero_lt_one.trans_le ha) hPm.pos,
        hPm.le.trans (mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_left hPm.pos.le ha) zero_le_one)⟩
    have hs := (hP.mul hQ).root zero_le_one (by norm_num)
    have hπ : 1 ≤ 4 * Real.pi := by linarith only [Real.pi_gt_three]
    have ht : Lo x (4 * Real.pi * Real.sqrt (P * ((a : ℝ) * Pm))) 1 ((p + m) / 2) :=
      ⟨A.xpos, mul_pos (zero_lt_one.trans_le hπ) hs.pos,
        hs.le.trans (mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_left hs.pos.le hπ) zero_le_one)⟩
    exact ((hhigh.div ht).replace (by norm_num : (16 * 1 : ℝ) * 1 ≤ 16)
      (show (n + 2 * u) / 2 + (k + l) - (p + m) / 2 =
        k + l + (2 * u + n) / 2 - (p + m) / 2 by ring)).cap_one
          (by norm_num) A.large.le ((by norm_num : (0 : ℝ) ≤ 49 / 100).trans hy)

theorem radius_lift {d : CRTLabel} (hd : B.Row d) (hs : 0 < d.S)
    (hb : d.S ∣ d.B) (hc : d.r₂.Coprime d.S)
    (heg : B.E₀ = x ^ g) (hn : Up x B.N₀ 2 n) (hN : x ^ n ≤ 2 * B.N₀) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ r + g + ε / 1000 ∧
      Up x (radius (key d)) 1 (s + n) ∧ Lo x (radius (key d)) 4 (s + n) := by
  let G := radius (key d)
  let v := Real.logb x G
  have hG : 0 < G := radius_pos _
  have hv : G = x ^ v := log_power A.large hG
  have hg := exponent_lower A.large A.gpos heg
  have hr := B.hr
  have he := B.he₀
  have hv' : v ≤ r + g + ε / 1000 + n := by
    apply (Real.rpow_le_rpow_left_iff A.large).mp
    rw [← hv, Real.rpow_add A.xpos, Real.rpow_add A.xpos, Real.rpow_add A.xpos, ← A.er, ← heg]
    calc
      _ ≤ 8 * B.R * B.E₀ * B.N₀ := hd.radius_le hs hb hc
      _ ≤ 8 * B.R * B.E₀ * (2 * x ^ n) := mul_le_mul_of_nonneg_left hn.le (by positivity)
      _ = B.R * B.E₀ * 16 * x ^ n := by ring
      _ ≤ B.R * B.E₀ * x ^ (ε / 1000) * x ^ n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          ((by norm_num : (16 : ℝ) ≤ 32).trans A.slack) (by positivity))
          (Real.rpow_pos_of_pos A.xpos _).le
  have hmax : x ^ (max 0 (v - n) + n) = max (x ^ n) G := by
    rcases le_total v n with h | h
    · have : G ≤ x ^ n := hv.le.trans (Real.rpow_le_rpow_of_exponent_le A.large.le h)
      rw [max_eq_left (sub_nonpos.mpr h), zero_add, max_eq_left this]
    · have : x ^ n ≤ G := (Real.rpow_le_rpow_of_exponent_le A.large.le h).trans_eq hv.symm
      rw [max_eq_right (sub_nonneg.mpr h), sub_add_cancel, max_eq_right this, ← hv]
  refine ⟨max 0 (v - n), le_max_left _ _, max_le ?_ ?_, ⟨A.xpos, hG.le, ?_⟩, ⟨A.xpos, hG, ?_⟩⟩
  · linarith only [A.rpos, hg, A.reg.pos]
  · linarith only [hv']
  · rw [one_mul, hmax]; exact le_max_right _ _
  · rw [hmax]
    exact max_le (by linarith only [hN, hd.radius_lower hs]) (by linarith only [radius_pos (key d)])

theorem different_lengths {d : CRTLabel} (hd : B.Row d) (hne : d.n₁ ≠ d.n₂)
    (heg : B.E₀ = x ^ g) (hen : B.N₀ = x ^ n) :
    r + g + n ≤ l + ε / 1000 ∧ B.L = x ^ (e - g + (l - n)) := by
  constructor
  · refine le_trans ?_ (le_add_of_nonneg_right (div_nonneg A.reg.pos.le (by norm_num)))
    apply (Real.rpow_le_rpow_left_iff A.large).mp
    rw [Real.rpow_add A.xpos, Real.rpow_add A.xpos, ← A.er, ← heg, ← hen, ← A.en]
    exact hd.unequal_size hne
  · rw [hd.unequal_length hne A.one_E, Real.rpow_add A.xpos, Real.rpow_sub A.xpos,
      Real.rpow_sub A.xpos, ← A.ee, ← heg, ← A.en, ← hen]
    ring

theorem same_lengths {d : CRTLabel} (hd : B.Row d) (heq : d.n₁ = d.n₂)
    (heg : B.E₀ = x ^ g) :
    Up x B.N₀ 2 l ∧ x ^ l ≤ 2 * B.N₀ ∧ Up x B.L 2 (e - g) ∧ Lo x B.L 2 (e - g) := by
  have h₀ : d.n₀ = d.n₁ := by unfold CRTLabel.n₀; rw [← heq, Nat.gcd_self]
  have hlu : B.N₀ ≤ 2 * B.N := hd.n₀.1.trans (by rw [h₀]; exact hd.n₁.2)
  have hll : B.N ≤ 2 * B.N₀ := hd.n₁.1.trans (by rw [← h₀]; exact hd.n₀.2)
  have hc : d.e₀ ≤ d.e₁ := Nat.le_of_dvd hd.crt.h₁ (Nat.gcd_dvd_left _ _)
  have he₀ := B.he₀
  have hn₀ := B.hn₀
  have hE : B.E₀ ≤ 2 * B.E := hd.e₀.1.trans ((Nat.cast_le.mpr hc).trans hd.e₁.2)
  have hratio : x ^ (e - g) = B.E / B.E₀ := by rw [Real.rpow_sub A.xpos, ← A.ee, ← heg]
  refine ⟨⟨A.xpos, B.hn₀.le, by rw [← A.en]; exact hlu⟩,
    by rw [← A.en]; exact hll, ⟨A.xpos, B.L_pos.le, ?_⟩, ⟨A.xpos, B.L_pos, ?_⟩⟩
  · rw [hratio, ← mul_div_assoc]
    apply max_le ((one_le_div he₀).mpr hE)
    rw [div_le_div_iff₀ (mul_pos he₀ hn₀) he₀]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hll B.he.le)
      he₀.le).trans_eq (by ring)
  · rw [hratio]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right (1 : ℝ)
      (B.E * B.N / (B.E₀ * B.N₀))) (by norm_num))
    rw [← mul_div_assoc, div_le_div_iff₀ he₀ (mul_pos he₀ hn₀)]
    exact le_trans (le_of_eq (by ring : B.E * (B.E₀ * B.N₀) = B.E * B.E₀ * B.N₀))
      ((mul_le_mul_of_nonneg_left hlu (mul_pos B.he he₀).le).trans_eq (by ring))

theorem same_size {ι : Type*} (I : Finset ι) {T : ℝ}
    (heg : B.E₀ = x ^ g)
    (h : (I.card : ℝ) ≤ 32 * B.R * B.E ^ 2 * B.N / B.E₀ * T) :
    Up x (I.card : ℝ) (32 * T) (r + 2 * e - g + l) := by
  refine ⟨A.xpos, Nat.cast_nonneg _, h.trans_eq ?_⟩
  rw [Real.rpow_add A.xpos, ← A.block_eq heg, ← A.en]
  ring

set_option maxHeartbeats 1700000 in
theorem local_rate {ι : Type*} (I : Finset ι) (f : ι → CRTLabel) (w : ι → ℂ)
    (hi : Set.InjOn f (I : Set ι)) {d : CRTLabel} (hd : B.Row d)
    (hs : 0 < d.S) (hb : d.S ∣ d.B) (hc : d.r₂.Coprime d.S)
    (hfit : ∀ i ∈ I, (B.sector (key d)).Fits B.L (f i) (w i)) {T : ℝ}
    (hcount : d.n₁ = d.n₂ → (I.card : ℝ) ≤ 32 * B.R * B.E ^ 2 * B.N / B.E₀ * T)
    {t j : ℕ} (ht : t ∈ Finset.range (K + 1)) (hj : bandScale j ≤ 16 * (H : ℝ) * B.L)
    (forward : Bool) (ω : ℝ) :
    B.R * (B.sector (key d)).price I f forward a H B.L (lScale t) (bandScale j) ω ≤
      sectorCharge I f (B.sector (key d)) a H B.L (lScale t) (bandScale j) ω (32 * T) *
        x ^ (2 * k + 3 * l - 4 * ε / 5) := by
  let g := Real.logb x B.E₀
  let p := Real.logb x (lScale t)
  let m := Real.logb x (bandScale j)
  have heg : B.E₀ = x ^ g := log_power A.large B.he₀
  have hep : lScale t = x ^ p := log_power A.large (zero_lt_one.trans_le (one_le_lScale t))
  have hem : bandScale j = x ^ m := log_power A.large (bandScale_pos j)
  have hg := exponent_lower A.large A.gpos heg
  have hgi := A.block_hi hd heg
  have hp := A.p_hi ht heg hep
  by_cases he : d.n₁ = d.n₂
  · have heq : (B.sector (key d)).equal = true := decide_eq_true he
    obtain ⟨hn₀, hN, hu, hl⟩ := A.same_lengths hd he heg
    obtain ⟨s, hs₀, _, huG, hlG⟩ := A.radius_lift hd hs hb hc heg hn₀ hN
    have hm := A.m_hi hj hu hem
    have hy := A.gap hp hm (show e - g = e - g + (l - l) by ring)
    have hw := A.wave (key d) hep hem heg hy hu hl hn₀ huG hlG
    have hI := A.same_size I heg (hcount he)
    simp only [Sector.price, sectorCharge, heq, ↓reduceIte]
    exact same_bound I A.reg hw A.rpos A.rhi hg hgi hs₀ hp hm hI
  · have hne : (B.sector (key d)).equal = false := decide_eq_false he
    let n := Real.logb x B.N₀
    have hen : B.N₀ = x ^ n := log_power A.large B.hn₀
    obtain ⟨hbudget, hL⟩ := A.different_lengths hd he heg hen
    have hn₀ := (Up.unit A.xpos hen).replace (by norm_num : (1 : ℝ) ≤ 2) rfl
    have hN : x ^ n ≤ 2 * B.N₀ := by rw [← hen]; linarith only [B.hn₀]
    obtain ⟨s, hs₀, hsi, huG, hlG⟩ := A.radius_lift hd hs hb hc heg hn₀ hN
    have hu := (Up.unit A.xpos hL).replace (by norm_num : (1 : ℝ) ≤ 2) rfl
    have hl := (Lo.unit A.xpos hL).replace (by norm_num : (1 : ℝ) ≤ 2) rfl
    have hm := A.m_hi hj hu hem
    have hy := A.gap hp hm rfl
    have hw := A.wave (key d) hep hem heg hy hu hl hn₀ huG hlG
    have hslice : SliceRange ε q k l e h r g n s p m :=
      ⟨A.rpos, A.rhi, hg, hgi, exponent_lower A.large A.npos hen, hbudget, hs₀, hsi, hp, hm⟩
    exact different_bound I f w A.reg hslice hw hi hfit hne A.small (radius_one _) hem forward ω _

end Grid

variable {ι : Type*}

def postTags (I : Finset ι) (f : ι → CRTLabel) :=
  (expanded I f).image (route f)

def pieces (I : Finset ι) (f : ι → CRTLabel) (z : Bool × ℕ) :=
  subfamily (expanded I f) (route f) z

def rowTau (I : Finset ι) (f : ι → CRTLabel) : ℝ :=
  ((I.sup fun i => (f i).B.divisors.card : ℕ) : ℝ)

def fee (I : Finset ι) (f : ι → CRTLabel) (B : Cell)
    (a H t j : ℕ) (ω : ℝ) (z : Bool × ℕ) :=
  sectorCharge (pieces I f z) (expandedLabel f) (B.sector z)
    a H B.L (lScale t) (bandScale j) ω (32 * rowTau I f)

def surcharge (I : Finset ι) (f : ι → CRTLabel) (B : Cell)
    (a H K J : ℕ) (ω : ℝ) :=
  4 * ∑ t ∈ Finset.range (K + 1), ∑ j ∈ activeScales H B.L J,
    ∑ z ∈ postTags I f, fee I f B a H t j ω z

theorem post_data {I : Finset ι} {f : ι → CRTLabel} (hr : ∀ i ∈ I, B.Row (f i))
    {p : SliceIndex ι} (hp : p ∈ expanded I f) :
    B.Row (expandedLabel f p) ∧ 0 < (expandedLabel f p).S ∧
      (expandedLabel f p).S ∣ (expandedLabel f p).B ∧
      (expandedLabel f p).r₂.Coprime (expandedLabel f p).S := by
  obtain ⟨hi, hs⟩ := Finset.mem_sigma.mp hp
  obtain ⟨hd, hc⟩ := Finset.mem_filter.mp hs
  have h := hr p.1 hi
  exact ⟨⟨h.crt, h.k, h.e₁, h.e₂, h.n₁, h.n₂, h.e₀, h.n₀, h.big⟩,
    Nat.pos_of_mem_divisors hd, Nat.dvd_of_mem_divisors hd, hc⟩

theorem post_fit {I : Finset ι} {f : ι → CRTLabel} (hr : ∀ i ∈ I, B.Row (f i))
    {z : Bool × ℕ} (p : SliceIndex ι) (hp : p ∈ pieces I f z) :
    (B.sector z).Fits B.L (expandedLabel f p) 0 := by
  obtain ⟨h₁, hz⟩ := Finset.mem_filter.mp hp
  obtain ⟨h, hs, hd, hc⟩ := post_data hr h₁
  rw [← hz]
  exact h.fits hs hd hc ((norm_zero : ‖(0 : ℂ)‖ = 0).le.trans B.hw)

theorem post_inj {I : Finset ι} {f : ι → CRTLabel} (hi : Set.InjOn f (I : Set ι))
    (hbase : ∀ i ∈ I, (f i).S = 1) (z : Bool × ℕ) :
    Set.InjOn (expandedLabel f) (pieces I f z : Set (SliceIndex ι)) :=
  fun _ hp _ hp' => expanded_injective hi hbase (Finset.mem_filter.mp hp).1
    (Finset.mem_filter.mp hp').1

theorem post_count {I : Finset ι} {f : ι → CRTLabel} (hr : ∀ i ∈ I, B.Row (f i))
    (hi : Set.InjOn f (I : Set ι)) (hbase : ∀ i ∈ I, (f i).S = 1)
    {z : Bool × ℕ} (hz : z.1 = true) :
    ((pieces I f z).card : ℝ) ≤ 32 * B.R * B.E ^ 2 * B.N / B.E₀ * rowTau I f := by
  have hh : pieces I f z ⊆ equalRows (expanded I f) (expandedLabel f) := by
    intro p hp
    obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨h₁, of_decide_eq_true ?_⟩
    exact (congrArg Prod.fst h₂).trans hz
  exact (Nat.cast_le.mpr (Finset.card_le_card hh)).trans
    (count_same_expanded hr hi hbase)

namespace Grid

variable (A : Grid B a H K x ε q k l e h r)
include A

theorem fee_rate {I : Finset ι} {f : ι → CRTLabel} (hr : ∀ i ∈ I, B.Row (f i))
    (hi : Set.InjOn f (I : Set ι)) (hbase : ∀ i ∈ I, (f i).S = 1)
    {z : Bool × ℕ} (hz : z ∈ postTags I f)
    {t j : ℕ} (ht : t ∈ Finset.range (K + 1)) (hj : bandScale j ≤ 16 * (H : ℝ) * B.L)
    (forward : Bool) (ω : ℝ) :
    B.R * (B.sector z).price (pieces I f z) (expandedLabel f) forward a H B.L
      (lScale t) (bandScale j) ω ≤
      fee I f B a H t j ω z * x ^ (2 * k + 3 * l - 4 * ε / 5) := by
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨h, hs, hd, hc⟩ := post_data hr hp
  exact A.local_rate _ _ (fun _ => 0) (post_inj hi hbase _) h hs hd hc
    (post_fit hr) (T := rowTau I f)
    (fun he => post_count hr hi hbase (decide_eq_true he)) ht hj forward ω

set_option maxHeartbeats 1700000 in
theorem offBill_rate {I : Finset ι} {f : ι → CRTLabel} (hr : ∀ i ∈ I, B.Row (f i))
    (hi : Set.InjOn f (I : Set ι)) (hbase : ∀ i ∈ I, (f i).S = 1)
    (J : ℕ) (ω : ℝ) :
    B.R * offBill I f (route f) B.sector a H K J B.L ω ≤
      surcharge I f B a H K J ω * x ^ (2 * k + 3 * l - 4 * ε / 5) := by
  let d := 2 * k + 3 * l - 4 * ε / 5
  let bill := fun t forward =>
    ∑ j ∈ activeScales H B.L J, packetBill (expanded I f) (expandedLabel f)
      (route f) B.sector a H B.L (lScale t) (bandScale j) ω forward
  let extra := fun t => ∑ j ∈ activeScales H B.L J, ∑ z ∈ postTags I f, fee I f B a H t j ω z
  have one (t : ℕ) (ht : t ∈ Finset.range (K + 1)) (forward : Bool) :
      B.R * bill t forward ≤ extra t * x ^ d := by
    dsimp only [bill, extra]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [packetBill, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun z hz =>
      A.fee_rate hr hi hbase hz ht (mem_activeScales.mp hj).2 forward ω
  change B.R * (2 * ∑ t ∈ Finset.range (K + 1), (bill t true + bill t false)) ≤
    4 * (∑ t ∈ Finset.range (K + 1), extra t) * x ^ d
  rw [mul_left_comm, Finset.mul_sum]
  calc
    _ ≤ 2 * ∑ t ∈ Finset.range (K + 1), (extra t * x ^ d + extra t * x ^ d) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t ht => ?_) (by norm_num)
      rw [mul_add]
      exact add_le_add (one t ht true) (one t ht false)
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul]; ring

end Grid

theorem surcharge_le {I : Finset ι} {f : ι → CRTLabel} {J : ℕ} {ω T : ℝ}
    (hT : 0 ≤ T)
    (hf : ∀ t ∈ Finset.range (K + 1), ∀ j ∈ activeScales H B.L J,
      ∀ z ∈ postTags I f, fee I f B a H t j ω z ≤ T) :
    surcharge I f B a H K J ω ≤ 4 * ((K : ℝ) + 1) * J * (postTags I f).card * T := by
  have hc : (activeScales H B.L J).card ≤ J :=
    (Finset.card_filter_le _ _).trans_eq (Finset.card_range J)
  calc
    _ ≤ 4 * ∑ _t ∈ Finset.range (K + 1), ∑ _j ∈ activeScales H B.L J,
        ∑ _z ∈ postTags I f, T := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t ht => ?_) (by norm_num)
      exact Finset.sum_le_sum fun j hj => Finset.sum_le_sum (hf t ht j hj)
    _ = 4 * ((K : ℝ) + 1) * (activeScales H B.L J).card * (postTags I f).card * T := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_range, Nat.cast_add, Nat.cast_one]
      ring
    _ ≤ _ := by gcongr

theorem postTags_count {I : Finset ι} {f : ι → CRTLabel} {V : ℕ}
    (h : ∀ p ∈ expanded I f, (expandedLabel f p).S * (expandedLabel f p).n₀ ≤ V) :
    (postTags I f).card ≤ 2 * (Nat.log 2 V + 1) := by
  have hs : postTags I f ⊆ (Finset.univ : Finset Bool) ×ˢ Finset.range (Nat.log 2 V + 1) := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (b := 2) (h p hp)))⟩
  exact (Finset.card_le_card hs).trans_eq (by simp [Finset.card_product])

theorem fee_nonneg (I : Finset ι) (f : ι → CRTLabel) (B : Cell)
    (a H t j : ℕ) (ω : ℝ) (z : Bool × ℕ) : 0 ≤ fee I f B a H t j ω z := by
  have hc := coefficient_nonneg (B.sector z).A (lScale t) ((a : ℝ) * bandScale j)
  unfold fee sectorCharge
  split_ifs
  · dsimp only [equalCharge, charge]
    positivity
  · dsimp only [unequalCharge, charge]
    split_ifs <;> positivity

theorem surcharge_nonneg (I : Finset ι) (f : ι → CRTLabel) (B : Cell)
    (a H K J : ℕ) (ω : ℝ) : 0 ≤ surcharge I f B a H K J ω :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun z _ => fee_nonneg I f B a H t j ω z)

end
end MaynardReduction.TripleSpectrum.Rate

/-
Section 18. A common budget for the logarithmic and divisor factors, chosen
before the label, both frequencies, the residue and the maximizing integral
parameter. All estimates below are uniform in the Mobius split.
-/

namespace MaynardReduction.TripleSpectrum.Rate

open Finset Real Filter
open MaynardReduction.TripleSpectrum.Raised
open MaynardReduction.TripleSpectrum.Raised.Additive
open MaynardReduction.TripleSpectrum.Raised.Double
open MaynardReduction.TripleSpectrum.Cell
open Erdos287.PairPrimeMoment
open scoped BigOperators Classical

noncomputable section

structure Ledger (x T : ℝ) : Prop where
  large : (10 : ℝ) ^ 12 ≤ x
  budget : (10 : ℝ) ^ 24 ≤ T
  source : 10 ^ 20 * fixedSourceConstant ^ 8 * Real.exp 200 ≤ T
  exponential : Real.exp 301200 ≤ T
  density : density6Cost ≤ T
  band : positiveBudget ^ 4 ≤ T
  column : columnCost positiveBudget ≤ T
  divisor : ∃ D : ℕ, 1 ≤ D ∧ (D : ℝ) ≤ T ∧
    ∀ m : ℕ, (m : ℝ) ≤ x ^ 16 → m.divisors.card ≤ D
  logs : ∀ y : ℝ, 1 ≤ y → y ≤ x ^ 16 → 1 + Real.log y ≤ T
  dyads : ∀ Y : ℕ, 1 ≤ Y → (Y : ℝ) ≤ x ^ 16 → (Nat.log 2 Y : ℝ) + 1 ≤ T

theorem ledger_eventually {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, Ledger x (x ^ (ε / 1000)) := by
  have h : 0 < ε / 1000 := by positivity
  have ht := tendsto_rpow_atTop h
  filter_upwards [eventually_ge_atTop ((10 : ℝ) ^ 12),
    ht.eventually (eventually_ge_atTop (10 ^ 24)),
    ht.eventually (eventually_ge_atTop (10 ^ 20 * fixedSourceConstant ^ 8 * Real.exp 200)),
    ht.eventually (eventually_ge_atTop (Real.exp 301200)),
    ht.eventually (eventually_ge_atTop density6Cost),
    ht.eventually (eventually_ge_atTop (positiveBudget ^ 4)),
    ht.eventually (eventually_ge_atTop (columnCost positiveBudget)),
    tau_packet h, uniform_real_log h, uniform_dyadic_log h] with
      x hx h₀ h₁ h₂ h₃ h₄ h₅ hτ hl hd
  obtain ⟨D, hD, hT, hv⟩ := hτ
  exact ⟨hx, h₀, h₁, h₂, h₃, h₄, h₅, ⟨D, hD,
    (le_self_pow₀ (show (1 : ℝ) ≤ D by exact_mod_cast hD) (by decide)).trans hT, hv⟩, hl, hd⟩

structure Tiny (T v : ℝ) (i : ℕ) : Prop where
  big : 2 ≤ T
  nn : 0 ≤ v
  le : v ≤ T ^ i

variable {x T u v w : ℝ} {i j : ℕ}

namespace Tiny

theorem one_le (h : Tiny T v i) : 1 ≤ T := (by norm_num : (1 : ℝ) ≤ 2).trans h.big

theorem raise (h : Tiny T v i) (hij : i ≤ j) : Tiny T v j :=
  ⟨h.big, h.nn, h.le.trans (pow_le_pow_right₀ h.one_le hij)⟩

theorem down (h : Tiny T v i) (hu : 0 ≤ u) (huv : u ≤ v) : Tiny T u i :=
  ⟨h.big, hu, huv.trans h.le⟩

theorem mul (a : Tiny T u i) (b : Tiny T v j) : Tiny T (u * v) (i + j) :=
  ⟨a.big, mul_nonneg a.nn b.nn, by
    rw [pow_add]
    exact mul_le_mul a.le b.le b.nn (a.nn.trans a.le)⟩

theorem pow (a : Tiny T u i) (n : ℕ) : Tiny T (u ^ n) (i * n) :=
  ⟨a.big, pow_nonneg a.nn n, by rw [pow_mul]; exact pow_le_pow_left₀ a.nn a.le n⟩

theorem add (a : Tiny T u i) (b : Tiny T v j) : Tiny T (u + v) (max i j + 1) := by
  refine ⟨a.big, add_nonneg a.nn b.nn, ?_⟩
  rw [pow_succ']
  have hu := (a.raise (le_max_left i j)).le
  have hv := (b.raise (le_max_right i j)).le
  exact (add_le_add hu hv).trans ((two_mul (T ^ max i j)).symm.le.trans
    (mul_le_mul_of_nonneg_right a.big (a.nn.trans hu)))

theorem root (a : Tiny T u i) : Tiny T (Real.sqrt u) ((i + 1) / 2) := by
  have ht := zero_lt_one.trans_le a.one_le
  refine ⟨a.big, Real.sqrt_nonneg _, (Real.sqrt_le_iff).mpr ⟨by positivity, ?_⟩⟩
  rw [← pow_mul]
  exact (a.raise (by omega : i ≤ (i + 1) / 2 * 2)).le

end Tiny

namespace Ledger

variable (env : Ledger x T)
include env

theorem one_x : 1 ≤ x := (by norm_num : (1 : ℝ) ≤ 10 ^ 12).trans env.large

theorem two : 2 ≤ T := (by norm_num : (2 : ℝ) ≤ 10 ^ 24).trans env.budget

theorem one : Tiny T 1 0 := ⟨env.two, zero_le_one, by rw [pow_zero]⟩

theorem number {c : ℝ} (h : 0 ≤ c) (hc : c ≤ 10 ^ 24) : Tiny T c 1 :=
  ⟨env.two, h, by rw [pow_one]; exact hc.trans env.budget⟩

theorem single {c : ℝ} (h : 0 ≤ c) (hc : c ≤ T) : Tiny T c 1 :=
  ⟨env.two, h, by rw [pow_one]; exact hc⟩

theorem exp : Tiny T (Real.exp 301000) 1 :=
  env.single (Real.exp_pos _).le ((Real.exp_le_exp.mpr (by norm_num)).trans env.exponential)

theorem band_cost : Tiny T (positiveBudget ^ 4) 1 := env.single (by positivity) env.band

theorem log_cost (hu : 1 ≤ u) (hv : u ≤ x ^ 16) : Tiny T (1 + Real.log u) 1 :=
  env.single (add_nonneg zero_le_one (Real.log_nonneg hu)) (env.logs u hu hv)

theorem tau {G L : ℝ} (hg : 0 ≤ G) (hG : G ≤ x) (hl : 0 ≤ L) (hL : L ≤ x) :
    Tiny T (tickets G L) 5 := by
  obtain ⟨D, hD, hT, hd⟩ := env.divisor
  exact (env.single (Nat.cast_nonneg _)
    ((tau_packet_fiber env.large hD hd hg hG hl hL).trans hT)).pow 5

theorem polar {G L H U : ℝ} (hg : 0 ≤ G) (hG : G ≤ x) (hl : 0 ≤ L) (hL : L ≤ x)
    (hh : 0 ≤ H) (hH : H ≤ x) (hu : 0 ≤ U) (hU : U ≤ x ^ 3) :
    Tiny T (polarEnvelope G L H U) 1 := by
  obtain ⟨D, hD, hT, hd⟩ := env.divisor
  exact env.single (zero_le_one.trans (polarEnvelope_one _ _ _ _))
    ((tau_packet_polar env.large hD hd hg hG hl hL hh hH hu hU).trans hT)

theorem one_le : 1 ≤ T := (by norm_num : (1 : ℝ) ≤ 2).trans env.two

theorem log8 : ((Nat.log 2 ⌊x ^ 8⌋₊ + 1 : ℕ) : ℝ) ≤ T := by
  rw [Nat.cast_add, Nat.cast_one]
  exact env.dyads _ (Nat.floor_pos.mpr (one_le_pow₀ env.one_x))
    ((Nat.floor_le (by positivity : 0 ≤ x ^ 8)).trans (pow_le_pow_right₀ env.one_x (by decide)))

theorem divisor8 (n : ℕ) (hn : (n : ℝ) ≤ x ^ 8) : (n.divisors.card : ℝ) ≤ T := by
  obtain ⟨D, _, hT, hd⟩ := env.divisor
  exact (Nat.cast_le.mpr (hd n (hn.trans (pow_le_pow_right₀ env.one_x (by decide))))).trans hT

theorem twice {i : ℕ} (hi : i + 1 ≤ 16) (h : u ≤ x ^ i) : 2 * u ≤ x ^ 16 := by
  have hb : 2 ≤ x := (by norm_num : (2 : ℝ) ≤ 10 ^ 12).trans env.large
  calc
    _ ≤ 2 * x ^ i := mul_le_mul_of_nonneg_left h (by norm_num)
    _ ≤ x * x ^ i := mul_le_mul_of_nonneg_right hb (pow_nonneg (zero_le_one.trans env.one_x) i)
    _ = x ^ (i + 1) := (pow_succ' x i).symm
    _ ≤ _ := pow_le_pow_right₀ env.one_x hi

set_option maxHeartbeats 1000000 in
theorem raised {B N : ℕ} {P C D : ℝ} (hB : (B : ℝ) ≤ x ^ 2)
    (hp : 1 ≤ P) (hP : P ≤ x ^ 2)
    (hz : 1 ≤ (N : ℝ) / B) (hZ : (N : ℝ) / B ≤ x ^ 2)
    (hw : 0 ≤ raisedShift B P C D) (hW : raisedShift B P C D ≤ 20 * T) :
    Tiny T (raisedShape N B P C D) 17 := by
  let Z := (N : ℝ) / B
  have hh := env.log_cost (show 1 ≤ 2 * Z by linarith only [hz])
    (env.twice (by decide : 2 + 1 ≤ 16) hZ)
  have hu : 1 ≤ 10 ^ 8 * P * Z := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hp) hz
  have hv : 10 ^ 8 * P * Z ≤ x ^ 16 := by
    have hx : (10 : ℝ) ^ 8 ≤ x := (by norm_num : (10 : ℝ) ^ 8 ≤ 10 ^ 12).trans env.large
    have hx' := env.one_x
    calc
      _ ≤ x * x ^ 2 * x ^ 2 := by dsimp only [Z]; gcongr
      _ = x ^ 5 := by ring
      _ ≤ _ := pow_le_pow_right₀ hx' (by decide)
  obtain ⟨d, hd, hT, hτ⟩ := env.divisor
  have ht := env.single (show 0 ≤ divisorEnvelope B P Z by unfold divisorEnvelope; positivity)
    ((tau_packet_raised env.large hd hτ hB (zero_le_one.trans hp) hP (zero_le_one.trans hz) hZ).trans hT)
  have hshift := ((env.number (by norm_num : (0 : ℝ) ≤ 20) (by norm_num)).mul
    (env.single (zero_le_one.trans env.one_le) le_rfl)).down hw hW
  have h₁ : Tiny T (directPart Z) 4 :=
    (((env.number (by norm_num : (0 : ℝ) ≤ 2) (by norm_num)).mul
      (env.single (Real.exp_pos _).le env.exponential)).mul hh).mul
        (env.number (by norm_num) (by norm_num))
  have h₂ : Tiny T (additivePart B Z P C D) 13 :=
    (((env.number (by norm_num) (by norm_num)).mul
      (env.single density6Cost_nonneg env.density)).mul ((env.one.add hshift).pow 2)).mul
      (((env.number (by norm_num) (by norm_num)).mul (ht.pow 2)).mul ((env.log_cost hu hv).pow 2))
  exact (env.number (by norm_num) (by norm_num)).mul
    ((env.number (by norm_num) (by norm_num)).mul
      ((h₁.mul (env.number (by norm_num) (by norm_num))).add
        (h₂.mul (env.number (by norm_num) (by norm_num)))))

theorem first {ι : Type*} (I : Finset ι) (f : ι → CRTLabel) (A : SpectralWindow) (P : ℝ)
    (h : ∀ i ∈ I, Tiny T (raisedShape ((f i).r₂ * (f i).S) (f i).B P A.C A.D) 17) :
    Tiny T (firstShape I f A P) 18 := by
  have ht := zero_le_one.trans env.one_le
  have hroof : Tiny T (roof I (fun i => raisedShape ((f i).r₂ * (f i).S) (f i).B P A.C A.D)) 17 :=
    ⟨env.two, roof_nonneg _ _, roof_le (pow_nonneg ht _) (fun i hi => (h i hi).le)⟩
  exact ((env.number (by norm_num : (0 : ℝ) ≤ 2) (by norm_num)).mul
    (env.one.add env.exp)).add hroof

theorem natural {d : ℝ} (hc : Tiny T u 1) (hd : Tiny T d i) :
    Tiny T (natCharge u d) (2 + (3 + i)) :=
  (env.exp.add (env.number (by norm_num) (by norm_num))).mul
    ((env.one.add (hc.mul (env.number (by norm_num) (by norm_num)))).mul hd)

theorem coefficient_cost {A : SpectralWindow} {P Q : ℝ}
    (hw : Tiny T A.weight 10) (hy : A.cap P Q ≤ x ^ 4) :
    Tiny T (coefficient A P Q) 13 := by
  have hu := env.log_cost (show 1 ≤ 2 * A.cap P Q by
      linarith only [show 1 ≤ A.cap P Q from le_max_left _ _])
    (env.twice (by decide : 4 + 1 ≤ 16) hy)
  exact (((env.number (by norm_num) (by norm_num)).mul hw).mul
    (env.single (by positivity) env.source)).mul hu

theorem priced {A : SpectralWindow} {P Q C D c d : ℝ}
    (hc : Tiny T (coefficient A P Q) 13)
    (h₁ : Tiny T C 1) (h₂ : Tiny T D 2) (hf : Tiny T c 25) (hs : Tiny T d 151) :
    Tiny T (charge A P Q 32 16 C D c d) 109 := by
  have h16 := env.number (by norm_num : (0 : ℝ) ≤ 16) (by norm_num)
  have h32 := env.number (by norm_num : (0 : ℝ) ≤ 32) (by norm_num)
  exact ((((hc.mul h32).mul (env.one.add ((h16.pow 2).mul (h₁.mul h₂)))).mul
    hf.root).mul hs.root)

theorem same_price {A : SpectralWindow} {P Pm V : ℝ} {a : ℕ}
    (hc : Tiny T (coefficient A P ((a : ℝ) * Pm)) 13)
    (ha : Tiny T (a : ℝ) 1) (hV : Tiny T V 2) :
    Tiny T (equalCharge A a P Pm V) 109 := by
  have h256 := env.number (by norm_num : (0 : ℝ) ≤ 256) (by norm_num)
  have h₂ := env.number (by norm_num : (0 : ℝ) ≤ 2) (by norm_num)
  have h68 := env.number (by norm_num : (0 : ℝ) ≤ 68) (by norm_num)
  have hf := env.natural (env.one.raise (by decide : 0 ≤ 1)) (h₂.mul (hV.mul env.one))
  have hs := env.natural ha (hV.mul (h68.mul env.band_cost))
  exact env.priced hc (h256.mul env.one) (h256.mul ha) (hf.raise (by decide)) (hs.raise (by decide))

theorem first_charge_cost {ι : Type*} {I : Finset ι} {f : ι → CRTLabel}
    {A : SpectralWindow} {P G L : ℝ}
    (hf : Tiny T (firstShape I f A P) 18) (ht : Tiny T (tickets G L) 5) :
    Tiny T (firstCharge I f A P (tickets G L * 256)) 25 := by
  have h256 := env.number (by norm_num : (0 : ℝ) ≤ 256) (by norm_num)
  have h257 := env.number (by norm_num : (0 : ℝ) ≤ 1 + 1 * 256) (by norm_num)
  exact hf.mul (h257.mul ((ht.mul h256).mul env.one))

theorem folded_price {ι : Type*} {I : Finset ι} {f : ι → CRTLabel}
    {S : Sector} {a H : ℕ} {L P Pm : ℝ}
    (hc : Tiny T (coefficient S.A P ((a : ℝ) * Pm)) 13)
    (ha : Tiny T (a : ℝ) 1) (hf : Tiny T (firstShape I f S.A P) 18)
    (ht : Tiny T (tickets S.G₀ L) 5) (hd : Tiny T (polarEnvelope S.G₀ L H 0) 1)
    (ω : ℝ) : Tiny T (unequalCharge I f S a H L P Pm ω false) 109 := by
  have h₀ := env.number (by norm_num : (0 : ℝ) ≤ 200000) (by norm_num)
  have h₁ := env.number (by norm_num : (0 : ℝ) ≤ 256 * 8) (by norm_num)
  have h₂ := env.number (by norm_num : (0 : ℝ) ≤ 256) (by norm_num)
  have h₃ := env.number (by norm_num : (0 : ℝ) ≤ 12) (by norm_num)
  have hfold : Tiny T (folded S.G₀ L H) 3 := (h₀.mul hd).mul env.band_cost
  exact env.priced hc h₁ (h₂.mul ha) (env.first_charge_cost hf ht)
    ((env.natural ha (ht.mul (hfold.mul h₃))).raise (by decide))

theorem crest_cost {G L Pm ω : ℝ} {a H : ℕ}
    (hd : Tiny T (polarEnvelope G L H (polarWidth a H Pm L)) 1)
    (hU : polarWidth a H Pm L ≤ x ^ 3)
    (hv : 1 ≤ polarGain a H G L) (hV : polarGain a H G L ≤ x ^ 3)
    (hw : |ω| * (H : ℝ) ≤ T ^ 21) :
    Tiny T (crest G L Pm ω a H) 140 := by
  have hu : 1 ≤ polarWidth a H Pm L := le_max_left _ _
  have h₁ := env.log_cost (show 1 ≤ 2 * polarGain a H G L by linarith only [hv])
    (env.twice (by decide : 3 + 1 ≤ 16) hV)
  have h₂ := (env.log_cost hu (hU.trans (pow_le_pow_right₀ env.one_x (by decide)))).down
    (Real.log_nonneg hu) (le_add_of_nonneg_left zero_le_one)
  have hm : Tiny T (max 1 (|ω| * (H : ℝ))) 21 :=
    ⟨env.two, zero_le_one.trans (le_max_left _ _),
      max_le (one_le_pow₀ env.one_le) hw⟩
  have h₅ := env.number (by norm_num : (0 : ℝ) ≤ 5) (by norm_num)
  have hco := env.single (zero_le_one.trans (columnCost_one positiveBudget)) env.column
  exact ((hco.mul (hd.pow 5)).mul (h₁.add h₂)).mul ((hm.add h₅).pow 6)

theorem crest_price {ι : Type*} {I : Finset ι} {f : ι → CRTLabel}
    {S : Sector} {a H : ℕ} {L P Pm ω : ℝ}
    (hc : Tiny T (coefficient S.A P ((a : ℝ) * Pm)) 13)
    (ha : Tiny T (a : ℝ) 1) (hf : Tiny T (firstShape I f S.A P) 18)
    (ht : Tiny T (tickets S.G₀ L) 5) (ht' : Tiny T (tickets S.G L) 5)
    (hc' : Tiny T (crest S.G L Pm ω a H) 140) :
    Tiny T (unequalCharge I f S a H L P Pm ω true) 109 := by
  have h₁ := env.number (by norm_num : (0 : ℝ) ≤ 256 * 8) (by norm_num)
  have h₂ := env.number (by norm_num : (0 : ℝ) ≤ 8) (by norm_num)
  have h₃ := env.number (by norm_num : (0 : ℝ) ≤ 18) (by norm_num)
  exact env.priced hc h₁ (h₂.mul ha) (env.first_charge_cost hf ht)
    (env.natural ha (ht'.mul (hc'.mul h₃)))

end Ledger

variable {B : Cell} {a H K : ℕ} {ε q k l e h r : ℝ}

theorem Range.coarse (w : Range ε q k l e h) :
    e ≤ 1 / 10 ∧ l ≤ 1 / 3 ∧ h ≤ 1 / 3 := by
  have he : e ≤ 1 / 10 := by
    rw [w.switch]
    refine max_le (by norm_num) ?_
    linarith only [w.long, w.product_hi, w.small]
  exact ⟨he, by linarith only [w.order, w.product_hi, w.small],
    by linarith only [w.order, w.product_hi, w.small, w.frequency_gap]⟩

namespace Grid

variable (A : Grid B a H K x ε q k l e h r)
include A

theorem r_coarse : r ≤ 1 / 8 := by
  linarith only [A.rhi, A.reg.product_hi, A.reg.qlo, A.reg.switch_nonneg, A.reg.small]

theorem x_bound {v i : ℝ} (hv : v = x ^ i) (hi : i ≤ 1) : v ≤ x := by
  rw [hv]
  exact (Real.rpow_le_rpow_of_exponent_le A.large.le hi).trans_eq (Real.rpow_one _)

theorem scaled {v i c : ℝ} (hv : v = x ^ i) (hc : c ≤ 32)
    (hi : ε / 1000 + i ≤ 1) : c * v ≤ x := by
  rw [hv]
  exact (mul_le_mul_of_nonneg_right (hc.trans A.slack)
    (Real.rpow_pos_of_pos A.xpos _).le).trans ((Real.rpow_add A.xpos _ _).symm.le.trans
      (A.x_bound rfl hi))

theorem H_small : (H : ℝ) ≤ x :=
  A.x_bound A.eh (by linarith only [A.reg.coarse.2.2])

theorem a_small : (a : ℝ) ≤ x := by
  have h := A.x_bound (show x ^ (ε / 1000) = x ^ (ε / 1000) from rfl)
    (by linarith only [A.reg.small])
  linarith only [A.small, h, A.large]

theorem E_N : B.E * B.N = x ^ (e + l) := by
  rw [A.ee, A.en, Real.rpow_add A.xpos]

theorem L_nominal : B.L ≤ B.E * B.N := by
  have hn : 1 ≤ B.N := by
    rw [A.en]
    exact Real.one_le_rpow A.large.le (by linarith only [A.reg.long])
  exact max_le (one_le_mul_of_one_le_of_one_le A.one_E hn)
    (div_le_self (mul_pos B.he B.hn).le (one_le_mul_of_one_le_of_one_le A.gpos A.npos))

theorem L_small : B.L ≤ x :=
  A.L_nominal.trans (A.x_bound A.E_N (by linarith only [A.reg.coarse.1, A.reg.coarse.2.1]))

theorem C_small : B.C ≤ x :=
  A.x_bound (show B.C = x ^ (k + l) by rw [A.ec, A.ed, A.en, Real.rpow_add A.xpos])
    (by linarith only [A.reg.product_hi, A.reg.small])

theorem two_N : 2 * B.N ≤ x := A.scaled A.en (by norm_num)
  (by linarith only [A.reg.coarse.2.1, A.reg.small])

theorem block_small : 8 * B.R * B.E ^ 2 / B.E₀ ≤ x := by
  have hr := B.hr
  have hu : B.R * B.E ^ 2 = x ^ (r + 2 * e) := by
    rw [Real.rpow_add A.xpos, two_mul, Real.rpow_add A.xpos, ← A.er, ← A.ee, sq]
  rw [mul_assoc]
  exact (div_le_self (by positivity) A.gpos).trans (A.scaled hu (by norm_num)
    (by linarith only [A.r_coarse, A.reg.coarse.1, A.reg.small]))

theorem max_dual : ((2 ^ (K + 1) : ℕ) : ℝ) ≤ x := by
  have hx := A.xpos
  have hr := B.hr
  calc
    _ ≤ x ^ (ε / 1000) * B.R * B.E ^ 2 / B.E₀ * B.N := A.dual
    _ ≤ x ^ (ε / 1000) * B.R * B.E ^ 2 * B.N :=
      mul_le_mul_of_nonneg_right (div_le_self (by positivity) A.gpos) B.hn.le
    _ = x ^ (ε / 1000 + r + 2 * e + l) := by
      rw [Real.rpow_add hx, Real.rpow_add hx, Real.rpow_add hx, two_mul, Real.rpow_add hx,
        ← A.er, ← A.ee, ← A.en, sq]
    _ ≤ _ := A.x_bound rfl (by linarith only
      [A.reg.coarse.1, A.reg.coarse.2.1, A.r_coarse, A.reg.small])

omit A in
theorem dual_point {t : ℕ} (ht : t ∈ Finset.range (K + 1)) :
    lScale t ≤ ((2 ^ (K + 1) : ℕ) : ℝ) := by
  calc
    _ ≤ 2 * ((2 ^ t : ℕ) : ℝ) := lScale_le t
    _ = ((2 ^ (t + 1) : ℕ) : ℝ) := by rw [pow_succ']; push_cast; rfl
    _ ≤ _ := Nat.cast_le.mpr (Nat.pow_le_pow_right (by norm_num) (Finset.mem_range.mp ht))

theorem band_small (env : Ledger x (x ^ (ε / 1000))) :
    ((2 * (Nat.log 2 ⌊16 * (H : ℝ) * B.L⌋₊ + 1) : ℕ) : ℝ) ≤ x ^ (2 * ε / 1000) := by
  have hx := A.xpos
  have hm : 16 * (H : ℝ) * B.L ≤ x ^ 8 := by
    have hl := B.L_pos
    have hh := A.H_small
    have hu := A.L_small
    have hc : 16 ≤ x := (by norm_num : (16 : ℝ) ≤ 10 ^ 12).trans env.large
    calc
      _ ≤ x * x * x := by gcongr
      _ = x ^ 3 := by ring
      _ ≤ _ := pow_le_pow_right₀ A.large.le (by decide)
  rw [Nat.cast_mul, Nat.cast_ofNat,
    show 2 * ε / 1000 = ε / 1000 + ε / 1000 by ring, Real.rpow_add hx]
  exact mul_le_mul env.two
    ((Nat.cast_le.mpr (Nat.add_le_add_right (Nat.log_mono_right (Nat.floor_mono hm)) 1)).trans
      env.log8) (Nat.cast_nonneg _) (Real.rpow_pos_of_pos hx _).le

omit A in
theorem common_n {d : CRTLabel} (hd : B.Row d) :
    B.N₀ ≤ 2 * B.N ∧ (d.n₀ : ℝ) ≤ 2 * B.N := by
  have hn := Nat.cast_pos.mp (B.hn.trans_le hd.n₁.1)
  have h := (Nat.cast_le.mpr (Nat.le_of_dvd hn (Nat.gcd_dvd_left d.n₁ d.n₂))).trans hd.n₁.2
  exact ⟨hd.n₀.1.trans h, h⟩

theorem radius_small {d : CRTLabel} (hd : B.Row d) (hs : 0 < d.S)
    (hb : d.S ∣ d.B) (hc : d.r₂.Coprime d.S) : radius (key d) ≤ x := by
  have he₀ := B.he₀
  have hr := B.hr
  have hn := B.hn₀
  have he := B.he
  have he' : B.E₀ ≤ 2 * B.E := hd.e₀.1.trans
    ((Nat.cast_le.mpr (Nat.le_of_dvd hd.crt.h₁ (Nat.gcd_dvd_left _ _))).trans hd.e₁.2)
  have hn' := (common_n hd).1
  calc
    _ ≤ 8 * B.R * B.E₀ * B.N₀ := hd.radius_le hs hb hc
    _ ≤ 8 * B.R * (2 * B.E) * (2 * B.N) := by gcongr
    _ = 32 * (B.R * (B.E * B.N)) := by ring
    _ ≤ _ := A.scaled (show B.R * (B.E * B.N) = x ^ (r + (e + l)) by
      rw [Real.rpow_add A.xpos, ← A.er, ← A.E_N]) le_rfl
        (by linarith only [A.r_coarse, A.reg.coarse.1, A.reg.coarse.2.1, A.reg.small])

theorem tower_small {d : CRTLabel} (hd : B.Row d) : 32 * B.N₀ * B.L ^ 2 ≤ x ^ 2 := by
  have hx := A.xpos
  have he := B.he
  have hn := B.hn
  have hl := B.L_pos
  have hn' := (common_n hd).1
  have hL := A.L_nominal
  have h₁ := A.slack
  have h₂ := (by norm_num : (2 : ℝ) ≤ 32).trans h₁
  calc
    _ ≤ 32 * (2 * B.N) * (B.E * B.N) ^ 2 := by gcongr
    _ ≤ x ^ (ε / 1000) * (x ^ (ε / 1000) * B.N) * (B.E * B.N) ^ 2 := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul h₁
        (mul_le_mul_of_nonneg_right h₂ hn.le) (by positivity) (by positivity)) (sq_nonneg _)
    _ = x ^ (ε / 1000 + (ε / 1000 + l) + 2 * (e + l)) := by
      rw [A.E_N, A.en, Real.rpow_add hx (ε / 1000 + (ε / 1000 + l)) (2 * (e + l)),
        Real.rpow_add hx (ε / 1000) (ε / 1000 + l), Real.rpow_add hx (ε / 1000) l,
        two_mul, Real.rpow_add hx (e + l) (e + l), sq]
    _ ≤ _ := by
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le A.large.le
        (by linarith only [A.reg.coarse.1, A.reg.coarse.2.1, A.reg.small])

theorem cap_small {d : CRTLabel} (hd : B.Row d) (t j : ℕ) :
    (B.window (key d)).cap (lScale t) ((a : ℝ) * bandScale j) ≤ x ^ 4 := by
  have hx := A.xpos
  have ha : (1 : ℝ) ≤ a := by exact_mod_cast Nat.succ_le_of_lt A.apos
  have h₀ : (1 / 2 : ℝ) ≤ lScale t * ((a : ℝ) * bandScale j) :=
    ((bandScale_half j).trans (le_mul_of_one_le_left (bandScale_pos j).le ha)).trans
      (le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg _) (bandScale_pos j).le)
        (one_le_lScale t))
  have h₁ : (1 / 2 : ℝ) ≤ Real.sqrt (lScale t * ((a : ℝ) * bandScale j)) :=
    Real.le_sqrt_of_sq_le ((by norm_num : ((1 / 2 : ℝ) ^ 2) ≤ 1 / 2).trans h₀)
  have hπ := Real.pi_gt_three
  have hden := (show (1 : ℝ) ≤ 4 * Real.pi * (1 / 2) by linarith only [hπ]).trans
    (mul_le_mul_of_nonneg_left h₁ (by positivity))
  have hu := (Real.sqrt_le_left hx.le).mpr (A.tower_small hd)
  have hh : (B.window (key d)).high ≤ x ^ 2 := by
    rw [sq]
    exact mul_le_mul hu A.C_small B.hc.le hx.le
  exact max_le (one_le_pow₀ A.large.le)
    ((div_le_self (B.window (key d)).high_nn hden).trans
      (hh.trans (pow_le_pow_right₀ A.large.le (by decide))))

theorem shift_width {d : CRTLabel} (hd : B.Row d)
    {t : ℕ} (ht : t ∈ Finset.range (K + 1)) :
    raisedShift d.B (lScale t) B.C B.D ≤ 20 * x ^ (ε / 1000) := by
  let V := B.R * B.E ^ 2 / (2 * B.E₀)
  have hv : 0 < V := (B.window (key d)).bpos
  have he := B.he₀
  have hr := B.hr
  have he' := B.he
  have hc := B.hc
  have hd' := B.hd
  have ht' := A.xpos
  have hp := (dual_point ht).trans A.dual
  have hu : B.D * 10 / ((d.B : ℝ) * B.C) ≤ B.D * 10 / (V * B.C) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right hd.block_bounds.1 hc.le)
  have hh : 0 ≤ lScale t := zero_le_one.trans (one_le_lScale t)
  exact (mul_le_mul hu hp hh (by positivity)).trans_eq (by
    unfold V
    rw [A.ec]
    have hn := B.hn
    field_simp; ring)

theorem first_term (env : Ledger x (x ^ (ε / 1000))) {d : CRTLabel} (hd : B.Row d)
    (hv : d.Valid) (hb : d.S ∣ d.B) {t : ℕ} (ht : t ∈ Finset.range (K + 1)) :
    Tiny (x ^ (ε / 1000)) (raisedShape (d.r₂ * d.S) d.B (lScale t) B.C B.D) 17 := by
  have hB : (0 : ℝ) < d.B := (B.window (key d)).bpos.trans_le hd.block_bounds.1
  have hc : d.S ≤ d.B := Nat.le_of_dvd (Nat.cast_pos.mp hB) hb
  have hZ : (((d.r₂ * d.S : ℕ) : ℝ) / d.B) ≤ x ^ 2 := by
    refine le_trans ?_ ((hd.ranges hv.S_pos).2.1.trans (A.tower_small hd))
    rw [div_le_iff₀ hB, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) (Nat.cast_nonneg _)
  have hx : x ≤ x ^ 2 := le_self_pow₀ A.large.le (by decide)
  have hh := one_le_lScale t
  have hp := (dual_point ht).trans (A.max_dual.trans hx)
  have hd' := B.hd
  have hc' := B.hc
  exact env.raised (hd.block_bounds.2.trans (A.block_small.trans hx)) hh hp
    ((one_le_div hB).mpr (Nat.cast_le.mpr hv.one_lt_and_scale.2))
    hZ (by unfold raisedShift; positivity) (A.shift_width hd ht)

theorem width_small (env : Ledger x (x ^ (ε / 1000))) {j : ℕ}
    (hj : bandScale j ≤ 16 * (H : ℝ) * B.L) :
    polarWidth a H (bandScale j) B.L ≤ x ^ 3 := by
  have hx := A.xpos
  have hh := A.H_small
  have hl := B.L_pos
  have hc : (10 : ℝ) ^ 8 * 16 ≤ x := (by norm_num : (10 : ℝ) ^ 8 * 16 ≤ 10 ^ 12).trans env.large
  have haux {v : ℝ} (hv : v ≤ x) : 10 ^ 8 * v * bandScale j / B.L ≤ x ^ 3 := by
    rw [div_le_iff₀ hl]
    calc
      _ ≤ 10 ^ 8 * x * (16 * (H : ℝ) * B.L) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hv (by norm_num)) hj
          (bandScale_pos j).le (by positivity)
      _ = (10 ^ 8 * 16) * x * H * B.L := by ring
      _ ≤ x * x * x * B.L := by gcongr
      _ = _ := by ring
  refine max_le (one_le_pow₀ A.large.le) (max_le (haux A.a_small) ?_)
  rw [mul_right_comm ((10 : ℝ) ^ 8)]
  exact haux hh

theorem gain_bounds {G Pm : ℝ} (hg : 0 < G) (hG : G ≤ x)
    (hr : PolarReady a H G B.L Pm) : 1 ≤ polarGain a H G B.L ∧ polarGain a H G B.L ≤ x ^ 3 := by
  have ha : (1 : ℝ) ≤ a := by exact_mod_cast Nat.succ_le_of_lt A.apos
  have hh : (1 : ℝ) ≤ H := by exact_mod_cast A.hpos
  have hx := A.xpos
  have hl := A.L_small
  have hl' := B.L_pos
  have hh' := A.H_small
  constructor
  · apply (one_le_div (zero_lt_one.trans_le ha)).mpr
    exact ((le_mul_of_one_le_right (Nat.cast_nonneg a) hh).trans hr.2.1).trans
      (le_mul_of_one_le_right (mul_pos hg hl').le hh)
  · refine le_trans (div_le_self (by positivity) ha) ?_
    calc
      _ ≤ x * x * x := by gcongr
      _ = _ := by ring

variable {ι : Type*} {I : Finset ι} {f : ι → CRTLabel}

theorem row_tau (env : Ledger x (x ^ (ε / 1000))) (hr : ∀ i ∈ I, B.Row (f i)) :
    Tiny (x ^ (ε / 1000)) (rowTau I f) 1 := by
  have hv : ∀ d ∈ I, (((f d).B.divisors.card) : ℝ) ≤ x ^ (ε / 1000) := by
    intro d hd
    exact env.divisor8 _ (((hr d hd).block_bounds.2.trans A.block_small).trans
      (le_self_pow₀ A.large.le (by decide)))
  refine env.single (show 0 ≤ rowTau I f by unfold rowTau; positivity) ?_
  unfold rowTau
  apply le_trans _ (Nat.floor_le (Real.rpow_pos_of_pos A.xpos (ε / 1000)).le)
  exact Nat.cast_le.mpr (Finset.sup_le fun d hd => Nat.le_floor (hv d hd))

set_option maxHeartbeats 1900000 in
theorem fee_small (env : Ledger x (x ^ (ε / 1000))) (hr : ∀ i ∈ I, B.Row (f i))
    {ω : ℝ} (hW : B.W ≤ x ^ (ε / 100)) (hω : |ω| * (H : ℝ) ≤ x ^ (21 * ε / 1000))
    {t j : ℕ} (ht : t ∈ Finset.range (K + 1)) (hj : bandScale j ≤ 16 * (H : ℝ) * B.L)
    {z : Bool × ℕ} (hz : z ∈ postTags I f) :
    Tiny (x ^ (ε / 1000)) (fee I f B a H t j ω z) 109 := by
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨hd, hs, hb, hc⟩ := post_data hr hp
  let d := expandedLabel f p
  let S := B.sector (key d)
  let J := pieces I f (key d)
  let P := lScale t
  let Pm := bandScale j
  let T := x ^ (ε / 1000)
  change Tiny T (sectorCharge J (expandedLabel f) S a H B.L P Pm ω (32 * rowTau I f)) 109
  have hw : Tiny T S.A.weight 10 := by
    refine ⟨env.two, B.hw, hW.trans_eq ?_⟩
    unfold T
    rw [← Real.rpow_mul_natCast A.xpos.le,
      show ε / 1000 * ((10 : ℕ) : ℝ) = ε / 100 by push_cast; ring]
  have hω' : |ω| * (H : ℝ) ≤ T ^ 21 := by
    unfold T
    rw [← Real.rpow_mul_natCast A.xpos.le,
      show ε / 1000 * ((21 : ℕ) : ℝ) = 21 * ε / 1000 by push_cast; ring]
    exact hω
  have ha : Tiny T (a : ℝ) 1 := env.single (Nat.cast_nonneg _)
    (by linarith only [A.small, Nat.cast_nonneg (α := ℝ) a])
  have hu : Tiny T (coefficient S.A P ((a : ℝ) * Pm)) 13 :=
    env.coefficient_cost hw (A.cap_small hd t j)
  by_cases he : S.equal = true
  · rw [sectorCharge, ite_eq_left he]
    exact env.same_price hu ha ((env.number (by norm_num : (0 : ℝ) ≤ 32) (by norm_num)).mul
      (A.row_tau env hr))
  have hne : S.equal = false := Bool.eq_false_iff.mpr he
  have h₀ : S.G₀ ≤ x := (common_n hd).1.trans A.two_N
  have h₁ : S.G ≤ x := A.radius_small hd hs hb hc
  have hf : Tiny T (firstShape J (expandedLabel f) S.A P) 18 := by
    refine env.first J (expandedLabel f) S.A P ?_
    intro q hq
    have hm : q ∈ expanded I f := (Finset.mem_filter.mp hq).1
    have hq' : S.Fits B.L (expandedLabel f q) 0 := post_fit hr q hq
    exact A.first_term env (post_data hr hm).1 (hq'.nerow hne) hq'.divisor ht
  have hτ := env.tau S.G₀pos.le h₀ B.L_pos.le A.L_small
  rw [sectorCharge, ite_eq_right he]
  by_cases hready : PolarReady a H S.G B.L Pm
  · rw [decide_eq_true hready]
    have hτ' := env.tau S.Gpos.le h₁ B.L_pos.le A.L_small
    have hU := A.width_small env hj
    have hU' : 0 ≤ polarWidth a H Pm B.L := zero_le_one.trans (le_max_left _ _)
    have hd' := env.polar S.Gpos.le h₁ B.L_pos.le A.L_small
      (Nat.cast_nonneg _) A.H_small hU' hU
    obtain ⟨hv, hV⟩ := A.gain_bounds S.Gpos h₁ hready
    exact env.crest_price hu ha hf hτ hτ' (env.crest_cost hd' hU hv hV hω')
  · rw [decide_eq_false hready]
    exact env.folded_price hu ha hf hτ
      (env.polar S.G₀pos.le h₀ B.L_pos.le A.L_small (Nat.cast_nonneg _) A.H_small le_rfl
        (pow_nonneg A.xpos.le 3)) ω

theorem dual_count (env : Ledger x (x ^ (ε / 1000))) :
    Tiny (x ^ (ε / 1000)) ((K : ℝ) + 1) 1 := by
  have h := env.dyads (2 ^ (K + 1))
    (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide)))
    (A.max_dual.trans (le_self_pow₀ A.large.le (by decide)))
  rw [Nat.log_pow (by decide : 1 < (2 : ℕ)), Nat.cast_add, Nat.cast_one] at h
  exact env.single (by positivity) (by linarith only [h])

theorem post_total (env : Ledger x (x ^ (ε / 1000))) (hr : ∀ i ∈ I, B.Row (f i)) :
    Tiny (x ^ (ε / 1000)) ((postTags I f).card : ℝ) 2 := by
  have hmap (p : SliceIndex ι) (hp : p ∈ expanded I f) :
      (expandedLabel f p).S * (expandedLabel f p).n₀ ≤ ⌊x ^ 8⌋₊ := by
    obtain ⟨hd, _, hb, _⟩ := post_data hr hp
    have hB := Nat.cast_pos.mp ((B.window (route f p)).bpos.trans_le hd.block_bounds.1)
    have hu := (Nat.cast_le.mpr (Nat.le_of_dvd hB hb)).trans
      (hd.block_bounds.2.trans A.block_small)
    have hv := (common_n hd).2.trans A.two_N
    apply Nat.le_floor
    rw [Nat.cast_mul]
    exact (mul_le_mul hu hv (Nat.cast_nonneg _) A.xpos.le).trans
      ((sq x).symm.le.trans (pow_le_pow_right₀ A.large.le (by decide)))
  have h₂ := env.number (by norm_num : (0 : ℝ) ≤ 2) (by norm_num)
  have hh := env.single (Nat.cast_nonneg _) env.log8
  exact (h₂.mul hh).down (Nat.cast_nonneg _) (by exact_mod_cast postTags_count hmap)

set_option maxHeartbeats 1000000 in
theorem surcharge_save {J : ℕ} {ω : ℝ}
    (env : Ledger x (x ^ (ε / 1000))) (hr : ∀ i ∈ I, B.Row (f i))
    (hW : B.W ≤ x ^ (ε / 100)) (hω : |ω| * (H : ℝ) ≤ x ^ (21 * ε / 1000))
    (hJ : (J : ℝ) ≤ x ^ (2 * ε / 1000)) :
    surcharge I f B a H K J ω ≤ x ^ (ε / 5) := by
  let T := x ^ (ε / 1000)
  have hT : 0 ≤ T := (Real.rpow_pos_of_pos A.xpos _).le
  have hj : Tiny T (J : ℝ) 2 := by
    refine ⟨env.two, Nat.cast_nonneg _, hJ.trans_eq ?_⟩
    unfold T
    rw [← Real.rpow_mul_natCast A.xpos.le, show ε / 1000 * ((2 : ℕ) : ℝ) =
      2 * ε / 1000 by push_cast; ring]
  have hf : Tiny T (T ^ 109) 109 := ⟨env.two, pow_nonneg hT _, le_rfl⟩
  have hco := ((((env.number (by norm_num : (0 : ℝ) ≤ 4) (by norm_num)).mul
    (A.dual_count env)).mul hj).mul (A.post_total env hr)).mul hf
  have hb : surcharge I f B a H K J ω ≤ 4 * ((K : ℝ) + 1) * J * (postTags I f).card * T ^ 109 :=
    surcharge_le (pow_nonneg hT _) fun _ ht _ hj _ hz =>
      (A.fee_small env hr hW hω ht (mem_activeScales.mp hj).2 hz).le
  refine hb.trans ((hco.raise (by decide : 1 + 1 + 2 + 2 + 109 ≤ 200)).le.trans_eq ?_)
  rw [← Real.rpow_mul_natCast A.xpos.le, show ε / 1000 * ((200 : ℕ) : ℝ) =
    ε / 5 by push_cast; ring]

end Grid

end
end MaynardReduction.TripleSpectrum.Rate
