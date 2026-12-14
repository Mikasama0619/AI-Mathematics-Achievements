import Mathlib

/-
Section 18. Restricted adaptation of Goldbach 10ed3398bc0117481174ea2782e043bb1e15d31a
(Meredith2328), with Erdos287 vendor arguments from
github.com/Galuisss/erdos-287-lean at 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef,
Apache-2.0, see LICENSE. The polar short double column, under local namespaces.
No project leaf theorem, no unrelated analytic dependency.
-/

-- Simultaneous unit peaks and determinant fibers from VendorSwitchDoubleArithmetic.
section PartDoubleTools

namespace MaynardReduction.TripleSpectrum.Raised.Double
open Finset
noncomputable section

theorem by_image {α β : Type*} {s : Finset α} [DecidableEq β]
    (f : α → β) (w : α → ℝ) {A C : ℝ}
    (hcard : ((s.image f).card : ℝ) ≤ A) (hc : 0 ≤ C)
    (h : ∀ t ⊆ s, ∀ b, (∀ p ∈ t, f p = b) → (∑ p ∈ t, w p) ≤ C) :
    (∑ p ∈ s, w p) ≤ A * C := by
  rw [← sum_fiberwise_of_maps_to (g := f) (t := s.image f)
    (fun p hp => mem_image_of_mem f hp) w]
  apply le_trans (sum_le_sum (g := fun _ => C) (fun b _ =>
    h _ (filter_subset _ _) b fun p hp => (mem_filter.mp hp).2))
  simpa only [sum_const, nsmul_eq_mul] using mul_le_mul_of_nonneg_right hcard hc

theorem card_image_via {α β γ : Type*} {s : Finset α} [DecidableEq β]
    (f : α → β) (g : β → γ) (t : Finset γ)
    (hg : ∀ p ∈ s, g (f p) ∈ t) (hinj : ∀ p ∈ s, ∀ q ∈ s, g (f p) = g (f q) → f p = f q) :
    (s.image f).card ≤ t.card := by
  refine card_le_card_of_injOn g ?_ ?_
  · rintro _ hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    exact hg p hp
  · intro i hi j hj he
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hj
    exact hinj p hp q hq he

theorem natAbs_cast (n : ℤ) : (n.natAbs : ℝ) = |(n : ℝ)| := by
  simpa only [Int.cast_natCast, Int.cast_abs] using congrArg (fun k : ℤ => (k:ℝ)) (Int.natCast_natAbs n)

theorem signed_code_inj {x y : ℤ}
    (h : ((decide (0 ≤ x)), x.natAbs) = ((decide (0 ≤ y)), y.natAbs)) : x = y := by
  simp only [Prod.mk.injEq, decide_eq_decide] at h
  omega

theorem card_signed_divisors {α : Type*} {s : Finset α} (f : α → ℤ)
    {n : ℤ} (hn : n ≠ 0) (hd : ∀ i ∈ s, f i ∣ n) :
    ((s.image f).card : ℝ) ≤ 2 * (n.natAbs.divisors.card : ℝ) := by
  have hh := card_image_via (s := s) f (fun z => (decide (0 ≤ z), z.natAbs))
    ((univ : Finset Bool) ×ˢ n.natAbs.divisors)
    (fun i hi => mem_product.mpr ⟨mem_univ _, Nat.mem_divisors.mpr
      ⟨Int.natAbs_dvd_natAbs.mpr (hd i hi), by omega⟩⟩)
    (fun _ _ _ _ h => signed_code_inj h)
  simp only [card_product, card_univ, Fintype.card_bool] at hh
  exact_mod_cast hh

theorem card_signed_bound {α : Type*} {s : Finset α} (f : α → ℤ)
    {B : ℝ} (hB : 0 ≤ B) (hn : ∀ i ∈ s, f i ≠ 0) (hf : ∀ i ∈ s, |(f i : ℝ)| ≤ B) :
    ((s.image f).card : ℝ) ≤ 2 * B := by
  have hh := card_image_via (s := s) f (fun z => (decide (0 ≤ z), z.natAbs))
    ((univ : Finset Bool) ×ˢ Icc 1 ⌊B⌋₊)
    (fun i hi => mem_product.mpr ⟨mem_univ _, mem_Icc.mpr
      ⟨by have := hn i hi; omega, Nat.le_floor (by rw [natAbs_cast]; exact hf i hi)⟩⟩)
    (fun _ _ _ _ h => signed_code_inj h)
  simp only [card_product, card_univ, Fintype.card_bool, Nat.card_Icc, Nat.add_sub_cancel] at hh
  exact (show ((s.image f).card : ℝ) ≤ 2 * (⌊B⌋₊ : ℝ) by exact_mod_cast hh).trans
    (mul_le_mul_of_nonneg_left (Nat.floor_le hB) (by norm_num))

theorem card_quotient {α : Type*} {s : Finset α} (f : α → ℤ)
    {m : ℕ} (hm : 0 < m) {B : ℝ} (hB : 0 ≤ B)
    (hd : ∀ i ∈ s, (m:ℤ) ∣ f i)
    (hn : ∀ i ∈ s, f i ≠ 0) (hf : ∀ i ∈ s, |(f i : ℝ)| ≤ B) :
    ((s.image f).card : ℝ) ≤ 2 * (B/m) := by
  let g := fun i => f i / (m:ℤ)
  have hq (i) (hi : i ∈ s) : g i * (m:ℤ) = f i := Int.ediv_mul_cancel (hd _ hi)
  have hsub : s.image f ⊆ (s.image g).image (fun z => z*(m:ℤ)) := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact mem_image.mpr ⟨g i,mem_image_of_mem _ hi,hq i hi⟩
  have hh := (card_le_card hsub).trans card_image_le
  refine (show ((s.image f).card : ℝ) ≤ (s.image g).card by exact_mod_cast hh).trans
    (card_signed_bound g (by positivity) ?_ ?_)
  · intro i hi he
    exact hn i hi (by rw [← hq i hi, he, zero_mul])
  · intro i hi
    rw [le_div_iff₀ (by positivity : (0:ℝ) < m)]
    have he : (g i : ℝ) * (m : ℝ) = f i := by exact_mod_cast hq i hi
    simpa only [← he, abs_mul, Nat.abs_cast] using hf i hi

end
end MaynardReduction.TripleSpectrum.Raised.Double

namespace MaynardReduction.TripleSpectrum.Raised.Double
open Finset
noncomputable section

theorem card_steps {α : Type*} {s : Finset α} (f : α → ℤ)
    {m : ℕ} (hm : 0 < m) {B : ℝ} (hB : 1 ≤ B)
    (hd : ∀ i ∈ s, (m:ℤ) ∣ f i)
    (hf : ∀ i ∈ s, |(f i : ℝ)| ≤ m * B) :
    ((s.image f).card : ℝ) ≤ 3 * B := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hsub : s.image f ⊆ insert 0 ((s.filter (fun i => f i ≠ 0)).image f) := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    by_cases hh : f i = 0
    · simp [hh]
    · exact mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨hi,hh⟩))
  have hh := (card_le_card hsub).trans (card_insert_le _ _)
  have hh' := card_quotient (s := s.filter (fun i => f i ≠ 0)) f hm (B:=m*B)
    (mul_nonneg hm'.le (by linarith)) (fun i hi => hd _ (mem_filter.mp hi).1)
    (fun i hi => (mem_filter.mp hi).2) (fun i hi => hf _ (mem_filter.mp hi).1)
  rw [mul_div_cancel_left₀ _ hm'.ne'] at hh'
  have hh'' : ((s.image f).card:ℝ) ≤
      ((s.filter (fun i => f i ≠ 0)).image f).card + (1:ℝ) := by exact_mod_cast hh
  exact hh''.trans (by linarith)

theorem card_positive {α : Type*} {s : Finset α} (f : α → ℕ)
    {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ i ∈ s, 0 < f i ∧ (f i:ℝ) ≤ B) :
    ((s.image f).card : ℝ) ≤ B := by
  have hs : s.image f ⊆ Icc 1 ⌊B⌋₊ := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact mem_Icc.mpr ⟨(hf _ hi).1,Nat.le_floor (hf _ hi).2⟩
  have hh := card_le_card hs
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hh
  exact (show ((s.image f).card:ℝ) ≤ (⌊B⌋₊:ℝ) by exact_mod_cast hh).trans (Nat.floor_le hB)

theorem card_factors {α : Type*} {s : Finset α} (f : α → ℕ)
    {n : ℤ} (hn : n ≠ 0) (hd : ∀ i ∈ s, (f i : ℤ) ∣ n) :
    ((s.image f).card : ℝ) ≤ n.natAbs.divisors.card := by
  have hs : s.image f ⊆ n.natAbs.divisors := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact Nat.mem_divisors.mpr ⟨by simpa using Int.natAbs_dvd_natAbs.mpr (hd i hi), by omega⟩
  exact_mod_cast card_le_card hs

end
end MaynardReduction.TripleSpectrum.Raised.Double

end PartDoubleTools

section PartDoubleBase

namespace MaynardReduction.TripleSpectrum.Raised.Double
open Finset
noncomputable section

structure Atom where
  u : ℕ
  x : ℤ
  y : ℤ
deriving DecidableEq

abbrev Point := Atom × Atom

def Atom.diff (a : ℕ) (p : Atom) : ℤ := p.x * p.y - (a:ℤ)^2

def Atom.cost (a m : ℕ) (p : Atom) : ℕ := Nat.gcd a (m*p.u) * Nat.gcd a p.u

def weight (a m : ℕ) (p : Point) : ℝ := Nat.gcd a (m*p.1.u*p.2.u)

structure Range (a m : ℕ) (M E L T : ℝ) : Prop where
  ha : 0 < a
  hm : 0 < m
  hM : (a:ℝ) ≤ M
  hE : 1 ≤ E
  hL : 1 ≤ L
  hT : 1 ≤ T
  tau : ∀ n : ℕ, (n:ℝ) ≤ 2*M^2 → (n.divisors.card:ℝ) ≤ T

structure Within (a m : ℕ) (M L : ℝ) (p : Atom) : Prop where
  upos : 0 < p.u
  ub : (p.u:ℝ) ≤ L
  xn : p.x ≠ 0
  yn : p.y ≠ 0
  xb : |(p.x:ℝ)| ≤ M
  yb : |(p.y:ℝ)| ≤ M
  dv : (m:ℤ)*p.u*(Nat.gcd a (m*p.u):ℕ) ∣ p.diff a

structure Good (a m : ℕ) (M E L : ℝ) (p : Point) : Prop where
  left : Within a m M L p.1
  right : Within a m M L p.2
  stepX : (m:ℤ) ∣ p.2.x - p.1.x
  stepY : (m:ℤ) ∣ p.2.y - p.1.y
  dx : |((p.2.x-p.1.x : ℤ):ℝ)| ≤ m*E
  dy : |((p.2.y-p.1.y : ℤ):ℝ)| ≤ m*E

variable {a m : ℕ} {M E L T : ℝ} {p : Point}

theorem Good.swap (h : Good a m M E L p) : Good a m M E L p.swap := by
  refine ⟨h.right, h.left, ?_, ?_, ?_, ?_⟩
  · simpa only [Prod.fst_swap, Prod.snd_swap, neg_sub] using dvd_neg.mpr h.stepX
  · simpa only [Prod.fst_swap, Prod.snd_swap, neg_sub] using dvd_neg.mpr h.stepY
  · simpa only [Prod.fst_swap, Prod.snd_swap, Int.cast_sub, abs_sub_comm] using h.dx
  · simpa only [Prod.fst_swap, Prod.snd_swap, Int.cast_sub, abs_sub_comm] using h.dy

theorem weight_swap (p : Point) : weight a m p.swap = weight a m p := by
  simp only [weight, Prod.fst_swap, Prod.snd_swap]
  rw [mul_right_comm]

theorem Range.M_nonneg (b : Range a m M E L T) : 0 ≤ M :=
  (Nat.cast_nonneg a).trans b.hM

theorem Range.tau_square (b : Range a m M E L T) :
    ((a^2).divisors.card:ℝ) ≤ T := by
  apply b.tau
  rw [Nat.cast_pow]
  have hh := pow_le_pow_left₀ (Nat.cast_nonneg a) b.hM 2
  nlinarith [sq_nonneg M]

theorem Within.prod_size {r : Atom} (b : Range a m M E L T) (h : Within a m M L r) :
    |((r.x*r.y:ℤ):ℝ)| ≤ M^2 := by
  rw [Int.cast_mul, abs_mul, sq]
  exact mul_le_mul h.xb h.yb (abs_nonneg _) b.M_nonneg

theorem Within.diff_size {r : Atom} (b : Range a m M E L T) (h : Within a m M L r) :
    |(r.diff a:ℝ)| ≤ 2*M^2 := by
  unfold Atom.diff
  rw [Int.cast_sub, two_mul]
  refine (abs_sub _ _).trans (add_le_add (h.prod_size b) ?_)
  simp only [Int.cast_pow, Int.cast_natCast, abs_of_nonneg (sq_nonneg (a:ℝ))]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) b.hM 2

theorem Within.factor_dvd {r : Atom} (h : Within a m M L r) :
    (r.u:ℤ) ∣ r.diff a :=
  dvd_trans (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) h.dv

theorem Within.cost_dvd {r : Atom} (h : Within a m M L r) :
    ((m * r.cost a m : ℕ):ℤ) ∣ r.diff a := by
  apply dvd_trans _ h.dv
  rw [← Int.natCast_mul, ← Int.natCast_mul, Int.natCast_dvd_natCast]
  unfold Atom.cost
  rw [mul_comm (Nat.gcd _ (m*r.u)), ← mul_assoc]
  exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl _) (Nat.gcd_dvd_right _ _)) (dvd_refl _)

theorem weight_nonneg (a m : ℕ) (p : Point) : 0 ≤ weight a m p := Nat.cast_nonneg _
theorem weight_le (ha : 0 < a) (p : Point) : weight a m p ≤ a := by
  unfold weight
  exact_mod_cast Nat.le_of_dvd ha (Nat.gcd_dvd_left _ _)

end
end MaynardReduction.TripleSpectrum.Raised.Double

end PartDoubleBase

section PartDoubleUnit

namespace MaynardReduction.TripleSpectrum.Raised.Double

private theorem unit_val_mul_inv_sub_one_dvd {c d : ℕ} [NeZero c] (hd : d ∣ c)
    (z : (ZMod c)ˣ) :
    (d : ℤ) ∣ ((z : ZMod c).val : ℤ) * (((z⁻¹ : (ZMod c)ˣ) : ZMod c).val : ℤ) - 1 := by
  apply (Int.natCast_dvd_natCast.mpr hd).trans
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  have hmul : (z : ZMod c) * ((z⁻¹ : (ZMod c)ˣ) : ZMod c) = 1 := z.val_inv
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_one,
    ZMod.natCast_zmod_val, hmul, sub_self]

theorem unit_fiber_bound {c m a u v : ℕ} [NeZero c] (hc : c = m*u*v)
    (hcop : u.Coprime v) (x y : ℤ) (S : Finset (ZMod c)ˣ)
    (hx : ∀ z ∈ S, (m : ℤ)*u ∣ x - (a : ℤ)*((z : ZMod c).val : ℤ))
    (hy : ∀ z ∈ S, (m : ℤ)*v ∣ y - (a : ℤ)*((z : ZMod c).val : ℤ)) :
    S.card ≤ Nat.gcd a c := by
  let g := Nat.gcd a c
  let q := c / g
  let val (z : (ZMod c)ˣ) := (z : ZMod c).val
  have hcpos : 0 < c := Nat.pos_of_ne_zero (NeZero.ne c)
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hcpos
  have hgq : g*q = c := Nat.mul_div_cancel' (Nat.gcd_dvd_right a c)
  have hq : 0 < q := Nat.pos_of_ne_zero fun h =>
    hcpos.ne' (by simpa only [h, mul_zero] using hgq.symm)
  have hlcm : Int.lcm ((m : ℤ)*u) ((m : ℤ)*v) = c := by
    rw [Int.lcm_mul_left, Int.lcm_eq_natAbs_lcm_natAbs]
    simp only [Int.natAbs_natCast]
    rw [hcop.lcm_eq_mul, hc, mul_assoc]
  change S.card ≤ g
  rw [← Finset.card_range g]
  apply Finset.card_le_card_of_injOn (fun z : (ZMod c)ˣ => val z / q)
  · intro z _
    change val z / q ∈ Finset.range g
    rw [Finset.mem_range, Nat.div_lt_iff_lt_mul hq, hgq]
    exact ZMod.val_lt _
  · intro z hz z' hz' hquot
    change val z / q = val z' / q at hquot
    let δ := (val z' : ℤ) - (val z : ℤ)
    have hu : (m : ℤ)*u ∣ (a : ℤ)*δ := by
      convert dvd_sub (hx z hz) (hx z' hz') using 1
      dsimp [δ, val]
      ring
    have hv : (m : ℤ)*v ∣ (a : ℤ)*δ := by
      convert dvd_sub (hy z hz) (hy z' hz') using 1
      dsimp [δ, val]
      ring
    have hd : (c : ℤ) ∣ (a : ℤ)*δ := hlcm ▸ Int.coe_lcm_dvd hu hv
    have hgd : (c : ℤ) ∣ (g : ℤ)*δ := by
      have hh := Int.dvd_gcd_mul_iff_dvd_mul.mpr hd
      simpa only [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast, Nat.gcd_comm c a, g] using hh
    obtain ⟨k, hk⟩ := hgd
    have hgq' : (g : ℤ)*(q : ℤ) = c := by exact_mod_cast hgq
    have hδ : (q : ℤ) ∣ δ := by
      refine ⟨k, mul_left_cancel₀ (Int.natCast_ne_zero.mpr hg.ne') ?_⟩
      simpa only [← mul_assoc, hgq'] using hk
    have hrem : val z % q = val z' % q := Nat.modEq_iff_dvd.mpr hδ
    have hval : val z = val z' := by
      calc
        val z = val z % q + q * (val z / q) := (Nat.mod_add_div _ _).symm
        _ = val z' % q + q * (val z' / q) := by rw [hrem, hquot]
        _ = val z' := Nat.mod_add_div _ _
    exact Units.ext (ZMod.val_injective c hval)

theorem unit_product_bound {c m a u v : ℕ} [NeZero c] (hc : c = m*u*v)
    (z : (ZMod c)ˣ) (x y : ℤ)
    (hx : (m : ℤ)*u ∣ x - (a : ℤ)*((z : ZMod c).val : ℤ))
    (hy : (m : ℤ)*u ∣ y - (a : ℤ)*(((z⁻¹ : (ZMod c)ˣ) : ZMod c).val : ℤ)) :
    (m : ℤ)*u*(Nat.gcd a (m*u) : ℤ) ∣ x*y - (a : ℤ)^2 := by
  let A : ℤ := a
  let M : ℤ := (m : ℤ)*u
  let g : ℤ := Nat.gcd a (m*u)
  let t : ℤ := (z : ZMod c).val
  let t' : ℤ := ((z⁻¹ : (ZMod c)ˣ) : ZMod c).val
  have hm : m*u ∣ c := ⟨v, hc⟩
  have hmul : M ∣ t*t' - 1 := by
    simpa only [M, t, t', Nat.cast_mul] using unit_val_mul_inv_sub_one_dvd hm z
  have hgA : g ∣ A := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left a (m*u))
  have hgM : g ∣ M := by
    change (Nat.gcd a (m*u) : ℤ) ∣ (m : ℤ)*(u : ℤ)
    exact_mod_cast Nat.gcd_dvd_right a (m*u)
  change M ∣ x - A*t at hx
  change M ∣ y - A*t' at hy
  obtain ⟨kx, hkx⟩ := hx
  obtain ⟨ky, hky⟩ := hy
  obtain ⟨k, hk⟩ := hmul
  obtain ⟨A', hA'⟩ := hgA
  obtain ⟨M', hM'⟩ := hgM
  have hxe : x = A*t + M*kx := by linarith only [hkx]
  have hye : y = A*t' + M*ky := by linarith only [hky]
  change M*g ∣ x*y - A^2
  refine ⟨A*A'*k + A'*t*ky + A'*t'*kx + M'*kx*ky, ?_⟩
  calc
    x*y - A^2 = A^2 * (t*t' - 1) + M * (A*t*ky + A*t'*kx + M*kx*ky) := by
      rw [hxe, hye]
      ring
    _ = _ := by rw [hk, hA', hM']; ring

theorem unit_nonzero {c m a u v : ℕ} [NeZero c] (hc : c = m*u*v)
    (ha : 0 < a) (hu : a < m*u) (z : (ZMod c)ˣ) (x : ℤ)
    (hx : (m : ℤ)*u ∣ x - (a : ℤ)*((z : ZMod c).val : ℤ)) : x ≠ 0 := by
  rintro rfl
  let t : ℤ := (z : ZMod c).val
  let t' : ℤ := ((z⁻¹ : (ZMod c)ˣ) : ZMod c).val
  have hm : m*u ∣ c := ⟨v, hc⟩
  have hmul : (m : ℤ)*u ∣ t*t' - 1 := by
    simpa only [t, t', Nat.cast_mul] using unit_val_mul_inv_sub_one_dvd hm z
  have h₁ : (m : ℤ)*u ∣ (a : ℤ)*t := by simpa only [zero_sub, dvd_neg, t] using hx
  have h₂ := dvd_mul_of_dvd_left h₁ t'
  have h₃ := dvd_mul_of_dvd_right hmul (a : ℤ)
  have ha' : (m : ℤ)*u ∣ (a : ℤ) := by
    convert dvd_sub h₂ h₃ using 1
    ring
  have ha'' : m*u ∣ a := by exact_mod_cast ha'
  exact (not_le_of_gt hu) (Nat.le_of_dvd ha ha'')

theorem gcd_fiber_budget {c m a u v : ℕ} (hc : c = m*u*v)
    (h : Nat.gcd a v ≤ Nat.gcd a u) :
    Nat.gcd a c ≤ Nat.gcd a (m*u) * Nat.gcd a u := by
  rw [hc]
  rcases eq_or_ne a 0 with rfl | ha
  · simpa only [Nat.gcd_zero_left] using Nat.mul_le_mul_left (m*u) h
  · exact (Nat.le_of_dvd
      (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ ha.bot_lt) (Nat.gcd_pos_of_pos_left _ ha.bot_lt))
      (Nat.gcd_mul_right_dvd_mul_gcd a (m*u) v)).trans (Nat.mul_le_mul_left _ h)

end MaynardReduction.TripleSpectrum.Raised.Double

end PartDoubleUnit

section PartDoubleRep

namespace MaynardReduction.TripleSpectrum.Raised.Double

theorem small_reps {m u v a c : ℕ} [NeZero c] (hc : c = m*u*v) (z : (ZMod c)ˣ)
    {L H P A : ℝ} (hL : 1 ≤ L) (hH : 1 ≤ H) (hP : 0 < P) (hp : P ≤ 16*H*L)
    (hA : 1 ≤ A) (hu : (u : ℝ) ≤ 4*L) (hv : (v : ℝ) ≤ 4*L) (θ : ℝ)
    (h₁ : H*|u*θ - (round (u*θ) : ℝ)| ≤ A)
    (h₂ : H*|v*θ - (round (v*θ) : ℝ)| ≤ A)
    (h₃ : let b := ((a : ℝ)*(z : ZMod c).val)/(c : ℝ) + θ
      P*|b - (round b : ℝ)| ≤ A) :
    ∃ x y : ℤ, (m : ℤ)*u ∣ x - (a : ℤ)*((z : ZMod c).val : ℤ) ∧
      (m : ℤ)*v ∣ y - (a : ℤ)*((z : ZMod c).val : ℤ) ∧
      |(x : ℝ)| ≤ 128*A*m*L^2/P ∧ |(y : ℝ)| ≤ 128*A*m*L^2/P ∧
      |((y-x : ℤ) : ℝ)| ≤ 8*A*m*L/H ∧ |(x : ℝ)| ≤ (c : ℝ) ∧ |(y : ℝ)| ≤ (c : ℝ) := by
  let b := ((a : ℝ)*(z : ZMod c).val)/(c : ℝ) + θ
  let r := round b
  let r₁ := round ((u : ℝ)*θ)
  let r₂ := round ((v : ℝ)*θ)
  let x : ℤ := (a : ℤ)*(z : ZMod c).val - (c : ℤ)*r + (m : ℤ)*u*r₂
  let y : ℤ := (a : ℤ)*(z : ZMod c).val - (c : ℤ)*r + (m : ℤ)*v*r₁
  have hcZ : (c : ℤ) = (m : ℤ)*u*v := by exact_mod_cast hc
  have hcR : (c : ℝ) = (m : ℝ)*u*v := by exact_mod_cast hc
  have hc₀ : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne c)
  have hcb : (c : ℝ)*b = (a : ℝ)*(z : ZMod c).val + (c : ℝ)*θ := by
    dsimp only [b]
    rw [mul_add]
    field_simp
  let e := b - (r : ℝ)
  let e₁ := (u : ℝ)*θ - (r₁ : ℝ)
  let e₂ := (v : ℝ)*θ - (r₂ : ℝ)
  have hx : (x : ℝ) = (c : ℝ)*e - (m : ℝ)*u*e₂ := by
    dsimp only [x, e, e₂]
    push_cast
    linear_combination -hcb - θ * hcR
  have hy : (y : ℝ) = (c : ℝ)*e - (m : ℝ)*v*e₁ := by
    dsimp only [y, e, e₁]
    push_cast
    linear_combination -hcb - θ * hcR
  have hh : 0 < H := by positivity
  have he : |e| ≤ A/P := (le_div_iff₀ hP).2 (by rw [mul_comm |e| P]; exact h₃)
  have he₁ : |e₁| ≤ A/H := (le_div_iff₀ hh).2 (by rw [mul_comm |e₁| H]; exact h₁)
  have he₂ : |e₂| ≤ A/H := (le_div_iff₀ hh).2 (by rw [mul_comm |e₂| H]; exact h₂)
  have hmu : (m : ℝ)*u ≤ 4*m*L := by
    calc
      _ ≤ (m : ℝ)*(4*L) := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)
      _ = _ := by ring
  have hmv : (m : ℝ)*v ≤ 4*m*L := by
    calc
      _ ≤ (m : ℝ)*(4*L) := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _)
      _ = _ := by ring
  have hcm : (c : ℝ) ≤ 16*m*L^2 := by
    rw [hcR]
    calc
      _ ≤ (4*(m : ℝ)*L)*(4*L) := mul_le_mul hmu hv (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring
  have hcE : |(c : ℝ)*e| ≤ (16*(m : ℝ)*L^2)*(A/P) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul hcm he (abs_nonneg _) (by positivity)
  have huE : |(m : ℝ)*u*e₂| ≤ (4*(m : ℝ)*L)*(A/H) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (m : ℝ)*u)]
    exact mul_le_mul hmu he₂ (abs_nonneg _) (by positivity)
  have hvE : |(m : ℝ)*v*e₁| ≤ (4*(m : ℝ)*L)*(A/H) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (m : ℝ)*v)]
    exact mul_le_mul hmv he₁ (abs_nonneg _) (by positivity)
  have hscale : A/H ≤ (16*L)*(A/P) := by
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hh hP).2
    calc
      _ ≤ A*(16*H*L) := mul_le_mul_of_nonneg_left hp (by positivity)
      _ = _ := by ring
  have hsize : (16*(m : ℝ)*L^2)*(A/P) + (4*(m : ℝ)*L)*(A/H) ≤ 128*A*m*L^2/P := by
    calc
      _ ≤ (16*(m : ℝ)*L^2)*(A/P) + (4*(m : ℝ)*L)*((16*L)*(A/P)) :=
        by exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hscale (by positivity))
      _ = 80*A*m*L^2/P := by ring
      _ ≤ _ := by gcongr; norm_num
  have hxTriangle : |(x : ℝ)| ≤ |(c : ℝ)*e| + |(m : ℝ)*u*e₂| := by
    rw [hx]
    simpa only [Real.norm_eq_abs] using norm_sub_le ((c : ℝ)*e) ((m : ℝ)*u*e₂)
  have hyTriangle : |(y : ℝ)| ≤ |(c : ℝ)*e| + |(m : ℝ)*v*e₁| := by
    rw [hy]
    simpa only [Real.norm_eq_abs] using norm_sub_le ((c : ℝ)*e) ((m : ℝ)*v*e₁)
  have round_bound (q f : ℝ) (hq : 0 ≤ q) (hqc : q ≤ c) (hf : |f| ≤ 1/2) :
      |(c : ℝ)*e| + |q*f| ≤ (c : ℝ) := by
    have heHalf : |e| ≤ 1/2 := abs_sub_round b
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg c), abs_of_nonneg hq]
    have hCe := mul_le_mul_of_nonneg_left heHalf (Nat.cast_nonneg (α := ℝ) c)
    have hQf := mul_le_mul hqc hf (abs_nonneg f) (Nat.cast_nonneg c)
    linarith only [hCe, hQf]
  have huc : (m : ℝ)*u ≤ c := by
    have hvpos : 1 ≤ v := Nat.one_le_iff_ne_zero.mpr fun h =>
      NeZero.ne c (by simp [hc, h])
    rw [hcR]
    exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast hvpos)
  have hvc : (m : ℝ)*v ≤ c := by
    have hupos : 1 ≤ u := Nat.one_le_iff_ne_zero.mpr fun h =>
      NeZero.ne c (by simp [hc, h])
    rw [hcR, mul_right_comm]
    exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast hupos)
  refine ⟨x, y, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨r₂ - (v : ℤ)*r, ?_⟩
    dsimp only [x]
    rw [hcZ]
    ring
  · refine ⟨r₁ - (u : ℤ)*r, ?_⟩
    dsimp only [y]
    rw [hcZ]
    ring
  · exact hxTriangle.trans ((add_le_add hcE huE).trans hsize)
  · exact hyTriangle.trans ((add_le_add hcE hvE).trans hsize)
  · have hdiff : ((y-x : ℤ) : ℝ) = (m : ℝ)*u*e₂ - (m : ℝ)*v*e₁ := by
      rw [Int.cast_sub, hx, hy]
      ring
    rw [hdiff]
    calc
      _ ≤ |(m : ℝ)*u*e₂| + |(m : ℝ)*v*e₁| := by
        simpa only [Real.norm_eq_abs] using norm_sub_le ((m : ℝ)*u*e₂) ((m : ℝ)*v*e₁)
      _ ≤ (4*(m : ℝ)*L)*(A/H) + (4*(m : ℝ)*L)*(A/H) := add_le_add huE hvE
      _ = _ := by ring
  · exact hxTriangle.trans (round_bound _ _ (by positivity) huc (abs_sub_round _))
  · exact hyTriangle.trans (round_bound _ _ (by positivity) hvc (abs_sub_round _))

end MaynardReduction.TripleSpectrum.Raised.Double

end PartDoubleRep

section PartDoublePhase

namespace MaynardReduction.TripleSpectrum.Raised.Double

noncomputable section

def Phase {c : ℕ} (u v a : ℕ) (z : (ZMod c)ˣ) (H P A : ℝ) : Prop :=
  ∃ θ : ℝ, H*|u*θ - (round (u*θ) : ℝ)| ≤ A ∧
    H*|v*θ - (round (v*θ) : ℝ)| ≤ A ∧
    (let b := ((a : ℝ)*(z : ZMod c).val)/(c : ℝ) + θ
     P*|b - (round b : ℝ)| ≤ A)

theorem Phase.mono {c u v a : ℕ} {z : (ZMod c)ˣ} {H P A B : ℝ}
    (h : Phase u v a z H P A) (hAB : A ≤ B) : Phase u v a z H P B := by
  obtain ⟨θ,h₁,h₂,h₃⟩ := h
  exact ⟨θ,h₁.trans hAB,h₂.trans hAB,le_trans h₃ hAB⟩

structure Admissible (a m : ℕ) (L : ℝ) (c : ℕ) (p : ℕ × ℕ) : Prop where
  modulus : c = m*p.1*p.2
  cop : p.1.Coprime p.2
  lo1 : a < m*p.1
  lo2 : a < m*p.2
  hi1 : (p.1:ℝ) ≤ 4*L
  hi2 : (p.2:ℝ) ≤ 4*L

variable {a m c : ℕ} {M E L P H A : ℝ} {p : ℕ × ℕ}

theorem Admissible.ne (h : Admissible a m L c p) : c ≠ 0 := by
  have hu : 0 < m*p.1 := Nat.zero_le _ |>.trans_lt h.lo1
  have hv : 0 < p.2 := Nat.pos_of_ne_zero (by
    intro e
    have he := h.lo2
    rw [e, mul_zero] at he
    omega)
  rw [h.modulus]
  exact (mul_pos hu hv).ne'

structure Represents (a m : ℕ) (p : ℕ × ℕ) {c : ℕ} (z : (ZMod c)ˣ) (r : Point) : Prop where
  pair : p = (r.1.u,r.2.u)
  proj1 : (m:ℤ)*r.1.u ∣ r.1.x - (a:ℤ)*((z : ZMod c).val:ℤ)
  proj2 : (m:ℤ)*r.2.u ∣ r.2.x - (a:ℤ)*((z : ZMod c).val:ℤ)

private theorem step_dvd {u v : ℕ} {x y b : ℤ}
    (h : (m:ℤ)*u ∣ x - b) (h' : (m:ℤ)*v ∣ y - b) :
    (m:ℤ) ∣ y-x := by
  simpa only [sub_sub_sub_cancel_right] using
    dvd_sub ((dvd_mul_right (m:ℤ) v).trans h') ((dvd_mul_right (m:ℤ) u).trans h)

private theorem get_within {u v : ℕ} [NeZero c] {x y : ℤ}
    (ha : 0 < a) (hc : c = m*u*v) (hu : a < m*u) (hb : (u:ℝ) ≤ 4*L)
    (z : (ZMod c)ˣ)
    (hx : (m:ℤ)*u ∣ x - (a:ℤ)*((z : ZMod c).val:ℤ))
    (hy : (m:ℤ)*u ∣ y - (a:ℤ)*(((z⁻¹ : (ZMod c)ˣ) : ZMod c).val:ℤ))
    (hxb : |(x:ℝ)| ≤ M) (hyb : |(y:ℝ)| ≤ M) :
    Within a m M (4*L) ⟨u,x,y⟩ := by
  refine ⟨?_,hb,unit_nonzero hc ha hu z x hx,unit_nonzero hc ha hu z⁻¹ y hy,hxb,hyb,
    unit_product_bound hc z x y hx hy⟩
  exact Nat.pos_of_ne_zero (by intro e; change u = 0 at e; rw [e,mul_zero] at hu; omega)

theorem representatives (z : (ZMod c)ˣ) (ha : 0 < a)
    (hL : 1 ≤ L) (hH : 1 ≤ H) (hP : 0 < P) (hp : P ≤ 16*H*L) (hA : 1 ≤ A)
    (b : Admissible a m L c p) (h : Phase p.1 p.2 a z H P A)
    (h' : Phase p.1 p.2 a z⁻¹ H P A) :
    ∃ r : Point, Good a m (min (128*A*m*L^2/P) (16*m*L^2)) (8*A*L/H) (4*L) r ∧
        Represents a m p z r := by
  let : NeZero c := ⟨b.ne⟩
  obtain ⟨θ,h₁,h₂,h₃⟩ := h
  obtain ⟨θ',h₁',h₂',h₃'⟩ := h'
  obtain ⟨x,x',hx,hx',bx,bx',dx,cx,cx'⟩ :=
    small_reps (a:=a) b.modulus z hL hH hP hp hA b.hi1 b.hi2 θ h₁ h₂ h₃
  obtain ⟨y,y',hy,hy',by₁,by₂,dy,cy,cy'⟩ :=
    small_reps (a:=a) b.modulus z⁻¹ hL hH hP hp hA b.hi1 b.hi2 θ' h₁' h₂' h₃'
  have hc : (c:ℝ) ≤ 16*m*L^2 := by
    rw [b.modulus, Nat.cast_mul, Nat.cast_mul]
    calc
      _ ≤ (m:ℝ)*(4*L)*(4*L) := by gcongr; exact b.hi1; exact b.hi2
      _ = _ := by ring
  have hc' : c = m*p.2*p.1 := by rw [b.modulus,mul_right_comm]
  refine ⟨(⟨p.1,x,y⟩,⟨p.2,x',y'⟩),
    ⟨get_within ha b.modulus b.lo1 b.hi1 z hx hy
       (le_min bx (cx.trans hc)) (le_min by₁ (cy.trans hc)),
     get_within ha hc' b.lo2 b.hi2 z hx' hy'
       (le_min bx' (cx'.trans hc)) (le_min by₂ (cy'.trans hc)),
     step_dvd hx hx',step_dvd hy hy',?_,?_⟩,⟨rfl,hx,hx'⟩⟩
  · exact dx.trans_eq (by ring)
  · exact dy.trans_eq (by ring)

end
end MaynardReduction.TripleSpectrum.Raised.Double

end PartDoublePhase

section PartDoubleTriples

namespace MaynardReduction.TripleSpectrum.Raised.Double
open Finset
noncomputable section

abbrev Triple := ℕ × ℕ × ℕ

def gSlice (V : Finset Triple) (g : ℕ) : Finset Triple := V.filter fun t => t.1 = g

def dSlice (V : Finset Triple) (ds : Triple → Finset ℕ) (g : ℕ) : Finset ℕ :=
  (gSlice V g).biUnion ds

def pSlice (V : Finset Triple) (ds : Triple → Finset ℕ) (g d : ℕ) : Finset (ℕ × ℕ) :=
  ((gSlice V g).filter (fun t => d ∈ ds t)).image Prod.snd

theorem mem_pSlice {V : Finset Triple} {ds : Triple → Finset ℕ} {g d : ℕ} {p : ℕ × ℕ} :
    p ∈ pSlice V ds g d ↔ (g,p) ∈ V ∧ d ∈ ds (g,p) := by
  constructor
  · intro h
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp h
    obtain ⟨h,hd⟩ := mem_filter.mp hxy
    obtain ⟨h,hx⟩ := mem_filter.mp h
    change x = g at hx
    subst x
    exact ⟨h,hd⟩
  · rintro ⟨h,hd⟩
    exact mem_image.mpr ⟨(g,p),mem_filter.mpr ⟨mem_filter.mpr ⟨h,rfl⟩,hd⟩,rfl⟩

theorem mem_dSlice {V : Finset Triple} {ds : Triple → Finset ℕ} {g d : ℕ} :
    d ∈ dSlice V ds g ↔ ∃ p : ℕ × ℕ, (g,p) ∈ V ∧ d ∈ ds (g,p) := by
  constructor
  · intro h
    obtain ⟨⟨x,y⟩,h,hd⟩ := mem_biUnion.mp h
    obtain ⟨h,hx⟩ := mem_filter.mp h
    change x = g at hx
    subst x
    exact ⟨y,h,hd⟩
  · rintro ⟨p,h,hd⟩
    exact mem_biUnion.mpr ⟨(g,p),mem_filter.mpr ⟨h,rfl⟩,hd⟩

theorem sum_by_triples (V : Finset Triple) (ds : Triple → Finset ℕ) (f : Triple → ℕ → ℝ) :
    (∑ t ∈ V, ∑ d ∈ ds t, f t d) =
      ∑ g ∈ V.image Prod.fst, ∑ d ∈ dSlice V ds g, ∑ p ∈ pSlice V ds g d, f (g,p) d := by
  rw [← sum_fiberwise_of_maps_to (g:=Prod.fst) (s:=V) (t:=V.image Prod.fst)
    (fun _ hi => mem_image_of_mem _ hi) (fun t => ∑ d ∈ ds t, f t d)]
  refine sum_congr rfl fun g _ => ?_
  have hs : ∀ t ∈ gSlice V g, ds t ⊆ dSlice V ds g :=
    fun t ht _ hd => mem_biUnion.mpr ⟨t,ht,hd⟩
  calc
    _ = ∑ t ∈ gSlice V g, ∑ d ∈ dSlice V ds g, if d ∈ ds t then f t d else 0 := by
      refine sum_congr rfl fun t ht => ?_
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (hs t ht)]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun d _ => ?_
      have hinj : Set.InjOn Prod.snd (↑((gSlice V g).filter (fun t => d ∈ ds t)) : Set Triple) := by
        intro x hx y hy h
        exact Prod.ext (((mem_filter.mp (mem_filter.mp hx).1).2).trans
          ((mem_filter.mp (mem_filter.mp hy).1).2).symm) h
      rw [← sum_filter, pSlice, sum_image hinj]
      refine sum_congr rfl fun t ht => ?_
      have he : t.1 = g := (mem_filter.mp (mem_filter.mp ht).1).2
      rw [← he]

def denom (t : Triple) (d : ℕ) : ℕ := t.1*d*t.2.1*t.2.2

structure TripleBox (G L : ℝ) (t : Triple) : Prop where
  g₁ : G ≤ t.1
  g₂ : (t.1:ℝ) ≤ 2*G
  u₁ : L ≤ 4*t.2.1
  u₂ : (t.2.1:ℝ) ≤ 4*L
  v₁ : L ≤ 4*t.2.2
  v₂ : (t.2.2:ℝ) ≤ 4*L

theorem TripleBox.den_lower {G L : ℝ} {t : Triple} (b : TripleBox G L t) (hL : 1 ≤ L)
    (d : ℕ) : (t.1:ℝ)*d*L^2 ≤ 16*denom t d := by
  unfold denom
  push_cast
  calc
    _ = (t.1:ℝ)*d*L*L := by ring
    _ ≤ (t.1:ℝ)*d*(4*t.2.1)*(4*t.2.2) := by gcongr; exact b.u₁; exact b.v₁
    _ = _ := by ring

theorem TripleBox.div_upper {G L w : ℝ} {t : Triple} {d : ℕ} (b : TripleBox G L t)
    (hG : 0 < G) (hL : 1 ≤ L) (hd : 0 < d) (hw : 0 ≤ w) :
    w/denom t d ≤ 16/((t.1:ℝ)*d*L^2)*w := by
  have hl := b.den_lower hL d
  have hg := hG.trans_le b.g₁
  have hm : 0 < (t.1:ℝ)*d*L^2 := by positivity
  have hc : 0 < (denom t d:ℝ) := by linarith
  rw [div_mul_eq_mul_div]
  apply (div_le_div_iff₀ hc hm).mpr
  exact (mul_le_mul_of_nonneg_left hl hw).trans_eq (by ring)

end
end MaynardReduction.TripleSpectrum.Raised.Double

end PartDoubleTriples

section PartDoubleGcd

open Finset

namespace MaynardReduction.TripleSpectrum.Raised.Double

private theorem gcd_fiber_mul {a d n : ℕ} {s : Finset ℕ}
    (hn : n ∈ s.filter (fun k => Nat.gcd a k = d)) : d*(n/d) = n := by
  have hd : d ∣ n := (Finset.mem_filter.mp hn).2 ▸ Nat.gcd_dvd_right a n
  exact Nat.mul_div_cancel' hd

private theorem gcd_fiber_image {a d : ℕ} {D : ℝ} (s : Finset ℕ)
    (hs : ∀ n ∈ s, 0 < n ∧ (n : ℝ) ≤ D) (hd : 0 < d) :
    let t := s.filter (fun n => Nat.gcd a n = d)
    Set.InjOn (fun n => n/d) t ∧
      t.image (fun n => n/d) ⊆ Icc 1 ⌊D/(d : ℝ)⌋₊ := by
  dsimp only
  constructor
  · intro n hn n' hn' he
    change n/d = n'/d at he
    rw [← gcd_fiber_mul hn, ← gcd_fiber_mul hn', he]
  · intro k hk
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
    have hns := hs n (Finset.mem_filter.mp hn).1
    have hm := gcd_fiber_mul hn
    have hp : 0 < n/d := Nat.pos_of_ne_zero fun h =>
      hns.1.ne' (by simpa only [h, mul_zero] using hm.symm)
    have hmR : (d : ℝ)*((n/d : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hm
    refine Finset.mem_Icc.mpr ⟨hp, Nat.le_floor ?_⟩
    apply (le_div_iff₀ (Nat.cast_pos.mpr hd)).2
    rw [mul_comm, hmR]
    exact hns.2

theorem gcd_sum_le {a : ℕ} (ha : 0 < a) {D : ℝ} (hD : 0 ≤ D) (s : Finset ℕ)
    (hs : ∀ n ∈ s, 0 < n ∧ (n : ℝ) ≤ D) :
    (∑ n ∈ s, (Nat.gcd a n : ℝ)) ≤ D*(a.divisors.card : ℝ) := by
  have hmap (n : ℕ) (_ : n ∈ s) : Nat.gcd a n ∈ a.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, ha.ne'⟩
  calc
    _ = ∑ d ∈ a.divisors, ∑ n ∈ s.filter (fun n => Nat.gcd a n = d), (Nat.gcd a n : ℝ) :=
      (Finset.sum_fiberwise_of_maps_to hmap _).symm
    _ ≤ ∑ _d ∈ a.divisors, D := by
      apply Finset.sum_le_sum
      intro d hd
      let t := s.filter (fun n => Nat.gcd a n = d)
      have hdpos := Nat.pos_of_mem_divisors hd
      obtain ⟨hinj, hsub⟩ := gcd_fiber_image s hs hdpos (a := a)
      have ht : t.card ≤ ⌊D/(d : ℝ)⌋₊ := by
        rw [← Finset.card_image_of_injOn hinj]
        simpa [Nat.card_Icc] using Finset.card_le_card hsub
      have htr : (t.card : ℝ) ≤ D/(d : ℝ) :=
        (Nat.cast_le.mpr ht).trans (Nat.floor_le (by positivity))
      change (∑ n ∈ t, (Nat.gcd a n : ℝ)) ≤ D
      calc
        _ = ∑ _n ∈ t, (d : ℝ) :=
          Finset.sum_congr rfl fun _ hn => congrArg Nat.cast (Finset.mem_filter.mp hn).2
        _ = (t.card : ℝ)*d := by simp
        _ ≤ _ := (le_div_iff₀ (Nat.cast_pos.mpr hdpos)).1 htr
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem gcd_harmonic_le {a : ℕ} (ha : 0 < a) {D : ℝ} (hD : 1 ≤ D) (s : Finset ℕ)
    (hs : ∀ n ∈ s, 0 < n ∧ (n : ℝ) ≤ D) :
    (∑ n ∈ s, (Nat.gcd a n : ℝ)/(n : ℝ)) ≤ (1+Real.log D)*(a.divisors.card : ℝ) := by
  have hmap (n : ℕ) (_ : n ∈ s) : Nat.gcd a n ∈ a.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, ha.ne'⟩
  calc
    _ = ∑ d ∈ a.divisors, ∑ n ∈ s.filter (fun n => Nat.gcd a n = d),
        (Nat.gcd a n : ℝ)/(n : ℝ) := (Finset.sum_fiberwise_of_maps_to hmap _).symm
    _ ≤ ∑ _d ∈ a.divisors, (1+Real.log D) := by
      apply Finset.sum_le_sum
      intro d hd
      let t := s.filter (fun n => Nat.gcd a n = d)
      have hdpos := Nat.pos_of_mem_divisors hd
      have hd₁ : 1 ≤ (d : ℝ) := by exact_mod_cast hdpos
      obtain ⟨hinj, hsub⟩ := gcd_fiber_image s hs hdpos (a := a)
      have hsub' : t.image (fun n => n/d) ⊆ Icc 1 ⌊D⌋₊ := by
        intro k hk
        obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp (hsub hk)
        exact Finset.mem_Icc.mpr ⟨hl, hu.trans (Nat.floor_mono (div_le_self (by positivity) hd₁))⟩
      change (∑ n ∈ t, (Nat.gcd a n : ℝ)/(n : ℝ)) ≤ _
      calc
        _ = ∑ k ∈ t.image (fun n => n/d), (k : ℝ)⁻¹ := by
          rw [Finset.sum_image hinj]
          apply Finset.sum_congr rfl
          intro n hn
          have hd' : (Nat.gcd a n : ℝ) = d := by exact_mod_cast (Finset.mem_filter.mp hn).2
          have hm : (d : ℝ)*((n/d : ℕ) : ℝ) = n := by exact_mod_cast gcd_fiber_mul hn
          rw [hd', ← hm, div_mul_eq_div_div, div_self (Nat.cast_ne_zero.mpr hdpos.ne'), one_div]
        _ ≤ ∑ k ∈ Icc 1 ⌊D⌋₊, (k : ℝ)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub' (fun _ _ _ => by positivity)
        _ = (harmonic ⌊D⌋₊ : ℝ) := by
          simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
        _ ≤ _ := harmonic_floor_le_one_add_log D hD
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem gcd_product_le (a g d u v : ℕ) :
    (Nat.gcd a (g*d*u*v) : ℝ) ≤
      (Nat.gcd a g : ℝ)*Nat.gcd a d*Nat.gcd a u*Nat.gcd a v := by
  have h (b c : ℕ) : Nat.gcd a (b*c) ≤ Nat.gcd a b * Nat.gcd a c := by
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · have hp (k : ℕ) := Nat.gcd_pos_of_pos_left k (Nat.pos_of_ne_zero ha)
      exact Nat.le_of_dvd (Nat.mul_pos (hp b) (hp c)) (Nat.gcd_mul_right_dvd_mul_gcd a b c)
  exact_mod_cast (calc
    Nat.gcd a (g*d*u*v) ≤ Nat.gcd a (g*d*u) * Nat.gcd a v := h _ _
    _ ≤ Nat.gcd a (g*d) * Nat.gcd a u * Nat.gcd a v := Nat.mul_le_mul_right _ (h _ _)
    _ ≤ Nat.gcd a g * Nat.gcd a d * Nat.gcd a u * Nat.gcd a v :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (h _ _)))

end MaynardReduction.TripleSpectrum.Raised.Double

end PartDoubleGcd

section PartDoubleBox

namespace MaynardReduction.TripleSpectrum.Raised.Double
open Finset
noncomputable section

variable {G L D B : ℝ} {a : ℕ}

theorem gcd_pairs {U : Finset (ℕ × ℕ)} (ha : 0 < a) (hL : 1 ≤ L)
    (hb : ∀ p ∈ U, L ≤ 4*p.1 ∧ (p.1:ℝ) ≤ 4*L ∧ L ≤ 4*p.2 ∧ (p.2:ℝ) ≤ 4*L) :
    (∑ p ∈ U, (Nat.gcd a p.1:ℝ)*Nat.gcd a p.2) ≤ (4*L*a.divisors.card)^2 := by
  let I := Icc 1 ⌊4*L⌋₊
  have hs {n : ℕ} (l : L ≤ 4*n) (u : (n:ℝ) ≤ 4*L) : n ∈ I := by
    refine mem_Icc.mpr ⟨Nat.pos_of_ne_zero ?_, Nat.le_floor u⟩
    intro hn
    simp only [hn, Nat.cast_zero, mul_zero] at l
    linarith
  have hu : U ⊆ I ×ˢ I := by
    intro p hp
    obtain ⟨l,u,l',u'⟩ := hb p hp
    exact mem_product.mpr ⟨hs l u,hs l' u'⟩
  have hI := gcd_sum_le ha (by positivity : 0 ≤ 4*L) I (fun _ hi =>
    ⟨(mem_Icc.mp hi).1, (Nat.cast_le.mpr (mem_Icc.mp hi).2).trans (Nat.floor_le (by positivity))⟩)
  apply le_trans (sum_le_sum_of_subset_of_nonneg hu (by intros; positivity))
  rw [sum_product]
  simp_rw [← mul_sum,← sum_mul]
  rw [← sq]
  exact pow_le_pow_left₀ (sum_nonneg (by intros; positivity)) hI _

theorem sum_gcd_slices {V : Finset Triple} {ds : Triple → Finset ℕ} (f : Triple → ℕ → ℝ)
    (ha : 0 < a) (hG : 0 < G) (hD : 1 ≤ D) (hB : 0 ≤ B)
    (hb : ∀ t ∈ V, TripleBox G L t)
    (hds : ∀ t ∈ V, ∀ d ∈ ds t, 0 < d ∧ (d:ℝ) ≤ D)
    (hs : ∀ g ∈ V.image Prod.fst, ∀ d ∈ dSlice V ds g,
      (∑ p ∈ pSlice V ds g d, f (g,p) d) ≤ B*Nat.gcd a g*((Nat.gcd a d:ℝ)/d)) :
    (∑ t ∈ V, ∑ d ∈ ds t, f t d) ≤ B*(2*G)*(1+Real.log D)*(a.divisors.card:ℝ)^2 := by
  have hg (g : ℕ) (h : g ∈ V.image Prod.fst) : 0 < g ∧ (g:ℝ) ≤ 2*G := by
    obtain ⟨t,ht,rfl⟩ := mem_image.mp h
    exact ⟨Nat.cast_pos.mp (hG.trans_le (hb _ ht).g₁),(hb _ ht).g₂⟩
  have hj (g : ℕ) (h : g ∈ V.image Prod.fst) :
      (∑ d ∈ dSlice V ds g, ∑ p ∈ pSlice V ds g d, f (g,p) d) ≤
        (B*((1+Real.log D)*a.divisors.card))*Nat.gcd a g := by
    apply le_trans (sum_le_sum (hs g h))
    rw [← mul_sum, mul_right_comm B _ (Nat.gcd a g : ℝ)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply gcd_harmonic_le ha hD
    intro d hd
    obtain ⟨p,hp,hdp⟩ := mem_dSlice.mp hd
    exact hds _ hp d hdp
  rw [sum_by_triples]
  apply le_trans (sum_le_sum hj)
  rw [← mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left (gcd_sum_le ha (by positivity) _ hg)
    (by have := Real.log_nonneg hD; positivity))
  exact le_of_eq (by ring)

theorem sum_slices {V : Finset Triple} {ds : Triple → Finset ℕ} (f : Triple → ℕ → ℝ)
    (hG : 0 < G) (hD : 1 ≤ D) (hB : 0 ≤ B)
    (hb : ∀ t ∈ V, TripleBox G L t)
    (hds : ∀ t ∈ V, ∀ d ∈ ds t, 0 < d ∧ (d:ℝ) ≤ D)
    (hs : ∀ g ∈ V.image Prod.fst, ∀ d ∈ dSlice V ds g,
      (∑ p ∈ pSlice V ds g d, f (g,p) d) ≤ B/d) :
    (∑ t ∈ V, ∑ d ∈ ds t, f t d) ≤ B*(2*G)*(1+Real.log D) := by
  have he := sum_gcd_slices f (Nat.one_pos) hG hD hB hb hds
    (fun g hg d hd => by simpa [div_eq_mul_inv] using hs g hg d hd)
  simpa using he

end
end MaynardReduction.TripleSpectrum.Raised.Double

end PartDoubleBox

namespace MaynardReduction.TripleSpectrum.Raised.Double
open Finset
noncomputable section

variable {G L H P D A K T : ℝ} {a : ℕ} {V : Finset Triple} {ds : Triple → Finset ℕ}

def doubleSliceBudget (a m : ℕ) (L H P A K T : ℝ) : ℝ :=
  6400000000*T^4*K*A^4*(P*H/L)^2 *
      ((m:ℝ)*(L^2/P)^2*(L/H)^2 + a*L*(L/H)^2 + a*L^2)

end
end MaynardReduction.TripleSpectrum.Raised.Double

section PartDoubleLayer

open Finset

namespace MaynardReduction.TripleSpectrum.Raised.Double

private theorem sum_inv_fourth_le (N : ℕ) :
    (∑ n ∈ Icc 1 N, 1 / (n : ℝ)^4) ≤ 2 - 1 / (N : ℝ) := by
  induction N with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos n)]
    rcases eq_or_ne n 0 with rfl | hn
    · norm_num
    · have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hn₁ : 1 ≤ (n : ℝ) + 1 := by linarith
      have hprod : (n : ℝ) * ((n : ℝ) + 1) ≤ ((n : ℝ) + 1)^4 := by
        calc
          _ ≤ ((n : ℝ) + 1)^2 := by
            rw [pow_two]
            exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ ≤ _ := pow_le_pow_right₀ hn₁ (by decide)
      have hdiff : (1 : ℝ) / (n : ℝ) - 1 / ((n : ℝ) + 1) =
          1 / ((n : ℝ) * ((n : ℝ) + 1)) := by
        field_simp
        ring
      have hterm : 1 / ((n : ℝ) + 1)^4 ≤ 1 / (n : ℝ) - 1 / ((n : ℝ) + 1) := by
        rw [hdiff]
        exact div_le_div_of_nonneg_left zero_le_one (by positivity) hprod
      simp only [Nat.cast_succ]
      linarith only [ih, hterm]

theorem bounded_layers {ι : Type*} (s : Finset ι) (w R : ι → ℝ) {A B : ℝ}
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hr : ∀ i ∈ s, 1 ≤ R i)
    (hw : ∀ i ∈ s, w i * (R i)^8 ≤ A)
    (hc : ∀ (t : Finset ι), t ⊆ s → ∀ T : ℝ, 1 ≤ T →
      (∀ i ∈ t, R i ≤ T) → (t.card : ℝ) ≤ B*T^4) :
    (∑ i ∈ s, w i) ≤ 32*A*B := by
  classical
  let tier (i : ι) := ⌊R i⌋₊
  let J := s.image tier
  let layer (n : ℕ) := s.filter fun i => tier i = n
  have hJ (n : ℕ) (hn : n ∈ J) : 1 ≤ n := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
    exact Nat.le_floor (by simpa only [Nat.cast_one] using hr i hi)
  have hsum : (∑ n ∈ J, 1 / (n : ℝ)^4) ≤ 2 := by
    have hsub : J ⊆ Icc 1 (J.sup id) := fun n hn =>
      Finset.mem_Icc.mpr ⟨hJ n hn, Finset.le_sup (f := id) hn⟩
    calc
      _ ≤ ∑ n ∈ Icc 1 (J.sup id), 1 / (n : ℝ)^4 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ 2 - 1 / ((J.sup id : ℕ) : ℝ) := sum_inv_fourth_le _
      _ ≤ _ := sub_le_self _ (by positivity)
  have hLayer (n : ℕ) (hn : n ∈ J) :
      (∑ i ∈ layer n, w i) ≤ 16*A*B/(n : ℝ)^4 := by
    have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hJ n hn
    have hnp : 0 < (n : ℝ) := by positivity
    have hl (i : ι) (hi : i ∈ layer n) : (n : ℝ) ≤ R i ∧ R i ≤ (n : ℝ) + 1 := by
      have h := Finset.mem_filter.mp hi
      exact ⟨(Nat.floor_eq_iff (by positivity [hr i h.1])).mp h.2 |>.1,
        ((Nat.floor_eq_iff (by positivity [hr i h.1])).mp h.2).2.le⟩
    have hw' (i : ι) (hi : i ∈ layer n) : w i ≤ A/(n : ℝ)^8 := by
      have hir : 0 < R i := hnp.trans_le (hl i hi).1
      calc
        _ ≤ A/(R i)^8 := (le_div_iff₀ (by positivity)).2 (hw i (Finset.mem_filter.mp hi).1)
        _ ≤ _ := div_le_div_of_nonneg_left ha (by positivity)
          (pow_le_pow_left₀ (Nat.cast_nonneg _) (hl i hi).1 _)
    have hcard : ((layer n).card : ℝ) ≤ 16*B*(n : ℝ)^4 := by
      calc
        _ ≤ B*((n : ℝ) + 1)^4 := hc (layer n) (Finset.filter_subset _ _) _ (by linarith)
          (fun i hi => (hl i hi).2)
        _ ≤ B*(2*(n : ℝ))^4 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) hb
        _ = _ := by ring
    calc
      _ ≤ ∑ _i ∈ layer n, A/(n : ℝ)^8 := Finset.sum_le_sum hw'
      _ = ((layer n).card : ℝ) * (A/(n : ℝ)^8) := by simp
      _ ≤ (16*B*(n : ℝ)^4) * (A/(n : ℝ)^8) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by field_simp
  calc
    _ = ∑ n ∈ J, ∑ i ∈ layer n, w i :=
      (Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem tier hi) w).symm
    _ ≤ ∑ n ∈ J, 16*A*B/(n : ℝ)^4 := Finset.sum_le_sum hLayer
    _ = (16*A*B) * ∑ n ∈ J, 1/(n : ℝ)^4 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ (16*A*B)*2 := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

end MaynardReduction.TripleSpectrum.Raised.Double

end PartDoubleLayer

section PartDoubleFactors

namespace MaynardReduction.TripleSpectrum.Raised.Double
open Finset
noncomputable section

variable {a m : ℕ} {M E L T : ℝ} {s : Finset Point}

theorem factor_choices (b : Range a m M E L T)
    (u : Point → Atom) (h : ∀ p ∈ s, Within a m M L (u p)) (D : ℤ)
    (hp : ∀ p ∈ s, (u p).diff a = D) :
    ((s.image (fun p => (u p).u)).card : ℝ) ≤ if D = 0 then L else T := by
  split_ifs with hd
  · exact card_positive _ (by linarith [b.hL]) (fun p h' => ⟨(h p h').upos,(h p h').ub⟩)
  · by_cases hs : s.Nonempty
    · obtain ⟨p,hp'⟩ := hs
      have hb := (h p hp').diff_size b
      rw [hp p hp'] at hb
      refine (card_factors _ hd ?_).trans (b.tau _ ?_)
      · intro x hx
        rw [← hp x hx]
        exact (h x hx).factor_dvd
      · rw [natAbs_cast]
        exact hb
    · rw [not_nonempty_iff_eq_empty.mp hs, image_empty, card_empty, Nat.cast_zero]
      linarith [b.hT]

theorem coordinate_choices (b : Range a m M E L T)
    (u : Point → Atom) (h : ∀ p ∈ s, Within a m M L (u p)) (D : ℤ)
    (hp : ∀ p ∈ s, (u p).diff a = D) :
    ((s.image (fun p => (u p).x)).card : ℝ) ≤ 2*T := by
  by_cases hs : s.Nonempty
  · obtain ⟨p,hp'⟩ := hs
    let n := (u p).x * (u p).y
    have hn : n ≠ 0 := mul_ne_zero (h p hp').xn (h p hp').yn
    have hτ : (n.natAbs.divisors.card:ℝ) ≤ T := by
      apply b.tau
      rw [natAbs_cast]
      exact ((h p hp').prod_size b).trans (by linarith [sq_nonneg M])
    refine (card_signed_divisors _ hn ?_).trans
      (mul_le_mul_of_nonneg_left hτ (by norm_num))
    intro q hq
    have h' := (hp q hq).trans (hp p hp').symm
    unfold Atom.diff at h'
    exact ⟨(u q).y, (sub_left_inj.mp h').symm⟩
  · rw [not_nonempty_iff_eq_empty.mp hs, image_empty, card_empty, Nat.cast_zero]
    linarith [b.hT]

theorem factors_fixed (b : Range a m M E L T) (h : ∀ p ∈ s, Good a m M E L p)
    {A : ℝ} (hA : 0 ≤ A) (hw : ∀ p ∈ s, weight a m p ≤ A)
    (x y z w : ℤ) (hf : ∀ p ∈ s, p.1.x=x ∧ p.1.y=y ∧ p.2.x=z ∧ p.2.y=w) :
    (∑ p ∈ s, weight a m p) ≤
      (if x*y = (a:ℤ)^2 then L else T) * (if z*w = (a:ℤ)^2 then L else T) * A := by
  let left := fun p : Point => p.1.u
  let right := fun p : Point => p.2.u
  have h1 := factor_choices b Prod.fst (fun p hp => (h p hp).left) (x*y-(a:ℤ)^2)
    (fun p hp => by simp only [Atom.diff,(hf p hp).1,(hf p hp).2.1])
  have h2 := factor_choices b Prod.snd (fun p hp => (h p hp).right) (z*w-(a:ℤ)^2)
    (fun p hp => by simp only [Atom.diff,(hf p hp).2.2.1,(hf p hp).2.2.2])
  simp only [sub_eq_zero] at h1 h2
  have hcard : s.card ≤ (s.image left).card * (s.image right).card := by
    rw [← card_product]
    refine card_le_card_of_injOn (fun p : Point => (left p,right p))
      (fun p hp => mem_product.mpr ⟨mem_image_of_mem _ hp,mem_image_of_mem _ hp⟩) ?_
    intro p hp q hq he
    have hfp := hf p hp
    have hfq := hf q hq
    rcases p with ⟨⟨_,_,_⟩,⟨_,_,_⟩⟩
    rcases q with ⟨⟨_,_,_⟩,⟨_,_,_⟩⟩
    simp only [left,right,Prod.mk.injEq,Atom.mk.injEq] at he hfp hfq ⊢
    grind
  apply (sum_le_card_nsmul _ _ _ hw).trans
  rw [nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ hA
  refine (show (s.card:ℝ) ≤ ((s.image left).card:ℝ) * (s.image right).card by exact_mod_cast hcard).trans ?_
  exact mul_le_mul h1 h2 (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans h1)

theorem fixed_product_split (b : Range a m M E L T) (u : Point → Atom)
    (h : ∀ p ∈ s, Within a m M L (u p)) (D : ℤ)
    (hp : ∀ p ∈ s, (u p).diff a = D) {C : ℝ} (hc : 0 ≤ C)
    (w : Point → ℝ)
    (terminal : ∀ t ⊆ s, ∀ x y : ℤ, (∀ p ∈ t, (u p).x = x ∧ (u p).y = y) →
       x*y-(a:ℤ)^2 = D → (∑ p ∈ t, w p) ≤ C) :
    (∑ p ∈ s, w p) ≤ 2*T*C := by
  apply by_image (fun p => (u p).x) _ (coordinate_choices b u h D hp) hc
  intro t ht x hx
  by_cases he : t.Nonempty
  · obtain ⟨q,hq⟩ := he
    have hxn : x ≠ 0 := by rw [← hx _ hq]; exact (h q (ht hq)).xn
    have hprod (p) (hp' : p ∈ t) : x*(u p).y - (a:ℤ)^2 = D := by
      rw [← hx _ hp']
      exact hp _ (ht hp')
    refine terminal t ht x (u q).y (fun p hp' => ⟨hx p hp',?_⟩) (hprod _ hq)
    exact mul_left_cancel₀ hxn (sub_left_inj.mp ((hprod p hp').trans (hprod q hq).symm))
  · simpa only [not_nonempty_iff_eq_empty.mp he,sum_empty] using hc

theorem offset_split (b : Range a m M E L T) (h : ∀ p ∈ s, Good a m M E L p)
    (x y : ℤ) (hp : ∀ p ∈ s, p.1.x = x ∧ p.1.y = y)
    {C : ℝ} (hc : 0 ≤ C)
    (terminal : ∀ t ⊆ s, ∀ z w : ℤ, (∀ p ∈ t, p.2.x = z ∧ p.2.y = w) →
        (∑ p ∈ t, weight a m p) ≤ C) :
    (∑ p ∈ s, weight a m p) ≤ 3*E*(3*E*C) := by
  have hE := b.hE
  apply by_image (fun p : Point => p.2.x - p.1.x) _ (card_steps _ b.hm hE
    (fun p hp' => (h p hp').stepX) (fun p hp' => (h p hp').dx)) (by positivity)
  intro t ht i hi
  apply by_image (fun p : Point => p.2.y - p.1.y) _ (card_steps _ b.hm hE
    (fun p hp' => (h p (ht hp')).stepY) (fun p hp' => (h p (ht hp')).dy)) hc
  intro v hv j hj
  apply terminal v (Subset.trans hv ht) (i+x) (j+y)
  intro p hp'
  have h₁ : p.2.x - p.1.x = i := hi p (hv hp')
  have h₂ : p.2.y - p.1.y = j := hj p hp'
  rw [(hp p (ht (hv hp'))).1] at h₁
  rw [(hp p (ht (hv hp'))).2] at h₂
  exact ⟨sub_eq_iff_eq_add.mp h₁,sub_eq_iff_eq_add.mp h₂⟩

end
end MaynardReduction.TripleSpectrum.Raised.Double

end PartDoubleFactors

section PartDoubleRegular

namespace MaynardReduction.TripleSpectrum.Raised.Double
open Finset
noncomputable section

variable {a m : ℕ} {M E L T : ℝ} {s : Finset Point}

private theorem both_fixed_bound (b : Range a m M E L T)
    (h : ∀ p ∈ s, Good a m M E L p)
    {A : ℝ} (hA : 0 ≤ A) (hw : ∀ p ∈ s, weight a m p ≤ A)
    (hr : ∀ p ∈ s, p.2.diff a ≠ 0) (x y : ℤ) (hp : ∀ p ∈ s, p.1.x=x ∧ p.1.y=y) :
    (∑ p ∈ s, weight a m p) ≤ 3*E*(3*E*((if x*y=(a:ℤ)^2 then L else T)*T*A)) := by
  have ht := b.hT
  have hl := b.hL
  have hb : 0 ≤ if x*y=(a:ℤ)^2 then L else T := by split <;> linarith
  apply offset_split b h x y hp (by positivity)
  intro t ht z w hz
  by_cases hh : t.Nonempty
  · obtain ⟨p,hp'⟩ := hh
    have hne : z*w ≠ (a:ℤ)^2 := by
      intro he
      apply hr p (ht hp')
      simp only [Atom.diff,(hz p hp').1,(hz p hp').2,he,sub_self]
    simpa only [hne,↓reduceIte] using factors_fixed b (fun q hq => h q (ht hq)) hA
      (fun q hq => hw q (ht hq)) x y z w
      (fun q hq => ⟨(hp q (ht hq)).1,(hp q (ht hq)).2,hz q hq⟩)
  · rw [not_nonempty_iff_eq_empty.mp hh,sum_empty]
    positivity

private theorem left_fixed_bound (b : Range a m M E L T)
    (h : ∀ p ∈ s, Good a m M E L p)
    {A : ℝ} (hA : 0 ≤ A) (hw : ∀ p ∈ s, weight a m p ≤ A)
    (hr : ∀ p ∈ s, p.2.diff a ≠ 0) (D : ℤ) (hp : ∀ p ∈ s, p.1.diff a=D) :
    (∑ p ∈ s, weight a m p) ≤ 2*T*(3*E*(3*E*((if D=0 then L else T)*T*A))) := by
  have ht := b.hT
  have hl := b.hL
  have he := b.hE
  have hb : 0 ≤ if D=0 then L else T := by split <;> linarith
  apply fixed_product_split b Prod.fst (fun p h' => (h p h').left) D hp (by positivity)
  intro t ht x y hxy heq
  simpa only [← heq,sub_eq_zero] using both_fixed_bound b
    (fun p hp' => h p (ht hp')) hA (fun p hp' => hw p (ht hp'))
    (fun p hp' => hr p (ht hp')) x y hxy

theorem regular_weight (b : Range a m M E L T)
    (h : ∀ p ∈ s, Good a m M E L p)
    (hl : ∀ p ∈ s, p.1.diff a ≠ 0)
    (hr : ∀ p ∈ s, p.2.diff a ≠ 0)
    (ho : ∀ p ∈ s, Nat.gcd a p.2.u ≤ Nat.gcd a p.1.u) :
    (∑ p ∈ s, weight a m p) ≤ 72 * T^4 * (M^2/m) * E^2 := by
  let f := fun p : Point => p.1.cost a m
  have hcost (p : Point) : f p ∈ (a^2).divisors :=
    Nat.mem_divisors.mpr ⟨by rw [sq]; exact Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _), pow_ne_zero 2 b.ha.ne'⟩
  have hc : ((s.image f).card : ℝ) ≤ T :=
    le_trans (by exact_mod_cast card_le_card (show s.image f ⊆ (a^2).divisors by
      intro i hi
      obtain ⟨p,_,rfl⟩ := mem_image.mp hi
      exact hcost p)) b.tau_square
  have ht := b.hT
  have he := b.hE
  have hm := b.hm
  calc
    _ ≤ T * (72 * T^3 * (M^2/m) * E^2) := by
      apply by_image f _ hc (by positivity)
      intro t hts k hk
      by_cases hne : t.Nonempty
      · obtain ⟨q,hq⟩ := hne
        have hkpos : 0 < k := by
          rw [← hk q hq]
          exact Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (hcost q)).1 (pow_pos b.ha _)
        have hw (p : Point) (hp : p ∈ t) : weight a m p ≤ k := by
          rw [← hk p hp]
          unfold weight
          exact_mod_cast gcd_fiber_budget rfl (ho p (hts hp))
        have hdiff (p : Point) (hp : p ∈ t) : ((m*k:ℕ):ℤ) ∣ p.1.diff a := by
          rw [← hk p hp]
          exact (h p (hts hp)).left.cost_dvd
        have hcard := card_quotient (s:=t) (fun p : Point => p.1.diff a)
          (Nat.mul_pos hm hkpos) (B:=2*M^2) (by positivity) hdiff
          (fun p hp => hl p (hts hp)) (fun p hp => (h p (hts hp)).left.diff_size b)
        apply le_trans (b:=2*(2*M^2/((m*k:ℕ):ℝ)) * (2*T*(3*E*(3*E*(T*T*(k:ℝ))))))
        · apply by_image _ _ hcard (by positivity)
          intro v hv D hD
          by_cases hn : v.Nonempty
          · obtain ⟨p,hp⟩ := hn
            have hDne : D ≠ 0 := (hD p hp) ▸ hl p (hts (hv hp))
            simpa only [hDne,↓reduceIte] using left_fixed_bound b
              (fun q hq => h q (hts (hv hq))) (Nat.cast_nonneg k) (fun q hq => hw q (hv hq))
              (fun q hq => hr q (hts (hv hq))) D hD
          · rw [not_nonempty_iff_eq_empty.mp hn,sum_empty]
            positivity
        · rw [Nat.cast_mul]
          apply le_of_eq
          field_simp
          ring
      · rw [not_nonempty_iff_eq_empty.mp hne,sum_empty]
        positivity
    _ = _ := by ring

theorem one_degenerate (b : Range a m M E L T)
    (h : ∀ p ∈ s, Good a m M E L p)
    (hl : ∀ p ∈ s, p.1.diff a = 0)
    (hr : ∀ p ∈ s, p.2.diff a ≠ 0) :
    (∑ p ∈ s, weight a m p) ≤ 18 * T^2 * L * E^2 * a := by
  refine (left_fixed_bound b h (Nat.cast_nonneg a) (fun p _ => weight_le b.ha p)
    hr 0 hl).trans_eq ?_
  simp only [↓reduceIte]
  ring

theorem both_degenerate (b : Range a m M E L T)
    (h : ∀ p ∈ s, Good a m M E L p)
    (hl : ∀ p ∈ s, p.1.diff a = 0)
    (hr : ∀ p ∈ s, p.2.diff a = 0) :
    (∑ p ∈ s, weight a m p) ≤ 4 * T^2 * L^2 * a := by
  have ht := b.hT
  have hL := b.hL
  apply le_trans (b:=2*T*(2*T*(L*L*(a:ℝ))))
  · apply fixed_product_split b Prod.fst (fun p hp => (h p hp).left) 0 hl (by positivity)
    intro t hts x y hxy heq
    apply fixed_product_split b Prod.snd (fun p hp => (h p (hts hp)).right) 0
      (fun p hp => hr p (hts hp)) (by positivity)
    intro v hv z w hzw hweq
    rw [sub_eq_zero] at heq hweq
    simpa only [heq,hweq,↓reduceIte] using
      factors_fixed b (fun p hp => h p (hts (hv hp))) (Nat.cast_nonneg a)
        (fun p _ => weight_le b.ha p) x y z w
        (fun p hp => ⟨(hxy p (hv hp)).1,(hxy p (hv hp)).2,hzw p hp⟩)
  · apply le_of_eq
    ring

end
end MaynardReduction.TripleSpectrum.Raised.Double

end PartDoubleRegular

section PartDoubleCount

namespace MaynardReduction.TripleSpectrum.Raised.Double
open Finset
noncomputable section

variable {a m : ℕ} {M E L T : ℝ} {s : Finset Point}

private theorem sum_swap (a m : ℕ) (s : Finset Point) :
    (∑ p ∈ s.image Prod.swap, weight a m p) = ∑ p ∈ s, weight a m p := by
  rw [sum_image (fun _ _ _ _ e => by simpa using congrArg Prod.swap e)]
  simp only [weight_swap]

private theorem swapped {S : Finset Point} (hp : ∀ p ∈ s, Good a m M E L p)
    (hs : S ⊆ s) : ∀ p ∈ S.image Prod.swap, Good a m M E L p := by
  intro p h
  obtain ⟨q,hq,rfl⟩ := mem_image.mp h
  exact (hp _ (hs hq)).swap

private theorem count_regular (b : Range a m M E L T)
    (h : ∀ p ∈ s, Good a m M E L p)
    (hl : ∀ p ∈ s, p.1.diff a ≠ 0)
    (hr : ∀ p ∈ s, p.2.diff a ≠ 0) :
    (∑ p ∈ s, weight a m p) ≤ 144 * T^4 * (M^2/m) * E^2 := by
  let P := fun p : Point => Nat.gcd a p.2.u ≤ Nat.gcd a p.1.u
  rw [← sum_filter_add_sum_filter_not s P]
  have h1 := regular_weight b (s:=s.filter P)
    (fun p hp => h p (mem_filter.mp hp).1)
    (fun p hp => hl p (mem_filter.mp hp).1)
    (fun p hp => hr p (mem_filter.mp hp).1)
    (fun _ hp => (mem_filter.mp hp).2)
  let T' := s.filter (fun p => ¬ P p)
  have h2 : (∑ p ∈ T', weight a m p) ≤ 72*T^4*(M^2/m)*E^2 := by
    rw [← sum_swap]
    apply regular_weight b (swapped h (show T' ⊆ s from filter_subset _ _))
    · intro p hp
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      exact hr _ (mem_filter.mp hq).1
    · intro p hp
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      exact hl _ (mem_filter.mp hq).1
    · intro p hp
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      exact (lt_of_not_ge (mem_filter.mp hq).2).le
  exact (add_le_add h1 h2).trans_eq (by ring)

theorem count_weight (b : Range a m M E L T)
    (h : ∀ p ∈ s, Good a m M E L p) :
    (∑ p ∈ s, weight a m p) ≤ 144*T^4*(M^2/m)*E^2 + 36*T^2*L*E^2*a + 4*T^2*L^2*a := by
  let P := fun p : Point => p.1.diff a = 0
  let Q := fun p : Point => p.2.diff a = 0
  rw [← sum_filter_add_sum_filter_not s P, ← sum_filter_add_sum_filter_not (s.filter P) Q,
    ← sum_filter_add_sum_filter_not (s.filter (fun p => ¬ P p)) Q]
  have h00 := both_degenerate b (s := (s.filter P).filter Q)
    (fun p hp => h p (mem_filter.mp (mem_filter.mp hp).1).1)
    (fun _ hp => (mem_filter.mp (mem_filter.mp hp).1).2)
    (fun _ hp => (mem_filter.mp hp).2)
  have h01 := one_degenerate b (s := (s.filter P).filter (fun p => ¬ Q p))
    (fun p hp => h p (mem_filter.mp (mem_filter.mp hp).1).1)
    (fun _ hp => (mem_filter.mp (mem_filter.mp hp).1).2)
    (fun _ hp => (mem_filter.mp hp).2)
  let T' := (s.filter (fun p => ¬ P p)).filter Q
  have h10 : (∑ p ∈ T', weight a m p) ≤ 18*T^2*L*E^2*a := by
    rw [← sum_swap]
    have hs : T' ⊆ s := Subset.trans (filter_subset _ _) (filter_subset _ _)
    apply one_degenerate b (swapped h hs)
    · intro p hp
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      exact (mem_filter.mp hq).2
    · intro p hp
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      exact (mem_filter.mp (mem_filter.mp hq).1).2
  have h11 := count_regular b
    (s := (s.filter (fun p => ¬ P p)).filter (fun p => ¬ Q p))
    (fun p hp => h p (mem_filter.mp (mem_filter.mp hp).1).1)
    (fun _ hp => (mem_filter.mp (mem_filter.mp hp).1).2)
    (fun _ hp => (mem_filter.mp hp).2)
  exact (add_le_add (add_le_add h00 h01) (add_le_add h10 h11)).trans_eq (by ring)

theorem count_fibres {ι : Type*} (I : Finset ι) (f : ι → Point)
    (b : Range a m M E L T)
    (h : ∀ i ∈ I, Good a m M E L (f i))
    (hf : ∀ p ∈ I.image f,
        ((I.filter (fun i => f i = p)).card:ℝ) ≤ weight a m p) :
    (I.card:ℝ) ≤ 144*T^4*(M^2/m)*E^2 + 36*T^2*L*E^2*a + 4*T^2*L^2*a := by
  have hsub : ∀ p ∈ I.image f, Good a m M E L p := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact h i hi
  apply le_trans _ (count_weight b hsub)
  have he := sum_fiberwise_of_maps_to (g:=f) (s:=I) (t:=I.image f)
    (fun i hi => mem_image_of_mem _ hi) (fun _ => (1:ℝ))
  simp only [sum_const, nsmul_eq_mul,mul_one] at he
  exact he.ge.trans (sum_le_sum hf)

end
end MaynardReduction.TripleSpectrum.Raised.Double

end PartDoubleCount

section PartDoubleFibre

namespace MaynardReduction.TripleSpectrum.Raised.Double
open Finset
noncomputable section

abbrev Index (c : ℕ × ℕ → ℕ) := Σ p : ℕ × ℕ, (ZMod (c p))ˣ

variable {c : ℕ × ℕ → ℕ} {a m : ℕ} {L M E T : ℝ}

theorem fibre_bound {I : Finset (Index c)} {f : Index c → Point}
    (hU : ∀ i ∈ I, Admissible a m L (c i.1) i.1)
    (hf : ∀ i ∈ I, Represents a m i.1 i.2 (f i)) (r : Point) (hr : r ∈ I.image f) :
    ((I.filter (fun i => f i = r)).card : ℝ) ≤ weight a m r := by
  classical
  let p := (r.1.u, r.2.u)
  have hp : Admissible a m L (c p) p := by
    obtain ⟨i,hi,hir⟩ := mem_image.mp hr
    have hpi : i.1 = p := by simpa only [hir] using (hf i hi).pair
    rw [← hpi]
    exact hU i hi
  let : NeZero (c p) := ⟨hp.ne⟩
  let S : Finset (ZMod (c p))ˣ := univ.filter fun z : (ZMod (c p))ˣ =>
    (m:ℤ)*r.1.u ∣ r.1.x - (a:ℤ)*((z : ZMod (c p)).val:ℤ) ∧
    (m:ℤ)*r.2.u ∣ r.2.x - (a:ℤ)*((z : ZMod (c p)).val:ℤ)
  have hsub : I.filter (fun i => f i = r) ⊆ S.image (fun z => (⟨p,z⟩ : Index c)) := by
    rintro ⟨q,z⟩ h
    obtain ⟨hi,hir⟩ := mem_filter.mp h
    have hz := hf ⟨q,z⟩ hi
    rw [hir] at hz
    have hqp : q = p := hz.pair
    subst q
    exact mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,hz.proj1,hz.proj2⟩,rfl⟩
  have hS : S.card ≤ Nat.gcd a (c p) :=
    unit_fiber_bound hp.modulus hp.cop r.1.x r.2.x S
      (fun _ hz => (mem_filter.mp hz).2.1) (fun _ hz => (mem_filter.mp hz).2.2)
  exact Nat.cast_le.mpr ((card_le_card hsub).trans (card_image_le.trans
    (hS.trans_eq (congrArg (Nat.gcd a) hp.modulus))))

theorem count_phase {H P A : ℝ} (I : Finset (Index c))
    (b : Range a m (min (128*A*m*L^2/P) (16*m*L^2)) (8*A*L/H) (4*L) T)
    (hL : 1 ≤ L) (hH : 1 ≤ H) (hP : 0 < P) (hp : P ≤ 16*H*L) (hA : 1 ≤ A)
    (hU : ∀ i ∈ I, Admissible a m L (c i.1) i.1)
    (hf : ∀ i ∈ I, Phase i.1.1 i.1.2 a i.2 H P A ∧
        Phase i.1.1 i.1.2 a i.2⁻¹ H P A) :
    (I.card:ℝ) ≤ 144*T^4*((min (128*A*m*L^2/P) (16*m*L^2))^2/m)*(8*A*L/H)^2 +
      36*T^2*(4*L)*(8*A*L/H)^2*a + 4*T^2*(4*L)^2*a := by
  classical
  have hex := fun (i : Index c) (hi : i ∈ I) => representatives i.2 b.ha hL hH hP hp hA
    (hU i hi) (hf i hi).1 (hf i hi).2
  let : Nonempty Point := ⟨(⟨0,0,0⟩,⟨0,0,0⟩)⟩
  choose! f hg hproj using hex
  exact count_fibres I f b hg (fibre_bound hU hproj)

end
end MaynardReduction.TripleSpectrum.Raised.Double

end PartDoubleFibre

section PartDoubleCost

namespace MaynardReduction.TripleSpectrum.Raised.Double

theorem layer_cost {M E L T H P A R : ℝ} {a m : ℕ}
    (hm : 0 < m) (hM : 0 ≤ M) (hE : 0 ≤ E) (hL : 1 ≤ L) (hT : 1 ≤ T)
    (hH : 1 ≤ H) (hP : 0 < P) (hA : 1 ≤ A) (hR : 1 ≤ R)
    (hMb : M ≤ 128*(A*R)*m*L^2/P) (hEb : E ≤ 8*(A*R)*L/H) :
    144*T^4*(M^2/m)*E^2 + 36*T^2*(4*L)*E^2*a + 4*T^2*(4*L)^2*a ≤
      (200000000*T^4*A^4 * ((m : ℝ) * (L^2/P)^2 * (L/H)^2 +
        a*L*(L/H)^2 + a*L^2)) * R^4 := by
  let X := L^2/P
  let Y := L/H
  let K := 200000000*T^4*A^4*R^4
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hM' : M ≤ 128*(A*R)*m*X := hMb.trans_eq (by dsimp only [X]; ring)
  have hE' : E ≤ 8*(A*R)*Y := hEb.trans_eq (by dsimp only [Y]; ring)
  have hM₂ : M^2 ≤ (128*(A*R)*m*X)^2 := pow_le_pow_left₀ hM hM' _
  have hE₂ : E^2 ≤ (8*(A*R)*Y)^2 := pow_le_pow_left₀ hE hE' _
  have hT₂ : T^2 ≤ T^4 := pow_le_pow_right₀ hT (by decide)
  have hA₂ : A^2 ≤ A^4 := pow_le_pow_right₀ hA (by decide)
  have hR₂ : R^2 ≤ R^4 := pow_le_pow_right₀ hR (by decide)
  have hK₁ : 150994944*T^4*A^4*R^4 ≤ K := by
    dsimp only [K]
    gcongr
    norm_num
  have hK₂ : 9216*T^2*A^2*R^2 ≤ K := by
    dsimp only [K]
    gcongr
    norm_num
  have hK₃ : 64*T^2 ≤ K := by
    have hA₄ : 1 ≤ A^4 := one_le_pow₀ hA
    have hR₄ : 1 ≤ R^4 := one_le_pow₀ hR
    calc
      _ = 64*T^2*1*1 := by ring
      _ ≤ _ := by
        dsimp only [K]
        gcongr
        norm_num
  calc
    _ ≤ 144*T^4*((128*(A*R)*m*X)^2/m)*(8*(A*R)*Y)^2 +
        36*T^2*(4*L)*(8*(A*R)*Y)^2*a + 4*T^2*(4*L)^2*a := by
      gcongr
    _ = (150994944*T^4*A^4*R^4)*((m : ℝ)*X^2*Y^2) +
        (9216*T^2*A^2*R^2)*((a : ℝ)*L*Y^2) + (64*T^2)*((a : ℝ)*L^2) := by
      field_simp
      ring
    _ ≤ K*((m : ℝ)*X^2*Y^2) + K*((a : ℝ)*L*Y^2) + K*((a : ℝ)*L^2) := add_le_add (add_le_add (mul_le_mul_of_nonneg_right hK₁ (by positivity))
        (mul_le_mul_of_nonneg_right hK₂ (by positivity)))
        (mul_le_mul_of_nonneg_right hK₃ (by positivity))
    _ = _ := by dsimp only [K, X, Y]; ring

theorem height_range {a m : ℕ} {H P L A : ℝ}
    (hL : 1 ≤ L) (hH : 1 ≤ H) (hHL : H ≤ 8*L)
    (hP : 0 < P) (hp : P ≤ 16*H*L) (hA : 1 ≤ A)
    (ha : (a : ℝ)*H ≤ 8*m*L) :
    (a : ℝ) ≤ min (128*A*m*L^2/P) (16*m*L^2) ∧ 1 ≤ 8*A*L/H ∧
      2*(min (128*A*m*L^2/P) (16*m*L^2))^2 ≤ 512*m^2*L^4 := by
  have hh : 0 < H := by positivity
  have ha' : (a : ℝ) ≤ 8*m*L/H := (le_div_iff₀ hh).2 ha
  refine ⟨le_min ?_ ?_, ?_, ?_⟩
  · apply ha'.trans
    apply (div_le_div_iff₀ hh hP).2
    calc
      _ ≤ (8*(m : ℝ)*L)*(16*H*L) := mul_le_mul_of_nonneg_left hp (by positivity)
      _ = (128*(m : ℝ)*L^2*H)*1 := by ring
      _ ≤ (128*(m : ℝ)*L^2*H)*A := mul_le_mul_of_nonneg_left hA (by positivity)
      _ = _ := by ring
  · apply ha'.trans
    apply (div_le_iff₀ hh).2
    have hLH : 1 ≤ 2*L*H := by nlinarith
    calc
      _ = (8*(m : ℝ)*L)*1 := by ring
      _ ≤ (8*(m : ℝ)*L)*(2*L*H) := mul_le_mul_of_nonneg_left hLH (by positivity)
      _ = _ := by ring
  · apply (le_div_iff₀ hh).2
    rw [one_mul]
    calc
      H ≤ 8*L := hHL
      _ = (8*L)*1 := by ring
      _ ≤ (8*L)*A := mul_le_mul_of_nonneg_left hA (by positivity)
      _ = _ := by ring
  · have hmin : 0 ≤ min (128*A*(m : ℝ)*L^2/P) (16*m*L^2) :=
      le_min (by positivity) (by positivity)
    calc
      _ ≤ 2*(16*(m : ℝ)*L^2)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hmin (min_le_right _ _) _) (by positivity)
      _ = _ := by ring

end MaynardReduction.TripleSpectrum.Raised.Double

end PartDoubleCost

section PartDoubleWeighted

namespace MaynardReduction.TripleSpectrum.Raised.Double
open Finset
noncomputable section

variable {a m : ℕ} {L H P A K T : ℝ}

theorem layer_bound {c : ℕ × ℕ → ℕ} (I : Finset (Index c))
    (ha : 0 < a) (hm : 0 < m) (hL : 1 ≤ L) (hH : 1 ≤ H) (hHL : H ≤ 8*L)
    (hP : 0 < P) (hp : P ≤ 16*H*L) (hA : 1 ≤ A) (hT : 1 ≤ T)
    (haH : (a:ℝ)*H ≤ 8*m*L)
    (tau : ∀ n : ℕ, (n:ℝ) ≤ 512*m^2*L^4 → (n.divisors.card:ℝ) ≤ T)
    (hU : ∀ i ∈ I, Admissible a m L (c i.1) i.1)
    (R : ℝ) (hR : 1 ≤ R)
    (hph : ∀ i ∈ I, Phase i.1.1 i.1.2 a i.2 H P (A*R) ∧
        Phase i.1.1 i.1.2 a i.2⁻¹ H P (A*R)) :
    (I.card:ℝ) ≤ (200000000*T^4*A^4 * ((m:ℝ)*(L^2/P)^2*(L/H)^2 +
      a*L*(L/H)^2 + a*L^2)) * R^4 := by
  have hAR := one_le_mul_of_one_le_of_one_le hA hR
  obtain ⟨h₁,h₂,h₃⟩ := height_range hL hH hHL hP hp hAR haH
  have b : Range a m (min (128*(A*R)*m*L^2/P) (16*m*L^2))
      (8*(A*R)*L/H) (4*L) T :=
    ⟨ha,hm,h₁,h₂,by linarith,hT,fun n hn => tau n (hn.trans h₃)⟩
  exact (count_phase I b hL hH hP hp hAR hU hph).trans
    (layer_cost hm b.M_nonneg (zero_le_one.trans h₂) hL hT hH hP hA hR
      (min_le_left _ _) le_rfl)

theorem weighted_bound (c : ℕ × ℕ → ℕ) (U : Finset (ℕ × ℕ))
    (Z : ∀ p, Finset (ZMod (c p))ˣ) (W : ∀ p, (ZMod (c p))ˣ → ℝ)
    (ha : 0 < a) (hm : 0 < m) (hL : 1 ≤ L) (hH : 1 ≤ H) (hHL : H ≤ 8*L)
    (hP : 0 < P) (hp : P ≤ 16*H*L) (hA : 1 ≤ A) (hK : 0 ≤ K) (hT : 1 ≤ T)
    (haH : (a:ℝ)*H ≤ 8*m*L)
    (tau : ∀ n : ℕ, (n:ℝ) ≤ 512*m^2*L^4 → (n.divisors.card:ℝ) ≤ T)
    (hU : ∀ p ∈ U, Admissible a m L (c p) p)
    (hW : ∀ p ∈ U, ∀ z ∈ Z p, ∃ R : ℝ, 1 ≤ R ∧ Phase p.1 p.2 a z H P (A*R) ∧
      Phase p.1 p.2 a z⁻¹ H P (A*R) ∧ W p z * R^8 ≤ K*(P*H/L)^2) :
    (∑ p ∈ U, ∑ z ∈ Z p, W p z) ≤ 6400000000*T^4*K*A^4*(P*H/L)^2 *
      ((m:ℝ)*(L^2/P)^2*(L/H)^2 + a*L*(L/H)^2 + a*L^2) := by
  classical
  let I : Finset (Index c) := U.sigma Z
  let w := fun i : Index c => W i.1 i.2
  have hU' (i : Index c) (hi : i ∈ I) := hU i.1 (mem_sigma.mp hi).1
  have hW' (i : Index c) (hi : i ∈ I) :=
    hW i.1 (mem_sigma.mp hi).1 i.2 (mem_sigma.mp hi).2
  choose! R hR h₁ h₂ hw using hW'
  have hcard (s : Finset (Index c)) (hs : s ⊆ I) (B : ℝ) (hB : 1 ≤ B)
      (hb : ∀ i ∈ s, R i ≤ B) :
      (s.card:ℝ) ≤ (200000000*T^4*A^4 * ((m:ℝ)*(L^2/P)^2*(L/H)^2 +
          a*L*(L/H)^2 + a*L^2)) * B^4 := by
    apply layer_bound s ha hm hL hH hHL hP hp hA hT haH tau
      (fun i hi => hU' i (hs hi)) B hB
    intro i hi
    have hab : A * R i ≤ A * B := mul_le_mul_of_nonneg_left (hb i hi) (by positivity)
    exact ⟨(h₁ i (hs hi)).mono hab,(h₂ i (hs hi)).mono hab⟩
  have hh := bounded_layers I w R (by positivity : 0 ≤ K*(P*H/L)^2)
    (by positivity : 0 ≤ 200000000*T^4*A^4 * ((m:ℝ)*(L^2/P)^2*(L/H)^2 +
      a*L*(L/H)^2 + a*L^2)) hR hw hcard
  have hsum : (∑ i ∈ I, w i) = ∑ p ∈ U, ∑ z ∈ Z p, W p z := sum_sigma _ _ _
  rw [hsum] at hh
  exact hh.trans_eq (by ring)

end
end MaynardReduction.TripleSpectrum.Raised.Double

end PartDoubleWeighted
