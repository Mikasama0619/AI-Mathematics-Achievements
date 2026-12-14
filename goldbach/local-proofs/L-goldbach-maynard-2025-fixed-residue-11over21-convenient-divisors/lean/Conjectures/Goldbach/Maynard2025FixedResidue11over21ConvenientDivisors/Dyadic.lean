import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.Outer
import Mathlib.Data.Nat.Log

namespace MaynardReduction
namespace FactorRow
open Finset Real

abbrev Block := Bool × ℕ × ℕ × ℕ

def indexOf (z : Triple) : Block :=
  (decide (0 < z.1),Nat.log 2 z.1.natAbs,Nat.log 2 z.2.1.natAbs,Nat.log 2 z.2.2.natAbs)

def belongs (z : ℤ) (i : ℕ) : Prop := 2^i ≤ z.natAbs ∧ z.natAbs < 2^(i+1)

def located (p : Triple) (i : Block) : Prop :=
  decide (0 < p.1) = i.1 ∧ belongs p.1 i.2.1 ∧ belongs p.2.1 i.2.2.1 ∧
    belongs p.2.2 i.2.2.2

theorem belongs_log {z : ℤ} (hz : z ≠ 0) : belongs z (Nat.log 2 z.natAbs) :=
  ⟨Nat.pow_log_le_self _ (Int.natAbs_ne_zero.mpr hz),Nat.lt_pow_succ_log_self (by decide) _⟩

def support (L : Finset ℤ) (S : Finset FactorRow) := L ×ˢ S.image st

def tile (L : Finset ℤ) (S : Finset FactorRow) (i : Block) :=
  (support L S).filter fun z => indexOf z = i

noncomputable def tileMass (L : Finset ℤ) (S : Finset FactorRow) (g : Kernel) (i : Block) :=
  ∑ z ∈ tile L S i, ‖g z.1 z.2‖^2

variable {S : Finset FactorRow} {L : Finset ℤ} {X : ℕ}

theorem in_tile {i : Block} {z : Triple} (hl : (0 : ℤ) ∉ L) (hs : ∀ b ∈ S, b.Good)
    (hz : z ∈ tile L S i) : located z i ∧ 0 < z.2.1 ∧ 0 < z.2.2 := by
  obtain ⟨hm,rfl⟩ := mem_filter.mp hz
  obtain ⟨hx,hy⟩ := mem_product.mp hm
  obtain ⟨b,hb,he⟩ := mem_image.mp hy
  have h := hs b hb
  have hp : 0 < z.2.1 ∧ 0 < z.2.2 := by
    rw [← he]
    exact ⟨mul_pos h.u h.v,mul_pos h.n h.m⟩
  exact ⟨⟨rfl,belongs_log (fun he => hl (he ▸ hx)),belongs_log hp.1.ne',
    belongs_log hp.2.ne'⟩,hp⟩

theorem mass_tiles (L : Finset ℤ) (S : Finset FactorRow) (g : Kernel) :
    mass L S g = ∑ i ∈ (support L S).image indexOf, tileMass L S g i := by
  have he : mass L S g = ∑ z ∈ support L S, ‖g z.1 z.2‖^2 := by
    rw [support,sum_product]
    rfl
  rw [he]
  exact (sum_fiberwise_of_maps_to (g := indexOf) (fun _ => mem_image_of_mem _)
    (fun z : Triple => ‖g z.1 z.2‖^2)).symm

theorem tile_count (hl : ∀ l ∈ L, l.natAbs ≤ X) (hs : ∀ b ∈ S, Height X b)
    (hx : 1 ≤ X) :
    ((support L S).image indexOf).card ≤ 2*(Nat.log 2 (X^2)+1)^3 := by
  let R := range (Nat.log 2 (X^2)+1)
  have hsub : (support L S).image indexOf ⊆ (univ : Finset Bool) ×ˢ R ×ˢ R ×ˢ R := by
    intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    obtain ⟨h₁,h₂⟩ := mem_product.mp hz
    obtain ⟨b,hb,he⟩ := mem_image.mp h₂
    have h := hs b hb
    have H : ∀ m ≤ X^2, Nat.log 2 m ∈ R :=
      fun _ hm => mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hm))
    have hh : z.1.natAbs ≤ X^2 :=
      (hl _ h₁).trans (by simpa using Nat.pow_le_pow_right hx (show 1 ≤ 2 by decide))
    unfold indexOf
    rw [← he]
    simp only [st,Int.natAbs_mul,mem_product]
    exact ⟨mem_univ _,H _ hh,H _ (by rw [sq]; exact Nat.mul_le_mul h.u h.v),
      H _ (by rw [sq]; exact Nat.mul_le_mul h.n h.m)⟩
  apply (card_le_card hsub).trans
  simp only [card_product,card_univ,Fintype.card_bool,R,card_range]
  exact le_of_eq (by ring)


open Filter

theorem tile_slack {t : ℝ} (ht : 0 < t) :
    ∀ᶠ x : ℝ in atTop, ∀ Y : ℕ, 1 ≤ Y → (Y : ℝ) ≤ x^6 →
      2*((Nat.log 2 (Y^2) : ℝ)+1)^3 ≤ x^t := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c := 2*(13/Real.log 2)^3
  have hc : 0 < c := by unfold c; positivity
  have h := (isLittleO_log_rpow_rpow_atTop (3 : ℝ) ht).bound (inv_pos.mpr hc)
  filter_upwards [h,eventually_gt_atTop (2 : ℝ)] with x hb hx
  have hxp : 0 < x := by linarith
  have hl : 0 < Real.log x := Real.log_pos (by linarith)
  simp only [Real.norm_eq_abs,abs_of_pos (rpow_pos_of_pos hl _),
    abs_of_pos (rpow_pos_of_pos hxp _)] at hb
  rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hb
  intro Y hy hy'
  let k := Nat.log 2 (Y^2)
  have hk : (2:ℝ)^k ≤ x^12 := by
    calc
      _ ≤ (Y:ℝ)^2 := by exact_mod_cast (Nat.pow_log_le_self 2 (by positivity : Y^2 ≠ 0))
      _ ≤ (x^6)^2 := by gcongr
      _ = _ := by ring
  have hk' := Real.log_le_log (by positivity) hk
  rw [Real.log_pow,Real.log_pow] at hk'
  push_cast at hk'
  have hyk : (k : ℝ) + 1 ≤ 13 / Real.log 2 * Real.log x := by
    rw [div_mul_eq_mul_div,le_div_iff₀ h2]
    linarith only [hk',Real.log_le_log (by norm_num) hx.le]
  calc
    _ ≤ 2*(13/Real.log 2 * Real.log x)^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hyk 3) (by norm_num)
    _ = c * (Real.log x)^3 := by unfold c; ring
    _ ≤ _ := (le_inv_mul_iff₀ hc).mp hb

theorem assemble_tiles {t : ℝ} (ht : 0 < t) :
    ∀ᶠ x : ℝ in atTop, ∀ {Y : ℕ} {L : Finset ℤ} {S : Finset FactorRow} {g : Kernel} {J : ℝ},
      1 ≤ Y → (Y : ℝ) ≤ x^6 → (∀ l ∈ L, l.natAbs ≤ Y) → (∀ b ∈ S, Height Y b) →
      0 ≤ J → (∀ i ∈ (support L S).image indexOf, tileMass L S g i ≤ (x^t)^2 * J) →
      mass L S g ≤ (x^t)^3 * J := by
  filter_upwards [tile_slack ht] with x hx
  intro Y L S g J hy hy' hl hs hj hm
  have hsize : (((support L S).image indexOf).card : ℝ) ≤ x^t :=
    le_trans (by exact_mod_cast tile_count hl hs hy) (hx Y hy hy')
  rw [mass_tiles]
  calc
    _ ≤ ∑ _i ∈ (support L S).image indexOf, (x^t)^2 * J := sum_le_sum hm
    _ = (((support L S).image indexOf).card : ℝ) * ((x^t)^2*J) := by simp
    _ ≤ x^t*((x^t)^2*J) := mul_le_mul_of_nonneg_right hsize (by positivity)
    _ = _ := by ring

end FactorRow

end MaynardReduction
