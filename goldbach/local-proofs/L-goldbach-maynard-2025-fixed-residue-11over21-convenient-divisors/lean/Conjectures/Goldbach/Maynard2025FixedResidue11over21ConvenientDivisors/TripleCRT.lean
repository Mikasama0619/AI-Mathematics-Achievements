import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.FourierMass

/- Section 18. A single CRT residue for each pair of rows, valid even when
the moduli share arbitrary factors. Lift n₁ and n₂ first and invert just once.
The shift is independent of the outer c and of both frequency coordinates. -/

namespace MaynardReduction.TripleCRT
open Finset FactorRow

def block (k e₁ e₂ : ℕ) := k * Nat.lcm e₁ e₂

def tower (e₁ e₂ n₁ n₂ : ℕ) :=
  Nat.lcm n₁ n₂ * (e₁ / Nat.gcd e₁ e₂) * (e₂ / Nat.gcd e₁ e₂)

def leftIndex (e₁ e₂ n₁ n₂ : ℕ) :=
  (e₁ / Nat.gcd e₁ e₂) * (n₂ / Nat.gcd n₁ n₂)

def rightIndex (e₁ e₂ n₁ n₂ : ℕ) :=
  (e₂ / Nat.gcd e₁ e₂) * (n₁ / Nat.gcd n₁ n₂)

def freq (a h₁ h₂ : ℤ) (e₁ e₂ n₁ n₂ : ℕ) : ℤ :=
  a * (h₁ * (leftIndex e₁ e₂ n₁ n₂ : ℤ) - h₂ * (rightIndex e₁ e₂ n₁ n₂ : ℤ))

def shifted (d c μ B : ℕ) : ℤ := ((d:ℤ) - c * (μ:ℤ)) / (B:ℤ)

def simultaneous (c d M N u v : ℕ) : Prop :=
  c.Coprime (d*u) ∧ (d*u).Coprime M ∧ d*u ≡ c [MOD M] ∧
  c.Coprime (d*v) ∧ (d*v).Coprime N ∧ d*v ≡ c [MOD N]

theorem compatibility {c d M N u v : ℕ} (h : simultaneous c d M N u v) :
    u ≡ v [MOD Nat.gcd M N] := by
  have h₁ := h.2.2.1.of_dvd (Nat.gcd_dvd_left M N)
  have h₂ := h.2.2.2.2.2.of_dvd (Nat.gcd_dvd_right M N)
  have hd := h.2.1.coprime_mul_right.coprime_dvd_right (Nat.gcd_dvd_left M N)
  exact Nat.ModEq.cancel_left_of_coprime hd.symm.gcd_eq_one (h₁.trans h₂.symm)

theorem common_shift {M N u v : ℕ} (hM : 0 < M) (hN : 0 < N)
    (hu : u.Coprime M) (hv : v.Coprime N) (h : u ≡ v [MOD Nat.gcd M N]) :
    ∃ μ : ℕ, μ < Nat.lcm M N ∧ μ.Coprime (Nat.lcm M N) ∧
      ∀ c d : ℕ, (d*u ≡ c [MOD M] ∧ d*v ≡ c [MOD N]) ↔
        ((Nat.lcm M N:ℕ):ℤ) ∣ (d:ℤ) - c * (μ:ℤ) := by
  let t := Nat.chineseRemainder' h
  have ht₁ : t.val.Coprime M := t.property.1.gcd_eq.trans hu.gcd_eq_one
  have ht₂ : t.val.Coprime N := t.property.2.gcd_eq.trans hv.gcd_eq_one
  have ht := (ht₁.mul_right ht₂).coprime_dvd_right (Nat.lcm_dvd_mul M N)
  let _ : NeZero (Nat.lcm M N) := ⟨(Nat.lcm_pos hM hN).ne'⟩
  let μ := ((t.val : ZMod (Nat.lcm M N))⁻¹).val
  have hi : μ*t.val ≡ 1 [MOD Nat.lcm M N] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_one]
    exact ZMod.val_inv_mul ht
  refine ⟨μ, ZMod.val_lt _, Nat.coprime_of_mul_modEq_one _ hi, ?_⟩
  intro c d
  have he : (d*u ≡ c [MOD M] ∧ d*v ≡ c [MOD N]) ↔
      d*t.val ≡ c [MOD Nat.lcm M N] := by
    rw [← Nat.modEq_and_modEq_iff_modEq_lcm]
    exact and_congr
      ⟨fun x => (t.property.1.mul_left d).trans x,
        fun x => (t.property.1.mul_left d).symm.trans x⟩
      ⟨fun x => (t.property.2.mul_left d).trans x,
        fun x => (t.property.2.mul_left d).symm.trans x⟩
  have he' : c*μ*t.val ≡ c [MOD Nat.lcm M N] := by
    simpa only [mul_assoc, mul_one] using hi.mul_left c
  rw [he, ← Nat.cast_mul, ← Nat.modEq_iff_dvd]
  exact ⟨fun x => Nat.ModEq.cancel_right_of_coprime ht.symm.gcd_eq_one
    (he'.trans x.symm), fun x => (x.symm.mul_right t.val).trans he'⟩

theorem clean_filter {k e₁ e₂ n₁ n₂ : ℕ}
    (hk : 0 < k) (he₁ : 0 < e₁) (he₂ : 0 < e₂)
    (hn₁ : n₁.Coprime (k*e₁)) (hn₂ : n₂.Coprime (k*e₂))
    (ht : n₁ ≡ n₂ [MOD k*Nat.gcd e₁ e₂]) :
    ∃ μ : ℕ, μ < block k e₁ e₂ ∧ μ.Coprime (block k e₁ e₂) ∧
      ∀ c d : ℕ, c.Coprime (block k e₁ e₂) → c.Coprime (tower e₁ e₂ n₁ n₂) →
        (simultaneous c d (k*e₁) (k*e₂) n₁ n₂ ↔
          d.Coprime c ∧ ((block k e₁ e₂:ℕ):ℤ) ∣ (d:ℤ) - c * (μ:ℤ)) := by
  have h := common_shift (Nat.mul_pos hk he₁) (Nat.mul_pos hk he₂) hn₁ hn₂
    (by rw [Nat.gcd_mul_left]; exact ht)
  rw [Nat.lcm_mul_left] at h
  obtain ⟨μ, hμ, hμ', hr⟩ := h
  refine ⟨μ,hμ,hμ',?_⟩
  intro c d hcB hcR
  rw [show block k e₁ e₂ = k * Nat.lcm e₁ e₂ from rfl, ← hr c d]
  refine ⟨fun h => ⟨h.1.coprime_mul_right_right.symm,h.2.2.1,h.2.2.2.2.2⟩,?_⟩
  rintro ⟨hd,h₁,h₂⟩
  have hc₁ := hcB.coprime_dvd_right (Nat.mul_dvd_mul_left k (Nat.dvd_lcm_left e₁ e₂))
  have hc₂ := hcB.coprime_dvd_right (Nat.mul_dvd_mul_left k (Nat.dvd_lcm_right e₁ e₂))
  have hl : c.Coprime (Nat.lcm n₁ n₂) := hcR.coprime_mul_right_right.coprime_mul_right_right
  exact ⟨hd.symm.mul_right (hl.coprime_dvd_right (Nat.dvd_lcm_left _ _)),
    h₁.gcd_eq.trans hc₁.gcd_eq_one,h₁,
    hd.symm.mul_right (hl.coprime_dvd_right (Nat.dvd_lcm_right _ _)),
    h₂.gcd_eq.trans hc₂.gcd_eq_one,h₂⟩

theorem scales (k e₁ e₂ n₁ n₂ : ℕ) :
    (k*e₁) * tower e₁ e₂ n₁ n₂ = leftIndex e₁ e₂ n₁ n₂ * (block k e₁ e₂ * n₁) ∧
    (k*e₂) * tower e₁ e₂ n₁ n₂ = rightIndex e₁ e₂ n₁ n₂ * (block k e₁ e₂ * n₂) := by
  unfold leftIndex rightIndex tower block
  constructor
  · rw [Nat.lcm_eq_mul_div e₁ e₂, Nat.lcm_eq_mul_div n₁ n₂,
      Nat.mul_div_assoc e₁ (Nat.gcd_dvd_right e₁ e₂),
      Nat.mul_div_assoc n₁ (Nat.gcd_dvd_right n₁ n₂)]
    ring
  · rw [Nat.lcm_comm e₁ e₂,Nat.lcm_comm n₁ n₂,
      Nat.lcm_eq_mul_div e₂ e₁, Nat.lcm_eq_mul_div n₂ n₁,
      Nat.mul_div_assoc e₂ (Nat.gcd_dvd_right e₂ e₁),
      Nat.mul_div_assoc n₂ (Nat.gcd_dvd_right n₂ n₁),
      Nat.gcd_comm e₂ e₁, Nat.gcd_comm n₂ n₁]
    ring

theorem scale_character {c d j m B r u : ℕ} [NeZero c] {z : ℤ}
    (hd : c.Coprime (d*j)) (hr : c.Coprime r)
    (hs : m*r = u*(B*j)) (hz : (d:ZMod c) = (B:ZMod c)*(z:ZMod c)) (t : ℤ) :
    (((t:ZMod c) * (m:ZMod c)) * ((d*j:ℕ):ZMod c)⁻¹) =
      (((t:ZMod c) * (u:ZMod c)) * (r:ZMod c)⁻¹) * (z:ZMod c)⁻¹ := by
  have hu := (ZMod.isUnit_iff_coprime _ c).mpr hd.symm
  have hv := (ZMod.isUnit_iff_coprime _ c).mpr hr.symm
  have hw : IsUnit (z:ZMod c) := by
    have hw' := (ZMod.isUnit_iff_coprime _ c).mpr hd.coprime_mul_right_right.symm
    rw [hz] at hw'
    exact isUnit_of_mul_isUnit_right hw'
  have hscale : (m:ZMod c) * ((r:ZMod c) * (z:ZMod c)) =
      (u:ZMod c) * ((d*j:ℕ):ZMod c) := by
    rw [← mul_assoc, ← Nat.cast_mul m r, hs, Nat.cast_mul u, Nat.cast_mul B j,
      Nat.cast_mul d j, hz]
    ring
  apply ((hu.mul hv).mul hw).mul_right_cancel
  calc
    _ = (t:ZMod c) * (m * ((r:ZMod c) * z)) *
        (((d*j:ℕ):ZMod c)⁻¹ * ((d*j:ℕ):ZMod c)) := by ring
    _ = (t:ZMod c) * (u * ((d*j:ℕ):ZMod c)) *
        ((r:ZMod c)⁻¹ * (r:ZMod c)) * ((z:ZMod c)⁻¹ * (z:ZMod c)) := by
      rw [ZMod.inv_mul_of_unit _ hu, ZMod.inv_mul_of_unit _ hv,
        ZMod.inv_mul_of_unit _ hw, hscale]
      simp only [mul_one]
    _ = _ := by ring

noncomputable def recip (c : ℕ) [NeZero c] (a h : ℤ) (M d n : ℕ) : ℂ :=
  ZMod.stdAddChar ((((a*h:ℤ):ZMod c)*(M:ZMod c)) * ((d*n:ℕ):ZMod c)⁻¹)

theorem phase_pair {c k e₁ e₂ d n₁ n₂ μ : ℕ} [NeZero c]
    (h₁ : c.Coprime (d*n₁)) (h₂ : c.Coprime (d*n₂))
    (hr : c.Coprime (tower e₁ e₂ n₁ n₂))
    (hd : ((block k e₁ e₂:ℕ):ℤ) ∣ (d:ℤ) - c * (μ:ℤ)) (a x y : ℤ) :
    recip c a x (k*e₁) d n₁ * star (recip c a y (k*e₂) d n₂) =
      ZMod.stdAddChar (((freq a x y e₁ e₂ n₁ n₂:ZMod c) *
        (tower e₁ e₂ n₁ n₂:ZMod c)⁻¹) * (shifted d c μ (block k e₁ e₂):ZMod c)⁻¹) := by
  have hz : (d:ZMod c) =
      (block k e₁ e₂:ZMod c) * (shifted d c μ (block k e₁ e₂):ZMod c) := by
    have ht : ((block k e₁ e₂:ℕ):ℤ) * shifted d c μ (block k e₁ e₂) =
        (d:ℤ) - c * (μ:ℤ) := Int.mul_ediv_cancel' hd
    have he := congrArg (fun z : ℤ => (z:ZMod c)) ht
    simpa only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
      zero_mul, sub_zero] using he.symm
  obtain ⟨hs₁,hs₂⟩ := scales k e₁ e₂ n₁ n₂
  unfold recip
  rw [char_star, ← AddChar.map_add_eq_mul]
  apply congrArg ZMod.stdAddChar
  rw [scale_character h₁ hr hs₁ hz, scale_character h₂ hr hs₂ hz]
  unfold freq
  push_cast
  ring

/- Both congruence filters and both coprimality filters stay inside the sum.
No enlargement of the support of a complex sum is used. -/
open scoped Classical in
theorem paired_block {k e₁ e₂ n₁ n₂ : ℕ}
    (hk : 0 < k) (he₁ : 0 < e₁) (he₂ : 0 < e₂)
    (hn₁ : n₁.Coprime (k*e₁)) (hn₂ : n₂.Coprime (k*e₂))
    (ht : n₁ ≡ n₂ [MOD k*Nat.gcd e₁ e₂]) :
    ∃ μ : ℕ, μ < block k e₁ e₂ ∧ μ.Coprime (block k e₁ e₂) ∧
      ∀ (c : ℕ) [NeZero c], c.Coprime (block k e₁ e₂) → c.Coprime (tower e₁ e₂ n₁ n₂) →
      ∀ (a x y : ℤ) (D : Finset ℕ) (w : ℕ → ℂ),
      (∑ d ∈ D.filter (fun d => simultaneous c d (k*e₁) (k*e₂) n₁ n₂),
        (recip c a x (k*e₁) d n₁ * star (recip c a y (k*e₂) d n₂)) * w d) =
      ∑ d ∈ D.filter (fun d : ℕ => d.Coprime c ∧
          ((block k e₁ e₂:ℕ):ℤ) ∣ (d:ℤ) - c * (μ:ℤ)),
        ZMod.stdAddChar (((freq a x y e₁ e₂ n₁ n₂:ZMod c) *
          (tower e₁ e₂ n₁ n₂:ZMod c)⁻¹) *
          (shifted d c μ (block k e₁ e₂):ZMod c)⁻¹) * w d := by
  obtain ⟨μ,hμ,hcop,hcut⟩ := clean_filter hk he₁ he₂ hn₁ hn₂ ht
  refine ⟨μ,hμ,hcop,?_⟩
  intro c inst hc hr a x y D w
  apply sum_congr
  · ext d
    rw [mem_filter, mem_filter, hcut c d hc hr]
  intro d hd
  have hm := (mem_filter.mp hd).2
  have hs := (hcut c d hc hr).mpr hm
  rw [phase_pair hs.1 hs.2.2.2.1 hr hm.2]

end MaynardReduction.TripleCRT
