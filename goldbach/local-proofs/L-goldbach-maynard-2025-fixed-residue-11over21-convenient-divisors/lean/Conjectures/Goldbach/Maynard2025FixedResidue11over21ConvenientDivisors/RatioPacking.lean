import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.DualDiagonal

namespace MaynardReduction
namespace FactorRow
open Finset Real

def content (p : Node) := Int.gcd p.1 p.2
def residue (m : ℕ) (p : Node) := (p.1:ZMod m)*(p.2:ZMod m)⁻¹

theorem content_pos {p : Node} (hp : 0 < p.2) : 0 < content p :=
  Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr hp.ne')

theorem line_dvd {p q : Node} (hd : det p q = 0) :
    p.2*(content q:ℤ) ∣ q.2*(content p:ℤ) := by
  have h := sub_eq_zero.mp hd
  unfold content
  rw [Int.gcd_eq_gcd_ab p.1 p.2]
  have he : q.2*(p.1 * Int.gcdA p.1 p.2 + p.2 * Int.gcdB p.1 p.2) =
      p.2*(q.1 * Int.gcdA p.1 p.2 + q.2 * Int.gcdB p.1 p.2) := by
    linarith only [congrArg (· * Int.gcdA p.1 p.2) h]
  rw [he]
  exact mul_dvd_mul_left _ (dvd_add
    (dvd_mul_of_dvd_left (Int.gcd_dvd_left _ _) _)
    (dvd_mul_of_dvd_left (Int.gcd_dvd_right _ _) _))

theorem line_unique {p q : Node} (hp : 0 < p.2) (hq : 0 < q.2)
    (hd : det p q = 0) (hg : content p = content q) : p = q := by
  have hd' : det q p = 0 := by unfold det at *; linarith
  have ha := line_dvd hd
  have hb := line_dvd hd'
  rw [hg] at ha hb
  have hg' : 0 < (content q:ℤ) := by exact_mod_cast content_pos hq
  have hs := mul_right_cancel₀ hg'.ne' (le_antisymm
    (Int.le_of_dvd (mul_pos hq hg') ha) (Int.le_of_dvd (mul_pos hp hg') hb))
  apply Prod.ext _ hs
  unfold det at hd
  rw [hs,mul_comm q.2] at hd
  exact mul_right_cancel₀ hq.ne' (sub_eq_zero.mp hd)

theorem residue_det {m : ℕ} {p q : Node}
    (hp : IsUnit (p.2:ZMod m)) (hq : IsUnit (q.2:ZMod m))
    (he : residue m p = residue m q) :
    (m:ℤ)*(content p:ℤ) ∣ det p q := by
  have h₁ : (m:ℤ) ∣ det p q := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    unfold det
    push_cast
    have h := congrArg (fun u : ZMod m => u*(p.2:ZMod m)*(q.2:ZMod m)) he
    simp only [residue] at h
    rw [mul_assoc (p.1:ZMod m),ZMod.inv_mul_of_unit _ hp,mul_one,
      mul_right_comm _ (p.2:ZMod m),mul_assoc (q.1:ZMod m),ZMod.inv_mul_of_unit _ hq,
      mul_one,mul_comm (q.1:ZMod m)] at h
    exact sub_eq_zero.mpr h
  have h₂ : (content p:ℤ) ∣ det p q := dvd_sub
    (dvd_mul_of_dvd_left (Int.gcd_dvd_left _ _) _)
    (dvd_mul_of_dvd_left (Int.gcd_dvd_right _ _) _)
  have h₃ : IsCoprime (m:ℤ) (content p:ℤ) := by
    have hh : IsCoprime p.2 (m:ℤ) := (coe_unit _ _).mp (by simpa using hp)
    exact hh.symm.of_isCoprime_of_dvd_right (Int.gcd_dvd_right _ _)
  exact h₃.mul_dvd h₁ h₂

noncomputable def slot (S : ℝ) (m : ℕ) (p : Node) :=
  4*S^2*(p.1:ℝ)/((p.2:ℝ)*m)

def InBand (L S : ℝ) (p : Node) : Prop :=
  0 < p.1 ∧ (p.1:ℝ) ≤ 2*L ∧ 0 < p.2 ∧ S ≤ (p.2:ℝ) ∧ (p.2:ℝ) ≤ 2*S

theorem slot_gap {S L : ℝ} {p q : Node} {m : ℕ} [NeZero m]
    (hp : InBand L S p) (hq : InBand L S q)
    (h₁ : IsUnit (p.2:ZMod m)) (h₂ : IsUnit (q.2:ZMod m))
    (he : residue m p = residue m q) (hd : det p q < 0) :
    slot S m p + (content p:ℝ) ≤ slot S m q := by
  have hm : (0:ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have ha : (0:ℝ) < p.2 := by exact_mod_cast hp.2.2.1
  have hb : (0:ℝ) < q.2 := by exact_mod_cast hq.2.2.1
  have hc := Int.le_of_dvd (neg_pos.mpr hd) (dvd_neg.mpr (residue_det h₁ h₂ he))
  unfold det at hc
  have hr : (m:ℝ)*content p ≤ -((p.1:ℝ)*q.2-p.2*q.1) := by exact_mod_cast hc
  have hs : (p.2:ℝ)*q.2 ≤ 4*S^2 := by
    have h := mul_le_mul hp.2.2.2.2 hq.2.2.2.2 hb.le (ha.le.trans hp.2.2.2.2)
    linarith
  unfold slot
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 4*S^2),
    mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (m:ℝ)*content p)]

noncomputable def tag (S : ℝ) (m : ℕ) (p : Node) := ⌊slot S m p⌋ + (content p:ℤ)

theorem tag_ne {S L : ℝ} {p q : Node} {m : ℕ} [NeZero m]
    (hp : InBand L S p) (hq : InBand L S q)
    (h₁ : IsUnit (p.2:ZMod m)) (h₂ : IsUnit (q.2:ZMod m))
    (he : residue m p = residue m q) (hd : det p q < 0) : tag S m p ≠ tag S m q := by
  have hg := slot_gap hp hq h₁ h₂ he hd
  have h : tag S m p ≤ ⌊slot S m q⌋ := by
    rw [Int.le_floor,tag,Int.cast_add,Int.cast_natCast]
    linarith only [Int.floor_le (slot S m p),hg]
  have := content_pos hq.2.2.1
  unfold tag at *
  omega

theorem tag_unique {S L : ℝ} {p q : Node} {m : ℕ} [NeZero m]
    (hp : InBand L S p) (hq : InBand L S q)
    (h₁ : IsUnit (p.2:ZMod m)) (h₂ : IsUnit (q.2:ZMod m))
    (he : residue m p = residue m q) (ht : tag S m p = tag S m q) : p = q := by
  rcases lt_trichotomy (det p q) 0 with h|h|h
  · exact (tag_ne hp hq h₁ h₂ he h ht).elim
  · have hm : (0:ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
    have ha : (0:ℝ) < p.2 := by exact_mod_cast hp.2.2.1
    have hb : (0:ℝ) < q.2 := by exact_mod_cast hq.2.2.1
    have hs : slot S m p = slot S m q := by
      have hd : (p.1:ℝ)*q.2 = p.2*q.1 := by exact_mod_cast (sub_eq_zero.mp h)
      unfold slot
      field_simp
      linarith only [congrArg (fun r : ℝ => 4*S^2*r) hd]
    rw [tag,tag,hs] at ht
    exact line_unique hp.2.2.1 hq.2.2.1 h (by omega)
  · have hd : det q p < 0 := by unfold det at *; linarith
    exact (tag_ne hq hp h₂ h₁ he.symm hd ht.symm).elim

theorem ratio_count {L S G : ℝ} (hl : 0 < L) (hs : 0 < S) (hg : 0 ≤ G)
    {m : ℕ} [NeZero m] {A : Finset Node} (ha : ∀ p ∈ A, InBand L S p)
    (hu : ∀ p ∈ A, IsUnit (p.2:ZMod m)) (hd : ∀ p ∈ A, (content p:ℝ) ≤ G)
    (hv : ∀ p ∈ A, ∀ q ∈ A, residue m p = residue m q) :
    (A.card:ℝ) ≤ 8*L*S/m + G := by
  have hm : (0:ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  let B := 8*L*S/m + G
  have hb : 0 ≤ B := by unfold B; positivity
  have h : A.card ≤ (Icc (1:ℤ) ⌊B⌋).card := by
    apply card_le_card_of_injOn (tag S m)
    · intro p hp
      obtain ⟨h₁,h₂,h₃,h₄,_⟩ := ha p hp
      have h₅ : (0:ℝ) < p.2 := by exact_mod_cast h₃
      have h₆ : (0:ℝ) < p.1 := by exact_mod_cast h₁
      apply mem_Icc.mpr
      constructor
      · have ht := Int.floor_nonneg.mpr (show 0 ≤ slot S m p by unfold slot; positivity)
        have := content_pos h₃
        unfold tag
        omega
      rw [Int.le_floor,tag,Int.cast_add,Int.cast_natCast]
      apply add_le_add _ (hd p hp)
      apply (Int.floor_le _).trans
      unfold slot
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_left h₄ hl.le,mul_le_mul_of_nonneg_left h₂ hs.le]
    exact fun p hp q hq => tag_unique (ha p hp) (ha q hq) (hu p hp) (hu q hq) (hv p hp q hq)
  rw [Int.card_Icc,add_sub_cancel_right] at h
  apply (Nat.cast_le.mpr h).trans
  rw [← Int.cast_natCast,Int.toNat_of_nonneg (Int.floor_nonneg.mpr hb)]
  exact Int.floor_le _

theorem ratio_weighted {L S G : ℝ} (hl : 0 < L) (hs : 0 < S) (hg : 0 ≤ G)
    {m : ℕ} [NeZero m] {A : Finset Node} (ha : ∀ p ∈ A, InBand L S p)
    (hu : ∀ p ∈ A, IsUnit (p.2:ZMod m)) (hd : ∀ p ∈ A, (content p:ℝ) ≤ G)
    (f : ZMod m → ℝ) (hf : ∀ y, 0 ≤ f y) :
    ∑ p ∈ A, f (residue m p) ≤ (8*L*S/m+G)*∑ y, f y := by
  rw [← sum_fiberwise_of_maps_to (g := residue m) (t := univ) (fun _ _ => mem_univ _),mul_sum]
  apply sum_le_sum
  intro v _
  let B := A.filter (fun p => residue m p = v)
  have hc : (B.card:ℝ) ≤ 8*L*S/m+G :=
    ratio_count hl hs hg (fun _ hp => ha _ (mem_filter.mp hp).1)
      (fun _ hp => hu _ (mem_filter.mp hp).1) (fun _ hp => hd _ (mem_filter.mp hp).1)
      (fun _ hp _ hq => (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
  apply le_trans _ (mul_le_mul_of_nonneg_right hc (hf v))
  rw [← nsmul_eq_mul,← sum_const]
  exact le_of_eq (sum_congr rfl (fun _ hp => congrArg f (mem_filter.mp hp).2))

end FactorRow
end MaynardReduction
