import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.ZhangCoupled
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PhaseDivisors
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.D2Dispersion
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PhaseLaw
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PhysicalDispersion
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.DivisorBound

namespace MaynardReduction.FactorRow.SmallRow.Zhang
open Finset Real Filter
open scoped Classical
noncomputable section

-- Section 17. One signed row grid for the mixed and paired energies.
-- Its collision equation is hz c = ky b. There is no lower bound on the
-- frequency length. In the mixed term the two short columns are both 1.

abbrev Row := (ℤ × ℤ) × ℤ

def pack (Y V K : Finset ℤ) : Finset Row := by
  classical
  exact ((Y ×ˢ V).filter fun i => IsCoprime i.1 i.2) ×ˢ K

def delta (p t : Row) := p.2 * (t.1.1*t.1.2) - t.2 * (p.1.1*p.1.2)

def gg (a b : ℤ) : ℝ := (Int.gcd a b:ℝ)
def height (p : Row) : ℝ := gg p.2 (p.1.1*p.1.2)
def crossing (i j : ℤ × ℤ) : ℝ := gg i.1 j.1 * gg i.2 j.2
def cost (p t : Row) : ℝ := crossing p.1 t.1 * height p * height t
def charge (d : ℤ) (p t : Row) : ℝ := gg d (delta p t) * cost p t

theorem gg_nonneg (a b : ℤ) : 0 ≤ gg a b := Nat.cast_nonneg _
theorem gg_pos (a : ℤ) {b : ℤ} (hb : 0 < b) : 1 ≤ gg a b :=
  Nat.one_le_cast.mpr (Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr hb.ne'))

theorem cost_nonneg (p t : Row) : 0 ≤ cost p t := by
  unfold cost crossing height gg
  positivity

theorem charge_nonneg (d : ℤ) (p t : Row) : 0 ≤ charge d p t :=
  mul_nonneg (gg_nonneg _ _) (cost_nonneg _ _)

theorem pack_mem {Y V K : Finset ℤ} {p : Row} (hp : p ∈ pack Y V K) :
    p.1.1 ∈ Y ∧ p.1.2 ∈ V ∧ p.2 ∈ K ∧ IsCoprime p.1.1 p.1.2 := by
  obtain ⟨hi,hk⟩ := mem_product.mp hp
  obtain ⟨hi,hc⟩ := mem_filter.mp hi
  exact ⟨(mem_product.mp hi).1,(mem_product.mp hi).2,hk,hc⟩

theorem pack_subset (Y V K : Finset ℤ) : pack Y V K ⊆ (Y ×ˢ V) ×ˢ K :=
  fun _ hp => mem_product.mpr ⟨mem_product.mpr ⟨(pack_mem hp).1,(pack_mem hp).2.1⟩,
    (pack_mem hp).2.2.1⟩

theorem central_card {R : ℝ} {Y : Finset ℤ} (hr : 0 < R)
    (hy : ∀ y ∈ Y, central R y) : (Y.card:ℝ) ≤ 2*R := by
  have hs : Y ⊆ positives (2*R) :=
    fun _ h => (central_natAbs hr (hy _ h)).elim fun hp hu => pos_mem hp hu
  apply (Nat.cast_le.mpr (card_le_card hs)).trans
  rw [pos_card]
  exact Nat.floor_le (by positivity)

theorem gg_pos_sum {J : Finset ℤ} {R : ℝ} (hr : 0 ≤ R) (hj : J ⊆ positives R)
    {m : ℤ} (hm : m ≠ 0) {T : ℝ} (ht : (m.natAbs.divisors.card:ℝ) ≤ T) :
    ∑ j ∈ J, gg j m ≤ T * R := by
  have hp : 0 < (m.natAbs:ℤ) := by exact_mod_cast Int.natAbs_pos.mpr hm
  have hs := positive_gcd_sum (U := R) hp
  simp only [Int.gcd,Int.natAbs_natCast] at hs
  apply (sum_le_sum_of_subset_of_nonneg hj (f := fun j => gg j m)
    (fun _ _ _ => gg_nonneg _ _)).trans
  exact hs.trans (mul_le_mul ht (Nat.floor_le hr) (by positivity)
    ((Nat.cast_nonneg _).trans ht))

set_option maxHeartbeats 700000 in
theorem axis {R T : ℝ} {Y : Finset ℤ} (hr : 1 ≤ R)
    (hy : ∀ y ∈ Y, central R y)
    (hT : 1 ≤ T) (ht : ∀ y ∈ Y, (y.natAbs.divisors.card:ℝ) ≤ T) :
    ∑ i ∈ Y, ∑ j ∈ Y, gg i j ≤ (2*R)*(T*(2*R)) := by
  have hp : 0 < R := by linarith
  have hs : Y ⊆ positives (2*R) :=
    fun _ h => (central_natAbs hp (hy _ h)).elim fun hp hu => pos_mem hp hu
  rw [sum_comm]
  apply le_trans (b := ∑ _j ∈ Y, T*(2*R))
  · exact sum_le_sum fun j hj =>
      gg_pos_sum (by positivity) hs (central_natAbs hp (hy j hj)).1.ne' (ht j hj)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (central_card hp hy) (by positivity)

structure Grid (D R S H T : ℝ) (J Y V K : Finset ℤ) : Prop where
  hd : 1 ≤ D
  hr : 1 ≤ R
  hs : 1 ≤ S
  hh : 0 ≤ H
  ht : 1 ≤ T
  hj : J ⊆ positives (4*D)
  hlo : ∀ d ∈ J, D ≤ (d:ℝ)
  hy : ∀ y ∈ Y, central R y
  hv : ∀ v ∈ V, central S v
  hk : ∀ k ∈ K, k ≠ 0 ∧ (k.natAbs:ℝ) ≤ H
  tau : ∀ n : ℕ, (n:ℝ) ≤ 8*(H+1)*R*S → (n.divisors.card:ℝ) ≤ T

variable {D R S H T : ℝ} {J Y V K : Finset ℤ}
namespace Grid
variable (g : Grid D R S H T J Y V K)
include g

theorem modulus (d : ℤ) (hd : d ∈ J) : 0 < d ∧ (d:ℝ) ≤ 4*D := by
  have h := mem_Icc.mp (g.hj hd)
  have h₁ := g.hd
  exact ⟨h.1,(show (d:ℝ) ≤ (⌊4 * D⌋₊ : ℝ) by exact_mod_cast h.2).trans
    (Nat.floor_le (by positivity))⟩

theorem columns {i : ℤ × ℤ} (hi : i ∈ Y ×ˢ V) :
    0 < i.1 ∧ 0 < i.2 ∧ ((i.1*i.2).natAbs:ℝ) ≤ 4*R*S := by
  obtain ⟨hl,hu⟩ := central_natAbs (zero_lt_one.trans_le g.hr) (g.hy _ (mem_product.mp hi).1)
  obtain ⟨hv,hw⟩ := central_natAbs (zero_lt_one.trans_le g.hs) (g.hv _ (mem_product.mp hi).2)
  refine ⟨hl,hv,?_⟩
  rw [Int.natAbs_mul,Nat.cast_mul]
  exact (mul_le_mul hu hw (by positivity) (by linarith [g.hr])).trans_eq (by ring)

theorem row {p : Row} (hp : p ∈ pack Y V K) :
    0 < p.1.1 ∧ 0 < p.1.2 ∧ p.2 ≠ 0 ∧ IsCoprime p.1.1 p.1.2 := by
  have h := g.columns (mem_product.mp (pack_subset _ _ _ hp)).1
  exact ⟨h.1,h.2.1,(g.hk _ (pack_mem hp).2.2.1).1,(pack_mem hp).2.2.2⟩

theorem ticket {j : ℤ × ℤ} (hj : j ∈ Y ×ˢ V) {h : ℤ} (hh : h ∈ K) :
    ((h*(j.1*j.2)).natAbs:ℝ) ≤ 4*H*R*S := by
  rw [Int.natAbs_mul,Nat.cast_mul]
  exact (mul_le_mul (g.hk _ hh).2 (g.columns hj).2.2 (by positivity) g.hh).trans_eq (by ring)

set_option maxHeartbeats 400000 in
theorem delta_tau {p t : Row} (hp : p ∈ pack Y V K) (ht : t ∈ pack Y V K) :
    ((delta p t).natAbs.divisors.card:ℝ) ≤ T := by
  obtain ⟨h₁,h₂⟩ := mem_product.mp (pack_subset _ _ _ hp)
  obtain ⟨h₃,h₄⟩ := mem_product.mp (pack_subset _ _ _ ht)
  apply g.tau
  unfold delta
  apply (Nat.cast_le.mpr (Int.natAbs_sub_le _ _)).trans
  rw [Nat.cast_add]
  have hr := g.hr
  have hs := g.hs
  linarith only [g.ticket h₃ h₂,g.ticket h₁ h₄,show 0 ≤ R*S by positivity]

set_option maxHeartbeats 400000 in
theorem heights {i : ℤ × ℤ} (hi : i ∈ Y ×ˢ V) : ∑ h ∈ K, height (i,h) ≤ T*(2*H) := by
  obtain ⟨hp,hq,hu⟩ := g.columns hi
  have hs : K ⊆ signed H := fun _ hh => signed_mem (g.hk _ hh).1 (g.hk _ hh).2
  have h := signed_gcd_sum (mul_pos hp hq) hs
  rw [signed_card,Nat.cast_mul,Nat.cast_ofNat] at h
  have hr := g.hr
  have hv := g.hs
  have hh := g.hh
  have ht := g.ht
  apply h.trans
  apply mul_le_mul _ (mul_le_mul_of_nonneg_left (Nat.floor_le hh) (by norm_num)) (by positivity)
    (by positivity)
  exact g.tau _ (by linarith only [hu,show 0 ≤ H*R*S by positivity,show 0 ≤ R*S by positivity])

theorem deltas {p t : Row} (hp : p ∈ pack Y V K) (ht : t ∈ pack Y V K) (hd : delta p t ≠ 0) :
    ∑ d ∈ J, charge d p t ≤ T*(4*D)*cost p t := by
  have h := g.hd
  simp only [charge,← sum_mul]
  exact mul_le_mul_of_nonneg_right
    (gg_pos_sum (by positivity) g.hj hd (g.delta_tau hp ht)) (cost_nonneg _ _)

set_option maxHeartbeats 700000 in
theorem crossings :
    ∑ i ∈ Y ×ˢ V, ∑ j ∈ Y ×ˢ V, crossing i j ≤
      ((2*R)*(T*(2*R))) * ((2*S)*(T*(2*S))) := by
  have hr := g.hr
  have hs := g.hs
  have ht := g.ht
  have hh := g.hh
  have ha : 2*R ≤ 8*(H+1)*R*S := by
    nlinarith only [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ R),
      show 0 ≤ H*R*S by positivity,hr]
  have hb : 2*S ≤ 8*(H+1)*R*S := by
    nlinarith only [mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ S),
      show 0 ≤ H*R*S by positivity,hs]
  have hy := axis hr g.hy ht fun _ h =>
    g.tau _ ((central_natAbs (by positivity) (g.hy _ h)).2.trans ha)
  have hv := axis hs g.hv ht fun _ h =>
    g.tau _ ((central_natAbs (by positivity) (g.hv _ h)).2.trans hb)
  apply le_trans _ (mul_le_mul hy hv
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => gg_nonneg _ _) (by positivity))
  apply le_of_eq
  simp only [crossing,sum_product]
  rw [sum_mul]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm (s := V) (t := Y),sum_mul]
  simp only [mul_sum]

set_option maxHeartbeats 1300000 in
theorem costs :
    ∑ p ∈ pack Y V K, ∑ t ∈ pack Y V K, cost p t ≤
      64*T^4*R^2*S^2*H^2 := by
  have ht := g.ht
  have hh := g.hh
  have hnon (i : ℤ × ℤ) : 0 ≤ ∑ h ∈ K, height (i,h) :=
    sum_nonneg fun _ _ => gg_nonneg _ _
  let A := (Y ×ˢ V) ×ˢ K
  apply le_trans (b := ∑ p ∈ A, ∑ t ∈ A, cost p t)
  · apply le_trans (sum_le_sum_of_subset_of_nonneg (pack_subset _ _ _)
      (fun _ _ _ => sum_nonneg fun _ _ => cost_nonneg _ _))
    exact sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg (pack_subset _ _ _)
      (fun _ _ _ => cost_nonneg _ _)
  simp only [A,sum_product (Y ×ˢ V) K]
  apply le_trans (b := (∑ i ∈ Y ×ˢ V, ∑ j ∈ Y ×ˢ V, crossing i j)*(T*(2*H))^2)
  · simp only [sum_mul]
    apply sum_le_sum
    intro i hi
    rw [sum_comm (s := K) (t := Y ×ˢ V)]
    apply sum_le_sum
    intro j hj
    have h0 : 0 ≤ crossing i j := mul_nonneg (gg_nonneg _ _) (gg_nonneg _ _)
    rw [sq]
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (mul_le_mul (g.heights hi) (g.heights hj) (hnon _) (by positivity)) h0)
    apply le_of_eq
    rw [sum_mul]
    simp only [cost,mul_sum,mul_assoc]
  exact (mul_le_mul_of_nonneg_right g.crossings (sq_nonneg _)).trans_eq (by ring)

def hits (Y V K : Finset ℤ) :=
  ((pack Y V K) ×ˢ (pack Y V K)).filter fun r => delta r.1 r.2 = 0

def projection (r : Row × Row) := (r.2.1,r.1.2)

set_option maxHeartbeats 1300000 in
theorem fiber {j : (ℤ × ℤ) × ℤ} (hj : j ∈ (Y ×ˢ V) ×ˢ K) :
    (((hits Y V K).filter fun r => projection r = j).card:ℝ) ≤ T^2 := by
  let s := (hits Y V K).filter fun r => projection r = j
  let l := j.2*(j.1.1*j.1.2)
  obtain ⟨h₁,h₂⟩ := mem_product.mp hj
  obtain ⟨ha,hb,_⟩ := g.columns h₁
  have hl : l ≠ 0 := mul_ne_zero (g.hk _ h₂).1 (mul_pos ha hb).ne'
  have he {r : Row × Row} (hr : r ∈ s) :
      r.1 ∈ pack Y V K ∧ projection r = j ∧ r.2.2*(r.1.1.1*r.1.1.2) = l := by
    obtain ⟨h,hp⟩ := mem_filter.mp hr
    obtain ⟨h,hd⟩ := mem_filter.mp h
    refine ⟨(mem_product.mp h).1,hp,?_⟩
    unfold l
    rw [← hp]
    exact (sub_eq_zero.mp hd).symm
  let f := fun r : Row × Row => (r.1.1.1.natAbs,r.1.1.2.natAbs)
  have hm : s.card ≤ (l.natAbs.divisors ×ˢ l.natAbs.divisors).card := by
    apply card_le_card_of_injOn f
    · intro r hr
      have h := (he hr).2.2
      apply mem_product.mpr
      constructor
      · apply Nat.mem_divisors.mpr
        refine ⟨Int.natAbs_dvd_natAbs.mpr ?_,Int.natAbs_ne_zero.mpr hl⟩
        rw [← h]
        exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
      · apply Nat.mem_divisors.mpr
        refine ⟨Int.natAbs_dvd_natAbs.mpr ?_,Int.natAbs_ne_zero.mpr hl⟩
        rw [← h]
        exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    intro r hr t ht h
    obtain ⟨hr₁,hr₂,hr₃⟩ := he hr
    obtain ⟨ht₁,ht₂,ht₃⟩ := he ht
    obtain ⟨hy,hb,_,_⟩ := g.row hr₁
    obtain ⟨hz,hc,_,_⟩ := g.row ht₁
    have hs : r.1.1 = t.1.1 := by
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj (show (r.1.1.1.natAbs,r.1.1.2.natAbs) =
        (t.1.1.1.natAbs,t.1.1.2.natAbs) from h)
      exact Prod.ext (by omega) (by omega)
    have hw : r.2.1 = t.2.1 ∧ r.1.2 = t.1.2 := Prod.mk.inj (hr₂.trans ht₂.symm)
    have hk : r.2.2 = t.2.2 := by
      rw [hs] at hr₃
      exact mul_right_cancel₀ (mul_pos hz hc).ne' (hr₃.trans ht₃.symm)
    exact Prod.ext (Prod.ext hs hw.2) (Prod.ext hw.1 hk)
  have hr := g.hr
  have hv := g.hs
  have hh := g.hh
  have ht := g.tau l.natAbs ((g.ticket h₁ h₂).trans
    (by linarith only [show 0 ≤ H*R*S by positivity,show 0 ≤ R*S by positivity]))
  rw [card_product] at hm
  apply (Nat.cast_le.mpr hm).trans
  rw [Nat.cast_mul,← sq]
  exact pow_le_pow_left₀ (by positivity) ht 2

set_option maxHeartbeats 700000 in
theorem hit_card : ((hits Y V K).card:ℝ) ≤ 8*R*S*H*T^2 := by
  let A := (Y ×ˢ V) ×ˢ K
  have hm (r : Row × Row) (hr : r ∈ hits Y V K) : projection r ∈ A := by
    obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp hr).1
    exact mem_product.mpr ⟨(mem_product.mp (pack_subset _ _ _ h₂)).1,(pack_mem h₁).2.2.1⟩
  have he : ((hits Y V K).card:ℝ) ≤ ∑ _j ∈ A, T^2 := by
    rw [← mul_one ((hits Y V K).card:ℝ),← nsmul_eq_mul,← sum_const]
    rw [← sum_fiberwise_of_maps_to hm]
    apply sum_le_sum
    intro j hj
    simpa using g.fiber hj
  apply he.trans
  rw [sum_const,nsmul_eq_mul]
  have hr := g.hr
  have hs := g.hs
  have hh := g.hh
  have hy := central_card (zero_lt_one.trans_le hr) g.hy
  have hv := central_card (zero_lt_one.trans_le hs) g.hv
  have hk := signed_upper hh (fun h => (g.hk 0 h).1 rfl) fun _ h => (g.hk _ h).2
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  simp only [A,card_product,Nat.cast_mul]
  exact (mul_le_mul (mul_le_mul hy hv (by positivity) (by positivity)) hk
    (by positivity) (by positivity)).trans_eq (by ring)

set_option maxHeartbeats 1300000 in
theorem count {F : ℤ → Row → Row → ℝ} {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (diag : ∀ d ∈ J, ∀ p ∈ pack Y V K, ∀ t ∈ pack Y V K, delta p t = 0 → F d p t ≤ A)
    (off : ∀ d ∈ J, ∀ p ∈ pack Y V K, ∀ t ∈ pack Y V K,
      delta p t ≠ 0 → F d p t ≤ B * charge d p t) :
    ∑ d ∈ J, ∑ p ∈ pack Y V K, ∑ t ∈ pack Y V K, F d p t ≤
      32*D*R*S*H*T^2*A + 256*D*R^2*S^2*H^2*T^5*B := by
  have hd := g.hd
  have ht := g.ht
  have hj : (J.card:ℝ) ≤ 4*D := by
    apply (Nat.cast_le.mpr (card_le_card g.hj)).trans
    rw [pos_card]
    exact Nat.floor_le (by positivity)
  let P := pack Y V K
  have he : (∑ _r ∈ hits Y V K, (4*D)*A) ≤ 32*D*R*S*H*T^2*A := by
    rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right g.hit_card (by positivity : 0 ≤ 4*D*A)).trans_eq
      (by ring)
  have hu : (∑ r ∈ P ×ˢ P, B*(T*(4*D)*cost r.1 r.2)) ≤ 256*D*R^2*S^2*H^2*T^5*B := by
    rw [sum_product]
    simp only [← mul_sum]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left g.costs (by positivity)) hb).trans_eq (by ring)
  apply le_trans _ (add_le_add he hu)
  change (∑ d ∈ J, ∑ p ∈ P, ∑ t ∈ P, F d p t) ≤ _
  have hswap : (∑ d ∈ J, ∑ p ∈ P, ∑ t ∈ P, F d p t) =
      ∑ d ∈ J, ∑ r ∈ P ×ˢ P, F d r.1 r.2 := by simp only [sum_product]
  rw [hswap]
  rw [sum_comm (s := J),hits,sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro r hr
  obtain ⟨hp,ht'⟩ := mem_product.mp hr
  by_cases h : delta r.1 r.2 = 0
  · rw [ite_eq_left h]
    apply le_add_of_le_of_nonneg _ (mul_nonneg hb
      (mul_nonneg (by positivity) (cost_nonneg _ _)))
    apply (sum_le_sum fun d hd => diag d hd _ hp _ ht' h).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hj ha
  rw [ite_eq_right h,zero_add]
  apply (sum_le_sum fun d hd => off d hd _ hp _ ht' h).trans
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (g.deltas hp ht' h) hb

end Grid

def blade (l s m n : ℤ) : ℂ := by
  classical
  exact if IsCoprime (s*n) m then exponential l (s*n) m.natAbs else 0

theorem blade_norm (l s m n : ℤ) : ‖blade l s m n‖ ≤ 1 := by
  classical
  unfold blade
  split
  · exact (exponential_norm _ _ _).le
  simp

theorem blade_unit {m : ℤ} [NeZero m.natAbs] (l n : ℤ) :
    blade l 1 m n = inverseWave l 1 (n : ZMod m.natAbs) := by
  classical
  simp only [blade,one_mul,inverseWave,Int.cast_one,coe_unit,char_exponential]

set_option maxHeartbeats 1300000 in
theorem two_blades {d y z u v : ℤ} (hd : 0 < d) (hy : 0 < y) (hz : 0 < z)
    (hu : IsCoprime u (d*y)) (hv : IsCoprime v (d*z)) (a h k : ℤ) :
    ∃ B : ℤ,
      (∀ n : ℤ, blade (a*h) u (d*y) n * star (blade (a*k) v (d*z) n) =
        blade B 1 (d*y*z) n) ∧
      d ∣ B*u*v - a*(h*z*v-k*y*u) ∧ y ∣ B*u - a*h*z ∧ z ∣ B*v + a*k*y := by
  classical
  obtain ⟨s,r,hs⟩ := hu
  obtain ⟨t,w,ht⟩ := hv
  let B := a*h*z*s - a*k*y*t
  refine ⟨B,?_,?_,?_,?_⟩
  · intro n
    have h₁ : IsCoprime u (d*y) := ⟨s,r,hs⟩
    have h₂ : IsCoprime v (d*z) := ⟨t,w,ht⟩
    have he : IsCoprime n (d*y*z) ↔ IsCoprime (u*n) (d*y) ∧ IsCoprime (v*n) (d*z) := by
      rw [IsCoprime.mul_left_iff,IsCoprime.mul_left_iff,and_iff_right h₁,and_iff_right h₂]
      simp only [IsCoprime.mul_right_iff]
      tauto
    unfold blade
    rw [one_mul]
    by_cases hn : IsCoprime n (d*y*z)
    · rw [ite_eq_left (he.mp hn).1,ite_eq_left (he.mp hn).2,ite_eq_left hn]
      obtain ⟨b,c,hb⟩ := hn
      have h₃ : s*b*(u*n) + (r*b*n+c*z)*(d*y) = 1 := by
        linear_combination b*n*hs+hb
      have h₄ : t*b*(v*n) + (w*b*n+c*y)*(d*z) = 1 := by
        linear_combination b*n*ht+hb
      rw [Complex.star_def,← Complex.inv_eq_conj (exponential_norm _ _ _),← div_eq_mul_inv,
        exponential_repr (mul_pos hd hy) h₃,exponential_repr (mul_pos hd hz) h₄,
        exponential_repr (mul_pos (mul_pos hd hy) hz) hb,circle_sub]
      congr 1
      unfold B
      have hd' : (0:ℝ) < d := by exact_mod_cast hd
      have hy' : (0:ℝ) < y := by exact_mod_cast hy
      have hz' : (0:ℝ) < z := by exact_mod_cast hz
      push_cast
      field_simp
    rw [ite_eq_right hn]
    by_cases hn₁ : IsCoprime (u*n) (d*y)
    · have hn₂ : ¬ IsCoprime (v*n) (d*z) := fun h' => hn (he.mpr ⟨hn₁,h'⟩)
      rw [ite_eq_right hn₂,star_zero,mul_zero]
    rw [ite_eq_right hn₁,zero_mul]
  · refine ⟨-a*h*z*r*y*v+a*k*y*w*z*u,?_⟩
    unfold B
    linear_combination a*h*z*v*hs-a*k*y*u*ht
  · refine ⟨-a*h*z*r*d-a*k*t*u,?_⟩
    unfold B
    linear_combination a*h*z*hs
  · refine ⟨a*h*s*v+a*k*y*w*d,?_⟩
    unfold B
    linear_combination -a*k*y*ht

theorem gg_comm (a b : ℤ) : gg a b = gg b a := by simp only [gg,Int.gcd,Nat.gcd_comm]
theorem gg_small (a : ℤ) {b : ℤ} (hb : 0 < b) : gg a b ≤ (b:ℝ) := by
  have h : Int.gcd a b ≤ b.natAbs := Nat.gcd_le_right _ (Int.natAbs_pos.mpr hb.ne')
  apply (Nat.cast_le.mpr h).trans_eq
  rw [Nat.cast_natAbs,Int.cast_abs,abs_of_pos (by exact_mod_cast hb : (0:ℝ) < b)]

theorem gg_dvd {x y z : ℤ} (hy : 0 < y) (hx : (Int.gcd x y:ℤ) ∣ z) :
    gg x y ≤ gg z y := by
  apply Nat.cast_le.mpr
  apply Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr hy.ne'))
  apply Nat.dvd_gcd _ (Nat.gcd_dvd_right _ _)
  simpa only [Int.natAbs_natCast,Int.gcd_def] using Int.natAbs_dvd_natAbs.mpr hx

theorem gg_mul {y z : ℤ} (hy : 0 < y) (hz : 0 < z) (x : ℤ) :
    gg x (y*z) ≤ gg x y*gg x z := by
  unfold gg
  rw [← Nat.cast_mul,Nat.cast_le]
  apply Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr hy.ne'))
    (Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr hz.ne')))
  apply Int.natCast_dvd_natCast.mp
  rw [Nat.cast_mul]
  exact gcd_product _ _ _

theorem gg_scale {a y : ℤ} (ha : a ≠ 0) (hy : 0 < y) (x : ℤ) :
    gg (a*x) y ≤ (a.natAbs:ℝ)*gg x y := by
  rw [gg_comm (a*x),gg_comm x]
  unfold gg Int.gcd
  rw [Int.natAbs_mul,←Nat.cast_mul,Nat.cast_le]
  exact gcd_scale _ _ _ (Int.natAbs_pos.mpr ha) (Int.natAbs_pos.mpr hy.ne')

set_option maxHeartbeats 400000 in
theorem gg_split {x y z : ℤ} (hy : 0 < y) (hz : 0 < z) (hc : IsCoprime y z) :
    gg x y*gg x z ≤ gg x (y*z) := by
  unfold gg
  rw [← Nat.cast_mul,Nat.cast_le]
  have hc' := Int.isCoprime_iff_nat_coprime.mp hc
  have h := (hc'.coprime_dvd_left (Nat.gcd_dvd_right x.natAbs y.natAbs)).coprime_dvd_right
    (Nat.gcd_dvd_right x.natAbs z.natAbs)
  apply Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr (mul_pos hy hz).ne'))
  refine Nat.dvd_gcd (h.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) ?_
  rw [Int.natAbs_mul]
  exact Nat.mul_dvd_mul (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)

set_option maxHeartbeats 400000 in
theorem gg_axis {B u a h y z : ℤ} (hy : 0 < y) (ha : a ≠ 0)
    (hc : y ∣ B*u - a*h*z) : gg B y ≤ (a.natAbs:ℝ)*gg h y*gg y z := by
  have ht := (Int.gcd_dvd_right B y).trans hc
  have ht' := (dvd_sub_right (dvd_mul_of_dvd_left (Int.gcd_dvd_left B y) u)).mp ht
  apply (gg_dvd hy ht').trans
  have hu : gg (a*h*z) y ≤ gg (a*h) y * gg z y := by
    unfold gg
    rw [← Nat.cast_mul,Nat.cast_le]
    have hp (t : ℤ) : 0 < Int.gcd t y := Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr hy.ne')
    apply Nat.le_of_dvd (Nat.mul_pos (hp _) (hp _))
    apply Int.natCast_dvd_natCast.mp
    rw [Nat.cast_mul]
    exact gcd_split (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _)
  rw [gg_comm y z]
  exact hu.trans (mul_le_mul_of_nonneg_right (gg_scale ha hy h) (gg_nonneg _ _))

theorem gg_sides {B u v a h k y z : ℤ} (hy : 0 < y) (hz : 0 < z) (ha : a ≠ 0)
    (hu : y ∣ B*u - a*h*z) (hv : z ∣ B*v + a*k*y) :
    gg B (y*z) ≤ (a.natAbs:ℝ)^2 * gg y z ^ 2 * gg h y * gg k z := by
  have h₁ := gg_axis hy ha hu
  rw [show B*v+a*k*y = B*v-(-a)*k*y by ring] at hv
  have h₂ := gg_axis hz (neg_ne_zero.mpr ha) hv
  rw [Int.natAbs_neg,gg_comm z y] at h₂
  apply (gg_mul hy hz B).trans
  exact (mul_le_mul h₁ h₂ (gg_nonneg _ _) ((gg_nonneg _ _).trans h₁)).trans_eq (by ring)

theorem gg_base {B d u a w : ℤ} (hd : 0 < d) (ha : a ≠ 0)
    (he : d ∣ B*u - a*w) : gg B d ≤ (a.natAbs:ℝ)*gg d w := by
  have h := (dvd_sub_right (dvd_mul_of_dvd_left (Int.gcd_dvd_left B d) u)).mp
    ((Int.gcd_dvd_right B d).trans he)
  rw [gg_comm d w]
  exact (gg_dvd hd h).trans (gg_scale ha hd w)

set_option maxHeartbeats 400000 in
theorem gg_one {d y z B u a w : ℤ} {R A : ℝ} (hd : 0 < d) (hy : 0 < y) (hz : 0 < z)
    (hy' : (y:ℝ) ≤ 2*R) (hz' : (z:ℝ) ≤ 2*R) (ha : a ≠ 0)
    (he : d ∣ B*u - a*w) (hm : gg d w ≤ A) :
    gg B (d*y*z) ≤ 4*(a.natAbs:ℝ)*R^2*A := by
  have h₁ := (gg_base hd ha he).trans (mul_le_mul_of_nonneg_left hm (by positivity))
  have h₂ := (gg_small B hy).trans hy'
  have h₃ := (gg_small B hz).trans hz'
  rw [mul_assoc d y z]
  apply (gg_mul hd (mul_pos hy hz) B).trans
  have h₄ := (gg_mul hy hz B).trans
    (mul_le_mul h₂ h₃ (gg_nonneg _ _) ((gg_nonneg _ _).trans h₂))
  exact (mul_le_mul h₁ h₄ (gg_nonneg _ _) ((gg_nonneg _ _).trans h₁)).trans_eq (by ring)

set_option maxHeartbeats 400000 in
theorem charge_one {d : ℤ} {p t : Row} (hd : 0 < d)
    (hy : 0 < p.1.1) (hb : 0 < p.1.2) (hz : 0 < t.1.1) (hc : 0 < t.1.2) :
    1 ≤ charge d p t ∧ gg d (delta p t) ≤ charge d p t := by
  have h₁ : 1 ≤ gg d (delta p t) := by rw [gg_comm]; exact gg_pos _ hd
  have h₂ : 1 ≤ crossing p.1 t.1 := one_le_mul_of_one_le_of_one_le (gg_pos _ hz) (gg_pos _ hc)
  have h₃ : 1 ≤ cost p t := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le h₂ (gg_pos _ (mul_pos hy hb))) (gg_pos _ (mul_pos hz hc))
  have h := le_mul_of_one_le_right (zero_le_one.trans h₁) h₃
  exact ⟨h₁.trans h,h⟩

-- The mixed column is obtained by taking both second factors equal to 1.
def solo (y h : ℤ) : Row := ((y,1),h)
set_option maxHeartbeats 400000 in
theorem single_blades {d y z e a : ℤ} {R : ℝ} (hd : 0 < d) (hy : 0 < y) (hz : 0 < z)
    (hy' : (y:ℝ) ≤ 2*R) (hz' : (z:ℝ) ≤ 2*R) (ha : a ≠ 0)
    (hu : IsCoprime e (d*y)) (hv : IsCoprime e (d*z)) (h k : ℤ) :
    ∃ B : ℤ, (∀ n : ℤ, blade (a*h) e (d*y) n * star (blade (a*k) e (d*z) n) =
        blade B 1 (d*y*z) n) ∧
      gg B (d*y*z) ≤ 4*(a.natAbs:ℝ)*R^2*charge d (solo y h) (solo z k) := by
  obtain ⟨B,hB,h₀,_,_⟩ := two_blades hd hy hz hu hv a h k
  have hdv : d ∣ B*e-a*delta (solo y h) (solo z k) := by
    apply hu.of_mul_right_left.symm.dvd_of_dvd_mul_right
    convert h₀ using 1
    unfold delta solo
    dsimp only
    ring
  exact ⟨B,hB,gg_one hd hy hz hy' hz' ha hdv
    (charge_one (p := solo y h) (t := solo z k) hd hy zero_lt_one hz zero_lt_one).2⟩

-- Z records just the d-content, Y and B the two short gcds, and H and K
-- the frequency contents on each side. No average in the additive shift.
set_option maxHeartbeats 1300000 in
theorem joint_prices {X W Z Y B H K H₁ H₂ K₁ K₂ A R : ℝ}
    (hx : 0 ≤ X) (hw : 0 ≤ W) (hz : 1 ≤ Z) (hy : 1 ≤ Y) (hb : 1 ≤ B)
    (hh : 1 ≤ H) (hk : 1 ≤ K) (ha : 1 ≤ A) (hr : B ≤ 2*R)
    (h₁ : 1 ≤ H₁) (h₂ : 1 ≤ H₂) (k₁ : 1 ≤ K₁) (k₂ : 1 ≤ K₂)
    (hl : H₁*H₂ ≤ H) (ht : K₁*K₂ ≤ K)
    (hX : X ≤ A*Z*(A^2*Y^2*H₁*K₁)) (hX' : X ≤ 4*A*R^2*Z)
    (hW : W ≤ A^2*B^2*H₂*K₂) :
    W ≤ 2*A^2*R*(Z*(Y*B*H*K)) ∧
    X*W ≤ 8*A^3*R^3*(Z*(Y*B*H*K)) ∧
    √X * √W ≤ A^3*(Z*(Y*B*H*K)) := by
  have hR : 0 ≤ R := by linarith
  have h₂' : H₂ ≤ H := by
    apply le_trans _ hl
    exact le_mul_of_one_le_left (zero_le_one.trans h₂) h₁
  have k₂' : K₂ ≤ K := by
    apply le_trans _ ht
    exact le_mul_of_one_le_left (zero_le_one.trans k₂) k₁
  have hw' : W ≤ 2*A^2*R*(Y*B*H*K) := by
    calc
      _ ≤ A^2*B^2*H₂*K₂ := hW
      _ = A^2*B*B*H₂*K₂ := by ring
      _ ≤ A^2*(2*R)*B*H*K := by gcongr
      _ ≤ A^2*(2*R)*B*H*K*Y := le_mul_of_one_le_right (by positivity) hy
      _ = _ := by ring
  refine ⟨hw'.trans ?_,(mul_le_mul hX' hw' hw (hx.trans hX')).trans_eq (by ring),?_⟩
  · exact mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (by positivity) hz) (by positivity)
  rw [← Real.sqrt_mul hx]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ A*Z*(A^2*Y^2*H₁*K₁)*(A^2*B^2*H₂*K₂) :=
      mul_le_mul hX hW hw (hx.trans hX)
    _ = A^5*Z*Y^2*B^2*(H₁*H₂)*(K₁*K₂) := by ring
    _ ≤ A^6*Z^2*Y^2*B^2*H^2*K^2 := by
      gcongr ?_ * ?_ * Y^2 * B^2 * ?_ * ?_
      · exact pow_le_pow_right₀ ha (by decide)
      · exact le_self_pow₀ hz (by decide)
      · exact hl.trans (le_self_pow₀ hh (by decide))
      · exact ht.trans (le_self_pow₀ hk (by decide))
    _ = _ := by ring

set_option maxHeartbeats 1300000 in
theorem paired_blades {d y z b c a : ℤ} {R : ℝ} (hd : 0 < d)
    (hy : 0 < y) (hz : 0 < z) (hb : 0 < b) (hc : 0 < c)
    (hy' : (y:ℝ) ≤ 2*R) (hz' : (z:ℝ) ≤ 2*R) (hc' : (c:ℝ) ≤ 2*R) (ha : a ≠ 0)
    (hu : IsCoprime b (d*y)) (hv : IsCoprime c (d*z)) (h k : ℤ) :
    ∃ U W : ℤ, (∀ n : ℤ, blade (a*h) b (d*y) n * star (blade (a*k) c (d*z) n) =
        blade U 1 (d*y*z) n) ∧
      (∀ n : ℤ, blade (a*h) (d*y) b n * star (blade (a*k) (d*z) c n) =
        blade W 1 (b*c) n) ∧
      let C := charge d ((y,b),h) ((z,c),k)
      gg W (b*c) ≤ 2*(a.natAbs:ℝ)^2*R*C ∧
      gg U (d*y*z)*gg W (b*c) ≤ 8*(a.natAbs:ℝ)^3*R^3*C ∧
      √(gg U (d*y*z)) * √(gg W (b*c)) ≤ (a.natAbs:ℝ)^3*C := by
  obtain ⟨U,hU,h₀,h₁,h₂⟩ := two_blades hd hy hz hu hv a h k
  have hu' : IsCoprime (d*y) (1*b) := by rw [one_mul]; exact hu.symm
  have hv' : IsCoprime (d*z) (1*c) := by rw [one_mul]; exact hv.symm
  obtain ⟨W,hW,_,h₃,h₄⟩ := two_blades zero_lt_one hb hc hu' hv' a h k
  simp only [one_mul] at hW
  refine ⟨U,W,hU,hW,?_⟩
  dsimp only
  rw [mul_assoc U b c] at h₀
  have h₅ := gg_base hd ha h₀
  have h₆ := gg_sides hy hz ha h₁ h₂
  have h₇ := gg_sides hb hc ha h₃ h₄
  apply joint_prices (H₁ := gg h y) (H₂ := gg h b) (K₁ := gg k z) (K₂ := gg k c)
    (X := gg U (d*y*z)) (W := gg W (b*c))
    (Z := gg d (h*(z*c)-k*(y*b))) (Y := gg y z) (B := gg b c)
    (H := gg h (y*b)) (K := gg k (z*c)) (A := (a.natAbs:ℝ)) (R := R)
    (gg_nonneg _ _) (gg_nonneg _ _) (by rw [gg_comm]; exact gg_pos _ hd)
    (gg_pos _ hz) (gg_pos _ hc) (gg_pos _ (mul_pos hy hb)) (gg_pos _ (mul_pos hz hc))
    (Nat.one_le_cast.mpr (Int.natAbs_pos.mpr ha)) ((gg_small _ hc).trans hc')
    (gg_pos _ hy) (gg_pos _ hb) (gg_pos _ hz) (gg_pos _ hc)
    (gg_split hy hb hu.of_mul_right_right.symm) (gg_split hz hc hv.of_mul_right_right.symm)
  · rw [mul_assoc d y z]
    apply (gg_mul hd (mul_pos hy hz) U).trans
    rw [mul_assoc h z c,mul_assoc k y b] at h₅
    exact mul_le_mul h₅ h₆ (gg_nonneg _ _) ((gg_nonneg _ _).trans h₅)
  · rw [mul_assoc h z c,mul_assoc k y b] at h₀
    exact gg_one hd hy hz hy' hz' ha h₀ le_rfl
  · exact h₇

set_option maxHeartbeats 700000 in
theorem gram {ι κ : Type*} (I : Finset ι) (P : Finset κ) (w : ι → ℝ)
    (F : κ → ι → ℂ) (γ : κ → ℂ) {B : ℝ} (hγ : ∀ p ∈ P, ‖γ p‖ ≤ B) :
    ∑ i ∈ I, w i * ‖∑ p ∈ P, γ p*F p i‖^2 ≤
      B^2 * ∑ p ∈ P, ∑ t ∈ P, ‖∑ i ∈ I, (w i:ℂ)*(F p i*star (F t i))‖ := by
  let S := ∑ i ∈ I, w i * ‖∑ p ∈ P, γ p*F p i‖^2
  have he : (S:ℂ) = ∑ p ∈ P, ∑ t ∈ P,
      γ p*star (γ t) * ∑ i ∈ I, (w i:ℂ)*(F p i*star (F t i)) := by
    simp only [S,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,
      ← Complex.mul_conj',← Complex.star_def,star_sum,star_mul,sum_mul]
    simp only [mul_sum]
    rw [sum_comm (s := I) (t := P)]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_comm (s := I) (t := P)]
    exact sum_congr rfl fun t _ => sum_congr rfl fun i _ => by ring
  have h : S ≤ ‖(S:ℂ)‖ := by rw [Complex.norm_real,Real.norm_eq_abs]; exact le_abs_self _
  apply h.trans
  rw [he,mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro p hp
  rw [mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro t ht
  rw [norm_mul,norm_mul,norm_star,sq]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (hγ p hp) (hγ t ht) (norm_nonneg _) ((norm_nonneg _).trans (hγ p hp)))
    (norm_nonneg _)

noncomputable def fee (D R N T : ℝ) := 64*T^7*(N/Real.sqrt D + N^2/(D^2*R) + Real.sqrt D*R^2)

theorem bill_scales {x D M N R ε : ℝ} (hx : 1 < x) (he : 0 < ε)
    (hMN : M*N=x) (_hm : 1 ≤ M) (hn : 1 ≤ N) (hd : 1 ≤ D) (hr : 1 ≤ R)
    (hl : N*D ≤ x^(1-5*ε)) (hp : x^(1/2-3*ε/4) ≤ D*R)
    (hs : R^12*D^7 ≤ x^(4-18*ε)) :
    let T := x^(ε/1000)
    D*T^5000 ≤ M ∧ R^4 ≤ D ∧ D*√D*R^4 ≤ x ∧ D^3*√D*R^6*T^9000 ≤ x^2 := by
  intro T
  have hx' : 0 < x := by linarith
  have hT : 1 ≤ T := Real.one_le_rpow hx.le (by positivity)
  have ht : T^18000 = x^(18*ε) := by
    unfold T
    rw [← Real.rpow_mul_natCast hx'.le]
    congr 1
    push_cast
    ring
  have hs' : R^12*D^7*T^18000 ≤ x^4 := by
    apply (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ T^18000)).trans_eq
    rw [ht,← Real.rpow_add hx',show 4-18*ε+18*ε = ((4:ℕ):ℝ) by push_cast; ring,
      Real.rpow_natCast]
  have hr' : R^4 ≤ D := by
    apply le_of_mul_le_mul_left _ (show 0 < (D*R)^8 by positivity)
    apply le_of_mul_le_mul_left _ (show 0 < D by positivity)
    calc
      _ = R^12*D^7 * D^2 := by ring
      _ ≤ (x^(1/2-3*ε/4))^8*D^2 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply hs.trans
        rw [← Real.rpow_mul_natCast hx'.le]
        apply Real.rpow_le_rpow_of_exponent_le hx.le
        push_cast
        linarith
      _ ≤ (D*R)^8*D^2 := by gcongr
      _ = _ := by ring
  have hd' : 0 ≤ D := by linarith
  refine ⟨?_,hr',?_,?_⟩
  · apply le_of_mul_le_mul_right _ (show 0 < N by linarith)
    calc
      _ = N*D*T^5000 := by ring
      _ ≤ x^(1-5*ε)*T^5000 := mul_le_mul_of_nonneg_right hl (by positivity)
      _ = x := by
        unfold T
        rw [← Real.rpow_mul_natCast hx'.le,← Real.rpow_add hx']
        rw [show 1-5*ε+ε/1000*((5000:ℕ):ℝ) = 1 by push_cast; ring,Real.rpow_one]
      _ = _ := hMN.symm
  · have h₄ : (D*√D*R^4)^4 ≤ x^4 := by
      calc
        _ = R^12*D^6*R^4 := by
          rw [mul_pow,mul_pow,show (√D)^4 = D^2 by rw [show (4:ℕ)=2*2 from rfl,
            pow_mul,Real.sq_sqrt hd']]
          ring
        _ ≤ R^12*D^6*D := mul_le_mul_of_nonneg_left hr' (by positivity)
        _ = R^12*D^7 := by ring
        _ ≤ R^12*D^7*T^18000 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hT)
        _ ≤ _ := hs'
    exact (pow_le_pow_iff_left₀ (by positivity) hx'.le (by decide : 4 ≠ 0)).mp h₄
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hd',← pow_mul T]
  exact le_trans (le_of_eq (show (D^3)^2*D*(R^6)^2*T^(9000*2) =
    R^12*D^7*T^18000 by ring)) (hs'.trans_eq (by ring))

set_option maxHeartbeats 800000 in
theorem bill_rows {x D M N R T H : ℝ} (hMN : M*N=x)
    (hm : 1 ≤ M) (_hn : 1 ≤ N) (hd : 1 ≤ D) (hr : 1 ≤ R) (ht : 2 ≤ T)
    (hh : H = 16*D*R^2*T^10/M)
    (h₁ : D*T^5000 ≤ M) (h₂ : R^4 ≤ D) (h₃ : D*√D*R^4 ≤ x)
    (h₄ : D^3*√D*R^6*T^9000 ≤ x^2) :
    T^1000*H ≤ R^2 ∧ T^1000*√D*H^2 ≤ N ∧
      T^1000*H^2 ≤ D*R ∧ T^1000*D*√D*R^2*H^2 ≤ N^2 := by
  have hm' : 0 < M := by linarith
  have ht' : 1 ≤ T := by linarith
  have hc : 256*T^1020 ≤ T^5000 := by
    have hu : (256:ℝ) ≤ T^8 :=
      (by norm_num : (256:ℝ) ≤ 2^8).trans (pow_le_pow_left₀ (by norm_num) ht 8)
    exact (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ T^1020)).trans
      ((pow_add T 8 1020).symm.le.trans (pow_le_pow_right₀ ht' (by decide)))
  have hs : 16*T^1010 ≤ T^5000 :=
    (mul_le_mul (by norm_num : (16:ℝ) ≤ 256)
      (pow_le_pow_right₀ ht' (by decide : 1010 ≤ 1020)) (by positivity) (by norm_num)).trans hc
  have hm₁ : D*(256*T^1020) ≤ M :=
    (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ D)).trans h₁
  have hm₂ : D ≤ M := (le_mul_of_one_le_right
    (by positivity : 0 ≤ D) (one_le_pow₀ ht' (n:=5000))).trans h₁
  have he : M*H = 16*D*R^2*T^10 := by rw [hh,mul_div_cancel₀ _ hm'.ne']
  refine ⟨?_,?_,?_,?_⟩
  · apply le_of_mul_le_mul_left _ hm'
    calc
      _ = T^1000*(M*H) := by ring
      _ = D*(16*T^1010)*R^2 := by rw [he]; ring
      _ ≤ M*R^2 := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hs (by positivity)).trans h₁) (by positivity)
  · apply le_of_mul_le_mul_left _ (show 0 < M^2 by positivity)
    calc
      _ = T^1000*√D*(M*H)^2 := by ring
      _ = D*(256*T^1020)*(D*√D*R^4) := by rw [he]; ring
      _ ≤ M*x := mul_le_mul hm₁ h₃ (by positivity) (by positivity)
      _ = _ := by rw [← hMN]; ring
  · apply le_of_mul_le_mul_left _ (show 0 < M^2 by positivity)
    calc
      _ = T^1000*(M*H)^2 := by ring
      _ = D*(256*T^1020)*R^4*D := by rw [he]; ring
      _ ≤ M*M*D := mul_le_mul_of_nonneg_right
        (mul_le_mul hm₁ (h₂.trans hm₂) (by positivity) (by positivity)) (by positivity)
      _ ≤ M*M*D*R := le_mul_of_one_le_right (by positivity) hr
      _ = _ := by ring
  apply le_of_mul_le_mul_left _ (show 0 < M^2 by positivity)
  calc
    _ = T^1000*D*√D*R^2*(M*H)^2 := by ring
    _ = D^3*√D*R^6*(256*T^1020) := by rw [he]; ring
    _ ≤ D^3*√D*R^6*T^9000 := mul_le_mul_of_nonneg_left
      (hc.trans (pow_le_pow_right₀ ht' (by decide))) (by positivity)
    _ ≤ x^2 := h₄
    _ = _ := by rw [← hMN,mul_pow]

theorem bill_quarter {a b c T : ℝ} {j : ℕ}
    (ht : 2 ≤ T) (hc : 4*c ≤ 2^30) (hj : 30+j ≤ 1000)
    (ha : 0 ≤ a) (h : T^1000*a ≤ b) : c*T^j*a ≤ b/4 := by
  have ht' : 1 ≤ T := by linarith
  have h₁ : 4*c*T^j ≤ T^1000 := by
    apply (mul_le_mul_of_nonneg_right
      (hc.trans (pow_le_pow_left₀ (by norm_num) ht 30)) (by positivity : 0 ≤ T^j)).trans
    rw [← pow_add]
    exact pow_le_pow_right₀ ht' hj
  linarith only [(mul_le_mul_of_nonneg_right h₁ ha).trans h]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem bill_price {D R N T H : ℝ}
    (hd : 1 ≤ D) (hr : 1 ≤ R) (hn : 1 ≤ N) (ht : 2 ≤ T) (hh : 0 ≤ H)
    (h₁ : T^1000*H ≤ R^2) (h₂ : T^1000*√D*H^2 ≤ N)
    (h₃ : T^1000*H^2 ≤ D*R) (h₄ : T^1000*D*√D*R^2*H^2 ≤ N^2) :
    D^2 * (128*N^2*T^4 * ((3/(D*R^2))^2 *
      (32*D*R*R*H*T^2*(32*N^2/D) + 256*D*R^2*R^2*H^2*T^5*fee D R N T))) ≤
      (N^2/T^200)^2 := by
  have hd' : 0 < D := by linarith
  have hr' : 0 < R := by linarith
  have h₁' := bill_quarter (j:=406) (c:=1179648) ht (by norm_num) (by decide) hh h₁
  have h₂₀ : T^1000*(√D*H^2) ≤ N := (mul_assoc _ _ _).symm.le.trans h₂
  have h₂' := bill_quarter (j:=416) (c:=18874368) ht
    (by norm_num) (by decide) (by positivity) h₂₀
  have h₃' := bill_quarter (j:=416) (c:=18874368)
    ht (by norm_num) (by decide) (sq_nonneg _) h₃
  have h₄' := bill_quarter (j:=416) (c:=18874368) (a:=D*√D*R^2*H^2)
    ht (by norm_num) (by decide) (by positivity) (b:=N^2)
    (by simpa only [mul_assoc] using h₄)
  rw [div_pow (N^2) (T^200),← pow_mul T 200 2,le_div_iff₀ (by positivity)]
  calc
    _ = N^4*(1179648*T^406*H)/R^2 + N^3*(18874368*T^416*(√D*H^2)) +
        N^4*(18874368*T^416*H^2)/(D*R) + N^2*(18874368*T^416*(D*√D*R^2*H^2)) := by
      unfold fee
      have hs : 0 < √D := by positivity
      have he := Real.sq_sqrt hd'.le
      generalize √D = u at he hs ⊢
      rw [← he]
      field_simp
      <;> ring
    _ ≤ N^4*(R^2/4)/R^2 + N^3*(N/4) + N^4*(D*R/4)/(D*R) + N^2*(N^2/4) := by
      gcongr
    _ = _ := by field_simp; ring

theorem bill_save {ε : ℝ} (he : 0 < ε) (_he' : ε ≤ 1/1000) :
    ∀ᶠ x : ℝ in atTop, ∀ {M N R D : ℝ}, M*N=x → 1 ≤ M → 1 ≤ N → 1 ≤ D → 1 ≤ R →
      D*x^(ε/2) ≤ N → N*D ≤ x^(1-5*ε) → x^(1/2-3*ε/4) ≤ D*R →
      D*R ≤ x^(11/21+ε/10) → R^12*D^7 ≤ x^(4-18*ε) →
      let T := x^(ε/1000)
      let H := 16*D*R^2*x^(ε/100)/M
      D^2 * (128*N^2*T^4 * ((3/(D*R^2))^2 *
        (32*D*R*R*H*T^2*(32*N^2/D) + 256*D*R^2*R^2*H^2*T^5*fee D R N T))) ≤
        (N^2/x^(ε/5))^2 := by
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (tendsto_rpow_atTop (by positivity : 0 < ε/1000)).eventually (eventually_ge_atTop 2)]
    with x hx ht
  intro M N R D hMN hm hn hd hr _ hl hp _ hs T H
  have hx' : 0 < x := by linarith
  have he' {c : ℝ} {n : ℕ} (h : c = ε/1000*n) : x^c = T^n := by
    unfold T
    rw [← Real.rpow_mul_natCast hx'.le,h]
  have hh : H = 16*D*R^2*T^10/M := by
    unfold H
    rw [he' (show ε/100 = ε/1000*((10:ℕ):ℝ) by push_cast; ring)]
  obtain ⟨h₁,h₂,h₃,h₄⟩ := bill_scales hx he hMN hm hn hd hr hl hp hs
  obtain ⟨ha,hb,hc,hd'⟩ := bill_rows hMN hm hn hd hr ht hh h₁ h₂ h₃ h₄
  rw [he' (show ε/5 = ε/1000*((200:ℕ):ℝ) by push_cast; ring)]
  exact bill_price hd hr hn ht (by unfold H; positivity) ha hb hc hd'

set_option maxHeartbeats 1400000 in
theorem fee_bound {D R N T L m n P Q B G X W U : ℝ}
    (hd : 1 ≤ D) (hr : 1 ≤ R) (hn : 1 ≤ N) (ht : 1 ≤ T)
    (hl : D*R^2 ≤ L) (hm : D*R^2 ≤ m) (hm' : m ≤ 16*D*R^2)
    (hn₀ : 0 ≤ n) (hn' : n ≤ 4*R^2)
    (hp : 0 ≤ P) (hp' : P ≤ T) (_hq : 0 ≤ Q) (hq' : Q ≤ T)
    (hb : 0 ≤ B) (hb' : B ≤ T) (hg : 0 ≤ G) (hg' : G ≤ T)
    (hx : 0 ≤ X) (hw : 0 ≤ W) (hu : 0 ≤ U)
    (hW : W ≤ 2*T^2*R*U) (hX : X*W ≤ 8*T^3*R^3*U) (hZ : √X*√W ≤ T^3*U) :
    2*N/L*(B*W)*(P*(√m+N*X/m)) + Q*(B*√(W*n))*((2*N/m+P)*(G*√(X*m))) ≤
      fee D R N T*U := by
  have hd' : 0 < D := by linarith
  have hr' : 0 < R := by linarith
  have hm₀ := (show 0 < D*R^2 by positivity).trans_le hm
  have hl₀ := (show 0 < D*R^2 by positivity).trans_le hl
  have hs : √m ≤ 4*√D*R := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt hm₀.le,mul_pow,mul_pow,Real.sq_sqrt hd'.le]
    norm_num
    exact hm'
  have hs' : √n ≤ 2*R := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt hn₀,mul_pow]
    norm_num
    exact hn'
  have h₁ := pow_le_pow_right₀ ht (by decide : 4 ≤ 7)
  have h₂ := pow_le_pow_right₀ ht (by decide : 5 ≤ 7)
  have h₃ := pow_le_pow_right₀ ht (by decide : 6 ≤ 7)
  calc
    _ = 2*N/L*B*P*√m*W + 2*N/L*B*P*(N/m)*(X*W) +
        Q*B*G*√n*√m*(2*N/m+P)*(√X*√W) := by
      rw [Real.sqrt_mul hw,Real.sqrt_mul hx]
      ring
    _ ≤ 2*N/(D*R^2)*T*T*(4*√D*R)*(2*T^2*R*U) +
        2*N/(D*R^2)*T*T*(N/(D*R^2))*(8*T^3*R^3*U) +
        T*T*T*(2*R)*(4*√D*R)*(2*N/(D*R^2)+T)*(T^3*U) := by
      gcongr
    _ = 16*T^4*(N/√D)*U + 16*T^5*(N^2/(D^2*R))*U +
        (16*T^6*(N/√D)+8*T^7*(√D*R^2))*U := by
      have h₀ : 0 < √D := by positivity
      have he := Real.sq_sqrt hd'.le
      generalize √D = u at he h₀ ⊢
      rw [← he]
      field_simp
      ring
    _ ≤ 16*T^7*(N/√D)*U + 16*T^7*(N^2/(D^2*R))*U +
        (16*T^7*(N/√D)+8*T^7*(√D*R^2))*U := by
      gcongr
    _ ≤ _ := by
      unfold fee
      linarith only [show 0 ≤ T^7*(N/√D)*U by positivity,
        show 0 ≤ T^7*(N^2/(D^2*R))*U by positivity,
        show 0 ≤ T^7*(√D*R^2)*U by positivity]

-- Apply the two blades at the actual signed pair, without estimating an
-- individual frequency before the d and congruence sums have been squared.
def twin (a d : ℤ) (p : Row) (i : ℤ × ℤ) : ℂ :=
  blade (a*p.2) p.1.2 (d*p.1.1) i.1 * blade (a*p.2) (d*p.1.1) p.1.2 i.2

def rotor (M : ℝ) (c : ℤ × ℤ → ℂ) (d : ℤ) (p : Row) : ℂ :=
  c (1,p.1.1)*star (c (1,p.1.2)) /
    (((d:ℝ):ℂ) * ((p.1.1:ℝ):ℂ) * ((p.1.2:ℝ):ℂ)) *
      packetHat ((p.2:ℝ)*M / ((d:ℝ)*p.1.1*p.1.2))

def pairedTrace (a d : ℤ) (M : ℝ) (c : ℤ × ℤ → ℂ) (V K : Finset ℤ) (i : ℤ × ℤ) : ℂ :=
  ∑ p ∈ pack V V K, rotor M c d p * twin a d p i

def chain (X : Finset ℤ) (d : ℤ) :=
  (Physical.goodPairs X).filter fun i => d ∣ i.1-i.2

def tile (N : ℝ) (d : ℤ) :=
  (smoothBox N ×ˢ smoothBox N).filter fun i => d ∣ i.1-i.2

def mass (N : ℝ) (i : ℤ × ℤ) := bump (i.1/N)*bump (i.2/N)

def overlap (a d : ℤ) (N : ℝ) (p t : Row) : ℂ :=
  ∑ i ∈ tile N d, (mass N i:ℂ)*(twin a d p i*star (twin a d t i))

theorem twin_norm (a d : ℤ) (p : Row) (i : ℤ × ℤ) : ‖twin a d p i‖ ≤ 1 := by
  rw [twin,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (blade_norm _ _ _ _)).trans (blade_norm _ _ _ _)

set_option maxHeartbeats 1300000 in
theorem tile_card {N D : ℝ} {d : ℤ} (hn : 2 ≤ N) (hd : 1 ≤ D)
    (hlo : D ≤ (d:ℝ)) (hu : D ≤ N) : ((tile N d).card:ℝ) ≤ 32*N^2/D := by
  have hd' : 0 < d := by exact_mod_cast (show (0:ℝ) < d by linarith)
  have hx : 1 ≤ N/D := (one_le_div (by positivity)).mpr hu
  let L := ⌊2*N/D⌋
  have hL : 0 ≤ L := Int.floor_nonneg.mpr (by positivity)
  let f (i : ℤ × ℤ) := (i.1,(i.1-i.2)/d)
  have he {i : ℤ × ℤ} (hi : i ∈ tile N d) : (f i).2 * d = i.1-i.2 :=
    Int.ediv_mul_cancel (mem_filter.mp hi).2
  have hcard : (tile N d).card ≤ (smoothBox N ×ˢ Icc (-L) L).card := by
    apply card_le_card_of_injOn f
    · intro i hi
      obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp hi).1
      refine mem_product.mpr ⟨h₁,?_⟩
      have hw : |((f i).2:ℝ)| ≤ 2*N/D := by
        apply (le_div_iff₀ (by positivity : 0 < D)).mpr
        apply (mul_le_mul_of_nonneg_left hlo (abs_nonneg _)).trans
        rw [← abs_of_pos (show (0:ℝ) < d by linarith),← abs_mul,← Int.cast_mul,he hi,
          Int.cast_sub]
        obtain ⟨h₃,h₄⟩ := box_mem.mp h₁
        obtain ⟨h₅,h₆⟩ := box_mem.mp h₂
        exact abs_le.mpr ⟨by linarith,by linarith⟩
      have h' : |(f i).2| ≤ L := by
        apply Int.le_floor.mpr
        rwa [Int.cast_abs]
      exact mem_Icc.mpr (abs_le.mp h')
    intro i hi j hj h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    have h₃ := he hi
    have h₄ := he hj
    rw [h₂,h₄] at h₃
    change i.1 = j.1 at h₁
    exact Prod.ext h₁ (by omega)
  have hi : ((Icc (-L) L).card:ℝ) ≤ 5*N/D := by
    rw [Int.card_Icc,← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
    push_cast
    have h₁ : (L:ℝ) ≤ 2*N/D := Int.floor_le _
    linarith only [h₁,hx,show 5*N/D = 2*(2*N/D)+N/D by ring]
  apply (Nat.cast_le.mpr hcard).trans
  rw [card_product,Nat.cast_mul]
  apply (mul_le_mul (box_card hn) hi (by positivity) (by positivity)).trans
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith

set_option maxHeartbeats 400000 in
theorem overlap_diag {N D : ℝ} {d : ℤ} (hn : 2 ≤ N) (hd : 1 ≤ D)
    (hlo : D ≤ (d:ℝ)) (hu : D ≤ N) (a : ℤ) (p t : Row) :
    ‖overlap a d N p t‖ ≤ 32*N^2/D := by
  apply le_trans _ (tile_card hn hd hlo hu)
  unfold overlap
  apply (norm_sum_le _ _).trans
  rw [← mul_one ((tile N d).card:ℝ),← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i _
  rw [mass,norm_mul,norm_mul,norm_star,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (bump_bounds _).1 (bump_bounds _).1)]
  apply (mul_le_of_le_one_right (mul_nonneg (bump_bounds _).1 (bump_bounds _).1)
    ((mul_le_of_le_one_right (norm_nonneg _) (twin_norm _ _ _ _)).trans (twin_norm _ _ _ _))).trans
  exact (mul_le_of_le_one_right (bump_bounds _).1 (bump_bounds _).2).trans (bump_bounds _).2

theorem pack_expand {Y V K : Finset ℤ} (F : Row → ℂ) :
    ∑ p ∈ pack Y V K, F p =
      ∑ y ∈ Y, ∑ b ∈ V, ∑ h ∈ K, if IsCoprime y b then F ((y,b),h) else 0 := by
  classical
  rw [pack,sum_product,sum_filter,sum_product]
  refine sum_congr rfl fun y _ => sum_congr rfl fun b _ => ?_
  by_cases h : IsCoprime y b <;> simp [h]

set_option maxHeartbeats 400000 in
theorem linked {n m d y b : ℤ} (hp : IsCoprime n m) :
    dispersionGate d y b n m ↔ d ∣ n-m ∧ IsCoprime y b ∧
      IsCoprime (b*n) (d*y) ∧ IsCoprime ((d*y)*m) b := by
  constructor
  · rintro ⟨hy,hb,hn,hm,_,hd⟩
    exact ⟨hd,hy,(hb.mul_right hy.symm).mul_left hn,
      (hb.symm.mul_left hy).mul_left hm.of_mul_right_right⟩
  rintro ⟨hd,hy,h₁,h₂⟩
  have h₃ : IsCoprime m d := by
    obtain ⟨k,hk⟩ := hd
    obtain ⟨u,v,h⟩ := hp
    refine ⟨u+v,u*k,?_⟩
    linear_combination h-u*hk
  exact ⟨hy,h₁.of_mul_left_left.of_mul_right_left,h₁.of_mul_left_right,
    h₃.mul_right h₂.of_mul_left_right,hp,hd⟩

set_option maxHeartbeats 1300000 in
theorem slice_trace (a d : ℤ) (M : ℝ) (V X K : Finset ℤ)
    (c : ℤ × ℤ → ℂ) (α : ℤ → ℂ) :
    e2Slice a d M {1} V (Physical.goodPairs X) K c α =
      ∑ i ∈ chain X d, α i.1*star (α i.2) * pairedTrace a d M c V K i := by
  classical
  rw [e2Slice,convolution_pair]
  simp only [sum_product,sum_singleton,one_mul,e2Column,mul_sum]
  rw [sum_comm (s := V) (t := V)]
  simp_rw [sum_comm (s := V) (t := Physical.goodPairs X)]
  rw [chain,sum_filter]
  apply sum_congr rfl
  intro i hi
  have hp := (mem_filter.mp hi).2.2
  by_cases hd : d ∣ i.1-i.2
  · rw [ite_eq_left hd,pairedTrace,pack_expand]
    simp only [mul_sum]
    refine sum_congr rfl fun y _ => sum_congr rfl fun b _ => sum_congr rfl fun h _ => ?_
    rw [linked hp]
    simp only [hd,true_and,rotor,twin,blade,mul_comm i.1 b,mul_comm i.2 (d*y)]
    by_cases hy : IsCoprime y b
    · by_cases hu : IsCoprime (b*i.1) (d*y)
      · by_cases hv : IsCoprime ((d*y)*i.2) b
        · simp only [hy,hu,hv,and_self,ite_true]
          ring
        simp [hy,hu,hv]
      simp [hy,hu]
    simp [hy]
  rw [ite_eq_right hd]
  apply sum_eq_zero
  intro y _
  apply sum_eq_zero
  intro b _
  apply sum_eq_zero
  intro h _
  simp only [linked hp,hd,false_and,ite_false,mul_zero]

set_option maxHeartbeats 400000 in
theorem rotor_bound {M D R : ℝ} {d : ℤ} {V K : Finset ℤ} {c : ℤ × ℤ → ℂ}
    (hd : 1 ≤ D) (hr : 1 ≤ R) (hlo : D ≤ (d:ℝ)) (hv : ∀ v ∈ V, central R v)
    (hc : ∀ i ∈ ({1}:Finset ℤ) ×ˢ V, ‖c i‖ ≤ 1)
    (p : Row) (hp : p ∈ pack V V K) : ‖rotor M c d p‖ ≤ 3/(D*R^2) := by
  have hy := hv _ (pack_mem hp).1
  have hb := hv _ (pack_mem hp).2.1
  have hy' : (0:ℝ) < p.1.1 := by linarith [hy.1]
  have hb' : (0:ℝ) < p.1.2 := by linarith [hb.1]
  have hd' : (0:ℝ) < d := by linarith
  have h₁ := hc (1,p.1.1) (mem_product.mpr ⟨mem_singleton_self _,(pack_mem hp).1⟩)
  have h₂ := hc (1,p.1.2) (mem_product.mpr ⟨mem_singleton_self _,(pack_mem hp).2.1⟩)
  simp only [rotor,norm_mul,norm_star,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hd',abs_of_pos hy',abs_of_pos hb']
  apply le_trans (b := 1/(D*R*R)*3)
  · apply mul_le_mul _ (packetHat_norm _) (norm_nonneg _) (by positivity)
    refine div_le_div₀ (by norm_num) ?_ (by positivity) ?_
    · exact (mul_le_of_le_one_right (norm_nonneg _) h₂).trans h₁
    exact mul_le_mul (mul_le_mul hlo hy.1 (by positivity) hd'.le) hb.1 (by positivity) (by positivity)
  exact le_of_eq (by ring)

set_option maxHeartbeats 700000 in
theorem overlap_eq {d y z b c U W h k a : ℤ} (N : ℝ) (hd : 0 < d)
    [NeZero (d*y*z).natAbs] [NeZero (b*c).natAbs] [NeZero d.natAbs]
    (hu : ∀ n : ℤ, blade (a*h) b (d*y) n * star (blade (a*k) c (d*z) n) =
      blade U 1 (d*y*z) n)
    (hw : ∀ n : ℤ, blade (a*h) (d*y) b n * star (blade (a*k) (d*z) c n) =
      blade W 1 (b*c) n) :
    overlap a d N ((y,b),h) ((z,c),k) =
    zhangPair d.natAbs (d*y*z).natAbs (b*c).natAbs (smoothBox N) (smoothBox N)
      (zhangBump N) (zhangBump N) U W := by
  classical
  rw [overlap,tile,sum_filter,sum_product,zhangPair]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have he : (j : ZMod d.natAbs) = (i : ZMod d.natAbs) ↔ d ∣ i-j := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub,Int.natAbs_of_nonneg hd.le]
  by_cases hij : d ∣ i-j
  · simp only [Prod.fst,Prod.snd,hij,he.mpr hij,if_true]
    rw [← blade_unit (m := d*y*z) U i,← blade_unit (m := b*c) W j,← hu,← hw]
    simp only [mass,twin,star_mul,Complex.ofReal_mul,zhangBump]
    ring
  · have hj : (j : ZMod d.natAbs) ≠ (i : ZMod d.natAbs) := fun h => hij (he.mp h)
    simp only [Prod.fst,Prod.snd,hij,hj,if_false]

set_option maxHeartbeats 400000 in
theorem overlap_kill {d y b h a : ℤ} (N : ℝ) (hc : ¬ IsCoprime b (d*y)) (t : Row) :
    overlap a d N ((y,b),h) t = 0 ∧ overlap a d N t ((y,b),h) = 0 := by
  have he (i : ℤ × ℤ) : twin a d ((y,b),h) i = 0 := by
    have hv : ¬ IsCoprime (b*i.1) (d*y) := fun h => hc h.of_mul_left_left
    simp only [twin,blade,ite_eq_right hv,zero_mul]
  simp only [overlap,he,star_zero,mul_zero,zero_mul,sum_const_zero,and_self]

def DoubleInput (η A : ℝ) : Prop :=
  ∀ {m n q : ℕ} [NeZero m] [NeZero n] [NeZero q],
    q ∣ m → Nat.Coprime q n → ∀ (b c : ℤ) {R : ℝ}, 2 ≤ R →
    ‖zhangPair q m n (smoothBox R) (smoothBox R) (zhangBump R) (zhangBump R) b c‖ ≤
      2*R / ((q*n:ℕ):ℝ) * ((n.divisors.card:ℝ) * (c.natAbs.gcd n:ℝ)) *
        (A * (m:ℝ)^η * (√(m:ℝ) + R*(b.natAbs.gcd m:ℝ)/m)) +
      A * ((q*n:ℕ):ℝ)^η * zhangK n c * ((2*R/m + A*(m:ℝ)^η) * zhangK m b)

set_option maxHeartbeats 2100000 in
theorem overlap_bill {d y b z c a : ℤ} {A η D R N T : ℝ}
    (hd : 1 ≤ D) (hr : 1 ≤ R) (hn : 2 ≤ N) (ht : 1 ≤ T)
    (ha : a ≠ 0) (hat : (a.natAbs:ℝ) ≤ T)
    (hd₁ : D ≤ (d:ℝ)) (hd₂ : (d:ℝ) ≤ 4*D)
    (hy : central R y) (hz : central R z) (hb : central R b) (hc : central R c)
    (hA : 0 < A) (hi : DoubleInput η A)
    (env : ∀ n : ℕ, (n:ℝ) ≤ 16*D*R^2 →
      (n.divisors.card:ℝ) ≤ T ∧ A*(n:ℝ)^η ≤ T)
    (h k : ℤ) :
    ‖overlap a d N ((y,b),h) ((z,c),k)‖ ≤ fee D R N T*charge d ((y,b),h) ((z,c),k) := by
  have h₀ : 0 ≤ fee D R N T*charge d ((y,b),h) ((z,c),k) := by
    apply mul_nonneg _ (charge_nonneg _ _ _)
    unfold fee
    positivity
  by_cases hu : IsCoprime b (d*y)
  · by_cases hv : IsCoprime c (d*z)
    · have hd' : 0 < d := by exact_mod_cast (show (0:ℝ) < d by linarith)
      have hy' := (central_natAbs (zero_lt_one.trans_le hr) hy).1
      have hz' := (central_natAbs (zero_lt_one.trans_le hr) hz).1
      have hb' := (central_natAbs (zero_lt_one.trans_le hr) hb).1
      have hc' := (central_natAbs (zero_lt_one.trans_le hr) hc).1
      have hy₀ : (0:ℝ) < y := by exact_mod_cast hy'
      have hb₀ : (0:ℝ) < b := by exact_mod_cast hb'
      have hd₀ : (0:ℝ) < d := by exact_mod_cast hd'
      have hz₀ : (0:ℝ) < z := by exact_mod_cast hz'
      have hc₀ : (0:ℝ) < c := by exact_mod_cast hc'
      let m := (d*y*z).natAbs
      let n := (b*c).natAbs
      let q := d.natAbs
      let _ : NeZero m := ⟨Int.natAbs_ne_zero.mpr (mul_pos (mul_pos hd' hy') hz').ne'⟩
      let _ : NeZero n := ⟨Int.natAbs_ne_zero.mpr (mul_pos hb' hc').ne'⟩
      let _ : NeZero q := ⟨Int.natAbs_ne_zero.mpr hd'.ne'⟩
      obtain ⟨U,W,hU,hW,hprices⟩ := paired_blades hd' hy' hz' hb' hc' hy.2 hz.2 hc.2 ha hu hv h k
      rw [overlap_eq N hd' hU hW]
      have hqm : q ∣ m := Int.natAbs_dvd_natAbs.mpr (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      have hqn : q.Coprime n := Int.isCoprime_iff_nat_coprime.mp
        (hu.of_mul_right_left.symm.mul_right hv.of_mul_right_left.symm)
      have hme : (m:ℝ) = (d:ℝ)*y*z := by
        simp only [m,Int.natAbs_mul,Nat.cast_mul,Nat.cast_natAbs,Int.cast_abs,
          abs_of_pos hd₀,abs_of_pos hy₀,abs_of_pos hz₀]
      have hne : (n:ℝ) = (b:ℝ)*c := by
        simp only [n,Int.natAbs_mul,Nat.cast_mul,Nat.cast_natAbs,Int.cast_abs,
          abs_of_pos hb₀,abs_of_pos hc₀]
      have hLe : ((q*n:ℕ):ℝ) = (d:ℝ)*b*c := by
        rw [Nat.cast_mul,hne]
        simp only [q,Nat.cast_natAbs,Int.cast_abs,abs_of_pos hd₀,mul_assoc]
      have hm : D*R^2 ≤ (m:ℝ) := by
        rw [hme,sq,← mul_assoc]
        exact mul_le_mul (mul_le_mul hd₁ hy.1 (by positivity) hd₀.le) hz.1
          (by positivity) (by positivity)
      have hL : D*R^2 ≤ ((q*n:ℕ):ℝ) := by
        rw [hLe,sq,← mul_assoc]
        exact mul_le_mul (mul_le_mul hd₁ hb.1 (by positivity) hd₀.le) hc.1
          (by positivity) (by positivity)
      have hm' : (m:ℝ) ≤ 16*D*R^2 := by
        rw [hme]
        exact (mul_le_mul (mul_le_mul hd₂ hy.2 hy₀.le (by positivity)) hz.2
          hz₀.le (by positivity)).trans_eq (by ring)
      have hL' : ((q*n:ℕ):ℝ) ≤ 16*D*R^2 := by
        rw [hLe]
        exact (mul_le_mul (mul_le_mul hd₂ hb.2 hb₀.le (by positivity)) hc.2
          hc₀.le (by positivity)).trans_eq (by ring)
      have hn' : (n:ℝ) ≤ 4*R^2 := by
        rw [hne]
        exact (mul_le_mul hb.2 hc.2 hc₀.le (by positivity)).trans_eq (by ring)
      have hn'' : (n:ℝ) ≤ 16*D*R^2 := hn'.trans
        (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
      have hcharge := charge_nonneg d ((y,b),h) ((z,c),k)
      dsimp only at hprices
      have h₁ := hprices.1.trans (show 2*(a.natAbs:ℝ)^2*R*charge d ((y,b),h) ((z,c),k) ≤
          2*T^2*R*charge d ((y,b),h) ((z,c),k) by gcongr)
      have h₂ := hprices.2.1.trans (show 8*(a.natAbs:ℝ)^3*R^3*charge d ((y,b),h) ((z,c),k) ≤
          8*T^3*R^3*charge d ((y,b),h) ((z,c),k) by gcongr)
      have h₃ := hprices.2.2.trans (show (a.natAbs:ℝ)^3*charge d ((y,b),h) ((z,c),k) ≤
          T^3*charge d ((y,b),h) ((z,c),k) by gcongr)
      apply (hi hqm hqn U W hn).trans
      exact fee_bound hd hr (by linarith : 1 ≤ N) ht hL hm hm' (Nat.cast_nonneg _) hn'
        (by positivity) (env m hm').2 (by positivity) (env _ hL').2
        (Nat.cast_nonneg _) (env n hn'').1 (Nat.cast_nonneg _) (env m hm').1
        (gg_nonneg _ _) (gg_nonneg _ _) hcharge h₁ h₂ h₃
    rw [(overlap_kill (a := a) (h := k) N hv _).2,norm_zero]
    exact h₀
  rw [(overlap_kill (a := a) (h := h) N hu _).1,norm_zero]
  exact h₀

theorem cad {ι : Type*} (I : Finset ι) (F : ι → ℂ) :
    ‖∑ i ∈ I, F i‖^2 ≤ (I.card:ℝ)*∑ i ∈ I, ‖F i‖^2 := by
  have h := sum_mul_sq_le_sq_mul_sq I (fun _ => (1:ℝ)) (fun i => ‖F i‖)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans h

set_option maxHeartbeats 1300000 in
theorem slice_energy {N D R T M : ℝ} {d : ℤ} {V K X : Finset ℤ}
    {c : ℤ × ℤ → ℂ} {α : ℤ → ℂ}
    (hn : 2 ≤ N) (hd : 1 ≤ D) (hr : 1 ≤ R) (ht : 1 ≤ T)
    (hlo : D ≤ (d:ℝ)) (hu : D ≤ N)
    (hv : ∀ v ∈ V, central R v) (hx : ∀ n ∈ X, central N n)
    (hc : ∀ i ∈ ({1}:Finset ℤ) ×ˢ V, ‖c i‖ ≤ 1)
    (hα : ∀ n ∈ X, ‖α n‖ ≤ T) (a : ℤ) :
    ‖e2Slice a d M {1} V (Physical.goodPairs X) K c α‖^2 ≤
      (32*N^2/D)*T^4 * ((3/(D*R^2))^2 *
        ∑ p ∈ pack V V K, ∑ t ∈ pack V V K, ‖overlap a d N p t‖) := by
  have hn' : 0 < N := by linarith
  have hf {i : ℤ × ℤ} (hi : i ∈ chain X d) : i.1 ∈ X ∧ i.2 ∈ X :=
    mem_product.mp (mem_filter.mp (mem_filter.mp hi).1).1
  have hs : chain X d ⊆ tile N d := fun _ h => mem_filter.mpr
    ⟨mem_product.mpr ⟨central_mem hn' (hx _ (hf h).1),central_mem hn' (hx _ (hf h).2)⟩,
      (mem_filter.mp h).2⟩
  let W := fun i => pairedTrace a d M c V K i
  have hs' : ((chain X d).card:ℝ) ≤ 32*N^2/D :=
    (Nat.cast_le.mpr (card_le_card hs)).trans (tile_card hn hd hlo hu)
  have he : (∑ i ∈ chain X d, ‖α i.1*star (α i.2)*W i‖^2) ≤
        T^4 * ∑ i ∈ tile N d, mass N i*‖W i‖^2 := by
    rw [mul_sum]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ =>
      mul_nonneg (by positivity) (mul_nonneg
        (mul_nonneg (bump_bounds _).1 (bump_bounds _).1) (sq_nonneg _))))
    apply sum_le_sum
    intro i hi
    have he : mass N i = 1 := by
      rw [mass,central_one hn' (hx _ (hf hi).1),central_one hn' (hx _ (hf hi).2),one_mul]
    change ‖α i.1*star (α i.2)*W i‖^2 ≤ T^4*(mass N i*‖W i‖^2)
    rw [he,one_mul,norm_mul,norm_mul,norm_star,mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact (pow_le_pow_left₀ (by positivity)
      (mul_le_mul (hα _ (hf hi).1) (hα _ (hf hi).2) (norm_nonneg _) (by positivity)) 2).trans_eq
      (by ring)
  rw [slice_trace]
  apply (cad _ _).trans
  apply (mul_le_mul hs' he (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (gram (tile N d) (pack V V K) (mass N) (twin a d) (rotor M c d)
      (rotor_bound hd hr hlo hv hc)) (by positivity)

set_option maxHeartbeats 1300000 in
theorem energy {N D R T H M A η : ℝ} {J V K X : Finset ℤ}
    {c : ℤ → ℤ × ℤ → ℂ} {α : ℤ → ℂ} {a : ℤ}
    (g : Grid D R R H T J V V K)
    (hn : 2 ≤ N) (hu : D ≤ N) (ha : a ≠ 0) (hat : (a.natAbs:ℝ) ≤ T)
    (hA : 0 < A) (hi : DoubleInput η A)
    (env : ∀ n : ℕ, (n:ℝ) ≤ 16*D*R^2 →
      (n.divisors.card:ℝ) ≤ T ∧ A*(n:ℝ)^η ≤ T)
    (hx : ∀ n ∈ X, central N n)
    (hc : ∀ d ∈ J, ∀ i ∈ ({1}:Finset ℤ) ×ˢ V, ‖c d i‖ ≤ 1)
    (hα : ∀ n ∈ X, ‖α n‖ ≤ T) :
    ‖smallE2 a M J {1} V (Physical.goodPairs X) K (fun _ => 1) c α‖^2 ≤
      128*N^2*T^4 * ((3/(D*R^2))^2 *
        (32*D*R*R*H*T^2*(32*N^2/D) + 256*D*R^2*R^2*H^2*T^5*fee D R N T)) := by
  have hd := g.hd
  have hr := g.hr
  have ht := g.ht
  have hD : 0 < D := by linarith
  have hf : 0 ≤ fee D R N T := by unfold fee; positivity
  have hj : (J.card:ℝ) ≤ 4*D := by
    apply (Nat.cast_le.mpr (card_le_card g.hj)).trans
    rw [pos_card]
    exact Nat.floor_le (by positivity)
  have ho (d : ℤ) (hd' : d ∈ J) (p : Row) (hp : p ∈ pack V V K)
      (t : Row) (ht' : t ∈ pack V V K) (_hne : delta p t ≠ 0) :
      ‖overlap a d N p t‖ ≤ fee D R N T * charge d p t := by
    obtain ⟨⟨y,b⟩,h⟩ := p
    obtain ⟨⟨z,c⟩,k⟩ := t
    exact overlap_bill hd hr hn ht ha hat (g.hlo d hd') (g.modulus d hd').2
      (g.hy _ (pack_mem hp).1) (g.hy _ (pack_mem ht').1)
      (g.hv _ (pack_mem hp).2.1) (g.hv _ (pack_mem ht').2.1) hA hi env h k
  have hw := g.count (F := fun d p t => ‖overlap a d N p t‖)
    (show 0 ≤ 32*N^2/D by positivity) hf (fun d h p _ t _ _ =>
      overlap_diag hn hd (g.hlo d h) hu a p t) ho
  simp only [smallE2,one_mul]
  apply (cad _ _).trans
  apply (mul_le_mul hj
    (sum_le_sum fun d h => slice_energy (K := K) (M := M) hn hd hr ht (g.hlo d h)
      hu g.hy hx (hc d h) hα a) (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans
  simp only [← mul_sum]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hw (sq_nonneg _)) (by positivity))
  rw [← mul_assoc,← mul_assoc (4*D)]
  apply le_of_eq
  congr 1
  field_simp
  ring

set_option maxHeartbeats 700000 in
theorem crude {x ε D R M : ℝ} (hx : 64 ≤ x) (he' : ε ≤ 1/1000)
    (hm : 1 ≤ M) (hd : 1 ≤ D) (hr : 1 ≤ R) (hdr : D*R ≤ x^(11/21+ε/10)) :
    let H := 16*D*R^2*x^(ε/100)/M
    D*R ≤ x ∧ 16*D*R^2 ≤ x^8 ∧ 8*(H+1)*R*R ≤ x^8 := by
  intro H
  have hx₁ : 1 ≤ x := by linarith
  have hx₀ : 0 < x := by linarith
  have h₁ : D*R ≤ x :=
    hdr.trans ((Real.rpow_le_rpow_of_exponent_le hx₁ (show 11/21+ε/10 ≤ 1 by linarith)).trans_eq
      (Real.rpow_one _))
  have h₂ : R ≤ x := (le_mul_of_one_le_left (by positivity) hd).trans h₁
  have h₃ : x^(ε/100) ≤ x :=
    (Real.rpow_le_rpow_of_exponent_le hx₁ (show ε/100 ≤ 1 by linarith)).trans_eq (Real.rpow_one _)
  have h₄ : 16*D*R^2 ≤ x^3 := by
    rw [show 16*D*R^2 = 16*(D*R)*R by ring,show x^3 = x*x*x by ring]
    have : 16 ≤ x := by linarith
    exact mul_le_mul (mul_le_mul this h₁ (by positivity) (by positivity)) h₂
      (by positivity) (by positivity)
  have h₅ : H ≤ x^4 := by
    apply (div_le_self (by positivity) hm).trans
    exact (mul_le_mul h₄ h₃ (by positivity) (by positivity)).trans_eq (by ring)
  have h₆ : H+1 ≤ 2*x^4 := by linarith only [h₅,one_le_pow₀ hx₁ (n := 4)]
  refine ⟨h₁,h₄.trans (pow_le_pow_right₀ hx₁ (by decide : 3 ≤ 8)),?_⟩
  have hp : 16 ≤ x^2 := (show 16 ≤ x by linarith).trans (le_self_pow₀ hx₁ (by decide))
  calc
    _ ≤ 8*(2*x^4)*x*x := by gcongr
    _ = 16*x^6 := by ring
    _ ≤ x^2*x^6 := mul_le_mul_of_nonneg_right hp (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 700000 in
theorem tail_cost {x ε M N R D T C : ℝ} {J V X : Finset ℤ}
    (hx : 64 ≤ x) (he' : ε ≤ 1/1000) (hC : 0 < C)
    (hm : 1 ≤ M) (hn : 1 ≤ N) (hd : 1 ≤ D) (hr : 1 ≤ R)
    (ht : 1 ≤ T) (ht' : T ≤ x) (hdr : D*R ≤ x)
    (hj : J ⊆ positives (4*D)) (hv : ∀ v ∈ V, central R v) (hx' : ∀ n ∈ X, central N n) :
    D*(J.card*((( ({1}:Finset ℤ) ×ˢ V).card:ℝ)^2)*(Physical.goodPairs X).card*T^4*(C/x^(10:ℝ))) ≤
      64*C*(M*N^2)/x^(ε/100/4) := by
  have hx₁ : 1 ≤ x := by linarith
  have hx₀ : 0 < x := by linarith
  have h₁ : (J.card:ℝ) ≤ 4*D := by
    apply (Nat.cast_le.mpr (card_le_card hj)).trans
    rw [pos_card]
    exact Nat.floor_le (by positivity)
  have h₂ : ((({1}:Finset ℤ) ×ˢ V).card:ℝ) ≤ 2*R := by
    rw [card_product,card_singleton,one_mul]
    exact central_card (by positivity) hv
  have h₃ : ((Physical.goodPairs X).card:ℝ) ≤ (2*N)^2 := by
    apply (Nat.cast_le.mpr (card_le_card (show Physical.goodPairs X ⊆ X ×ˢ X
      from filter_subset _ _))).trans
    rw [card_product,Nat.cast_mul,← sq]
    exact pow_le_pow_left₀ (by positivity) (central_card (by positivity) hx') 2
  have h₄ : x^(ε/100/4) ≤ x^4 := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hx₁
    push_cast
    linarith
  calc
    _ ≤ D*((4*D)*(2*R)^2*(2*N)^2*x^4*(C/x^(10:ℝ))) := by gcongr
    _ = 64*C*N^2*(D*R)^2*x^4/(x^10) := by norm_num; ring
    _ ≤ 64*C*N^2*x^2*x^4/(x^10) := by gcongr
    _ = 64*C*(1*N^2)/x^4 := by field_simp
    _ ≤ _ := by gcongr

set_option maxHeartbeats 700000 in
theorem pack_width {M D R X : ℝ} {d y b : ℤ}
    (hm : 0 < M) (hd : 0 < D) (hr : 0 < R)
    (_hd₀ : 0 < d) (hd₁ : (d:ℝ) ≤ 4*D)
    (hy : central R y) (hb : central R b) (hX : 0 ≤ X) :
    ((d*y*b:ℤ):ℝ) ≤ 16*D*R^2 ∧
    ((d*y*b:ℤ):ℝ)*X ≤ ((⌊16*D*R^2*X/M⌋₊:ℝ)+1)*M := by
  have hy₀ := hr.trans_le hy.1
  have hb₀ := hr.trans_le hb.1
  have h₁ : ((d*y*b:ℤ):ℝ) ≤ 16*D*R^2 := by
    push_cast
    exact (mul_le_mul (mul_le_mul hd₁ hy.2 hy₀.le (by positivity)) hb.2
      hb₀.le (by positivity)).trans_eq (by ring)
  exact ⟨h₁,(mul_le_mul_of_nonneg_right h₁ hX).trans
    ((div_le_iff₀ hm).mp (Nat.lt_floor_add_one _).le)⟩

def CenteredSaving (a : ℤ) (ε : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
    ∀ {M N R D : ℝ} {J V X : Finset ℤ} {c : ℤ → ℤ × ℤ → ℂ} {α : ℤ → ℂ},
      M*N = x → 1 ≤ M → 1 ≤ N → 1 ≤ D → 1 ≤ R →
      D*x^(ε/2) ≤ N → N*D ≤ x^(1-5*ε) →
      x^(1/2-3*ε/4) ≤ D*R → D*R ≤ x^(11/21+ε/10) → R^12*D^7 ≤ x^(4-18*ε) →
      J ⊆ positives (4*D) → (∀ d ∈ J, D ≤ (d:ℝ)) → (∀ r ∈ V, central R r) →
      (∀ n ∈ X, central N n) →
      (∀ d ∈ J, ∀ z ∈ ({1}:Finset ℤ) ×ˢ V, ‖c d z‖ ≤ 1) →
      (∀ n ∈ X, ‖α n‖ ≤ x^(ε/100/32)) →
      D*‖centeredBlock a M J {1} V (Physical.goodPairs X) (fun _ => 1) c α‖ ≤
        C*(M*N^2)/x^(ε/100/4)

set_option maxHeartbeats 2100000 in
theorem centered_saving {a : ℤ} (ha : a ≠ 0) {ε : ℝ} (he : 0 < ε)
    (he' : ε ≤ 1/1000) : CenteredSaving a ε := by
  obtain ⟨A,hA,hi⟩ := zhang_double_weil (by positivity : 0 < ε/16000)
  obtain ⟨C,hC,hc⟩ := centeredBlock_error (by positivity : 0 < ε/100) 10
  refine ⟨64*C+1,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (64:ℝ), bill_save he he',
    mixed_divisors (by positivity : 0 < 32*(ε/1000)),
    (tendsto_rpow_atTop (by positivity : 0 < ε/2)).eventually (eventually_ge_atTop (2:ℝ)),
    (tendsto_rpow_atTop (by positivity : 0 < ε/2000)).eventually (eventually_ge_atTop A),
    (tendsto_rpow_atTop (by positivity : 0 < ε/1000)).eventually (eventually_ge_atTop (a.natAbs:ℝ))]
    with x hx hsave hτ hx₂ hA' ha'
  rw [show 32*(ε/1000)/32 = ε/1000 by ring] at hτ
  intro M N R D J V X c α hmn hm hn hd hr hdn hnd hl hu hs hj hd' hv hX hw hα
  let T := x^(ε/1000)
  let H := 16*D*R^2*x^(ε/100)/M
  let K := (Icc (-(⌊H⌋₊:ℤ)) (⌊H⌋₊:ℤ)).erase 0
  have hx₁ : 1 ≤ x := by linarith
  have hx₀ : 0 < x := by linarith
  have ht : 1 ≤ T := Real.one_le_rpow hx₁ (by positivity)
  have ht' : T ≤ x :=
    (Real.rpow_le_rpow_of_exponent_le hx₁ (show ε/1000 ≤ 1 by linarith)).trans_eq
      (Real.rpow_one _)
  have hH : 0 ≤ H := by unfold H; positivity
  have hN : 2 ≤ N := le_trans (hx₂.trans (le_mul_of_one_le_left (by positivity) hd)) hdn
  have hD : D ≤ N := (le_mul_of_one_le_right (by positivity) (by linarith : 1 ≤ x^(ε/2))).trans hdn
  obtain ⟨hdr,hcut,hlarge⟩ := crude hx he' hm hd hr hu
  have htau (n : ℕ) (h : (n:ℝ) ≤ x^8) : (n.divisors.card:ℝ) ≤ T := by
    rcases n.eq_zero_or_pos with h₀|h₀
    · subst n
      rw [Nat.divisors_zero,card_empty,Nat.cast_zero]
      positivity
    exact hτ n h₀ h
  have env (n : ℕ) (h : (n:ℝ) ≤ 16*D*R^2) :
      (n.divisors.card:ℝ) ≤ T ∧ A*(n:ℝ)^(ε/16000) ≤ T := by
    refine ⟨htau n (h.trans hcut),?_⟩
    apply (mul_le_mul hA' (Real.rpow_le_rpow (Nat.cast_nonneg n)
      (h.trans hcut) (by positivity : 0 ≤ ε/16000)) (by positivity) (by positivity)).trans_eq
    rw [← Real.rpow_natCast_mul hx₀.le,← Real.rpow_add hx₀]
    unfold T
    push_cast
    ring_nf
  have g : Grid D R R H T J V V K := by
    refine ⟨hd,hr,hr,hH,ht,hj,hd',hv,hv,?_,fun n h => htau n (h.trans hlarge)⟩
    intro k hk
    obtain ⟨h₁,h₂⟩ := mem_erase.mp hk
    have hk' : |k| ≤ (⌊H⌋₊:ℤ) := abs_le.mpr (mem_Icc.mp h₂)
    refine ⟨h₁,?_⟩
    apply le_trans _ (Nat.floor_le hH)
    rw [Nat.cast_natAbs]
    exact_mod_cast hk'
  have hα' : ∀ n ∈ X, ‖α n‖ ≤ T := fun n h => (hα n h).trans
    (Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith : ε/100/32 ≤ ε/1000))
  let U := smallE2 a M J {1} V (Physical.goodPairs X) K (fun _ => 1) c α
  have hU : D*‖U‖ ≤ N^2/x^(ε/5) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    have h := energy (M := M) g hN hD ha ha' hA (show DoubleInput (ε/16000) A from hi)
      env hX hw hα'
    exact (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans
      (hsave hmn hm hn hd hr hdn hnd hl hu hs)
  have htr (z : ℤ × ℤ) (hz : z ∈ ({1}:Finset ℤ) ×ˢ V) : central R (z.1*z.2) := by
    rw [mem_singleton.mp (mem_product.mp hz).1,one_mul]
    exact hv _ (mem_product.mp hz).2
  have hz : ∀ z ∈ ({1}:Finset ℤ) ×ˢ V, 0 < z.1*z.2 :=
    fun z h => (central_natAbs (zero_lt_one.trans_le hr) (htr z h)).1
  have hscale (d : ℤ) (hdj : d ∈ J) (z : ℤ × ℤ) (h : z ∈ ({1}:Finset ℤ) ×ˢ V)
      (w : ℤ × ℤ) (h' : w ∈ ({1}:Finset ℤ) ×ˢ V) :
      ((d*(z.1*z.2)*(w.1*w.2):ℤ):ℝ) ≤ x^8 ∧
      ((d*(z.1*z.2)*(w.1*w.2):ℤ):ℝ)*x^(ε/100) ≤ ((⌊H⌋₊:ℝ)+1)*M := by
    have t := pack_width (zero_lt_one.trans_le hm) (zero_lt_one.trans_le hd)
      (zero_lt_one.trans_le hr) (g.modulus d hdj).1 (g.modulus d hdj).2
      (htr z h) (htr w h') (show 0 ≤ x^(ε/100) by positivity)
    exact ⟨t.1.trans hcut,t.2⟩
  have hw' (d : ℤ) (h : d ∈ J) (i : ℤ × ℤ) (hi : i ∈ ({1}:Finset ℤ) ×ˢ V) :=
    (hw d h i hi).trans ht
  have hp (t : ℤ × ℤ) (h : t ∈ Physical.goodPairs X) : ‖α t.1‖ ≤ T ∧ ‖α t.2‖ ≤ T :=
    ⟨hα' _ (mem_product.mp (mem_filter.mp h).1).1,hα' _ (mem_product.mp (mem_filter.mp h).1).2⟩
  let F := centeredBlock a M J {1} V (Physical.goodPairs X) (fun _ => 1) c α
  have herr : D*‖F-(M:ℂ)*U‖ ≤ 64*C*(M*N^2)/x^(ε/100/4) := by
    have h := hc (b := fun _ => 1) hx₁ hm (zero_lt_one.trans_le ht)
      (fun d h => (g.modulus d h).1) hz hscale (by simp) hw' hp a
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans
      (tail_cost hx he' hC hm hn hd hr ht ht' hdr hj hv hX)
  have hmain : D*‖(M:ℂ)*U‖ ≤ M*N^2/x^(ε/100/4) := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans_le hm),
      mul_left_comm]
    apply (mul_le_mul_of_nonneg_left hU (zero_le_one.trans hm)).trans
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith))
  calc
    _ ≤ D*(‖F-(M:ℂ)*U‖+‖(M:ℂ)*U‖) :=
      mul_le_mul_of_nonneg_left (norm_le_norm_sub_add F _) (by positivity)
    _ ≤ 64*C*(M*N^2)/x^(ε/100/4) + M*N^2/x^(ε/100/4) := by
      rw [mul_add]
      exact add_le_add herr hmain
    _ = _ := by ring

end
end MaynardReduction.FactorRow.SmallRow.Zhang
