import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.RatioRanges

namespace MaynardReduction
namespace FactorRow
open Finset Real

theorem gcd_product (z u v : ℤ) :
    (Int.gcd z (u*v):ℤ) ∣ (Int.gcd z u:ℤ)*(Int.gcd z v:ℤ) := by
  rw [Int.gcd_eq_gcd_ab z u,Int.gcd_eq_gcd_ab z v]
  let a := Int.gcdA z u
  let b := Int.gcdB z u
  let c := Int.gcdA z v
  let d := Int.gcdB z v
  change _ ∣ (z*a+u*b)*(z*c+v*d)
  rw [show (z*a+u*b)*(z*c+v*d) = z*(a*(z*c+v*d)+u*b*c)+(u*v)*(b*d) by ring]
  exact dvd_add (dvd_mul_of_dvd_left (Int.gcd_dvd_left _ _) _)
    (dvd_mul_of_dvd_left (Int.gcd_dvd_right _ _) _)

theorem gcd_split {z h v u : ℤ} (hz : z ∣ h*v) (hu : z ∣ u) :
    z ∣ (Int.gcd h u:ℤ)*(Int.gcd v u:ℤ) := by
  have he : z ∣ (Int.gcd u (h*v):ℤ) := by
    rw [Int.gcd_eq_gcd_ab]
    exact dvd_add (dvd_mul_of_dvd_left hu _) (dvd_mul_of_dvd_left hz _)
  have h := he.trans (gcd_product u h v)
  simpa only [Int.gcd,Nat.gcd_comm u.natAbs] using h

theorem phase_factor {h k m u v z a : ℤ} (hu : IsCoprime u (k*m))
    (hz : u ∣ z-a*(h*k*m*v)) :
    (Int.gcd z u:ℤ) ∣ (Int.gcd (a*h) u:ℤ)*(Int.gcd v u:ℤ) := by
  have hd := Int.gcd_dvd_right z u
  apply gcd_split _ hd
  have h₁ := hu.of_isCoprime_of_dvd_left hd
  apply h₁.dvd_of_dvd_mul_left
  rw [show k*m*(a*h*v) = a*(h*k*m*v) by ring]
  exact (dvd_sub_right (Int.gcd_dvd_left z u)).mp (hd.trans hz)

theorem phase_divisors {b : FactorRow} (hb : b.Admissible) (a : ℤ) (h : Node) :
    content (phase a b h,b.st.1) ∣
      Int.gcd (a*h.1) b.u * Int.gcd (a*h.2) b.v * (Int.gcd b.u b.v)^2 := by
  have hcop : IsCoprime (b.u*b.v) (b.n*b.m) := hb.cop
  have huv := hcop.of_mul_left_left.of_mul_right_right
  have hvu := hcop.of_mul_left_right.of_mul_right_left
  obtain ⟨hk,hj⟩ := st_cop hb.cop
  have h₁ : IsCoprime b.u b.k := hk.add_mul_left_left b.q
  have h₂ : IsCoprime b.v b.j := hj.add_mul_left_left b.q
  have hu := phase_factor (a := a) (h := h.1) (v := b.v) (z := phase a b h)
    (h₁.mul_right huv) (by refine ⟨-(a*h.2*b.j*b.n),?_⟩; unfold phase; ring)
  have hv := phase_factor (a := -a) (h := h.2) (v := b.u) (z := phase a b h)
    (h₂.mul_right hvu) (by refine ⟨a*h.1*b.k*b.m,?_⟩; unfold phase; ring)
  rw [neg_mul,show Int.gcd (-(a*h.2)) b.v = Int.gcd (a*h.2) b.v by simp [Int.gcd]] at hv
  have hh := (gcd_product (phase a b h) b.u b.v).trans (mul_dvd_mul hu hv)
  rw [show Int.gcd b.v b.u = Int.gcd b.u b.v by exact Nat.gcd_comm _ _] at hh
  apply Int.natCast_dvd_natCast.mp
  simp only [content,st,Nat.cast_mul,Nat.cast_pow]
  convert hh using 1
  ring

theorem phase_charge {b : FactorRow} (hb : b.Admissible) {a : ℤ} (ha : a ≠ 0)
    (h : Node) :
    √(content (phase a b h,b.st.1):ℝ) ≤
      a.natAbs*(Int.gcd b.u b.v:ℝ)*Int.gcd h.1 b.u*Int.gcd h.2 b.v := by
  have h₁ := Int.natAbs_pos.mpr hb.u.ne'
  have h₂ := Int.natAbs_pos.mpr hb.v.ne'
  have hx : 0 < Int.gcd (a*h.1) b.u := Nat.gcd_pos_of_pos_right _ h₁
  have hy : 0 < Int.gcd (a*h.2) b.v := Nat.gcd_pos_of_pos_right _ h₂
  have hz : 0 < Int.gcd b.u b.v := Nat.gcd_pos_of_pos_left _ h₁
  have hw := Nat.le_of_dvd (by positivity) (phase_divisors hb a h)
  have aux {v : ℤ} (hv : 0 < v.natAbs) (k : ℤ) :
      Int.gcd (a*k) v ≤ a.natAbs * (Int.gcd k v)^2 := by
    simp only [Int.gcd,Int.natAbs_mul,Nat.gcd_comm _ v.natAbs]
    apply (gcd_scale _ _ _ (Int.natAbs_pos.mpr ha) hv).trans
    exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  have he := hw.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (aux h₁ h.1) (aux h₂ h.2)))
  apply (Nat.cast_le (α := ℝ)).mpr he |>.trans
  push_cast
  exact le_of_eq (by ring)

theorem positive_gcd_sum {U : ℝ} {m : ℤ} (hm : 0 < m) :
    ∑ l ∈ positives U, (Int.gcd l m:ℝ) ≤ (m.natAbs.divisors.card:ℝ)*⌊U⌋₊ := by
  let g := fun l : ℤ => Int.gcd l m
  have hmem : ∀ l ∈ positives U, g l ∈ m.natAbs.divisors :=
    fun _ _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,Int.natAbs_ne_zero.mpr hm.ne'⟩
  rw [← sum_fiberwise_of_maps_to hmem,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro d hd
  let S := (positives U).filter fun l => g l = d
  have he (l : ℤ) (hl : l ∈ S) : l.natAbs/d*d = l.natAbs := by
    rw [← (mem_filter.mp hl).2]
    exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hc : S.card ≤ (Icc 1 (⌊U⌋₊/d)).card := by
    apply card_le_card_of_injOn fun l => l.natAbs/d
    · intro l hl
      obtain ⟨ha,hb⟩ := mem_Icc.mp (mem_filter.mp hl).1
      apply mem_Icc.mpr
      refine ⟨Nat.one_le_iff_ne_zero.mpr ?_,Nat.div_le_div_right (by omega)⟩
      intro h
      change l.natAbs/d = 0 at h
      have := he l hl
      rw [h,zero_mul] at this
      omega
    intro a ha b hb h
    have ha' := (mem_Icc.mp (mem_filter.mp ha).1).1
    have hb' := (mem_Icc.mp (mem_filter.mp hb).1).1
    have hh := (he a ha).symm.trans ((congrArg (· * d) h).trans (he b hb))
    omega
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hc
  apply le_trans (b := ∑ _l ∈ S, (d:ℝ))
  · exact le_of_eq (sum_congr rfl (fun _ hl => congrArg Nat.cast (mem_filter.mp hl).2))
  rw [sum_const,nsmul_eq_mul,← Nat.cast_mul]
  exact Nat.cast_le.mpr ((Nat.mul_le_mul_right d hc).trans (Nat.div_mul_le_self _ _))

theorem signed_gcd_sum {U : ℝ} {m : ℤ} (hm : 0 < m) {H : Finset ℤ} (hh : H ⊆ signed U) :
    ∑ l ∈ H, (Int.gcd l m:ℝ) ≤ (m.natAbs.divisors.card:ℝ)*(signed U).card := by
  have ht := positive_gcd_sum (U := U) hm
  apply (sum_le_sum_of_subset_of_nonneg hh (fun _ _ _ => Nat.cast_nonneg _)).trans
  rw [signed_card,signed,sum_union]
  · rw [sum_image (fun _ _ _ _ he => neg_injective he)]
    simp only [Int.gcd,Int.natAbs_neg,Nat.cast_mul,Nat.cast_ofNat] at *
    linarith only [ht]
  apply disjoint_left.mpr
  intro x hx h
  obtain ⟨z,hz,rfl⟩ := mem_image.mp h
  have h1 := (mem_Icc.mp hx).1
  have h2 := (mem_Icc.mp hz).1
  omega

theorem charge_row {U D : ℝ} {b : FactorRow} (hb : b.Admissible) {a : ℤ} (ha : a ≠ 0)
    {H : Finset ℤ} (hh : H ⊆ signed U)
    (hu : (b.u.natAbs.divisors.card:ℝ) ≤ D) (hv : (b.v.natAbs.divisors.card:ℝ) ≤ D) :
    ∑ h ∈ H ×ˢ H, √(content (phase a b h,b.st.1):ℝ) ≤
      a.natAbs*(Int.gcd b.u b.v:ℝ)*(D*(signed U).card)^2 := by
  have hd : 0 ≤ D := (Nat.cast_nonneg _).trans hu
  apply (sum_le_sum fun h _ => phase_charge hb ha h).trans
  rw [sum_product]
  simp only [← mul_sum,← sum_mul]
  have h₁ := (signed_gcd_sum hb.u hh).trans (mul_le_mul_of_nonneg_right hu (by positivity))
  have h₂ := (signed_gcd_sum hb.v hh).trans (mul_le_mul_of_nonneg_right hv (by positivity))
  rw [sq,← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by positivity)) h₂
    (sum_nonneg (fun _ _ => Nat.cast_nonneg _)) (by positivity)

end FactorRow
end MaynardReduction
