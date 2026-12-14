import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.ChargedRows

namespace MaynardReduction
namespace FactorRow
open Finset Real

noncomputable def chargedMass (L : Finset ℤ) (S : Finset FactorRow) (W : ℝ) (g : Kernel) :=
  ∑ l ∈ L, ∑ p ∈ S.image st, tax W l p*‖g l p‖^2

variable {L H K Q : Finset ℤ} {S : Finset FactorRow} {a : ℤ}
    {W U Y : ℝ} {D : ℕ} {w : Weight}

theorem tax_nonneg (hW : 0 ≤ W) (l : ℤ) (p : Node) : 0 ≤ tax W l p :=
  le_min hW (Real.sqrt_nonneg _)

theorem charged_cs (hW : 0 ≤ W) (hw : Bounded S H w)
    (hm : ∀ p ∈ S.image st, (groupRows S p).card ≤ D) :
    chargedMass L S W (coeff S H a w) ≤
      D * ∑ l ∈ L, ∑ b ∈ S, tax W l b.st*((choices H a l b).card:ℝ)^2 := by
  unfold chargedMass
  rw [mul_sum]
  apply sum_le_sum
  intro l _
  have hf : ∑ p ∈ S.image st, ∑ b ∈ groupRows S p, tax W l b.st*((choices H a l b).card:ℝ)^2 =
      ∑ b ∈ S, tax W l b.st*((choices H a l b).card:ℝ)^2 :=
    sum_fiberwise_of_maps_to (fun _ => mem_image_of_mem _) _
  rw [← hf,mul_sum]
  apply sum_le_sum
  intro p hp
  let A := groupRows S p
  have hc := sum_mul_sq_le_sq_mul_sq A
    (fun _ => (1:ℝ)) (fun b => ((choices H a l b).card:ℝ))
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hc
  have he := coeff_le hw a l p
  rw [Nat.cast_sum] at he
  have hq := (pow_le_pow_left₀ (norm_nonneg _) he 2).trans hc
  have hx : (∑ b ∈ A, tax W l b.st*((choices H a l b).card:ℝ)^2) =
      tax W l p * ∑ b ∈ A, ((choices H a l b).card:ℝ)^2 := by
    rw [mul_sum]
    exact sum_congr rfl (fun b hb => by rw [(mem_filter.mp hb).2])
  change _ ≤ (D:ℝ)*(∑ b ∈ A, _)
  rw [hx,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hq.trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hm p hp)) (sum_nonneg fun _ _ => sq_nonneg _)))
    (tax_nonneg hW _ _)

theorem charged_count (hW : 0 ≤ W) (ha : a ≠ 0)
    (hg : ∀ b ∈ S, b.Admissible) (hh : H ⊆ signed Y)
    (hr : ∀ b ∈ S, b.Ranges (positives U) K Q)
    (hu : ∀ b ∈ S, b.u ∈ positives U ∧ b.v ∈ positives U)
    (hD : ∀ m ∈ positives U, m.natAbs.divisors.card ≤ D)
    (hd : ∀ b ∈ S, ∀ x ∈ H, ∀ y ∈ H, x ≠ y →
      ((x-y)*b.m*b.v).natAbs.divisors.card ≤ D) :
    (∑ l ∈ L, ∑ b ∈ S, tax W l b.st*((choices H a l b).card:ℝ)^2) ≤
      a.natAbs*(D:ℝ)^3*(mainCount (signed Y) (positives U) K Q:ℝ) +
      W*(H.card^3 * (positives U).card * K.card * Q.card * D^2:ℕ) := by
  have hS : ∀ b ∈ S, b.u ∈ positives U ∧ b.v ∈ positives U ∧ b.k ∈ K ∧ b.j ∈ K ∧ b.q ∈ Q := fun b hb => And.intro (hu b hb).1 (And.intro (hu b hb).2
    ⟨(hr b hb).k,(hr b hb).j,(hr b hb).q⟩)
  have h₁ := charged_pairs (W := W) (L := L) ha hg hh
    (fun m h => (Nat.cast_le (α := ℝ)).mpr (hD m h)) hS
  have h₂ := off_count (L := L) ha hg hr hd
  apply le_trans _ (add_le_add h₁ (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h₂) hW))
  rw [Nat.cast_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro l _
  rw [Nat.cast_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro b _
  let n := (choices H a l b).card
  have hle : n ≤ n^2 := Nat.le_self_pow (by decide) _
  rw [Nat.cast_sub hle,Nat.cast_pow]
  have h₃ : (n:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast hle
  have ht : tax W l b.st ≤ W := min_le_left _ _
  unfold n at h₃
  linarith only [mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr h₃)]

theorem charged_bound (hW : 0 ≤ W) (ha : a ≠ 0) (hw : Bounded S H w)
    (hg : ∀ b ∈ S, b.Admissible) (hh : H ⊆ signed Y)
    (hr : ∀ b ∈ S, b.Ranges (positives U) K Q)
    (hu : ∀ b ∈ S, b.u ∈ positives U ∧ b.v ∈ positives U)
    (hD : ∀ m ∈ positives U, m.natAbs.divisors.card ≤ D)
    (hd : ∀ b ∈ S, ∀ x ∈ H, ∀ y ∈ H, x ≠ y →
      ((x-y)*b.m*b.v).natAbs.divisors.card ≤ D)
    (ht : ∀ b ∈ S, b.st.2.natAbs.divisors.card ≤ D)
    (hs : ∀ b ∈ S, b.st.1.natAbs.divisors.card ≤ D)
    (hq : ∀ b ∈ S, (b.u-b.n).natAbs.divisors.card ≤ D)
    (hsmall : W*H.card ≤ ((positives U).card:ℝ)*K.card) (hpos : 1 ≤ D) :
    chargedMass L S W (coeff S H a w) ≤
      (a.natAbs+1:ℝ)*D^6*(mainCount (signed Y) (positives U) K Q:ℝ) := by
  have hm : ∀ p ∈ S.image st, (groupRows S p).card ≤ D^3 := by
    intro p hp
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hp
    rw [pow_succ,sq]
    exact (multiplicity (S := groupRows S b.st) (b := b)
      (fun c hc => (hg c (mem_filter.mp hc).1).good)
      (fun _ hc => (mem_filter.mp hc).2)
      (fun c hc => hq c (mem_filter.mp hc).1)).trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul (ht b hb) (hs b hb)))
  apply (charged_cs hW hw hm).trans
  apply (mul_le_mul_of_nonneg_left (charged_count hW ha hg hh hr hu hD hd)
    (by positivity : 0 ≤ ((D^3:ℕ):ℝ))).trans
  have hH : (H.card:ℝ) ≤ (signed Y).card := Nat.cast_le.mpr (card_le_card hh)
  have h₁ := mul_le_mul hsmall (pow_le_pow_left₀ (by positivity) hH 2)
    (sq_nonneg _) (by positivity)
  have h₂ := mul_le_mul_of_nonneg_right h₁
    (by positivity : 0 ≤ ((positives U).card:ℝ)*K.card*Q.card*(D:ℝ)^5)
  have h₃ := mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by exact_mod_cast hpos : (1:ℝ) ≤ D) (by decide : 5 ≤ 6))
    (by positivity : 0 ≤ ((signed Y).card:ℝ)^2*((positives U).card:ℝ)^2*(K.card:ℝ)^2*Q.card)
  unfold mainCount
  push_cast
  linarith only [h₂,h₃]

theorem rare_coefficient {B : ℝ} (hW : 0 < W) {g : Kernel} (hc : chargedMass L S W g ≤ B)
    (P : ℤ → Node → Prop)
    [DecidablePred (fun z : ℤ × Node => P z.1 z.2)]
    (hp : ∀ l p, P l p → W^2 ≤ (content (l,p.1):ℝ)) :
    W * ∑ z ∈ (L ×ˢ S.image st).filter (fun z => P z.1 z.2), ‖g z.1 z.2‖^2 ≤ B := by
  apply le_trans _ hc
  rw [mul_sum,chargedMass,← sum_product']
  apply le_trans (b := ∑ z ∈ (L ×ˢ S.image st).filter (fun z => P z.1 z.2),
    tax W z.1 z.2 * ‖g z.1 z.2‖^2)
  · apply sum_le_sum
    intro z hz
    exact mul_le_mul_of_nonneg_right (le_min le_rfl
      (le_sqrt_of_sq_le (hp _ _ (mem_filter.mp hz).2))) (sq_nonneg _)
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun z _ _ => mul_nonneg (tax_nonneg hW.le _ _) (sq_nonneg _))

end FactorRow
end MaynardReduction
