import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PhaseDivisors

namespace MaynardReduction
namespace FactorRow
open Finset Real

def shiftedCode (b : FactorRow) := (b.u,b.v,b.k,b.j,b.q)

theorem shifted_injective : Function.Injective shiftedCode := by
  rintro ⟨n,k,m,j,q⟩ ⟨n',k',m',j',q'⟩ h
  simp only [shiftedCode,u,v,Prod.mk.injEq] at h
  obtain ⟨h₁,h₂,rfl,rfl,rfl⟩ := h
  simp only [add_left_inj] at h₁ h₂
  subst_vars
  rfl

variable {S : Finset FactorRow} {H K Q L : Finset ℤ} {U Y D : ℝ} {a : ℤ}

theorem shifted_average (hD : ∀ m ∈ positives U, (m.natAbs.divisors.card:ℝ) ≤ D)
    (hS : ∀ b ∈ S, b.u ∈ positives U ∧ b.v ∈ positives U ∧ b.k ∈ K ∧ b.j ∈ K ∧ b.q ∈ Q) :
    ∑ b ∈ S, (Int.gcd b.u b.v:ℝ) ≤
      D*((positives U).card:ℝ)^2*K.card^2*Q.card := by
  let A := positives U
  let F := fun z : ℤ × ℤ × ℤ × ℤ × ℤ => (Int.gcd z.1 z.2.1:ℝ)
  have hs : S.image shiftedCode ⊆ A ×ˢ A ×ˢ K ×ˢ K ×ˢ Q := by
    intro z hz
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
    simpa only [shiftedCode,mem_product,A] using hS b hb
  have he : (∑ b ∈ S, (Int.gcd b.u b.v:ℝ)) = ∑ z ∈ S.image shiftedCode, F z :=
    (sum_image (f := F) shifted_injective.injOn).symm
  rw [he]
  apply (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.cast_nonneg _)).trans
  have h₁ : (∑ x ∈ A, ∑ y ∈ A, (Int.gcd x y:ℝ)) ≤ D*(A.card:ℝ)^2 := by
    rw [sum_comm]
    apply le_trans (b := ∑ _y ∈ A, D*A.card)
    · apply sum_le_sum
      intro y hy
      have hy' : 0 < y := by have := (mem_Icc.mp hy).1; omega
      apply (positive_gcd_sum hy').trans
      unfold A
      rw [pos_card]
      exact mul_le_mul_of_nonneg_right (hD y hy) (by positivity)
    rw [sum_const,nsmul_eq_mul]
    exact le_of_eq (by ring)
  simp only [sum_product,sum_const,nsmul_eq_mul,← mul_sum]
  apply (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (K ×ˢ K ×ˢ Q).card)).trans
  rw [card_product,card_product]
  push_cast
  unfold A
  exact le_of_eq (by ring)

theorem phase_average (ha : a ≠ 0) (hg : ∀ b ∈ S, b.Admissible) (hh : H ⊆ signed Y)
    (hD : ∀ m ∈ positives U, (m.natAbs.divisors.card:ℝ) ≤ D)
    (hS : ∀ b ∈ S, b.u ∈ positives U ∧ b.v ∈ positives U ∧ b.k ∈ K ∧ b.j ∈ K ∧ b.q ∈ Q) :
    (∑ b ∈ S, ∑ h ∈ H ×ˢ H, √(content (phase a b h,b.st.1):ℝ)) ≤
      a.natAbs*D^3*(mainCount (signed Y) (positives U) K Q:ℝ) := by
  apply le_trans (b := ∑ b ∈ S, a.natAbs*(Int.gcd b.u b.v:ℝ)*(D*(signed Y).card)^2)
  · apply sum_le_sum
    intro b hb
    obtain ⟨hu,hv,_⟩ := hS b hb
    exact charge_row (hg b hb) ha hh (hD _ hu) (hD _ hv)
  rw [← sum_mul,← mul_sum]
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (shifted_average hD hS) (by positivity)) (by positivity)).trans
  unfold mainCount
  push_cast
  exact le_of_eq (by ring)

noncomputable def tax (W : ℝ) (l : ℤ) (p : Node) :=
  min W (√(content (l,p.1):ℝ))

theorem charged_pairs {W : ℝ} (ha : a ≠ 0)
    (hg : ∀ b ∈ S, b.Admissible) (hh : H ⊆ signed Y)
    (hD : ∀ m ∈ positives U, (m.natAbs.divisors.card:ℝ) ≤ D)
    (hS : ∀ b ∈ S, b.u ∈ positives U ∧ b.v ∈ positives U ∧ b.k ∈ K ∧ b.j ∈ K ∧ b.q ∈ Q) :
    (∑ l ∈ L, ∑ b ∈ S, tax W l b.st*(choices H a l b).card) ≤
      a.natAbs*D^3*(mainCount (signed Y) (positives U) K Q:ℝ) := by
  rw [sum_comm]
  apply le_trans _ (phase_average ha hg hh hD hS)
  apply sum_le_sum
  intro b hb
  have h (l : ℤ) : tax W l b.st*(choices H a l b).card =
      ∑ y ∈ H ×ˢ H, if phase a b y = l then tax W l b.st else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    rfl
  simp_rw [h]
  rw [sum_comm]
  apply sum_le_sum
  intro y _
  by_cases hy : phase a b y ∈ L
  · rw [sum_eq_single_of_mem (phase a b y) hy (fun l _ hn => ite_eq_right (Ne.symm hn)),
      ite_eq_left rfl]
    exact min_le_right _ _
  rw [sum_eq_zero (fun l hl => ite_eq_right (by intro he; exact hy (he.symm ▸ hl)))]
  exact Real.sqrt_nonneg _

theorem off_count {N : Finset ℤ} {E : ℕ} (ha : a ≠ 0)
    (hg : ∀ b ∈ S, b.Admissible) (hr : ∀ b ∈ S, b.Ranges N K Q)
    (hd : ∀ b ∈ S, ∀ x ∈ H, ∀ y ∈ H, x ≠ y →
      ((x-y)*b.m*b.v).natAbs.divisors.card ≤ E) :
    ∑ l ∈ L, ∑ b ∈ S, ((choices H a l b).card^2 - (choices H a l b).card) ≤
      H.card^3 * N.card * K.card * Q.card * E^2 := by
  let P := fun w : Witness => w.2.1.1 ≠ w.2.2.1
  let T := (witnesses L H a S).filter P
  have hgood := fun b hb => (hg b hb).good
  have hcount : T.card ≤ H.card^3 * N.card * K.card * Q.card * E^2 := by
    rw [← card_image_of_injOn (pack_inj.mono (filter_subset _ _))]
    apply Collision.off_diagonal
    · intro c hc
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hc
      exact pack_valid ha hgood (mem_filter.mp hw).1
    · intro c hc
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hc
      exact pack_box hr (mem_filter.mp hw).1
    · intro c hc
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hc
      exact (mem_filter.mp hw).2
    intro c hc
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hc
    obtain ⟨hw,hn⟩ := mem_filter.mp hw
    obtain ⟨h,hc⟩ := mem_sigma.mp hw
    obtain ⟨hx,hy⟩ := mem_product.mp hc
    exact hd _ (mem_product.mp h).2 _ (mem_product.mp (mem_filter.mp hx).1).1
      _ (mem_product.mp (mem_filter.mp hy).1).1 hn
  apply le_trans _ hcount
  have he : T = (L ×ˢ S).sigma (fun p =>
      (choices H a p.1 p.2 ×ˢ choices H a p.1 p.2).filter
        fun y => y.1.1 ≠ y.2.1) := by
    ext w
    simp only [T,P,witnesses,mem_filter,mem_sigma,and_assoc]
  rw [he,card_sigma,sum_product]
  apply sum_le_sum
  intro l hl
  apply sum_le_sum
  intro b hb
  let A := choices H a l b
  have hc : ((A ×ˢ A).filter (fun y => ¬ y.1.1 ≠ y.2.1)).card ≤ A.card := by
    apply card_le_card_of_injOn Prod.fst
    · exact fun _ h => (mem_product.mp (mem_filter.mp h).1).1
    have eq (y : Node × Node) (hy : y ∈ (A ×ˢ A).filter (fun z => ¬ z.1.1 ≠ z.2.1)) :
        y.1 = y.2 := by
      have hw : (⟨(l,b),y⟩ : Witness) ∈ witnesses L H a S :=
        mem_sigma.mpr ⟨mem_product.mpr ⟨hl,hb⟩,(mem_filter.mp hy).1⟩
      have hf := not_not.mp (mem_filter.mp hy).2
      exact Prod.ext hf ((pack_valid ha hgood hw).diag hf)
    intro y hy z hz hyz
    exact Prod.ext hyz ((eq y hy).symm.trans (hyz.trans (eq z hz)))
  have ht := card_filter_add_card_filter_not (s := A ×ˢ A) (fun y => y.1.1 ≠ y.2.1)
  rw [card_product,← sq] at ht
  exact Nat.sub_le_iff_le_add.mpr (ht.symm.le.trans (Nat.add_le_add_left hc _))

end FactorRow
end MaynardReduction
