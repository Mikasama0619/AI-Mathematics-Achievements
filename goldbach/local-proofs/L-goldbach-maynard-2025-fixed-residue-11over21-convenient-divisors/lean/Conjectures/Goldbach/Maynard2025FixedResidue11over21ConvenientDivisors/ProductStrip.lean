import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.StripBudget
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.DivisorBound

namespace MaynardReduction
namespace FactorRow
open Finset Real

def area (p : Node) := p.1*p.2

def common (p q : Node) := Int.gcd (area p) (area q)

def reduced (p q : Node) := (area q-area p)/(common p q : ℤ)

theorem area_pos {p : Node} {R : ℝ} {s t : ℤ} (hr : 0 < R) (hp : p ∈ atoms R s t) :
    0 < area p := by
  obtain ⟨hc,hd⟩ := mem_product.mp (mem_filter.mp hp).1
  exact mul_pos (box_pos hr hc) (box_pos hr hd)

theorem common_divisor {p : Node} {R : ℝ} {s t : ℤ} (hr : 0 < R)
    (hp : p ∈ atoms R s t) (q : Node) : common p q ∈ (area p).natAbs.divisors :=
  Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,Int.natAbs_ne_zero.mpr (area_pos hr hp).ne'⟩

theorem reconstruct (p q : Node) :
    reduced p q * (common p q : ℤ) = area q-area p :=
  Int.ediv_mul_cancel (dvd_sub (Int.gcd_dvd_right _ _) (Int.gcd_dvd_left _ _))

theorem reduced_abs (p q : Node) :
    |reduced p q| * (common p q : ℤ) = |area q-area p| := by
  rw [← reconstruct,abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]

theorem area_fibre {R : ℝ} {s t : ℤ} (hr : 0 < R)
    {A : Finset Node} (ha : A ⊆ atoms R s t) {p : Node} (_hp : p ∈ A) :
    (A.filter fun q => area q = area p).card ≤ (area p).natAbs.divisors.card := by
  apply card_le_card_of_injOn fun q => q.1.natAbs
  · intro q hq
    obtain ⟨hq,he⟩ := mem_filter.mp hq
    rw [← he]
    exact Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr (dvd_mul_right _ _),
      Int.natAbs_ne_zero.mpr (area_pos hr (ha hq)).ne'⟩
  intro q hq z hz he
  obtain ⟨hq,hq'⟩ := mem_filter.mp hq
  obtain ⟨hz,hz'⟩ := mem_filter.mp hz
  have hc := box_pos hr (mem_product.mp (mem_filter.mp (ha hq)).1).1
  have hd := box_pos hr (mem_product.mp (mem_filter.mp (ha hz)).1).1
  have h : q.1 = z.1 := by dsimp at he; omega
  have hh := hq'.trans hz'.symm
  unfold area at hh
  rw [h] at hh
  exact Prod.ext h (mul_left_cancel₀ hd.ne' hh)

theorem reduced_count {R : ℝ} {s t : ℤ} (hr : 0 < R)
    {D W : ℕ} (hd : ∀ q ∈ atoms R s t, (area q).natAbs.divisors.card ≤ D)
    {p : Node} (hp : p ∈ atoms R s t) {A : Finset Node} (ha : A ⊆ atoms R s t)
    (hw : ∀ q ∈ A, |reduced p q| ≤ (W : ℤ)) : A.card ≤ (2*W+1)*D*D := by
  have hi : A.image area ⊆ ((Icc (-(W:ℤ)) (W:ℤ)) ×ˢ
      (area p).natAbs.divisors).image (fun k => k.1*(k.2:ℤ)+area p) := by
    intro z hz
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hz
    refine mem_image.mpr ⟨(reduced p q,common p q),
      mem_product.mpr ⟨mem_Icc.mpr (abs_le.mp (hw q hq)),common_divisor hr hp q⟩,?_⟩
    exact (congrArg (· + area p) (reconstruct p q)).trans (sub_add_cancel _ _)
  apply (fibre_bound (f := area) (fun q hq => (area_fibre hr ha hq).trans (hd q (ha hq)))).trans
  apply Nat.mul_le_mul_right
  apply ((card_le_card hi).trans card_image_le).trans
  rw [card_product,Int.card_Icc]
  exact Nat.mul_le_mul (by omega) (hd p hp)

theorem area_limit {p : Node} {R x : ℝ} {s t : ℤ} (hr : 0 < R)
    (hx : 6 ≤ x) (hu : R ≤ x) (hp : p ∈ atoms R s t) :
    ((area p).natAbs : ℝ) ≤ x^3 := by
  have h := area_pos hr hp
  rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_pos h,area,Int.cast_mul]
  obtain ⟨hc,hd⟩ := mem_product.mp (mem_filter.mp hp).1
  have hc' : 0 ≤ (p.1 : ℝ) := by linarith [(box_mem.mp hc).1]
  have hd' : 0 ≤ (p.2 : ℝ) := by linarith [(box_mem.mp hd).1]
  calc
    _ ≤ (9*x/4)*(9*x/4) := mul_le_mul (by linarith [(box_mem.mp hc).2])
      (by linarith [(box_mem.mp hd).2]) hd' (by linarith)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hx (sq_nonneg x)]

theorem area_divisors {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 6 ≤ x → ∃ D : ℕ, (D : ℝ)^2 ≤ C*x^(t/2) ∧
      ∀ R : ℝ, 0 < R → R ≤ x → ∀ a b : ℤ, ∀ p ∈ atoms R a b,
        (area p).natAbs.divisors.card ≤ D := by
  obtain ⟨B,hB,h⟩ := divisor_bound (t/12) (by positivity)
  refine ⟨B^2,by positivity,?_⟩
  intro x hx
  have hx' : 0 < x := by linarith
  refine ⟨⌊B*x^(t/4)⌋₊,?_,?_⟩
  · apply (pow_le_pow_left₀ (by positivity) (Nat.floor_le (by positivity)) 2).trans
    rw [mul_pow,← Real.rpow_mul_natCast hx'.le]
    apply le_of_eq
    congr 2
    push_cast
    ring
  intro R hr hu a b p hp
  apply Nat.le_floor
  apply (h _ (Int.natAbs_pos.mpr (area_pos hr hp).ne')).trans
  apply mul_le_mul_of_nonneg_left _ hB.le
  apply (Real.rpow_le_rpow (by positivity) (area_limit hr hx hu hp)
    (by positivity : 0 ≤ t/12)).trans
  rw [← Real.rpow_natCast_mul hx'.le]
  apply le_of_eq
  congr 1
  push_cast
  ring

noncomputable def shortProducts (W : ℕ) (A : Finset Node) (p : Node) :=
  (outside A W p).filter fun q => |reduced p q| ≤ (W : ℤ)

noncomputable def distant (W : ℕ) (A : Finset Node) (p : Node) :=
  (outside A W p).filter fun q => (W : ℤ) < |reduced p q|

theorem product_budget {R : ℝ} (hr : 2 ≤ R) (i : Block) {D : ℕ}
    (hd : ∀ a b : ℤ, ∀ p ∈ atoms R a b, (area p).natAbs.divisors.card ≤ D) :
    |localPart R i (shortProducts (width R i))| ≤ 12*(D : ℝ)^2*tileCost R R i := by
  have hr' : 0 < R := by linarith
  have hc : ∀ a b : ℤ, ∀ p ∈ atoms R a b,
      (shortProducts (width R i) (atoms R a b) p).card ≤ (2*width R i+1)*D*D := by
    intro a b p hp
    apply reduced_count hr' (hd a b) hp
    · exact fun q hq => (mem_filter.mp (mem_filter.mp hq).1).1
    · exact fun q hq => (mem_filter.mp hq).2
  apply (partial_cost hr i _ hc).trans
  push_cast
  have hw := mul_le_mul_of_nonneg_right (width_cost hr'.le i) (sq_nonneg (D:ℝ))
  have hh := mul_le_mul_of_nonneg_right (diagonal_cost hr'.le i) (sq_nonneg (D:ℝ))
  linarith only [hw,hh]

theorem product_partition (R : ℝ) (i : Block) (W : ℕ) :
    localPart R i (fun A => outside A W) =
      localPart R i (shortProducts W) + localPart R i (distant W) := by
  unfold localPart
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro z _
  rw [← Complex.add_re]
  apply congrArg Complex.re
  unfold restrictedSum
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  simp only [shortProducts,distant,← not_le]
  exact (sum_filter_add_sum_filter_not _ _ _).symm

theorem distant_error {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 6 ≤ x → ∀ R : ℝ, 2 ≤ R → R ≤ x → ∀ i : Block,
      |rectMass i (smoothKernel R) - localPart R i (distant (width R i))| ≤
        C*x^(t/2)*tileCost R R i := by
  obtain ⟨B,hB,h⟩ := area_divisors ht
  refine ⟨48+12*B,by positivity,?_⟩
  intro x hx R hr hu i
  have hr' : 0 < R := by linarith
  obtain ⟨D,hD,hd⟩ := h x hx
  rw [mass_partition R i (width R i), product_partition, ← add_assoc,add_sub_cancel_right]
  apply (abs_add_le _ _).trans
  apply (add_le_add (strip_budget hr i) (product_budget hr i (hd R hr' hu))).trans
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (cost_nonneg hr'.le hr'.le i)
  have he : 1 ≤ x^(t/2) := Real.one_le_rpow (by linarith) (by positivity)
  linarith only [he,hD]

end FactorRow
end MaynardReduction
