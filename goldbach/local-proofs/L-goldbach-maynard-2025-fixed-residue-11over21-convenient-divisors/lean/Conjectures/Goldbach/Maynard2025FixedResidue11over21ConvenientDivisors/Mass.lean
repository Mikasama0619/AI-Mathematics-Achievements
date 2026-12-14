import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.ZeroPhase
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.Powers

namespace MaynardReduction
open Finset Real Filter
namespace FactorRow

variable {L H N K Q : Finset ℤ} {a : ℤ} {S : Finset FactorRow} {D X : ℕ}

def mainCount (H N K Q : Finset ℤ) := H.card^2 * N.card^2 * K.card^2 * Q.card

theorem absorb_secondary (hh : H.card ≤ N.card * K.card) (hd : 1 ≤ D) :
    D^3 * (mainCount H N K Q + H.card^3 * N.card * K.card * Q.card * D^2) ≤
      2 * D^5 * mainCount H N K Q := by
  have h1 : mainCount H N K Q ≤ mainCount H N K Q * D^2 :=
    Nat.le_mul_of_pos_right _ (by positivity)
  have h2 : H.card^3 * N.card * K.card * Q.card ≤ mainCount H N K Q := by
    calc
      _ = H.card * (H.card^2 * N.card * K.card * Q.card) := by ring
      _ ≤ N.card * K.card * (H.card^2 * N.card * K.card * Q.card) :=
        Nat.mul_le_mul_right _ hh
      _ = _ := by unfold mainCount; ring
  exact (Nat.mul_le_mul_left _ (Nat.add_le_add h1 (Nat.mul_le_mul_right (D^2) h2))).trans
    (le_of_eq (by ring))

noncomputable def mass (L : Finset ℤ) (S : Finset FactorRow) (b : ℤ → ℤ × ℤ → ℂ) :=
  ∑ l ∈ L, ∑ p ∈ S.image st, ‖b l p‖^2

theorem mass_le_energy {b : ℤ → ℤ × ℤ → ℂ}
    (hb : ∀ l ∈ L, ∀ p ∈ S.image st,
      ‖b l p‖ ≤ ↑(∑ r ∈ groupRows S p, (choices H a l r).card)) :
    mass L S b ≤ (energy L H a S : ℝ) := by
  unfold mass energy
  simp only [Nat.cast_sum,Nat.cast_pow]
  apply sum_le_sum
  intro l hl
  apply sum_le_sum
  intro p hp
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  simpa only [Nat.cast_sum] using hb l hl p hp

structure Height (X : ℕ) (b : FactorRow) : Prop where
  n : b.n.natAbs ≤ X
  m : b.m.natAbs ≤ X
  k : b.k.natAbs ≤ X
  u : b.u.natAbs ≤ X
  v : b.v.natAbs ≤ X

theorem height_bounds (hx : 2 ≤ X) {b : FactorRow} (h : Height X b)
    {x y : ℤ} (hh : x.natAbs ≤ X) (hy : y.natAbs ≤ X) :
    b.st.2.natAbs ≤ X^4 ∧ b.st.1.natAbs ≤ X^4 ∧ (b.u-b.n).natAbs ≤ X^4 ∧
    ((x-y)*b.m*b.v).natAbs ≤ X^4 ∧ (x*b.k*b.m).natAbs ≤ X^4 ∧
    (x*b.k*b.m*b.v).natAbs ≤ X^4 := by
  have h2 : X*X ≤ X^4 := by
    rw [← sq]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  have h3 : X*X*X ≤ X^4 := by
    rw [← sq,← pow_succ]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  have hs : ∀ c d : ℤ, c.natAbs ≤ X → d.natAbs ≤ X → (c-d).natAbs ≤ X*X := by
    intro c d hc hd
    exact le_trans (show (c-d).natAbs ≤ 2*X by omega) (Nat.mul_le_mul_right _ hx)
  simp only [st,Int.natAbs_mul]
  have hp := Nat.mul_le_mul (Nat.mul_le_mul hh h.k) h.m
  refine ⟨(Nat.mul_le_mul h.n h.m).trans h2,(Nat.mul_le_mul h.u h.v).trans h2,
    (hs _ _ h.u h.n).trans h2,?_,hp.trans h3,?_⟩
  · exact (Nat.mul_le_mul (Nat.mul_le_mul (hs _ _ hh hy) h.m) h.v).trans (le_of_eq (by ring))
  · exact (Nat.mul_le_mul hp h.v).trans (le_of_eq (by ring))


theorem mass_bound (hx : 2 ≤ X) (ha : a ≠ 0) (hg : ∀ r ∈ S, r.Good)
    (hr : ∀ r ∈ S, r.Ranges N K Q) (hs : ∀ r ∈ S, Height X r)
    (hh : ∀ x ∈ H, x.natAbs ≤ X) (hsmall : H.card ≤ N.card*K.card)
    (hd : 1 ≤ D) (ht : ∀ n ≤ X^4, n.divisors.card ≤ D)
    {b : ℤ → ℤ × ℤ → ℂ} (hb : ∀ l ∈ L, ∀ p ∈ S.image st,
      ‖b l p‖ ≤ ↑(∑ r ∈ groupRows S p, (choices H a l r).card)) :
    mass L S b ≤ 2 * (D : ℝ)^5 * mainCount H N K Q := by
  have h0 : (0 : ℤ).natAbs ≤ X := Nat.zero_le _
  have he := energy_bound L ha hg hr
    (fun r h => ht _ (height_bounds hx (hs r h) h0 h0).1)
    (fun r h => ht _ (height_bounds hx (hs r h) h0 h0).2.1)
    (fun r h => ht _ (height_bounds hx (hs r h) h0 h0).2.2.1)
    (fun r h x h₁ y h₂ _ => ht _ (height_bounds hx (hs r h) (hh x h₁) (hh y h₂)).2.2.2.1)
  apply (mass_le_energy hb).trans
  exact_mod_cast he.trans (absorb_secondary (Q := Q) hsmall hd)

theorem uniform_divisors (hdiv : DivisorInput) {e : ℝ} (he : 0 < e) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ∃ D : ℕ, 1 ≤ D ∧ (∀ n ≤ X^4, n.divisors.card ≤ D) ∧
        (D : ℝ)^5 ≤ C * (X : ℝ)^e := by
  obtain ⟨A,hA,h⟩ := hdiv (e/20) (by positivity)
  refine ⟨A^5,by positivity,?_⟩
  intro X hx
  have hx' : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  let D := ⌊A * (X : ℝ)^(e/5)⌋₊
  have ht : ∀ n ≤ X^4, n.divisors.card ≤ D := by
    intro n hn
    by_cases hz : n = 0
    · simp [hz]
    apply Nat.le_floor
    apply (h n (Nat.pos_of_ne_zero hz)).trans
    apply mul_le_mul_of_nonneg_left _ hA.le
    calc
      (n : ℝ)^(e/20) ≤ ((X : ℝ)^4)^(e/20) :=
        rpow_le_rpow (by positivity) (by exact_mod_cast hn) (by positivity)
      _ = _ := by
        rw [← Real.rpow_natCast_mul hx'.le]
        congr 1
        push_cast
        ring
  refine ⟨D,?_,ht,?_⟩
  · simpa using ht 1 (Nat.one_le_pow _ _ (by omega))
  calc
    (D : ℝ)^5 ≤ (A * (X : ℝ)^(e/5))^5 :=
      pow_le_pow_left₀ (by positivity) (Nat.floor_le (by positivity)) _
    _ = _ := by
      rw [mul_pow,← Real.rpow_mul_natCast hx'.le]
      congr 2
      push_cast
      ring


/-- Uniform form of the coefficient estimate preceding (15.11). -/
theorem mass_subpower (hdiv : DivisorInput) {e : ℝ} (he : 0 < e) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : ℕ} {L H N K Q : Finset ℤ} {a : ℤ} {S : Finset FactorRow}
      {b : ℤ → ℤ × ℤ → ℂ}, 2 ≤ X → a ≠ 0 → (∀ r ∈ S, r.Good) →
      (∀ r ∈ S, r.Ranges N K Q) → (∀ r ∈ S, Height X r) →
      (∀ x ∈ H, x.natAbs ≤ X) → H.card ≤ N.card*K.card →
      (∀ l ∈ L, ∀ p ∈ S.image st,
        ‖b l p‖ ≤ ↑(∑ r ∈ groupRows S p, (choices H a l r).card)) →
      mass L S b ≤ C * (X : ℝ)^e * mainCount H N K Q := by
  obtain ⟨A,hA,h⟩ := uniform_divisors hdiv he
  refine ⟨2*A,by positivity,?_⟩
  intro X L H N K Q a S b hx ha hg hr hs hh hsmall hb
  obtain ⟨D,hd,ht,hp⟩ := h X hx
  apply (mass_bound hx ha hg hr hs hh hsmall hd ht hb).trans
  rw [mul_assoc 2 A]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by norm_num)) (by positivity)

/-- A subpower loss suffices in the zero phase thanks to the extra exponent margin. -/
theorem zero_subpower (hdiv : DivisorInput) {e : ℝ} (he : 0 < e) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : ℕ} {H N K Q : Finset ℤ} {S : Finset FactorRow},
      2 ≤ X → (∀ r ∈ S, r.Good) → (∀ r ∈ S, IsCoprime r.m r.j) →
      (∀ r ∈ S, r.Ranges N K Q) → (∀ r ∈ S, Height X r) →
      (∀ x ∈ H, x.natAbs ≤ X) → (0 : ℤ) ∉ H →
      ((zeroSet H S).card : ℝ) ≤ C * (X : ℝ)^e * Q.card * H.card * K.card * N.card := by
  obtain ⟨A,hA,h⟩ := uniform_divisors hdiv he
  refine ⟨2*A,by positivity,?_⟩
  intro X H N K Q S hx hg hc hr hs hh hzero
  obtain ⟨D,hd,ht,hp⟩ := h X hx
  have hprod : ∀ p ∈ zeroSet H S, (initialProd p).natAbs.divisors.card ≤ D ∧
      (initialProd p*p.1.v).natAbs.divisors.card ≤ D := by
    intro p hp'
    obtain ⟨hb,hxy⟩ := mem_product.mp (mem_filter.mp hp').1
    have hy := mem_product.mp hxy
    have hq := (height_bounds hx (hs _ hb) (hh _ hy.1) (hh _ hy.2)).2.2.2.2
    exact ⟨ht _ hq.1,ht _ hq.2⟩
  have hz := zero_bound hg hzero hc hr (fun p h => (hprod p h).1) (fun p h => (hprod p h).2)
  have hd' : (D : ℝ)^2 ≤ A * (X : ℝ)^e :=
    le_trans (by exact_mod_cast (Nat.pow_le_pow_right hd (show 2 ≤ 5 by decide))) hp
  calc
    _ ≤ 2 * (Q.card : ℝ) * H.card * K.card * N.card * (D : ℝ)^2 := by exact_mod_cast hz
    _ ≤ 2 * (Q.card : ℝ) * H.card * K.card * N.card * (A * (X : ℝ)^e) :=
      mul_le_mul_of_nonneg_left hd' (by positivity)
    _ = _ := by ring

end FactorRow

end MaynardReduction
