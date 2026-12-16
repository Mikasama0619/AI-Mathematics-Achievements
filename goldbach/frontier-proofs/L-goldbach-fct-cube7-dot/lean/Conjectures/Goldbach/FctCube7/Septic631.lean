import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Ring

/-!
An independent finite sieve for the second diagonal septic in
Poonen, Schaefer and Stoll, Corollary 10.1. The seven roots of 2
at the split prime 631 supply three short products annihilating the
three unit characters. The nonzero coordinates on each affine chart
are tested with exponent 90. Zero factors are retained by the test.
-/
namespace FctCubeSeven.Septic631

abbrev F := ZMod 631

def base (r : F) := (1+r)^4
def first (r : F) := 1-r
def second (r : F) := 1+r-r^4
def third (r : F) := 1-r+r^3+r^6

def coefficient (a b c : ℕ) (r : F) :=
  base r * (first r)^a * (second r)^b * (third r)^c

def Images (x y d : F) (a b c : ℕ) : Prop :=
  ∀ r : F, r^7 = 2 → ∃ g : F, x+r*y = d * coefficient a b c r * g^7

def row (x y r s t u k : F) : Prop :=
  (x+r*y)*(x+s*y) = 0 ∨ (x+t*y)*(x+u*y) = 0 ∨
    ((x+r*y)*(x+s*y))^90 = k*((x+t*y)*(x+u*y))^90

def passes (x y : F) : Prop :=
  row x y 330 400 430 430 441 ∧
  row x y 196 196 351 400 601 ∧
  row x y 196 197 430 620 427

set_option maxHeartbeats 8000000 in
private theorem affine_certificate :
    ∀ n ∈ List.range 631, ¬passes (n : F) 1 := by
  unfold passes row
  decide +kernel

private theorem excluded (x y : F) (h : passes x y) (h1 : x = 1 ∧ y = 0 ∨ y = 1) :
    False := by
  rcases h1 with ⟨rfl, rfl⟩ | rfl
  · exact (show ¬passes 1 0 by unfold passes row; decide +kernel) h
  · have e := affine_certificate x.val (List.mem_range.mpr (ZMod.val_lt x))
    rw [ZMod.natCast_zmod_val] at e
    exact e h

private theorem pair_formula (a b c : ℕ) (r s : F) :
    (coefficient a b c r * coefficient a b c s)^90 =
    (base r * base s)^90 * ((first r * first s)^90)^a *
    ((second r * second s)^90)^b * ((third r * third s)^90)^c := by
  have h : coefficient a b c r * coefficient a b c s =
      (base r*base s) * (first r*first s)^a *
      (second r*second s)^b * (third r*third s)^c := by
    unfold coefficient
    rw [mul_pow, mul_pow, mul_pow]
    ring
  rw [h, mul_pow, mul_pow, mul_pow, pow_right_comm (first r * first s) a 90,
    pow_right_comm (second r * second s) b 90, pow_right_comm (third r * third s) c 90]

private theorem pair_value {x y d r s : F} {a b c : ℕ}
    (h : Images x y d a b c) (hr : r^7 = 2) (hs : s^7 = 2)
    (hne : (x+r*y)*(x+s*y) ≠ 0) :
    ((x+r*y)*(x+s*y))^90 = (d^2)^90 * (coefficient a b c r * coefficient a b c s)^90 := by
  let : Fact (Nat.Prime 631) := ⟨by decide +kernel⟩
  obtain ⟨g, hg⟩ := h r hr
  obtain ⟨k, hk⟩ := h s hs
  have he : (x+r*y)*(x+s*y) =
      d^2 * (coefficient a b c r * coefficient a b c s) * (g*k)^7 := by
    rw [hg, hk, mul_pow]
    ring
  have h0 : g*k ≠ 0 := by
    intro e
    apply hne
    rw [he, e, zero_pow (by decide : 7 ≠ 0), mul_zero]
  have hp : ((g*k)^7)^90 = 1 := by
    rw [← pow_mul]
    exact ZMod.pow_card_sub_one_eq_one h0
  rw [he, mul_pow, hp, mul_one, mul_pow]

private theorem row_of_products {x y d : F} {a b c : ℕ}
    (h : Images x y d a b c) (r s t u k : F)
    (hc : r^7 = 2 ∧ s^7 = 2 ∧ t^7 = 2 ∧ u^7 = 2 ∧
      (base r * base s)^90 = k*(base t * base u)^90 ∧
      (first r * first s)^90 = (first t * first u)^90 ∧
      (second r * second s)^90 = (second t * second u)^90 ∧
      (third r * third s)^90 = (third t * third u)^90) : row x y r s t u k := by
  obtain ⟨hr, hs, ht, hu, h0, h1, h2, h3⟩ := hc
  by_cases hl : (x+r*y)*(x+s*y) = 0
  · exact Or.inl hl
  by_cases hh : (x+t*y)*(x+u*y) = 0
  · exact Or.inr (Or.inl hh)
  refine Or.inr (Or.inr ?_)
  rw [pair_value h hr hs hl, pair_value h ht hu hh, pair_formula, pair_formula,
    h0, h1, h2, h3]
  ring

theorem passes_of_images {x y d : F} {a b c : ℕ}
    (h : Images x y d a b c) : passes x y :=
  ⟨row_of_products h 330 400 430 430 441 (by decide +kernel),
   row_of_products h 196 196 351 400 601 (by decide +kernel),
   row_of_products h 196 197 430 620 427 (by decide +kernel)⟩

theorem images_impossible {x y d : F} {a b c : ℕ} (hxy : x ≠ 0 ∨ y ≠ 0)
    (h : Images x y d a b c) : False := by
  let : Fact (Nat.Prime 631) := ⟨by decide +kernel⟩
  have scale (k : F) : Images (k*x) (k*y) (k*d) a b c := by
    intro r hr
    obtain ⟨g, hg⟩ := h r hr
    refine ⟨g, ?_⟩
    rw [show k*x + r*(k*y) = k*(x+r*y) by ring, hg]
    ring
  by_cases hy : y = 0
  · have hx : x ≠ 0 := hxy.resolve_right (not_not.mpr hy)
    exact excluded _ _ (passes_of_images (scale x⁻¹))
      (Or.inl ⟨inv_mul_cancel₀ hx, by rw [hy, mul_zero]⟩)
  · exact excluded _ _ (passes_of_images (scale y⁻¹)) (Or.inr (inv_mul_cancel₀ hy))

theorem no_unit_images {x y : ℤ} (hxy : IsCoprime x y) (a b c : ℕ)
    (he : ∀ r : ZMod 631, r^7 = 2 → ∃ g : ZMod 631,
      (x : ZMod 631) + r*y =
      (1+r)^4 * (1-r)^a * (1+r-r^4)^b * (1-r+r^3+r^6)^c * g^7) : False := by
  let : Fact (Nat.Prime 631) := ⟨by decide +kernel⟩
  have hn : (x : F) ≠ 0 ∨ (y : F) ≠ 0 := by
    by_cases hx : (x : F) = 0
    · right
      intro hy
      have hc : IsCoprime (x : F) (y : F) := hxy.map (Int.castRingHom F)
      rw [hx,hy] at hc
      exact not_isCoprime_zero_zero hc
    · exact Or.inl hx
  refine images_impossible (a := a) (b := b) (c := c) (d := 1) hn ?_
  intro r hr
  rw [one_mul]
  exact he r hr

end FctCubeSeven.Septic631
