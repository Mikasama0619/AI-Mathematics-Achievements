import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
The three natural orientations of the signature (2, 3, 7).
The four large rows below are taken from Poonen, Schaefer and Stoll,
Twists of X(7) and primitive solutions to x² + y³ = z⁷, Theorem 1.1.
Their completeness is a separate mathematical obligation.
-/
namespace FctCubeSeven

def Input (x y z : ℕ) : Prop :=
  1 < x ∧ 1 < y ∧ 1 < z ∧ Nat.Coprime x y ∧ Nat.Coprime x z ∧ Nat.Coprime y z ∧
    (x^2 + y^3 = z^7 ∨ x^2 + z^7 = y^3 ∨ y^3 + z^7 = x^2)

def Signed (x y z : ℤ) : Prop :=
  1 < x.natAbs ∧ 1 < y.natAbs ∧ 1 < z.natAbs ∧
  Nat.Coprime x.natAbs y.natAbs ∧ Nat.Coprime x.natAbs z.natAbs ∧
  Nat.Coprime y.natAbs z.natAbs ∧ x^2 + y^3 = z^7

def Goal : Prop :=
  ∀ x y z : ℕ, 1 < x → 1 < y → 1 < z → Nat.Coprime x y → Nat.Coprime x z →
    Nat.Coprime y z → (x^2 + y^3 = z^7 ∨ x^2 + z^7 = y^3 ∨ y^3 + z^7 = x^2) →
    max (x^2) (max (y^3) (z^7)) ≤ 902576261010649

theorem signed_lift {x y z : ℕ} (h : Input x y z) :
    ∃ a b : ℤ, a.natAbs = y ∧ b.natAbs = z ∧ Signed x a b := by
  obtain ⟨hx, hy, hz, hxy, hxz, hyz, he⟩ := h
  have lift (a b : ℤ) (ha : a.natAbs = y) (hb : b.natAbs = z)
      (e : (x : ℤ)^2 + a^3 = b^7) : Signed x a b := by
    unfold Signed
    rw [Int.natAbs_natCast, ha, hb]
    exact ⟨hx, hy, hz, hxy, hxz, hyz, e⟩
  rcases he with h | h | h
  · refine ⟨y, z, rfl, rfl, lift _ _ rfl rfl ?_⟩
    exact_mod_cast h
  · have hi : (x : ℤ)^2 + (z : ℤ)^7 = (y : ℤ)^3 := by exact_mod_cast h
    refine ⟨-(y : ℤ), -(z : ℤ), by simp, by simp, lift _ _ (by simp) (by simp) ?_⟩
    linarith only [hi]
  · have hi : (y : ℤ)^3 + (z : ℤ)^7 = (x : ℤ)^2 := by exact_mod_cast h
    refine ⟨-(y : ℤ), z, by simp, rfl, lift _ _ (by simp) rfl ?_⟩
    linarith only [hi]

theorem of_signed_bound
    (h : ∀ x y z : ℤ, Signed x y z →
      max (x.natAbs^2) (max (y.natAbs^3) (z.natAbs^7)) ≤ 443689062789184) : Goal := by
  intro x y z hx hy hz hxy hxz hyz he
  obtain ⟨a,b,ha,hb,hs⟩ := signed_lift
    (x := x) (y := y) (z := z) ⟨hx,hy,hz,hxy,hxz,hyz,he⟩
  have hbound := h _ _ _ hs
  rw [Int.natAbs_natCast, ha, hb] at hbound
  exact hbound.trans (by decide)

def Rows (x y z : ℤ) : Prop :=
  (x.natAbs = 71 ∧ y = -17 ∧ z = 2) ∨
  (x.natAbs = 2213459 ∧ y = 1414 ∧ z = 65) ∨
  (x.natAbs = 15312283 ∧ y = 9262 ∧ z = 113) ∨
  (x.natAbs = 21063928 ∧ y = -76271 ∧ z = 17)

theorem rows_bound {x y z : ℤ} (h : Rows x y z) :
    max (x.natAbs^2) (max (y.natAbs^3) (z.natAbs^7)) ≤ 443689062789184 := by
  rcases h with ⟨hx, rfl, rfl⟩ | ⟨hx, rfl, rfl⟩ | ⟨hx, rfl, rfl⟩ | ⟨hx, rfl, rfl⟩ <;>
    rw [hx] <;> decide +kernel

theorem of_classification (h : ∀ x y z : ℤ, Signed x y z → Rows x y z) : Goal :=
  of_signed_bound fun x y z hs => rows_bound (h x y z hs)

theorem four_examples :
    Input 71 17 2 ∧ Input 2213459 1414 65 ∧ Input 15312283 9262 113 ∧
    Input 21063928 76271 17 := by
  unfold Input
  decide +kernel

theorem sharp_attained :
    ∃ x y z : ℕ, Input x y z ∧ max (x^2) (max (y^3) (z^7)) = 443689062789184 := by
  exact ⟨21063928, 76271, 17, four_examples.2.2.2, by decide +kernel⟩

end FctCubeSeven
