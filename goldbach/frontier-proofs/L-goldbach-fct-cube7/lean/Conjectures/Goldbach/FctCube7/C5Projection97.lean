import Mathlib.Algebra.QuadraticAlgebra.Basic
import Conjectures.Goldbach.FctCube7.GoodModel
import Conjectures.Goldbach.FctCube7.RegularSeven

/-! The actual two elliptic projections on the 97-chart of C5. -/
namespace FctCubeSeven.C5.Local97

open Matrix FctCubeSeven.Octic FctCubeSeven.Octic.Flex Cyclic WeierstrassCurve.Affine

instance : Fact (Nat.Prime 97) := ⟨by decide⟩

instance : Fact (∀ u : ZMod 97, u ^ 2 ≠ 5 + 0 * u) := ⟨by decide +kernel⟩

abbrev K := QuadraticAlgebra (ZMod 97) 5 0

abbrev P := (E K).Point

def eta : K := ⟨61, 29⟩

def D : Octic.Pull.M K := !![73, 1, 26; 8, 20, 34; 15, 75, 37]

theorem two_ne : (2 : K) ≠ 0 := by decide +kernel

theorem seven_ne : (7 : K) ≠ 0 := by decide +kernel

def vec (Q : C5.Pt) : Fin 3 → K := ![Q.1, Q.2.1, Q.2.2]

/-- Unlike the general local reduction model, this uses the concrete, computable decision. -/
def rawFinite (x y z : K) : P :=
  if h : klein x y z = 0 ∧ x * y * z ≠ 0 then
    .some _ _ (Good.nonsingular x y z two_ne seven_ne h.1 h.2)
  else 0

theorem rawFinite_eq (x y z : K) :
    rawFinite x y z = Good.finite x y z two_ne seven_ne := by
  by_cases h : klein x y z = 0 ∧ x * y * z ≠ 0
  · rw [rawFinite, Good.finite, dite_eq_left h, dite_eq_left h]
  · rw [rawFinite, Good.finite, dite_eq_right h, dite_eq_right h]

def rawProject (s : Bool) (q : C5.Pt) : P :=
  let w := D *ᵥ vec q
  let v := if s then rawM (eta + eta ^ 6) *ᵥ w else w
  rawFinite (eta * v 0) (eta ^ 4 * v 1) (eta ^ 2 * v 2)

theorem rawProject_eq (s : Bool) (q : C5.Pt) :
    rawProject s q = Good.model eta (D *ᵥ vec q) two_ne seven_ne s := by
  cases s <;> simp [rawProject, Good.model, Good.cross, rawFinite_eq]

def difference (q : C5.Pt) : P × P :=
  (rawProject false q - rawProject false (1, 0, 0),
   rawProject true q - rawProject true (1, 0, 0))

def data : P → Option (K × K)
  | .zero => none
  | .some x y _ => some (x, y)

theorem data_injective : Function.Injective data := by
  intro a b h
  cases a <;> cases b <;> simp_all [data]

def pairData (p : P × P) := (data p.1, data p.2)

theorem pairData_injective : Function.Injective pairData := by
  intro a b h
  exact Prod.ext (data_injective (congrArg Prod.fst h)) (data_injective (congrArg Prod.snd h))

theorem ns_of_eq {x y : K} (h : y ^ 2 = x ^ 3 - 35 * x - 98) :
    (E K).Nonsingular x y := by
  apply (equation_iff_nonsingular_of_Δ_ne_zero (Good.smooth two_ne seven_ne)).mp
  rw [equation_iff]
  change y ^ 2 + 0 * x * y + 0 * y = x ^ 3 + 0 * x ^ 2 + (-35) * x + -98
  simpa only [zero_mul, add_zero, neg_mul, sub_eq_add_neg] using h

def g₀ : P × P :=
  (.some ⟨31, 66⟩ ⟨27, 74⟩ (ns_of_eq (by decide +kernel)),
   .some ⟨62, 75⟩ ⟨15, 18⟩ (ns_of_eq (by decide +kernel)))

def g₁ : P × P :=
  (.some ⟨88, 14⟩ ⟨28, 6⟩ (ns_of_eq (by decide +kernel)),
   .some ⟨18, 17⟩ ⟨5, 53⟩ (ns_of_eq (by decide +kernel)))

def g₂ : P × P :=
  (.some ⟨32, 52⟩ ⟨78, 87⟩ (ns_of_eq (by decide +kernel)),
   .some ⟨37, 47⟩ ⟨32, 39⟩ (ns_of_eq (by decide +kernel)))

def ladder {A : Type*} [AddMonoid A] : ℕ → ℕ → A → A
  | 0, _, _ => 0
  | k + 1, n, a => (if n % 2 = 1 then a else 0) + ladder k (n / 2) (a + a)

theorem ladder_eq {A : Type*} [AddMonoid A] (k n : ℕ) (a : A) (h : n < 2^k) :
    ladder k n a = n • a := by
  induction k generalizing n a with
  | zero =>
    have hn : n = 0 := by simp only [pow_zero] at h; omega
    simp [hn, ladder]
  | succ k ih =>
    have h2 : n / 2 < 2^k := by rw [pow_succ] at h; omega
    rw [ladder, ih _ _ h2, ← two_nsmul a, smul_smul]
    by_cases hn : n % 2 = 1
    · rw [ite_eq_left hn]
      have he : 1 + n / 2 * 2 = n := by omega
      calc
        a + (n / 2 * 2) • a = (1:ℕ) • a + (n / 2 * 2) • a := by rw [one_nsmul]
        _ = (1 + n / 2 * 2) • a := (add_nsmul a 1 (n / 2 * 2)).symm
        _ = n • a := by rw [he]
    · rw [ite_eq_right hn, zero_add]
      have he : n / 2 * 2 = n := by omega
      simp only [he]

def combo (q : C5.V) : P × P :=
  ladder 7 q.1.val g₀ + ladder 7 q.2.1.val g₁ + ladder 7 q.2.2.val g₂

def coords97 (i : Fin 98) : C5.Pt := (rows97.getD i.val ((0,0,0),0,0,0)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 50000000 in
theorem table97Data :
    ∀ i : Fin 98,
      pairData (difference (coords97 i)) = pairData (combo (full97.getD i.val 0)) := by
  decide +kernel

theorem table97 (i : Fin 98) :
    difference (coords97 i) = combo (full97.getD i.val 0) :=
  pairData_injective (table97Data i)

private def cyclic (g : P × P) (h : (98 : ℕ) • g = 0) : ZMod 98 →+ (P × P) :=
  ZMod.lift 98 ⟨
    { toFun := fun z : ℤ => z • g
      map_zero' := zero_zsmul g
      map_add' := fun a b => add_zsmul g a b },
    by change ((98:ℕ):ℤ) • g = 0; simpa only [natCast_zsmul] using h⟩

private theorem cyclic_apply (g : P × P) (h : (98 : ℕ) • g = 0) (u : ZMod 98) :
    cyclic g h u = u.val • g := by
  conv_lhs => rw [← ZMod.natCast_zmod_val u]
  change ZMod.lift 98 _ ((u.val : ℤ) : ZMod 98) = _
  rw [ZMod.lift_coe]
  change ((u.val:ℕ):ℤ) • g = u.val • g
  simp only [natCast_zsmul]

private theorem killedBasis :
    (98 : ℕ) • g₀ = 0 ∧ (98 : ℕ) • g₁ = 0 ∧ (98 : ℕ) • g₂ = 0 := by
  constructor
  · rw [← ladder_eq 7 98 g₀ (by decide)]
    apply pairData_injective
    decide +kernel
  constructor
  · rw [← ladder_eq 7 98 g₁ (by decide)]
    apply pairData_injective
    decide +kernel
  · rw [← ladder_eq 7 98 g₂ (by decide)]
    apply pairData_injective
    decide +kernel

def hom : C5.V →+ (P × P) where
  toFun q := cyclic g₀ killedBasis.1 q.1 + cyclic g₁ killedBasis.2.1 q.2.1 +
    cyclic g₂ killedBasis.2.2 q.2.2
  map_zero' := by simp
  map_add' a b := by
    rcases a with ⟨a₀,a₁,a₂⟩
    rcases b with ⟨b₀,b₁,b₂⟩
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    abel

theorem hom_eq (q : C5.V) : hom q = combo q := by
  change cyclic g₀ killedBasis.1 q.1 + cyclic g₁ killedBasis.2.1 q.2.1 +
    cyclic g₂ killedBasis.2.2 q.2.2 = _
  rw [combo, cyclic_apply, cyclic_apply, cyclic_apply]
  rw [ladder_eq 7 _ _ ((ZMod.val_lt q.1).trans (by decide : 98 < 2^7)),
      ladder_eq 7 _ _ ((ZMod.val_lt q.2.1).trans (by decide : 98 < 2^7)),
      ladder_eq 7 _ _ ((ZMod.val_lt q.2.2).trans (by decide : 98 < 2^7))]

theorem actual_projection97 (i : Fin 98) :
    difference (coords97 i) = hom (full97.getD i.val 0) := by
  rw [hom_eq, table97]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 50000000 in
private theorem checkSmall2 :
    ∀ a ∈ r₂, ∀ b ∈ r₂, ∀ c ∈ r₂,
    pairData (combo (a,b,c)) = pairData 0 → (a,b,c) = (0 : C5.V) := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 50000000 in
private theorem checkSmall7 :
    ∀ a ∈ r₇, ∀ b ∈ r₇, ∀ c ∈ r₇,
    pairData (combo (a,b,c)) = pairData 0 → (a,b,c) = (0 : C5.V) := by
  decide +kernel

theorem injective_hom : Function.Injective hom := by
  have test2 : ∀ v : C5.V, hom v = 0 → (2 : ℕ) • v = 0 → v = 0 := by
    rintro ⟨a,b,c⟩ he hx
    change ((2 : ℕ) • a,(2 : ℕ) • b,(2 : ℕ) • c) = (0,0,0) at hx
    simp only [Prod.mk.injEq] at hx
    apply checkSmall2 a (killed2 a hx.1) b (killed2 b hx.2.1) c (killed2 c hx.2.2)
    simpa only [hom_eq] using congrArg pairData he
  have test7 : ∀ v : C5.V, hom v = 0 → (7 : ℕ) • v = 0 → v = 0 := by
    rintro ⟨a,b,c⟩ he hx
    change ((7 : ℕ) • a,(7 : ℕ) • b,(7 : ℕ) • c) = (0,0,0) at hx
    simp only [Prod.mk.injEq] at hx
    apply checkSmall7 a (killed7 a hx.1) b (killed7 b hx.2.1) c (killed7 c hx.2.2)
    simpa only [hom_eq] using congrArg pairData he
  intro x y h
  let v : C5.V := x - y
  have hv : hom v = 0 := by rw [show v = x - y from rfl, map_sub, h, sub_self]
  have h98 : (98 : ℕ) • v = 0 := by
    have aux : ∀ t : ZMod 98, (98 : ℕ) • t = 0 := by decide +kernel
    change ((98 : ℕ) • v.1, (98 : ℕ) • v.2.1, (98 : ℕ) • v.2.2) = (0,0,0)
    rw [aux,aux,aux]
  have h49 : (49 : ℕ) • v = 0 :=
    test2 _ (by simp only [map_nsmul,hv,nsmul_zero]) (by rw [smul_smul]; exact h98)
  have h7 : (7 : ℕ) • v = 0 :=
    test7 _ (by simp only [map_nsmul,hv,nsmul_zero]) (by rw [smul_smul]; exact h49)
  exact sub_eq_zero.mp (test7 v hv h7)

end FctCubeSeven.C5.Local97
