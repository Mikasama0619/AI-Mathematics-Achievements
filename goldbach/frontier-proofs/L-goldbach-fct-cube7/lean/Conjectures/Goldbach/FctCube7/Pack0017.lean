import Conjectures.Goldbach.FctCube7.SmoothGrid251
import Conjectures.Goldbach.FctCube7.Pack0014
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Abel
import Conjectures.Goldbach.FctCube7.Pack0011

section

/-!
Interpret the finite affine ladder in an actual elliptic group. The
coefficient arithmetic can map into any local quotient of the
valuation subring, including the quotient by 251². An inverse check
is used only when it proves existence of an actual integral inverse.
-/
noncomputable section

namespace FctCubeSeven.Smooth.Grid251

open WeierstrassCurve WeierstrassCurve.Affine C5.Formal

variable {L : Type} [Field L] {T : Type*} [CommRing T]
variable {V : ValuationSubring L} {φ : V →+* T} {F : R →+* T}

def Match (φ : V →+* T) (F : R →+* T) (x : L) (a : R) : Prop :=
  ∃ u : V, V.subtype u = x ∧ φ u = F a

namespace Match
variable {x y : L} {a b : R}

theorem nat (φ : V →+* T) (F : R →+* T) (n : ℕ) : Match φ F (n : L) (n : R) :=
  ⟨(n : V), by rw [map_natCast], by rw [map_natCast, map_natCast]⟩

theorem add (hx : Match φ F x a) (hy : Match φ F y b) : Match φ F (x + y) (a + b) := by
  obtain ⟨u, rfl, hu⟩ := hx
  obtain ⟨v, rfl, hv⟩ := hy
  exact ⟨u + v, map_add _ _ _, by rw [map_add, map_add, hu, hv]⟩

theorem sub (hx : Match φ F x a) (hy : Match φ F y b) : Match φ F (x - y) (a - b) := by
  obtain ⟨u, rfl, hu⟩ := hx
  obtain ⟨v, rfl, hv⟩ := hy
  exact ⟨u - v, map_sub _ _ _, by rw [map_sub, map_sub, hu, hv]⟩

theorem mul (hx : Match φ F x a) (hy : Match φ F y b) : Match φ F (x * y) (a * b) := by
  obtain ⟨u, rfl, hu⟩ := hx
  obtain ⟨v, rfl, hv⟩ := hy
  exact ⟨u * v, map_mul _ _ _, by rw [map_mul, map_mul, hu, hv]⟩

theorem pow (hx : Match φ F x a) (n : ℕ) : Match φ F (x ^ n) (a ^ n) := by
  obtain ⟨u, rfl, hu⟩ := hx
  exact ⟨u ^ n, map_pow _ _ _, by rw [map_pow, map_pow, hu]⟩

theorem inverse [IsLocalHom φ] (hx : Match φ F x a) (h : unitInv a = some b) :
    x ≠ 0 ∧ Match φ F x⁻¹ b := by
  have hI : a * b = 1 := by
    change (if a * conjInv a = 1 then some (conjInv a) else none) = some b at h
    by_cases he : a * conjInv a = 1
    · rw [ite_eq_left he] at h
      exact Option.some.inj h ▸ he
    · rw [ite_eq_right he] at h
      contradiction
  obtain ⟨v, rfl, hv⟩ := hx
  have hm : φ v * F b = 1 := by rw [hv, ← map_mul, hI, map_one]
  obtain ⟨u, rfl⟩ := isUnit_of_map_unit φ v (IsUnit.of_mul_eq_one _ hm)
  refine ⟨(u.isUnit.map V.subtype).ne_zero, ⟨↑(u⁻¹), by simp, ?_⟩⟩
  calc
    φ ↑(u⁻¹) = φ ↑(u⁻¹) * 1 := (mul_one _).symm
    _ = φ ↑(u⁻¹) * (φ (u : V) * F b) := by rw [hm]
    _ = F b := by rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]

end Match

open Match

variable [DecidableEq L]

def MatchesPoint (φ : V →+* T) (F : R →+* T) (P : (E L).Point) (a : Pt) : Prop :=
  ∃ (x y : L) (h : (E L).Nonsingular x y),
    P = .some x y h ∧ Match φ F x a.x ∧ Match φ F y a.y

private theorem checked_some {α β : Type} (C : β → Prop) [DecidablePred C]
    (q : Option α) (g : α → β) (H : β)
    (h : q.bind (fun i => if C (g i) then some (g i) else none) = some H) :
    ∃ i, q = some i ∧ H = g i := by
  cases q with
  | none => contradiction
  | some i =>
    change (if C (g i) then some (g i) else none) = some H at h
    by_cases hi : C (g i)
    · rw [ite_eq_left hi] at h
      exact ⟨i, rfl, (Option.some.inj h).symm⟩
    · rw [ite_eq_right hi] at h
      contradiction

private def stepDen (P Q : Pt) (b : Bool) : R :=
  if b then 2 * P.y else P.x - Q.x

private def stepNum (P Q : Pt) (b : Bool) : R :=
  if b then 3 * P.x ^ 2 - 35 else P.y - Q.y

private def fromSlope (P Q : Pt) (m : R) : Pt :=
  let x := m ^ 2 - P.x - Q.x
  ⟨x, m * (P.x - x) - P.y⟩

private theorem step_data {P Q H : Pt} (b : Bool) (h : step P Q b = some H) :
    ∃ inv : R, unitInv (stepDen P Q b) = some inv ∧
      H = fromSlope P Q (stepNum P Q b * inv) :=
  checked_some onCurve (unitInv (stepDen P Q b))
    (fun i => fromSlope P Q (stepNum P Q b * i)) H h

private theorem match_add_formula
    {x y u v m : L} {p : (E L).Nonsingular x y} {q : (E L).Nonsingular u v}
    {X Y U M : R}
    (hx : Match φ F x X) (hy : Match φ F y Y) (hu : Match φ F u U)
    (hm : Match φ F m M)
    (hNot : ¬ (x = u ∧ y = (E L).negY u v))
    (hSlope : (E L).slope x u y v = m) :
    MatchesPoint φ F (.some x y p + .some u v q)
      ⟨M ^ 2 - X - U, M * (X - (M ^ 2 - X - U)) - Y⟩ := by
  let z := m ^ 2 - x - u
  let w := m * (x - z) - y
  have hZ : (E L).addX x u m = z := by simp only [addX, zero_mul, add_zero, sub_zero, z]
  have hW : (E L).addY x u y m = w := by
    rw [addY, negAddY, hZ]
    simp only [negY, zero_mul, sub_zero, w]
    ring
  have hN : (E L).Nonsingular z w := by
    simpa only [hSlope, hZ, hW] using nonsingular_add p q hNot
  have hZmatch := ((hm.pow 2).sub hx).sub hu
  refine ⟨z, w, hN, ?_, hZmatch, (hm.mul (hx.sub hZmatch)).sub hy⟩
  rw [Point.add_some hNot, Point.some.injEq]
  exact ⟨by rw [hSlope, hZ], by rw [hSlope, hW]⟩

/-- A successful modular secant or doubling step is an actual group
sum, with coordinates matching those in the checked computation. -/
theorem step_sound [IsLocalHom φ] {P Q H : Pt} {p q : (E L).Point} {b : Bool}
    (h : step P Q b = some H) (hp : MatchesPoint φ F p P)
    (hq : MatchesPoint φ F q Q) (hd : b = true → p = q) :
    MatchesPoint φ F (p + q) H := by
  obtain ⟨x, y, p, rfl, hx, hy⟩ := hp
  obtain ⟨u, v, q, rfl, hu, hv⟩ := hq
  obtain ⟨d, hI, hH⟩ := step_data b h
  cases b
  · change unitInv (P.x - Q.x) = some d at hI
    have hInv := (hx.sub hu).inverse hI
    have hne : x ≠ u := sub_ne_zero.mp hInv.1
    rw [hH]
    change MatchesPoint φ F (.some x y p + .some u v q)
      (fromSlope P Q ((P.y - Q.y) * d))
    exact match_add_formula hx hy hu ((hy.sub hv).mul hInv.2)
      (fun h => hne h.1) (by rw [slope_of_X_ne hne, div_eq_mul_inv])
  · have heq := hd rfl
    rw [Point.some.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    change unitInv (2 * P.y) = some d at hI
    have hden := ((Match.nat φ F 2).mul hy).inverse hI
    have hne : y ≠ (E L).negY x y := by
      intro he
      change y = -y - 0 * x - 0 at he
      simp only [zero_mul, sub_zero] at he
      apply hden.1
      linear_combination he
    rw [hH]
    change MatchesPoint φ F (.some x y p + .some x y q)
      (fromSlope P Q ((3 * P.x ^ 2 - 35) * d))
    have hslope : (E L).slope x x y y = (3 * x ^ 2 - 35) * (2 * y)⁻¹ := by
      rw [slope_of_Y_ne rfl hne]
      simp only [negY, zero_mul, sub_zero]
      rw [show y - -y = 2 * y by ring, div_eq_mul_inv]
      ring
    exact match_add_formula hx hy hu
      ((((Match.nat φ F 3).mul (hx.pow 2)).sub (Match.nat φ F 35)).mul hden.2)
      (fun h => hne h.2) hslope

/-- The verified whole finite ladder computes the named multiple in the
actual elliptic group, without any assumption of finite order there. -/
theorem ladder_sound [IsLocalHom φ] {P Q H : Pt} {p : (E L).Point}
    (bs : List Bool) (n : ℕ)
    (h : ladder P bs Q = some H) (hp : MatchesPoint φ F p P)
    (hq : MatchesPoint φ F (n • p) Q) :
    MatchesPoint φ F ((bs.foldl (fun a b => 2 * a + if b then 1 else 0) n) • p) H := by
  induction bs generalizing n Q with
  | nil =>
    simp only [ladder, Option.some.injEq] at h
    simpa only [List.foldl_nil, ← h] using hq
  | cons b bs ih =>
    rw [ladder] at h
    change (step Q Q true).bind
      (fun D => if b then (step D P false).bind (ladder P bs)
        else (some D).bind (ladder P bs)) = some H at h
    cases hD : step Q Q true with
    | none => rw [hD, Option.bind_none] at h; contradiction
    | some D =>
      rw [hD, Option.bind_some] at h
      have hMD := step_sound hD hq hq (fun _ => rfl)
      have h₂ : MatchesPoint φ F ((2 * n) • p) D := by
        rw [two_mul, add_nsmul]
        exact hMD
      cases b
      · change ladder P bs D = some H at h
        change MatchesPoint φ F
          ((bs.foldl (fun a b => 2 * a + if b then 1 else 0) (2 * n + 0)) • p) H
        rw [add_zero]
        exact ih (2 * n) h h₂
      · change (step D P false).bind (ladder P bs) = some H at h
        cases hE : step D P false with
        | none => rw [hE, Option.bind_none] at h; contradiction
        | some G =>
          rw [hE, Option.bind_some] at h
          have hMG := step_sound hE h₂ hp (by intro hb; cases hb)
          have h₃ : MatchesPoint φ F ((2 * n + 1) • p) G := by
            rw [succ_nsmul]
            exact hMG
          exact ih (2 * n + 1) h h₃

end FctCubeSeven.Smooth.Grid251

end
end

section

/-!
Exact interpretation of the modular normalization and cyclic chart.
Together with ladder_sound, a successful affine calculation can start
from the actual projected anchor coordinates rather than a synthetic
elliptic point over a finite ring.
-/
noncomputable section

namespace FctCubeSeven.Smooth.Grid251

open WeierstrassCurve WeierstrassCurve.Affine C5.Formal Octic.Flex
open Matrix

variable {L : Type} [Field L] [DecidableEq L] {T : Type*} [CommRing T]
variable {V : ValuationSubring L} {φ : V →+* T} {F : R →+* T}

def MatchTriple (φ : V →+* T) (F : R →+* T) (p : Triple L) (q : Triple R) : Prop :=
  Match φ F p.1 q.1 ∧ Match φ F p.2.1 q.2.1 ∧ Match φ F p.2.2 q.2.2

theorem normalize_sound [IsLocalHom φ] {p : Triple L} {q a : Triple R}
    (h : normalize q = some a) (hp : MatchTriple φ F p q) :
    p.1 ≠ 0 ∧ MatchTriple φ F (1, p.2.1 / p.1, p.2.2 / p.1) a := by
  cases hi : unitInv q.1 with
  | none => simp [normalize, hi] at h
  | some d =>
    have he : (1, q.2.1 * d, q.2.2 * d) = a := by simpa [normalize, hi] using h
    have hm := hp.1.inverse hi
    rw [← he]
    have h1 : Match φ F (1 : L) (1 : R) := by
      simpa only [Nat.cast_one] using Match.nat φ F 1
    exact ⟨hm.1, h1, by simpa only [div_eq_mul_inv] using hp.2.1.mul hm.2,
      by simpa only [div_eq_mul_inv] using hp.2.2.mul hm.2⟩

def transformOver (ξ : L) (e s : Bool) (p : Triple L) : Triple L :=
  let η := if e then ξ ^ 6 else ξ
  let t := η + η ^ 6
  let l := 1 - t ^ 2
  let (x, y, z) := p
  let (u, v, w) := if s then (x + t * y + l * z, t * x + l * y + z, l * x + y + t * z)
    else p
  (η * u, η ^ 4 * v, η ^ 2 * w)

theorem transform_sound {ξ : L} (hξ : Match φ F ξ zeta) (e s : Bool)
    {p : Triple L} {q : Triple R} (hq : MatchTriple φ F p q) :
    MatchTriple φ F (transformOver ξ e s p) (transform e s q) := by
  let η := if e then ξ ^ 6 else ξ
  let k := if e then zeta ^ 6 else zeta
  have hη : Match φ F η k := by
    cases e
    · exact hξ
    · exact hξ.pow 6
  have ht := hη.add (hη.pow 6)
  have h1 : Match φ F (1 : L) (1 : R) := by
    simpa only [Nat.cast_one] using Match.nat φ F 1
  have hl := h1.sub (ht.pow 2)
  obtain ⟨x, y, z⟩ := p
  obtain ⟨a, b, c⟩ := q
  obtain ⟨hx, hy, hz⟩ := hq
  cases s
  · exact ⟨hη.mul hx, (hη.pow 4).mul hy, (hη.pow 2).mul hz⟩
  · exact ⟨hη.mul ((hx.add (ht.mul hy)).add (hl.mul hz)),
      (hη.pow 4).mul (((ht.mul hx).add (hl.mul hy)).add hz),
      (hη.pow 2).mul (((hl.mul hx).add hy).add (ht.mul hz))⟩

/-- The affine formulas that occur in the successful finite view. -/
def affineAt (p : Triple R) (g : R) : Pt :=
  let (r,t,u) := p
  let T := r*t*u
  let U := r^2*t+t^2*u+u^2*r+T
  let V := r*t^2+t*u^2+u*r^2
  let W := -3*U+2*V+4*T
  ⟨7-4*U*g, 4*W*g⟩

theorem view_payload (e s : Bool) {a : Triple R} {b : Pt} (h : view e s a = some b) :
    ∃ g : R, unitInv ((transform e s a).1*(transform e s a).2.1*(transform e s a).2.2) = some g ∧
      affineAt (transform e s a) g = b := by
  generalize he : transform e s a = p
  unfold view at h
  rw [he] at h
  obtain ⟨r,t,u⟩ := p
  change ((unitInv (r*t*u)).bind (fun g =>
    if onCurve (affineAt (r,t,u) g) then some (affineAt (r,t,u) g) else none)) = some b at h
  obtain ⟨g,hg,hp⟩ := Option.bind_eq_some_iff.mp h
  refine ⟨g,hg,?_⟩
  by_cases hc : onCurve (affineAt (r,t,u) g)
  · rw [ite_eq_left hc] at hp
    exact Option.some.inj hp
  · rw [ite_eq_right hc] at hp
    cases hp

variable [CharZero L]

theorem view_sound (e s : Bool) {a : Triple R} {b : Pt} {p : Triple L}
    (h : view e s a = some b) (hp : MatchTriple φ F p (transform e s a))
    (hK : Octic.klein p.1 p.2.1 p.2.2 = 0) [IsLocalHom φ] :
    MatchesPoint φ F (Cyclic.image p.1 p.2.1 p.2.2 hK) b := by
  obtain ⟨g,hg,hb⟩ := view_payload e s h
  obtain ⟨x, y, z⟩ := p
  generalize ha : transform e s a = q at hp
  rw [ha] at hg hb
  obtain ⟨r,t,u⟩ := q
  obtain ⟨hx,hy,hz⟩ := hp
  have hT := (hx.mul hy).mul hz
  have hInv := hT.inverse hg
  let U := r ^ 2 * t + t ^ 2 * u + u ^ 2 * r + r * t * u
  let D := r * t ^ 2 + t * u ^ 2 + u * r ^ 2
  let W₀ := -3 * U + 2 * D + 4 * (r * t * u)
  let S : Pt := ⟨7 - 4 * U * g, 4 * W₀ * g⟩
  have hS : S = b := hb
  have hU : Match φ F (Cyclic.U x y z) U :=
    (((hx.pow 2).mul hy).add ((hy.pow 2).mul hz)).add ((hz.pow 2).mul hx) |>.add hT
  have hD : Match φ F (Cyclic.V x y z) D :=
    (hx.mul (hy.pow 2)).add (hy.mul (hz.pow 2)) |>.add (hz.mul (hx.pow 2))
  have hm2 : Match φ F (2 : L) (2 : R) := by
    simpa only [Nat.cast_ofNat] using Match.nat φ F 2
  have hm3 : Match φ F (-3 : L) (-3 : R) := by
    simpa only [Nat.cast_zero, Nat.cast_ofNat, zero_sub] using (Match.nat φ F 0).sub (Match.nat φ F 3)
  have hm4 : Match φ F (4 : L) (4 : R) := by
    simpa only [Nat.cast_ofNat] using Match.nat φ F 4
  have hm7 : Match φ F (7 : L) (7 : R) := by
    simpa only [Nat.cast_ofNat] using Match.nat φ F 7
  have hW : Match φ F (Cyclic.W x y z) W₀ := by
    simpa only [Cyclic.W, W₀, mul_assoc] using ((hm3.mul hU).add (hm2.mul hD)).add (hm4.mul hT)
  have hX : Match φ F (Cyclic.X x y z) S.x := by
    simpa only [Cyclic.X, div_eq_mul_inv] using hm7.sub ((hm4.mul hU).mul hInv.2)
  have hY : Match φ F (Cyclic.Y x y z) S.y := by
    simpa only [Cyclic.Y, div_eq_mul_inv] using (hm4.mul hW).mul hInv.2
  rw [← hS]
  refine ⟨Cyclic.X x y z, Cyclic.Y x y z, Cyclic.finite_lift hK hInv.1, ?_, hX, hY⟩
  exact Cyclic.image_finite hK hInv.1


end FctCubeSeven.Smooth.Grid251

end
end

section

/-! Successful finite 251² calculations expose precisely the elliptic
points and digits needed by the actual chart soundness theorems. -/
namespace FctCubeSeven.Smooth.Grid251

/-- The order in which `vectorAnchor` and `vectorTangent` evaluate their
three projections. -/
def calcDirection (j : Fin 3) : Bool × Bool :=
  ![(false, false), (true, false), (false, true)] j

def tripleAt {A : Type} (v : Triple A) (j : Fin 3) : A :=
  ![v.1, v.2.1, v.2.2] j

theorem vectorAnchor_certificate {o t : ℕ} {v : Triple R} {w : Triple S}
    (h : vectorAnchor o t v = some w) :
    ∃ P : Fin 3 → Pt, ∀ j : Fin 3,
      view (calcDirection j).1 (calcDirection j).2 v = some (P j) ∧
      anchorDigit (if j = 2 then t else o) (P j) = some (tripleAt w j) := by
  change (view false false v >>= fun p =>
    view true false v >>= fun q => view false true v >>= fun r =>
    anchorDigit o p >>= fun a => anchorDigit o q >>= fun b =>
    anchorDigit t r >>= fun c => some (a, b, c)) = some w at h
  obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp h
  have hw : (a, b, c) = w := Option.some.inj h
  subst w
  refine ⟨![p, q, r], ?_⟩
  intro j
  fin_cases j
  · exact ⟨hp, ha⟩
  · exact ⟨hq, hb⟩
  · exact ⟨hr, hc⟩

theorem vectorTangent_certificate {a b : Triple R} {w : Triple S}
    (h : vectorTangent b a = some w) :
    ∃ P Q : Fin 3 → Pt, ∀ j : Fin 3,
      view (calcDirection j).1 (calcDirection j).2 a = some (P j) ∧
      view (calcDirection j).1 (calcDirection j).2 b = some (Q j) ∧
      tangentDigit (P j) (Q j) = some (tripleAt w j) := by
  let test (e s : Bool) : Option S :=
    view e s a >>= fun p => view e s b >>= fun q => tangentDigit p q
  have unpack (e s : Bool) (d : S) (he : test e s = some d) :
      ∃ p q : Pt, view e s a = some p ∧ view e s b = some q ∧ tangentDigit p q = some d := by
    change (view e s a >>= fun p => view e s b >>= fun q => tangentDigit p q) = some d at he
    obtain ⟨p, hp, he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨q, hq, he⟩ := Option.bind_eq_some_iff.mp he
    exact ⟨p, q, hp, hq, he⟩
  change (test false false >>= fun x =>
    test true false >>= fun y => test false true >>= fun z => some (x, y, z)) = some w at h
  obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨z, hz, h⟩ := Option.bind_eq_some_iff.mp h
  have hw : (x, y, z) = w := Option.some.inj h
  subst w
  obtain ⟨p₀, q₀, hp₀, hq₀, h₀⟩ := unpack false false x hx
  obtain ⟨p₁, q₁, hp₁, hq₁, h₁⟩ := unpack true false y hy
  obtain ⟨p₂, q₂, hp₂, hq₂, h₂⟩ := unpack false true z hz
  refine ⟨![p₀, p₁, p₂], ![q₀, q₁, q₂], ?_⟩
  intro j
  fin_cases j
  · exact ⟨hp₀, hq₀, h₀⟩
  · exact ⟨hp₁, hq₁, h₁⟩
  · exact ⟨hp₂, hq₂, h₂⟩

end FctCubeSeven.Smooth.Grid251

end

section

/-! Finite C10 tangent digits for the original-plane step
(1,m+251,251). The two nonzero determinants here require the
separate actual anchor and tangent comparisons to prove uniqueness. -/
namespace FctCubeSeven.Smooth.Grid251
open Matrix
open scoped Matrix

def c10RawAnchor (b:Bool) : Triple R :=
  if b then (25850,48586,3984) else (28665,2810,49737)

def c10RawStep (b:Bool) : Triple R :=
  if b then (40157,40805,19797) else (42972,58030,2549)

def c10SourceW (b:Bool) : Triple S :=
  if b then (⟨47,89⟩,⟨47,162⟩,⟨161,183⟩) else (⟨95,199⟩,⟨95,52⟩,⟨196,85⟩)

def c10SourceU : Triple S := (⟨143,208⟩,⟨143,43⟩,⟨50,83⟩)

def c10SourceV : Triple S := (⟨49,39⟩,⟨49,212⟩,⟨29,63⟩)

theorem c10_source_det (b:Bool) : det c10SourceU c10SourceV (c10SourceW b)=
    (if b then ⟨21,43⟩ else ⟨7,98⟩) := by
  cases b <;> decide +kernel

theorem c10_source_det_nonzero (b:Bool) : det c10SourceU c10SourceV (c10SourceW b)≠0 := by
  rw [c10_source_det]
  cases b <;> decide +kernel



def c10AnchorPts (b : Bool) : Fin 3 → Pt :=
  if b then
    ![⟨⟨41761,61250⟩,⟨32100,38952⟩⟩, ⟨⟨41761,1751⟩,⟨32100,24049⟩⟩,
      ⟨⟨22144,37963⟩,⟨10493,35530⟩⟩]
  else
    ![⟨⟨4736,12009⟩,⟨1718,28089⟩⟩, ⟨⟨4736,50992⟩,⟨1718,34912⟩⟩,
      ⟨⟨62008,24107⟩,⟨62080,62109⟩⟩]

def c10TrialPts (b : Bool) : Fin 3 → Pt :=
  if b then
    ![⟨⟨53307,45186⟩,⟨55694,38450⟩⟩, ⟨⟨53307,17815⟩,⟨55694,24551⟩⟩,
      ⟨⟨50758,29680⟩,⟨2461,52347⟩⟩]
  else
    ![⟨⟨1473,59197⟩,⟨2471,54193⟩⟩, ⟨⟨1473,3804⟩,⟨2471,8808⟩⟩,
      ⟨⟨47450,32390⟩,⟨50283,3124⟩⟩]

def c10AnchorOrd (b : Bool) (j : Fin 3) : ℕ :=
  if b && decide (j = 2) then 126 else 252

def c10AnchorTop (b : Bool) : Triple S :=
  if b then (⟨68,10⟩,⟨68,241⟩,⟨231,130⟩) else (⟨176,53⟩,⟨176,198⟩,⟨181,47⟩)

theorem c10_anchor_view (b : Bool) (j : Fin 3) :
    view (calcDirection j).1 (calcDirection j).2 (c10RawAnchor b) =
      some (c10AnchorPts b j) := by
  cases b <;> fin_cases j <;> decide +kernel

theorem c10_trial_view (b : Bool) (j : Fin 3) :
    view (calcDirection j).1 (calcDirection j).2 (c10RawStep b) =
      some (c10TrialPts b j) := by
  cases b <;> fin_cases j <;> decide +kernel

private theorem c10_anchor_top_o (j : Fin 3) :
    anchorDigit (c10AnchorOrd false j) (c10AnchorPts false j) =
      some (tripleAt (c10AnchorTop false) j) := by
  fin_cases j <;> decide +kernel

private theorem c10_anchor_top_a (j : Fin 3) :
    anchorDigit (c10AnchorOrd true j) (c10AnchorPts true j) =
      some (tripleAt (c10AnchorTop true) j) := by
  fin_cases j <;> decide +kernel

theorem c10_anchor_digit (b : Bool) (j : Fin 3) :
    anchorDigit (c10AnchorOrd b j) (c10AnchorPts b j) =
      some (tripleAt (c10AnchorTop b) j) := by
  cases b
  · exact c10_anchor_top_o j
  · exact c10_anchor_top_a j

theorem c10_tangent_digit (b : Bool) (j : Fin 3) :
    tangentDigit (c10AnchorPts b j) (c10TrialPts b j) = some (tripleAt (c10SourceW b) j) := by
  cases b <;> fin_cases j <;> decide +kernel

theorem c10_u_entry (j : Fin 3) :
    tripleAt (c10AnchorTop true) j - tripleAt (c10AnchorTop false) j =
      tripleAt c10SourceU j := by
  fin_cases j <;> decide +kernel

theorem c10_v_entry (j : Fin 3) :
    (-4 : S) * tripleAt (c10AnchorTop false) j = tripleAt c10SourceV j := by
  fin_cases j <;> decide +kernel

def c10SourceMatrix (b : Bool) : Matrix (Fin 3) (Fin 3) S :=
  fun i j => ![tripleAt c10SourceU i, tripleAt c10SourceV i, tripleAt (c10SourceW b) i] j

theorem c10_matrix_det (b : Bool) :
    (c10SourceMatrix b).det = det c10SourceU c10SourceV (c10SourceW b) := by
  rw [Matrix.det_fin_three]
  cases b <;> decide +kernel

theorem c10_matrix_unit (b : Bool) : IsUnit (c10SourceMatrix b).det := by
  rw [c10_matrix_det, c10_source_det]
  cases b
  · exact IsUnit.of_mul_eq_one (⟨83,93⟩ : S) (by decide +kernel)
  · exact IsUnit.of_mul_eq_one (⟨195,31⟩ : S) (by decide +kernel)

end FctCubeSeven.Smooth.Grid251

end

section

/-!
Exact coefficient and digit semantics for the closed arithmetic.
The quadratic ring maps into any target ring equipped with a root
of minus one. Detecting a digit modulo 251² entails the corresponding
ring equality, not just a statement about the chosen representatives.
-/
namespace FctCubeSeven.Smooth.Grid251

variable {A B : Type*} [CommRing A] [CommRing B]

def quadraticHom (f : A →+* B) (I : B) (hI : I ^ 2 = -1) :
    QuadraticAlgebra A (-1) 0 →+* B where
  toFun z := f z.re + f z.im * I
  map_zero' := by simp
  map_one' := by simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_add' z w := by
    simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, map_add, add_mul]
    ring
  map_mul' z w := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, map_add, map_mul,
      map_neg, map_one, zero_mul, add_zero]
    linear_combination -(f z.im) * f w.im * hI

theorem quadraticHom_apply (f : A →+* B) (I : B) (hI : I ^ 2 = -1)
    (z : QuadraticAlgebra A (-1) 0) :
    quadraticHom f I hI z = f z.re + f z.im * I := rfl

def liftDigit (a : S) : R := ⟨(a.re.val : ZMod 63001), (a.im.val : ZMod 63001)⟩

private theorem digit_component (a : ZMod 63001) (h : (a.val : ZMod 251) = 0) :
    a = (251 : ZMod 63001) * ((a.val / 251 : ℕ) : ZMod 63001) := by
  have ha := (ZMod.natCast_eq_zero_iff a.val 251).mp h
  have hd : 251 * (a.val / 251) = a.val := Nat.mul_div_cancel' ha
  exact (ZMod.natCast_zmod_val a).symm.trans (by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using congrArg (fun n : ℕ => (n : ZMod 63001)) hd.symm)

theorem digit_sound {a : R} {b : S} (h : digit a = some b) :
    a = (251 : R) * liftDigit b := by
  unfold digit at h
  split at h
  · rename_i ha
    injection h with hb
    have hre := congrArg (fun z : S => z.re) ha
    have him := congrArg (fun z : S => z.im) ha
    change (a.re.val : ZMod 251) = 0 at hre
    change (a.im.val : ZMod 251) = 0 at him
    have hR : a.re.val / 251 < 251 := Nat.div_lt_of_lt_mul a.re.val_lt
    have hI : a.im.val / 251 < 251 := Nat.div_lt_of_lt_mul a.im.val_lt
    have h251Re : (251 : R).re = (251 : ZMod 63001) := QuadraticAlgebra.re_ofNat 251
    have h251Im : (251 : R).im = 0 := QuadraticAlgebra.im_ofNat 251
    rw [← hb]
    ext
    · simpa [liftDigit, h251Re, h251Im, ZMod.val_natCast_of_lt hR] using digit_component a.re hre
    · simpa [liftDigit, h251Re, h251Im, ZMod.val_natCast_of_lt hI] using digit_component a.im him
  · contradiction

theorem checked_det_isUnit (O : Output) (h : check = some O) : IsUnit O.determinant := by
  rw [check_one] at h
  injection h with he
  rw [← he]
  exact IsUnit.of_mul_eq_one (⟨107, 8⟩ : S) (by decide +kernel)

end FctCubeSeven.Smooth.Grid251

end

section

/-! C9 finite 251² option certificates for its two actual mark vectors.
The values here become geometric leading digits only by a separate
soundness and chart comparison theorem. -/
namespace FctCubeSeven.C9.Odd

open Matrix Smooth.Grid251

def rawMark251 (s : Bool) : Triple R :=
  if s then (60734,47305,41758) else (40952,47559,61193)

def normMark251 (s : Bool) : Triple R :=
  if s then (1,62202,57091) else (1,42229,56995)

def anchorDigits251 (s : Bool) : Triple S :=
  if s then (⟨50,229⟩,⟨50,22⟩,⟨167,132⟩) else (⟨49,241⟩,⟨49,10⟩,⟨93,215⟩)

def tangentDigits251 (s : Bool) : Triple S :=
  if s then (⟨179,58⟩,⟨179,193⟩,⟨153,241⟩) else (⟨71,151⟩,⟨71,100⟩,⟨202,206⟩)

def trial251 (s : Bool) : Triple R :=
  let (x,y,z) := normMark251 s
  (x,y+251*(y^3+3*z^2),z-251*(1+3*y^2*z))

theorem normalize_marks : ∀ s : Bool, normalize (rawMark251 s) = some (normMark251 s) := by
  intro s
  cases s <;> decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
theorem anchor_certificate251 (s : Bool) :
    vectorAnchor 252 252 (normMark251 s) = some (anchorDigits251 s) := by
  cases s <;> decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
theorem tangent_certificate251 (s : Bool) :
    vectorTangent (trial251 s) (normMark251 s) = some (tangentDigits251 s) := by
  cases s <;> decide +kernel

private def comp (v : Triple S) (i : Fin 3) : S := ![v.1,v.2.1,v.2.2] i

def leadingMatrix251 (s : Bool) : Matrix (Fin 3) (Fin 3) S :=
  fun i j => (![comp (Smooth.Grid251.sub (anchorDigits251 true) (anchorDigits251 false)) i,
    -4*comp (anchorDigits251 false) i,comp (tangentDigits251 s) i] : Fin 3 → S) j

def literalMatrix251 (s : Bool) : Matrix (Fin 3) (Fin 3) S :=
  if s then
    !![⟨1,239⟩,⟨55,40⟩,⟨179,58⟩;
       ⟨1,12⟩,⟨55,211⟩,⟨179,193⟩;
       ⟨74,168⟩,⟨130,144⟩,⟨153,241⟩]
  else
    !![⟨1,239⟩,⟨55,40⟩,⟨71,151⟩;
       ⟨1,12⟩,⟨55,211⟩,⟨71,100⟩;
       ⟨74,168⟩,⟨130,144⟩,⟨202,206⟩]

theorem matrix_literal (s : Bool) : leadingMatrix251 s = literalMatrix251 s := by
  funext i j
  cases s <;> fin_cases i <;> fin_cases j <;> decide +kernel

theorem finite_matrix_unit (s : Bool) : IsUnit (leadingMatrix251 s).det := by
  rw [matrix_literal]
  cases s
  · refine IsUnit.of_mul_eq_one (⟨97,148⟩ : S) ?_
    rw [Matrix.det_fin_three]
    decide +kernel
  · refine IsUnit.of_mul_eq_one (⟨38,221⟩ : S) ?_
    rw [Matrix.det_fin_three]
    decide +kernel

end FctCubeSeven.C9.Odd

end

section

/-! Three protected C7 rows in the 251-squared frame.
The order used for each projection is explicit. The two fixed columns
are differences from the origin for this curve. -/
namespace FctCubeSeven.Smooth.C7Actual

open Matrix Grid251

def normalized7 : Fin 3 → Triple R :=
  ![(1, 37279, 16411), (1, 34270, 29132), (1, 5877, 33446)]

def frameImage : Fin 3 → Triple R := ![baseO, baseA, baseB]

theorem normalize_marks (b : Fin 3) :
    normalize (frameImage b) = some (normalized7 b) := by
  fin_cases b <;> decide +kernel

def anchorDigits7 : Fin 3 → Triple S :=
  ![(⟨66,76⟩, ⟨66,175⟩, ⟨242,153⟩),
    (⟨250,226⟩, ⟨250,25⟩, ⟨93,126⟩),
    (⟨120,124⟩, ⟨120,127⟩, ⟨176,70⟩)]

def tangentDigits7 : Fin 3 → Triple S :=
  ![(⟨183,224⟩, ⟨183,27⟩, ⟨156,200⟩),
    (⟨127,132⟩, ⟨127,119⟩, ⟨26,126⟩),
    (⟨185,48⟩, ⟨185,203⟩, ⟨71,113⟩)]

def ordA : Fin 3 → ℕ := ![252,36,252]
def ordB : Fin 3 → ℕ := ![42,126,126]

def trial7 (b : Fin 3) : Triple R :=
  let (x,y,z) := normalized7 b
  (x, y + 251 * (y^3 + 3*z^2), z - 251 * (1 + 3*y^2*z))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
theorem anchor_certificate7 (b : Fin 3) :
    vectorAnchor (ordA b) (ordB b) (normalized7 b) = some (anchorDigits7 b) := by
  fin_cases b <;> decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
theorem tangent_certificate7 (b : Fin 3) :
    vectorTangent (trial7 b) (normalized7 b) = some (tangentDigits7 b) := by
  fin_cases b <;> decide +kernel

def matrix7 (b : Fin 3) : Matrix (Fin 3) (Fin 3) S :=
  fun i j => (![tripleAt (anchorDigits7 1) i - tripleAt (anchorDigits7 0) i,
    tripleAt (anchorDigits7 2) i - tripleAt (anchorDigits7 0) i,
    tripleAt (tangentDigits7 b) i] : Fin 3 → S) j

theorem matrix_unit7 (b : Fin 3) : IsUnit (matrix7 b).det := by
  fin_cases b
  · refine IsUnit.of_mul_eq_one (⟨107,8⟩ : S) ?_
    rw [Matrix.det_fin_three]
    decide +kernel
  · refine IsUnit.of_mul_eq_one (⟨108,245⟩ : S) ?_
    rw [Matrix.det_fin_three]
    decide +kernel
  · refine IsUnit.of_mul_eq_one (⟨176,46⟩ : S) ?_
    rw [Matrix.det_fin_three]
    decide +kernel

theorem finite_dy_inverse (b : Fin 3) :
    ∃ c : R, unitInv (1+3*(normalized7 b).2.1^2*(normalized7 b).2.2) = some c := by
  refine ⟨conjInv (1+3*(normalized7 b).2.1^2*(normalized7 b).2.2), ?_⟩
  fin_cases b <;> decide +kernel

end FctCubeSeven.Smooth.C7Actual

end

section

namespace FctCubeSeven.Smooth.C7Actual

open Octic Matrix Grid251

def markZ : Fin 3 → Pull.V ℤ := ![![0,1,0], ![0,0,1], ![0,1,1]]

def mark (b : Fin 3) : Pull.V ℚ := fun j => (markZ b j : ℚ)

def frame7 : Pull.M ℤ :=
  !![1812,6581,32706; 39339,7205,46830; 5861,17077,27069]

def row7 : Fin 3 → ℕ := ![167,182,24]

def ratio : Fin 3 → ℤ × ℕ :=
  ![(-1,8),(2827145944,4902227890625),(-443688652450511,410338673)]

theorem mark_quartic (b : Fin 3) : Pull.fi 6 (mark b) = 0 := by
  fin_cases b <;> decide +kernel

theorem mark_mem (b : Fin 3) : (6, mark b 0, mark b 1, mark b 2, ratio b) ∈ PointTable := by
  fin_cases b <;> decide +kernel

theorem unit_mark (b : Fin 3) : ∃ j : Fin 3, mark b j = 1 := by
  fin_cases b
  · exact ⟨1, by decide +kernel⟩
  · exact ⟨2, by decide +kernel⟩
  · exact ⟨1, by decide +kernel⟩

theorem frame_hits (b : Fin 3) :
    let v := frame7 *ᵥ markZ b
    ((v 0 : R), (v 1 : R), (v 2 : R)) = frameImage b := by
  fin_cases b <;> decide +kernel

theorem known_of_equal_incl_rays {K : Type} [Field K] [CharZero K]
    {q : Pull.V ℚ} (b : Fin 3) {c d : K} (hc : c ≠ 0) (hd : d ≠ 0)
    (h : c • (Pull.incl q : Pull.V K) = d • Pull.incl (mark b)) :
    KnownPoint 6 (q 0) (q 1) (q 2) := by
  obtain ⟨j,hj⟩ := unit_mark b
  have he (i : Fin 3) : c * (q i : K) = d * (mark b i : K) := congrFun h i
  have hr := he j
  rw [hj, Rat.cast_one, mul_one] at hr
  have hq : q j ≠ 0 := by
    intro h0
    rw [h0, Rat.cast_zero, mul_zero] at hr
    exact hd hr.symm
  have hv (i : Fin 3) : q i = q j * mark b i := by
    have hx := he i
    rw [← hr, mul_assoc] at hx
    exact_mod_cast mul_left_cancel₀ hc hx
  exact ⟨_, _, _, _, mark_mem b, q j, hq, hv 0, hv 1, hv 2⟩

def recentered (b : Fin 3) (a h k : ℤ) : Fin 3 → ℤ :=
  ![if b = 1 then a-h else -h, if b = 2 then a-k else -k, a]

theorem center_relation {G : Type} [AddCommGroup G] {P O A B : G} {a h k : ℤ}
    (hR : a • (P - O) = h • (A - O) + k • (B - O)) (b : Fin 3) :
    recentered b a h k 0 • (A - O) + recentered b a h k 1 • (B - O) +
      a • (P - (![O,A,B] : Fin 3 → G) b) = 0 := by
  have hz := sub_eq_zero.mpr hR
  fin_cases b
  · change (-h) • (A-O) + (-k) • (B-O) + a • (P-O) = 0
    rw [← hz]
    simp only [neg_zsmul]
    abel
  · change (a-h) • (A-O) + (-k) • (B-O) + a • (P-A) = 0
    rw [← hz]
    simp only [sub_zsmul,neg_zsmul,zsmul_sub]
    abel
  · change (-h) • (A-O) + (a-k) • (B-O) + a • (P-B) = 0
    rw [← hz]
    simp only [sub_zsmul,neg_zsmul,zsmul_sub]
    abel

end FctCubeSeven.Smooth.C7Actual

end

section

/-!
Second-order normalized 251-adic charts of the two tenth-curve marks.
The tangent direction is the one shared by the seventh through ninth
curves. Its scaling relative to the original-plane step is 208 or 66.
All finite statements below refer to the quadratic rings only.
-/
namespace FctCubeSeven.Smooth.Grid251
open Matrix

def normalized10 (b : Bool) : Triple R :=
  if b then (1, 36, 41593) else (1, 2132, 12536)

def trial10 (b : Bool) : Triple R :=
  let (x,y,z) := normalized10 b
  (x, y + 251 * (y^3 + 3*z^2), z - 251 * (1 + 3*y^2*z))

def tangentDigits10 (b : Bool) : Triple S :=
  if b then (⟨90,101⟩, ⟨90,150⟩, ⟨84,30⟩)
  else (⟨182,228⟩, ⟨182,23⟩, ⟨106,110⟩)

theorem normalize_chart10 (b : Bool) : normalize (c10RawAnchor b) = some (normalized10 b) := by
  cases b <;> decide +kernel

theorem norm_view10 (b : Bool) (j : Fin 3) :
    view (calcDirection j).1 (calcDirection j).2 (normalized10 b) =
      some (c10AnchorPts b j) := by
  cases b <;> fin_cases j <;> decide +kernel

theorem chart_dy_unit10 (b : Bool) :
    ∃ c : R, unitInv (1 + 3*(normalized10 b).2.1^2*(normalized10 b).2.2) = some c := by
  refine ⟨if b then 48958 else 52812, ?_⟩
  cases b <;> decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
theorem chart_tangent10 (b : Bool) :
    vectorTangent (trial10 b) (normalized10 b) = some (tangentDigits10 b) := by
  cases b <;> decide +kernel

def normalizedMatrix10 (b : Bool) : Matrix (Fin 3) (Fin 3) S :=
  fun i j => ![tripleAt c10SourceU i, tripleAt c10SourceV i, tripleAt (tangentDigits10 b) i] j

theorem normalizedMatrix10_unit (b : Bool) : IsUnit (normalizedMatrix10 b).det := by
  cases b
  · refine IsUnit.of_mul_eq_one (⟨144,243⟩ : S) ?_
    rw [Matrix.det_fin_three]
    decide +kernel
  · refine IsUnit.of_mul_eq_one (⟨60,164⟩ : S) ?_
    rw [Matrix.det_fin_three]
    decide +kernel

end FctCubeSeven.Smooth.Grid251

end
