import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.ZMod.Basic

/-!
The finite second-order arithmetic for one C7 disk (row 167).
These closed checks are over the quadratic ring modulo 251², not
statements about the global points of the curve. All divisions in
the computation carry explicit inverse checks.
-/
namespace FctCubeSeven.Smooth.Grid251

abbrev R := QuadraticAlgebra (ZMod 63001) (-1) 0
abbrev S := QuadraticAlgebra (ZMod 251) (-1) 0
abbrev Triple (α : Type) := α × α × α

def conjInv (z : R) : R :=
  let s := (z.re ^ 2 + z.im ^ 2)⁻¹
  ⟨z.re * s, -z.im * s⟩

def unitInv (z : R) : Option R :=
  let s := conjInv z
  if z * s = 1 then some s else none

def R251 (z : R) : S := ⟨(z.re.val : ZMod 251), (z.im.val : ZMod 251)⟩

def digit (z : R) : Option S :=
  if R251 z = 0 then
    some ⟨((z.re.val / 251 : ℕ) : ZMod 251), ((z.im.val / 251 : ℕ) : ZMod 251)⟩
  else none

def zeta : R := ⟨32432, 52271⟩

def normalize (p : Triple R) : Option (Triple R) := do
  let inv ← unitInv p.1
  pure (1, p.2.1 * inv, p.2.2 * inv)

def baseO : Triple R := (6581, 7205, 17077)
def baseA : Triple R := (32706, 46830, 27069)
def baseB : Triple R := (39287, 54035, 44146)

def transform (e s : Bool) (p : Triple R) : Triple R :=
  let η := if e then zeta ^ 6 else zeta
  let t := η + η ^ 6
  let l := 1 - t ^ 2
  let (x, y, z) := p
  let (u, v, w) := if s then (x + t * y + l * z, t * x + l * y + z, l * x + y + t * z)
    else p
  (η * u, η ^ 4 * v, η ^ 2 * w)

structure Pt where
  x : R
  y : R
  deriving DecidableEq

def onCurve (p : Pt) : Prop := p.y ^ 2 = p.x ^ 3 - 35 * p.x - 98
instance (p : Pt) : Decidable (onCurve p) := inferInstanceAs (Decidable (_ = _))

def view (e s : Bool) (v : Triple R) : Option Pt := do
  let (x, y, z) := transform e s v
  let t := x * y * z
  let it ← unitInv t
  let u := x ^ 2 * y + y ^ 2 * z + z ^ 2 * x + t
  let v := x * y ^ 2 + y * z ^ 2 + z * x ^ 2
  let w := -3 * u + 2 * v + 4 * t
  let p : Pt := ⟨7 - 4 * u * it, 4 * w * it⟩
  if onCurve p then pure p else none

def step (P Q : Pt) (double : Bool) : Option Pt := do
  let inv ← unitInv (if double then 2 * P.y else P.x - Q.x)
  let m := (if double then 3 * P.x ^ 2 - 35 else P.y - Q.y) * inv
  let x := m ^ 2 - P.x - Q.x
  let H : Pt := ⟨x, m * (P.x - x) - P.y⟩
  if onCurve H then pure H else none

def ladder (P : Pt) : List Bool → Pt → Option Pt
  | [], Q => some Q
  | b :: bs, Q => do
    let D ← step Q Q true
    let T ← if b then step D P false else pure D
    ladder P bs T

def ordBits (o : ℕ) : List Bool :=
  match o with
  | 36 => [false, false, false, true, true]
  | 42 => [false, true, false, false, true]
  | 126 => [true, true, true, true, false, true]
  | 252 => [true, true, true, true, false, true, true]
  | _ => []

def anchorDigit (o : ℕ) (P : Pt) : Option S := do
  let bits := ordBits o
  if bits.foldl (fun a b => 2 * a + if b then 1 else 0) 1 + 1 ≠ o ∨ 252 % o ≠ 0
    then none
  else
    let Q ← ladder P bits P
    if R251 (Q.x - P.x) ≠ 0 ∨ R251 (Q.y + P.y) ≠ 0 then none
    else
      let inv ← unitInv (2 * (-P.y))
      digit ((252 / o : ℕ) * ((Q.x - P.x) * inv))

def tangentDigit (P Q : Pt) : Option S := do
  if R251 (Q.x - P.x) ≠ 0 ∨ R251 (Q.y - P.y) ≠ 0 then none
  else
    let inv ← unitInv (2 * P.y)
    digit (252 * (Q.x - P.x) * inv)

def vectorAnchor (o t : ℕ) (v : Triple R) : Option (Triple S) := do
  let p ← view false false v
  let q ← view true false v
  let r ← view false true v
  let a ← anchorDigit o p
  let b ← anchorDigit o q
  let c ← anchorDigit t r
  pure (a, b, c)

def vectorTangent (b a : Triple R) : Option (Triple S) := do
  let f (e s : Bool) : Option S := do
    let P ← view e s a
    let Q ← view e s b
    tangentDigit P Q
  let x ← f false false
  let y ← f true false
  let z ← f false true
  pure (x, y, z)

def sub (a b : Triple S) : Triple S :=
  (a.1 - b.1, a.2.1 - b.2.1, a.2.2 - b.2.2)

def det (a b c : Triple S) : S :=
  let (x, y, z) := a
  let (u, v, w) := b
  let (s, t, h) := c
  x * (v * h - w * t) - u * (y * h - z * t) + s * (y * w - z * v)

structure Output where
  U : Triple S
  V : Triple S
  W : Triple S
  determinant : S
  deriving DecidableEq

def check : Option Output := do
  let O ← normalize baseO
  let A ← normalize baseA
  let B ← normalize baseB
  let T0 ← vectorAnchor 252 42 O
  let T1 ← vectorAnchor 36 126 A
  let T2 ← vectorAnchor 252 126 B
  let (x, y, z) := O
  let hy := 1 + 3 * y ^ 2 * z
  let hz := y ^ 3 + 3 * z ^ 2
  let W ← vectorTangent (x, y + 251 * hz, z - 251 * hy) O
  let U := sub T1 T0
  let V := sub T2 T0
  pure ⟨U, V, W, det U V W⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
theorem check_one :
    check = some ⟨(⟨184,150⟩, ⟨184,101⟩, ⟨102,224⟩),
      (⟨54,48⟩, ⟨54,203⟩, ⟨185,168⟩),
      (⟨183,224⟩, ⟨183,27⟩, ⟨156,200⟩), ⟨50,198⟩⟩ := by decide +kernel

theorem determinant_unit (O : Output) (h : check = some O) :
    O.determinant ≠ 0 := by
  rw [check_one] at h
  injection h with he
  rw [← he]
  decide +kernel

end FctCubeSeven.Smooth.Grid251
