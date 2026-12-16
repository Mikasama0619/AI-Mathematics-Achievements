import Conjectures.Goldbach.FctCube7.GoodModel
import Conjectures.Goldbach.FctCube7.RegularSeven

/-!
The unrotated quotient at 13. Reflection only uses three coefficients
in the cubic algebra; the actual elliptic coordinates are in the prime field.
-/
namespace FctCubeSeven.C5.Local13

open Matrix FctCubeSeven.Octic FctCubeSeven.Octic.Flex
open KleinTensor FctCubeSeven.C5.Octic Cyclic WeierstrassCurve.Affine

instance : Fact (Nat.Prime 13) := ⟨by decide⟩

abbrev F₁₃ := ZMod 13

structure Cub where
  a : F₁₃
  b : F₁₃
  c : F₁₃
  deriving DecidableEq

def scalar (x : F₁₃) : Cub := ⟨x, 0, 0⟩

instance (n : ℕ) : OfNat Cub n := ⟨scalar n⟩
instance : Zero Cub := ⟨scalar 0⟩
instance : One Cub := ⟨scalar 1⟩
instance : Add Cub := ⟨fun x y => ⟨x.a+y.a, x.b+y.b, x.c+y.c⟩⟩
instance : Neg Cub := ⟨fun x => ⟨-x.a,-x.b,-x.c⟩⟩
instance : Sub Cub := ⟨fun x y => x + -y⟩

def product (x y : Cub) : Cub :=
  let s := x.b*y.c + x.c*y.b
  let t := x.c*y.c
  ⟨x.a*y.a + 10*s + 10*t,
   x.a*y.b+x.b*y.a + 8*s + 18*t,
   x.a*y.c+x.b*y.b+x.c*y.a + s + 9*t⟩

instance : Mul Cub := ⟨product⟩

def power (x : Cub) : ℕ → Cub
  | 0 => 1
  | n+1 => power x n * x

instance : Pow Cub ℕ := ⟨power⟩

section Evaluation

variable {L : Type} [Field L] (f : F₁₃ →+* L) {r : L}

def ev (r : L) (z : Cub) : L := f z.a + f z.b*r + f z.c*r^2

@[simp] theorem ev_scalar (x : F₁₃) : ev f r (scalar x) = f x := by simp [ev,scalar]

@[simp] theorem ev_num (n : ℕ) :
    ev f r (OfNat.ofNat n : Cub) = (n : L) := by
  change ev f r (scalar (n:F₁₃)) = _
  simp only [ev_scalar, map_natCast]

@[simp] theorem ev_one : ev f r (1:Cub) = 1 := by simp [show (1:Cub) = scalar 1 from rfl]

@[simp] theorem ev_add (u v : Cub) : ev f r (u+v) = ev f r u + ev f r v := by
  change f (u.a+v.a)+f (u.b+v.b)*r+f (u.c+v.c)*r^2 = _
  simp only [ev,map_add]
  ring

@[simp] theorem ev_sub (u v : Cub) : ev f r (u-v) = ev f r u - ev f r v := by
  change f (u.a + -v.a)+f (u.b + -v.b)*r+f (u.c + -v.c)*r^2 = _
  simp only [ev,map_add,map_neg]
  ring

theorem ev_mul (hr : r^3 = r^2 + 8*r + 10) (u v : Cub) :
    ev f r (u*v) = ev f r u * ev f r v := by
  have h₄ : r^4 = 9*r^2 + 18*r + 10 := by
    linear_combination (r+1)*hr
  change ev f r (product u v) = _
  simp only [ev, product, map_add, map_mul, map_ofNat]
  linear_combination -(f u.b * f v.c + f u.c * f v.b) * hr - (f u.c * f v.c) * h₄

theorem ev_pow (hr : r^3 = r^2 + 8*r + 10) (u : Cub) (n : ℕ) :
    ev f r (u^n) = (ev f r u)^n := by
  induction n with
  | zero => simp [show u^(0:ℕ)=1 from rfl]
  | succ n ih =>
    change ev f r (u^n * u) = _
    rw [ev_mul f hr, ih, pow_succ]

theorem ev_nonzero (hr : r^3 = r^2 + 8*r + 10) (u v : Cub) (h : u*v=1) :
    ev f r u ≠ 0 := by
  have e := congrArg (ev f r) h
  rw [ev_mul f hr,ev_one] at e
  exact left_ne_zero_of_mul_eq_one e

end Evaluation

def trival (q : Tri) : Cub := ⟨Row.value 4 q.a, Row.value 4 q.b, Row.value 4 q.c⟩

theorem ev_trival {L : Type} [Field L] (f : F₁₃ →+* L) (r : L) (q : Tri) :
    ev f r (trival q) = Tri.value (4:L) r q := by
  simp only [ev,trival,Tri.value,Row.value_map,map_ofNat]

def Dcoeff : Fin 3 → Fin 3 → Cub :=
  !![⟨0,2,0⟩,⟨1,0,0⟩,⟨4,7,5⟩;
     ⟨0,6,0⟩,⟨12,9,1⟩,⟨0,4,7⟩;
     ⟨0,5,0⟩,⟨7,10,10⟩,⟨3,8,12⟩]

def primitiveR : Cub := ⟨0,1,0⟩
def ell : Cub := ⟨12,9,1⟩
def beta : Cub := ⟨7,10,10⟩
def adj : Cub := trival record5.a * ell^2
def nrm : Cub := (trival record5.a)^2 * trival record5.c

def tensor : Fin 3 → Fin 3 → Cub :=
  !![trival record5.u.m100,trival record5.u.m010,trival record5.u.m001;
     trival record5.v.m100,trival record5.v.m010,trival record5.v.m001;
     trival record5.w.m100,trival record5.w.m010,trival record5.w.m001]

set_option maxHeartbeats 6000000 in
theorem seedData :
    ((4:F₁₃)^8 = Row.value 4 record5.T) ∧
    (primitiveR ^ 3 = trival record5.A) ∧
    (ell ^ 7 * nrm = (trival record5.b)^3) ∧
    (nrm * (⟨7,1,8⟩:Cub) = 1) ∧
    (beta * adj = trival record5.b) ∧
    (adj * (⟨9,9,9⟩:Cub) = 1) ∧
    ((record5.W : F₁₃) ≠ 0) ∧
    ∀ i j : Fin 3,
      (![1,ell,beta] i * tensor i j = scalar (record5.W:F₁₃) * Dcoeff i j) := by
  decide +kernel

section Realize

variable {L : Type} [Field L] (f : F₁₃ →+* L) (r : L)

def D : Octic.Pull.M L := Matrix.of fun i j => ev f r (Dcoeff i j)

theorem residue_seed {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    {V : ValuationSubring k} (ρ : V →+* L) [IsLocalHom ρ]
    (hr : r^3 = r^2 + 8*r + 10) :
    ∃ (t : V) (A : Octic.Pull.M V) (d : k), d ≠ 0 ∧
      Entry.Represents record5 (V.subtype t) (d • A.map V.subtype) ∧
      ∀ i j, ρ (A i j) = D f r i j := by
  have hypot := congrArg f seedData.1
  have hrou := congrArg (ev f r) seedData.2.1
  have hell := congrArg (ev f r) seedData.2.2.1
  have hbeta := congrArg (ev f r) seedData.2.2.2.2.1
  have he (u : Cub) (n : ℕ) := ev_pow f hr u n
  have hr' : ev f r primitiveR = r := by simp [ev,primitiveR]
  have hnorm : ev f r nrm = Good.Seeds.normFactor record5 (4:L) r := by
    simp only [nrm, ev_mul f hr, he, ev_trival, Good.Seeds.normFactor]
  have hadj : ev f r adj = Good.Seeds.adjFactor record5 (4:L) r (ev f r ell) := by
    simp only [adj, ev_mul f hr, he, ev_trival, Good.Seeds.adjFactor]
  apply Good.Seeds.residue_model record5_ok (t:=4) (r:=r) (l:=ev f r ell) (b:=ev f r beta) (ρ:=ρ)
  · simpa only [map_pow,Row.value_map,map_ofNat] using hypot
  · simpa only [he,ev_trival,hr'] using hrou
  · simpa only [ev_mul f hr, he, ev_trival, hnorm] using hell
  · rw [←hnorm]
    exact ev_nonzero f hr _ _ seedData.2.2.2.1
  · simpa only [ev_mul f hr,ev_trival,hadj] using hbeta
  · rw [←hadj]
    exact ev_nonzero f hr _ _ seedData.2.2.2.2.2.1
  · simpa only [map_intCast,map_zero] using f.injective.ne seedData.2.2.2.2.2.2.1
  · intro i j
    have h := congrArg (ev f r) (seedData.2.2.2.2.2.2.2 i j)
    simp only [ev_mul f hr,ev_scalar,map_intCast] at h
    fin_cases i <;> fin_cases j <;>
      simpa [Good.Seeds.rowMul,tensor,Entry.model,KleinTensor.rows,KleinTensor.line,
        D,ev_trival] using h

end Realize

def chart13 (i : Fin 14) : C5.Pt := (rows13.getD i.val ((0,0,0),0,0)).1

def data13 : Fin 14 → (F₁₃ × F₁₃) × Cub :=
  ![((6,8),⟨12,7,3⟩),((11,4),⟨5,4,11⟩),((9,11),⟨4,11,1⟩),
    ((12,12),⟨6,10,8⟩),((2,10),⟨11,1,6⟩),((9,11),⟨7,3,5⟩),
    ((2,10),⟨3,5,4⟩),((12,1),⟨4,11,1⟩),((9,11),⟨9,2,12⟩),
    ((12,1),⟨7,3,5⟩),((2,10),⟨11,1,6⟩),((11,4),⟨5,4,11⟩),
    ((11,4),⟨12,7,3⟩),((12,1),⟨7,3,5⟩)]

def vCoeff (q : C5.Pt) (i : Fin 3) : Cub :=
  Dcoeff i 0 * scalar q.1 + Dcoeff i 1 * scalar q.2.1 + Dcoeff i 2 * scalar q.2.2

def H (x y z : Cub) := x*y*z
def U (x y z : Cub) := x^2*y+y^2*z+z^2*x+x*y*z
def V' (x y z : Cub) := x*y^2+y*z^2+z*x^2
def W (x y z : Cub) := 0-3*U x y z + 2*V' x y z + 4*H x y z

set_option maxHeartbeats 6000000 in
theorem chartData : ∀ i : Fin 14,
    let q := chart13 i
    let x := vCoeff q 0
    let y := vCoeff q 1
    let z := vCoeff q 2
    let c := data13 i
    x^3*y + y^3*z + z^3*x = 0 ∧
      H x y z * c.2 = 1 ∧
      7*H x y z - 4*U x y z = scalar c.1.1 * H x y z ∧
      4*W x y z = scalar c.1.2 * H x y z := by
  decide +kernel

theorem actual_coords {L : Type} [Field L] (f : F₁₃ →+* L) {r : L}
    (hr : r^3 = r^2 + 8*r + 10) (i : Fin 14) :
    let q := chart13 i
    let v := D f r *ᵥ ![(q.1:L),(q.2.1:L),(q.2.2:L)]
    let x := v 0
    let y := v 1
    let z := v 2
    klein x y z = 0 ∧ x*y*z ≠ 0 ∧
      X x y z = f (data13 i).1.1 ∧ Y x y z = f (data13 i).1.2 := by
  dsimp only
  have mat (q : C5.Pt) (j : Fin 3) :
      ev f r (vCoeff q j) = (D f r *ᵥ ![(q.1:L),(q.2.1:L),(q.2.2:L)]) j := by
    simp [vCoeff,D,ev_mul f hr,mulVec,dotProduct,Fin.sum_univ_succ,add_assoc]
  rw [← mat,←mat,←mat]
  obtain ⟨hk, hv, hx, hy⟩ := chartData i
  have h := ev_nonzero f hr _ _ hv
  simp only [H,ev_mul f hr] at h
  have hx' := congrArg (ev f r) hx
  have hy' := congrArg (ev f r) hy
  have e₀ : ev f r (0:Cub) = 0 := by
    change ev f r (scalar (0:F₁₃)) = 0
    rw [ev_scalar,map_zero]
  have e₂ : ev f r (2:Cub) = 2 := by
    change ev f r (scalar (2:F₁₃)) = 2
    rw [ev_scalar,map_ofNat]
  have e₃ : ev f r (3:Cub) = 3 := by
    change ev f r (scalar (3:F₁₃)) = 3
    rw [ev_scalar,map_ofNat]
  have e₄ : ev f r (4:Cub) = 4 := by
    change ev f r (scalar (4:F₁₃)) = 4
    rw [ev_scalar,map_ofNat]
  have e₇ : ev f r (7:Cub) = 7 := by
    change ev f r (scalar (7:F₁₃)) = 7
    rw [ev_scalar,map_ofNat]
  simp only [H,U,V',W,ev_mul f hr,ev_pow f hr,ev_sub,ev_add,ev_scalar,e₀,e₂,e₃,e₄,e₇]
    at hx' hy'
  refine ⟨?_, h, ?_, ?_⟩
  · simpa only [klein,ev_mul f hr,ev_add,ev_pow f hr,e₀] using congrArg (ev f r) hk
  · let a := ev f r (vCoeff (chart13 i) 0)
    let b := ev f r (vCoeff (chart13 i) 1)
    let c := ev f r (vCoeff (chart13 i) 2)
    have hd : a*b*c ≠ 0 := h
    have he : 4*Cyclic.U a b c/(a*b*c) = 7-f (data13 i).1.1 := by
      apply (div_eq_iff hd).mpr
      simp only [Cyclic.U,a,b,c]
      linear_combination -hx'
    change 7-4*Cyclic.U a b c/(a*b*c) = _
    rw [he,sub_sub_cancel]
  · unfold Y Cyclic.W Cyclic.U Cyclic.V
    apply (div_eq_iff h).mpr
    linear_combination hy'

end FctCubeSeven.C5.Local13
