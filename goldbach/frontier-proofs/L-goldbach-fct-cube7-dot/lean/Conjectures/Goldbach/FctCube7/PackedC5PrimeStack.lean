import Conjectures.Goldbach.FctCube7.GoodModel
import Conjectures.Goldbach.FctCube7.ReductionRank
import Conjectures.Goldbach.FctCube7.RegularSeven
import Conjectures.Goldbach.FctCube7.PrimitiveRep
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Conjectures.Goldbach.FctCube7.KleinRankResult

section JoinC5PrimeConnections

/-!
A checked integral seed and the additive bridge for the regular C5 reductions.
The statement about marks records the *same* four integers in every specialization.
This module does not assert that any of the finite character tables is realized.
-/
namespace FctCubeSeven.C5.Realization

open Matrix FctCubeSeven.Octic FctCubeSeven.Octic.Flex KleinTensor
open Cyclic Cyclic.Family Cyclic.Special KleinDiv.Fibre
open scoped Classical
noncomputable section

def seed97Matrix : Octic.Pull.M ℤ :=
  !![1819, 1, 6234; 1172, 2639, 2362; 7096, 8514, 813]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem seed97 : Good.Seeds.Matches record5 97 1219 5476 2639 8514 seed97Matrix := by
  decide +kernel

theorem model97 {k F : Type} [Field k] [Field F] [CharZero k] [IsAlgClosed k]
    [CharP F 97] {V : ValuationSubring k} (ρ : V →+* F) [IsLocalHom ρ] :
    ∃ (t : k) (A : Octic.Pull.M V) (d : k), d ≠ 0 ∧
      Entry.Represents record5 t (d • A.map V.subtype) ∧
      ∀ i j, ρ (A i j) = (seed97Matrix i j : F) := by
  obtain ⟨t, A, d, hd, hrep, hA⟩ := Good.Seeds.lift_model ρ seed97 record5_ok
  refine ⟨V.subtype t, A, d, hd, hrep, fun i j => ?_⟩
  obtain ⟨b, hb⟩ := hA i j
  have hp := congrArg ρ hb
  rw [map_sub, map_intCast, map_mul, map_pow, map_natCast,
    CharP.cast_eq_zero F 97, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul] at hp
  exact sub_eq_zero.mp hp

theorem local_map_marks {k J : Type} [Field k] [CharZero k] [AddCommGroup J]
    (ζ : k) (v : V0 → Fin 3 → k) (o p A B C : V0) (m x y z : ℤ)
    (h : periods ζ (push v (marks o p A B C m x y z)) = 0)
    (i j : Idx) (φ : (E k).Point →+ J) :
    let f := fun Q => φ (projection ζ (v Q) i j)
    m • (f p - f o) + x • (f A - f o) + y • (f B - f o) + z • (f C - f o) = 0 := by
  dsimp only
  have hz := congrFun (congrFun h i) j
  change total (fun W => projection ζ W i j) (push v (marks o p A B C m x y z)) = 0 at hz
  rw [total_push] at hz
  change signedSum ((marks o p A B C m x y z).map
    (fun u => (projection ζ (v u.1) i j, u.2))) = 0 at hz
  have H := marks_sum (fun Q : V0 => projection ζ (v Q) i j) o p A B C m x y z
  have he := H.symm.trans hz
  simpa only [map_add, map_zsmul, map_sub, map_zero] using
    congrArg (fun P : (E k).Point => φ P) he

theorem near_integral_matrix {k F : Type} [Field k] [Field F] {V : ValuationSubring k}
    (ρ : V →+* F) (A : Octic.Pull.M V) (D : Octic.Pull.M F)
    (hA : ∀ i j, ρ (A i j) = D i j) (u : Fin 3 → ℤ) :
    Good.Near ρ (A.map V.subtype *ᵥ (fun i => (u i : k)))
      (D *ᵥ (fun i => (u i : F))) := by
  intro i
  refine ⟨(A *ᵥ (fun j => (u j : V))) i, ?_, ?_⟩
  · have hc : (⇑V.subtype ∘ (fun j : Fin 3 => (u j : V))) = (fun j => (u j : k)) := by
      funext j
      exact map_intCast V.subtype (u j)
    simpa only [hc] using V.subtype.map_mulVec A (fun j => (u j : V)) i
  · have hD : A.map ρ = D := by
      ext i₁ j
      exact hA i₁ j
    have hc : (⇑ρ ∘ (fun j : Fin 3 => (u j : V))) = (fun j => (u j : F)) := by
      funext j
      exact map_intCast ρ (u j)
    simpa only [hD,hc] using ρ.map_mulVec A (fun j => (u j : V)) i

end
end FctCubeSeven.C5.Realization

end JoinC5PrimeConnections

section JoinC5GeometryRelations

/-! From a single primitive integer presentation to a chart row and to
the common signed-divisor relation. No independence assumption between primes. -/
namespace FctCubeSeven.C5.Realization

open Matrix FctCubeSeven.Octic FctCubeSeven.Octic.Flex Cyclic Cyclic.Family Cyclic.Special FctCubeSeven.TripleTrace
open scoped Classical
noncomputable section

private theorem form_eq {S : Type*} [CommRing S] (x y z : S) :
    Two.F x y z = (6*x^2*y*z+3*x*y^3+3*x*y*z^2+3*y^3*z) -
      (2*x^3*y+2*x^3*z+9*x*y^2*z+x*z^3+y*z^3) := by
  unfold Two.F Two.A Two.B Two.D
  ring

private theorem scale_four {S : Type*} [CommRing S] (s x y z : S) :
    Two.F (s*x) (s*y) (s*z) = s^4 * Two.F x y z := by
  simp only [form_eq]
  ring

theorem chart_rep {p : ℕ} [Fact (Nat.Prime p)] (x y z : ZMod p)
    (h : Two.F x y z = 0) (hn : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    ∃ a : ZMod p, a ≠ 0 ∧ ∃ q ∈ C5.chart p,
      ((q.1 : ZMod p) = a*x) ∧ ((q.2.1 : ZMod p) = a*y) ∧ ((q.2.2 : ZMod p) = a*z) := by
  by_cases hx : x = 0
  · by_cases hy : y = 0
    · have hz : z ≠ 0 := by simpa [hx,hy] using hn
      refine ⟨z⁻¹,inv_ne_zero hz,(0,0,1),?_,?_,?_,?_⟩
      · simp [C5.chart]
      · simp [hx]
      · simp [hy]
      · simpa using (inv_mul_cancel₀ hz).symm
    · let b := y⁻¹*z
      have h₁ := scale_four y⁻¹ x y z
      rw [h,mul_zero,hx,mul_zero,inv_mul_cancel₀ hy] at h₁
      have hb : (3 * b.val) % p = b.val^3 % p := by
        apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
        rw [form_eq] at h₁
        have hb' : 3*b=b^3 := by
          apply sub_eq_zero.mp
          simpa [b] using h₁
        simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,ZMod.natCast_zmod_val] using hb'
      refine ⟨y⁻¹,inv_ne_zero hy,(0,1,b.val),?_,?_,?_,?_⟩
      · have hs : (0,1,b.val) ∈
            (((List.range p).filter fun t => (3*t) % p == t^3 % p).map fun t => (0,1,t)) :=
          List.mem_map.mpr ⟨b.val,List.mem_filter.mpr ⟨List.mem_range.mpr (ZMod.val_lt _),
            beq_iff_eq.mpr hb⟩,rfl⟩
        simp only [C5.chart,List.mem_append,hs,true_or,or_true]
      · simp [hx]
      · simpa using (inv_mul_cancel₀ hy).symm
      · exact ZMod.natCast_zmod_val b
  · let b := x⁻¹*y
    let c := x⁻¹*z
    have h₁ := scale_four x⁻¹ x y z
    rw [h, mul_zero, inv_mul_cancel₀ hx] at h₁
    have hc :
        (6*b.val*c.val+3*b.val^3+3*b.val*c.val^2+3*b.val^3*c.val) % p =
        (2*b.val+2*c.val+9*b.val^2*c.val+c.val^3+b.val*c.val^3) % p := by
      apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
      rw [form_eq] at h₁
      have h₃ :
          6*b*c+3*b^3+3*b*c^2+3*b^3*c =
          2*b+2*c+9*b^2*c+c^3+b*c^3 := by
        apply sub_eq_zero.mp
        simpa only [one_pow,one_mul,mul_one,b,c] using h₁
      simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,ZMod.natCast_zmod_val] using h₃
    refine ⟨x⁻¹,inv_ne_zero hx,(1,b.val,c.val),?_,?_,?_,?_⟩
    · have hs : (1,b.val,c.val) ∈ ((List.range p).flatMap fun u =>
            ((List.range p).filter fun t =>
              (6*u*t+3*u^3+3*u*t^2+3*u^3*t) % p ==
              (2*u+2*t+9*u^2*t+t^3+u*t^3) % p).map fun t => (1,u,t)) :=
        List.mem_flatMap.mpr ⟨b.val,List.mem_range.mpr (ZMod.val_lt _),
          List.mem_map.mpr ⟨c.val,List.mem_filter.mpr ⟨List.mem_range.mpr (ZMod.val_lt _),
            beq_iff_eq.mpr hc⟩,rfl⟩⟩
      simp only [C5.chart,List.mem_append,hs,true_or]
    · simpa using (inv_mul_cancel₀ hx).symm
    · exact ZMod.natCast_zmod_val b
    · exact ZMod.natCast_zmod_val c

theorem int_chart_rep {p : ℕ} [Fact (Nat.Prime p)] {x y z : ℤ}
    (h : Two.F x y z = 0) (hn : PrimitiveRep x y z) :
    ∃ a : ZMod p, a ≠ 0 ∧ ∃ q ∈ C5.chart p,
      ((q.1 : ZMod p) = a*x) ∧ ((q.2.1 : ZMod p) = a*y) ∧ ((q.2.2 : ZMod p) = a*z) := by
  apply chart_rep
  · let g := Int.castRingHom (ZMod p)
    have he : Two.F (g x) (g y) (g z) = 0 := by
      rw [← CutNorm.map_F,h,map_zero]
    simpa only [g,Int.coe_castRingHom] using he
  · exact hn p Fact.out

section Valuation

variable {k F : Type} [Field k] [Field F] {V : ValuationSubring k}
    (ρ : V →+* F) (hs : Function.Surjective ρ)

include hs in
theorem near_scaled_integral_matrix [CharZero k]
    (A : Octic.Pull.M V) (D : Octic.Pull.M F) (hA : ∀ i j, ρ (A i j) = D i j)
    {d : k} (hd : d ≠ 0) (u : Fin 3 → ℤ)
    {a : F} (ha : a ≠ 0) (w : Fin 3 → F) (hw : ∀ i, w i = a * (u i : F)) :
    ∃ e : k, e ≠ 0 ∧
      Good.Near ρ (e • ((d • A.map V.subtype) *ᵥ Octic.Pull.incl (fun i => (u i : ℚ))))
        (D *ᵥ w) := by
  obtain ⟨b, hb⟩ := hs a
  have hb₀ : b ≠ 0 := by
    intro h
    exact ha (hb.symm.trans (by rw [h,map_zero]))
  have hf : V.subtype b ≠ 0 := fun h => hb₀ (V.subtype_injective (by simpa using h))
  have hb' : Good.Maps ρ (V.subtype b) a := ⟨b,rfl,hb⟩
  refine ⟨V.subtype b/d,div_ne_zero hf hd,?_⟩
  have h₁ : (fun i : Fin 3 => (u i:k)) = Octic.Pull.incl (fun i => (u i:ℚ)) := by
    ext i
    simp [Octic.Pull.incl]
  have h₂ : w = a • (fun i : Fin 3 => (u i:F)) := by ext i; exact hw i
  rw [smul_mulVec,smul_smul,div_mul_cancel₀ _ hd,h₂,mulVec_smul,←h₁]
  exact fun i => hb'.mul (near_integral_matrix ρ A D hA u i)

end Valuation

theorem unmarked_reduction {k F : Type} [Field k] [Field F] [CharZero k] [IsAlgClosed k]
    {V : ValuationSubring k} (ρ : V →+* F) [IsLocalHom ρ] (hs : Function.Surjective ρ)
    (h₂ : (2:F) ≠ 0) (h₇ : (7:F) ≠ 0)
    {ζ : k} (hz : IsPrimitiveRoot ζ 7) {i : Fin 10} {N M : Octic.Pull.M k}
    (hN : Octic.Pull.Compatible i N 1) (hM : Octic.Pull.Compatible i M 1) (hd : M.det ≠ 0)
    (p : Octic.Pull.V ℚ) {j : k} (hv : Above (N *ᵥ Octic.Pull.incl p) j)
    (hw : Above (M *ᵥ Octic.Pull.incl p) j) :
    ∃ a b : Idx, ∀ q : Octic.Pull.V ℚ, Octic.Pull.fi i q = 0 →
      ∀ e : k, e ≠ 0 → ∀ w : Fin 3 → F, w ≠ 0 →
        Good.Near ρ (e • (M *ᵥ Octic.Pull.incl q)) w →
        Good.red ρ hs h₂ h₇ (projection ζ (N *ᵥ Octic.Pull.incl q) a b) =
          Good.finite (w 0) (w 1) (w 2) h₂ h₇ := by
  obtain ⟨a, d, hd', hM'⟩ := Passport.transport_word hz hN hM hd p hv hw
  refine ⟨act a none, act a (some 0), ?_⟩
  intro q hq e he w hw' hm
  have hv' : Clean (N *ᵥ Octic.Pull.incl q) := by
    have hq' := hN q
    rw [hq,Rat.cast_zero,one_mul] at hq'
    exact hq'.symm
  rw [hM',smul_mulVec,←mulVec_mulVec,smul_smul] at hm
  have ha := Good.reduce hs h₂ h₇ hm (scale (word_ok hz hv' a) (e*d)) hw'
  rw [value_invariant _ (mul_ne_zero he hd')] at ha
  rw [recorded hz hv hv']
  exact ha

section Coefficients

def coeff (p : ℕ) (m x y z : ℤ) : C5.RelationCoeffs p := ⟨m,x,y,z⟩

theorem coeff_nonzero {p : ℕ} {m x y z : ℤ}
    (h : ¬ ((p:ℤ) ∣ m ∧ (p:ℤ) ∣ x ∧ (p:ℤ) ∣ y ∧ (p:ℤ) ∣ z)) :
    (coeff p m x y z).Nonzero := by
  intro h'
  exact h ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h'.1,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h'.2.1,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h'.2.2.1,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h'.2.2.2⟩

theorem coeff_vanishing {J : Type} [AddCommGroup J] {p : ℕ} (f : J →+ ZMod p)
    {m x y z : ℤ} {P A B C : J} (h : m • P + x • A + y • B + z • C = 0) :
    (coeff p m x y z).vanishes (f P) (f A) (f B) (f C) := by
  simpa only [coeff,C5.RelationCoeffs.vanishes,map_zero,map_add,map_zsmul,zsmul_eq_mul]
    using congrArg f h

end Coefficients

end
end FctCubeSeven.C5.Realization

end JoinC5GeometryRelations

section JoinC5Projection13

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

end JoinC5Projection13

section JoinC5Projection97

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

end JoinC5Projection97

section JoinC5ProjectionTransport

/-!
Transfer actual elliptic points, not abstract labels, into a local residue
field. At 13 all the unrotated quotient points descend to the prime field.
-/
namespace FctCubeSeven.C5.Realization

open Matrix FctCubeSeven.Octic FctCubeSeven.Octic.Flex Cyclic WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
noncomputable section

variable {R K L : Type} [Field R] [Field K] [Field L]
    [Algebra R K] [Algebra R L] (φ : K →ₐ[R] L)

theorem extension_point :
    ∃ f : (E K).Point →+ (E L).Point, Function.Injective f ∧
      ∀ x y : K, ∀ p : (E K).Nonsingular x y,
        ∃ q : (E L).Nonsingular (φ x) (φ y), f (.some _ _ p) = .some _ _ q := by
  have hf (F : Type) [Field F] [Algebra R F] : (E R).baseChange F = E F := by
    simp only [Affine.baseChange,WeierstrassCurve.baseChange,WeierstrassCurve.map,
      E,map_zero,map_neg,map_ofNat]
  rw [←hf K,←hf L]
  exact ⟨Point.map (W':=E R) φ,Point.map_injective _,fun _ _ p => ⟨_,Point.map_some _ p⟩⟩

def extensionHom : (E K).Point →+ (E L).Point := (extension_point φ).choose

theorem extensionHom_injective : Function.Injective (extensionHom φ) :=
  (extension_point φ).choose_spec.1

theorem extensionHom_some {x y : K} (p : (E K).Nonsingular x y) :
    ∃ q : (E L).Nonsingular (φ x) (φ y), extensionHom φ (.some _ _ p) = .some _ _ q :=
  (extension_point φ).choose_spec.2 _ _ p

theorem extensionHom_finite (h₂ : (2:K) ≠ 0) (h₇ : (7:K) ≠ 0)
    (h₂' : (2:L) ≠ 0) (h₇' : (7:L) ≠ 0) (x y z : K) :
    extensionHom φ (Good.finite x y z h₂ h₇) =
      Good.finite (φ x) (φ y) (φ z) h₂' h₇' := by
  have hEq : klein (φ x) (φ y) (φ z) = 0 ↔ klein x y z = 0 := by
    rw [← map_zero φ]
    simpa only [klein, map_add,map_mul,map_pow] using
      (show φ (klein x y z) = φ 0 ↔ klein x y z = 0 from φ.injective.eq_iff)
  have hNZ : φ x * φ y * φ z ≠ 0 ↔ x*y*z ≠ 0 := by
    rw [← map_mul,← map_mul,← map_zero φ]
    exact not_congr φ.injective.eq_iff
  by_cases h : klein x y z = 0 ∧ x*y*z ≠ 0
  · have h' : klein (φ x) (φ y) (φ z) = 0 ∧ φ x * φ y * φ z ≠ 0 :=
      ⟨hEq.mpr h.1,hNZ.mpr h.2⟩
    rw [Good.finite,Good.finite,dite_eq_left h,dite_eq_left h']
    obtain ⟨_, he⟩ := extensionHom_some φ (Good.nonsingular x y z h₂ h₇ h.1 h.2)
    rw [he,Point.some.injEq]
    simp only [Cyclic.X,Cyclic.Y,Cyclic.W,Cyclic.U,Cyclic.V,map_add,map_mul,map_pow,
      map_sub,map_div₀,map_neg,map_ofNat,and_self]
  · have h' : ¬ (klein (φ x) (φ y) (φ z) = 0 ∧ φ x * φ y * φ z ≠ 0) :=
      fun hz => h ⟨hEq.mp hz.1,hNZ.mp hz.2⟩
    simp only [Good.finite,dite_eq_right h,dite_eq_right h',map_zero]

theorem extensionHom_model (h₂ : (2:K) ≠ 0) (h₇ : (7:K) ≠ 0)
    (h₂' : (2:L) ≠ 0) (h₇' : (7:L) ≠ 0) (η : K) (v : Fin 3 → K) (s : Bool) :
    extensionHom φ (Good.model η v h₂ h₇ s) =
      Good.model (φ η) (φ ∘ v) h₂' h₇' s := by
  have h (t : K) : (rawM t).map φ.toRingHom = rawM (φ t) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rawM]
  have hm : φ ∘ (rawM (η+η^6) *ᵥ v) =
      rawM (φ η+(φ η)^6) *ᵥ (φ ∘ v) := by
    change (⇑φ.toRingHom ∘ (rawM (η+η^6) *ᵥ v)) =
      rawM (φ η+(φ η)^6) *ᵥ (⇑φ.toRingHom ∘ v)
    have hv := funext (φ.toRingHom.map_mulVec (rawM (η+η^6)) v)
    change (⇑φ.toRingHom ∘ (rawM (η+η^6) *ᵥ v)) =
      (rawM (η+η^6)).map φ.toRingHom *ᵥ (⇑φ.toRingHom ∘ v) at hv
    simpa only [h,map_add,map_pow] using hv
  cases s
  · simp only [Good.model,Bool.false_eq_true,ite_false,Good.cross,
        extensionHom_finite φ h₂ h₇ h₂' h₇',map_mul,map_pow,Function.comp_apply]
  · let w := rawM (η+η^6) *ᵥ v
    have he (i : Fin 3) : φ (w i) = (rawM (φ η+(φ η)^6) *ᵥ (φ ∘ v)) i := congrFun hm i
    have ht := extensionHom_finite φ h₂ h₇ h₂' h₇' (η*w 0) (η^4*w 1) (η^2*w 2)
    simpa only [Good.model,ite_true,Good.cross,map_mul,map_pow,he,w] using ht

end
end FctCubeSeven.C5.Realization

namespace FctCubeSeven.C5.Local13

open Matrix FctCubeSeven.Octic Cyclic WeierstrassCurve.Affine

abbrev P := (E F₁₃).Point

theorem two_ne : (2:F₁₃) ≠ 0 := by decide +kernel
theorem seven_ne : (7:F₁₃) ≠ 0 := by decide +kernel

theorem pointns {x y : F₁₃} (h : y^2 = x^3 - 35*x - 98) :
    (E F₁₃).Nonsingular x y := by
  apply (equation_iff_nonsingular_of_Δ_ne_zero (Good.smooth two_ne seven_ne)).mp
  rw [equation_iff]
  change y^2+0*x*y+0*y = x^3+0*x^2+(-35)*x+ -98
  simpa only [zero_mul,add_zero,neg_mul,sub_eq_add_neg] using h

def makePoint (x y : F₁₃) : P :=
  if h : y^2 = x^3-35*x-98 then .some _ _ (pointns h) else 0

def point13 (i : Fin 14) : P := makePoint (data13 i).1.1 (data13 i).1.2

def e13 : P := makePoint 2 10

def code13 : P → Option (F₁₃ × F₁₃)
  | .zero => none
  | .some x y _ => some (x,y)

theorem code13_injective : Function.Injective code13 := by
  intro a b h
  cases a <;> cases b <;> simp_all [code13]

def label13 (i : Fin 14) : ZMod 14 := (full13.getD i.val 0).val

set_option maxHeartbeats 6000000 in
theorem point13Data : ∀ i : Fin 14,
    (data13 i).1.2^2 = (data13 i).1.1^3 - 35*(data13 i).1.1 - 98 ∧
    code13 (point13 i-point13 0) = code13 ((label13 i).val • e13) := by
  decide +kernel

theorem point13Label (i : Fin 14) : point13 i-point13 0 = (label13 i).val • e13 :=
  code13_injective (point13Data i).2

theorem kill14 : (14 : ℕ) • e13 = 0 := by
  apply code13_injective
  decide +kernel

def hom14 : ZMod 14 →+ P :=
  ZMod.lift 14 ⟨
    { toFun := fun z : ℤ => z • e13
      map_zero' := zero_zsmul e13
      map_add' := fun a b => add_zsmul e13 a b },
    by change ((14:ℕ):ℤ) • e13 = 0; simpa only [natCast_zsmul] using kill14⟩

theorem hom14_apply (a : ZMod 14) : hom14 a = a.val • e13 := by
  conv_lhs => rw [← ZMod.natCast_zmod_val a]
  change ZMod.lift 14 _ ((a.val : ℤ) : ZMod 14) = _
  rw [ZMod.lift_coe]
  change ((a.val:ℕ):ℤ) • e13 = a.val • e13
  simp only [natCast_zsmul]

private theorem check14 : ∀ a : ZMod 14, code13 (a.val • e13) = none → a = 0 := by
  decide +kernel

theorem hom14_injective : Function.Injective hom14 := by
  intro a b h
  apply sub_eq_zero.mp
  apply check14
  rw [←hom14_apply,map_sub,h,sub_self]
  rfl

theorem finite13_transfer {L : Type} [Field L] [Algebra F₁₃ L]
    (h₂ : (2:L) ≠ 0) (h₇ : (7:L) ≠ 0) {r : L} (hr : r^3 = r^2+8*r+10)
    (i : Fin 14) :
    let f := algebraMap F₁₃ L
    let q := chart13 i
    let v := D f r *ᵥ ![(q.1:L),(q.2.1:L),(q.2.2:L)]
    Good.finite (v 0) (v 1) (v 2) h₂ h₇ =
      Realization.extensionHom (Algebra.ofId F₁₃ L) (point13 i) := by
  dsimp only
  let f := algebraMap F₁₃ L
  obtain ⟨hk,hn,hx,hy⟩ := actual_coords f hr i
  rw [Good.finite,dite_eq_left (And.intro hk hn)]
  unfold point13 makePoint
  rw [dite_eq_left (point13Data i).1]
  obtain ⟨_,he⟩ := Realization.extensionHom_some (Algebra.ofId F₁₃ L) (pointns (point13Data i).1)
  rw [he,Point.some.injEq]
  exact ⟨hx,hy⟩

end FctCubeSeven.C5.Local13

end JoinC5ProjectionTransport

section JoinC5RegularFinish

/-! The complete finite C5 contradiction from a single integer-tuple
relation evaluated at the two good primes and the specified bad characters. -/
namespace FctCubeSeven.C5.Realization

def reduce14two : ZMod 14 →+ ZMod 2 :=
  (ZMod.castHom (by decide : 2 ∣ 14) (ZMod 2)).toAddMonoidHom

def reduce14seven : ZMod 14 →+ ZMod 7 :=
  (ZMod.castHom (by decide : 7 ∣ 14) (ZMod 7)).toAddMonoidHom

private def rawFirst : C5.V →+ ZMod 98 :=
  AddMonoidHom.fst _ _

private def rawSecond : C5.V →+ ZMod 98 :=
  (AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _)

private def rawThird : C5.V →+ ZMod 98 :=
  (AddMonoidHom.snd _ _).comp (AddMonoidHom.snd _ _)

private def two98 : ZMod 98 →+ ZMod 2 :=
  (ZMod.castHom (by decide : 2 ∣ 98) (ZMod 2)).toAddMonoidHom

private def seven98 : ZMod 98 →+ ZMod 7 :=
  (ZMod.castHom (by decide : 7 ∣ 98) (ZMod 7)).toAddMonoidHom

def d97 : C5.V →+ ZMod 2 :=
  two98.comp rawFirst + two98.comp rawSecond + two98.comp rawThird

def c97 : C5.V →+ ZMod 2 := two98.comp rawSecond

def e97 : C5.V →+ ZMod 7 :=
  seven98.comp rawFirst - seven98.comp rawSecond

def ψ97 : C5.V →+ ZMod 7 :=
  5 • (seven98.comp rawFirst) - seven98.comp rawThird

def γ97 : C5.V →+ ZMod 7 :=
  5 • (seven98.comp rawFirst) + 6 • ψ97

def label97 (i : Fin 98) : C5.V := full97.getD i.val 0

set_option maxHeartbeats 6000000 in
theorem rowsVia13 :
    ∀ i : Fin 14,
    (Local13.chart13 i, reduce14two (Local13.label13 i), reduce14seven (Local13.label13 i)) ∈ rows13 := by
  decide +kernel

set_option maxHeartbeats 12000000 in
theorem rowsVia97 :
    ∀ i : Fin 98,
    (Local97.coords97 i, d97 (label97 i), e97 (label97 i), ψ97 (label97 i)) ∈ rows97 := by
  decide +kernel

theorem finite_finish {m x y z : ℤ}
    (h₂ : ¬ ((2:ℤ) ∣ m ∧ (2:ℤ) ∣ x ∧ (2:ℤ) ∣ y ∧ (2:ℤ) ∣ z))
    (h₇ : ¬ ((7:ℤ) ∣ m ∧ (7:ℤ) ∣ x ∧ (7:ℤ) ∣ y ∧ (7:ℤ) ∣ z))
    (a₂ : (coeff 2 m x y z).vanishes 0 1 1 0)
    (b : ZMod 2) (b₂ : (coeff 2 m x y z).vanishes b 0 0 1)
    (d₇ : (coeff 7 m x y z).vanishes 1 1 0 3)
    (i13 : Fin 14)
    (h13 : m • Local13.label13 i13 + x • Local13.label13 10 + y • Local13.label13 13 +
      z • Local13.label13 1 = 0)
    (i97 : Fin 98)
    (h97 : m • label97 i97 + x • label97 94 + y • label97 97 + z • label97 3 = 0) :
    False := by
  have a := coeff_vanishing reduce14two h13
  have a' := coeff_vanishing reduce14seven h13
  have b' := coeff_vanishing c97 h97
  have c := coeff_vanishing d97 h97
  have c' := coeff_vanishing e97 h97
  have g := coeff_vanishing γ97 h97
  have g' := coeff_vanishing ψ97 h97
  refine C5.sieve_principal _ _ (coeff_nonzero h₂) (coeff_nonzero h₇) b
    (c97 (label97 i97)) (reduce14two (Local13.label13 i13)) (d97 (label97 i97))
    (ψ97 (label97 i97)) (γ97 (label97 i97)) (reduce14seven (Local13.label13 i13))
    (e97 (label97 i97)) a₂ b₂ ?_ d₇ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · convert b' using 1 <;> decide +kernel
  · convert g' using 1 <;> decide +kernel
  · convert g using 1 <;> decide +kernel
  · convert a using 1 <;> decide +kernel
  · convert a' using 1 <;> decide +kernel
  · convert c using 1 <;> decide +kernel
  · convert c' using 1 <;> decide +kernel
  · exact ⟨Local13.chart13 i13, rowsVia13 i13⟩
  · exact ⟨Local97.coords97 i97, rowsVia97 i97⟩

end FctCubeSeven.C5.Realization

end JoinC5RegularFinish

section JoinC5GoodPeriods13

/-! Actual regular-prime relations on the same coefficients as the global
C5 signed-divisor relation. -/
namespace FctCubeSeven.C5.Realization

open Matrix IsLocalRing Polynomial FctCubeSeven.Octic FctCubeSeven.Octic.Flex KleinTensor Cyclic Cyclic.Family
open Cyclic.Special
open scoped Classical
noncomputable section

def regularOrigin : V0 := ![1,0,0]
def regularA : V0 := ![0,1,0]
def regularB : V0 := ![0,0,1]
def regularC : V0 := ![1,1,1]
def regularP (X Y Z : ℤ) : V0 := ![(X:ℚ),Y,Z]

def markVectors (X Y Z : ℤ) : Fin 5 → Fin 3 → ℤ :=
  ![![1,0,0],![X,Y,Z],![0,1,0],![0,0,1],![1,1,1]]

def markPoints (X Y Z : ℤ) : Fin 5 → V0 :=
  ![regularOrigin,regularP X Y Z,regularA,regularB,regularC]

theorem marks_int_eq (X Y Z : ℤ) (i : Fin 5) :
    markPoints X Y Z i = (fun j : Fin 3 => (markVectors X Y Z i j : ℚ)) := by
  ext j
  fin_cases i <;> fin_cases j <;>
    norm_num [markPoints,markVectors,regularOrigin,regularA,regularB,regularC,regularP]

theorem marks_on_curve {X Y Z : ℤ} (hP : Quartic 4 X Y Z = 0) (i : Fin 5) :
    Pull.fi 4 (markPoints X Y Z i) = 0 := by
  fin_cases i
  · norm_num [markPoints,regularOrigin,Pull.fi,Quartic]
  · simpa [markPoints,regularP,Pull.fi] using hP
  · norm_num [markPoints,regularA,Pull.fi,Quartic]
  · norm_num [markPoints,regularB,Pull.fi,Quartic]
  · norm_num [markPoints,regularC,Pull.fi,Quartic]

def tripleVec {L : Type*} [Field L] (q : C5.Pt) : Fin 3 → L :=
  ![(q.1:L),(q.2.1:L),(q.2.2:L)]

theorem index13 {q : C5.Pt} (h : q ∈ C5.chart 13) :
    ∃ i : Fin 14, Local13.chart13 i = q := by
  rw [← C5.chart_certificate.1] at h
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
  obtain ⟨i,hi,hiv⟩ := List.getElem_of_mem hv
  refine ⟨⟨i,by simpa only [C5.chart_certificate.2.1] using hi⟩,?_⟩
  change (rows13.getD i _).1 = v.1
  rw [List.getD_eq_getElem?_getD,getElem?_pos rows13 i hi,Option.getD_some,hiv]

theorem index97 {q : C5.Pt} (h : q ∈ C5.chart 97) :
    ∃ i : Fin 98, Local97.coords97 i = q := by
  rw [← C5.chart_certificate.2.2.1] at h
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
  obtain ⟨i,hi,hiv⟩ := List.getElem_of_mem hv
  refine ⟨⟨i,by simpa only [C5.chart_certificate.2.2.2] using hi⟩,?_⟩
  change (rows97.getD i _).1 = v.1
  rw [List.getD_eq_getElem?_getD,getElem?_pos rows97 i hi,Option.getD_some,hiv]

theorem selected13 :
    Local13.chart13 0 = (1,0,0) ∧ Local13.chart13 10 = (0,1,0) ∧
    Local13.chart13 13 = (0,0,1) ∧ Local13.chart13 1 = (1,1,1) := by decide +kernel

theorem selected97 :
    Local97.coords97 0 = (1,0,0) ∧ Local97.coords97 94 = (0,1,0) ∧
    Local97.coords97 97 = (0,0,1) ∧ Local97.coords97 3 = (1,1,1) := by decide +kernel

theorem equal_cast_vector {p : ℕ} {F : Type*} [Field F]
    (f : ZMod p →+* F) {a : ZMod p} {q : C5.Pt} {X Y Z : ℤ}
    (h₁ : (q.1 : ZMod p) = a*X) (h₂ : (q.2.1 : ZMod p) = a*Y)
    (h₃ : (q.2.2 : ZMod p) = a*Z) (j : Fin 3) :
    tripleVec q j = f a * (![X,Y,Z] j : ℤ) := by
  fin_cases j
  · simpa [tripleVec] using congrArg f h₁
  · simpa [tripleVec] using congrArg f h₂
  · simpa [tripleVec] using congrArg f h₃

private def pointAddUsing {F : Type} [Field F] (de : DecidableEq F)
    (a b : (E F).Point) : (E F).Point :=
  letI := de
  a + b

private theorem extensionHom_zero_plain {R K L : Type} [Field R] [Field K] [Field L]
    [Algebra R K] [Algebra R L] (φ : K →ₐ[R] L) :
    extensionHom φ (0 : (E K).Point) = (0 : (E L).Point) :=
  (extensionHom φ).map_zero'

private theorem extensionHom_add_plain {R K L : Type} [Field R] [Field K] [Field L]
    [Algebra R K] [Algebra R L] (φ : K →ₐ[R] L) (a b : (E K).Point) :
    extensionHom φ (pointAddUsing (Classical.decEq K) a b) =
      pointAddUsing (Classical.decEq L) (extensionHom φ a) (extensionHom φ b) :=
  (extensionHom φ).map_add' a b

/-- The same point map with the chosen residue-field addition instances.
The point law is independent of the decision procedure for equality. -/
def regularExtension {R K L : Type} [Field R] [Field K] [Field L]
    [DecidableEq K] [DecidableEq L] [Algebra R K] [Algebra R L] (φ : K →ₐ[R] L) :
    (E K).Point →+ (E L).Point where
  toFun := fun p => extensionHom φ p
  map_zero' := by
    change extensionHom φ (0 : (E K).Point) = (0 : (E L).Point)
    exact extensionHom_zero_plain φ
  map_add' a b := by
    have h := extensionHom_add_plain φ a b
    change extensionHom φ (pointAddUsing (inferInstance : DecidableEq K) a b) =
      pointAddUsing (inferInstance : DecidableEq L) (extensionHom φ a) (extensionHom φ b)
    have hk : (inferInstance : DecidableEq K) = Classical.decEq K := Subsingleton.elim _ _
    have hl : (inferInstance : DecidableEq L) = Classical.decEq L := Subsingleton.elim _ _
    simpa only [←hk,←hl] using h

theorem regularExtension_injective {R K L : Type} [Field R] [Field K] [Field L]
    [DecidableEq K] [DecidableEq L] [Algebra R K] [Algebra R L] (φ : K →ₐ[R] L) :
    Function.Injective (regularExtension φ) :=
  extensionHom_injective φ

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]

set_option maxHeartbeats 5000000 in
theorem actual_relation13 {ζ : k} {N : Pull.M k}
    (hz : IsPrimitiveRoot ζ 7) (hN : Pull.Compatible 4 N 1)
    (hbase : Above (N *ᵥ Pull.incl record5.anchor) (97336/81:k))
    {X Y Z : ℤ} (hprim : PrimitiveRep X Y Z) (hP : Quartic 4 X Y Z = 0) {m x y z : ℤ}
    (hrel : periods ζ (push (fun q => N *ᵥ Pull.incl q)
      (marks regularOrigin (regularP X Y Z) regularA regularB regularC m x y z))=0) :
    ∃ i13 : Fin 14, m • Local13.label13 i13 + x • Local13.label13 10 +
      y • Local13.label13 13 + z • Local13.label13 1 = 0 := by
  have hF : Two.F X Y Z = 0 := by
    rw [← Two.original] at hP
    unfold Two.F Two.A Two.B Two.D at hP ⊢
    exact_mod_cast hP
  obtain ⟨s,hs,q,hq,hsx,hsy,hsz⟩ := int_chart_rep (p:=13) hF hprim
  obtain ⟨i13,hi⟩ := index13 hq
  obtain ⟨V,hV⟩ := Good.over_prime k 13 (by decide)
  let _ := hV
  let F := ResidueField V
  let ρ : V →+* F := residue V
  have hρ : Function.Surjective ρ := residue_surjective
  let _ : IsAlgClosed F := Good.closed (ρ:=ρ) hρ
  let f : ZMod 13 →+* F := ZMod.castHom dvd_rfl F
  let _ : Algebra (ZMod 13) F := f.toAlgebra
  have hf : algebraMap (ZMod 13) F = f := rfl
  have h₂ : (2:F) ≠ 0 := by simpa only [map_ofNat,map_zero] using f.injective.ne Local13.two_ne
  have h₇ : (7:F) ≠ 0 := by simpa only [map_ofNat,map_zero] using f.injective.ne Local13.seven_ne
  let g : F[X] := Polynomial.X^3 - (Polynomial.X^2 + Polynomial.C 8 * Polynomial.X + Polynomial.C 10)
  have hgd : g.natDegree = 3 := by unfold g; compute_degree!
  have hg₀ : g.degree ≠ 0 := Polynomial.degree_ne_of_natDegree_ne (by rw [hgd]; decide)
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_aeval_eq_zero F g hg₀
  have hr' : r^3 = r^2+8*r+10 := by
    apply sub_eq_zero.mp
    simpa [g,Polynomial.aeval_def,Polynomial.eval₂_sub,Polynomial.eval₂_pow,
      Polynomial.eval₂_add,Polynomial.eval₂_mul,Polynomial.eval₂_X,Polynomial.eval₂_C] using hr
  obtain ⟨t,A,d,hd,hrep,hA⟩ := Local13.residue_seed f r ρ hr'
  let M : Pull.M k := d • A.map V.subtype
  have hb : Above (M *ᵥ Pull.incl record5.anchor) (97336/81:k) := by
    rw [anchor_eq]
    exact above hrep
  obtain ⟨a,b,hg⟩ := unmarked_reduction ρ hρ h₂ h₇ hz hN
    (hrep.compatible record5_base.1) hrep.unit record5.anchor hbase hb
  let ix : Fin 5 → Fin 14 := ![0,i13,10,13,1]
  let α : Fin 5 → F := ![1,f s,1,1,1]
  have hfs : f s ≠ 0 := by simpa only [map_zero] using f.injective.ne hs
  have hα (j : Fin 5) : α j ≠ 0 := by
    fin_cases j
    · exact one_ne_zero
    · exact hfs
    · exact one_ne_zero
    · exact one_ne_zero
    · exact one_ne_zero
  have hp (j : Fin 5) (l : Fin 3) :
      tripleVec (Local13.chart13 (ix j)) l = α j * (markVectors X Y Z j l : F) := by
    fin_cases j
    · fin_cases l <;> norm_num [ix,α,markVectors,tripleVec,selected13.1]
    · simpa [ix,α,hi,markVectors] using equal_cast_vector f hsx hsy hsz l
    · fin_cases l <;> norm_num [ix,α,markVectors,tripleVec,selected13.2.1]
    · fin_cases l <;> norm_num [ix,α,markVectors,tripleVec,selected13.2.2.1]
    · fin_cases l <;> norm_num [ix,α,markVectors,tripleVec,selected13.2.2.2]
  let R := Good.red ρ hρ h₂ h₇
  let H := regularExtension (Algebra.ofId (ZMod 13) F)
  let valueAt (j : Fin 5) := R (projection ζ (N *ᵥ Pull.incl (markPoints X Y Z j)) a b)
  have eq (j : Fin 5) : valueAt j = H (Local13.point13 (ix j)) := by
    let qv := Local13.D f r *ᵥ tripleVec (Local13.chart13 (ix j))
    have hv : qv ≠ 0 := by
      have hn := (Local13.actual_coords f hr' (ix j)).2.1
      intro e
      change qv 0 * qv 1 * qv 2 ≠ 0 at hn
      exact hn (by simp [e])
    obtain ⟨e,he,hnear⟩ := near_scaled_integral_matrix ρ hρ A (Local13.D f r) hA hd
      (markVectors X Y Z j) (hα j) (tripleVec (Local13.chart13 (ix j))) (hp j)
    rw [← marks_int_eq] at hnear
    have hgood := hg (markPoints X Y Z j) (marks_on_curve hP j) e he qv hv hnear
    have hfinite := Local13.finite13_transfer h₂ h₇ hr' (ix j)
    change
      Good.finite
        ((Local13.D (algebraMap (ZMod 13) F) r *ᵥ tripleVec (Local13.chart13 (ix j))) 0)
        ((Local13.D (algebraMap (ZMod 13) F) r *ᵥ tripleVec (Local13.chart13 (ix j))) 1)
        ((Local13.D (algebraMap (ZMod 13) F) r *ᵥ tripleVec (Local13.chart13 (ix j))) 2)
        h₂ h₇ = extensionHom (Algebra.ofId (ZMod 13) F) (Local13.point13 (ix j)) at hfinite
    rw [hf] at hfinite
    exact hgood.trans hfinite
  have hc := local_map_marks ζ (fun q => N *ᵥ Pull.incl q) regularOrigin (regularP X Y Z)
    regularA regularB regularC m x y z hrel a b R
  change m • (valueAt 1-valueAt 0) + x • (valueAt 2-valueAt 0) +
    y • (valueAt 3-valueAt 0) + z • (valueAt 4-valueAt 0) = 0 at hc
  have ed (j : Fin 5) :
      valueAt j-valueAt 0 = H (Local13.hom14 (Local13.label13 (ix j))) := by
    rw [eq j,eq 0,←map_sub H]
    change H (Local13.point13 (ix j) - Local13.point13 0) = _
    rw [Local13.point13Label,Local13.hom14_apply]
  rw [ed,ed,ed,ed] at hc
  have hi₁ : ix 1 = i13 := rfl
  have hi₂ : ix 2 = 10 := rfl
  have hi₃ : ix 3 = 13 := rfl
  have hi₄ : ix 4 = 1 := rfl
  rw [hi₁,hi₂,hi₃,hi₄] at hc
  let C := H.comp Local13.hom14
  have hC : Function.Injective C :=
    (regularExtension_injective (Algebra.ofId (ZMod 13) F)).comp Local13.hom14_injective
  refine ⟨i13,hC ?_⟩
  simpa only [C,AddMonoidHom.comp_apply,map_add,map_zsmul,map_zero] using hc

end
end FctCubeSeven.C5.Realization

end JoinC5GoodPeriods13

section JoinC5GoodPeriods

/-! Recover the two simultaneous prime-97 projections of the common C5
signed-divisor relation, after establishing the exact prime-13 formula. -/
namespace FctCubeSeven.C5.Realization

open Matrix IsLocalRing Polynomial FctCubeSeven.Octic FctCubeSeven.Octic.Flex KleinTensor
open Cyclic Cyclic.Family Cyclic.Special

private theorem seed97_small : ∀ i j : Fin 3,
    Local97.D i j = (seed97Matrix i j : Local97.K) := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem nonzero97 (i : Fin 98) :
    Local97.D *ᵥ Local97.vec (Local97.coords97 i) ≠ 0 := by
  have h : ∀ j : Fin 98, ∃ t : Fin 3,
      (Local97.D *ᵥ Local97.vec (Local97.coords97 j)) t ≠ 0 := by
    decide +kernel
  obtain ⟨t,ht⟩ := h i
  exact fun e => ht (congrFun e t)

private theorem eta97_data :
    Local97.eta = 61 + 29 * QuadraticAlgebra.omega := by decide +kernel

open scoped Classical
noncomputable section

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]

set_option maxHeartbeats 6000000 in
theorem actual_relation97 {ζ : k} {N : Pull.M k}
    (hz : IsPrimitiveRoot ζ 7) (hN : Pull.Compatible 4 N 1)
    (hbase : Above (N *ᵥ Pull.incl record5.anchor) (97336/81:k))
    {X Y Z : ℤ} (hprim : PrimitiveRep X Y Z) (hP : Quartic 4 X Y Z = 0) {m x y z : ℤ}
    (hrel : periods ζ (push (fun q => N *ᵥ Pull.incl q)
      (marks regularOrigin (regularP X Y Z) regularA regularB regularC m x y z))=0) :
    ∃ i97 : Fin 98, m • label97 i97 + x • label97 94 + y • label97 97 + z • label97 3 = 0 := by
  have hF : Two.F X Y Z = 0 := by
    rw [← Two.original] at hP
    unfold Two.F Two.A Two.B Two.D at hP ⊢
    exact_mod_cast hP
  obtain ⟨s,hs,q,hq,hsx,hsy,hsz⟩ := int_chart_rep (p:=97) hF hprim
  obtain ⟨i97,hi⟩ := index97 hq
  obtain ⟨V,hV⟩ := Good.over_prime k 97 (by decide)
  let _ := hV
  let F := ResidueField V
  let ρ : V →+* F := residue V
  have hρ : Function.Surjective ρ := residue_surjective
  let _ : IsAlgClosed F := Good.closed (ρ:=ρ) hρ
  let f : ZMod 97 →+* F := ZMod.castHom dvd_rfl F
  let _ : Algebra (ZMod 97) F := f.toAlgebra
  obtain ⟨I,hI⟩ := IsAlgClosed.exists_pow_nat_eq (5:F) (by decide : 0<(2:ℕ))
  have hQuad : I*I = (5:ZMod 97) • (1:F) + (0:ZMod 97) • I := by
    rw [Algebra.smul_def,Algebra.smul_def,map_ofNat,map_zero,zero_mul,add_zero,mul_one,←pow_two,hI]
  let φ : Local97.K →ₐ[ZMod 97] F := QuadraticAlgebra.lift ⟨I,hQuad⟩
  have hφI : φ QuadraticAlgebra.omega = I := by
    simp [φ,QuadraticAlgebra.lift,QuadraticAlgebra.omega]
  have hη : φ Local97.eta=61+29*I := by
    rw [eta97_data]
    rw [map_add,map_mul,map_ofNat,map_ofNat,hφI]
  have hη' : IsPrimitiveRoot (φ Local97.eta) 7 := by
    rw [hη]
    exact Good.Seeds.root97 hI
  have h₂ : (2:F) ≠ 0 := by
    simpa only [map_ofNat,map_zero] using φ.injective.ne Local97.two_ne
  have h₇ : (7:F) ≠ 0 := by
    simpa only [map_ofNat,map_zero] using φ.injective.ne Local97.seven_ne
  obtain ⟨_,A,d,hd,hrep,hA⟩ := model97 ρ
  let M : Pull.M k := d • A.map V.subtype
  have hb : Above (M *ᵥ Pull.incl record5.anchor) (97336/81:k) := by
    rw [anchor_eq]
    exact above hrep
  obtain ⟨J,hJ⟩ := Good.reduce_models hρ h₂ h₇ hz hη' hN (hrep.compatible record5_base.1)
    hrep.unit record5.anchor hbase hb
  let D : Pull.M F := Local97.D.map φ.toRingHom
  have hD (i j : Fin 3) : ρ (A i j) = D i j := by
    simp only [D,Matrix.map_apply,AlgHom.toRingHom_eq_coe,seed97_small,map_intCast]
    exact hA i j
  let ix : Fin 5 → Fin 98 := ![0,i97,94,97,3]
  let α : Fin 5 → F := ![1,f s,1,1,1]
  have hfs : f s ≠ 0 := by simpa only [map_zero] using f.injective.ne hs
  have hα (j : Fin 5) : α j ≠ 0 := by
    fin_cases j
    · exact one_ne_zero
    · exact hfs
    · exact one_ne_zero
    · exact one_ne_zero
    · exact one_ne_zero
  have hp (j : Fin 5) (l : Fin 3) :
      tripleVec (Local97.coords97 (ix j)) l = α j * (markVectors X Y Z j l : F) := by
    fin_cases j
    · fin_cases l <;> norm_num [ix,α,markVectors,tripleVec,selected97.1]
    · simpa [ix,α,hi,markVectors] using equal_cast_vector f hsx hsy hsz l
    · fin_cases l <;> norm_num [ix,α,markVectors,tripleVec,selected97.2.1]
    · fin_cases l <;> norm_num [ix,α,markVectors,tripleVec,selected97.2.2.1]
    · fin_cases l <;> norm_num [ix,α,markVectors,tripleVec,selected97.2.2.2]
  let R := Good.red ρ hρ h₂ h₇
  let H := regularExtension φ
  let H₂ : (E Local97.K).Point × (E Local97.K).Point →+ (E F).Point × (E F).Point :=
    (H.comp (AddMonoidHom.fst _ _)).prod (H.comp (AddMonoidHom.snd _ _))
  have hH2 : Function.Injective H₂ := by
    intro p q h
    exact Prod.ext (regularExtension_injective φ (congrArg Prod.fst h))
      (regularExtension_injective φ (congrArg Prod.snd h))
  let values (s : Bool) (j : Fin 5) :=
    R (projection ζ (N *ᵥ Pull.incl (markPoints X Y Z j)) (J false s).1 (J false s).2)
  have eq (s : Bool) (j : Fin 5) :
      values s j = H (Local97.rawProject s (Local97.coords97 (ix j))) := by
    let q := Local97.coords97 (ix j)
    let qv := D *ᵥ tripleVec q
    have hm : φ ∘ (Local97.D *ᵥ Local97.vec q) = qv := by
      have hvec : (⇑φ.toRingHom ∘ Local97.vec q) = tripleVec q := by
        funext j
        fin_cases j <;> simp [Local97.vec,tripleVec]
      calc
        _ = D *ᵥ (⇑φ.toRingHom ∘ Local97.vec q) := by
          funext i
          exact φ.toRingHom.map_mulVec Local97.D (Local97.vec q) i
        _ = _ := by rw [hvec]
    have hne : qv ≠ 0 := by
      intro e
      apply nonzero97 (ix j)
      funext l
      apply φ.injective
      have hi : φ ((Local97.D *ᵥ Local97.vec q) l) = 0 := congrFun (hm.trans e) l
      change φ ((Local97.D *ᵥ Local97.vec q) l) = φ 0
      rw [map_zero]
      exact hi
    obtain ⟨e,he,hnear⟩ := near_scaled_integral_matrix ρ hρ A D hD hd
      (markVectors X Y Z j) (hα j) (tripleVec q) (hp j)
    rw [← marks_int_eq] at hnear
    have hgood := hJ false s (markPoints X Y Z j) (marks_on_curve hP j) e he qv hne hnear
    have hfinite := extensionHom_model φ Local97.two_ne Local97.seven_ne h₂ h₇
      Local97.eta (Local97.D *ᵥ Local97.vec q) s
    have hv' : values s j = Good.model (φ Local97.eta) qv h₂ h₇ s := by
      simpa only [Good.sign,Bool.false_eq_true,ite_false] using hgood
    rw [Local97.rawProject_eq]
    change H (Good.model Local97.eta (Local97.D *ᵥ Local97.vec q)
        Local97.two_ne Local97.seven_ne s) =
      Good.model (φ Local97.eta) (φ ∘ (Local97.D *ᵥ Local97.vec q)) h₂ h₇ s at hfinite
    rw [hm] at hfinite
    exact hv'.trans hfinite.symm
  have hsum (s : Bool) :
      m • (values s 1-values s 0) + x • (values s 2-values s 0) +
      y • (values s 3-values s 0) + z • (values s 4-values s 0) = 0 := by
    exact local_map_marks ζ (fun q => N *ᵥ Pull.incl q) regularOrigin (regularP X Y Z)
      regularA regularB regularC m x y z hrel (J false s).1 (J false s).2 R
  let pairs (j : Fin 5) := (values false j-values false 0,values true j-values true 0)
  have hd' (j : Fin 5) : pairs j = H₂ (Local97.hom (label97 (ix j))) := by
    change pairs j = H₂ (Local97.hom (full97.getD (ix j).val 0))
    rw [← Local97.actual_projection97 (ix j)]
    change (values false j-values false 0,values true j-values true 0) = _
    rw [eq false j,eq false 0,eq true j,eq true 0]
    have h0 : Local97.coords97 (ix 0) = (1,0,0) := selected97.1
    rw [h0]
    let P := Local97.coords97 (ix j)
    let O : C5.Pt := (1,0,0)
    change (H (Local97.rawProject false P) - H (Local97.rawProject false O),
      H (Local97.rawProject true P) - H (Local97.rawProject true O)) =
      (H (Local97.rawProject false P - Local97.rawProject false O),
        H (Local97.rawProject true P - Local97.rawProject true O))
    simp only [map_sub]
  have hpairs : m • pairs 1+x • pairs 2 + y • pairs 3+z • pairs 4 = 0 := by
    apply Prod.ext
    · simpa only [pairs,Prod.fst_add,Prod.smul_fst,Prod.fst_zero] using hsum false
    · simpa only [pairs,Prod.snd_add,Prod.smul_snd,Prod.snd_zero] using hsum true
  rw [hd',hd',hd',hd'] at hpairs
  have hi₁ : ix 1 = i97 := rfl
  have hi₂ : ix 2 = 94 := rfl
  have hi₃ : ix 3 = 97 := rfl
  have hi₄ : ix 4 = 3 := rfl
  rw [hi₁,hi₂,hi₃,hi₄] at hpairs
  let C := H₂.comp Local97.hom
  have hC : Function.Injective C := hH2.comp Local97.injective_hom
  refine ⟨i97,hC ?_⟩
  simpa only [C,AddMonoidHom.comp_apply,map_add,map_zsmul,map_zero] using hpairs

end
end FctCubeSeven.C5.Realization

end JoinC5GoodPeriods
