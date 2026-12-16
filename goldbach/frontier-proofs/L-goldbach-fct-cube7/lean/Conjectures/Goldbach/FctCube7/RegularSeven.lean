import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases
import Conjectures.Goldbach.FctCube7.Pack0008
import Mathlib.Algebra.Module.Prod
import Mathlib.Tactic.Abel
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Algebra.GroupWithZero.Associated
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.NormNum
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Tactic.IntervalCases

/-!
Reduced Mordell–Weil sieve for curve C5 in Poonen, Schaefer and Stoll,
Twists of X(7) and primitive solutions to x² + y³ = z⁷, §§7 and 13.
The projected tables below come from split line incidences at 97 and
split line and conic incidences at 13. The finite arithmetic only
needs exponents 2 and 7. No information at 23 or modulo 49 is used.

The group argument is conditional on three generators, local character
maps and the indicated reductions. It does not postulate a Jacobian,
prove a rank bound, or assert that these maps are realized.
-/

namespace FctCubeSeven.C5

abbrev Pt := ℕ × ℕ × ℕ

def chart (p : ℕ) : List Pt :=
  ((List.range p).flatMap fun y =>
    ((List.range p).filter fun z =>
      (6*y*z + 3*y^3 + 3*y*z^2 + 3*y^3*z) % p ==
      (2*y + 2*z + 9*y^2*z + z^3 + y*z^3) % p).map fun z => (1,y,z)) ++
    (((List.range p).filter fun z => (3*z) % p == z^3 % p).map fun z => (0,1,z)) ++
    [(0,0,1)]

def rows13 : List (Pt × ZMod 2 × ZMod 7) :=
  [((1, 0, 0), 0, 0), ((1, 1, 1), 0, 6), ((1, 2, 3), 1, 6),
   ((1, 4, 9), 1, 4), ((1, 5, 11), 1, 3), ((1, 5, 12), 1, 6),
   ((1, 7, 12), 1, 3), ((1, 8, 3), 1, 0), ((1, 9, 11), 1, 6),
   ((1, 10, 4), 1, 0), ((0, 1, 0), 1, 3), ((0, 1, 4), 0, 6),
   ((0, 1, 9), 0, 6), ((0, 0, 1), 1, 0)]

def rows97 : List (Pt × ZMod 2 × ZMod 7 × ZMod 7) :=
  [((1, 0, 0), 0, 0, 0), ((1, 0, 17), 1, 2, 1), ((1, 0, 80), 1, 5, 5),
   ((1, 1, 1), 0, 0, 5), ((1, 2, 63), 0, 6, 5), ((1, 3, 13), 0, 5, 6),
   ((1, 3, 26), 0, 0, 5), ((1, 3, 36), 0, 2, 2), ((1, 4, 88), 1, 5, 2),
   ((1, 7, 28), 1, 3, 0), ((1, 7, 33), 0, 0, 0), ((1, 7, 75), 1, 4, 6),
   ((1, 8, 33), 1, 1, 6), ((1, 13, 88), 1, 6, 2), ((1, 15, 19), 1, 0, 5),
   ((1, 17, 84), 1, 4, 5), ((1, 18, 0), 1, 0, 2), ((1, 19, 74), 1, 6, 6),
   ((1, 21, 4), 0, 3, 5), ((1, 21, 12), 0, 1, 1), ((1, 21, 53), 0, 3, 0),
   ((1, 22, 5), 1, 2, 6), ((1, 24, 19), 0, 2, 2), ((1, 25, 30), 1, 0, 5),
   ((1, 25, 33), 1, 6, 6), ((1, 25, 63), 0, 1, 2), ((1, 26, 32), 0, 6, 5),
   ((1, 27, 49), 0, 3, 2), ((1, 29, 63), 0, 0, 5), ((1, 29, 69), 1, 1, 4),
   ((1, 29, 94), 1, 6, 4), ((1, 30, 62), 1, 0, 5), ((1, 31, 38), 0, 6, 6),
   ((1, 31, 73), 0, 6, 6), ((1, 31, 95), 0, 2, 1), ((1, 35, 73), 0, 2, 5),
   ((1, 36, 27), 1, 4, 6), ((1, 38, 11), 0, 3, 0), ((1, 39, 40), 0, 5, 2),
   ((1, 41, 36), 0, 4, 1), ((1, 42, 10), 1, 0, 5), ((1, 42, 50), 0, 2, 1),
   ((1, 42, 67), 1, 5, 0), ((1, 43, 3), 1, 0, 5), ((1, 44, 70), 0, 6, 3),
   ((1, 45, 21), 0, 2, 6), ((1, 45, 29), 1, 2, 0), ((1, 45, 90), 1, 3, 0),
   ((1, 46, 34), 1, 0, 0), ((1, 46, 74), 0, 3, 4), ((1, 46, 91), 1, 4, 2),
   ((1, 47, 88), 0, 3, 1), ((1, 50, 35), 1, 5, 3), ((1, 51, 67), 0, 1, 0),
   ((1, 51, 70), 0, 0, 5), ((1, 51, 73), 0, 6, 1), ((1, 52, 20), 1, 0, 4),
   ((1, 52, 61), 1, 5, 4), ((1, 52, 83), 0, 2, 5), ((1, 55, 6), 1, 3, 4),
   ((1, 55, 41), 1, 4, 1), ((1, 55, 72), 0, 0, 1), ((1, 56, 19), 1, 5, 5),
   ((1, 56, 39), 0, 4, 4), ((1, 56, 93), 1, 5, 4), ((1, 58, 30), 1, 4, 3),
   ((1, 58, 62), 0, 4, 3), ((1, 58, 77), 1, 6, 0), ((1, 59, 7), 1, 3, 2),
   ((1, 60, 25), 1, 5, 5), ((1, 62, 41), 0, 2, 4), ((1, 63, 71), 0, 1, 4),
   ((1, 66, 74), 1, 5, 2), ((1, 72, 62), 1, 3, 4), ((1, 73, 41), 1, 1, 0),
   ((1, 73, 84), 1, 1, 4), ((1, 73, 89), 0, 5, 2), ((1, 74, 67), 1, 1, 5),
   ((1, 75, 31), 1, 4, 2), ((1, 76, 70), 0, 1, 4), ((1, 78, 48), 0, 4, 5),
   ((1, 79, 0), 1, 0, 3), ((1, 80, 18), 0, 3, 6), ((1, 81, 13), 0, 2, 1),
   ((1, 83, 84), 0, 2, 3), ((1, 84, 86), 1, 1, 2), ((1, 85, 29), 0, 5, 2),
   ((1, 90, 36), 0, 1, 2), ((1, 92, 13), 0, 0, 5), ((1, 92, 30), 0, 3, 4),
   ((1, 92, 82), 0, 4, 4), ((1, 93, 39), 1, 6, 3), ((1, 94, 39), 1, 4, 5),
   ((1, 96, 29), 1, 0, 3), ((0, 1, 0), 0, 0, 1), ((0, 1, 10), 1, 1, 5),
   ((0, 1, 87), 1, 6, 0), ((0, 0, 1), 0, 0, 0)]

set_option maxHeartbeats 8000000 in
theorem chart_certificate :
    rows13.map Prod.fst = chart 13 ∧ rows13.length = 14 ∧
    rows97.map Prod.fst = chart 97 ∧ rows97.length = 98 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem disjoint :
    ∀ u ∈ rows13, ∀ v ∈ rows97,
    u.2.1 = 0 → u.2.2 = 1 + v.2.2.2 + v.2.2.2 →
    v.2.1 = 0 → v.2.2.1 = 0 → False := by
  decide +kernel

variable {J : Type*} [AddCommGroup J] {R : Type*} [CommRing R]

def ev (q : J × J × J) (f : J →+ R) : R × R × R :=
  (f q.1, f q.2.1, f q.2.2)

def GeneratedByThree (J : Type*) [AddCommGroup J] : Prop :=
  ∃ r s t : J, ∀ x : J, ∃ i j k : ℤ, x = i • r + j • s + k • t

theorem detection [Finite R] (h : GeneratedByThree J) (q : J × J × J)
    (hs : Function.Surjective (ev (R := R) q)) :
    Function.Injective (ev (R := R) q) := by
  obtain ⟨r,s,t,gen⟩ := h
  have hi : Function.Injective (ev (R := R) (r,s,t)) := by
    intro f g e
    change (f r, f s, f t) = (g r, g s, g t) at e
    simp only [Prod.mk.injEq] at e
    ext x
    obtain ⟨i,j,k,hx⟩ := gen x
    rw [hx]
    simp only [map_add, AddMonoidHom.map_zsmul, e.1, e.2.1, e.2.2]
  let u := Function.surjInv hs
  have hu : Function.RightInverse u (ev (R := R) q) := Function.rightInverse_surjInv hs
  have hok : Function.Surjective (ev (r,s,t) ∘ u) :=
    Finite.surjective_of_injective (hi.comp hu.injective)
  have hs' : Function.Surjective u := by
    intro f
    obtain ⟨a,ha⟩ := hok (ev (r,s,t) f)
    exact ⟨a,hi ha⟩
  intro f g e
  obtain ⟨a,rfl⟩ := hs' f
  obtain ⟨b,rfl⟩ := hs' g
  rw [hu a,hu b] at e
  exact congrArg u e

def mix (f g h : J →+ R) (a b c : R) : J →+ R where
  toFun x := a*f x + b*g x + c*h x
  map_zero' := by simp
  map_add' x y := by simp only [map_add]; ring

def combine (x y z : R × R × R) (a b c : R) : R × R × R :=
  (a*x.1 + b*y.1 + c*z.1, a*x.2.1 + b*y.2.1 + c*z.2.1,
   a*x.2.2 + b*y.2.2 + c*z.2.2)

theorem ev_mix (q : J × J × J) (f g h : J →+ R) (a b c : R) :
    ev q (mix f g h a b c) = combine (ev q f) (ev q g) (ev q h) a b c := rfl

theorem dual2 (q : J × J × J) (f g h : J →+ ZMod 2)
    (hf : ev q f = (1,1,0)) (hg : ev q g = (0,0,1)) (hh : ev q h = (1,0,1)) :
    Function.Surjective (ev (R := ZMod 2) q) := by
  rintro ⟨a,b,c⟩
  refine ⟨mix f g h b (c-a+b) (a-b),?_⟩
  rw [ev_mix,hf,hg,hh]
  simp only [combine, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

theorem dual7 (q : J × J × J) (f g h : J →+ ZMod 7)
    (hf : ev q f = (1,0,3)) (hg : ev q g = (1,0,5)) (hh : ev q h = (0,1,4)) :
    Function.Surjective (ev (R := ZMod 7) q) := by
  rintro ⟨a,b,c⟩
  let k := 4*(c-3*a-4*b)
  refine ⟨mix f g h (a-k) k b,?_⟩
  rw [ev_mix,hf,hg,hh]
  simp only [combine, Prod.mk.injEq]
  refine ⟨by ring, by ring, ?_⟩
  have he : (2 : ZMod 7) * 4 = 1 := by decide +kernel
  calc
    (a-k)*3 + k*5 + b*4 = 3*a + (2*4)*(c-3*a-4*b) + 4*b := by unfold k; ring
    _ = c := by rw [he]; ring

theorem sieve (h : GeneratedByThree J) (q : J × J × J) (t : J)
    (a b c χ₂ δ : J →+ ZMod 2) (d ψ γ χ₇ ε : J →+ ZMod 7)
    (ha : ev q a = (1,1,0)) (hb : ev q b = (0,0,1)) (hc : ev q c = (1,0,1))
    (hd : ev q d = (1,0,3)) (hψ : ev q ψ = (1,0,5)) (hγ : ev q γ = (0,1,4))
    (hχ₂ : ev q χ₂ = (1,1,0)) (hχ₇ : ev q χ₇ = (3,0,6))
    (hδ : ev q δ = (0,0,0)) (hε : ev q ε = (0,0,0))
    (hat : a t = 0) (hdt : d t = 1)
    (h13 : ∃ p : Pt, (p, χ₂ t, χ₇ t) ∈ rows13)
    (h97 : ∃ p : Pt, (p, δ t, ε t, ψ t) ∈ rows97) : False := by
  have i₂ := detection h q (dual2 q a b c ha hb hc)
  have i₇ := detection h q (dual7 q d ψ γ hd hψ hγ)
  have e₂ : χ₂ = a := i₂ (hχ₂.trans ha.symm)
  have e₇ : χ₇ = mix d ψ ψ 1 1 1 := by
    apply i₇
    rw [ev_mix,hd,hψ,hχ₇]
    decide +kernel
  have eδ : δ = 0 := i₂ hδ
  have eε : ε = 0 := i₇ hε
  obtain ⟨p,hp⟩ := h13
  obtain ⟨r,hr⟩ := h97
  apply disjoint _ hp _ hr
  · exact (congrArg (fun u : J →+ ZMod 2 => u t) e₂).trans hat
  · change χ₇ t = 1 + ψ t + ψ t
    rw [e₇]
    change 1 * d t + 1 * ψ t + 1 * ψ t = _
    simp only [hdt, one_mul]
  · change δ t = 0
    rw [eδ] ; rfl
  · change ε t = 0
    rw [eε] ; rfl

end FctCubeSeven.C5

/- For the Mordell–Weil sieve of Poonen, Schaefer and Stoll, section 13.
The argument uses only the size of the quotient by two and absence of
seven torsion in the actual finitely generated group. -/

namespace FctCubeSeven.C5

open scoped DirectSum

variable {J : Type*} [AddCommGroup J]

abbrev ModQuot (J : Type*) [AddCommGroup J] (p : ℕ) :=
  ModN J p

private theorem finite_mod [AddGroup.FG J] (p : ℕ) (h : p ≠ 0) :
    Finite (ModQuot J p) := by
  let : NeZero p := ⟨h⟩
  let : Module.Finite ℤ J := Module.Finite.iff_addGroup_fg.mpr inferInstance
  exact inferInstance

private theorem killed (p : ℕ) (x : ZMod p) : p • x = 0 := by
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

private def toMod {V : Type*} [AddCommGroup V] (p : ℕ)
    (f : J →+ V) (h : ∀ x : V, p • x = 0) : ModQuot J p →+ V :=
  (ModN.liftEquiv (G := J) (n := p) (M := V)).symm ⟨f,fun x => h (f x)⟩

private theorem dual_card (p : ℕ) [Fact p.Prime] [Finite (ModQuot J p)] :
    Finite (J →+ ZMod p) ∧ Nat.card (J →+ ZMod p) ≤ Nat.card (ModQuot J p) := by
  classical
  let f (a : J →+ ZMod p) := toMod p a (killed p)
  have hf : Function.Injective f := by
    intro a b h
    ext x
    exact DFunLike.congr_fun h (QuotientAddGroup.mk x : ModQuot J p)
  let : Module.Finite (ZMod p) (ModQuot J p) := Module.Finite.of_finite
  let b := Module.finBasis (ZMod p) (ModQuot J p)
  let e : (ModQuot J p →+ ZMod p) ≃ (_ → ZMod p) :=
    (AddMonoidHom.toZModLinearMapEquiv p).toEquiv.trans (b.constr (ZMod p)).toEquiv.symm
  let : Finite (ModQuot J p →+ ZMod p) := Finite.of_equiv _ e.symm
  have hc : Nat.card (ModQuot J p →+ ZMod p) = Nat.card (ModQuot J p) :=
    (Nat.card_congr e).trans (Nat.card_congr b.equivFun.toEquiv).symm
  exact ⟨Finite.of_injective f hf,(Nat.card_le_card_of_injective f hf).trans_eq hc⟩

private theorem free_rank [AddGroup.FG J] {T : Type*} [AddCommGroup T] {n : ℕ}
    (e : J ≃+ (Fin n →₀ ℤ) × T) (h : Nat.card (ModQuot J 2) ≤ 8) : n ≤ 3 := by
  let f : J →+ (Fin n → ZMod 2) :=
    { toFun := fun x i => ((e x).1 i : ZMod 2)
      map_zero' := by funext i; simp
      map_add' := by intro x y; funext i; simp }
  have hf : Function.Surjective f := by
    intro a
    let v : Fin n →₀ ℤ := Finsupp.equivFunOnFinite.symm (fun i => ((a i).val : ℤ))
    refine ⟨e.symm (v,0),?_⟩
    funext i
    change ((e (e.symm (v,0))).1 i : ZMod 2) = a i
    rw [e.apply_symm_apply]
    simp only [v,Finsupp.coe_equivFunOnFinite_symm,Int.cast_natCast,ZMod.natCast_zmod_val]
  let g := toMod 2 f (fun a => by funext i; exact killed 2 (a i))
  have hg : Function.Surjective g := by
    intro a
    obtain ⟨x,hx⟩ := hf a
    exact ⟨QuotientAddGroup.mk x,hx⟩
  let : Finite (ModQuot J 2) := finite_mod 2 (by decide)
  have hc := (Nat.card_le_card_of_surjective g hg).trans h
  rw [Nat.card_fun,Nat.card_fin,Nat.card_zmod] at hc
  by_contra! hn
  have hh : (2:ℕ)^4 ≤ 2^n := Nat.pow_le_pow_right (by decide) (by omega)
  norm_num at hh
  omega

private theorem dual_seven {T : Type*} [AddCommGroup T] [Finite T] {n : ℕ}
    (e : J ≃+ (Fin n →₀ ℤ) × T) (h7 : ∀ x : J, (7 : ℕ) • x = 0 → x = 0) :
    Finite (J →+ ZMod 7) ∧ Nat.card (J →+ ZMod 7) ≤ 7^n := by
  classical
  have hz (x : T) (hx : (7:ℕ) • x = 0) : x = 0 := by
    have hn : (7:ℕ) • e.symm (0,x) = 0 := by
      rw [← map_nsmul]
      simp [hx]
    have hh := congrArg (fun y : J => (e y).2) (h7 _ hn)
    simpa using hh
  have hi : Function.Injective (fun x : T => (7:ℕ) • x) := by
    intro x y h
    apply sub_eq_zero.mp
    apply hz
    change (7:ℕ) • x = (7:ℕ) • y at h
    rw [smul_sub,h,sub_self]
  have hs := Finite.surjective_of_injective hi
  have ht (f : J →+ ZMod 7) (x : T) : f (e.symm (0,x)) = 0 := by
    obtain ⟨y,hy⟩ := hs x
    change (7:ℕ) • y = x at hy
    rw [← hy]
    rw [show ((0 : Fin n →₀ ℤ),(7:ℕ) • y) = (7:ℕ) • (0,y) by simp,
      map_nsmul,map_nsmul]
    exact killed 7 _
  let L (f : J →+ ZMod 7) (i : Fin n) := f (e.symm (Finsupp.single i 1,0))
  have hL : Function.Injective L := by
    intro f g he
    have hfree (z : Fin n →₀ ℤ) : f (e.symm (z,0)) = g (e.symm (z,0)) := by
      induction z using Finsupp.induction_linear with
      | zero =>
        change f (e.symm (0 : (Fin n →₀ ℤ) × T)) = g (e.symm 0)
        simp only [map_zero]
      | add x y hx hy =>
        rw [show (x+y,(0:T)) = (x,0)+(y,0) by simp, map_add,map_add,map_add,hx,hy]
      | single i a =>
        have ha : (Finsupp.single i a,(0:T)) = a • (Finsupp.single i (1:ℤ),(0:T)) := by
          apply Prod.ext
          · ext j
            by_cases hij : i = j <;> simp [hij]
          · simp
        rw [ha,map_zsmul,map_zsmul,map_zsmul]
        exact congrArg (a • ·) (congrFun he i)
    ext x
    have hsplit : x = e.symm ((e x).1,0) + e.symm (0,(e x).2) := by
      rw [← map_add]
      simp
    rw [hsplit,map_add,map_add,ht f,ht g,add_zero,add_zero,hfree]
  refine ⟨Finite.of_injective L hL, ?_⟩
  simpa only [Nat.card_fun,Nat.card_fin,Nat.card_zmod] using Nat.card_le_card_of_injective L hL

theorem detection_fg [AddGroup.FG J] (h₂ : Nat.card (ModQuot J 2) ≤ 8)
    (h₇ : ∀ x : J, (7 : ℕ) • x = 0 → x = 0) (q : J × J × J)
    (s₂ : Function.Surjective (ev (R := ZMod 2) q))
    (s₇ : Function.Surjective (ev (R := ZMod 7) q)) :
    Function.Injective (ev (R := ZMod 2) q) ∧ Function.Injective (ev (R := ZMod 7) q) := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let : Finite (ModQuot J 2) := finite_mod 2 (by decide)
  obtain ⟨hf₂,hc₂⟩ := dual_card (J := J) 2
  let : Finite (J →+ ZMod 2) := hf₂
  refine ⟨(s₂.bijective_of_nat_card_le ( (hc₂.trans h₂).trans ?_)).1,?_⟩
  · simpa only [Nat.card_prod,Nat.card_zmod] using (by decide : 8 ≤ 2*(2*2))
  obtain ⟨n,ι,fin,p,hp,k,⟨e⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod J
  let : Fintype ι := fin
  let : ∀ i : ι, NeZero (p i ^ k i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
  let : Finite (⨁ i : ι, ZMod (p i ^ k i)) := Finite.of_equiv _ DFinsupp.equivFunOnFintype.symm
  have hn := free_rank e h₂
  obtain ⟨hf₇,hc₇⟩ := dual_seven e h₇
  let : Finite (J →+ ZMod 7) := hf₇
  refine (s₇.bijective_of_nat_card_le (hc₇.trans ((Nat.pow_le_pow_right (by decide) hn).trans ?_))).1
  simpa only [Nat.card_prod,Nat.card_zmod] using (by decide : (7:ℕ)^3 ≤ 7*(7*7))

theorem sieve_of_injective (q : J × J × J) (t : J)
    (i₂ : Function.Injective (ev (R := ZMod 2) q))
    (i₇ : Function.Injective (ev (R := ZMod 7) q))
    (a χ₂ δ : J →+ ZMod 2) (d ψ χ₇ ε : J →+ ZMod 7)
    (ha : ev q a = (1,1,0)) (hd : ev q d = (1,0,3)) (hψ : ev q ψ = (1,0,5))
    (hχ₂ : ev q χ₂ = (1,1,0)) (hχ₇ : ev q χ₇ = (3,0,6))
    (hδ : ev q δ = (0,0,0)) (hε : ev q ε = (0,0,0))
    (hat : a t = 0) (hdt : d t = 1)
    (h13 : ∃ p : Pt, (p, χ₂ t, χ₇ t) ∈ rows13)
    (h97 : ∃ p : Pt, (p, δ t, ε t, ψ t) ∈ rows97) : False := by
  have e₂ : χ₂ = a := i₂ (hχ₂.trans ha.symm)
  have e₇ : χ₇ = mix d ψ ψ 1 1 1 := by
    apply i₇
    rw [ev_mix,hd,hψ,hχ₇]
    decide +kernel
  have eδ : δ = 0 := i₂ hδ
  have eε : ε = 0 := i₇ hε
  obtain ⟨p,hp⟩ := h13
  obtain ⟨r,hr⟩ := h97
  apply disjoint _ hp _ hr
  · exact (congrArg (fun u : J →+ ZMod 2 => u t) e₂).trans hat
  · change χ₇ t = 1 + ψ t + ψ t
    rw [e₇]
    change 1 * d t + 1 * ψ t + 1 * ψ t = _
    simp only [hdt, one_mul]
  · change δ t = 0
    rw [eδ] ; rfl
  · change ε t = 0
    rw [eε] ; rfl

theorem sieve_fg [AddGroup.FG J] (h₂ : Nat.card (ModQuot J 2) ≤ 8)
    (h₇ : ∀ x : J, (7 : ℕ) • x = 0 → x = 0)
    (q : J × J × J) (t : J)
    (a b c χ₂ δ : J →+ ZMod 2) (d ψ γ χ₇ ε : J →+ ZMod 7)
    (ha : ev q a = (1,1,0)) (hb : ev q b = (0,0,1)) (hc : ev q c = (1,0,1))
    (hd : ev q d = (1,0,3)) (hψ : ev q ψ = (1,0,5)) (hγ : ev q γ = (0,1,4))
    (hχ₂ : ev q χ₂ = (1,1,0)) (hχ₇ : ev q χ₇ = (3,0,6))
    (hδ : ev q δ = (0,0,0)) (hε : ev q ε = (0,0,0))
    (hat : a t = 0) (hdt : d t = 1)
    (h13 : ∃ p : Pt, (p, χ₂ t, χ₇ t) ∈ rows13)
    (h97 : ∃ p : Pt, (p, δ t, ε t, ψ t) ∈ rows97) : False := by
  obtain ⟨i₂,i₇⟩ := detection_fg h₂ h₇ q (dual2 q a b c ha hb hc) (dual7 q d ψ γ hd hψ hγ)
  exact sieve_of_injective q t i₂ i₇ a χ₂ δ d ψ χ₇ ε ha hd hψ hχ₂ hχ₇ hδ hε hat hdt h13 h97

end FctCubeSeven.C5

/- Poonen, Schaefer and Stoll section 13, in a form using only one
principal divisor relation on the four known points and the input point.
This finite implication does not assume a Jacobian construction. -/
namespace FctCubeSeven.C5

structure RelationCoeffs (p : ℕ) where
  m : ZMod p
  x : ZMod p
  y : ZMod p
  z : ZMod p

def RelationCoeffs.Nonzero {p : ℕ} (r : RelationCoeffs p) : Prop :=
  ¬ (r.m = 0 ∧ r.x = 0 ∧ r.y = 0 ∧ r.z = 0)

def RelationCoeffs.vanishes {p : ℕ} (r : RelationCoeffs p)
    (value x y z : ZMod p) : Prop :=
  r.m * value + r.x * x + r.y * y + r.z * z = 0

theorem sieve_principal (r₂ : RelationCoeffs 2) (r₇ : RelationCoeffs 7)
    (n₂ : r₂.Nonzero) (n₇ : r₇.Nonzero)
    (b c χ₂ δ : ZMod 2) (ψ γ χ₇ ε : ZMod 7)
    (a₂ : r₂.vanishes 0 1 1 0) (b₂ : r₂.vanishes b 0 0 1)
    (c₂ : r₂.vanishes c 1 0 1)
    (d₇ : r₇.vanishes 1 1 0 3) (ψ₇ : r₇.vanishes ψ 1 0 5)
    (γ₇ : r₇.vanishes γ 0 1 4)
    (χ₂h : r₂.vanishes χ₂ 1 1 0) (χ₇h : r₇.vanishes χ₇ 3 0 6)
    (δh : r₂.vanishes δ 0 0 0) (εh : r₇.vanishes ε 0 0 0)
    (h13 : ∃ p : Pt, (p,χ₂,χ₇) ∈ rows13)
    (h97 : ∃ p : Pt, (p,δ,ε,ψ) ∈ rows97) : False := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  unfold RelationCoeffs.vanishes at a₂ b₂ c₂ d₇ ψ₇ γ₇ χ₂h χ₇h δh εh
  have hm₂ : r₂.m ≠ 0 := by
    intro h
    have hz : r₂.z = 0 := by simpa [h] using b₂
    have hx : r₂.x = 0 := by simpa [h,hz] using c₂
    have hy : r₂.y = 0 := by simpa [h,hx] using a₂
    exact n₂ ⟨h,hx,hy,hz⟩
  have hm₇ : r₇.m ≠ 0 := by
    intro h
    have he : r₇.x+r₇.z*3=0 := by simpa [h] using d₇
    have hf : r₇.x+r₇.z*5=0 := by simpa [h] using ψ₇
    have hz' : (2 : ZMod 7)*r₇.z = 0 := by linear_combination hf-he
    have hz : r₇.z = 0 := (mul_eq_zero.mp hz').resolve_left (by decide)
    have hx : r₇.x = 0 := by simpa [hz] using he
    have hy : r₇.y = 0 := by simpa [h,hz] using γ₇
    exact n₇ ⟨h,hx,hy,hz⟩
  have hχ₂ : χ₂ = 0 := (mul_eq_zero.mp (show r₂.m*χ₂=0 by
    linear_combination χ₂h-a₂)).resolve_left hm₂
  have hδ : δ = 0 := (mul_eq_zero.mp (by simpa using δh)).resolve_left hm₂
  have hε : ε = 0 := (mul_eq_zero.mp (by simpa using εh)).resolve_left hm₇
  have hχ₇ : χ₇ = 1+ψ+ψ := by
    apply mul_left_cancel₀ hm₇
    have h6 : (6:ZMod 7)=3+5+5 := by decide
    have h3 : (3:ZMod 7)=1+1+1 := by decide
    rw [h6] at χ₇h
    have he : r₇.m*(χ₇-(1+ψ+ψ))=0 := by
      rw [show r₇.x*(3:ZMod 7)=r₇.x*(1+1+1) from congrArg (r₇.x * ·) h3] at χ₇h
      linear_combination χ₇h-d₇-ψ₇-ψ₇
    exact sub_eq_zero.mp (by simpa only [mul_sub] using he)
  obtain ⟨p,hp⟩ := h13
  obtain ⟨q,hq⟩ := h97
  exact disjoint _ hp _ hq hχ₂ hχ₇ hδ hε

end FctCubeSeven.C5

/-!
Finite certificates for the reduced sieve in Poonen, Schaefer and
Stoll, §13. The full incidence-group labels have orders 2198 and 98.
Each prime-order subgroup contains a difference of two distinct
unordered pairs of points. For a smooth plane quartic, distinct
effective degree-two divisors are not linearly equivalent. The lemmas
below isolate the resulting injectivity argument from the geometric
construction of the homomorphisms, which remains a separate obligation.
-/

namespace FctCubeSeven.C5

abbrev V := ZMod 98 × ZMod 98 × ZMod 98
abbrev Quad := ℕ × ℕ × ℕ × ℕ

def full13 : List (ZMod 2198) :=
  [0, 1896, 209, 2041, 381, 153, 647,
   2023, 1679, 77, 1641, 1714, 1728, 1197]

def tests13 : List (ZMod 2198 × Quad) :=
  [(1099, (10, 13, 1, 3)), (314, (8, 12, 1, 13)),
   (14, (0, 12, 0, 11))]

def full97 : List V :=
  [(0, 0, 0), (84, 12, 69), (18, 90, 85), (48, 97, 25), (53, 47, 50),
   (33, 14, 89), (0, 28, 44), (69, 60, 21), (3, 5, 83), (29, 54, 96),
   (86, 23, 17), (85, 25, 41), (15, 14, 34), (66, 60, 97), (7, 56, 86),
   (15, 11, 35), (74, 53, 18), (84, 1, 92), (13, 24, 39), (18, 94, 82),
   (71, 82, 33), (93, 84, 46), (24, 50, 34), (66, 10, 87), (43, 58, 90),
   (91, 34, 75), (41, 35, 60), (97, 10, 35), (0, 14, 16), (25, 87, 79),
   (77, 1, 59), (77, 28, 86), (43, 79, 48), (19, 83, 54), (40, 38, 52),
   (97, 53, 46), (51, 33, 53), (45, 42, 43), (8, 87, 59), (73, 41, 84),
   (50, 8, 7), (18, 51, 61), (34, 43, 86), (63, 14, 86), (15, 79, 30),
   (69, 46, 31), (63, 54, 70), (68, 2, 53), (14, 7, 70), (30, 69, 27),
   (58, 26, 57), (75, 30, 59), (49, 37, 95), (10, 93, 85), (64, 50, 28),
   (28, 57, 41), (0, 21, 24), (85, 94, 8), (17, 85, 24), (6, 3, 54),
   (72, 61, 2), (24, 38, 0), (15, 87, 21), (72, 96, 76), (15, 17, 57),
   (81, 42, 80), (83, 79, 62), (36, 79, 12), (12, 44, 79), (31, 75, 73),
   (3, 64, 81), (7, 62, 73), (30, 25, 22), (82, 86, 91), (69, 68, 58),
   (97, 75, 61), (34, 57, 35), (2, 57, 68), (55, 16, 56), (65, 64, 83),
   (56, 38, 16), (70, 42, 25), (40, 51, 33), (13, 25, 50), (32, 9, 45),
   (17, 37, 27), (28, 37, 89), (2, 92, 36), (0, 56, 2), (95, 43, 72),
   (7, 3, 80), (60, 19, 38), (12, 78, 27), (53, 4, 80), (52, 3, 7),
   (50, 49, 0), (0, 50, 49), (94, 94, 92)]

def tests97 : List (V × Quad) :=
  [((49, 0, 0), (3, 93, 0, 94)), ((49, 0, 49), (77, 84, 18, 81)),
   ((49, 49, 0), (66, 91, 7, 29)), ((49, 49, 49), (77, 92, 3, 62)),
   ((0, 49, 0), (25, 31, 1, 17)), ((0, 49, 49), (22, 92, 0, 67)),
   ((0, 0, 49), (63, 82, 1, 86)), ((14, 0, 0), (63, 78, 0, 12)),
   ((14, 0, 14), (91, 93, 1, 15)), ((14, 0, 28), (14, 85, 0, 53)),
   ((14, 0, 42), (45, 93, 1, 61)), ((14, 0, 56), (32, 90, 2, 2)),
   ((14, 0, 70), (8, 74, 1, 60)), ((14, 0, 84), (8, 36, 0, 34)),
   ((14, 14, 0), (0, 31, 0, 43)), ((14, 14, 14), (23, 81, 0, 61)),
   ((14, 14, 28), (59, 60, 0, 54)), ((14, 14, 42), (2, 18, 5, 73)),
   ((14, 14, 56), (65, 72, 0, 35)), ((14, 14, 70), (30, 81, 2, 85)),
   ((14, 14, 84), (84, 88, 0, 41)), ((14, 28, 0), (26, 89, 0, 22)),
   ((14, 28, 14), (13, 73, 1, 40)), ((14, 28, 28), (32, 48, 0, 24)),
   ((14, 28, 42), (5, 27, 0, 19)), ((14, 28, 56), (9, 33, 1, 3)),
   ((14, 28, 70), (58, 97, 0, 35)), ((14, 28, 84), (24, 34, 0, 74)),
   ((14, 42, 0), (30, 33, 2, 54)), ((14, 42, 14), (28, 71, 0, 25)),
   ((14, 42, 28), (27, 65, 0, 23)), ((14, 42, 42), (27, 45, 1, 47)),
   ((14, 42, 56), (36, 91, 0, 27)), ((14, 42, 70), (25, 84, 1, 29)),
   ((14, 42, 84), (15, 87, 8, 88)), ((14, 56, 0), (36, 82, 0, 31)),
   ((14, 56, 14), (62, 66, 0, 1)), ((14, 56, 28), (17, 90, 1, 25)),
   ((14, 56, 42), (6, 71, 0, 25)), ((14, 56, 56), (4, 49, 0, 7)),
   ((14, 56, 70), (53, 58, 0, 18)), ((14, 56, 84), (10, 16, 3, 56)),
   ((14, 70, 0), (28, 84, 0, 41)), ((14, 70, 14), (62, 86, 0, 9)),
   ((14, 70, 28), (28, 36, 2, 33)), ((14, 70, 42), (39, 58, 3, 55)),
   ((14, 70, 56), (5, 95, 1, 66)), ((14, 70, 70), (44, 58, 0, 19)),
   ((14, 70, 84), (19, 37, 1, 46)), ((14, 84, 0), (71, 88, 0, 25)),
   ((14, 84, 14), (24, 48, 0, 32)), ((14, 84, 28), (6, 84, 0, 41)),
   ((14, 84, 42), (56, 69, 8, 48)), ((14, 84, 56), (29, 65, 2, 16)),
   ((14, 84, 70), (31, 87, 3, 85)), ((14, 84, 84), (14, 64, 0, 38)),
   ((0, 14, 0), (15, 27, 0, 48)), ((0, 14, 14), (5, 75, 4, 31)),
   ((0, 14, 28), (0, 6, 0, 28)), ((0, 14, 42), (10, 90, 7, 22)),
   ((0, 14, 56), (78, 88, 1, 45)), ((0, 14, 70), (8, 65, 1, 56)),
   ((0, 14, 84), (60, 94, 1, 34)), ((0, 0, 14), (15, 91, 0, 51))]

def project13 (x : ZMod 2198) : ZMod 2 × ZMod 7 :=
  (x.val, x.val)

def project97 (x : V) : ZMod 2 × ZMod 7 × ZMod 7 :=
  ((x.1.val : ZMod 2) + x.2.1.val + x.2.2.val,
   (x.1.val : ZMod 7) - x.2.1.val, 5 * (x.1.val : ZMod 7) - x.2.2.val)

theorem projections :
    full13.map project13 = rows13.map Prod.snd ∧
    full97.map project97 = rows97.map Prod.snd := by
  decide +kernel

variable {A G : Type*} [AddCommGroup A] [AddCommGroup G]

def Sep (l : List A) (f : A →+ G) : Prop :=
  ∀ i j k m : ℕ, i ≤ j → j < l.length → k ≤ m → m < l.length →
    (i,j) ≠ (k,m) → f (l.getD i 0) + f (l.getD j 0) ≠ f (l.getD k 0) + f (l.getD m 0)

def Check (l : List A) (rs : List (A × Quad)) : Prop :=
  ∀ r ∈ rs, r.2.1 ≤ r.2.2.1 ∧ r.2.2.1 < l.length ∧ r.2.2.2.1 ≤ r.2.2.2.2 ∧
    r.2.2.2.2 < l.length ∧ (r.2.1,r.2.2.1) ≠ (r.2.2.2.1,r.2.2.2.2) ∧
    r.1 = l.getD r.2.1 0 + l.getD r.2.2.1 0 - (l.getD r.2.2.2.1 0 + l.getD r.2.2.2.2 0)

theorem check13 : Check full13 tests13 := by unfold Check; decide +kernel
theorem check97 : Check full97 tests97 := by unfold Check; decide +kernel

theorem detects {l : List A} {rs : List (A × Quad)} {f : A →+ G} (hc : Check l rs)
    (hs : Sep l f) {v : A} (hv : v ∈ rs.map Prod.fst) : f v ≠ 0 := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hv
  obtain ⟨hi,hj,hk,hm,hd,eq⟩ := hc r hr
  rw [eq,map_sub,map_add,map_add]
  exact sub_ne_zero.mpr (hs _ _ _ _ hi hj hk hm hd)

theorem injective13 (f : ZMod 2198 →+ G) (h : Sep full13 f) : Function.Injective f := by
  have ho : addOrderOf (f 1) = 2198 := by
    apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul
    · rw [← map_nsmul,show (2198 : ℕ) • (1 : ZMod 2198) = 0 by decide +kernel,map_zero]
    · intro p hp hd
      change p ∣ 2 * (7 * 157) at hd
      rw [hp.dvd_mul, hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp Nat.prime_two,
        Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7),
        Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 157)] at hd
      rw [← map_nsmul]
      apply detects check13 h
      rcases hd with rfl | rfl | rfl <;> decide +kernel
  intro x y he
  have hz : (x-y).val • f 1 = 0 := by
    rw [← map_nsmul,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val,map_sub,he,sub_self]
  have hd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hz
  rw [ho] at hd
  exact sub_eq_zero.mp ((ZMod.val_eq_zero _).mp
    (Nat.eq_zero_of_dvd_of_lt hd (ZMod.val_lt _)))

def r₂ : List (ZMod 98) := [0,49]
def r₇ : List (ZMod 98) := [0,14,28,42,56,70,84]

theorem killed2 : ∀ x : ZMod 98, (2 : ℕ) • x = 0 → x ∈ r₂ := by decide +kernel
theorem killed7 : ∀ x : ZMod 98, (7 : ℕ) • x = 0 → x ∈ r₇ := by decide +kernel

theorem hit2 :
    ∀ a ∈ r₂, ∀ b ∈ r₂, ∀ c ∈ r₂, (a,b,c) ≠ (0 : V) →
      (a,b,c) ∈ tests97.map Prod.fst := by
  decide +kernel

set_option maxHeartbeats 9000000 in
theorem hit7 :
    ∀ a ∈ r₇, ∀ b ∈ r₇, ∀ c ∈ r₇, (a,b,c) ≠ (0 : V) →
      ∃ k ∈ [1,2,3,4,5,6], (k : ℕ) • (a,b,c) ∈ tests97.map Prod.fst := by
  decide +kernel

theorem injective97 (f : V →+ G) (h : Sep full97 f) : Function.Injective f := by
  have test2 : ∀ v : V, f v = 0 → (2 : ℕ) • v = 0 → v = 0 := by
    rintro ⟨a,b,c⟩ he hx
    change ((2 : ℕ) • a,(2 : ℕ) • b,(2 : ℕ) • c) = (0,0,0) at hx
    simp only [Prod.mk.injEq] at hx
    by_contra hn
    exact detects check97 h (hit2 a (killed2 a hx.1) b (killed2 b hx.2.1) c (killed2 c hx.2.2) hn) he
  have test7 : ∀ v : V, f v = 0 → (7 : ℕ) • v = 0 → v = 0 := by
    rintro ⟨a,b,c⟩ he hx
    change ((7 : ℕ) • a,(7 : ℕ) • b,(7 : ℕ) • c) = (0,0,0) at hx
    simp only [Prod.mk.injEq] at hx
    by_contra hn
    obtain ⟨k,_,hk⟩ := hit7 a (killed7 a hx.1) b (killed7 b hx.2.1) c (killed7 c hx.2.2) hn
    exact detects check97 h hk (by rw [map_nsmul,he,smul_zero])
  intro x y he
  let v := x-y
  have hv : f v = 0 := by rw [show v = x-y from rfl,map_sub,he,sub_self]
  have h98 : (98 : ℕ) • v = 0 := by
    have aux : ∀ x : ZMod 98, (98 : ℕ) • x = 0 := by decide +kernel
    change ((98 : ℕ) • v.1, (98 : ℕ) • v.2.1, (98 : ℕ) • v.2.2) = (0,0,0)
    rw [aux,aux,aux]
  have h49 : (49 : ℕ) • v = 0 :=
    test2 _ (by rw [map_nsmul,hv,smul_zero]) (by rw [smul_smul]; exact h98)
  have h7 : (7 : ℕ) • v = 0 :=
    test7 _ (by rw [map_nsmul,hv,smul_zero]) (by rw [smul_smul]; exact h49)
  exact sub_eq_zero.mp (test7 v hv h7)

end FctCubeSeven.C5

/-!
An elementary bound for the geometric two-torsion calculation in
Poonen, Schaefer and Stoll, section 11.1. This file handles the
algebraic classification step, independently of divisor theory.

In the ordered basis x²,y²,z²,yz,zx,xy the following Gram matrices
all represent twice the Klein quartic. A representation of the
quartic as a determinant of two by two conics has rank at most three.
The Schur equations reduce to two short cyclic systems. They give
four and five candidates respectively, up to a seventh root. This
bounds the number of nets over any field of characteristic zero.
-/

namespace FctCubeSeven.KleinNets

open Matrix Polynomial
open scoped Classical
variable {K : Type*} [Field K]

def gram (a b c p q r : K) : Matrix (Fin 6) (Fin 6) K :=
  !![0,a,b,p,0,1;
     a,0,c,1,q,0;
     b,c,0,0,1,r;
     p,1,0,-2*c,-r,-q;
     0,q,1,-r,-2*b,-p;
     1,0,r,-q,-p,-2*a]

def Low (a b c p q r : K) := (gram a b c p q r).rank ≤ 3

variable {a b c p q r x y z s : K}

theorem rotate (h : Low a b c p q r) : Low c a b q r p := by
  let σ : Fin 6 → Fin 6 := ![1,2,0,4,5,3]
  have he : gram c a b q r p = (gram a b c p q r).submatrix σ σ := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [Low,he]
  exact (rank_submatrix_le _ _ _).trans h

theorem minor (h : Low a b c p q r) (i j : Fin 4 → Fin 6) :
    ((gram a b c p q r).submatrix i j).det = 0 := by
  by_contra hn
  have hr := (rank_submatrix_le (gram a b c p q r) i j).trans h
  rw [rank_of_det_ne_zero hn,Fintype.card_fin] at hr
  exact (by decide : ¬ 4 ≤ 3) hr

private theorem four (m : Matrix (Fin 4) (Fin 4) K) :
    m.det =
      m 0 0 * (m.submatrix ![1,2,3] ![1,2,3]).det -
      m 0 1 * (m.submatrix ![1,2,3] ![0,2,3]).det +
      m 0 2 * (m.submatrix ![1,2,3] ![0,1,3]).det -
      m 0 3 * (m.submatrix ![1,2,3] ![0,1,2]).det := by
  rw [det_succ_row_zero]
  have h0 : (0:Fin 4).succAbove = ![1,2,3] := by funext i; fin_cases i <;> rfl
  have h1 : (1:Fin 4).succAbove = ![0,2,3] := by funext i; fin_cases i <;> rfl
  have h2 : (2:Fin 4).succAbove = ![0,1,3] := by funext i; fin_cases i <;> rfl
  have h3 : (3:Fin 4).succAbove = ![0,1,2] := by funext i; fin_cases i <;> rfl
  have hu : (Fin.succ : Fin 3 → Fin 4) = ![1,2,3] := by funext i; fin_cases i <;> rfl
  rw [Fin.sum_univ_four,h0,h1,h2,h3,hu]
  norm_num
  ring

theorem nonzero (h : Low a b c p q r) : a ≠ 0 := by
  intro ha
  subst a
  have hm := minor h ![0,1,5,3] ![0,1,5,3]
  rw [four] at hm
  simp only [det_fin_three,submatrix_apply] at hm
  simp [gram] at hm

theorem diagonal (h : Low a b c p q r) : (b-c*p)^2 = 4*a*b*c^2 := by
  have hm := minor h ![0,1,2,3] ![0,1,2,3]
  rw [four] at hm
  simp only [det_fin_three,submatrix_apply] at hm
  simp [gram] at hm
  linear_combination hm

theorem mixed (h : Low a b c p q r) :
    -2*a*b*c*r-a*b-a*c*p+b^2*q-b*c*p*q = 0 := by
  have hm := minor h ![0,1,2,3] ![0,1,2,4]
  rw [four] at hm
  simp only [det_fin_three,submatrix_apply] at hm
  simp [gram] at hm
  linear_combination hm

variable [CharZero K]

def first (a b c p : K) := (b-c*p)/(2*a*c^2)

theorem first_eq (h : Low a b c p q r) : b-c*p = 2*a*c^2*first a b c p := by
  have ha := nonzero h
  have hc := nonzero (rotate h)
  unfold first
  field_simp

theorem square (h : Low a b c p q r) : a*c^2*(first a b c p)^2 = b := by
  have ha := nonzero h
  have hc := nonzero (rotate h)
  unfold first
  field_simp
  linear_combination diagonal h

private theorem cyclic (h : Low a b c p q r)
    (hx : b-c*p = 2*a*c^2*x) (hy : a-b*q = 2*b^2*c*y) (hz : c-a*r = 2*a^2*b*z)
    (hX : a*c^2*x^2 = b) (hY : b^2*c*y^2 = a) (hZ : a^2*b*z^2 = c)
    (hs : s = a*b*c*x*y*z) :
    x*y-2*y+s*z+2*(1-s) = 0 := by
  subst s
  have ha := nonzero h
  have hb := nonzero (rotate (rotate h))
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (2:K) ≠ 0) ha) hb)
  linear_combination x*y*(a+b*q)*hx - 2*a*c^2*x^2*y*hy + 2*b*c*x*y*hz +
    4*y*(a-b^2*c*y)*hX - 4*b*hY + 2*b*c*x*y*hZ - x*y*mixed h

def D (x : K) := x^2-2*x-1
def Y (s x : K) := -2*x-2*(1-s)
def Z (s x : K) := s*((2-x)*Y s x-2*(1-s)*D x)

private theorem systems (hx : x ≠ 0) (hs : s^2 = 1)
    (h1 : x*y-2*y+s*z+2*(1-s) = 0) (h2 : y*z-2*z+s*x+2*(1-s) = 0)
    (h3 : z*x-2*x+s*y+2*(1-s) = 0) :
    y = Y s x / D x ∧ z = Z s x / D x ∧
    ((s = 1 ∧ (x-1)*(x^3-7*x^2+7*x+7) = 0) ∨
     (s = -1 ∧ (x^2-3*x+4)*(x^3-x^2-9*x+1) = 0)) := by
  have hy : D x*y = Y s x := by
    unfold D Y
    linear_combination x*h1-s*h3 + (y-2)*hs
  have hz : D x*z = Z s x := by
    unfold Z
    rw [← hy]
    linear_combination s*D x*h1 - D x*z*hs
  have he : s = 1 ∨ s = -1 := sq_eq_one_iff.mp hs
  have hd : D x ≠ 0 := by
    intro h
    rw [h,zero_mul] at hy
    rcases he with rfl | rfl
    · apply hx
      unfold Y at hy
      linear_combination hy/2
    · have e : x = -2 := by
        unfold Y at hy
        linear_combination hy/2
      rw [e] at h
      norm_num [D] at h
  refine ⟨(eq_div_iff hd).mpr ((mul_comm _ _).trans hy),
    (eq_div_iff hd).mpr ((mul_comm _ _).trans hz),?_⟩
  have hr : Y s x*Z s x-2*Z s x*D x+(s*x+2*(1-s))*D x^2 = 0 := by
    rw [← hy,← hz]
    linear_combination D x^2*h2
  rcases he with rfl | rfl
  · left
    refine ⟨rfl,?_⟩
    apply mul_left_cancel₀ hx
    unfold Z D Y at hr
    linear_combination hr
  · right
    refine ⟨rfl,?_⟩
    unfold Z D Y at hr
    linear_combination -hr

abbrev Params (K : Type*) := K × K × K × K × K × K

def recover (x y z c : K) : Params K :=
  let a := 1/(c^5*x^4*y^2)
  let b := a*c^2*x^2
  (a,b,c,(b-2*a*c^2*x)/c,(a-2*b^2*c*y)/b,(c-2*a^2*b*z)/a)

private theorem code (h : Low a b c p q r)
    (hx : b-c*p = 2*a*c^2*x) (hy : a-b*q = 2*b^2*c*y) (hz : c-a*r = 2*a^2*b*z)
    (hX : a*c^2*x^2 = b) (hY : b^2*c*y^2 = a) (hZ : a^2*b*z^2 = c)
    (hs : s = a*b*c*x*y*z) :
    s^2 = 1 ∧ x ≠ 0 ∧ c^7 = z/(s*x^5*y^3) ∧ recover x y z c = (a,b,c,p,q,r) := by
  have ha := nonzero h
  have hb := nonzero (rotate (rotate h))
  have hc := nonzero (rotate h)
  have hx' : x ≠ 0 := by intro e; rw [e,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at hX; exact hb hX.symm
  have hy' : y ≠ 0 := by intro e; rw [e,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at hY; exact ha hY.symm
  have h1 : s^2 = 1 := by
    subst s
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero ha hb) hc)
    linear_combination a^2*b^3*c*y^2*z^2*hX + a^2*b^2*z^2*hY + a*b*hZ
  have hs' : s ≠ 0 := by intro e; rw [e, zero_pow (by decide : (2:ℕ) ≠ 0)] at h1; exact zero_ne_one h1
  have hu : a*c^5*x^4*y^2 = 1 := by
    apply mul_left_cancel₀ ha
    linear_combination c*y^2*(a*c^2*x^2+b)*hX + hY
  refine ⟨h1,hx',?_,?_⟩
  · apply (eq_div_iff (mul_ne_zero (mul_ne_zero hs' (pow_ne_zero _ hx')) (pow_ne_zero _ hy'))).mpr
    rw [hs]
    linear_combination -a*c^8*x^6*y^4*z*hX + (a*c^5*x^4*y^2+1)*z*hu
  · have hA : 1/(c^5*x^4*y^2) = a := by
      apply (div_eq_iff (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hc)
        (pow_ne_zero _ hx')) (pow_ne_zero _ hy'))).mpr
      linear_combination -hu
    simp only [recover,hA,hX,Prod.mk.injEq,true_and]
    refine ⟨(div_eq_iff hc).mpr ?_,(div_eq_iff hb).mpr ?_,(div_eq_iff ha).mpr ?_⟩
    · linear_combination hx
    · linear_combination hy
    · linear_combination hz


noncomputable def positive : K[X] := (X-1)*(X^3-7*X^2+7*X+7)
noncomputable def negative : K[X] := (X^2-3*X+4)*(X^3-X^2-9*X+1)

noncomputable def fibre (s x : K) : Finset (Params K) :=
  let y := Y s x / D x
  let z := Z s x / D x
  (nthRootsFinset 7 (z/(s*x^5*y^3))).image (recover x y z)

noncomputable def branch (s : K) (f : K[X]) : Finset (Params K) :=
  f.roots.toFinset.biUnion (fibre s)

noncomputable def candidates (K : Type*) [Field K] : Finset (Params K) :=
  branch 1 positive ∪ branch (-1) negative

omit [CharZero K] in
theorem branch_card (s : K) (f : K[X]) :
    (branch s f).card ≤ f.natDegree*7 := by
  have h (x : K) : (fibre s x).card ≤ 7 := by
    unfold fibre
    dsimp only
    refine Finset.card_image_le.trans ?_
    rw [nthRootsFinset_def]
    exact (Multiset.toFinset_card_le _).trans (card_nthRoots _ _)
  exact (Finset.card_biUnion_le_card_mul _ (fibre s) 7 fun x _ => h x).trans
    (Nat.mul_le_mul_right _ ((Multiset.toFinset_card_le _).trans (card_roots' _)))

omit [CharZero K] in
theorem cap : (candidates K).card ≤ 63 := by
  have hp : (positive : K[X]).natDegree ≤ 4 := by unfold positive; compute_degree
  have hn : (negative : K[X]).natDegree ≤ 5 := by unfold negative; compute_degree
  exact (Finset.card_union_le _ _).trans <| Nat.add_le_add
    ((branch_card (1:K) positive).trans (Nat.mul_le_mul_right 7 hp))
    ((branch_card (-1:K) negative).trans (Nat.mul_le_mul_right 7 hn))

set_option maxHeartbeats 1500000 in
theorem classified (h : Low a b c p q r) : (a,b,c,p,q,r) ∈ candidates K := by
  let x := first a b c p
  let y := first c a b q
  let z := first b c a r
  let s := a*b*c*x*y*z
  have hx : b-c*p = 2*a*c^2*x := first_eq h
  have hy : a-b*q = 2*b^2*c*y := by
    rw [first_eq (rotate h)]
    unfold y
    ring
  have hz : c-a*r = 2*a^2*b*z := by
    rw [first_eq (rotate (rotate h))]
    unfold z
    ring
  have hu : a*c^2*x^2 = b := square h
  have hv : b^2*c*y^2 = a := by rw [mul_comm (b^2)]; exact square (rotate h)
  have hw : a^2*b*z^2 = c := by rw [mul_comm (a^2)]; exact square (rotate (rotate h))
  obtain ⟨hs,hx',hc,hcode⟩ := code h hx hy hz hu hv hw (show s = _ from rfl)
  have h1 := cyclic h hx hy hz hu hv hw (show s = _ from rfl)
  have h2 := cyclic (x := y) (y := z) (z := x) (s := s) (rotate h) (first_eq (rotate h))
    (show c-a*r = 2*a^2*b*z from hz)
    (show b-c*p = 2*c^2*a*x by rw [hx]; ring)
    (square (rotate h)) hw (show c^2*a*x^2 = b by rw [mul_comm (c^2)]; exact hu)
    (by unfold s; ring)
  have h3 := cyclic (x := z) (y := x) (z := y) (s := s) (rotate (rotate h)) (first_eq (rotate (rotate h)))
    (show b-c*p = 2*c^2*a*x by rw [hx]; ring) hy
    (square (rotate (rotate h))) (show c^2*a*x^2 = b by rw [mul_comm (c^2)]; exact hu) hv
    (by unfold s; ring)
  obtain ⟨ey,ez,e⟩ := systems hx' hs h1 h2 h3
  have hf : (a,b,c,p,q,r) ∈ fibre s x := by
    unfold fibre
    dsimp only
    rw [← ey,← ez]
    exact Finset.mem_image.mpr ⟨c,(mem_nthRootsFinset (by decide : 0 < 7) _).mpr hc,hcode⟩
  apply Finset.mem_union.mpr
  rcases e with ⟨he,hr⟩ | ⟨he,hr⟩
  · left
    have hn : (positive : K[X]) ≠ 0 := by
      intro he
      have h0 := congrArg (eval (0:K)) he
      norm_num [positive] at h0
    rw [he] at hf
    exact Finset.mem_biUnion.mpr ⟨x,Multiset.mem_toFinset.mpr ((mem_roots hn).mpr (by
      simpa [IsRoot,positive] using hr)),hf⟩
  · right
    have hn : (negative : K[X]) ≠ 0 := by
      intro he
      have h0 := congrArg (eval (0:K)) he
      norm_num [negative] at h0
    rw [he] at hf
    exact Finset.mem_biUnion.mpr ⟨x,Multiset.mem_toFinset.mpr ((mem_roots hn).mpr (by
      simpa [IsRoot,negative] using hr)),hf⟩


abbrev Conic (K : Type*) := Fin 6 → K

def form (f : Conic K) (x y z : K) :=
  f 0*x^2 + f 1*y^2 + f 2*z^2 + f 3*y*z + f 4*z*x + f 5*x*y

def net (f g h : Conic K) : Matrix (Fin 6) (Fin 6) K :=
  Matrix.of fun i j => f i*h j + h i*f j - 2*g i*g j

omit [CharZero K] in
theorem net_rank (f g h : Conic K) : (net f g h).rank ≤ 3 := by
  let A : Matrix (Fin 6) (Fin 3) K := Matrix.of fun i j => ![f i,h i,g i] j
  let B : Matrix (Fin 3) (Fin 6) K := Matrix.of fun i j => ![h j,f j,-2*g j] i
  have he : net f g h = A*B := by
    ext i j
    simp [A,B,net,Matrix.mul_apply,Fin.sum_univ_succ]
    ring
  rw [he]
  exact (rank_mul_le_left _ _).trans (A.rank_le_card_width.trans (Fintype.card_fin _).le)

def realize (v : Params K) : Matrix (Fin 6) (Fin 6) K :=
  gram v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2

set_option maxHeartbeats 4400000 in
theorem net_form (f g h : Conic K)
    (hc : ∀ x y z : K, form f x y z * form h x y z - form g x y z ^ 2 =
      x^3*y + y^3*z + z^3*x) :
    ∃ a b c p q r : K, net f g h = gram a b c p q r := by
  let m := net f g h
  have hs (i j : Fin 6) : m i j = m j i := by
    simp [m,net]
    ring
  have e0 := hc 1 0 0
  have e1 := hc 0 1 0
  have e2 := hc 0 0 1
  have e3 := hc 1 1 0
  have e4 := hc (-1) 1 0
  have e5 := hc 2 1 0
  have e6 := hc 0 1 1
  have e7 := hc 0 (-1) 1
  have e8 := hc 0 2 1
  have e9 := hc 1 0 1
  have e10 := hc 1 0 (-1)
  have e11 := hc 1 0 2
  have e12 := hc 1 1 1
  have e13 := hc (-1) 1 1
  have e14 := hc 1 (-1) 1
  unfold form at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
  have h00 : m 0 0 = 0 := by
    simp only [m,net,of_apply]
    linear_combination (2)*e0
  have h04 : m 0 4 = 0 := by
    simp only [m,net,of_apply]
    linear_combination (-1/2)*e0 + (2)*e2 + (1)*e9 + (-1/3)*e10 + (-1/6)*e11
  have h05 : m 0 5 = 1 := by
    simp only [m,net,of_apply]
    linear_combination (-2)*e0 + (1/2)*e1 + (-1/2)*e3 + (-1/6)*e4 + (1/6)*e5
  have h11 : m 1 1 = 0 := by
    simp only [m,net,of_apply]
    linear_combination (2)*e1
  have h13 : m 1 3 = 1 := by
    simp only [m,net,of_apply]
    linear_combination (-2)*e1 + (1/2)*e2 + (-1/2)*e6 + (-1/6)*e7 + (1/6)*e8
  have h15 : m 1 5 = 0 := by
    simp only [m,net,of_apply]
    linear_combination (2)*e0 + (-1/2)*e1 + (1)*e3 + (-1/3)*e4 + (-1/6)*e5
  have h22 : m 2 2 = 0 := by
    simp only [m,net,of_apply]
    linear_combination (2)*e2
  have h23 : m 2 3 = 0 := by
    simp only [m,net,of_apply]
    linear_combination (2)*e1 + (-1/2)*e2 + (1)*e6 + (-1/3)*e7 + (-1/6)*e8
  have h24 : m 2 4 = 1 := by
    simp only [m,net,of_apply]
    linear_combination (1/2)*e0 + (-2)*e2 + (-1/2)*e9 + (-1/6)*e10 + (1/6)*e11
  have h33 : m 3 3 = -2*m 1 2 := by
    simp only [m,net,of_apply]
    linear_combination (-2)*e1 + (-2)*e2 + (1)*e6 + (1)*e7
  have h34 : m 3 4 = -m 2 5 := by
    simp only [m,net,of_apply]
    linear_combination (-1)*e0 + (-1)*e1 + (-1)*e2 + (1)*e4 + (1/2)*e6 + (1/2)*e7 + (1/2)*e9 + (1/2)*e10 + (-1/2)*e13 + (-1/2)*e14
  have h35 : m 3 5 = -m 1 4 := by
    simp only [m,net,of_apply]
    linear_combination (1)*e0 + (1)*e1 + (1)*e2 + (-1/2)*e3 + (-1/2)*e4 + (-1/2)*e6 + (-1/2)*e7 + (-1)*e9 + (1/2)*e12 + (1/2)*e14
  have h44 : m 4 4 = -2*m 0 2 := by
    simp only [m,net,of_apply]
    linear_combination (-2)*e0 + (-2)*e2 + (1)*e9 + (1)*e10
  have h45 : m 4 5 = -m 0 3 := by
    simp only [m,net,of_apply]
    linear_combination (1)*e0 + (1)*e1 + (1)*e2 + (-1/2)*e3 + (-1/2)*e4 + (-1)*e6 + (-1/2)*e9 + (-1/2)*e10 + (1/2)*e12 + (1/2)*e13
  have h55 : m 5 5 = -2*m 0 1 := by
    simp only [m,net,of_apply]
    linear_combination (-2)*e0 + (-2)*e1 + (1)*e3 + (1)*e4
  refine ⟨m 0 1,m 0 2,m 1 2,m 0 3,m 1 4,m 2 5,?_⟩
  ext i j
  change m i j = _
  fin_cases i <;> fin_cases j
  · exact h00
  · exact rfl
  · exact rfl
  · exact rfl
  · exact h04
  · exact h05
  · exact (hs 1 0).trans rfl
  · exact h11
  · exact rfl
  · exact h13
  · exact rfl
  · exact h15
  · exact (hs 2 0).trans rfl
  · exact (hs 2 1).trans rfl
  · exact h22
  · exact h23
  · exact h24
  · exact rfl
  · exact (hs 3 0).trans rfl
  · exact (hs 3 1).trans h13
  · exact (hs 3 2).trans h23
  · exact h33
  · exact h34
  · exact h35
  · exact (hs 4 0).trans h04
  · exact (hs 4 1).trans rfl
  · exact (hs 4 2).trans h24
  · exact (hs 4 3).trans h34
  · exact h44
  · exact h45
  · exact (hs 5 0).trans h05
  · exact (hs 5 1).trans h15
  · exact (hs 5 2).trans rfl
  · exact (hs 5 3).trans h35
  · exact (hs 5 4).trans h45
  · exact h55

theorem all_nets :
    ∃ L : Finset (Matrix (Fin 6) (Fin 6) K), L.card ≤ 63 ∧
      ∀ f g h : Conic K, (∀ x y z : K,
        form f x y z * form h x y z - form g x y z ^ 2 = x^3*y + y^3*z + z^3*x) →
        net f g h ∈ L := by
  refine ⟨(candidates K).image realize, Finset.card_image_le.trans cap, ?_⟩
  intro f g h hF
  obtain ⟨a,b,c,p,q,r,he⟩ := net_form f g h hF
  have hl : Low a b c p q r := by rw [Low,← he]; exact net_rank _ _ _
  exact Finset.mem_image.mpr ⟨(a,b,c,p,q,r),classified hl,he.symm⟩


/-!
Pass from the Gram bound to actual square classes at a generic
point. On the quartic, the zeroth row of each classified net
represents the same square class as its first diagonal conic.
The case of a determinant that vanishes as a polynomial is handled
by polarization at an ordinary point and gives the trivial class.
-/

section Classes

variable {E : Type*} [Field E] [CharZero E] [IsAlgClosed K]

omit [CharZero K] [CharZero E] in
private theorem root (ρ : K →+* E) (u : K) : ∃ d, d^2 = ρ u := by
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq u (by decide : 0 < 2)
  exact ⟨ρ v,by rw [← map_pow,hv]⟩

omit [CharZero K] [IsAlgClosed K] [CharZero E] in
theorem polar (f : Conic E) (a b c x y z t : E) :
    form f (a+t*x) (b+t*y) (c+t*z) =
      form f a b c + (form f (a+x) (b+y) (c+z) - form f a b c - form f x y z)*t +
      form f x y z*t^2 := by
  unfold form
  ring

private theorem polar_identity {u v w F G H A B C : E}
    (h0 : u*w = v^2) (hF : F*H = G^2)
    (ht : ∀ t : E, (u+A*t+F*t^2)*(w+C*t+H*t^2) = (v+B*t+G*t^2)^2) :
    F*(u*B-v*A)^2 = u*(u*G-v*F)^2 := by
  have h1 : u*C+w*A = 2*v*B := by
    linear_combination ht 1 - ht (-1)/3 - ht 2/6 - h0/2 + 2*hF
  have h2 : u*H+w*F+A*C = 2*v*G+B^2 := by
    linear_combination ht 1/2 + ht (-1)/2 - h0 - hF
  linear_combination (F^2*u-A^2*F)*h0 + u^3*hF + F*A*u*h1 - F*u^2*h2

omit [IsAlgClosed K] [CharZero K] [CharZero E] in
private theorem point (ρ : K →+* E) (x y z : E) (f : Conic K)
    (hn : form (ρ ∘ f) x y z ≠ 0) : ∃ a b c, form f a b c ≠ 0 := by
  by_contra! h
  have h0 : f 0 = 0 := by simpa [form] using h 1 0 0
  have h1 : f 1 = 0 := by simpa [form] using h 0 1 0
  have h2 : f 2 = 0 := by simpa [form] using h 0 0 1
  have h3 : f 3 = 0 := by simpa [form,h1,h2] using h 0 1 1
  have h4 : f 4 = 0 := by simpa [form,h0,h2] using h 1 0 1
  have h5 : f 5 = 0 := by simpa [form,h0,h1] using h 1 1 0
  exact hn (by simp [form,h0,h1,h2,h3,h4,h5])

omit [IsAlgClosed K] [CharZero K] [CharZero E] in
theorem map_form (ρ : K →+* E) (a b c : K) (f : Conic K) :
    form (ρ ∘ f) (ρ a) (ρ b) (ρ c) = ρ (form f a b c) := by
  simp [form]

omit [CharZero E] in
private theorem rad {u F p q d : E} (hu : u ≠ 0) (hp : p ≠ 0) (hd : d^2 = u)
    (he : F*q^2 = u*p^2) : IsSquare F := by
  have hq : q ≠ 0 := by
    intro e
    rw [e,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at he
    exact mul_ne_zero hu (pow_ne_zero 2 hp) he.symm
  rw [isSquare_iff_exists_sq]
  refine ⟨d*p/q,?_⟩
  rw [div_pow,mul_pow,hd]
  exact (eq_div_iff (pow_ne_zero _ hq)).mpr he

omit [CharZero K] in
theorem singular (ρ : K →+* E) (x y z : E) (f g h : Conic K)
    (hn : form (ρ ∘ f) x y z ≠ 0)
    (hi : ∀ b : K, form (ρ ∘ g) x y z ≠ ρ b * form (ρ ∘ f) x y z)
    (ht : ∀ a b c : E, form (ρ ∘ f) a b c * form (ρ ∘ h) a b c =
      form (ρ ∘ g) a b c ^ 2) :
    IsSquare (form (ρ ∘ f) x y z) := by
  obtain ⟨a,b,c,hp⟩ := point ρ x y z f hn
  have he := ht (ρ a) (ρ b) (ρ c)
  have ht' (t : E) := ht (ρ a + t*x) (ρ b + t*y) (ρ c + t*z)
  simp only [polar,map_form] at ht'
  simp only [map_form] at he
  have hv := polar_identity he (ht x y z) ht'
  have hu : ρ (form f a b c) ≠ 0 := (map_ne_zero_iff _ ρ.injective).mpr hp
  have hm : ρ (form f a b c)*form (ρ ∘ g) x y z -
      ρ (form g a b c)*form (ρ ∘ f) x y z ≠ 0 := by
    intro eq
    apply hi (form g a b c / form f a b c)
    rw [map_div₀,div_mul_eq_mul_div]
    exact (eq_div_iff hu).mpr ((mul_comm _ _).trans (sub_eq_zero.mp eq))
  obtain ⟨d,hd⟩ := root ρ (form f a b c)
  exact rad hu hm hd hv

omit [CharZero K] [CharZero E] in
theorem row_square (ρ : K →+* E) (x y z : E) (f g h : Conic K)
    (hf : form (ρ ∘ f) x y z * form (ρ ∘ h) x y z = form (ρ ∘ g) x y z ^ 2)
    (hp : f 0*h 0 = g 0^2) :
    IsSquare (form (ρ ∘ (net f g h 0)) x y z * form (ρ ∘ f) x y z) := by
  have he : form (ρ ∘ (net f g h 0)) x y z =
      ρ (f 0)*form (ρ ∘ h) x y z + ρ (h 0)*form (ρ ∘ f) x y z -
      2*ρ (g 0)*form (ρ ∘ g) x y z := by
    simp [form,net,map_ofNat]
    ring
  have h0 := congrArg ρ hp
  rw [map_mul,map_pow] at h0
  rw [he,isSquare_iff_exists_sq]
  by_cases hu : ρ (f 0) = 0
  · rw [hu,zero_mul] at h0
    obtain ⟨d,hd⟩ := root ρ (h 0)
    rw [hu,eq_zero_of_pow_eq_zero h0.symm]
    exact ⟨d*form (ρ ∘ f) x y z,by rw [mul_pow,hd]; ring⟩
  · obtain ⟨d,hd⟩ := root ρ (f 0)
    refine ⟨(ρ (f 0)*form (ρ ∘ g) x y z - ρ (g 0)*form (ρ ∘ f) x y z)/d,?_⟩
    rw [div_pow,hd]
    apply (eq_div_iff hu).mpr
    linear_combination (ρ (f 0))^2*hf + form (ρ ∘ f) x y z^2*h0


omit [CharZero K] [CharZero E] [IsAlgClosed K] in
private theorem transport (ρ : K →+* E) (f g h : Conic K) (l : K)
    (ht : ∀ a b c : E, form (ρ ∘ f) a b c * form (ρ ∘ h) a b c -
      form (ρ ∘ g) a b c ^ 2 = ρ l * (a^3*b+b^3*c+c^3*a)) (d : K) (hd : d^2*l = 1)
    (a b c : K) : form (d • f) a b c * form (d • h) a b c - form (d • g) a b c ^ 2 =
      a^3*b+b^3*c+c^3*a := by
  have h0 : form f a b c*form h a b c-form g a b c^2 = l*(a^3*b+b^3*c+c^3*a) := by
    apply ρ.injective
    have ht' := ht (ρ a) (ρ b) (ρ c)
    simpa only [map_form,map_sub,map_mul,map_pow,map_add] using ht'
  have hs (v : Conic K) : form (d • v) a b c = d*form v a b c := by
    simp only [form,Pi.smul_apply,smul_eq_mul]
    ring
  rw [hs,hs,hs]
  linear_combination d^2*h0 + (a^3*b+b^3*c+c^3*a)*hd

omit [CharZero K] [CharZero E] [IsAlgClosed K] in
private theorem row_scale (ρ : K →+* E) (f g h : Conic K) (d : K) (x y z : E) :
    form (ρ ∘ net (d • f) (d • g) (d • h) 0) x y z =
    (ρ d)^2 * form (ρ ∘ net f g h 0) x y z := by
  have hu : ρ ∘ net (d • f) (d • g) (d • h) 0 =
      (ρ d)^2 • (ρ ∘ net f g h 0) := by
    funext i
    simp [net]
    ring
  rw [hu]
  simp only [form,Pi.smul_apply,smul_eq_mul]
  ring

theorem square_classes (ρ : K →+* E) (x y z : E)
    (hK : x^3*y+y^3*z+z^3*x = 0)
    (hnd : ∀ u : Conic K, form (ρ ∘ u) x y z = 0 → u = 0) :
    ∃ S : Finset E, S.card ≤ 64 ∧ 0 ∉ S ∧
      ∀ (f g h : Conic K) (l : K),
      (∀ a b c : E, form (ρ ∘ f) a b c * form (ρ ∘ h) a b c -
        form (ρ ∘ g) a b c ^ 2 = ρ l * (a^3*b+b^3*c+c^3*a)) →
      form (ρ ∘ f) x y z ≠ 0 →
      (∀ b : K, form (ρ ∘ g) x y z ≠ ρ b * form (ρ ∘ f) x y z) →
      ∃ w ∈ S, IsSquare (w * form (ρ ∘ f) x y z) := by
  let val : Params K → E := fun v => form (ρ ∘ realize v 0) x y z
  let L := (candidates K).image val
  have hn : 0 ∉ L := by
    intro hh
    obtain ⟨v,_,hv⟩ := Finset.mem_image.mp hh
    have hz := congrFun (hnd (realize v 0) hv) (5 : Fin 6)
    exact one_ne_zero (show (1:K) = 0 from hz)
  refine ⟨insert 1 L, (Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right (Finset.card_image_le.trans cap) 1),by simp [hn],?_⟩
  intro f g h l ht hf hi
  by_cases hl : l = 0
  · subst l
    simp only [map_zero,zero_mul,sub_eq_zero] at ht
    exact ⟨1,Finset.mem_insert_self _ _,by rw [one_mul]; exact singular ρ x y z f g h hf hi ht⟩
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq l⁻¹ (by decide : 0 < 2)
  have hd' : d^2*l = 1 := by rw [hd,inv_mul_cancel₀ hl]
  obtain ⟨a,b,c,p,q,r,he⟩ := net_form (d • f) (d • g) (d • h) (transport ρ f g h l ht d hd')
  have hl' : Low a b c p q r := by rw [Low,← he]; exact net_rank _ _ _
  refine ⟨val (a,b,c,p,q,r),Finset.mem_insert_of_mem (Finset.mem_image.mpr
    ⟨_,classified hl',rfl⟩),?_⟩
  have he' : realize (a,b,c,p,q,r) = net (d • f) (d • g) (d • h) := he.symm
  have h1 := ht x y z
  rw [hK,mul_zero,sub_eq_zero] at h1
  have h2 : f 0*h 0 = g 0^2 := by
    apply ρ.injective
    simpa [form,sub_eq_zero] using ht 1 0 0
  unfold val
  rw [he',row_scale,mul_assoc]
  exact (IsSquare.sq _).mul (row_square ρ x y z f g h h1 h2)

end Classes

end FctCubeSeven.KleinNets

/-!
Lower bound for the two-torsion calculation in section 11.1 of
Poonen, Schaefer and Stoll. Compare the seven cubic sections
obtained by rotating the reference triangle. A reflected subset
differs by just two labels for an appropriate choice of reflection.
The numerical rank conclusion uses only the stated symmetries.
-/

namespace FctCubeSeven.KleinNets

open Polynomial
variable {K : Type*} [Field K] [CharZero K]

abbrev Cubic (K : Type*) := Fin 10 → K

noncomputable def conicPoly (l : Conic K) (x y z : K[X]) :=
  C (l 0)*x^2+C (l 1)*y^2+C (l 2)*z^2+C (l 3)*y*z+C (l 4)*z*x+C (l 5)*x*y

noncomputable def cubicPoly (a : Cubic K) (x y z : K[X]) :=
  let q := fun i => C (a i)
  q 0*x^3+q 1*y^3+q 2*z^3+q 3*x*y^2+q 4*y*z^2+q 5*z*x^2+
  q 6*x^2*y+q 7*y^2*z+q 8*z^2*x+q 9*x*y*z

def sectionForm {A : Type*} [CommRing A] (u x y z : A) :=
  x*y*z + u*x^2*y + u^4*y^2*z + u^2*z^2*x

omit [CharZero K] in
theorem base_certificate (x y z : K) :
    sectionForm 1 x y z ^ 2 =
    x*y*z*(-x^3-y^3-z^3+x^2*y+y^2*z+z^2*x+2*(x*y^2+y*z^2+z*x^2)+x*y*z) +
    (x*y+x*z+y*z)*(x^3*y+y^3*z+z^3*x) := by
  unfold sectionForm
  ring

set_option maxHeartbeats 5500000 in
omit [CharZero K] in
theorem cubic_separation (u v : K) (q : Cubic K) (l : Conic K)
    (he : ∀ x y z : K[X], cubicPoly q x y z ^ 2 -
        sectionForm (C u) x y z * sectionForm (C v) x y z =
        (x^3*y+y^3*z+z^3*x)*conicPoly l x y z) :
    u = v := by
  let d : K[X] :=
    C ((q 0)^2) * X^0 +
    C (2*(q 0)*(q 6) - (l 0)) * X^1 +
    C (2*(q 0)*(q 3) + (q 6)^2 - (l 5) - u*v) * X^2 +
    C (2*(q 0)*(q 1) + 2*(q 3)*(q 6) - (l 1)) * X^3 +
    C (2*(q 1)*(q 6) + (q 3)^2) * X^4 +
    C (2*(q 1)*(q 3)) * X^5 +
    C ((q 1)^2) * X^6 +
    C (2*(q 0)*(q 5)) * X^7 +
    C (2*(q 0)*(q 9) + 2*(q 5)*(q 6) - (l 4)) * X^8 +
    C (2*(q 0)*(q 7) + 2*(q 3)*(q 5) + 2*(q 6)*(q 9) - (l 3) - u - v) * X^9 +
    C (2*(q 1)*(q 5) + 2*(q 3)*(q 9) + 2*(q 6)*(q 7) - (l 0) - u^4*v - u*v^4) * X^10 +
    C (2*(q 1)*(q 9) + 2*(q 3)*(q 7) - (l 5)) * X^11 +
    C (2*(q 1)*(q 7) - (l 1)) * X^12 +
    C (2*(q 0)*(q 8) + (q 5)^2) * X^14 +
    C (2*(q 0)*(q 4) + 2*(q 5)*(q 9) + 2*(q 6)*(q 8) - (l 2) - u^2*v - u*v^2) * X^15 +
    C (2*(q 3)*(q 8) + 2*(q 4)*(q 6) + 2*(q 5)*(q 7) + (q 9)^2 - 1) * X^16 +
    C (2*(q 1)*(q 8) + 2*(q 3)*(q 4) + 2*(q 7)*(q 9) - (l 4) - u^4 - v^4) * X^17 +
    C (2*(q 1)*(q 4) + (q 7)^2 - (l 3) - u^4*v^4) * X^18 +
    C (2*(q 0)*(q 2) + 2*(q 5)*(q 8) - (l 0)) * X^21 +
    C (2*(q 2)*(q 6) + 2*(q 4)*(q 5) + 2*(q 8)*(q 9) - (l 5) - u^2 - v^2) * X^22 +
    C (2*(q 2)*(q 3) + 2*(q 4)*(q 9) + 2*(q 7)*(q 8) - (l 1) - u^4*v^2 - u^2*v^4) * X^23 +
    C (2*(q 1)*(q 2) + 2*(q 4)*(q 7) - (l 2)) * X^24 +
    C (2*(q 2)*(q 5) + (q 8)^2 - (l 4) - u^2*v^2) * X^28 +
    C (2*(q 2)*(q 9) + 2*(q 4)*(q 8) - (l 3)) * X^29 +
    C (2*(q 2)*(q 7) + (q 4)^2) * X^30 +
    C (2*(q 2)*(q 8) - (l 2)) * X^35 +
    C (2*(q 2)*(q 4)) * X^36 +
    C ((q 2)^2) * X^42
  have hd : d = 0 := by
    have h := he 1 X (X^7)
    simp only [cubicPoly,conicPoly,sectionForm] at h
    simp only [d,map_add,map_sub,map_mul,map_pow,map_ofNat,map_one]
    linear_combination h
  have h0 := congrArg (fun p : K[X] => p.coeff 0) hd
  have h6 := congrArg (fun p : K[X] => p.coeff 6) hd
  have h42 := congrArg (fun p : K[X] => p.coeff 42) hd
  have h4 := congrArg (fun p : K[X] => p.coeff 4) hd
  have h14 := congrArg (fun p : K[X] => p.coeff 14) hd
  have h30 := congrArg (fun p : K[X] => p.coeff 30) hd
  have h11 := congrArg (fun p : K[X] => p.coeff 11) hd
  have h29 := congrArg (fun p : K[X] => p.coeff 29) hd
  have h2 := congrArg (fun p : K[X] => p.coeff 2) hd
  have h9 := congrArg (fun p : K[X] => p.coeff 9) hd
  have h16 := congrArg (fun p : K[X] => p.coeff 16) hd
  simp only [d,coeff_add,coeff_C_mul_X_pow,coeff_zero] at h0 h6 h42 h4 h14 h30 h11 h29 h2 h9 h16
  norm_num at h0 h6 h42 h4 h14 h30 h11 h29 h2 h9 h16
  have ha := h0
  have hb := h6
  have hc := h42
  simp only [ha,hb,hc,mul_zero,zero_mul,zero_add] at h4 h14 h30 h11 h29 h2 h9
  have hd' := eq_zero_of_pow_eq_zero h4
  have hf := eq_zero_of_pow_eq_zero h14
  have he' := eq_zero_of_pow_eq_zero h30
  simp only [hd',he',hf,mul_zero,zero_mul,zero_add,zero_sub,neg_eq_zero] at h11 h29 h9 h16
  rw [h11] at h2
  rw [h29] at h9
  apply sub_eq_zero.mp
  apply eq_zero_of_pow_eq_zero (n := 2)
  linear_combination -(u+v+2*q 6*q 9)*h9 + 4*((q 9)^2*h2 + u*v*h16)

end FctCubeSeven.KleinNets

/-!
Seven-adic part of Poonen, Schaefer and Stoll, §12.3.
The six cases below are C1, C3, C7, C8, C9 and C10, in order.
Rows zero through six are smooth points, row seven is the singular
point, which cannot lift modulo 49. In the additive label column,
row seven instead denotes the class of the canonical divisor minus
four times the base point. The last three curves can use this class
in place of the residual cubic divisor class since 4T is linearly
equivalent to 3K for a flex triangle and 2T + 3P + R to 3K.

The reduced labels have been reconstructed from split lines, conics
and cubics. Realization as a reduction map, and the global bound on
generators modulo seven, are separate inputs to the sieve.
-/

namespace FctCubeSeven.RegularSeven

abbrev F := ZMod 7
abbrev V := F × F × F
abbrev Pt := ℤ × ℤ × ℤ

def curve (i : Fin 6) : Fin 10 :=
  match i.val with
  | 0 => 0
  | 1 => 2
  | 2 => 6
  | 3 => 7
  | 4 => 8
  | _ => 9

def form {R : Type*} [CommRing R] (i : Fin 6) (x y z : R) : R :=
  match i.val with
  | 0 => 6*x^3*y + x*z^3 + y^3*z
  | 1 => 3*x^3*y + x*z^3 + 2*y^3*z
  | 2 => -3*x^4 - 6*x^3*z + 6*x^2*y^2 - 6*x^2*y*z + 15*x^2*z^2 - 4*x*y^3 - 6*x*y*z^2 - 4*x*z^3 + 6*y^2*z^2 - 6*y*z^3
  | 3 => 2*x^4 - x^3*y - 12*x^2*y^2 + 3*x^2*z^2 - 5*x*y^3 - 6*x*y^2*z + 2*x*z^3 - 2*y^4 + 6*y^3*z + 3*y^2*z^2 + 2*y*z^3
  | 4 => 2*x^4 + 4*x^3*y - 4*x^3*z - 3*x^2*y^2 - 6*x^2*y*z + 6*x^2*z^2 - x*y^3 - 6*x*y*z^2 - 2*y^4 + 2*y^3*z - 3*y^2*z^2 + 6*y*z^3
  | _ => x^3*y - x^3*z + 3*x^2*z^2 + 3*x*y^2*z + 3*x*y*z^2 + 3*x*z^3 - y^4 + y^3*z + 3*y^2*z^2 - 12*y*z^3 + 3*z^4

def coord (i : Fin 6) (j : ℕ) : Pt :=
  let pts : List Pt := match i.val with
    | 0 => [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 6, 2), (1, 2, 1), (1, 3, 3), (1, 4, 5), (1, 2, 3)]
    | 1 => [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 6), (1, 4, 4), (1, 5, 1), (1, 6, 5), (1, 4, 5)]
    | 2 => [(0, 1, 0), (0, 0, 1), (0, 1, 1), (1, 3, 2), (1, 3, 5), (1, 6, 0), (1, 6, 4), (1, 4, 5)]
    | 3 => [(0, 0, 1), (1, 3, 0), (1, 0, 1), (1, 4, 3), (1, 6, 4), (1, 6, 5), (0, 1, 6), (1, 4, 4)]
    | 4 => [(0, 0, 1), (1, 1, 0), (1, 2, 5), (1, 4, 3), (1, 5, 0), (1, 5, 1), (1, 5, 3), (1, 2, 0)]
    | _ => [(1, 0, 0), (1, 1, 0), (1, 2, 0), (1, 3, 6), (1, 4, 0), (1, 4, 6), (1, 6, 4), (0, 1, 2)]
  pts.getD j 0

def reduce (t : Pt) : V := (t.1, t.2.1, t.2.2)

def label (i : Fin 6) (j : ℕ) : V :=
  let pts : List V := match i.val with
    | 0 => [(0, 0, 0), (0, 0, 5), (0, 0, 1), (2, 5, 3), (4, 1, 5), (1, 0, 0), (0, 1, 0), (0, 0, 1)]
    | 1 => [(0, 0, 0), (0, 0, 5), (0, 0, 1), (3, 1, 5), (3, 5, 3), (1, 0, 0), (0, 1, 0), (0, 0, 1)]
    | 2 => [(0, 0, 0), (5, 6, 1), (2, 1, 0), (3, 2, 1), (3, 4, 5), (1, 0, 0), (0, 1, 0), (0, 0, 1)]
    | 3 => [(0, 0, 0), (4, 3, 0), (5, 4, 1), (5, 6, 5), (6, 0, 1), (1, 0, 0), (0, 1, 0), (0, 0, 1)]
    | 4 => [(0, 0, 0), (2, 5, 4), (4, 3, 6), (1, 6, 3), (6, 6, 1), (1, 0, 0), (0, 1, 0), (0, 0, 1)]
    | _ => [(0, 0, 0), (5, 1, 5), (1, 6, 3), (0, 4, 1), (1, 0, 0), (0, 2, 5), (0, 1, 0), (0, 0, 1)]
  pts.getD j 0

def second (i : Fin 6) : ℕ :=
  if i.val < 2 then 3 else if i.val = 2 then 2 else 7

def limit (i : Fin 6) : ℕ :=
  if i.val < 2 ∨ i.val = 4 then 4 else if i.val = 2 then 3 else 2

def line (i : Fin 6) (x y z : F) : F × F :=
  match i.val with
  | 0 => (x+2*y,x-z)
  | 1 => (2*x-y,x+2*z)
  | 2 => (x-2*z,0)
  | 3 => (x-y-3*z,0)
  | 4 => (x-y-2*z,0)
  | _ => (x+y+3*z,0)

theorem form_cast (i : Fin 6) (x y z : ℤ) :
    ((form i x y z : ℤ) : ℚ) = Quartic (curve i) x y z := by
  fin_cases i <;> simp [form,Quartic,curve]

theorem form_mod (i : Fin 6) (x y z : ℤ) :
    ((form i x y z : ℤ) : F) = form i (x : F) (y : F) (z : F) := by
  fin_cases i <;> simp [form]

def badCoeff (i : Fin 6) : ℤ :=
  match i.val with
  | 0 => 9
  | 1 => 111
  | 2 => -234
  | 3 => 226
  | 4 => -6
  | _ => -5

def shift (i : Fin 6) (a u v w : ℤ) : ℤ :=
  match i.val with
  | 0 => 9*a^3*u + 6*a^3*v + 5*a^3*w + 36*a^2*u^2 + 18*a^2*u*v + 27*a^2*u*w + 18*a^2*v^2 + 12*a^2*v*w + 9*a^2*w^2 + 84*a*u^3 + 126*a*u^2*v + 63*a*u*w^2 + 21*a*v^3 + 42*a*v^2*w + 7*a*w^3 + 294*u^3*v + 49*u*w^3 + 49*v^3*w
  | 1 => 23*a^3*u + 69*a^3*v + 29*a^3*w + 36*a^2*u^2 + 9*a^2*u*v + 75*a^2*u*w + 120*a^2*v^2 + 96*a^2*v*w + 15*a^2*w^2 + 84*a*u^3 + 63*a*u^2*v + 105*a*u*w^2 + 70*a*v^3 + 168*a*v^2*w + 7*a*w^3 + 147*u^3*v + 49*u*w^3 + 98*v^3*w
  | 2 => -108*a^3*u + 18*a^3*v - 180*a^3*w + 243*a^2*u^2 - 306*a^2*u*v - 306*a^2*u*w + 108*a^2*v^2 - 36*a^2*v*w - 333*a^2*w^2 - 294*a*u^3 + 126*a*u^2*v + 756*a*u^2*w - 252*a*u*v^2 - 504*a*u*v*w - 378*a*u*w^2 - 28*a*v^3 + 420*a*v^2*w - 336*a*v*w^2 - 196*a*w^3 - 147*u^4 - 294*u^3*w + 294*u^2*v^2 - 294*u^2*v*w + 735*u^2*w^2 - 196*u*v^3 - 294*u*v*w^2 - 196*u*w^3 + 294*v^2*w^2 - 294*v*w^3
  | 3 => -124*a^3*u + 89*a^3*v + 168*a^3*w - 144*a^2*u^2 - 627*a^2*u*v + 48*a^2*u*w + 48*a^2*v^2 + 528*a^2*v*w + 171*a^2*w^2 + 28*a*u^3 - 693*a*u^2*v + 168*a*u^2*w - 756*a*u*v^2 - 336*a*u*v*w + 210*a*u*w^2 - 91*a*v^3 + 630*a*v^2*w + 336*a*v*w^2 + 70*a*w^3 + 98*u^4 - 49*u^3*v - 588*u^2*v^2 + 147*u^2*w^2 - 245*u*v^3 - 294*u*v^2*w + 98*u*w^3 - 98*v^4 + 294*v^3*w + 147*v^2*w^2 + 98*v*w^3
  | 4 => -12*a^3*v + 24*a^2*u^2 - 24*a^2*u*v - 36*a^2*u*w - 57*a^2*v^2 + 18*a^2*v*w - 18*a^2*w^2 + 112*a*u^3 - 168*a*u^2*w - 84*a*u*v^2 - 84*a*u*v*w - 119*a*v^3 + 84*a*v^2*w - 126*a*v*w^2 + 84*a*w^3 + 98*u^4 + 196*u^3*v - 196*u^3*w - 147*u^2*v^2 - 294*u^2*v*w + 294*u^2*w^2 - 49*u*v^3 - 294*u*v*w^2 - 98*v^4 + 98*v^3*w - 147*v^2*w^2 + 294*v*w^3
  | _ => 6*a^3*u - 10*a^3*v - 5*a^3*w + 12*a^2*u^2 + 24*a^2*u*v + 51*a^2*u*w + 12*a^2*v^2 - 117*a^2*v*w + 3*a^2*w^2 - 7*a*u^3 + 84*a*u^2*w + 42*a*u*v^2 + 126*a*u*v*w + 147*a*u*w^2 - 14*a*v^3 + 105*a*v^2*w - 462*a*v*w^2 + 84*a*w^3 + 49*u^3*v - 49*u^3*w + 147*u^2*w^2 + 147*u*v^2*w + 147*u*v*w^2 + 147*u*w^3 - 49*v^4 + 49*v^3*w + 147*v^2*w^2 - 588*v*w^3 + 147*w^4

set_option maxHeartbeats 2500000 in
theorem expand (i : Fin 6) (a u v w : ℤ) :
    form i (a*(coord i 7).1+7*u) (a*(coord i 7).2.1+7*v) (a*(coord i 7).2.2+7*w) =
      7*(badCoeff i*a^4+7*shift i a u v w) := by
  fin_cases i <;> norm_num [form,coord,shift,badCoeff,List.getD] <;> ring

private theorem lift_coord (x a b : ℤ) (h : (x : F) = (a : F) * b) :
    ∃ u : ℤ, x = a*b+7*u := by
  have hd : (7 : ℤ) ∣ x-a*b := (ZMod.intCast_zmod_eq_zero_iff_dvd (x-a*b) 7).mp
    (by rw [Int.cast_sub,Int.cast_mul,h,sub_self])
  obtain ⟨u,hu⟩ := hd
  exact ⟨u,by linarith⟩

theorem singular_excluded (i : Fin 6) (x y z : ℤ) (h : form i x y z = 0)
    (k : F) (hk : k ≠ 0) (he : reduce (x,y,z) = k • reduce (coord i 7)) : False := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let a : ℤ := k.val
  have ha : (a : F) = k := by simp [a]
  rw [← ha] at he
  change ((x : F),(y : F),(z : F)) =
    ((a : F)*(coord i 7).1, (a : F)*(coord i 7).2.1, (a : F)*(coord i 7).2.2) at he
  simp only [Prod.mk.injEq] at he
  obtain ⟨u,hu⟩ := lift_coord x a _ he.1
  obtain ⟨v,hv⟩ := lift_coord y a _ he.2.1
  obtain ⟨w,hw⟩ := lift_coord z a _ he.2.2
  rw [hu,hv,hw,expand] at h
  have hc : badCoeff i * a^4 + 7*shift i a u v w = 0 := by linarith
  have hd := congrArg (fun n : ℤ => (n : F)) hc
  change ((badCoeff i * a^4 + 7*shift i a u v w : ℤ) : F) = ((0 : ℤ) : F) at hd
  rw [Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_mul,ha,Int.cast_zero,
      show ((7 : ℤ) : F) = 0 by decide +kernel,zero_mul,add_zero] at hd
  have hb : ∀ j : Fin 6, (badCoeff j : F) ≠ 0 := by decide +kernel
  exact (mul_ne_zero (hb i) (pow_ne_zero 4 hk)) hd

set_option maxHeartbeats 5000000 in
theorem charts :
    ∀ i : Fin 6, ∀ x y z : F, (x,y,z) ≠ (0 : V) → form i x y z = 0 →
      ∃ j ∈ List.range 8, ∃ k ∈ ([1,2,3,4,5,6] : List F), (x,y,z) = k • reduce (coord i j) := by
  decide +kernel

theorem smooth_lift (i : Fin 6) (x y z : ℤ)
    (h : Quartic (curve i) x y z = 0) (hp : reduce (x,y,z) ≠ 0) :
    ∃ j < 7, ∃ k : F, k ≠ 0 ∧ reduce (x,y,z) = k • reduce (coord i j) := by
  have he : form i x y z = 0 := by
    rw [←form_cast] at h
    exact_mod_cast h
  have hf : form i (x : F) (y : F) (z : F) = 0 := by rw [←form_mod,he,Int.cast_zero]
  obtain ⟨j,hj,k,hk,hv⟩ := charts i x y z hp hf
  have hk' : k ≠ 0 := (show ∀ t ∈ ([1,2,3,4,5,6] : List F), t ≠ 0 by decide +kernel) k hk
  have hj' := List.mem_range.mp hj
  by_cases e : j = 7
  · subst j
    exact (singular_excluded i x y z he k hk' hv).elim
  exact ⟨j,by omega,k,hk',hv⟩

theorem subspace :
    ∀ i : Fin 6, ∀ j ∈ List.range 7, ∀ m n : F,
      label i j = m • label i 1 + n • label i (second i) → j < limit i := by
  decide +kernel

theorem c9 (j : ℕ) (hj : j < 7) (m n : ZMod 7)
    (he : label 4 j = m • label 4 1 + n • label 4 7) :
    (j=0 ∧ m=0 ∧ n=0) ∨ (j=1 ∧ m=1 ∧ n=0) ∨
    (j=2 ∧ m=2 ∧ n=5) ∨ (j=3 ∧ m=4 ∧ n=1) := by
  have H : ∀ r ∈ List.range 7, ∀ a b : F, label 4 r = a • label 4 1 + b • label 4 7 →
      (r=0 ∧ a=0 ∧ b=0) ∨ (r=1 ∧ a=1 ∧ b=0) ∨
      (r=2 ∧ a=2 ∧ b=5) ∨ (r=3 ∧ a=4 ∧ b=1) := by decide +kernel
  exact H _ (List.mem_range.mpr hj) _ _ he

theorem nonvanishing :
    ∀ i : Fin 6, ∀ j ∈ List.range (limit i), (i.val = 2 → j ≠ 0) →
      (i.val = 4 → j = 0) →
      let t := reduce (coord i j)
      line i t.1 t.2.1 t.2.2 ≠ 0 := by
  decide +kernel

def pair (i : Fin 6) (v : F × F) : V :=
  v.1 • label i 1 + v.2 • label i (second i)

theorem independent (i : Fin 6) : Function.Injective (pair i) := by
  have hk : ∀ r : Fin 6, ∀ a b : F, pair r (a,b) = 0 → a = 0 ∧ b = 0 := by decide +kernel
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  have hz : pair i (a-c,b-d) = 0 := by
    unfold pair at h ⊢
    simp only [sub_smul]
    rw [show a • label i 1 - c • label i 1 + (b • label i (second i) - d • label i (second i)) =
        (a • label i 1 + b • label i (second i)) -
        (c • label i 1 + d • label i (second i)) by abel]
    exact sub_eq_zero.mpr h
  have h0 := hk i _ _ hz
  exact Prod.ext (sub_eq_zero.mp h0.1) (sub_eq_zero.mp h0.2)

theorem rank_sieve (i : Fin 6) (j : ℕ) (hj : j < 7)
    {J : Type*} [AddCommGroup J] (f : J →+ V) (u v t : J)
    (hsmall : ∃ g : F × F → V, ∀ x : J, ∃ a, g a = f x)
    (hu : f u = label i 1) (hv : f v = label i (second i)) (ht : f t = label i j) :
    j < limit i := by
  obtain ⟨g,hg⟩ := hsmall
  have hcov : ∀ w : F × F, ∃ a, g a = pair i w := by
    intro w
    obtain ⟨a,ha⟩ := hg (w.1.val • u + w.2.val • v)
    refine ⟨a,ha.trans ?_⟩
    rw [map_add,map_nsmul,map_nsmul,hu,hv]
    unfold pair
    rw [← Nat.cast_smul_eq_nsmul F, ← Nat.cast_smul_eq_nsmul F,
        ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
  choose s hs using hcov
  have hi : Function.Injective s := by
    intro a b e
    apply independent i
    rw [← hs, ← hs, e]
  obtain ⟨a,ha⟩ := hg t
  obtain ⟨b,hb⟩ := Finite.surjective_of_injective hi a
  apply subspace i j (List.mem_range.mpr hj) b.1 b.2
  exact ht.symm.trans (ha.symm.trans ((congrArg g hb.symm).trans (hs b)))

end FctCubeSeven.RegularSeven

/-!
Auxiliary prime sieves for the plane models in Poonen, Schaefer
and Stoll, Table 2 and §12. The C6 argument here replaces the
secondary modulus 23 by 31. A single character modulo 32 at 31
controls the parity of the residual divisor coefficient. It suffices
to know twice this divisor, and no exact torsion order is needed.
The local tables and the abstract group deductions are separate
from their realization by reduction on Jacobians.
-/
namespace FctCubeSeven.Auxiliary

abbrev Pt := ℕ × ℕ × ℕ

def plane (p : ℕ) (g : ℤ → ℤ → ℤ → ℤ) : List Pt :=
  let s := (List.range p).flatMap fun y => (List.range p).map fun z => (1,y,z)
  let t := (List.range p).map fun z => (0,1,z)
  (s ++ t ++ [(0,0,1)]).filter fun q => g q.1 q.2.1 q.2.2 % (p : ℤ) == 0

def f2 (x y z : ℤ) : ℤ := 3*x^3*y+2*x*z^3+y^3*z

def f4 (x y z : ℤ) : ℤ := 7*x^3*z+3*x^2*y^2-3*x*y*z^2+y^3*z-z^4

def f6 (x y z : ℤ) : ℤ :=
  x^4+2*x^3*y+3*x^2*y^2+2*x*y^3+18*x*y*z^2+9*y^2*z^2-9*z^4

def c4 : List (Pt × ZMod 2 × ZMod 3) :=
  [((1,0,0),0,0),((1,0,3),0,2),((1,2,1),1,0),
   ((1,2,4),1,1),((0,1,0),0,0),((0,1,1),0,0)]

def c6a : List (Pt × ZMod 2 × ZMod 2) :=
  [((1,0,2),0,1),((1,0,9),1,0),((1,2,0),1,1),((1,3,0),1,1),
   ((1,3,2),1,1),((1,3,9),1,1),((1,5,2),1,0),((1,5,3),0,1),
   ((1,5,8),1,0),((1,5,9),0,1),((1,9,5),1,0),((1,9,6),0,1),
   ((1,10,0),0,0),((0,1,0),0,0),((0,1,1),0,0),((0,1,10),0,0)]

def c6b : List (Pt × ZMod 32) :=
  [((1,0,14),31),((1,0,17),25),((1,1,9),5),((1,1,22),1),
   ((1,5,8),3),((1,5,23),5),((1,8,14),16),((1,8,15),15),
   ((1,8,16),11),((1,8,17),6),((1,10,9),10),((1,10,15),4),
   ((1,10,16),0),((1,10,22),2),((1,15,2),10),((1,15,29),0),
   ((1,17,13),6),((1,17,18),14),((1,18,12),10),((1,18,19),18),
   ((1,22,15),29),((1,22,16),5),((1,23,10),17),((1,23,14),1),
   ((1,23,17),17),((1,23,21),13),((1,26,9),1),((1,26,22),13),
   ((1,30,0),0),((0,1,0),0),((0,1,1),16),((0,1,30),0)]

def c7 : List (Pt × RegularSeven.V) :=
  [((1,0,2),0,4,4),((1,1,5),2,0,5),((1,3,1),4,0,1),
   ((1,4,5),5,5,5),((1,6,11),3,5,2),((1,8,5),0,2,5),
   ((1,9,3),6,5,3),((1,9,4),0,5,4),((1,9,9),1,0,0),
   ((1,10,7),0,1,5),((1,11,6),0,1,0),((0,1,0),0,0,0),
   ((0,1,1),0,3,0),((0,0,1),0,4,1)]

theorem charts :
    plane 5 f2 = [(1,0,0),(1,1,3),(1,1,4),(1,3,4),(0,1,0),(0,0,1)] ∧
    c4.map Prod.fst = plane 5 f4 ∧ c6a.map Prod.fst = plane 11 f6 ∧
    c6b.map Prod.fst = plane 31 f6 ∧ c7.map Prod.fst = plane 13 (RegularSeven.form 2) := by
  decide +kernel

theorem units :
    (∀ t ∈ plane 5 f2, t.2.2 % 5 ≠ 0 ∨ (t.1+2*t.2.1) % 5 ≠ 0) ∧
    (∀ t ∈ c4, t.2 = 0 → (t.1.1+t.1.2.1) % 5 ≠ 0) ∧
    (∀ t ∈ c6a, t.2 = 0 → (t.1.1+5*t.1.2.1) % 11 ≠ 0) ∧
    (∀ t ∈ c7, t.2 = 0 → t.1.1 % 13 ≠ (2*t.1.2.1) % 13) := by
  decide +kernel

theorem conic_four (x : ℤ) :
    f4 x 1 (2*x^2) = -x^2*(2*x^3+1)*(8*x^3-5) := by
  unfold f4
  ring

theorem line_four (x y : ℤ) : f4 x y 0 = 3*x^2*y^2 := by
  unfold f4
  ring

variable {J : Type*} [AddCommGroup J]

def Gen (m : ℕ) (u v r : J) : Prop :=
  ∀ t : J, ∃ a b c : ℤ, ∃ w : J, t = a • u + b • v + c • r + (m : ℤ) • w

theorem gen_power {u v r : J} (h : Gen 2 u v r) (n : ℕ) : Gen (2^n) u v r := by
  induction n with
  | zero => intro t; exact ⟨0,0,0,t,by simp⟩
  | succ n ih =>
    intro t
    obtain ⟨a,b,c,w,e⟩ := h t
    obtain ⟨a',b',c',w',e'⟩ := ih w
    refine ⟨a+2*a',b+2*b',c+2*c',w',?_⟩
    rw [e,e']
    simp only [pow_succ',Nat.cast_mul,Nat.cast_ofNat,smul_add,add_smul,mul_smul]
    abel

theorem vanishes {m : ℕ} [NeZero m] {u v r : J} (h : Gen m u v r) (f : J →+ ZMod m)
    (hu : f u = 0) (hv : f v = 0) (hr : f r = 0) (t : J) : f t = 0 := by
  obtain ⟨a,b,c,w,e⟩ := h t
  rw [e,map_add,map_add,map_add,map_zsmul,map_zsmul,map_zsmul,map_zsmul,hu,hv,hr]
  simp [zsmul_eq_mul]

theorem c4_torsion {d k u : J} (hk : k = 2 • u) (hd : d + 5 • u = k)
    (f : J →+ ZMod 2) (hu : f u = 0) : f d = 0 := by
  rw [hk] at hd
  have he := congrArg f hd
  simpa [map_nsmul,hu] using he

theorem c4_sieve (u v d t : J) (h2 : Gen 2 u v d) (h3 : Gen 3 u v 0)
    (f : J →+ ZMod 2) (g : J →+ ZMod 3)
    (fu : f u = 0) (fv : f v = 0) (fd : f d = 0) (gu : g u = 0) (gv : g v = 0)
    (s : Pt) (hs : (s,f t,g t) ∈ c4) :
    s = (1,0,0) ∨ s = (0,1,0) ∨ s = (0,1,1) := by
  rw [vanishes h2 f fu fv fd,vanishes h3 g gu gv (map_zero g)] at hs
  have hc : ∀ w ∈ c4, w.2 = 0 →
      w.1 = (1,0,0) ∨ w.1 = (0,1,0) ∨ w.1 = (0,1,1) := by decide +kernel
  exact hc _ hs rfl

theorem parity (u v r k t : J) (h : Gen 2 u v r)
    (f : J →+ ZMod 32) (hu : f u = 0) (hv : f v = 0)
    (hk : f k = 16) (hr : 2 • r = 3 • k) (q : Pt) (hq : (q,f t) ∈ c6b) :
    ∃ a b c : ℤ, ∃ w : J, t = a • u + b • v + (2*c) • r + (32 : ℤ) • w := by
  have hr' : 2*f r = 16 := by
    have he := congrArg f hr
    rw [map_nsmul,map_nsmul,nsmul_eq_mul,nsmul_eq_mul,hk] at he
    exact he.trans (by decide +kernel)
  obtain ⟨a,b,c,w,e⟩ := gen_power h 5 t
  change t = a • u + b • v + c • r + (32 : ℤ) • w at e
  have hx : f t = (c : ZMod 32)*f r := by
    rw [e,map_add,map_add,map_add,map_zsmul,map_zsmul,map_zsmul,map_zsmul,hu,hv]
    simp only [zsmul_eq_mul,Int.cast_ofNat,show (32 : ZMod 32) = 0 by decide +kernel,
      zero_mul,mul_zero,add_zero,zero_add]
  rcases Int.even_or_odd c with ⟨n,hn⟩ | ⟨n,hn⟩
  · exact ⟨a,b,n,w,by rw [e,hn,two_mul]⟩
  · have hc : ∀ z ∈ c6b, 2*z.2 ≠ 16 := by decide +kernel
    exfalso
    apply hc _ hq
    change 2*f t = 16
    rw [hx,hn,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_one]
    have h32 : (32 : ZMod 32) = 0 := by decide +kernel
    linear_combination (2*(n : ZMod 32)+1)*hr' + (n : ZMod 32)*h32

theorem c6_sieve (u v r k t : J) (h : Gen 2 u v r)
    (f : J →+ ZMod 32) (hu : f u = 0) (hv : f v = 0)
    (hk : f k = 16) (hr : 2 • r = 3 • k) (q : Pt) (hq : (q,f t) ∈ c6b)
    (g : J →+ ZMod 2 × ZMod 2) (gu : g u = 0) (gv : g v = 0)
    (s : Pt) (hs : (s,g t) ∈ c6a) :
    s = (1,10,0) ∨ s = (0,1,0) ∨ s = (0,1,1) ∨ s = (0,1,10) := by
  obtain ⟨a,b,c,w,e⟩ := parity u v r k t h f hu hv hk hr q hq
  have hg : g t = 0 := by
    rw [e,map_add,map_add,map_add,map_zsmul,map_zsmul,map_zsmul,map_zsmul,gu,gv]
    simp only [zsmul_eq_mul,Int.cast_mul,Int.cast_ofNat,
      show (2 : ZMod 2 × ZMod 2) = 0 by decide +kernel,
      show (32 : ZMod 2 × ZMod 2) = 0 by decide +kernel,
      zero_mul,mul_zero,add_zero]
  rw [hg] at hs
  have hc : ∀ z ∈ c6a, z.2 = 0 →
      z.1 = (1,10,0) ∨ z.1 = (0,1,0) ∨ z.1 = (0,1,1) ∨ z.1 = (0,1,10) := by
    decide +kernel
  exact hc _ hs rfl

theorem c7_sieve (t w : J) (h : t = 7 • w) (f : J →+ RegularSeven.V)
    (s : Pt) (hs : (s,f t) ∈ c7) : s = (0,1,0) := by
  have hf : f t = 0 := by
    rw [h,map_nsmul,nsmul_eq_mul]
    rw [show ((7 : ℕ) : RegularSeven.V) = 0 by decide +kernel,zero_mul]
  rw [hf] at hs
  exact (show ∀ z ∈ c7, z.2 = 0 → z.1 = (0,1,0) by decide +kernel) _ hs rfl

end FctCubeSeven.Auxiliary

/-!
A reduced version of the sieve of Poonen, Schaefer and Stoll,
section 12.3.8. The canonical divisor class H replaces the residual
cubic class E in the mod-seven argument. In the mod-two argument we
keep E: its reduction at eleven is twice a class, as is visible from
the rational flex triangle. Only one mod-two character is needed.

The rank bound, saturation at two and realization of the local
characters are inputs, not consequences of the finite calculation.
-/

namespace FctCubeSeven.C9
open RegularSeven

def chart (p : ℕ) : List Pt :=
  ((List.range p).flatMap fun y =>
    ((List.range p).filter fun z =>
      form 4 (1 : ℤ) y z % p == 0).map fun z => (1,y,z)) ++
    (((List.range p).filter fun z => form 4 (0 : ℤ) 1 z % p == 0).map fun z => (0,1,z)) ++
    [(0,0,1)]

def rows13 : List (Pt × F) :=
  [((1,1,0),0), ((1,3,9),2), ((1,5,11),4), ((1,6,1),2), ((1,6,9),3),
   ((1,9,9),0), ((1,10,7),3), ((1,10,9),3), ((1,10,12),2), ((1,11,2),3),
   ((1,12,11),2), ((0,1,9),0), ((0,1,12),4), ((0,0,1),0)]

def rows11 : List (Pt × ZMod 2 × F) :=
  [((1,0,3),1,1), ((1,0,5),1,0), ((1,1,0),0,1), ((1,1,8),1,1),
   ((1,1,9),1,6), ((1,2,8),1,5), ((1,7,1),1,0), ((1,7,2),1,3),
   ((1,7,10),0,5), ((1,8,8),1,4), ((0,1,9),1,5), ((0,0,1),0,0)]

theorem charts_complete :
    rows13.map Prod.fst = chart 13 ∧ rows11.map Prod.fst = chart 11 := by
  decide +kernel

theorem omit13 : ∀ r ∈ rows13, r.2 ≠ 5 ∧ r.2 ≠ 1 := by decide +kernel

theorem select11 : ∀ r ∈ rows11, r.2.1 = 0 → r.2.2 = 1 → r.1 = (1,1,0) := by
  decide +kernel

theorem good_discs :
    line 4 0 0 1 ≠ 0 ∧ (1 - 5*1 + 4*0 : ZMod 11) ≠ 0 := by
  decide +kernel

variable {J : Type*} [AddCommGroup J]

def comb (a b : J) (w : F × F) := w.1.val • a + w.2.val • b

def RankTwo (J : Type*) [AddCommGroup J] : Prop :=
  ∃ a b : J, ∀ x : J, ∃ w : F × F, ∃ y : J, x = comb a b w + (7 : ℕ) • y

private theorem proj (g : J →+ V) (D H y : J) (w : F × F)
    (hd : g D = label 4 1) (hh : g H = label 4 7) :
    g (comb D H w + (7 : ℕ) • y) = pair 4 w := by
  unfold comb
  rw [map_add,map_add,map_nsmul,map_nsmul,map_nsmul,hd,hh,
    ← Nat.cast_smul_eq_nsmul F, ← Nat.cast_smul_eq_nsmul F,
    ← Nat.cast_smul_eq_nsmul F, ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,
    show ((7 : ℕ) : F) = 0 by decide +kernel, zero_smul, add_zero]
  rfl

theorem span7 (gen : RankTwo J) (g : J →+ V) (D H x : J)
    (hd : g D = label 4 1) (hh : g H = label 4 7) :
    ∃ w : F × F, ∃ y : J, x = comb D H w + (7 : ℕ) • y := by
  obtain ⟨a,b,h⟩ := gen
  choose s t hs using fun w => h (comb D H w)
  have hi : Function.Injective s := by
    intro u v e
    have he : comb D H u + (7 : ℕ) • t v = comb D H v + (7 : ℕ) • t u := by
      rw [hs u,hs v,e]
      abel
    apply independent 4
    rw [← proj g D H (t v) u hd hh, ← proj g D H (t u) v hd hh, he]
  obtain ⟨w,y,hy⟩ := h x
  obtain ⟨u,hu⟩ := Finite.surjective_of_injective hi w
  refine ⟨u,y-t u,?_⟩
  rw [hy,hs u,hu,smul_sub]
  abel

private theorem proj7 (χ : J →+ F) (D H y : J) (w : F × F) :
    χ (comb D H w + (7 : ℕ) • y) = w.1 * χ D + w.2 * χ H := by
  unfold comb
  rw [map_add,map_add,map_nsmul,map_nsmul,map_nsmul,
    nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,
    show ((7 : ℕ) : F) = 0 by decide +kernel, zero_mul, add_zero]

theorem parity {A : Type*} [AddCommGroup A] (ρ : J →+ A) (δ : A →+ ZMod 2)
    (D E x : J) (gen : ∀ a : J, ∃ i j : ℤ, ∃ y : J, a = i • D + j • E + (2 : ℕ) • y)
    (hd : δ (ρ D) = 0) (he : ∃ t : A, ρ E = (2 : ℕ) • t) : δ (ρ x) = 0 := by
  obtain ⟨t,ht⟩ := he
  obtain ⟨i,j,y,hy⟩ := gen x
  simp only [hy,map_add,AddMonoidHom.map_zsmul,map_nsmul,ht,hd,smul_zero,
    nsmul_eq_mul,show ((2 : ℕ) : ZMod 2) = 0 by decide +kernel,zero_mul,add_zero]

theorem sieve (gen : RankTwo J) (g : J →+ V) (χ ψ : J →+ F) (D H x : J)
    (hd : g D = label 4 1) (hh : g H = label 4 7)
    (hdχ : χ D = 0) (hhχ : χ H = 1) (hdψ : ψ D = 1) (hhψ : ψ H = 1)
    (j : ℕ) (hj : j < 7) (hx : g x = label 4 j)
    (p q : Pt) (hp : (p,χ x) ∈ rows13) (hq : (q,0,ψ x) ∈ rows11) :
    j = 0 ∨ (j = 1 ∧ q = (1,1,0)) := by
  obtain ⟨w,y,hy⟩ := span7 gen g D H x hd hh
  have hg : label 4 j = pair 4 w := hx.symm.trans ((congrArg g hy).trans (proj g D H y w hd hh))
  have hχ := (congrArg χ hy).trans (proj7 χ D H y w)
  have hψ := (congrArg ψ hy).trans (proj7 ψ D H y w)
  rw [hdχ,hhχ,mul_zero,mul_one,zero_add] at hχ
  rw [hdψ,hhψ,mul_one,mul_one] at hψ
  rcases c9 j hj w.1 w.2 hg with ⟨r,-,-⟩ | ⟨r,m,n⟩ | ⟨-,-,n⟩ | ⟨-,-,n⟩
  · exact Or.inl r
  · exact Or.inr ⟨r,select11 _ hq rfl (hψ.trans (by rw [m,n,add_zero]))⟩
  · exact ((omit13 _ hp).1 (hχ.trans n)).elim
  · exact ((omit13 _ hp).2 (hχ.trans n)).elim

end FctCubeSeven.C9

/-!
Explicit contact conic for the eleven-adic step of the C9 sieve.
The determinant identity holds in every algebra of characteristic
eleven, and the entries have no common projective base point.
In an arbitrary local ring the first entry is a square up to a unit
at every normalized point. Over the residue field of eleven elements
the first entry never vanishes and exactly detects the parity label.
-/

namespace FctCubeSeven.C9
open RegularSeven IsLocalRing

variable {R : Type*} [CommRing R]

def qa (x y z : R) := -5*x*y+3*x*z-2*y^2+3*y*z+z^2
def qb (x y z : R) := 5*x^2-3*x*y-4*x*z-y^2-2*y*z+z^2
def qc (x y z : R) := x^2-x*y-2*x*z+3*y^2+y*z+4*z^2

set_option maxHeartbeats 700000 in
theorem contact (h11 : (11:R) = 0) (x y z : R) :
    form 4 x y z = qa x y z * qb x y z + 2*qc x y z^2 := by
  change 2*x^4+4*x^3*y-4*x^3*z-3*x^2*y^2-6*x^2*y*z+6*x^2*z^2-
    x*y^3-6*x*y*z^2-2*y^4+2*y^3*z-3*y^2*z^2+6*y*z^3 = _
  unfold qa qb qc
  linear_combination (3*x^3*y-x^3*z-2*x^2*y^2-4*x^2*y*z-x^2*z^2+2*x*y^2*z+
    4*x*y*z^2+3*x*z^3-2*y^4-y^3*z-4*y^2*z^2-y*z^3-3*z^4)*h11

set_option maxHeartbeats 1400000 in
theorem no_base [IsDomain R] (h11 : (11:R) = 0) {x y z : R}
    (ha : qa x y z = 0) (hb : qb x y z = 0) (hc : qc x y z = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  unfold qa at ha
  unfold qb at hb
  unfold qc at hc
  have hx : x^4 = 0 := by
    linear_combination (2*x^2-5*x*y-4*x*z-5*y^2)*ha +
      (3*x^2-4*x*y+5*x*z)*hb + (-3*x^2+3*x*y-3*x*z+4*y^2)*hc +
      (-x^4+3*x^3*y-2*x^3*z-2*x^2*y^2+3*x^2*z^2-4*x*y^3+3*x*y^2*z+
        2*x*y*z^2+x*z^3-2*y^4+y^3*z-y^2*z^2)*h11
  have hx0 := eq_zero_of_pow_eq_zero hx
  subst x
  have hy : y^4 = 0 := by
    linear_combination (-3*y^2+5*y*z)*ha + (-5*y^2-5*y*z)*hb +
      (4*y^2)*hc + (-2*y^4-3*y^2*z^2)*h11
  have hy0 := eq_zero_of_pow_eq_zero hy
  subst y
  have hz : z^2 = 0 := by linear_combination ha
  exact ⟨rfl,rfl,eq_zero_of_pow_eq_zero hz⟩

theorem local_square [IsLocalRing R] (h11 : (11:R) = 0) {x y z : R}
    (hn : IsUnit x ∨ IsUnit y ∨ IsUnit z) (he : form 4 x y z = 0) :
    ∃ t : R, Associated (qa x y z) (t^2) := by
  have h2 : IsUnit (-2:R) := by
    refine isUnit_iff_exists_inv.mpr ⟨5,?_⟩
    linear_combination -h11
  have hm : qa x y z * qb x y z = -2 * qc x y z^2 := by
    rw [contact h11] at he
    linear_combination he
  by_cases ha : IsUnit (qa x y z)
  · exact ⟨1,by rw [one_pow]; exact associated_one_iff_isUnit.mpr ha⟩
  have hb : IsUnit (qb x y z) := by
    by_contra hb
    have ha' := not_ne_iff.mp (mt (residue_ne_zero_iff_isUnit _).mp ha)
    have hb' := not_ne_iff.mp (mt (residue_ne_zero_iff_isUnit _).mp hb)
    have hc' := congrArg (residue R) hm
    rw [map_mul,ha',zero_mul,map_mul,map_pow] at hc'
    have hc := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hc'.symm).resolve_left
      (h2.map (residue R)).ne_zero)
    simp only [qa,qb,qc,map_add,map_sub,map_mul,map_pow,map_neg,map_ofNat] at ha' hb' hc
    have h11' : (11:ResidueField R) = 0 := by
      simpa only [map_ofNat,map_zero] using congrArg (residue R) h11
    obtain ⟨hx,hy,hz⟩ := no_base h11' ha' hb' hc
    rcases hn with h | h | h
    · exact (h.map (residue R)).ne_zero hx
    · exact (h.map (residue R)).ne_zero hy
    · exact (h.map (residue R)).ne_zero hz
  refine ⟨qc x y z,(associated_mul_unit_right _ _ hb).trans ?_⟩
  rw [hm]
  exact associated_unit_mul_left _ _ h2

def parityValue (t : Pt) : ZMod 11 := qa t.1 t.2.1 t.2.2

theorem parity_values :
    ∀ r ∈ rows11, parityValue r.1 ≠ 0 ∧
      (r.2.1 = 0 ↔ ∃ a : ZMod 11, parityValue r.1 = a^2) := by
  decide +kernel

end FctCubeSeven.C9

/-!
Integral relation certificate for Poonen, Schaefer and Stoll,
section 12.3.8, at thirteen. The point order is given below, with
the hyperplane minus four base points in slot fourteen. The rows are
the base point, ten split lines and four split conics. The sieve uses
only their principal relations, separation of four pairs of effective
degree-two divisors, and a very coarse upper bound. In particular
it does not use the published invariant factors.
-/

namespace FctCubeSeven.C9
open RegularSeven

abbrev Slot := Fin 15

def pts13 : List Pt :=
  [(0,0,1),(1,1,0),(1,3,9),(1,5,11),(1,6,1),(1,6,9),(1,9,9),
   (1,10,7),(1,10,9),(1,10,12),(1,11,2),(1,12,11),(0,1,9),(0,1,12)]

theorem points13 : pts13.tail ++ [pts13.getD 0 0] = chart 13 := by decide +kernel

variable {G : Type*} [AddCommGroup G]

def relation (w : Slot → G) : Slot → G :=
  ![w 0,
    w 0+w 12+w 13+w 13-w 14,
    w 2+w 5+w 6+w 8-w 14,
    w 0+w 4+w 5+w 5-w 14,
    w 6+w 9+w 10+w 10-w 14,
    w 5+w 10+w 11+w 12-w 14,
    w 2+w 7+w 7+w 12-w 14,
    w 2+w 4+w 9+w 11-w 14,
    w 0+w 7+w 8+w 9-w 14,
    w 1+w 8+w 8+w 11-w 14,
    w 1+w 3+w 3+w 6-w 14,
    w 0+w 0+w 0+w 1+w 2+w 2+w 10+w 11-w 14-w 14,
    w 0+w 0+w 0+w 2+w 6+w 6+w 7+w 13-w 14-w 14,
    w 0+w 0+w 1+w 1+w 1+w 3+w 9+w 10-w 14-w 14,
    w 0+w 0+w 3+w 3+w 3+w 3+w 12+w 12-w 14-w 14]

def coeff13 : Slot → ℤ :=
  ![0, -133, 164, 174, 864, 1, 651, -503, 50, -1061, 638, 899, -672, 769, 866]

private def rows : Slot → Slot → ℤ :=
  ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![134, 27, 46, 16, -26, 55, -2, -16, 58, -52, 88, 13, -54, -16, -40],
    ![-163, -33, -56, -20, 32, -68, 3, 20, -72, 64, -108, -16, 66, 20, 49],
    ![-173, -35, -60, -21, 34, -72, 3, 21, -76, 68, -114, -17, 70, 21, 52],
    ![-863, -175, -298, -104, 169, -358, 15, 105, -380, 339, -571, -86, 350, 106, 259],
    ![2380, 482, 820, 288, -464, 984, -40, -288, 1044, -932, 1572, 236, -964, -292, -713],
    ![-650, -132, -224, -79, 127, -269, 11, 79, -286, 255, -430, -65, 264, 80, 195],
    ![504, 102, 173, 61, -98, 208, -8, -61, 221, -197, 333, 50, -204, -62, -151],
    ![-49, -10, -17, -6, 10, -21, 1, 6, -22, 20, -33, -5, 20, 6, 15],
    ![1062, 215, 366, 128, -207, 439, -18, -128, 466, -416, 701, 105, -430, -130, -318],
    ![-637, -129, -220, -77, 125, -264, 11, 77, -280, 250, -421, -63, 258, 78, 191],
    ![-898, -182, -310, -109, 175, -371, 15, 109, -394, 352, -593, -89, 364, 110, 269],
    ![673, 136, 232, 81, -131, 278, -11, -81, 294, -263, 443, 66, -272, -82, -201],
    ![-768, -155, -265, -93, 150, -318, 13, 93, -337, 301, -507, -76, 311, 94, 230],
    ![-862, -175, -298, -105, 169, -358, 15, 105, -380, 339, -571, -86, 350, 106, 259]]

private def vec (i j : Slot) : ℤ := if i = j then 1 else 0

private def target (w : Slot → G) (i : Slot) : G :=
  if i = 5 then (2380 : ℕ) • w 5 else w i - coeff13 i • w 5

set_option maxHeartbeats 4500000 in
private theorem check :
    ∀ i j : Slot, (∑ t : Slot, rows i t * relation vec t j) = target vec i j := by
  decide +kernel

private def evaluate (w : Slot → G) : (Slot → ℤ) →+ G where
  toFun c := ∑ i : Slot, c i • w i
  map_zero' := by simp
  map_add' a b := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]

private theorem unit_eval (w : Slot → G) (i : Slot) : evaluate w (vec i) = w i := by
  simp [evaluate,vec,ite_smul]

set_option maxHeartbeats 2200000 in
private theorem rel_eval (w : Slot → G) (t : Slot) :
    evaluate w (relation vec t) = relation w t := by
  fin_cases t <;> simp [relation,unit_eval]

private theorem result (w : Slot → G) (h : ∀ t, relation w t = 0) (i : Slot) :
    target w i = 0 := by
  have hvec : (∑ t : Slot, rows i t • relation vec t) = target vec i := by
    funext j
    rw [Finset.sum_apply]
    simpa only [Pi.smul_apply,zsmul_eq_mul,Int.cast_id] using check i j
  have he : evaluate w (target vec i) = target w i := by
    unfold target
    split <;> simp only [map_nsmul,map_sub,AddMonoidHom.map_zsmul,unit_eval]
  rw [←he,←hvec,map_sum]
  exact Finset.sum_eq_zero fun t _ => by rw [AddMonoidHom.map_zsmul,rel_eval,h,smul_zero]

theorem coordinates13 (w : Slot → G) (h : ∀ t, relation w t = 0) (i : Slot) :
    w i = coeff13 i • w 5 := by
  by_cases hi : i = 5
  · rw [hi,show coeff13 5 = 1 by decide +kernel, one_smul]
  have h0 := result w h i
  rw [target,ite_eq_right hi] at h0
  exact sub_eq_zero.mp h0

def Separate13 (w : Slot → G) : Prop :=
  w 0+w 12 ≠ w 1+w 6 ∧ w 0+w 6 ≠ w 3+w 5 ∧
  w 0+w 5 ≠ w 2+w 7 ∧ w 3+w 11 ≠ w 2+w 13

set_option maxHeartbeats 1200000 in
theorem order13 (w : Slot → G) (h : ∀ t, relation w t = 0) (hs : Separate13 w) :
    addOrderOf (w 5) = 2380 := by
  apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul
  · simpa only [target,ite_eq_left] using result w h 5
  intro p hp hd
  change p ∣ 2 * (2 * (5 * (7 * 17))) at hd
  rw [hp.dvd_mul,hp.dvd_mul,hp.dvd_mul,hp.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hp Nat.prime_two,
    Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 17)] at hd
  have h2 : (1190 : ℕ) • w 5 ≠ 0 := by
    intro he
    apply hs.1
    rw [coordinates13 w h 0,coordinates13 w h 12,coordinates13 w h 1,coordinates13 w h 6]
    change (0 : ℤ) • w 5 + (-672 : ℤ) • w 5 = (-133 : ℤ) • w 5 + (651 : ℤ) • w 5
    linear_combination (norm := abel) -he
  rcases hd with rfl | rfl | rfl | rfl | rfl
  · exact h2
  · exact h2
  · intro he
    change (476 : ℕ) • w 5 = 0 at he
    apply hs.2.1
    rw [coordinates13 w h 0,coordinates13 w h 6,coordinates13 w h 3]
    change (0 : ℤ) • w 5 + (651 : ℤ) • w 5 = (174 : ℤ) • w 5 + w 5
    linear_combination (norm := abel) he
  · intro he
    change (340 : ℕ) • w 5 = 0 at he
    apply hs.2.2.1
    rw [coordinates13 w h 0,coordinates13 w h 2,coordinates13 w h 7]
    change (0 : ℤ) • w 5 + w 5 = (164 : ℤ) • w 5 + (-503 : ℤ) • w 5
    linear_combination (norm := abel) he
  · intro he
    change (140 : ℕ) • w 5 = 0 at he
    apply hs.2.2.2
    rw [coordinates13 w h 3,coordinates13 w h 11,coordinates13 w h 2,coordinates13 w h 13]
    change (174 : ℤ) • w 5 + (899 : ℤ) • w 5 = (164 : ℤ) • w 5 + (769 : ℤ) • w 5
    linear_combination (norm := abel) he

private theorem forbidden : ∀ i : Slot, i ≠ 14 → ∀ m n : F, n=5 ∨ n=1 → ∀ k : Fin 7,
    k.val ≠ 0 → ¬ (2380:ℤ) ∣ (340 * k.val : ℤ) *
      (coeff13 i - m.val * coeff13 1 - n.val * coeff13 14) := by
  decide +kernel

theorem exclude13 [Finite G] (w : Slot → G) (h : ∀ t, relation w t = 0)
    (hs : Separate13 w) (hc : Nat.card G < 16660)
    (i : Slot) (hi : i ≠ 14) (m n : F) (y : G)
    (he : w i = m.val • w 1 + n.val • w 14 + (7 : ℕ) • y) : n ≠ 5 ∧ n ≠ 1 := by
  have ho := order13 w h hs
  have hd := addOrderOf_dvd_natCard (w 5)
  rw [ho] at hd
  obtain ⟨k,hk⟩ := hd
  have hc0 : 0 < Nat.card G := Nat.card_pos
  have hk7 : k < 7 := by omega
  have hk0 : k ≠ 0 := by omega
  have hu : (coeff13 i - m.val * coeff13 1 - n.val * coeff13 14) • w 5 = (7:ℤ) • y := by
    rw [sub_smul,sub_smul,mul_smul,mul_smul,←coordinates13 w h i,
      ←coordinates13 w h 1,←coordinates13 w h 14,he,
      natCast_zsmul,natCast_zsmul]
    abel
  have hv : (2380:ℤ) ∣ (340 * k : ℤ) *
      (coeff13 i - m.val * coeff13 1 - n.val * coeff13 14) := by
    rw [show (2380:ℤ) = (addOrderOf (w 5) : ℤ) by rw [ho]; rfl,
      addOrderOf_dvd_iff_zsmul_eq_zero,mul_smul,hu,←mul_smul]
    have ht : (340 * k : ℤ) * 7 = Nat.card G := by rw [hk, Nat.cast_mul]; push_cast; ring
    rw [ht,natCast_zsmul]
    exact card_nsmul_eq_zero'
  exact ⟨fun a => forbidden i hi m n (.inl a) ⟨k,hk7⟩ hk0 hv,
         fun a => forbidden i hi m n (.inr a) ⟨k,hk7⟩ hk0 hv⟩

end FctCubeSeven.C9

/-!
Section certificates at thirteen for C9, following
Poonen, Schaefer and Stoll, section 12.3.8. The first ten maps
are linear embeddings and the last four are Veronese embeddings
followed by invertible linear changes of coordinates. The actual
homogeneous identities retain all intersection multiplicities.
-/

namespace FctCubeSeven.C9
open RegularSeven

variable {R : Type*} [CommRing R]

def param (s t : R) : Fin 14 → R × R × R :=
  ![(0,s,t),
    (3*t,s,t),
    (-2*s,s,t),
    (-2*s + 5*t,s,t),
    (-5*s + 2*t,s,t),
    (-6*s + 5*t,s,t),
    (5*s - 3*t,s,t),
    (4*s,s,t),
    (s - t,s,t),
    (s + 2*t,s,t),
    (s*t,t^2,-s^2 - s*t + 2*t^2),
    (s*t,t^2,-s^2 - 5*s*t - t^2),
    (-s*t,-t^2,-s^2 + 2*s*t - t^2),
    (-4*s*t,-4*t^2,-s^2 + s*t + 3*t^2)]

def cuts : Fin 14 → List (Slot × ℕ × ℕ) :=
  ![[(0,0,1), (12,1,9), (13,1,12), (13,1,12)],
    [(2,3,9), (5,6,9), (6,9,9), (8,10,9)],
    [(0,0,1), (4,6,1), (5,6,9), (5,6,9)],
    [(6,9,9), (9,10,12), (10,11,2), (10,11,2)],
    [(5,6,9), (10,11,2), (11,12,11), (12,1,9)],
    [(2,3,9), (7,10,7), (7,10,7), (12,1,9)],
    [(2,3,9), (4,6,1), (9,10,12), (11,12,11)],
    [(0,0,1), (7,10,7), (8,10,9), (9,10,12)],
    [(1,1,0), (8,10,9), (8,10,9), (11,12,11)],
    [(1,1,0), (3,5,11), (3,5,11), (6,9,9)],
    [(0,1,0), (0,1,0), (0,1,0), (1,1,1), (2,1,3), (2,1,3), (10,1,11), (11,1,12)],
    [(0,1,0), (0,1,0), (0,1,0), (2,1,3), (6,1,9), (6,1,9), (7,1,10), (13,0,1)],
    [(0,1,0), (0,1,0), (1,1,1), (1,1,1), (1,1,1), (3,1,5), (9,1,10), (10,1,11)],
    [(0,1,0), (0,1,0), (3,1,5), (3,1,5), (3,1,5), (3,1,5), (12,0,1), (12,0,1)]]

def amp : Fin 14 → ℕ := ![7, 7, 9, 9, 2, 3, 6, 6, 3, 6, 12, 7, 3, 3]

def splitForm (i : Fin 14) (s t : R) :=
  (amp i:R)*((cuts i).map fun a => (a.2.2:R)*s - (a.2.1:R)*t).prod

set_option maxHeartbeats 10000000 in
theorem sections (h13 : (13:R) = 0) (i : Fin 14) (s t : R) :
    form 4 (param s t i).1 (param s t i).2.1 (param s t i).2.2 = splitForm i s t := by
  fin_cases i <;> norm_num [param,form,splitForm,amp,cuts]
  · linear_combination (-698*s^4 + 194*s^3*t - 18*s^2*t^2 + s*t^3)*h13
  · linear_combination (-3533*s^4 + 10991*s^3*t - 12171*s^2*t^2 + 5586*s*t^3 - 864*t^4)*h13
  · linear_combination (-57*s^4 + 412*s^3*t - 471*s^2*t^2 + 150*s*t^3)*h13
  · linear_combination (-300*s^4 + 3837*s^3*t - 15294*s^2*t^2 + 19236*s*t^3 - 7470*t^4)*h13
  · linear_combination (-222*s^4 + 1944*s^3*t - 3021*s^2*t^2 + 1398*s*t^3 - 120*t^4)*h13
  · linear_combination (-791*s^4 + 2589*s^3*t - 2499*s^2*t^2 + 602*s*t^3)*h13
  · linear_combination (-420*s^4 + 4185*s^3*t - 7938*s^2*t^2 + 5118*s*t^3 - 972*t^4)*h13
  · linear_combination (-294*s^4 + 1150*s^3*t - 1287*s^2*t^2 + 462*s*t^3)*h13
  · linear_combination (204*s^3*t - 678*s^2*t^2 + 750*s*t^3 - 276*t^4)*h13
  · linear_combination (504*s^3*t - 957*s^2*t^2 + 564*s*t^3 - 102*t^4)*h13
  · linear_combination (1096*s^5*t^3 - 2019*s^4*t^4 + 1184*s^3*t^5 - 284*s^2*t^6 + 21*s*t^7 + 2*t^8)*h13
  · linear_combination (1306*s^5*t^3 - 884*s^4*t^4 + 107*s^3*t^5 - 63*s^2*t^6 - 10*s*t^7 - t^8)*h13
  · linear_combination (-126*s^6*t^2 + 425*s^5*t^3 - 524*s^4*t^4 + 282*s^3*t^5 - 61*s^2*t^6 + 4*s*t^7)*h13
  · linear_combination (-135*s^6*t^2 + 68*s^5*t^3 - 42*s^4*t^4 + 292*s^3*t^5 + 113*s^2*t^6 - 168*s*t^7 - 152*t^8)*h13

abbrev K13 := ZMod 13

def cast13 (q : Pt) : K13 × K13 × K13 := (q.1,q.2.1,q.2.2)

theorem section_points :
    ∀ i : Fin 14, (amp i:K13) ≠ 0 ∧ ∀ a ∈ cuts i, a.1 ≠ 14 ∧
      let u := param (a.2.1 : K13) (a.2.2 : K13) i
      let v := cast13 (pts13.getD a.1.val 0)
      u ≠ 0 ∧ v ≠ 0 ∧
      u.1*v.2.1 = u.2.1*v.1 ∧ u.1*v.2.2 = u.2.2*v.1 ∧
      u.2.1*v.2.2 = u.2.2*v.2.1 := by
  decide +kernel

variable {G : Type*} [AddCommGroup G]

def Principal13 (w : Slot → G) : Prop :=
  w 0 = 0 ∧ ∀ i : Fin 14,
    ((cuts i).map fun a => w a.1).sum = if i.val < 10 then w 14 else w 14 + w 14

set_option maxHeartbeats 2500000 in
theorem relations_of_sections (w : Slot → G) (h : Principal13 w) :
    ∀ i, relation w i = 0 := by
  intro i
  refine Fin.cases h.1 (fun j => ?_) i
  have e := h.2 j
  fin_cases j <;> norm_num [cuts,relation,Fin.succ] at e ⊢ <;>
    linear_combination (norm := abel) e

end FctCubeSeven.C9

/-!
Integral presentation at eleven for the C9 sieve in Poonen, Schaefer
and Stoll, section 12.3.8. Only split lines are used. The witnesses
below are differences of noncollinear triples of points. Their
separation on a smooth plane quartic is a geometric input. In
particular, a relation on three collinear points is not used as a
separating test. The cardinality hypothesis is only an upper bound.
-/

namespace FctCubeSeven.C9.Eleven
open RegularSeven

abbrev I := Fin 13
abbrev B := ZMod 10 × ZMod 140
abbrev Triple := I × I × I

def pts : List Pt :=
  [(0,0,1),(1,1,0),(1,0,3),(1,0,5),(1,1,8),(1,1,9),(1,2,8),
   (1,7,1),(1,7,2),(1,7,10),(1,8,8),(0,1,9)]

theorem check_pts :
    (pts.drop 2).take 2 ++ [pts.getD 1 0] ++ pts.drop 4 ++ [pts.getD 0 0] = chart 11 := by
  decide +kernel

variable {G : Type*} [AddCommGroup G]

def rel (w : I → G) : I → G :=
  ![w 0,
    w 4+w 6+w 6+w 10-w 12,
    w 4+w 4+w 4+w 11-w 12,
    w 2+w 2+w 5+w 7-w 12,
    w 0+w 7+w 8+w 9-w 12,
    w 3+w 3+w 8+w 11-w 12,
    w 7+w 11+w 11+w 11-w 12,
    w 3+w 6+w 9+w 9-w 12,
    w 0+w 1+w 4+w 5-w 12,
    w 1+w 9+w 10+w 11-w 12,
    w 1+w 1+w 2+w 6-w 12,
    w 0+w 0+w 2+w 3-w 12,
    w 4+w 7+w 7+w 7-w 12]

def coords : I → B :=
  ![(0, 0), (2, 64), (1, 92), (9, 112), (0, 1), (8, 139), (5, 124), (0, 21), (2, 59), (8, 124), (0, 95), (0, 61), (0, 64)]

private def rows : I → I → ℤ :=
  ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![119, -6, 45, 17, -18, 18, -23, 6, -17, 6, 6, -42, 8],
    ![-910, 45, -346, -133, 137, -137, 176, -46, 133, -45, -44, 320, -60],
    ![708, -35, 269, 103, -107, 107, -137, 36, -103, 35, 34, -249, 47],
    ![140, -7, 53, 21, -21, 21, -27, 7, -21, 7, 7, -49, 9],
    ![590, -29, 224, 86, -89, 89, -114, 30, -85, 29, 28, -208, 39],
    ![332, -16, 126, 48, -50, 50, -64, 17, -48, 16, 16, -117, 22],
    ![-20, 1, -8, -3, 3, -3, 4, -1, 3, -1, -1, 7, -1],
    ![124, -6, 47, 18, -18, 19, -24, 6, -18, 6, 6, -44, 8],
    ![605, -30, 230, 88, -91, 91, -117, 31, -88, 30, 29, -213, 40],
    ![-94, 5, -36, -14, 14, -14, 18, -5, 14, -4, -5, 33, -6],
    ![-60, 3, -23, -9, 9, -9, 12, -3, 9, -3, -3, 21, -4],
    ![-60, 3, -24, -9, 9, -9, 12, -3, 9, -3, -3, 21, -4]]

private def vec (i j : I) : ℤ := if i = j then 1 else 0

def u (w : I → G) := w 2 - (92 : ℕ) • w 4

private def target (w : I → G) (i : I) : G :=
  if i = 2 then (10 : ℕ) • u w else if i = 4 then (140 : ℕ) • w 4
  else w i - (coords i).1.val • u w - (coords i).2.val • w 4

set_option maxHeartbeats 4500000 in
private theorem check :
    ∀ i j : I, (∑ t : I, rows i t * rel vec t j) = target vec i j := by
  decide +kernel

private def evaluate (w : I → G) : (I → ℤ) →+ G where
  toFun c := ∑ i : I, c i • w i
  map_zero' := by simp
  map_add' a b := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]

private theorem unit_eval (w : I → G) (i : I) : evaluate w (vec i) = w i := by
  simp [evaluate,vec,ite_smul]

set_option maxHeartbeats 1800000 in
private theorem rel_eval (w : I → G) (t : I) : evaluate w (rel vec t) = rel w t := by
  fin_cases t <;> simp [rel,unit_eval]

private theorem result (w : I → G) (h : ∀ t, rel w t = 0) (i : I) :
    target w i = 0 := by
  have hvec : (∑ t : I, rows i t • rel vec t) = target vec i := by
    funext j
    rw [Finset.sum_apply]
    simpa only [Pi.smul_apply,zsmul_eq_mul,Int.cast_id] using check i j
  have he : evaluate w (target vec i) = target w i := by
    unfold target u
    split_ifs <;> simp only [map_nsmul,map_sub,unit_eval]
  rw [←he,←hvec,map_sum]
  exact Finset.sum_eq_zero fun t _ => by rw [AddMonoidHom.map_zsmul,rel_eval,h,smul_zero]

private def cyclic {n : ℕ} [NeZero n] (x : G) (hx : n • x = 0) : ZMod n →+ G where
  toFun v := v.val • x
  map_zero' := by simp
  map_add' a b := by
    rw [ZMod.val_add,←add_smul]
    have he := congrArg (fun m : ℕ => m • x) (Nat.mod_add_div (a.val+b.val) n)
    rw [add_smul, mul_comm n, mul_smul, hx, smul_zero, add_zero] at he
    exact he

def lift (w : I → G) (h : ∀ t, rel w t = 0) : B →+ G :=
  let f := cyclic (n:=10) (u w) (result w h 2)
  let g := cyclic (n:=140) (w 4) (result w h 4)
  { toFun := fun v => f v.1 + g v.2
    map_zero' := by simp
    map_add' := by
      intro a b
      rw [Prod.fst_add,Prod.snd_add,map_add,map_add]
      abel }

theorem lift_coords (w : I → G) (h : ∀ t, rel w t = 0) (i : I) :
    lift w h (coords i) = w i := by
  change (coords i).1.val • u w + (coords i).2.val • w 4 = w i
  by_cases hi : i = 2
  · subst i
    change (1 : ℕ) • u w + (92 : ℕ) • w 4 = w 2
    rw [one_smul,u,sub_add_cancel]
  by_cases hj : i = 4
  · subst i
    change (0 : ℕ) • u w + (1 : ℕ) • w 4 = w 4
    rw [zero_smul,one_smul,zero_add]
  have h0 := result w h i
  rw [target,ite_eq_right hi,ite_eq_right hj,sub_eq_zero] at h0
  rw [←h0]
  abel

def tri {A : Type*} [AddCommGroup A] (w : I → A) (t : Triple) :=
  w t.1 + w t.2.1 + w t.2.2

def area (a b c : Pt) : ℤ :=
  a.1*(b.2.1*c.2.2-b.2.2*c.2.1) -
  a.2.1*(b.1*c.2.2-b.2.2*c.1) + a.2.2*(b.1*c.2.1-b.2.1*c.1)

def good (t : Triple) : Bool :=
  t.1 < t.2.1 && t.2.1 < t.2.2 && t.2.2 < 12 &&
    area (pts.getD t.1.val 0) (pts.getD t.2.1.val 0) (pts.getD t.2.2.val 0) % 11 != 0

def tests : List (B × Triple × Triple) :=
  [((5,0),(0,1,9),(2,3,6)), ((0,70),(0,1,7),(4,8,10)),
   ((5,70),(0,2,8),(5,7,11)), ((0,28),(0,2,8),(0,5,6)),
   ((2,0),(0,1,6),(2,3,6)), ((2,28),(0,1,8),(3,5,6)),
   ((2,56),(0,1,11),(1,7,9)), ((2,84),(0,1,3),(2,4,5)),
   ((2,112),(0,1,11),(5,8,10)), ((0,20),(0,2,7),(0,2,4))]

def Separate (w : I → G) : Prop :=
  ∀ a b : Triple, good a → good b → a ≠ b → tri w a ≠ tri w b

theorem test_cert : ∀ r ∈ tests, good r.2.1 ∧ good r.2.2 ∧ r.2.1 ≠ r.2.2 ∧
    r.1 = tri coords r.2.1 - tri coords r.2.2 := by decide +kernel

set_option maxHeartbeats 4500000 in
private theorem hit :
    ∀ a : ZMod 10, ∀ b : ZMod 140, ∀ p ∈ ([2,5,7] : List ℕ),
      p • (a,b) = (0 : B) → (a,b) ≠ (0 : B) →
      ∃ k ∈ ([1,2,3,4,5,6] : List ℕ), k • (a,b) ∈ tests.map Prod.fst := by
  decide +kernel

theorem injective (w : I → G) (h : ∀ t, rel w t = 0) (hs : Separate w) :
    Function.Injective (lift w h) := by
  have test : ∀ (p : ℕ), p ∈ [2,5,7] → ∀ v : B, lift w h v = 0 → p • v = 0 → v = 0 := by
    rintro p hp ⟨a,b⟩ he hz
    by_contra hn
    obtain ⟨k,_,hk⟩ := hit a b p hp hz hn
    obtain ⟨r,hr,hrk⟩ := List.mem_map.mp hk
    obtain ⟨ha,hb,hn',hc⟩ := test_cert _ hr
    have hf : lift w h r.1 = 0 := by rw [hrk,map_nsmul,he,smul_zero]
    rw [hc,map_sub,sub_eq_zero] at hf
    apply hs _ _ ha hb hn'
    simpa only [tri,map_add,lift_coords] using hf
  intro x y he
  let v := x-y
  have hv : lift w h v = 0 := by rw [show v = x-y from rfl,map_sub,he,sub_self]
  have h140 : (140 : ℕ) • v = 0 := by
    change ((140 : ℕ) • v.1,(140 : ℕ) • v.2) = (0,0)
    rw [(show ∀ t : ZMod 10, (140 : ℕ) • t = 0 by decide +kernel) v.1,
      (show ∀ t : ZMod 140, (140 : ℕ) • t = 0 by decide +kernel) v.2]
  have h70 : (70 : ℕ) • v = 0 :=
    test 2 (by decide) _ (by rw [map_nsmul,hv,smul_zero]) (by rw [smul_smul]; exact h140)
  have h35 : (35 : ℕ) • v = 0 :=
    test 2 (by decide) _ (by rw [map_nsmul,hv,smul_zero]) (by rw [smul_smul]; exact h70)
  have h7 : (7 : ℕ) • v = 0 :=
    test 5 (by decide) _ (by rw [map_nsmul,hv,smul_zero]) (by rw [smul_smul]; exact h35)
  exact sub_eq_zero.mp (test 7 (by decide) v hv h7)

theorem bijective [Finite G] (w : I → G) (h : ∀ t, rel w t = 0) (hs : Separate w)
    (hc : Nat.card G < 2800) : Function.Bijective (lift w h) := by
  let := Fintype.ofFinite G
  have hi := injective w h hs
  have hd := AddSubgroup.card_dvd_of_injective _ hi
  have hb : Nat.card B = 1400 := by rw [Nat.card_prod,Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card,ZMod.card,ZMod.card]
  rw [hb] at hd
  obtain ⟨k,hk⟩ := hd
  have hp : 0 < Nat.card G := Nat.card_pos
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  rw [←Nat.card_eq_fintype_card,←Nat.card_eq_fintype_card,hb]
  exact ⟨hi,by omega⟩

private theorem unique : ∀ i : I, i ≠ 12 →
    (∃ a : ZMod 10, (coords i).1 = (2:ℕ) • a) →
    (∃ b : ZMod 140, (coords i).2 = (2:ℕ) • b) →
    (∃ c : ZMod 140, (coords i).2 = (coords 1).2 + (7:ℕ) • c) → i = 1 := by
  decide +kernel

theorem select [Finite G] (w : I → G) (h : ∀ t, rel w t = 0) (hs : Separate w)
    (hc : Nat.card G < 2800) (i : I) (hi : i ≠ 12) (x y : G)
    (hx : w i = (2:ℕ) • x) (hy : w i = w 1 + (7:ℕ) • y) : i = 1 := by
  obtain ⟨inj,sur⟩ := bijective w h hs hc
  obtain ⟨a,ha⟩ := sur x
  obtain ⟨b,hb⟩ := sur y
  have hl : coords i = (2:ℕ) • a := inj (by rw [lift_coords,map_nsmul,ha,hx])
  have hr : coords i = coords 1 + (7:ℕ) • b :=
    inj (by rw [lift_coords,map_add,lift_coords,map_nsmul,hb,hy])
  exact unique i hi ⟨a.1,congrArg Prod.fst hl⟩ ⟨a.2,congrArg Prod.snd hl⟩
    ⟨b.2,congrArg Prod.snd hr⟩

end FctCubeSeven.C9.Eleven

/-!
Small presentations of the six reductions at seven in §12 of
Poonen, Schaefer and Stoll. For each special fibre only three split
line divisors and a fourth split plane section are needed. The last
section is cubic on C1, C3, C9, C10 and quadratic on C7, C8.
The relations are input on a group of exponent seven. The point
labels and their injectivity then follow by finite calculations.
-/

namespace FctCubeSeven.RegularSeven

variable {G : Type*} [AddCommGroup G]

def Relations (i : Fin 6) (x : ℕ → G) : Prop :=
  x 0 = 0 ∧ match i.val with
  | 0 => x 1 + 3 • x 2 = x 7 ∧ x 3 + x 4 + x 5 + x 6 = x 7 ∧ x 2 = x 7 ∧ 4 • x 3 + x 4 + 2 • x 5 = 3 • x 7
  | 1 => x 1 + 3 • x 2 = x 7 ∧ x 3 + x 4 + x 5 + x 6 = x 7 ∧ x 2 = x 7 ∧ x 4 + 4 • x 5 + 2 • x 6 = 3 • x 7
  | 2 => x 1 + x 2 = x 7 ∧ x 1 + 2 • x 5 + x 6 = x 7 ∧ x 1 + 2 • x 3 + x 4 = x 7 ∧ 2 • x 3 + x 5 + 3 • x 6 = 2 • x 7
  | 3 => x 4 + x 5 = x 7 ∧ 2 • x 1 + x 4 + x 6 = x 7 ∧ 2 • x 2 + x 3 + x 4 = x 7 ∧ 2 • x 1 + x 2 + 3 • x 3 = 2 • x 7
  | 4 => x 4 + x 5 + x 6 = x 7 ∧ 3 • x 1 + x 3 = x 7 ∧ x 1 + 3 • x 2 = x 7 ∧ x 2 + 4 • x 4 + x 6 = 3 • x 7
  | _ => 3 • x 3 + x 5 = x 7 ∧ 3 • x 5 + x 6 = x 7 ∧ x 1 + x 2 + x 4 = x 7 ∧ 4 • x 1 + x 2 + x 3 = 3 • x 7

private theorem smul_plus (hk : ∀ t : G, 7 • t = 0) (a b : F) (x : G) :
    (a+b).val • x = a.val • x + b.val • x := by
  rw [ZMod.val_add, ← add_smul]
  have h := congrArg (fun n : ℕ => n • x) (Nat.mod_add_div (a.val+b.val) 7)
  simpa only [add_smul,mul_smul,hk,add_zero] using h

def basisMap (hk : ∀ t : G, 7 • t = 0) (x : ℕ → G) (i : Fin 6) : V →+ G where
  toFun v := v.1.val • x (if i.val = 5 then 4 else 5) + v.2.1.val • x 6 + v.2.2.val • x 7
  map_zero' := by simp
  map_add' v w := by
    simp only [Prod.fst_add,Prod.snd_add,smul_plus hk]
    abel

set_option maxHeartbeats 2500000 in
theorem presentation (hk : ∀ t : G, 7 • t = 0) {x : ℕ → G} {i : Fin 6}
    (hr : Relations i x) (j : ℕ) (hj : j ≤ 7) : x j = basisMap hk x i (label i j) := by
  obtain ⟨h0,h⟩ := hr
  fin_cases i
  · change x 1 + 3 • x 2 = x 7 ∧ x 3 + x 4 + x 5 + x 6 = x 7 ∧ x 2 = x 7 ∧ 4 • x 3 + x 4 + 2 • x 5 = 3 • x 7 at h
    obtain ⟨h1,h2,h3,h4⟩ := h
    interval_cases j
    · change x 0 = 0 • x 5 + 0 • x 6 + 0 • x 7
      simp [h0]
    · change x 1 = 0 • x 5 + 0 • x 6 + 5 • x 7
      simp
      linear_combination (norm := abel) h1 - h3 - h3 - h3 - hk (x 7)
    · change x 2 = 0 • x 5 + 0 • x 6 + 1 • x 7
      simp
      linear_combination (norm := abel) h3
    · change x 3 = 2 • x 5 + 5 • x 6 + 3 • x 7
      linear_combination (norm := abel) h2 + h2 - h4 - h4 + hk (x 3) - hk (x 6) - hk (x 7)
    · change x 4 = 4 • x 5 + 1 • x 6 + 5 • x 7
      linear_combination (norm := abel) - h2 + h4 + h4 - hk (x 3) - hk (x 5)
    · change x 5 = 1 • x 5 + 0 • x 6 + 0 • x 7
      simp
    · change x 6 = 0 • x 5 + 1 • x 6 + 0 • x 7
      simp
    · change x 7 = 0 • x 5 + 0 • x 6 + 1 • x 7
      simp
  · change x 1 + 3 • x 2 = x 7 ∧ x 3 + x 4 + x 5 + x 6 = x 7 ∧ x 2 = x 7 ∧ x 4 + 4 • x 5 + 2 • x 6 = 3 • x 7 at h
    obtain ⟨h1,h2,h3,h4⟩ := h
    interval_cases j
    · change x 0 = 0 • x 5 + 0 • x 6 + 0 • x 7
      simp [h0]
    · change x 1 = 0 • x 5 + 0 • x 6 + 5 • x 7
      simp
      linear_combination (norm := abel) h1 - h3 - h3 - h3 - hk (x 7)
    · change x 2 = 0 • x 5 + 0 • x 6 + 1 • x 7
      simp
      linear_combination (norm := abel) h3
    · change x 3 = 3 • x 5 + 1 • x 6 + 5 • x 7
      linear_combination (norm := abel) h2 - h4 - hk (x 7)
    · change x 4 = 3 • x 5 + 5 • x 6 + 3 • x 7
      linear_combination (norm := abel) h4 - hk (x 5) - hk (x 6)
    · change x 5 = 1 • x 5 + 0 • x 6 + 0 • x 7
      simp
    · change x 6 = 0 • x 5 + 1 • x 6 + 0 • x 7
      simp
    · change x 7 = 0 • x 5 + 0 • x 6 + 1 • x 7
      simp
  · change x 1 + x 2 = x 7 ∧ x 1 + 2 • x 5 + x 6 = x 7 ∧ x 1 + 2 • x 3 + x 4 = x 7 ∧ 2 • x 3 + x 5 + 3 • x 6 = 2 • x 7 at h
    obtain ⟨h1,h2,h3,h4⟩ := h
    interval_cases j
    · change x 0 = 0 • x 5 + 0 • x 6 + 0 • x 7
      simp [h0]
    · change x 1 = 5 • x 5 + 6 • x 6 + 1 • x 7
      linear_combination (norm := abel) h2 - hk (x 5) - hk (x 6)
    · change x 2 = 2 • x 5 + 1 • x 6 + 0 • x 7
      simp
      linear_combination (norm := abel) h1 - h2
    · change x 3 = 3 • x 5 + 2 • x 6 + 1 • x 7
      linear_combination (norm := abel) - h4 - h4 - h4 + hk (x 3) + hk (x 6) - hk (x 7)
    · change x 4 = 3 • x 5 + 4 • x 6 + 5 • x 7
      linear_combination (norm := abel) - h2 + h3 - h4 - hk (x 7)
    · change x 5 = 1 • x 5 + 0 • x 6 + 0 • x 7
      simp
    · change x 6 = 0 • x 5 + 1 • x 6 + 0 • x 7
      simp
    · change x 7 = 0 • x 5 + 0 • x 6 + 1 • x 7
      simp
  · change x 4 + x 5 = x 7 ∧ 2 • x 1 + x 4 + x 6 = x 7 ∧ 2 • x 2 + x 3 + x 4 = x 7 ∧ 2 • x 1 + x 2 + 3 • x 3 = 2 • x 7 at h
    obtain ⟨h1,h2,h3,h4⟩ := h
    interval_cases j
    · change x 0 = 0 • x 5 + 0 • x 6 + 0 • x 7
      simp [h0]
    · change x 1 = 4 • x 5 + 3 • x 6 + 0 • x 7
      simp
      linear_combination (norm := abel) h1 + h1 + h1 - h2 - h2 - h2 + hk (x 1) - hk (x 5)
    · change x 2 = 5 • x 5 + 4 • x 6 + 1 • x 7
      linear_combination (norm := abel) h1 + h1 + h2 + h2 + h2 + h3 + h3 - h4 - h4 - h4 + hk (x 3) - hk (x 4) - hk (x 5) - hk (x 6)
    · change x 3 = 5 • x 5 + 6 • x 6 + 5 • x 7
      linear_combination (norm := abel) h1 + h1 + h2 - h3 - h3 - h3 - h4 + hk (x 2) + hk (x 3) - hk (x 5) - hk (x 6) - hk (x 7)
    · change x 4 = 6 • x 5 + 0 • x 6 + 1 • x 7
      simp
      linear_combination (norm := abel) h1 - hk (x 5)
    · change x 5 = 1 • x 5 + 0 • x 6 + 0 • x 7
      simp
    · change x 6 = 0 • x 5 + 1 • x 6 + 0 • x 7
      simp
    · change x 7 = 0 • x 5 + 0 • x 6 + 1 • x 7
      simp
  · change x 4 + x 5 + x 6 = x 7 ∧ 3 • x 1 + x 3 = x 7 ∧ x 1 + 3 • x 2 = x 7 ∧ x 2 + 4 • x 4 + x 6 = 3 • x 7 at h
    obtain ⟨h1,h2,h3,h4⟩ := h
    interval_cases j
    · change x 0 = 0 • x 5 + 0 • x 6 + 0 • x 7
      simp [h0]
    · change x 1 = 2 • x 5 + 5 • x 6 + 4 • x 7
      linear_combination (norm := abel) - h1 - h1 + h3 - h4 - h4 - h4 + hk (x 4) + hk (x 4) - hk (x 7) - hk (x 7)
    · change x 2 = 4 • x 5 + 3 • x 6 + 6 • x 7
      linear_combination (norm := abel) h1 + h1 + h1 + h4 - hk (x 4) - hk (x 5) - hk (x 6)
    · change x 3 = 1 • x 5 + 6 • x 6 + 3 • x 7
      linear_combination (norm := abel) - h1 + h2 - h3 - h3 - h3 + h4 + h4 + hk (x 2) - hk (x 4) - hk (x 6)
    · change x 4 = 6 • x 5 + 6 • x 6 + 1 • x 7
      linear_combination (norm := abel) h1 - hk (x 5) - hk (x 6)
    · change x 5 = 1 • x 5 + 0 • x 6 + 0 • x 7
      simp
    · change x 6 = 0 • x 5 + 1 • x 6 + 0 • x 7
      simp
    · change x 7 = 0 • x 5 + 0 • x 6 + 1 • x 7
      simp
  · change 3 • x 3 + x 5 = x 7 ∧ 3 • x 5 + x 6 = x 7 ∧ x 1 + x 2 + x 4 = x 7 ∧ 4 • x 1 + x 2 + x 3 = 3 • x 7 at h
    obtain ⟨h1,h2,h3,h4⟩ := h
    interval_cases j
    · change x 0 = 0 • x 4 + 0 • x 6 + 0 • x 7
      simp [h0]
    · change x 1 = 5 • x 4 + 1 • x 6 + 5 • x 7
      linear_combination (norm := abel) h1 + h1 + h1 - h2 + h3 + h3 - h4 - h4 + hk (x 1) - hk (x 3) - hk (x 4) - hk (x 7)
    · change x 2 = 1 • x 4 + 6 • x 6 + 3 • x 7
      linear_combination (norm := abel) - h1 - h1 - h1 + h2 - h3 + h4 + h4 - hk (x 1) + hk (x 3) - hk (x 6)
    · change x 3 = 0 • x 4 + 4 • x 6 + 1 • x 7
      simp
      linear_combination (norm := abel) - h1 - h1 + h2 + h2 + h2 + hk (x 3) - hk (x 5) - hk (x 6)
    · change x 4 = 1 • x 4 + 0 • x 6 + 0 • x 7
      simp
    · change x 5 = 0 • x 4 + 2 • x 6 + 5 • x 7
      simp
      linear_combination (norm := abel) - h2 - h2 + hk (x 5) - hk (x 7)
    · change x 6 = 0 • x 4 + 1 • x 6 + 0 • x 7
      simp
    · change x 7 = 0 • x 4 + 0 • x 6 + 1 • x 7
      simp

def direction (j : ℕ) : V :=
  if j < 49 then (1,↑(j / 7),↑(j % 7)) else
    if j < 56 then (0,1,↑(j-49)) else (0,0,1)

def witnessCode (i : Fin 6) : List ℕ :=
  match i.val with
  | 0 =>
    [2646,2655,2647,3005,2654,2662,2648,2524,3210,2818,3975,2475,2867,2426,
     3406,3985,3971,3969,3063,3970,2720,2580,3266,2623,3309,5276,2923,4778,
     3756,2932,4093,2589,3275,5381,5038,2694,2896,2567,2553,3239,2560,3246,
     2652,3338,2659,3345,3009,2995,2666,2695,2704,2696,3054,2703,2711,2697,
     2410]
  | 1 =>
    [2646,2655,2647,3005,2654,2662,2648,2524,3210,2818,2931,2475,2588,2426,
     3406,5765,3709,5422,3063,3764,2720,6768,3693,3679,6782,3686,4045,4778,
     2874,2433,2531,3217,2825,4021,2482,2694,2727,2474,2637,2425,2523,3070,
     2652,3338,2659,3345,2719,2995,2666,2695,2704,2696,3054,2703,2711,2697,
     2410]
  | 2 =>
    [2540,2568,2897,4815,2727,2509,2655,2504,2426,2867,3007,4045,3391,2413,
     3386,2588,3970,2483,4021,2617,2707,3006,3764,2813,3071,3309,2425,2866,
     2476,2466,2795,3709,4990,2637,3683,2694,2510,2833,3679,6130,4107,5039,
     2652,3392,2939,3267,2433,2874,3212,2539,2567,2896,2468,2624,5457,2704,
     2842]
  | 3 =>
    [2646,2467,8436,2624,5243,6446,2405,4369,2500,2427,2600,3695,2932,2699,
     2617,3382,2721,2566,3677,2466,4757,2599,2980,3982,3742,5249,2549,2420,
     2841,2609,3970,3359,5734,3725,2714,2694,4079,2524,3335,2474,7228,4772,
     2652,2883,3406,3707,3062,3007,2435,2654,2511,3284,2623,2568,6494,2728,
     2882]
  | 4 =>
    [2646,3041,2581,3724,2704,3013,2435,4410,2811,3757,3989,4364,6787,2405,
     3323,3977,4857,2671,4821,2988,2699,5806,2874,2616,3296,3309,2946,4757,
     2931,3307,4086,2596,2491,2940,2614,2694,2477,2511,2554,2455,3191,3582,
     2652,2453,3393,2548,2410,3185,2466,2695,5247,2662,4374,2649,3062,2434,
     3064]
  | _ =>
    [2597,3338,2706,3381,2525,3666,2410,2657,2623,2526,3667,3282,3210,2704,
     2539,3674,2502,2825,2655,4018,2624,2811,3218,3384,2559,2637,2540,2600,
     2557,3626,2638,2547,2809,2504,3219,2645,2523,2602,2505,4021,3386,3189,
     2603,3274,2412,2499,5708,2621,3988,2695,2427,3577,2589,2599,2652,3267,
     3366]

def eligible (i : Fin 6) (j : ℕ) : Prop :=
  let z := (witnessCode i).getD j 0
  let a := z / 343 % 7
  let b := z / 49 % 7
  let c := z / 7 % 7
  let d := z % 7
  a ≤ b ∧ b < 7 ∧ c ≤ d ∧ d < 7 ∧ (a,b) ≠ (c,d) ∧
  (z / 2401) • direction j =
    label i a + label i b - (label i c + label i d)

set_option maxHeartbeats 5000000 in
theorem checked : ∀ i : Fin 6, ∀ j ∈ List.range 57, eligible i j := by
  unfold eligible
  decide +kernel

set_option maxHeartbeats 5000000 in
theorem exhaustive :
    ∀ a b c : F, (a,b,c) ≠ (0 : V) → ∃ m ∈ ([1,2,3,4,5,6] : List ℕ),
      ∃ j ∈ List.range 57, m • (a,b,c) = direction j := by
  decide +kernel

def DistinctPairs (x : ℕ → G) : Prop :=
  ∀ a b c d : ℕ, a ≤ b → b < 7 → c ≤ d → d < 7 → (a,b) ≠ (c,d) →
    x a + x b ≠ x c + x d

theorem basis_injective (hk : ∀ t : G, 7 • t = 0) {x : ℕ → G} {i : Fin 6}
    (hr : Relations i x) (hd : DistinctPairs x) :
    Function.Injective (basisMap hk x i) := by
  let f := basisMap hk x i
  have hn : ∀ j ∈ List.range 57, f (direction j) ≠ 0 := by
    intro j hj he
    let z := (witnessCode i).getD j 0
    let a := z / 343 % 7
    let b := z / 49 % 7
    let c := z / 7 % 7
    let d := z % 7
    obtain ⟨ha,hb,hc,hd',hne,hw⟩ := checked i j hj
    change (z / 2401) • direction j = label i a + label i b - (label i c + label i d) at hw
    have hw' := congrArg f hw
    rw [map_nsmul,map_sub,map_add,map_add,he,smul_zero] at hw'
    apply hd a b c d ha hb hc hd' hne
    have e (n : ℕ) (h : n ≤ 7) : x n = f (label i n) := presentation hk hr n h
    rw [e a (le_trans ha (Nat.le_of_lt hb)), e b (Nat.le_of_lt hb),
        e c (le_trans hc (Nat.le_of_lt hd')), e d (Nat.le_of_lt hd')]
    exact sub_eq_zero.mp hw'.symm
  have hz : ∀ w : V, f w = 0 → w = 0 := by
    rintro ⟨a,b,c⟩ he
    by_contra h
    obtain ⟨m,_,j,hj,hv⟩ := exhaustive a b c h
    apply hn j hj
    rw [← hv,map_nsmul,he,smul_zero]
  intro a b e
  apply sub_eq_zero.mp
  exact hz (a-b) ((map_sub f a b).trans (sub_eq_zero.mpr e))

theorem sieve_of_sections (hk : ∀ t : G, 7 • t = 0) {x : ℕ → G} {i : Fin 6}
    (hr : Relations i x) (hd : DistinctPairs x) (j : ℕ) (hj : j < 7)
    {J : Type*} [AddCommGroup J] (f : J →+ G) (u v t : J)
    (hsmall : ∃ g : F × F → G, ∀ z : J, ∃ a, g a = f z)
    (hu : f u = x 1) (hv : f v = x (second i)) (ht : f t = x j) :
    j < limit i := by
  let L := basisMap hk x i
  obtain ⟨g,hg⟩ := hsmall
  have hsec : second i ≤ 7 := (show ∀ r : Fin 6, second r ≤ 7 by decide +kernel) i
  have hcov : ∀ w : F × F, ∃ a, g a = L (pair i w) := by
    intro w
    obtain ⟨a,ha⟩ := hg (w.1.val • u + w.2.val • v)
    refine ⟨a,ha.trans ?_⟩
    have e (n : ℕ) (h : n ≤ 7) : x n = L (label i n) := presentation hk hr n h
    rw [map_add,map_nsmul,map_nsmul,hu,hv,e 1 (by decide),e (second i) hsec,
        ← map_nsmul,← map_nsmul,← map_add]
    unfold pair
    rw [← Nat.cast_smul_eq_nsmul F, ← Nat.cast_smul_eq_nsmul F,
        ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
  choose s hs using hcov
  have hi : Function.Injective s := by
    intro a b e
    apply independent i
    apply basis_injective hk hr hd
    exact (hs a).symm.trans ((congrArg g e).trans (hs b))
  obtain ⟨a,ha⟩ := hg t
  obtain ⟨b,hb⟩ := Finite.surjective_of_injective hi a
  apply subspace i j (List.mem_range.mpr hj) b.1 b.2
  apply basis_injective hk hr hd
  exact (presentation hk hr _ (Nat.le_of_lt hj)).symm.trans
    (ht.symm.trans (ha.symm.trans ((congrArg g hb.symm).trans (hs b))))

end FctCubeSeven.RegularSeven

/-!
Section certificates at eleven for C9, following
Poonen, Schaefer and Stoll, section 12.3.8. The twelve sections
are split lines, three of which make up the flex triangle. The actual
homogeneous identities retain all intersection multiplicities.
-/

namespace FctCubeSeven.C9.Eleven
open RegularSeven

variable {R : Type*} [CommRing R]

def param (s t : R) : Fin 12 → R × R × R :=
  ![(-4*t,s,t),
    (-2*s - t,s,t),
    (-2*s + 4*t,s,t),
    (-3*s,s,t),
    (-4*s - 2*t,s,t),
    (-5*s + 3*t,s,t),
    (3*s - 2*t,s,t),
    (s,s,t),
    (s - 5*t,s,t),
    (s + 4*t,s,t),
    (s,0,t),
    (s,-4*t,t)]

def cuts : Fin 12 → List (I × ℕ × ℕ) :=
  ![[(4,1,8), (6,2,8), (6,2,8), (10,8,8)],
    [(4,1,8), (4,1,8), (4,1,8), (11,1,9)],
    [(2,0,3), (2,0,3), (5,1,9), (7,7,1)],
    [(0,0,1), (7,7,1), (8,7,2), (9,7,10)],
    [(3,0,5), (3,0,5), (8,7,2), (11,1,9)],
    [(7,7,1), (11,1,9), (11,1,9), (11,1,9)],
    [(3,0,5), (6,2,8), (9,7,10), (9,7,10)],
    [(0,0,1), (1,1,0), (4,1,8), (5,1,9)],
    [(1,1,0), (9,7,10), (10,8,8), (11,1,9)],
    [(1,1,0), (1,1,0), (2,0,3), (6,2,8)],
    [(0,0,1), (0,0,1), (2,1,3), (3,1,5)],
    [(4,1,8), (7,1,1), (7,1,1), (7,1,1)]]

def amp : Fin 12 → ℕ := ![5, 1, 8, 8, 10, 6, 1, 5, 8, 3, 6, 3]

def splitForm (i : Fin 12) (s t : R) :=
  (amp i:R)*((cuts i).map fun a => (a.2.2:R)*s - (a.2.1:R)*t).prod

set_option maxHeartbeats 10000000 in
theorem sections (h11 : (11:R) = 0) (i : Fin 12) (s t : R) :
    form 4 (param s t i).1 (param s t i).2.1 (param s t i).2.2 = splitForm i s t := by
  fin_cases i <;> norm_num [param,form,splitForm,amp,cuts]
  · linear_combination (-1862*s^4 + 3026*s^3*t - 1401*s^2*t^2 + 218*s*t^3 + 64*t^4)*h11
  · linear_combination (-420*s^4 + 205*s^3*t - 30*s^2*t^2 + 9*s*t^3 + t^4)*h11
  · linear_combination (-60*s^4 + 418*s^3*t - 21*s^2*t^2 - 54*s*t^3 + 32*t^4)*h11
  · linear_combination (-12*s^4 + 168*s^3*t - 457*s^2*t^2 + 250*s*t^3)*h11
  · linear_combination (-390*s^4 + 1546*s^3*t - 71*s^2*t^2 + 46*s*t^3 + 8*t^4)*h11
  · linear_combination (-336*s^4 + 2765*s^3*t - 798*s^2*t^2 + 42*s*t^3 + 6*t^4)*h11
  · linear_combination (-342*s^4 + 530*s^3*t - 225*s^2*t^2 + 4*s*t^3 + 8*t^4)*h11
  · linear_combination (32*s^3*t - 8*s^2*t^2 + s*t^3)*h11
  · linear_combination (517*s^3*t - 890*s^2*t^2 + 286*s*t^3 + 132*t^4)*h11
  · linear_combination (4*s^3*t + 15*s^2*t^2 + 48*s*t^3 + 32*t^4)*h11
  · linear_combination (-8*s^4 + 4*s^3*t)*h11
  · linear_combination (-2*s^4 + 5*s^3*t - 9*s^2*t^2 + 11*s*t^3 - 65*t^4)*h11

abbrev K11 := ZMod 11

def cast11 (q : Pt) : K11 × K11 × K11 := (q.1,q.2.1,q.2.2)

theorem section_points :
    ∀ i : Fin 12, (amp i:K11) ≠ 0 ∧ ∀ a ∈ cuts i, a.1 ≠ 12 ∧
      let u := param (a.2.1 : K11) (a.2.2 : K11) i
      let v := cast11 (pts.getD a.1.val 0)
      u ≠ 0 ∧ v ≠ 0 ∧
      u.1*v.2.1 = u.2.1*v.1 ∧ u.1*v.2.2 = u.2.2*v.1 ∧
      u.2.1*v.2.2 = u.2.2*v.2.1 := by
  decide +kernel

variable {G : Type*} [AddCommGroup G]

def Principal11 (w : I → G) : Prop :=
  w 0 = 0 ∧ ∀ i : Fin 12,
    ((cuts i).map fun a => w a.1).sum = w 12

set_option maxHeartbeats 2500000 in
theorem relations_of_sections (w : I → G) (h : Principal11 w) :
    ∀ i, rel w i = 0 := by
  intro i
  refine Fin.cases h.1 (fun j => ?_) i
  have e := h.2 j
  fin_cases j <;> norm_num [cuts,rel,Fin.succ] at e ⊢ <;>
    linear_combination (norm := abel) e

end FctCubeSeven.C9.Eleven

namespace FctCubeSeven.C9
open RegularSeven

variable {J G A B : Type*} [AddCommGroup J] [AddCommGroup G] [AddCommGroup A] [AddCommGroup B]

private theorem paired (r : J →+ G) (z : ℕ → G) (e : ∀ a : G, 7 • a = 0)
    (hz : Relations 4 z) (D H : J) (hd : r D = z 1) (hh : r H = z 7)
    (w : F × F) : r (comb D H w) = basisMap e z 4 (pair 4 w) := by
  unfold comb
  rw [map_add,map_nsmul,map_nsmul,hd,hh,
    presentation e hz 1 (by decide),presentation e hz 7 (by decide),
    ←map_nsmul,←map_nsmul,←map_add,
    ←Nat.cast_smul_eq_nsmul F,←Nat.cast_smul_eq_nsmul F,
    ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
  rfl

private theorem span_sections (gen : RankTwo J) (r : J →+ G) (z : ℕ → G)
    (e : ∀ a : G, 7 • a = 0) (hz : Relations 4 z) (hs : DistinctPairs z)
    (D H x : J) (hd : r D = z 1) (hh : r H = z 7) :
    ∃ w : F × F, ∃ y : J, x = comb D H w + (7 : ℕ) • y := by
  obtain ⟨a,b,h⟩ := gen
  choose s t ht using fun w => h (comb D H w)
  have hi : Function.Injective s := by
    intro u v huv
    apply independent 4
    apply basis_injective e hz hs
    rw [← paired r z e hz D H hd hh, ← paired r z e hz D H hd hh, ht u,ht v,huv,
      map_add,map_add,map_nsmul,map_nsmul,e,e]
  obtain ⟨w,y,hy⟩ := h x
  obtain ⟨u,hu⟩ := Finite.surjective_of_injective hi w
  refine ⟨u,y-t u,?_⟩
  rw [hy,ht u,hu,smul_sub]
  abel

private theorem even11 (r : J →+ A) (u : Eleven.I → A) (hu : Eleven.Principal11 u)
    (D E x : J) (hd : r D = u 1)
    (he : r E = (2:ℕ) • (u 4 + u 7 + u 11))
    (gen : ∀ a : J, ∃ i j : ℤ, ∃ y : J, a = i • D + j • E + (2 : ℕ) • y) :
    ∃ a : A, r x = (2 : ℕ) • a := by
  let f := Eleven.lift u (Eleven.relations_of_sections u hu)
  have h1 : u 1 = (2:ℕ) • f (1,32) := by
    rw [←map_nsmul,show (2:ℕ) • ((1,32) : Eleven.B) = Eleven.coords 1 by decide +kernel]
    exact (Eleven.lift_coords _ _ _).symm
  obtain ⟨i,j,y,hy⟩ := gen x
  refine ⟨i • f (1,32) + j • (u 4 + u 7 + u 11) + r y,?_⟩
  rw [hy,map_add,map_add,AddMonoidHom.map_zsmul,AddMonoidHom.map_zsmul,map_nsmul,
    hd,h1,he,smul_comm i (2:ℕ),smul_comm j (2:ℕ)]
  simp only [smul_add]

/-- Simultaneous sieve from principal section relations, separation
of low-degree divisors, and rank and saturation bounds. No local
character table or exact order formula is required. -/
theorem joint [Finite A] [Finite B] (D H E x : J) (gen : RankTwo J)
    (gen₂ : ∀ a : J, ∃ i j : ℤ, ∃ y : J, a = i • D + j • E + (2:ℕ) • y)
    (r : J →+ G) (z : ℕ → G) (e : ∀ a : G, 7 • a = 0)
    (hz : Relations 4 z) (hs : DistinctPairs z) (hd : r D = z 1) (hh : r H = z 7)
    (j : ℕ) (hj : j < 7) (hx : r x = z j)
    (r₁₁ : J →+ A) (u : Eleven.I → A) (hu : Eleven.Principal11 u)
    (hsu : Eleven.Separate u) (ha : Nat.card A < 2800)
    (hdu : r₁₁ D = u 1) (heu : r₁₁ E = (2:ℕ) • (u 4 + u 7 + u 11))
    (i : Eleven.I) (hi : i ≠ 12) (hxu : r₁₁ x = u i)
    (r₁₃ : J →+ B) (v : Slot → B) (hv : Principal13 v) (hsv : Separate13 v)
    (hb : Nat.card B < 16660) (hdv : r₁₃ D = v 1) (hhv : r₁₃ H = v 14)
    (k : Slot) (hk : k ≠ 14) (hxv : r₁₃ x = v k) :
    j = 0 ∨ (j = 1 ∧ i = 1) := by
  obtain ⟨w,y,hy⟩ := span_sections gen r z e hz hs D H x hd hh
  have h7 : label 4 j = pair 4 w := by
    apply basis_injective e hz hs
    rw [←presentation e hz j (Nat.le_of_lt hj),←hx,hy,map_add,map_nsmul,e,add_zero]
    exact paired r z e hz D H hd hh w
  have h13 : v k = w.1.val • v 1 + w.2.val • v 14 + (7:ℕ) • r₁₃ y := by
    rw [←hxv,hy,comb,map_add,map_add,map_nsmul,map_nsmul,map_nsmul,hdv,hhv]
  have hc := exclude13 v (relations_of_sections v hv) hsv hb k hk w.1 w.2 (r₁₃ y) h13
  rcases c9 j hj w.1 w.2 h7 with ⟨h,-,-⟩ | ⟨h,m,n⟩ | ⟨-,-,n⟩ | ⟨-,-,n⟩
  · exact Or.inl h
  · obtain ⟨a,he⟩ := even11 r₁₁ u hu D E x hdu heu gen₂
    refine Or.inr ⟨h,Eleven.select u (Eleven.relations_of_sections u hu) hsu ha i hi a
      (r₁₁ y) (hxu.symm.trans he) ?_⟩
    let : Fact (1 < (7:ℕ)) := ⟨by decide⟩
    rw [←hxu,hy,comb,m,n,ZMod.val_zero,ZMod.val_one,zero_smul,one_smul,add_zero,
      map_add,map_nsmul,hdu]
  · exact (hc.1 n).elim
  · exact (hc.2 n).elim

end FctCubeSeven.C9
