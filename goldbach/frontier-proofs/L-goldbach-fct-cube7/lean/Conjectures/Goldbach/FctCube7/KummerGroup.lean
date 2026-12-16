import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Group.Even
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Ring

/-!
A direct two-isogeny descent on a curve with a rational point
of order two. The formulas are the classical descent by pairs
of isogenous curves, as in Silverman, Arithmetic of Elliptic
Curves, chapter X. We construct the inverse image under doubling
on the actual affine group, keeping the cross term in the model.
-/
namespace FctCubeSeven.Kummer
open WeierstrassCurve WeierstrassCurve.Affine

variable {K : Type} [Field K] [CharZero K]

def curve (w A B : K) : Affine K :=
  ⟨2*w,A-w^2,0,B,0⟩

def Dual (A B : K) : Prop :=
  ∀ u v : K, u ≠ 0 → v^2 = u * (u^2-2*A*u+(A^2-4*B)) →
    IsSquare u ∨ IsSquare (u*(A^2-4*B))

omit [CharZero K] in
theorem equation {w A B x y : K} :
    (curve w A B).Equation x y ↔ (y+w*x)^2 = x*(x^2+A*x+B) := by
  rw [equation_iff]
  dsimp only [curve]
  constructor <;> intro h <;> linear_combination h

private theorem dual_preimage (A B r Y : K) (hD : A^2-4*B ≠ 0) (hd : Dual A B)
    (hr : r ≠ 0) (he : Y^2 = r^2*((r^2)^2+A*r^2+B)) :
    ∃ d : K, d ≠ 0 ∧ (d^2-A)^2-4*B=4*r^2*d^2 := by
  let u := 2*r^2+A+2*Y/r
  let v := 2*r^2+A-2*Y/r
  have hp : u*v = A^2-4*B := by
    dsimp only [u,v]
    field_simp
    linear_combination -4*he
  have hs : u+v = 4*r^2+2*A := by dsimp [u,v]; ring
  have hu : u ≠ 0 := left_ne_zero_of_mul (hp.symm ▸ hD : u*v ≠ 0)
  have hv : v ≠ 0 := right_ne_zero_of_mul (hp.symm ▸ hD : u*v ≠ 0)
  have hi : (2*r*u)^2 = u*(u^2-2*A*u+(A^2-4*B)) := by
    rw [← hp]
    linear_combination -u^2*hs
  have hx : IsSquare u ∨ IsSquare v := by
    rcases hd u (2*r*u) hu hi with hb|hb
    · exact Or.inl hb
    right
    obtain ⟨t,ht⟩ := (isSquare_iff_exists_sq _).mp hb
    refine (isSquare_iff_exists_sq _).mpr ⟨t/u,?_⟩
    rw [div_pow,←ht,←hp]
    field_simp
  rcases hx with hx|hx
  · obtain ⟨d,heq⟩ := (isSquare_iff_exists_sq _).mp hx
    refine ⟨d,fun hz => hu (by rw [heq,hz]; ring),?_⟩
    rw [←heq]
    linear_combination u*hs - hp
  · obtain ⟨d,heq⟩ := (isSquare_iff_exists_sq _).mp hx
    refine ⟨d,fun hz => hv (by rw [heq,hz]; ring),?_⟩
    rw [←heq]
    linear_combination v*hs - hp

variable [DecidableEq K] {w A B x y : K}

private theorem halving_step (r d : K) (hB : B ≠ 0) (hd : d ≠ 0)
    (h : (d^2-A)^2-4*B=4*r^2*d^2)
    (hp : (curve w A B).Nonsingular (r^2) y) :
    ∃ R : (curve w A B).Point, Point.some _ _ hp = (2:ℕ) • R := by
  let t := (d^2-A+2*r*d)/2
  have ht : t^2+A*t+B = d^2*t := by
    dsimp only [t]
    linear_combination -h/4
  have ht' : t^2-B = 2*r*d*t := by
    dsimp only [t]
    linear_combination h/4
  have ht0 : t ≠ 0 := by
    intro hz
    rw [hz] at ht
    apply hB
    linear_combination ht
  let s := (d-w)*t
  have hc : s ≠ (curve w A B).negY t s := by
    intro he
    have h0 := mul_ne_zero hd ht0
    apply h0
    dsimp [curve,negY,s] at he
    linear_combination he/2
  have hq : (curve w A B).Nonsingular t s := by
    rw [nonsingular_iff,equation]
    refine ⟨?_,Or.inr hc⟩
    rw [ht]
    unfold s
    ring
  have hx : (curve w A B).addX t t ((curve w A B).slope t t s s) = r^2 := by
    rw [addX_self_of_Y_ne hq.1 hc]
    dsimp only [curve,b₂,b₄,b₆,b₈]
    have den : 4*t^3+((2*w)^2+4*(A-w^2))*t^2+2*(2*B+2*w*0)*t+(0^2+4*0) =
        4*d^2*t^2 := by linear_combination 4*t*ht
    rw [den,div_eq_iff (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hd)) (pow_ne_zero 2 ht0))]
    linear_combination (t^2-B+2*r*d*t)*ht'
  have he : Point.some _ _ hq + Point.some _ _ hq = Point.some _ _ hp ∨
      Point.some _ _ hq + Point.some _ _ hq = -Point.some _ _ hp := by
    rw [Point.add_self_of_Y_ne hc]
    exact Point.X_eq_iff.mp hx
  rcases he with he|he
  · exact ⟨Point.some _ _ hq,by rw [two_smul,he]⟩
  · exact ⟨-Point.some _ _ hq,by rw [smul_neg,two_smul,he,neg_neg]⟩

theorem half (hB : B ≠ 0) (hD : A^2-4*B ≠ 0) (hd : Dual A B)
    (hp : (curve w A B).Nonsingular x y) (hx : x ≠ 0) (hs : IsSquare x) :
    ∃ R : (curve w A B).Point, Point.some _ _ hp = (2:ℕ) • R := by
  obtain ⟨r,rfl⟩ := (isSquare_iff_exists_sq _).mp hs
  obtain ⟨d,hd,he⟩ := dual_preimage A B r _ hD hd
    (by intro h;apply hx;rw [h];ring) (equation.mp hp.1)
  exact halving_step r d hB hd he hp



omit [CharZero K] in
private theorem intersect {u v : K} (p : (curve w A B).Nonsingular x y)
    (q : (curve w A B).Nonsingular u v) (hne : x ≠ u) (hx : x ≠ 0) (hu : u ≠ 0)
    (hb : ¬ IsSquare B) (hs : IsSquare (x*u)) :
    let a := (curve w A B).addX x u ((curve w A B).slope x u y v)
    a ≠ 0 ∧ IsSquare a := by
  let a := (curve w A B).addX x u ((curve w A B).slope x u y v)
  have eq1 := equation.mp p.1
  have eq2 := equation.mp q.1
  have he : x*u*a = ((u*y-x*v)/(x-u))^2 := by
    unfold a
    rw [addX_of_X_ne hne,← mul_div_assoc,div_pow]
    dsimp only [curve]
    congr 1
    linear_combination (x-u)*u*eq1 - (x-u)*x*eq2
  constructor
  · intro h0
    change a=0 at h0
    rw [h0,mul_zero] at he
    have ht : u*y-x*v = 0 :=
      (div_eq_zero_iff.mp (eq_zero_of_pow_eq_zero he.symm)).resolve_right (sub_ne_zero.mpr hne)
    have hz : x*u*(x-u)*(x*u-B) = 0 := by
      linear_combination -u^2*eq1 + x^2*eq2 + (u*(y+w*x)+x*(v+w*u))*ht
    have hc := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left
      (mul_ne_zero (mul_ne_zero hx hu) (sub_ne_zero.mpr hne)))
    exact hb (hc ▸ hs)
  · have hh : IsSquare (x*u*a) := (isSquare_iff_exists_sq _).mpr ⟨_,he⟩
    simpa only [mul_div_cancel_left₀ _ (mul_ne_zero hx hu)] using hh.div hs

theorem chord {u v : K} (hB : B ≠ 0) (hD : A^2-4*B ≠ 0) (hd : Dual A B)
    (hb : ¬ IsSquare B) (p : (curve w A B).Nonsingular x y)
    (q : (curve w A B).Nonsingular u v) (hx : x ≠ 0) (hu : u ≠ 0)
    (hs : IsSquare (x*u)) :
    ∃ R : (curve w A B).Point, Point.some _ _ p = Point.some _ _ q + (2:ℕ) • R := by
  by_cases he : x=u
  · rcases (Point.X_eq_iff (h₁:=p) (h₂:=q)).mp he with h|h
    · exact ⟨0,by simpa using h⟩
    · refine ⟨-Point.some _ _ q,?_⟩
      rw [h,two_smul]
      abel
  obtain ⟨hz,hsq⟩ := intersect p q he hx hu hb hs
  obtain ⟨R,hR⟩ := half hB hD hd (nonsingular_add p q (fun hh => he hh.1)) hz hsq
  refine ⟨R-Point.some _ _ q,?_⟩
  have ha := Point.add_of_X_ne (h₁:=p) (h₂:=q) he
  rw [smul_sub,← hR,← ha,two_smul]
  abel

omit [CharZero K] [DecidableEq K] in
theorem at_zero (w A B : K) (hB : B ≠ 0) :
    (curve w A B).Nonsingular 0 0 := by
  rw [nonsingular_iff,equation]
  simp [curve,Ne.symm hB]

def torsion (w A B : K) (hB : B ≠ 0) : (curve w A B).Point :=
  Point.some _ _ (at_zero w A B hB)

omit [CharZero K] in
theorem torsion_two (w A B : K) (hB : B ≠ 0) :
    (2:ℕ) • torsion w A B hB = 0 := by
  have h : -(torsion w A B hB) = torsion w A B hB := by
    unfold torsion
    rw [Point.neg_some]
    simp [curve,negY]
  rw [two_smul]
  exact (congrArg (fun x => x + torsion w A B hB) h).symm.trans (neg_add_cancel _)

omit [CharZero K] in
theorem translate (hB : B ≠ 0) (p : (curve w A B).Nonsingular x y) (hx : x ≠ 0) :
    ∃ v : K, ∃ q : (curve w A B).Nonsingular (B/x) v,
      Point.some _ _ p + torsion w A B hB = Point.some _ _ q := by
  have he := equation.mp p.1
  have hh : (curve w A B).addX x 0 ((curve w A B).slope x 0 y 0) = B/x := by
    rw [addX_of_X_ne hx]
    dsimp only [curve]
    simp only [sub_zero,add_zero]
    field_simp
    linear_combination he
  unfold torsion
  rw [Point.add_of_X_ne hx]
  rw [←hh]
  exact ⟨_,_,rfl⟩

theorem shifted_half (hB : B ≠ 0) (hD : A^2-4*B ≠ 0) (hd : Dual A B)
    (p : (curve w A B).Nonsingular x y) (hx : x ≠ 0)
    (hs : IsSquare (x*B)) :
    ∃ R : (curve w A B).Point, Point.some _ _ p = torsion w A B hB + (2:ℕ) • R := by
  obtain ⟨v,q,hq⟩ := translate hB p hx
  have ht : IsSquare (B/x) := by
    have h := hs.div (show IsSquare (x*x) from ⟨x,rfl⟩)
    rwa [mul_div_mul_left _ _ hx] at h
  obtain ⟨R,hR⟩ := half hB hD hd q (div_ne_zero hB hx) ht
  refine ⟨R,?_⟩
  rw [← hR,← hq]
  have h2 := torsion_two w A B hB
  rw [two_smul] at h2
  rw [add_left_comm,h2,add_zero]

theorem with_translated_mark {u v : K} (hB : B ≠ 0) (hD : A^2-4*B ≠ 0) (hd : Dual A B)
    (hb : ¬ IsSquare B) (p : (curve w A B).Nonsingular x y)
    (q : (curve w A B).Nonsingular u v) (hx : x ≠ 0) (hu : u ≠ 0)
    (hs : IsSquare (x*(B*u))) :
    ∃ R : (curve w A B).Point, Point.some _ _ p =
      Point.some _ _ q + torsion w A B hB + (2:ℕ) • R := by
  obtain ⟨z,t,ht⟩ := translate hB q hu
  have hi : IsSquare (x*(B/u)) := by
    have h := hs.div (show IsSquare (u*u) from ⟨u,rfl⟩)
    rwa [mul_div_assoc,mul_div_mul_right _ _ hu] at h
  rw [ht]
  exact chord hB hD hd hb p t hx (div_ne_zero hB hu) hi

end FctCubeSeven.Kummer



/-!
Elementary two-adic descent after two-isogeny reduction.
The eight additional digits permit a bounded local error. This
argument makes no finite generation or height hypothesis.
Source: direct group computation for the cubic C4 quotient
of Poonen, Schaefer and Stoll, Table 2.
-/
namespace FctCubeSeven.Binary
variable {G : Type} [AddCommGroup G]

def Digits (P : G) : Prop :=
  ∀ Q : G, ∃ T : G, (2:ℕ) • T = 0 ∧ ∃ i : ℕ, i < 2 ∧
    ∃ R : G, Q = T + i • P + (2:ℕ) • R

def Deep (n : ℕ) (Q : G) : Prop := ∃ R, Q = (2^n : ℕ) • (R:G)

def Separated (G : Type) [AddCommGroup G] : Prop :=
  ∀ Q : G, (∀ n, Deep n Q) → Q = 0

theorem digits {P : G} (hd : Digits P) (Q : G) (n : ℕ) :
    ∃ T : G, (2:ℕ) • T = 0 ∧ ∃ i : ℕ, i < 2^n ∧
      ∃ R : G, Q = T + i • P + (2^n:ℕ) • R := by
  induction n generalizing Q with
  | zero => exact ⟨0,smul_zero _,0,by decide,Q,by simp⟩
  | succ n ih =>
    obtain ⟨T,ht,i,hi,S,he⟩ := hd Q
    obtain ⟨U,hu,j,hj,R,hs⟩ := ih S
    refine ⟨T,ht,i+2*j,by rw [pow_succ]; omega,R,?_⟩
    rw [he,hs,smul_add,smul_add,hu,zero_add,add_smul,pow_succ',mul_smul,mul_smul]
    abel

private theorem lift {P : G} (hd : Digits P) (Q : G) (n d : ℕ) (hn : 1 ≤ n) :
    ∃ i : ℕ, i < 2^d ∧ ∃ R : G,
      (2^n : ℕ) • Q = (2^n : ℕ) • (i • P + (2^d:ℕ) • R) := by
  obtain ⟨T,ht,i,hi,R,hr⟩ := digits hd Q d
  have h : (2^n:ℕ) • T = 0 := by
    cases n with
    | zero => omega
    | succ k => rw [pow_succ,mul_smul,ht,smul_zero]
  exact ⟨i,hi,R,by rw [hr,smul_add,smul_add,h,zero_add,smul_add]⟩

def Avoid (P C Q : G) (k : ℕ) : Prop :=
  ∀ n : ℕ, k ≤ n → ∀ i : ℕ, i < 256 → Odd i →
    ∀ S : G, Q ≠ C + (2^n:ℕ) • (i • P + (256:ℕ) • S)

theorem isolate {P C Q : G} (hd : Digits P) (hs : Separated G)
    {k : ℕ} (hk : 1 ≤ k) (hq : Deep k (Q-C)) (he : Avoid P C Q k) : Q = C := by
  have h (j : ℕ) : Deep (j+k) (Q-C) := by
    induction j with
    | zero => simpa using hq
    | succ j ih =>
      obtain ⟨R,hr⟩ := ih
      obtain ⟨i,hi,S,hl⟩ := lift hd R (j+k) 8 (by omega)
      have h1 : Q-C = (2^(j+k):ℕ) • (i • P + (256:ℕ) • S) := hr.trans hl
      rcases Nat.even_or_odd i with ⟨l,hl⟩|ho
      · refine ⟨l • P + (128:ℕ) • S,?_⟩
        rw [h1,hl,show j+1+k=j+k+1 by omega,pow_succ,mul_smul]
        rw [smul_add (2:ℕ),← mul_smul,← mul_smul,← two_mul,show 2*(128:ℕ) = 256 by decide]
      · exact (he _ (by omega) i hi ho S ((sub_eq_iff_eq_add'.mp h1))).elim
  apply sub_eq_zero.mp
  apply hs
  intro j
  obtain ⟨R,hr⟩ := h j
  exact ⟨(2^k:ℕ) • R,by rw [hr,pow_add,mul_smul]⟩

def AvoidThree (P Q : G) : Prop :=
  ∀ i : ℕ, i < 256 → ∀ R : G, Q ≠ (3:ℕ) • P + (8:ℕ) • (i • P + (256:ℕ) • R)

private theorem non_three {P Q : G} (hd : Digits P) (h : AvoidThree P Q) (S : G)
    (he : Q=(3:ℕ) • P + (8:ℕ) • S) : False := by
  obtain ⟨i,hi,R,hr⟩ := lift hd S 3 8 (by decide)
  exact h i hi R (he.trans (congrArg ((3:ℕ) • P + ·) hr))

theorem isolate_pair {P Q : G} (hd : Digits P) (hs : Separated G) (hn : Q ≠ 0)
    (h0 : Deep 1 Q ∨ Deep 1 (Q-P))
    (he : Avoid P 0 Q 1) (hp : Avoid P P Q 3) (hm : Avoid P P (-Q) 3)
    (ht : AvoidThree P Q) (hn' : AvoidThree P (-Q)) : Q = P ∨ Q = -P := by
  rcases h0 with h0|⟨S,hS⟩
  · exact (hn (isolate hd hs (by decide) (by simpa using h0) he)).elim
  obtain ⟨i,hi,R,hr⟩ := lift hd S 1 2 (by decide)
  have hx : Q = P + (2:ℕ) • (i • P + (4:ℕ) • R) :=
    sub_eq_iff_eq_add'.mp (hS.trans hr)
  rw [smul_add,←mul_smul,←mul_smul] at hx
  have eq : Q = (1+2*i) • P + (8:ℕ) • R := by
    rw [add_smul,one_smul,add_assoc]
    exact hx
  have hi' : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases hi' with rfl|rfl|rfl|rfl
  · left
    apply isolate hd hs (by decide) _ hp
    exact ⟨R,by rw [eq];change (1:ℕ) • P + (8:ℕ) • R - P = (8:ℕ) • R; rw [one_smul];abel⟩
  · exact (non_three hd ht R eq).elim
  · apply (non_three hd hn' (-(P+R)) ?_).elim
    rw [eq,smul_neg,smul_add]
    change -((5:ℕ) • P + (8:ℕ) • R) = _
    abel
  · right
    have h : -Q=P := by
      apply isolate hd hs (by decide) _ hm
      refine ⟨-(P+R),?_⟩
      rw [eq,smul_neg,smul_add]
      change -((7:ℕ) • P + (8:ℕ) • R) - P = -((8:ℕ) • P+(8:ℕ) • R)
      abel
    exact neg_eq_iff_eq_neg.mp h
end FctCubeSeven.Binary



namespace FctCubeSeven.Kummer
open WeierstrassCurve WeierstrassCurve.Affine

variable {K : Type} [Field K] [CharZero K] [DecidableEq K]
variable {w A B x y u v : K}

def Classes (w A B u : K) : Prop :=
  ∀ x y : K, x ≠ 0 → (y+w*x)^2 = x*(x^2+A*x+B) →
    IsSquare x ∨ IsSquare (x*B) ∨ IsSquare (x*u) ∨ IsSquare (x*(B*u))

theorem digits (hB : B ≠ 0) (hD : A^2-4*B ≠ 0) (hd : Dual A B)
    (hb : ¬ IsSquare B) (q : (curve w A B).Nonsingular u v) (hu : u ≠ 0)
    (hc : Classes w A B u) : Binary.Digits (Point.some _ _ q) := by
  intro Q
  cases Q with
  | zero => exact ⟨0,smul_zero _,0,by decide,0,by simp only [← Point.zero_def,zero_smul,smul_zero,add_zero]⟩
  | some x y p =>
    by_cases hx : x=0
    · subst x
      have hy : y=0 := by simpa using equation.mp p.1
      subst y
      exact ⟨torsion w A B hB,torsion_two w A B hB,0,by decide,0,by simp [torsion]⟩
    rcases hc x y hx (equation.mp p.1) with h|h|h|h
    · obtain ⟨R,hr⟩ := half hB hD hd p hx h
      exact ⟨0,smul_zero _,0,by decide,R,by simpa using hr⟩
    · obtain ⟨R,hr⟩ := shifted_half hB hD hd p hx h
      exact ⟨torsion w A B hB,torsion_two w A B hB,0,by decide,R,by simpa using hr⟩
    · obtain ⟨R,hr⟩ := chord hB hD hd hb p q hx hu h
      exact ⟨0,smul_zero _,1,by decide,R,by simpa using hr⟩
    · obtain ⟨R,hr⟩ := with_translated_mark hB hD hd hb p q hx hu h
      refine ⟨torsion w A B hB,torsion_two w A B hB,1,by decide,R,?_⟩
      rw [one_smul,add_comm (torsion _ _ _ _)]
      exact hr

theorem binary_start (hB : B ≠ 0) (hD : A^2-4*B ≠ 0) (hd : Dual A B)
    (hb : ¬ IsSquare B) (q : (curve w A B).Nonsingular u v) (hu : u ≠ 0)
    (p : (curve w A B).Nonsingular x y) (hx : x ≠ 0)
    (hc : IsSquare x ∨ IsSquare (x*u)) :
    Binary.Deep 1 (Point.some _ _ p) ∨
    Binary.Deep 1 (Point.some _ _ p - Point.some _ _ q) := by
  rcases hc with h|h
  · exact Or.inl (half hB hD hd p hx h)
  · obtain ⟨R,hr⟩ := chord hB hD hd hb p q hx hu h
    right
    refine ⟨R,?_⟩
    rw [hr,add_sub_cancel_left,pow_one]
end FctCubeSeven.Kummer

/-!
Second descent for the sixth twist. Products of the second
square classes on a secant are squares, by Viète on the three
abscissae. This avoids presupposing surjectivity of a dual isogeny.
-/
namespace FctCubeSeven.Kummer
open WeierstrassCurve WeierstrassCurve.Affine
variable {K : Type} [Field K] [CharZero K]
variable {B r y d v x : K}

def mu (r y:K) : K := 2*r^2+2*y/r

private theorem stage_laws (p : (curve 0 0 B).Nonsingular (r^2) y)
    (hr : r≠0) (hB : B≠0) :
    mu r y * mu (-r) y = -4*B ∧ mu r y ≠ 0 ∧
      (2*r*mu r y)^2 = mu r y * ((mu r y)^2-4*B) := by
  have a := equation.mp p.1
  have e : mu r y * mu (-r) y = -4*B := by
    dsimp only [mu]
    field_simp
    linear_combination -4*a
  have h : mu r y ≠ 0 := by
    intro h0
    rw [h0,zero_mul] at e
    exact mul_ne_zero (by norm_num) hB e.symm
  refine ⟨e,h,?_⟩
  have su : mu r y+mu (-r) y = 4*r^2 := by
    dsimp only [mu]
    rw [div_neg]
    ring
  linear_combination - (mu r y)^2*su + mu r y * e

variable [DecidableEq K]

private theorem stage_half (p : (curve 0 0 B).Nonsingular (r^2) y)
    (hr : r≠0) (hB : B≠0) (hs : IsSquare (mu r y)) :
    ∃ R : (curve 0 0 B).Point, Point.some _ _ p = (2:ℕ) • R := by
  obtain ⟨_,hne,he⟩ := stage_laws p hr hB
  obtain ⟨z,hz⟩ := (isSquare_iff_exists_sq _).mp hs
  have hi : z≠0 := by intro ht;rw [ht,zero_pow (by decide : 2≠0)] at hz; exact hne hz
  apply halving_step r z hB hi _ p
  rw [←hz]
  apply mul_left_cancel₀ hne
  linear_combination -he

omit [CharZero K] [DecidableEq K] in
private theorem stage_line {a m t : K} (hr : r≠0) (hd : d≠0) (ht : t≠0)
    (hm : m^2=r^2+d^2+t^2) (hy : y=m*r^2+r*d*t) (hv : v=m*d^2+r*d*t)
    (ha : a= -(m*t^2+r*d*t)) :
    IsSquare (mu r y * mu d v * mu (-t) a) := by
  let l := m+r+d-t
  let k := m+r+t-d
  let n := m+d+t-r
  have h1 : mu r y = l*k := by
    dsimp only [mu,l,k]
    rw [hy]
    field_simp
    linear_combination -hm
  have h2 : mu d v = l*n := by
    dsimp only [mu,l,n]
    rw [hv]
    field_simp
    linear_combination -hm
  have h3 : mu (-t) a = k*n := by
    dsimp only [mu,k,n]
    rw [ha,neg_sq,mul_neg,neg_div_neg_eq]
    field_simp
    linear_combination -hm
  exact ⟨l*k*n, by rw [h1,h2,h3]; ring⟩

set_option maxHeartbeats 1000000 in
private theorem stage_chord (p : (curve 0 0 B).Nonsingular (r^2) y)
    (q : (curve 0 0 B).Nonsingular (d^2) v) (hr : r≠0) (hd : d≠0)
    (hB : B≠0) (hb : ¬IsSquare B) (hs : IsSquare (mu r y * mu d v)) :
    ∃ R : (curve 0 0 B).Point, Point.some _ _ p = Point.some _ _ q + (2:ℕ) • R := by
  by_cases he : r^2=d^2
  · rcases (Point.X_eq_iff (h₁:=p) (h₂:=q)).mp he with h|h
    · exact ⟨0,by simpa using h⟩
    · exact ⟨-Point.some _ _ q,by rw [h,two_smul];abel⟩
  let W := curve (0:K) 0 B
  let m := W.slope (r^2) (d^2) y v
  let n := y - m*r^2
  let t := n/(r*d)
  let z := W.addX (r^2) (d^2) m
  let a := W.addY (r^2) (d^2) y m
  have hr2 := pow_ne_zero 2 hr
  have hd2 := pow_ne_zero 2 hd
  have hz : z ≠ 0 := (intersect p q he hr2 hd2 hb
    ⟨r*d, by ring⟩).1
  have hz' : z=t^2 := by
    have hf : n= (r^2*v-d^2*y)/(r^2-d^2) := by
      unfold n m
      rw [slope_of_X_ne he]
      field_simp
      ring
    have ee : r^2*d^2*z=n^2 := by
      unfold z m
      rw [hf,addX_of_X_ne he,←mul_div_assoc,div_pow]
      dsimp only [W,curve]
      congr 1
      linear_combination (r^2-d^2)*d^2*(equation.mp p.1) -
        (r^2-d^2)*r^2*(equation.mp q.1)
    unfold t
    rw [div_pow,mul_pow,←ee]
    exact (mul_div_cancel_left₀ _ (mul_ne_zero hr2 hd2)).symm
  have ht : t ≠ 0 := fun h => hz (by rw [hz',h];ring)
  have hp : W.Nonsingular z a := nonsingular_add p q (fun hh => he hh.1)
  have hv : m*(r^2-d^2)=y-v := by
    unfold m
    rw [slope_of_X_ne he,div_mul_cancel₀ _ (sub_ne_zero.mpr he)]
  have hn : r*d*t = y-m*r^2 := mul_div_cancel₀ _ (mul_ne_zero hr hd)
  have hsm : IsSquare (mu r y * mu d v * mu (-t) a) := by
    apply stage_line (m:=m) hr hd ht
    · rw [←hz']
      unfold z
      dsimp only [addX,W,curve]
      ring
    · linear_combination -hn
    · linear_combination -hn+hv
    · rw [←hz']
      dsimp only [a,z,addY,negY,negAddY,W,curve]
      linear_combination hn
  have hs' : IsSquare (mu (-t) a) := by
    have hne := mul_ne_zero (stage_laws p hr hB).2.1 (stage_laws q hd hB).2.1
    simpa only [mul_div_cancel_left₀ _ hne] using hsm.div hs
  have hsum : ∃ R : W.Point, Point.some _ _ hp=(2:ℕ) • R := by
    have hx : z=(-t)^2 := by rw [neg_sq,hz']
    revert hp
    rw [hx]
    exact fun p' => stage_half p' (neg_ne_zero.mpr ht) hB hs'
  obtain ⟨R,hR⟩ := hsum
  refine ⟨R-Point.some _ _ q,?_⟩
  have hh : Point.some _ _ p+Point.some _ _ q=(2:ℕ) • R :=
    (Point.add_of_X_ne (h₁:=p) (h₂:=q) he).trans hR
  rw [smul_sub,←hh,two_smul]
  abel


omit [CharZero K] [DecidableEq K] in
private theorem remove_pair {a b c:K} (ha:a≠0) (h:IsSquare (a*(a*b*c))) : IsSquare (b*c) := by
  rw [mul_assoc a b,←mul_assoc] at h
  simpa only [mul_div_cancel_left₀ _ (mul_ne_zero ha ha)] using
    h.div (show IsSquare (a*a) from ⟨a,rfl⟩)

theorem two_stage_start (hB:B≠0) (hb:¬IsSquare B)
    (q:(curve 0 0 B).Nonsingular (d^2) v) (hd:d≠0)
    (hs:Classes 0 0 (-4*B) (2*d^2+2*v/d))
    (p:(curve 0 0 B).Nonsingular x y) (hx:x≠0) (hsq:IsSquare x) :
    Binary.Deep 1 (Point.some _ _ p) ∨ Binary.Deep 1 (Point.some _ _ p-Point.some _ _ q) := by
  obtain ⟨r,rfl⟩ := (isSquare_iff_exists_sq _).mp hsq
  have hr : r≠0 := fun h => hx (by rw [h];ring)
  have p' : (curve 0 0 B).Nonsingular ((-r)^2) y := by rw [neg_sq]; exact p
  obtain ⟨he,h0,h1⟩ := stage_laws p hr hB
  have hu : (2*r*mu r y+0*mu r y)^2 = mu r y*((mu r y)^2+0*mu r y+ -4*B) :=
    by linear_combination h1
  have halt : (Point.some _ _ p')=Point.some _ _ p := by congr 1;ring
  rcases hs _ _ h0 hu with h|h|h|h
  · exact Or.inl (stage_half p hr hB h)
  · rw [←he,←mul_assoc] at h
    have hi : IsSquare (mu (-r) y) := by
      simpa only [mul_div_cancel_left₀ _ (mul_ne_zero h0 h0)] using
        h.div (show IsSquare (mu r y*mu r y) from ⟨mu r y,rfl⟩)
    left
    rw [←halt]
    exact stage_half p' (neg_ne_zero.mpr hr) hB hi
  · obtain ⟨R,hR⟩ := stage_chord p q hr hd hB hb h
    exact Or.inr ⟨R,by rw [hR,add_sub_cancel_left,pow_one]⟩
  · rw [←he] at h
    obtain ⟨R,hR⟩ := stage_chord p' q (neg_ne_zero.mpr hr) hd hB hb (remove_pair h0 h)
    exact Or.inr ⟨R,by rw [←halt,hR,add_sub_cancel_left,pow_one]⟩

theorem two_stage_digits (hB:B≠0) (hb:¬IsSquare B)
    (q:(curve 0 0 B).Nonsingular (d^2) v) (hd:d≠0)
    (hc:Classes 0 0 B 1) (hs:Classes 0 0 (-4*B) (2*d^2+2*v/d)) :
    Binary.Digits (Point.some _ _ q) := by
  intro Q
  cases Q with
  | zero => exact ⟨0,smul_zero _,0,by decide,0,by simp only [← Point.zero_def,zero_smul,smul_zero,add_zero]⟩
  | some x y p =>
    by_cases hx : x=0
    · subst x
      have hy : y=0 := by simpa using equation.mp p.1
      subst y
      exact ⟨torsion 0 0 B hB,torsion_two 0 0 B hB,0,by decide,0,by simp [torsion]⟩
    have halt : IsSquare x ∨ IsSquare (x*B) := by
      have h := hc x y hx (equation.mp p.1)
      simp only [mul_one] at h
      tauto
    rcases halt with h|h
    · rcases two_stage_start hB hb q hd hs p hx h with ⟨R,hR⟩|⟨R,hR⟩
      · exact ⟨0,smul_zero _,0,by decide,R,by simpa using hR⟩
      · exact ⟨0,smul_zero _,1,by decide,R,by simpa using sub_eq_iff_eq_add'.mp hR⟩
    · obtain ⟨z,u,hu⟩ := translate hB p hx
      have hi : IsSquare (B/x) := by
        have h' := h.div (show IsSquare (x*x) from ⟨x,rfl⟩)
        rwa [mul_div_mul_left _ _ hx] at h'
      have hp : Point.some _ _ p = torsion 0 0 B hB + Point.some _ _ u := by
        have ht := torsion_two 0 0 B hB
        rw [two_smul] at ht
        rw [←hu,add_left_comm,ht,add_zero]
      rcases two_stage_start hB hb q hd hs u (div_ne_zero hB hx) hi with ⟨R,hR⟩|⟨R,hR⟩
      · exact ⟨torsion 0 0 B hB,torsion_two 0 0 B hB,0,by decide,R,by rw [hp,hR];simp⟩
      · exact ⟨torsion 0 0 B hB,torsion_two 0 0 B hB,1,by decide,R,
          by rw [hp,sub_eq_iff_eq_add'.mp hR,one_smul,pow_one,add_assoc]⟩
end FctCubeSeven.Kummer

