import Conjectures.Goldbach.FctCube7.C5Field

/- Exact arithmetic for the octic in Poonen, Schaefer and Stoll, section
11. Horner products are reduced by the defining polynomial at every step.
The finite checks use the same operations over integers and residue fields. -/

namespace FctCubeSeven.C5.Octic
structure Row where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  f : ℤ
  g : ℤ
  h : ℤ

namespace Row
def value {R : Type} [CommRing R] (t : R) (u : Row) : R :=
  (u.a:R) + (u.b:R)*t^1 + (u.c:R)*t^2 + (u.d:R)*t^3 + (u.e:R)*t^4 + (u.f:R)*t^5 + (u.g:R)*t^6 + (u.h:R)*t^7

def scalar (n : ℤ) : Row := ⟨n,0,0,0,0,0,0,0⟩
def point : Row := ⟨0,1,0,0,0,0,0,0⟩

def step (d : ℤ) (a b : Row) : Row :=
  ⟨d*a.a+123*b.h, d*a.b+b.a+30*b.h, d*a.c+b.b-84*b.h,
    d*a.d+b.c, d*a.e+b.d+21*b.h, d*a.f+b.e, d*a.g+b.f, d*a.h+b.g-2*b.h⟩

def prod (a b : Row) : Row :=
  step b.a a (step b.b a (step b.c a (step b.d a
    (step b.e a (step b.f a (step b.g a (step b.h a (scalar 0))))))))

def sub (a b : Row) : Row :=
  ⟨a.a-b.a, a.b-b.b, a.c-b.c, a.d-b.d, a.e-b.e, a.f-b.f, a.g-b.g, a.h-b.h⟩

def rem (a : Row) (p : ℕ) : Row :=
  ⟨a.a % p, a.b % p, a.c % p, a.d % p, a.e % p, a.f % p, a.g % p, a.h % p⟩

def quotient (a : Row) (p : ℕ) : Row :=
  ⟨a.a / p, a.b / p, a.c / p, a.d / p, a.e / p, a.f / p, a.g / p, a.h / p⟩

def exactEq (a b : Row) : Bool :=
  a.a == b.a && a.b == b.b && a.c == b.c && a.d == b.d && a.e == b.e && a.f == b.f && a.g == b.g && a.h == b.h

theorem matched {a b : Row} (h : a.exactEq b = true) : a = b := by
  cases a
  cases b
  simp only [exactEq, Bool.and_eq_true, beq_iff_eq] at h
  simp_all

theorem value_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (t : R) (u : Row) :
    f (value t u) = value (f t) u := by
  simp only [value,map_add,map_mul,map_intCast,map_pow]

variable {R : Type} [CommRing R] {t : R}

theorem value_scalar (t : R) (n : ℤ) : value t (scalar n) = (n:R) := by
  simp [value,scalar]

theorem value_point (t : R) : value t point = t := by
  simp [value,point]

theorem value_step (ht : Rel t) (d : ℤ) (a b : Row) :
    value t (step d a b) = (d:R)*value t a+t*value t b := by
  simp only [step,value,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
  unfold Rel at ht
  linear_combination -(b.h:R)*ht

theorem value_prod (ht : Rel t) (a b : Row) :
    value t (prod a b) = value t a * value t b := by
  unfold prod
  simp only [value_step ht,value_scalar,Int.cast_zero]
  dsimp only [value]
  ring

theorem value_sub (t : R) (a b : Row) :
    value t (sub a b) = value t a - value t b := by
  simp only [sub,value,Int.cast_sub]
  ring

theorem value_rem (t : R) (p : ℕ) [CharP R p] (a : Row) :
    value t (rem a p) = value t a := by
  simp only [rem,value,← CharP.intCast_eq_intCast_mod R p]

theorem value_quot (t : R) (p : ℕ) (a : Row) :
    value t a = value t (rem a p) + p * value t (quotient a p) := by
  have he (b : ℤ) : ((b % p : ℤ):R) + (p:R)*((b / p:ℤ):R) = (b:R) := by
    simpa only [Int.cast_add,Int.cast_mul,Int.cast_natCast] using
      congrArg (fun z : ℤ => (z:R)) (Int.emod_add_mul_ediv b p)
  dsimp only [rem,value,quotient]
  linear_combination -t^0*he a.a + -t^1*he a.b + -t^2*he a.c + -t^3*he a.d + -t^4*he a.e + -t^5*he a.f + -t^6*he a.g + -t^7*he a.h

def digits (p n : ℕ) : Row :=
  let a := n / p
  let b := a / p
  let c := b / p
  let d := c / p
  let e := d / p
  let f := e / p
  let g := f / p
  ⟨n % p,a % p,b % p,c % p,d % p,e % p,f % p,g % p⟩

def powering (p : ℕ) : ℕ → ℕ → Row
  | 0, _ => scalar 1
  | n+1, q =>
    let w := powering p n (q/2)
    let z := prod w w
    if q % 2 = 0 then rem z p else rem (step 0 point z) p

theorem value_powering (p : ℕ) [CharP R p] (ht : Rel t) (n q : ℕ) (hq : q < 2^n) :
    value t (powering p n q) = t^q := by
  induction n generalizing q with
  | zero =>
    have h : q = 0 := by rw [pow_zero] at hq; omega
    rw [powering,value_scalar,h,Int.cast_one,pow_zero]
  | succ n ih =>
    rw [pow_succ] at hq
    have hh := ih (q/2) (by omega)
    rw [powering]
    split
    · rename_i h
      rw [value_rem,value_prod ht,hh,← pow_add,show q/2 + q/2=q by omega]
    · rename_i h
      rw [value_rem,value_step ht,Int.cast_zero,zero_mul,zero_add,value_prod ht,hh,
        ← pow_add,← pow_succ',show q/2 + q/2 + 1=q by omega]

end Row
end FctCubeSeven.C5.Octic
