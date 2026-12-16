import Conjectures.Goldbach.FctCube7.Pack0018
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Positivity
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.RingTheory.Adjoin.PowerBasis
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.Data.Multiset.Bind
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Conjectures.Goldbach.FctCube7.Pack0015

section

/-!
A packed modular engine for the octic certificates. Ordinary Horner
multiplication proves the identities. Kronecker substitution at radix
two to the 192 gives their fast exact implementation in the kernel.
Padding the digit windows by a multiple of the tested prime keeps
all intermediate coefficients positive without changing their residues.
-/
namespace FctCubeSeven.Smooth
open C5.Octic C5.Octic.Row

def step (f : Row) (d : ℤ) (u z : Row) : Row :=
  ⟨d*u.a+f.a*z.h,
    d*u.b+z.a+f.b*z.h,
    d*u.c+z.b+f.c*z.h,
    d*u.d+z.c+f.d*z.h,
    d*u.e+z.d+f.e*z.h,
    d*u.f+z.e+f.f*z.h,
    d*u.g+z.f+f.g*z.h,
    d*u.h+z.g+f.h*z.h⟩

def product (f u v : Row) : Row :=
  step f v.a u (step f v.b u (step f v.c u (step f v.d u (step f v.e u (step f v.f u (step f v.g u (step f v.h u (scalar 0))))))))

theorem step_value {R : Type} [CommRing R] {t : R} {f : Row} (hf : t^8=value t f)
    (d : ℤ) (u z : Row) : value t (step f d u z)=(d:R)*value t u+t*value t z := by
  simp only [step,value,Int.cast_add,Int.cast_mul]
  unfold value at hf
  linear_combination -(z.h:R)*hf

theorem product_value {R : Type} [CommRing R] {t : R} {f : Row} (hf : t^8=value t f)
    (u v : Row) : value t (product f u v)=value t u*value t v := by
  unfold product
  simp only [step_value hf,value_scalar,Int.cast_zero]
  dsimp only [value]
  ring

def Within (m : ℤ) (u : Row) : Prop :=
  |u.a|≤m ∧ |u.b|≤m ∧ |u.c|≤m ∧ |u.d|≤m ∧ |u.e|≤m ∧ |u.f|≤m ∧ |u.g|≤m ∧ |u.h|≤m

def Between (m : ℤ) (u : Row) : Prop :=
  0≤u.a ∧ u.a<m ∧
    0≤u.b ∧ u.b<m ∧
    0≤u.c ∧ u.c<m ∧
    0≤u.d ∧ u.d<m ∧
    0≤u.e ∧ u.e<m ∧
    0≤u.f ∧ u.f<m ∧
    0≤u.g ∧ u.g<m ∧
    0≤u.h ∧ u.h<m

private def cap (m : ℤ) : ℤ := 4294967296+65536*m

private theorem stepBound {m : ℤ} {f u z : Row} {d : ℤ}
    (hf : Within 65535 f) (hd : |d|≤65536) (hu : Within 65536 u) (hz : Within m z) :
    Within (cap m) (step f d u z) := by
  have h0 := hz.1
  have hl := (abs_nonneg _).trans h0
  have hi {a b c : ℤ} (ha : |a|≤65536) (hb : |b|≤m) (hc : |c|≤65535) :
      |d*a+b+c*z.h|≤cap m := by
    have h1 : |d*a|≤4294967296 := by rw [abs_mul];exact mul_le_mul hd ha (abs_nonneg _) (by decide)
    have h2 : |c*z.h|≤65535*m := by
      rw [abs_mul]
      exact mul_le_mul hc hz.2.2.2.2.2.2.2 (abs_nonneg _) (by decide)
    exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add h1 hb)) h2).trans
      (by unfold cap;omega))
  rcases hu with ⟨ua,ub,uc,ud,ue,uf,ug,uh⟩
  rcases hf with ⟨fa,fb,fc,fd,fe,ff,fg,fh⟩
  rcases hz with ⟨za,zb,zc,zd,ze,zf,zg,zh⟩
  unfold Within step
  exact ⟨by simpa only [add_zero] using hi ua (show |(0:ℤ)|≤m by simpa only [abs_zero] using hl) fa,
    hi ub za fb,hi uc zb fc,hi ud zc fd,hi ue zd fe,hi uf ze ff,hi ug zf fg,hi uh zg fh⟩

def nextRow (f u : Row) (q : ℕ) : Row :=
  let z := product f u u
  if q % 2=0 then z else step f 0 u z

private theorem next_bound {f u : Row} (hf : Within 65535 f) (hu : Within 65536 u) (q : ℕ) :
    Within 93536104789177786765035829293842113257979682750464 (nextRow f u q) := by
  have h : Within (cap (cap (cap (cap (cap (cap (cap (cap 0)))))))) (product f u u) := by
    have hw := hu
    rcases hw with ⟨ha,hb,hc,hd,he,hff,hg,hh⟩
    exact stepBound hf ha hu (stepBound hf hb hu (stepBound hf hc hu (stepBound hf hd hu (stepBound hf he hu (stepBound hf hff hu (stepBound hf hg hu (stepBound hf hh hu (show Within 0 (scalar 0) by norm_num [Within,scalar]))))))))
  have hs := stepBound hf (show |(0:ℤ)|≤65536 by decide) hu h
  unfold Within at h hs ⊢
  unfold nextRow
  dsimp only
  split <;> norm_num [cap] at h hs <;> omega

def radix : ℕ := 6277101735386680763835789423207666416102355444464034512896

def pad : ℕ := 574663264017351290841130401141241577365897476183340299453749423977928253243922306992495853924255852932513130940194895656917568641008722403729433415242972040046403406096127874942693836387679903276950480090001338043226431651405044990170343557455857703825222012861964407024915774958575240805932876773063392752880899266483427135239273842966622398217955016971881117108610264701073028035239829916848515494908546646822346034564582235672461018838938680769413906432

def modulus (f : Row) : ℕ := ((radix:ℤ)^8-value (radix:ℤ) f).toNat

def pack (r : Row) : ℕ :=
  r.a.toNat + radix*(r.b.toNat + radix*(r.c.toNat + radix*(r.d.toNat + radix*(r.e.toNat + radix*(r.f.toNat + radix*(r.g.toNat + radix*(r.h.toNat + radix*(0))))))))

def shifted (p : ℕ) (r : Row) : Row :=
  ⟨r.a+p*1496577676626844588240573268701473812127674924007424,
    r.b+p*1496577676626844588240573268701473812127674924007424,
    r.c+p*1496577676626844588240573268701473812127674924007424,
    r.d+p*1496577676626844588240573268701473812127674924007424,
    r.e+p*1496577676626844588240573268701473812127674924007424,
    r.f+p*1496577676626844588240573268701473812127674924007424,
    r.g+p*1496577676626844588240573268701473812127674924007424,
    r.h+p*1496577676626844588240573268701473812127674924007424⟩

private theorem between_shifted {p : ℕ} (hp : 1<p) (hl : p<65536)
    {u : Row} (hu : Within 93536104789177786765035829293842113257979682750464 u) :
    Between ((radix:ℤ)/4) (shifted p u) := by
  simp only [Within,abs_le] at hu
  simp only [Between,shifted,radix]
  omega

private theorem modulus_bound {f : Row} (hf : Within 65535 f) :
    (radix:ℤ)^8/2 < (radix:ℤ)^8-value (radix:ℤ) f := by
  simp only [Within,abs_le] at hf
  norm_num [radix,value]
  omega

private theorem radix_bound {u : Row} (hu : Between ((radix:ℤ)/4) u) :
    0 ≤ value (radix:ℤ) u ∧ value (radix:ℤ) u < (radix:ℤ)^8/2 := by
  norm_num [Between,value,radix] at hu ⊢
  omega

private theorem cast_pack {m : ℤ} {u : Row} (hu : Between m u) :
    (pack u:ℤ) = value (radix:ℤ) u := by
  rcases hu with ⟨ha,_,hb,_,hc,_,hd,_,he,_,hf,_,hg,_,hh,_⟩
  simp only [pack,value,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,
    Int.toNat_of_nonneg ha,Int.toNat_of_nonneg hb,Int.toNat_of_nonneg hc,Int.toNat_of_nonneg hd,Int.toNat_of_nonneg he,Int.toNat_of_nonneg hf,Int.toNat_of_nonneg hg,Int.toNat_of_nonneg hh,Int.cast_id]
  ring

private theorem shifted_value (p : ℕ) (u : Row) :
    value (radix:ℤ) (shifted p u)=value (radix:ℤ) u + (p:ℤ)*pad := by
  norm_num [value,radix,shifted,pad]
  ring

private theorem pack_lt {f u : Row} (hf : Within 65535 f) (hu : Between ((radix:ℤ)/4) u) :
    pack u < modulus f := by
  have hh := (radix_bound hu).2.trans (modulus_bound hf)
  rw [← cast_pack hu] at hh
  unfold modulus
  omega

private theorem cast_modulus {f : Row} (hf : Within 65535 f) :
    (radix:ZMod (modulus f))^8=value (radix:ZMod (modulus f)) f := by
  have hz : (0:ℤ) ≤ (radix:ℤ)^8-value (radix:ℤ) f :=
    (show (0:ℤ) ≤ (radix:ℤ)^8/2 by positivity).trans (modulus_bound hf).le
  have hh : ((modulus f:ℕ):ZMod (modulus f))=0 := ZMod.natCast_self _
  have h := congrArg (Int.castRingHom (ZMod (modulus f))) (Int.toNat_of_nonneg hz)
  rw [map_sub,map_pow,value_map] at h
  change ((↑(modulus f):ℤ):ZMod (modulus f)) =
    ((↑radix:ℤ):ZMod (modulus f))^8-value ((↑radix:ℤ):ZMod (modulus f)) f at h
  rw [Int.cast_natCast,Int.cast_natCast,hh] at h
  exact sub_eq_zero.mp h.symm

private theorem unpack {u : Row} (hu : Between ((radix:ℤ)/4) u) :
    digits radix (pack u)=u := by
  have h {x : ℤ} (h1 : 0 ≤ x) (h2 : x < (radix:ℤ)/4) :
      (∀ y : ℕ, (x.toNat+radix*y) % radix=x.toNat) ∧
      (∀ y : ℕ, (x.toNat+radix*y)/radix=y) := by
    unfold radix at *
    constructor <;> intro y <;> omega
  rcases hu with ⟨aa,ba,ab,bb,ac,bc,ad,bd,ae,be,af,bf,ag,bg,ah,bh⟩
  obtain ⟨xa,ya⟩ := h aa ba
  obtain ⟨xb,yb⟩ := h ab bb
  obtain ⟨xc,yc⟩ := h ac bc
  obtain ⟨xd,yd⟩ := h ad bd
  obtain ⟨xe,ye⟩ := h ae be
  obtain ⟨xf,yf⟩ := h af bf
  obtain ⟨xg,yg⟩ := h ag bg
  obtain ⟨xh,_⟩ := h ah bh
  simp only [digits,pack,← Int.natCast_mod,xa,ya,Int.toNat_of_nonneg aa,xb,yb,Int.toNat_of_nonneg ab,xc,yc,Int.toNat_of_nonneg ac,xd,yd,Int.toNat_of_nonneg ad,xe,ye,Int.toNat_of_nonneg ae,xf,yf,Int.toNat_of_nonneg af,xg,yg,Int.toNat_of_nonneg ag,xh,Int.toNat_of_nonneg ah]

def compact (p x0 : ℕ) : ℕ :=

  let x1 := x0 / radix
  let x2 := x1 / radix
  let x3 := x2 / radix
  let x4 := x3 / radix
  let x5 := x4 / radix
  let x6 := x5 / radix
  let x7 := x6 / radix
  (x0 % radix) % p+radix*((x1 % radix) % p+radix*((x2 % radix) % p+radix*((x3 % radix) % p+radix*((x4 % radix) % p+radix*((x5 % radix) % p+radix*((x6 % radix) % p+radix*((x7 % radix) % p+radix*(0))))))))

private theorem compact_pack (p z : ℕ) : compact p z=pack (rem (digits radix z) p) := by
  simp only [pack,rem,digits,compact,← Int.natCast_mod,Int.toNat_natCast]

private theorem bounded_rem (p : ℕ) (hp : 0 < p) (hl : p<65536) (u : Row) :
    Between 65536 (rem u p) := by
  have h (n : ℤ) : 0≤ n % (p:ℤ) ∧ n % (p:ℤ)<65536 :=
    ⟨Int.emod_nonneg _ (by omega),(Int.emod_lt_of_pos _ (by omega : (0:ℤ) < p)).trans (by omega)⟩
  exact ⟨(h u.a).1,(h u.a).2,(h u.b).1,(h u.b).2,(h u.c).1,(h u.c).2,(h u.d).1,(h u.d).2,(h u.e).1,(h u.e).2,(h u.f).1,(h u.f).2,(h u.g).1,(h u.g).2,(h u.h).1,(h u.h).2⟩

private theorem value_shift {R : Type} [CommRing R] (t : R) (p : ℕ) [CharP R p] (u : Row) :
    value t (shifted p u)=value t u := by
  simp only [shifted,value,Int.cast_add,Int.cast_mul,Int.cast_natCast,CharP.cast_eq_zero R p,
    zero_mul,add_zero]

private theorem congruent {f u : Row} (hf : Within 65535 f)
    (hu : Between 65536 u) (q p : ℕ) (hp : 1<p) (hl : p<65536) :
    (pack u * pack u * (if q % 2=0 then 1 else radix) + p * pad) % modulus f =
    pack (shifted p (nextRow f u q)) := by
  have hb : Within 65536 u := by
    simp only [Between] at hu
    simp only [Within,abs_le]
    omega
  have hh := between_shifted hp hl (next_bound hf hb q)
  have hz : (↑(pack (shifted p (nextRow f u q))) : ZMod (modulus f)) =
      value (radix:ZMod (modulus f)) (nextRow f u q) + p*pad := by
    have he := (cast_pack hh).trans (shifted_value p _)
    have he' := congrArg (Int.castRingHom (ZMod (modulus f))) he
    rw [map_add,map_mul,value_map] at he'
    simpa only [Int.coe_castRingHom,Int.cast_natCast] using he'
  have hev : (↑(pack u) : ZMod (modulus f))=value (radix:ZMod (modulus f)) u := by
    have he := congrArg (Int.castRingHom (ZMod (modulus f))) (cast_pack hu)
    rw [value_map] at he
    simpa only [Int.coe_castRingHom,Int.cast_natCast] using he
  apply Eq.trans _ (Nat.mod_eq_of_lt (pack_lt hf hh))
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
  rw [hz,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,hev]
  unfold nextRow
  by_cases he : q % 2=0
  · simp only [he,ite_true,Nat.cast_one,mul_one,product_value (cast_modulus hf)]
  · simp only [he,ite_false,step_value (cast_modulus hf),Int.cast_zero,zero_mul,zero_add,
      product_value (cast_modulus hf)]
    ring

def powering (p d : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n+1,q =>
    let x := powering p d n (q/2)
    compact p ((x*x*(if q % 2=0 then 1 else radix)+p*pad) % d)

private theorem encoded {R : Type} [CommRing R] {t : R} (p : ℕ) [CharP R p]
    (hp : 1<p) (hl : p<65536) {f : Row} (hf : Within 65535 f) (ht : t^8=value t f)
    (n q : ℕ) (hq : q<2^n) :
    ∃ u : Row, Between 65536 u ∧ powering p (modulus f) n q=pack u ∧ value t u=t^q := by
  induction n generalizing q with
  | zero =>
    have h : q=0 := by rw [pow_zero] at hq; omega
    refine ⟨scalar 1,by norm_num [Between,scalar],rfl,?_⟩
    rw [value_scalar,h,Int.cast_one,pow_zero]
  | succ n ih =>
    rw [pow_succ] at hq
    obtain ⟨u,hu,he,hv⟩ := ih (q/2) (by omega)
    have hb : Within 65536 u := by
      simp only [Between] at hu
      simp only [Within,abs_le]
      omega
    have hh := between_shifted hp hl (next_bound hf hb q)
    refine ⟨_,bounded_rem p (by omega) hl (shifted p (nextRow f u q)),?_,?_⟩
    · rw [powering,he,congruent hf hu q p hp hl,compact_pack,unpack hh]
    · rw [value_rem,value_shift]
      unfold nextRow
      dsimp only
      split
      · rename_i h
        rw [product_value ht,hv,← pow_add,show q/2+q/2=q by omega]
      · rename_i h
        rw [step_value ht,Int.cast_zero,zero_mul,zero_add,product_value ht,hv,← pow_add,
          ← pow_succ',show q/2+q/2+1=q by omega]

theorem power_value {R : Type} [CommRing R] {t : R} (p : ℕ) [CharP R p]
    (hp : 1<p) (hl : p<65536) {f : Row} (hf : Within 65535 f) (ht : t^8=value t f)
    (n q : ℕ) (hq : q<2^n) :
    value t (digits radix (powering p (modulus f) n q)) = t^q := by
  obtain ⟨u,hu,he,hv⟩ := encoded p hp hl hf ht n q hq
  have hh : Between ((radix:ℤ)/4) u := by
    norm_num [Between,radix] at hu ⊢
    omega
  rw [he,unpack hh,hv]

end FctCubeSeven.Smooth

/-!
Class number certificates away from a finite set of primes.
Suppose that a generator u of a small residue ideal divides q times
an auxiliary smooth integer. A monic relation on the residue of the
chosen generator of the field gives an upper bound for the index of
the ideal generated by u and q. Comparing with the given residue
degree shows that this ideal is the desired prime ideal.
-/
namespace FctCubeSeven.Smooth
open NumberField Polynomial

private theorem coeff_digit {R : Type} [CommRing R] {p : ℕ} (hp : 0<p) (h : (p:R)=0)
    (z : ℤ) : ∃ b : Fin p, (b.val:R)=(z:R) := by
  have h1 := Int.emod_nonneg z (by omega : (p:ℤ) ≠ 0)
  have h2 := Int.emod_lt_of_pos z (show 0 < (p:ℤ) by omega)
  refine ⟨⟨(z % p).toNat,by omega⟩,?_⟩
  change ((z % p).toNat:R)=(z:R)
  rw [← Int.cast_natCast,Int.toNat_of_nonneg h1,Int.emod_def,Int.cast_sub,Int.cast_mul,
    Int.cast_natCast,h,zero_mul,sub_zero]

private theorem bounded_card {R : Type} [CommRing R] [Finite R]
    {p : ℕ} (hp : 0<p) (h : (p:R)=0) (x : R)
    (hx : ∀ z : R, ∃ f : ℤ[X], aeval x f=z)
    {g : ℤ[X]} (hg : g.Monic) (hne : g≠1) (he : aeval x g=0) :
    Nat.card R ≤ p^g.natDegree := by
  let ev := fun b : Fin g.natDegree → Fin p => ∑ i, ((b i).val:R)*x^i.val
  have hs : Function.Surjective ev := by
    intro y
    obtain ⟨f,hf⟩ := hx y
    let q := f %ₘ g
    have hq : aeval x q=y := by
      rw [← hf,← modByMonic_add_div f g,map_add,map_mul,he,zero_mul,add_zero]
    have hd : q.natDegree<g.natDegree := natDegree_modByMonic_lt f hg hne
    choose b hb using fun i : Fin g.natDegree => coeff_digit hp h (q.coeff i.val)
    refine ⟨b,?_⟩
    rw [← hq,aeval_eq_sum_range' hd,← Fin.sum_univ_eq_sum_range]
    unfold ev
    apply Finset.sum_congr rfl
    intro i _
    rw [hb,zsmul_eq_mul]
  simpa only [Nat.card_fun,Nat.card_fin] using Nat.card_le_card_of_surjective _ hs

private theorem bezout {R : Type} [CommRing R] {d : ℤ} {p : ℕ}
    (hd : IsCoprime d (p:ℤ)) (hp : (p:R)=0) :
    ∃ a : ℤ, (a:R)*(d:R)=1 := by
  obtain ⟨a,b,hab⟩ := hd
  refine ⟨a,?_⟩
  have he := congrArg (Int.castRingHom R) hab
  simpa only [map_add,map_mul,Int.coe_castRingHom,Int.cast_natCast,Int.cast_one,
    hp,mul_zero,add_zero] using he

variable {K : Type} [Field K] [NumberField K]

private theorem lift_poly (θ : 𝓞 K) (P : PowerBasis ℚ K) (hp : P.gen=(θ:K))
    (d : ℤ) (hd : Algebra.discr ℚ P.basis=(d:ℚ)) (x : 𝓞 K) :
    ∃ f : ℤ[X], aeval θ f=(d:𝓞 K)*x := by
  have hint : IsIntegral ℤ P.gen := hp.symm ▸ θ.property
  have hh := Algebra.discr_mul_isIntegral_mem_adjoin ℚ (B:=P) hint x.property
  rw [hd,hp,Algebra.adjoin_singleton_eq_range_aeval] at hh
  obtain ⟨f,hf⟩ := hh
  refine ⟨f,?_⟩
  let φ := (algebraMap (𝓞 K) K).toIntAlgHom
  apply RingOfIntegers.ext
  change φ (aeval θ f)=φ ((d:𝓞 K)*x)
  rw [← aeval_algHom_apply,map_mul,map_intCast]
  rw [Algebra.smul_def,map_intCast] at hf
  exact hf

private theorem quotient_bound (θ : 𝓞 K) (P : PowerBasis ℚ K) (hp : P.gen=(θ:K))
    (d : ℤ) (hd : Algebra.discr ℚ P.basis=(d:ℚ)) {p : ℕ} (hpos : 0<p)
    (hcop : IsCoprime d (p:ℤ)) (B : Ideal (𝓞 K)) (hB : (p:𝓞 K) ∈ B)
    {g : ℤ[X]} (hg : g.Monic) (hne : g≠1) (he : aeval θ g∈B) :
    B.absNorm ≤ p^g.natDegree := by
  classical
  have hb : B≠⊥ := by
    intro h
    rw [h,Ideal.mem_bot] at hB
    exact Nat.cast_ne_zero.mpr hpos.ne' hB
  have := Ring.HasFiniteQuotients.finiteQuotient hb
  let φ := (Ideal.Quotient.mk B).toIntAlgHom
  have hf (t : 𝓞 K) : φ t=0 ↔ t∈B := Ideal.Quotient.eq_zero_iff_mem
  have hq : (p:𝓞 K ⧸ B)=0 := by rw [← map_natCast φ p];exact (hf _).mpr hB
  obtain ⟨a,ha⟩ := bezout hcop hq
  rw [Ideal.absNorm_eq_natCard]
  refine bounded_card hpos hq (φ θ) ?_ hg hne ?_
  · intro z
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨f,h⟩ := lift_poly θ P hp d hd x
    refine ⟨C a*f,?_⟩
    rw [map_mul,aeval_C,aeval_algHom_apply,h,map_mul,map_intCast,← mul_assoc,
      algebraMap_int_eq,Int.coe_castRingHom,ha,one_mul]
    rfl
  · rw [aeval_algHom_apply]
    exact (hf _).mpr he

private theorem equal_ideal (B J : Ideal (𝓞 K)) (hb : B≠⊥) (hj : J≠⊥)
    (hle : B≤J) (h : B.absNorm≤J.absNorm) : B=J := by
  classical
  have := Ring.HasFiniteQuotients.finiteQuotient hb
  have := Ring.HasFiniteQuotients.finiteQuotient hj
  let _ := Fintype.ofFinite (𝓞 K ⧸ B)
  let _ := Fintype.ofFinite (𝓞 K ⧸ J)
  have hs := Ideal.Quotient.factor_surjective hle
  rw [Ideal.absNorm_eq_natCard,Ideal.absNorm_eq_natCard,Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card] at h
  have hi := ((Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨hs,le_antisymm h (Fintype.card_le_of_surjective _ hs)⟩).1
  refine le_antisymm hle fun x hx => Ideal.Quotient.eq_zero_iff_mem.mp ?_
  apply hi
  rw [Ideal.Quotient.factor_mk,map_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hx

def Supported (A : ℤ) (J : Ideal (𝓞 K)) : Prop :=
  ∃ u : 𝓞 K, u≠0 ∧ u∈J ∧ ∀ z∈J, u∣(A:𝓞 K)*z

set_option maxHeartbeats 650000 in
theorem supported_of_monic (θ : 𝓞 K) (P : PowerBasis ℚ K) (hp : P.gen=(θ:K))
    (d : ℤ) (hd : Algebra.discr ℚ P.basis=(d:ℚ)) {p n : ℕ} (hpos : 0<p)
    (hcop : IsCoprime d (p:ℤ)) {A : ℤ} (ha : A≠0) (hA : IsCoprime A (p:ℤ))
    (J : Ideal (𝓞 K)) (hJ : J.absNorm=p^n) (hpJ : (p:𝓞 K)∈J)
    {g : ℤ[X]} (hg : g.Monic) (hne : g≠1) (hk : g.natDegree≤n)
    (u v : 𝓞 K) (hu : u∈J) (he : u*v=(p:𝓞 K)*(A:𝓞 K))
    (hv : (p:𝓞 K)∣aeval θ g*v) : Supported A J := by
  have hp' : (p:𝓞 K)≠0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hun : u≠0 := left_ne_zero_of_mul (he.trans_ne
    (mul_ne_zero hp' (Int.cast_ne_zero.mpr ha)))
  let B : Ideal (𝓞 K) := Ideal.span {u} ⊔ Ideal.span {(p:𝓞 K)}
  have huB : u∈B := Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
  have hpB : (p:𝓞 K)∈B := Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
  have hle : B≤J := sup_le ((Ideal.span_singleton_le_iff_mem J).mpr hu)
    ((Ideal.span_singleton_le_iff_mem J).mpr hpJ)
  have hgB : aeval θ g∈B := by
    obtain ⟨w,hw⟩ := hv
    have heq : aeval θ g*(A:𝓞 K)=u*w := by
      apply mul_left_cancel₀ hp'
      linear_combination -(aeval θ g)*he + u*hw
    let φ := Ideal.Quotient.mk B
    have hq : (p:𝓞 K ⧸ B)=0 := by
      rw [← map_natCast φ p]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hpB
    obtain ⟨a,h1⟩ := bezout hA hq
    have h2 := congrArg φ heq
    rw [map_mul,map_mul,map_intCast,
      show φ u=0 from Ideal.Quotient.eq_zero_iff_mem.mpr huB,zero_mul] at h2
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change φ (aeval θ g)=0
    rw [← mul_one (φ _),← h1,mul_left_comm,h2,mul_zero]
  have hn : B.absNorm≤J.absNorm := by
    rw [hJ]
    exact (quotient_bound θ P hp d hd hpos hcop B hpB hg hne hgB).trans
      (Nat.pow_le_pow_right hpos hk)
  have hb : B≠⊥ := by intro h;exact hp' (Ideal.mem_bot.mp (h ▸ hpB))
  have hj : J≠⊥ := by intro h;exact hp' (Ideal.mem_bot.mp (h ▸ hpJ))
  refine ⟨u,hun,hu,?_⟩
  rw [← equal_ideal B J hb hj hle hn]
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp hx
  obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton.mp hy
  refine ⟨(A:𝓞 K)*b+v*c,?_⟩
  linear_combination -c*he

end FctCubeSeven.Smooth

/-!
Coverage of every residue prime away from two, three and seven.
In each degree a product of supported candidates is certified divisible
by the Frobenius polynomial. The generator residue is killed by that
polynomial, so at least one of these candidates must vanish.
-/
namespace FctCubeSeven.Smooth
open C5.Octic C5.Octic.Row NumberField Polynomial

structure Config where
  f : Row
  A : ℤ
  bound : ℕ

abbrev Code := ℕ × ℕ × ℕ
abbrev Block := ℕ × List Code × List ℕ

def cost (r : Code) : ℕ := r.1 / 65536 + 1

def centered (p n : ℕ) : Row :=
  let w := digits p n
  let k : ℤ := p / 2
  ⟨w.a-k,w.b-k,w.c-k,w.d-k,w.e-k,w.f-k,w.g-k,w.h-k⟩

def first (r : Code) : Row := centered r.2.1 r.2.2
def second (r : Code) : Row := centered r.2.1 (r.2.2 / r.2.1^8)

noncomputable def test (p : ℕ) : ℕ → ℕ → ℤ[X]
  | 0,_ => 1
  | n+1,d => X*test p n (d / p)+C ((d % p : ℕ):ℤ)

theorem test_degree (p n d : ℕ) : (test p n d).Monic ∧ (test p n d).natDegree=n := by
  induction n generalizing d with
  | zero => simp [test]
  | succ n ih =>
    obtain ⟨hh,hd⟩ := ih (d / p)
    have he : (X*test p n (d / p)).natDegree=n+1 := by
      rw [natDegree_mul X_ne_zero hh.ne_zero,natDegree_X,hd,add_comm]
    have hl : degree (C ((d % p : ℕ):ℤ) : ℤ[X])<degree (X*test p n (d / p)) := by
      apply degree_lt_degree
      rw [natDegree_C,he]
      omega
    rw [test]
    exact ⟨(monic_X.mul hh).add_of_left hl,(natDegree_add_eq_left_of_degree_lt hl).trans he⟩

def testProduct (f v : Row) (p : ℕ) : ℕ → ℕ → Row
  | 0,_ => v
  | n+1,d => step f (d % p : ℕ) v (testProduct f v p n (d / p))

theorem test_value {R : Type} [CommRing R] {t : R} {f : Row}
    (h : t^8=value t f) (v : Row) (p n d : ℕ) :
    value t (testProduct f v p n d)=aeval t (test p n d)*value t v := by
  induction n generalizing d with
  | zero => rw [testProduct,test,map_one,one_mul]
  | succ n ih =>
    rw [testProduct,test,step_value h,ih,map_add,map_mul,aeval_X,aeval_C,algebraMap_int_eq,
      Int.coe_castRingHom]
    ring

def checkCode (C : Config) (p : ℕ) (r : Code) : Bool :=
  exactEq (product C.f (first r) (second r)) (scalar ((p:ℤ)*C.A)) &&
    exactEq (rem (testProduct C.f (second r) p (cost r) (r.1 % 65536)) p) (scalar 0)

def bases (C : Config) (p k : ℕ) : List Code → Row
  | [] => scalar 1
  | r :: rs =>
    if cost r ∣ k then rem (product C.f (first r) (bases C p k rs)) p
    else bases C p k rs

def residue (C : Config) (p k : ℕ) (rs : List Code) (w : ℕ) : Bool :=
  exactEq (rem (product C.f (sub (digits radix (powering p (modulus C.f) 15 (p^k))) point)
    (digits p w)) p) (bases C p k rs)

def allDegrees (C : Config) (p : ℕ) (rs : List Code) : ℕ → List ℕ → Bool
  | k, [] => decide (C.bound ≤ p^k)
  | k, w :: ws => residue C p k rs w && allDegrees C p rs (k+1) ws

def viaFactor (n : ℕ) : Bool :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151].any
    (fun d => decide (1 < d ∧ d < n ∧ d ∣ n))

private theorem not_prime_of_factor {n : ℕ} (h : viaFactor n = true) : ¬ n.Prime := by
  unfold viaFactor at h
  obtain ⟨d, -, hd⟩ := List.any_eq_true.mp h
  have h' : 1 < d ∧ d < n ∧ d ∣ n := of_decide_eq_true hd
  intro hp
  rcases hp.eq_one_or_self_of_dvd d h'.2.2 with h1|h1 <;> omega

def skip (a : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => ((a+n == 7) || viaFactor (a+n)) && skip a n

def pass (C : Config) (b : ℕ) : ℕ → List Block → Bool
  | a, [] => skip a (b-a)
  | a, (p,rs,ws) :: rest =>
    skip a (p-a) && rs.all (checkCode C p) && allDegrees C p rs 1 ws &&
      pass C b (p+1) rest

def Covered (C : Config) (a b : ℕ) : Prop :=
  ∀ p : ℕ, Nat.Prime p → p ≠ 7 → a ≤ p → p < b →
    ∃ rs : List Code, rs.all (checkCode C p) = true ∧ ∀ n : ℕ, 0 < n → p^n < C.bound →
      ∃ w : ℕ, residue C p n rs w = true

private theorem skip_ok (p : ℕ) (hp : p.Prime) (h7 : p ≠ 7) (a n : ℕ) (ha : a ≤ p)
    (h : skip a n = true) : a+n ≤ p := by
  induction n with
  | zero => exact ha
  | succ n ih =>
    rw [skip, Bool.and_eq_true] at h
    have hn := ih h.2
    have hh : a+n ≠ p := by
      intro he
      rw [he] at h
      simp only [beq_iff_eq,Bool.or_eq_true] at h
      exact not_prime_of_factor (h.1.resolve_left h7) hp
    omega

private theorem degrees_ok (C : Config) (p n : ℕ) (hp : p.Prime) (hn : p^n < C.bound)
    (rs : List Code) (k : ℕ) (hk : k ≤ n)
    (ws : List ℕ) (h : allDegrees C p rs k ws = true) :
    ∃ w : ℕ, residue C p n rs w = true := by
  induction ws generalizing k with
  | nil =>
    rw [allDegrees,decide_eq_true_eq] at h
    exact False.elim (hn.not_ge (h.trans (Nat.pow_le_pow_right hp.pos hk)))
  | cons w ws ih =>
    rw [allDegrees,Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hk with rfl|hlt
    · exact ⟨w,h.1⟩
    exact ih _ hlt h.2

theorem coverage (C : Config) (a b : ℕ) (blocks : List Block) (h : pass C b a blocks = true) : Covered C a b := by
  induction blocks generalizing a with
  | nil =>
    intro p hp h7 ha hb
    rw [pass] at h
    have := skip_ok p hp h7 a (b-a) ha h
    omega
  | cons r rest ih =>
    obtain ⟨q,rs,ws⟩ := r
    rw [pass,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at h
    intro p hp h7 ha hb
    have hq : q ≤ p := by
      have := skip_ok p hp h7 a (q-a) ha h.1.1.1
      omega
    rcases eq_or_lt_of_le hq with rfl|hlt
    · exact ⟨rs,h.1.1.2,fun n hn hpn => degrees_ok C _ n hp hpn rs 1 hn ws h.1.2⟩
    exact ih (q+1) h.2 p hp h7 hlt hb

theorem Covered.join {C : Config} {a b c : ℕ} (h : Covered C a b) (h' : Covered C b c) : Covered C a c := by
  intro p hp h7 ha hc
  rcases lt_or_ge p b with hb|hb
  · exact h p hp h7 ha hb
  exact h' p hp h7 hb hc

variable {K : Type} [Field K] [NumberField K]

theorem test_supported (θ : 𝓞 K) (P : PowerBasis ℚ K) (hp : P.gen=(θ:K))
    (d : ℤ) (hd : Algebra.discr ℚ P.basis=(d:ℚ))
    {C : Config} (ht : θ^8=value θ C.f) {p n : ℕ} (hpos : 0<p)
    (hcop : IsCoprime d (p:ℤ)) (ha : C.A≠0) (hA : IsCoprime C.A (p:ℤ))
    (J : Ideal (𝓞 K)) (hJ : J.absNorm=p^n) (hpJ : (p:𝓞 K)∈J)
    (r : Code) (hr : checkCode C p r=true) (hk : cost r≤n)
    (hzero : value θ (first r)∈J) : Supported C.A J := by
  rw [checkCode,Bool.and_eq_true] at hr
  obtain ⟨hm,hdeg⟩ := test_degree p (cost r) (r.1 % 65536)
  refine supported_of_monic θ P hp d hd hpos hcop ha hA J hJ hpJ hm
    (fun he => by rw [he,natDegree_one,cost] at hdeg;omega) (hdeg.trans_le hk)
    _ (value θ (second r)) hzero ?_ ?_
  · have hh := congrArg (value θ) (matched hr.1)
    rwa [product_value ht,value_scalar,Int.cast_mul,Int.cast_natCast] at hh
  · rw [← test_value ht]
    rw [value_quot θ p _,matched hr.2,value_scalar,Int.cast_zero,zero_add]
    exact dvd_mul_right _ _

set_option maxHeartbeats 1300000 in
theorem small_prime (θ : 𝓞 K) (P : PowerBasis ℚ K) (hp : P.gen=(θ:K))
    (d : ℤ) (hd : Algebra.discr ℚ P.basis=(d:ℚ))
    {C : Config} (ht : θ^8=value θ C.f) (hf : Within 65535 C.f)
    (ha : C.A≠0) (hbd : C.bound≤32768) (hproof : Covered C 5 C.bound)
    (J : Ideal (𝓞 K)) (hne : J ≠ ⊥) (hJ : J.IsPrime)
    (hb : Ideal.absNorm J < C.bound) (h42 : (42:𝓞 K)∉J)
    (hc : ∀ p : ℕ, p.Prime → 5≤p → p≠7 → IsCoprime d (p:ℤ) ∧ IsCoprime C.A (p:ℤ)) :
    Supported C.A J := by
  classical
  have hmax : J.IsMaximal := hJ.isMaximal hne
  let _ := Ideal.Quotient.field J
  have hfin := Ring.HasFiniteQuotients.finiteQuotient hne
  let _ := Fintype.ofFinite (𝓞 K ⧸ J)
  let g := Ideal.Quotient.mk J
  obtain ⟨p, hch, n, hpr, hq⟩ := FiniteField.card' (𝓞 K ⧸ J)
  have hN : J.absNorm = p ^ (n:ℕ) := by
    rwa [Ideal.absNorm_eq_natCard,Nat.card_eq_fintype_card]
  rw [hN] at hb
  have hb' : p < C.bound := lt_of_le_of_lt (Nat.le_self_pow n.pos.ne' p) hb
  have hpJ : (p:𝓞 K)∈J := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_natCast]
    exact CharP.cast_eq_zero _ p
  have hn : ¬ p ∣ 42 := by
    intro h
    have hh : (p:𝓞 K)∣42 := by
      obtain ⟨w,hw⟩ := h
      refine ⟨(w:𝓞 K),?_⟩
      simpa only [Nat.cast_mul,Nat.cast_ofNat] using congrArg (Nat.cast : ℕ → 𝓞 K) hw
    exact h42 (Ideal.mem_of_dvd J hh hpJ)
  have h7 : p≠7 := by intro h;exact hn (h ▸ (by decide : 7∣(42:ℕ)))
  have h5 : 5≤p := by
    by_contra! h
    have h2 := hpr.two_le
    interval_cases p
    · exact hn (by decide)
    · exact hn (by decide)
    · exact (by decide : ¬Nat.Prime 4) hpr
  obtain ⟨hd',hA⟩ := hc p hpr h5 h7
  obtain ⟨rs,hh,hall⟩ := hproof p hpr h7 h5 hb'
  obtain ⟨w,hw⟩ := hall n n.pos hb
  have ht' : (g θ)^8=value (g θ) C.f := by rw [← value_map,← ht,map_pow]
  have hzero : value (g θ) (bases C p n rs)=0 := by
    unfold residue at hw
    have h := congrArg (value (g θ)) (matched hw)
    rw [value_rem,product_value ht',value_sub,value_point,
      power_value p hpr.one_lt (by omega) hf ht' 15 _ (by omega),← hq,
      FiniteField.pow_card,sub_self,zero_mul] at h
    exact h.symm
  clear hall hw
  induction rs with
  | nil =>
    rw [bases,value_scalar,Int.cast_one] at hzero
    exact absurd hzero one_ne_zero
  | cons r rs ih =>
    rw [List.all_cons,Bool.and_eq_true] at hh
    rw [bases] at hzero
    split at hzero
    · rename_i hk
      rw [value_rem,product_value ht',mul_eq_zero] at hzero
      rcases hzero with hzero|hzero
      · refine test_supported θ P hp d hd ht hpr.pos hd' ha hA J hN hpJ r hh.1
          (Nat.le_of_dvd n.pos hk) ?_
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        rw [value_map]
        exact hzero
      exact ih hh.2 hzero
    exact ih hh.2 hzero

end FctCubeSeven.Smooth

/-!
Exact certificates for primitive elements, integral lattices and norms
in the octic algebras of Poonen, Schaefer and Stoll. A normalization
is accepted by evaluating a monic equation in reduced coordinates. A
second evaluation recovers the original generator and proves that the
same equation is minimal, hence determines the norm.
-/
noncomputable section
namespace FctCubeSeven.Smooth
open C5.Octic C5.Octic.Row NumberField Polynomial

def form (R : Type) [CommRing R] (f : Row) : R[X] :=
  X^8-value X f

theorem form_monic (R : Type) [CommRing R] (f : Row) : (form R f).Monic := by
  unfold form value
  monicity!

theorem form_degree (R : Type) [CommRing R] [Nontrivial R] (f : Row) :
    (form R f).natDegree=8 := by
  unfold form value
  compute_degree!

theorem form_eval {R K : Type} [CommRing R] [CommRing K] [Algebra R K] (t : K) (f : Row) :
    aeval t (form R f)=t^8-value t f := by
  simp only [form,value,map_add,map_sub,map_mul,map_pow,map_intCast,aeval_X]

def xstep (f u : Row) (c : ℤ) (v : Row) : Row :=
  sub (product f u v) (scalar (-c))

def collect (f u c : Row) (a : ℤ) : Row :=
  xstep f u c.a (xstep f u c.b (xstep f u c.c (xstep f u c.d
    (xstep f u c.e (xstep f u c.f (xstep f u c.g (xstep f u c.h (scalar a))))))))

def by_degree (d : ℤ) (c : Row) : Row :=
  ⟨d^8*c.a,d^7*c.b,d^6*c.c,d^5*c.d,d^4*c.e,d^3*c.f,d^2*c.g,d*c.h⟩

def IntegralData (f u : Row) (d : ℤ) (c : Row) : Bool :=
  d != 0 && exactEq (collect f u (by_degree d c) (-1)) (scalar 0)

def Recover (f u : Row) (d : ℤ) (r : Row) (b : ℤ) : Bool :=
  b != 0 && exactEq (collect f u (by_degree d r) 0) ⟨0,d^8*b,0,0,0,0,0,0⟩

section Norm
variable {K : Type} [Field K] [CharZero K] {t : K} {f u c r : Row} {d b : ℤ}

omit [CharZero K] in
theorem collect_eq (ht : t^8=value t f) (u c : Row) (a : ℤ) :
    value t (collect f u c a)=value (value t u) c+(a:K)*(value t u)^8 := by
  unfold collect xstep
  simp only [value_sub,product_value ht,value_scalar,Int.cast_neg,sub_neg_eq_add]
  generalize value t u = z
  unfold value
  ring

theorem scale_eq (x : K) (hd : d≠0) (c : Row) :
    value x (by_degree d c)=(d:K)^8*value (x/(d:K)) c := by
  have hd' : (d:K) ≠ 0 := by exact_mod_cast hd
  simp only [by_degree,value,Int.cast_pow,Int.cast_mul]
  field_simp

theorem root_eq (ht : t^8=value t f) (h : IntegralData f u d c=true) :
    (value t u/(d:K))^8=value (value t u/(d:K)) c := by
  obtain ⟨hd,hc⟩ := Bool.and_eq_true_iff.mp h
  have hd0 : d≠0 := by simpa using hd
  have hd' : (d:K) ≠ 0 := by exact_mod_cast hd0
  have he := congrArg (value t) (matched hc)
  rw [collect_eq ht,scale_eq _ hd0,value_scalar,Int.cast_zero,Int.cast_neg,Int.cast_one] at he
  rw [div_pow,div_eq_iff (pow_ne_zero _ hd')]
  linear_combination -he

theorem integral (ht : t^8=value t f) (h : IntegralData f u d c=true) :
    IsIntegral ℤ (value t u/(d:K)) :=
  ⟨form ℤ c,form_monic _ _,by
    change aeval (value t u/(d:K)) (form ℤ c)=0
    rw [form_eval,root_eq ht h,sub_self]⟩

theorem recover_eq (ht : t^8=value t f) (hd : d≠0) (h : Recover f u d r b=true) :
    value (value t u/(d:K)) r/(b:K)=t := by
  obtain ⟨hb,hc⟩ := Bool.and_eq_true_iff.mp h
  have hb0 : b≠0 := by simpa using hb
  have hb' : (b:K) ≠ 0 := by exact_mod_cast hb0
  have hd' : (d:K) ≠ 0 := by exact_mod_cast hd
  have he := congrArg (value t) (matched hc)
  rw [collect_eq ht,scale_eq _ hd,Int.cast_zero,zero_mul,add_zero,
    show value t ⟨0,d^8*b,0,0,0,0,0,0⟩=(d:K)^8*(b:K)*t by simp [value]] at he
  rw [div_eq_iff hb']
  apply mul_left_cancel₀ (pow_ne_zero 8 hd')
  rw [he]
  ring

theorem minimal_eq (P : PowerBasis ℚ K) (hd : P.dim=8) (ht : P.gen^8=value P.gen f) :
    minpoly ℚ P.gen=form ℚ f := by
  symm
  apply eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic P.isIntegral_gen) (form_monic _ _)
  · apply minpoly.dvd
    rw [form_eval,ht,sub_self]
  · rw [P.natDegree_minpoly,form_degree,hd]

theorem recovery (P : PowerBasis ℚ K) (hp : P.gen=t) (hd : P.dim=8)
    (ht : t^8=value t f) (hd' : d≠0) (h : Recover f u d r b=true) :
    ∃ Q : PowerBasis ℚ K, Q.gen=value t u/(d:K) ∧ Q.dim=8 := by
  let z := value t u/(d:K)
  have hz : Algebra.adjoin ℚ ({z} : Set K)=⊤ := by
    apply top_unique
    rw [← P.adjoin_gen_eq_top,hp]
    apply Algebra.adjoin_le
    intro x hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    rw [← recover_eq ht hd' h]
    have hm : aeval z (value (X:ℚ[X]) r * C (b:ℚ)⁻¹) = value z r/(b:K) := by
      simp [value,div_eq_mul_inv]
    rw [← hm]
    exact aeval_mem_adjoin_singleton _ _
  let : FiniteDimensional ℚ K := P.basis.finiteDimensional_of_finite
  let Q := PowerBasis.ofAdjoinEqTop (IsIntegral.of_finite ℚ z) hz
  exact ⟨Q,rfl,Q.finrank.symm.trans (P.finrank.trans hd)⟩

theorem norm_eq (P : PowerBasis ℚ K) (hp : P.gen=t) (hd : P.dim=8)
    (ht : t^8=value t f) (h : IntegralData f u d c=true) (hr : Recover f u d r b=true) :
    Algebra.norm ℚ (value t u/(d:K))= -(c.a:ℚ) := by
  have hd0 : d≠0 := by simpa using (Bool.and_eq_true_iff.mp h).1
  obtain ⟨Q,hQ,h8⟩ := recovery P hp hd ht hd0 hr
  have he := root_eq ht h
  rw [← hQ] at he ⊢
  rw [Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly,minimal_eq Q h8 he,h8,
    Polynomial.coeff_zero_eq_eval_zero]
  norm_num [form,value]

end Norm

def deriv (f : Row) : Row := ⟨-f.b,-2*f.c,-3*f.d,-4*f.e,-5*f.f,-6*f.g,-7*f.h,8⟩

theorem deriv_eval {K : Type} [Field K] [CharZero K] (t : K) (f : Row) :
    aeval t (form ℚ f).derivative=value t (deriv f) := by
  simp only [form,deriv,value,derivative_sub,derivative_add,derivative_intCast,
    derivative_intCast_mul,derivative_pow,derivative_X]
  norm_num
  ring

theorem disc_eq {K : Type} [Field K] [NumberField K] {t : K} {f c r : Row} {b : ℤ}
    (P : PowerBasis ℚ K) (hp : P.gen=t) (hd : P.dim=8)
    (ht : t^8=value t f) (h : IntegralData f (deriv f) 1 c=true)
    (hr : Recover f (deriv f) 1 r b=true) :
    Algebra.discr ℚ P.basis= -(c.a:ℚ) := by
  have hh := norm_eq P hp hd ht h hr
  rw [Int.cast_one,div_one] at hh
  rw [Algebra.discr_powerBasis_eq_norm ℚ P,minimal_eq P hd
    (show P.gen^8=value P.gen f by rw [hp,ht]),P.finrank.trans hd,deriv_eval,hp,hh]
  norm_num

end FctCubeSeven.Smooth
end

/-!
The class group away from two, three, seven. This argument does not
assume that the full ring of integers is principal. A small representative
of each class supplies an inverse supported entirely on those primes.
-/
namespace FctCubeSeven.Smooth
open NumberField NumberField.InfinitePlace IsDedekindDomain UniqueFactorizationMonoid
open scoped nonZeroDivisors

section General
variable {R : Type} [CommRing R] [IsDedekindDomain R]

def Absorbed (s : R) (I : Ideal R) : Prop :=
  ∃ (m : ℕ) (u : R), u≠0 ∧ u∈I ∧ ∀ x∈I, u∣s^m*x

private theorem absorbed_mul {s : R} {I J : Ideal R} (h : Absorbed s I)
    (k : Absorbed s J) : Absorbed s (I*J) := by
  obtain ⟨m,u,hu,hu',hi⟩ := h
  obtain ⟨n,v,hv,hv',hj⟩ := k
  refine ⟨m+n,u*v,mul_ne_zero hu hv,Ideal.mul_mem_mul hu' hv',?_⟩
  intro z hz
  refine Submodule.mul_induction_on (C:=fun z : R => u*v∣s^(m+n)*z) hz ?_ ?_
  · intro x hx y hy
    rw [pow_add,mul_mul_mul_comm]
    exact mul_dvd_mul (hi x hx) (hj y hy)
  · intro x y h₁ h₂
    rw [mul_add]
    exact dvd_add h₁ h₂

private theorem absorbed_prod {s : R} (A : Multiset (Ideal R))
    (h : ∀ J∈A, Absorbed s J) : Absorbed s A.prod := by
  induction A using Multiset.induction_on with
  | empty => exact ⟨0,1,one_ne_zero,by simp,fun x _ => one_dvd _⟩
  | cons a A ih =>
    rw [Multiset.prod_cons]
    exact absorbed_mul (h a (Multiset.mem_cons_self _ _))
      (ih fun J hJ => h J (Multiset.mem_cons_of_mem hJ))

private theorem support_representative {s : R} {I J : (Ideal R)⁰}
    (hc : ClassGroup.mk0 J=ClassGroup.mk0 I)
    (hj : Absorbed s (J:Ideal R)) :
    ∃ (m : ℕ) (A : Ideal R) (u : R), u≠0 ∧ (I:Ideal R)*A=Ideal.span {u} ∧
      A∣Ideal.span {s}^m := by
  obtain ⟨m,v,hv,hvj,hv'⟩ := hj
  obtain ⟨A,hA⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem J.val).mpr hvj)
  have hne : Ideal.span {v} ≠ (0:Ideal R) := by simpa using hv
  have ha : A≠0 := right_ne_zero_of_mul (hA.symm.trans_ne hne)
  let B : (Ideal R)⁰ := ⟨A,mem_nonZeroDivisors_iff_ne_zero.mpr ha⟩
  have hm : ClassGroup.mk0 (J*B)=1 := by
    apply (ClassGroup.mk0_eq_one_iff (J*B).2).mpr
    change Submodule.IsPrincipal (J.val*A)
    rw [← hA]
    exact inferInstance
  rw [map_mul,hc,← map_mul] at hm
  have hI := (ClassGroup.mk0_eq_one_iff (I*B).2).mp hm
  obtain ⟨u,hu⟩ := hI.principal
  change I.val*A=Ideal.span {u} at hu
  refine ⟨m,A,u,?_,hu,?_⟩
  · have h : Ideal.span {u} ≠ (0:Ideal R) := hu.symm.trans_ne
      (mul_ne_zero (nonZeroDivisors.coe_ne_zero I) ha)
    simpa using h
  apply (mul_dvd_mul_iff_left (nonZeroDivisors.coe_ne_zero J)).mp
  rw [← hA,Ideal.span_singleton_pow,mul_comm]
  apply Ideal.dvd_iff_le.mpr
  rw [Ideal.span_singleton_mul_le_iff]
  intro z hz
  exact Ideal.mem_span_singleton.mpr (hv' z hz)

private theorem half_multiset {α : Type} [DecidableEq α] (a : Multiset α)
    (h : ∀ x∈a, Even (a.count x)) : ∃ b : Multiset α, a=b+b := by
  let b := a.toFinset.val.bind fun x => Multiset.replicate (a.count x/2) x
  have hc (x : α) : b.count x=a.count x / 2 := by
    unfold b
    rw [Multiset.count_bind]
    change ∑ y∈a.toFinset, Multiset.count x (Multiset.replicate (a.count y/2) y) = _
    simp only [Multiset.count_replicate]
    rw [Finset.sum_ite_eq']
    by_cases hx : x∈a
    · simp [hx]
    · simp [hx]
  refine ⟨b,Multiset.ext.mpr fun x => ?_⟩
  rw [Multiset.count_add,hc]
  by_cases hx : x∈a
  · obtain ⟨n,hn⟩ := h x hx
    omega
  · rw [Multiset.count_eq_zero_of_notMem hx]

private theorem prod_dvd {s : R} (a : Multiset (Ideal R)) (ha : ∀ P∈a, s∈P) :
    a.prod∣Ideal.span {s}^a.card := by
  induction a using Multiset.induction_on with
  | empty => simp
  | cons Q a ih =>
    rw [Multiset.prod_cons,Multiset.card_cons,pow_succ']
    exact mul_dvd_mul (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem Q).mpr
      (ha Q (Multiset.mem_cons_self _ _)))) (ih fun P hP => ha P (Multiset.mem_cons_of_mem hP))

private theorem split_ideals {s : R} {I : Ideal R} (hi : I≠0)
    (h : ∀ P : Ideal R, Prime P → s∉P → Even (multiplicity P I)) :
    ∃ (J B : Ideal R) (m : ℕ), I=J^2*B ∧ B∣Ideal.span {s}^m := by
  classical
  let D := normalizedFactors I
  let V := D.filter (fun P => s∉P)
  let U := D.filter (fun P => s∈P)
  have he (P : Ideal R) (hp : P∈V) : Even (V.count P) := by
    obtain ⟨hP,hp'⟩ := Multiset.mem_filter.mp hp
    have hh := prime_of_normalized_factor P hP
    have hh' := h P hh hp'
    rw [multiplicity_eq_count_normalizedFactors hh.irreducible,normalize_eq] at hh'
    rw [show V = D.filter (fun P => s∉P) from rfl,Multiset.count_filter_of_pos (p:=fun Q=>s∉Q) (a:=P) hp']
    exact hh'
  obtain ⟨b,hb⟩ := half_multiset V he
  have hd : U+V=D := Multiset.filter_add_not _ _
  refine ⟨b.prod,U.prod,U.card,?_,prod_dvd U (fun _ hx => (Multiset.mem_filter.mp hx).2)⟩
  calc
    I = D.prod := (Ideal.prod_normalizedFactors_eq_self hi).symm
    _ = b.prod^2*U.prod := by rw [← hd,hb,Multiset.prod_add,Multiset.prod_add,pow_two,mul_comm]

end General

variable {K : Type} [Field K] [NumberField K]

def SmallClass (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ I : (Ideal (𝓞 K))⁰, ∃ (m : ℕ) (A : Ideal (𝓞 K)) (u : 𝓞 K),
    u≠0 ∧ I.val*A=Ideal.span {u} ∧ A∣Ideal.span {(42:𝓞 K)}^m

open Real in
theorem small_class {b : ℕ}
    (hM : (4 / π) ^ nrComplexPlaces K * ((Nat.factorial (Module.finrank ℚ K) : ℝ) /
      (Module.finrank ℚ K) ^ (Module.finrank ℚ K) * √|NumberField.discr K|) < b)
    {A : ℤ} {n : ℕ} (hA : A∣42^n)
    (h : ∀ J : Ideal (𝓞 K), J≠⊥ → J.IsPrime → J.absNorm<b →
      (42:𝓞 K)∉J → Supported A J) : SmallClass K := by
  classical
  intro I
  obtain ⟨D,hd,hD⟩ := exists_ideal_in_class_of_norm_le (ClassGroup.mk0 I)
  apply support_representative hd
  have hb : D.val.absNorm < b := by exact_mod_cast lt_of_le_of_lt hD hM
  rw [← Ideal.prod_normalizedFactors_eq_self (nonZeroDivisors.coe_ne_zero D)]
  apply absorbed_prod
  intro J hJ
  obtain ⟨hpr,hle⟩ := (Ideal.mem_normalizedFactors_iff (nonZeroDivisors.coe_ne_zero D)).mp hJ
  have hn : J≠⊥ := by
    intro hzero
    rw [hzero] at hle
    exact nonZeroDivisors.coe_ne_zero D (bot_unique hle)
  have h' := Nat.le_of_dvd (Ideal.absNorm_pos_of_nonZeroDivisors D)
    (Ideal.absNorm_dvd_absNorm_of_le hle)
  by_cases hs : (42:𝓞 K)∈J
  · exact ⟨1,42,by norm_num,hs,fun x _ => by rw [pow_one];exact dvd_mul_right _ _⟩
  obtain ⟨v,hv,hvj,hu⟩ := h J hn hpr (lt_of_le_of_lt h' hb) hs
  have ha := map_dvd (Int.castRingHom (𝓞 K)) hA
  rw [map_pow,map_ofNat] at ha
  exact ⟨n,v,hv,hvj,fun z hz => (hu z hz).trans (mul_dvd_mul_right ha z)⟩

open scoped Classical

private theorem clear_ideal {R : Type} [CommRing R] [IsDedekindDomain R]
    {s a t : R} (ht : t≠0) {J U V : Ideal R} {m n : ℕ}
    (ha : Ideal.span {a}=J^2*V) (hv : V∣Ideal.span {s}^m)
    (hw : J*U=Ideal.span {t}) (hu : U∣Ideal.span {s}^n) :
    ∃ y : R, a*(s^n)^2=t^2*y ∧ y∣s^(m+2*n) := by
  obtain ⟨C,hc⟩ := hu
  have h : Ideal.span {a*(s^n)^2}=Ideal.span {t^2}*(V*C^2) := by
    rw [← Ideal.span_singleton_mul_span_singleton,← Ideal.span_singleton_pow,
      ← Ideal.span_singleton_pow,← Ideal.span_singleton_pow,ha,hc,← hw]
    ring
  have hd : t^2∣a*(s^n)^2 := by
    rw [← Ideal.span_singleton_dvd_span_singleton_iff_dvd,h]
    exact dvd_mul_right _ _
  obtain ⟨y,hy⟩ := hd
  refine ⟨y,hy,?_⟩
  rw [hy,← Ideal.span_singleton_mul_span_singleton] at h
  have h1 := mul_left_cancel₀ (by simpa using pow_ne_zero 2 ht :
    Ideal.span {t^2} ≠ (0:Ideal R)) h
  rw [← Ideal.span_singleton_dvd_span_singleton_iff_dvd,h1,← Ideal.span_singleton_pow,pow_add,
    mul_comm 2 n,pow_mul,hc]
  exact mul_dvd_mul hv (pow_dvd_pow_of_dvd (dvd_mul_left _ _) _)

private theorem parity {n : ℕ}
    (h : IsSquare (WithZero.exp (-(n:ℤ)))) : Even n := by
  obtain ⟨z,hz⟩ := h
  have hn : z ≠ 0 := by intro he;rw [he,zero_mul] at hz;exact WithZero.exp_ne_zero hz
  have hl := congrArg WithZero.log hz
  rw [WithZero.log_exp,WithZero.log_mul hn hn] at hl
  exact ⟨(-WithZero.log z).toNat,by omega⟩


private theorem integral_absorb (hK : SmallClass K)
    (a : 𝓞 K) (ha : a≠0)
    (hv : ∀ v : HeightOneSpectrum (𝓞 K), (42:𝓞 K)∉v.asIdeal →
      IsSquare (v.valuation K (a:K))) :
    ∃ (u : 𝓞 K) (m n : ℕ) (z : 𝓞 K),
      a*((42:𝓞 K)^n)^2=z^2*u ∧ u∣42^m := by
  have h0 : Ideal.span {a} ≠ (0:Ideal (𝓞 K)) := by simpa using ha
  have he (P : Ideal (𝓞 K)) (hp : Prime P) (hs : (42:𝓞 K)∉P) :
      Even (multiplicity P (Ideal.span {a})) := by
    let v : HeightOneSpectrum (𝓞 K) :=
      ⟨P,(Ideal.prime_iff_isPrime hp.ne_zero).mp hp,hp.ne_zero⟩
    have hh := hv v hs
    change IsSquare (v.valuation K (algebraMap (𝓞 K) K a)) at hh
    rw [v.valuation_of_algebraMap,v.intValuation_eq_exp_neg_multiplicity ha] at hh
    exact parity hh
  obtain ⟨J,V,m,hj,hV⟩ := split_ideals h0 he
  have hJ : J≠0 := by
    intro h
    rw [h,zero_pow (by decide : (2:ℕ)≠0),zero_mul] at hj
    exact h0 hj
  obtain ⟨n,U,t,ht,hu,hU⟩ := hK ⟨J,mem_nonZeroDivisors_iff_ne_zero.mpr hJ⟩
  obtain ⟨u,hh,hdiv⟩ := clear_ideal ht hj hV hu hU
  exact ⟨u,m+2*n,n,t,hh,hdiv⟩

theorem extract_unit (hK : SmallClass K) (x : K) (hx : x≠0)
    (hv : ∀ v : HeightOneSpectrum (𝓞 K), (42:𝓞 K)∉v.asIdeal →
      IsSquare (v.valuation K x)) :
    ∃ (u : 𝓞 K) (m : ℕ) (z : K), x=(u:K)*z^2 ∧ u∣42^m := by
  obtain ⟨a,b,-,hab⟩ := IsFractionRing.div_surjective (𝓞 K) x
  have hb : (b:K) ≠ 0 := (div_ne_zero_iff.mp (ne_of_eq_of_ne hab hx)).2
  have he : ((a*b:𝓞 K):K) = x*(b:K)^2 := by
    rw [← hab]
    change (a:K)*(b:K)=(a:K)/(b:K)*(b:K)^2
    field_simp
  have ha : a*b ≠ 0 := by
    intro h
    rw [h] at he
    exact (mul_ne_zero hx (pow_ne_zero 2 hb)) he.symm
  obtain ⟨u,m,n,t,hu,hdiv⟩ := integral_absorb hK (a*b) ha (fun v hv' => by
    rw [he,map_mul,map_pow]
    exact (hv v hv').mul (IsSquare.sq _))
  refine ⟨u,m,(t:K)/((b:K)*42^n),?_,hdiv⟩
  have hh := congrArg (algebraMap (𝓞 K) K) hu
  rw [map_mul,map_pow,map_pow,map_ofNat,map_mul _ (t^2),map_pow _ t] at hh
  change ((a*b:𝓞 K):K)*((42:K)^n)^2=(t:K)^2*(u:K) at hh
  rw [he] at hh
  field_simp
  linear_combination hh

end FctCubeSeven.Smooth

/-!
Poonen, Schaefer and Stoll, Table of the fields for curves seven
through ten. Irreducibility is certified by excluding the seven
smaller degrees with inverse Frobenius remainders.
-/
namespace FctCubeSeven.Smooth
open C5.Octic C5.Octic.Row NumberField Polynomial

def original : Fin 4 → Row :=
  ![⟨-529,-548,-196,182,217,98,14,-2⟩, ⟨-21,-24,224,-336,210,-56,0,0⟩,
    ⟨11,-16,-112,-182,-119,-14,14,2⟩,⟨12,24,-112,84,0,-14,0,3⟩]

private def aux (i : Fin 4) : ℕ := if i=0 then 31 else 5
private def inverse : Fin 4 → Fin 7 → ℕ :=
  ![![743599926897,297132553883,666665125288,804128034688,691710970652,
      431900466431,162111712946],
    ![316637,177214,386313,316808,50471,373873,172119],
    ![175114,294314,251218,78984,147660,367846,259968],
    ![121530,264237,27481,306426,288670,219364,205996]]

private def unitCheck (f : Row) (p n w : ℕ) : Bool :=
  exactEq (rem (product f (sub (digits radix (powering p (modulus f) 36 (p^n))) point)
    (digits p w)) p) (scalar 1)

private theorem checks (i : Fin 4) (n : Fin 7) :
    unitCheck (original i) (aux i) (n.val+1) (inverse i n)=true := by
  revert i n
  decide +kernel

private theorem degree_eight (i : Fin 4) (L : Type) [Field L] [CharP L (aux i)]
    (x : L) (hx : x^8=value x (original i)) (n : ℕ) (hn : 0<n) (hx' : x^(aux i^n)=x) :
    8≤n := by
  by_contra! h
  have hp : 1<aux i := by unfold aux;split <;> decide
  have hl : aux i<65536 := by unfold aux;split <;> decide
  have hb : aux i^n < 2^36 := by
    have hm : aux i^n ≤ 31^7 := (Nat.pow_le_pow_left
      (by unfold aux;split <;> decide : aux i≤31) n).trans
        (Nat.pow_le_pow_right (by decide) (by omega))
    exact lt_of_le_of_lt hm (by decide)
  have hf : Within 65535 (original i) := by unfold Within;fin_cases i <;> decide
  have hh := checks i ⟨n-1,by omega⟩
  dsimp only [unitCheck] at hh
  rw [Nat.sub_add_cancel (by omega : 1≤n)] at hh
  have he := congrArg (value x) (matched hh)
  rw [value_rem,product_value hx,value_sub,power_value _ hp hl hf hx _ _ hb,value_point,
    hx',sub_self,zero_mul,value_scalar,Int.cast_one] at he
  exact zero_ne_one he

theorem irreducible_form (i : Fin 4) : Irreducible (form ℚ (original i)) := by
  let p := aux i
  have : Fact p.Prime := ⟨by unfold p aux;split <;> decide⟩
  have map_form {R : Type} [CommRing R] :
      (form ℤ (original i)).map (Int.castRingHom R) = form R (original i) := by
    simp only [form,value,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_add,
      Polynomial.map_mul,Polynomial.map_X,Polynomial.map_intCast]
  rw [← map_form,← IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    (form_monic ℤ _).isPrimitive]
  apply (form_monic ℤ _).irreducible_of_irreducible_map (Int.castRingHom (ZMod p))
  rw [map_form]
  obtain ⟨a,hai,ha⟩ := exists_irreducible_of_natDegree_pos
    (show 0<(form (ZMod p) (original i)).natDegree by rw [form_degree];decide)
  have : Fact (Irreducible a) := ⟨hai⟩
  refine (associated_of_dvd_of_natDegree_le ha (form_monic _ _).ne_zero ?_).irreducible hai
  rw [form_degree]
  let x := AdjoinRoot.root a
  have : CharP (AdjoinRoot a) (aux i) :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (AdjoinRoot a)).injective p
  refine degree_eight i (AdjoinRoot a) x ?_ _ (Irreducible.natDegree_pos hai) ?_
  · apply sub_eq_zero.mp
    rw [← form_eval (R:=ZMod p),AdjoinRoot.aeval_eq,AdjoinRoot.mk_eq_zero]
    exact ha
  · apply sub_eq_zero.mp
    simpa only [map_sub,map_pow,aeval_X,Nat.card_eq_fintype_card,ZMod.card] using
      (show aeval x (X^(Nat.card (ZMod p)^a.natDegree)-X : (ZMod p)[X])=0 by
        rw [AdjoinRoot.aeval_eq,AdjoinRoot.mk_eq_zero]
        exact hai.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp dvd_rfl)

private theorem exists_generator {R : Prop} {K : Type} [Field K] [NumberField K]
    (i : Fin 4) (P : PowerBasis ℚ K) (he : P.gen^8=value P.gen (original i)) (hd : P.dim=8)
    (h : ∀ θ : 𝓞 K, θ^8=value θ (original i) →
      ∀ P : PowerBasis ℚ K, P.gen=(θ:K) → P.dim=8 → R) : R := by
  have hi : IsIntegral ℤ P.gen :=
    ⟨form ℤ (original i),form_monic _ _,by
      change aeval P.gen (form ℤ (original i))=0
      rw [form_eval,he,sub_self]⟩
  let θ : 𝓞 K := ⟨P.gen,hi⟩
  have ht : θ^8=value θ (original i) := by
    apply IsFractionRing.injective (𝓞 K) K
    rw [map_pow,value_map]
    exact he
  exact h θ ht P rfl hd

theorem with_field {R : Prop} (i : Fin 4)
    (h : ∀ {K : Type} [Field K] [NumberField K], ∀ θ : 𝓞 K, θ^8=value θ (original i) →
      ∀ P : PowerBasis ℚ K, P.gen=(θ:K) → P.dim=8 → R) : R := by
  let f := form ℚ (original i)
  have hf : Fact (Irreducible f) := ⟨irreducible_form i⟩
  let P := AdjoinRoot.powerBasis hf.out.ne_zero
  have he : P.gen^8=value P.gen (original i) := by
    apply sub_eq_zero.mp
    rw [← form_eval (R:=ℚ)]
    exact (AdjoinRoot.aeval_eq f).trans (AdjoinRoot.mk_self)
  exact exists_generator (K:=AdjoinRoot f) i P he (form_degree ℚ _) h

end FctCubeSeven.Smooth

/-!
A triangular integral lattice for each of the last four octics in
Poonen, Schaefer and Stoll. PARI GP was used to find a second generator
when needed, the Hermite normal forms and their monic equations. All
claims about these data are checked by substitution. In particular no
assertion that the displayed lattices are maximal is needed.
-/
noncomputable section
namespace FctCubeSeven.Smooth
open C5.Octic C5.Octic.Row NumberField Polynomial Module

structure Datum where
  num : Row
  den : ℤ
  rel : Row
  back : Row
  fac : ℤ

structure LatticeItem where
  num : Row
  den : ℤ
  rel : Row

def cfg : Fin 4 → Config :=
  ![⟨⟨3023,-2084,-490,896,-35,-112,14,4⟩,314928,23337⟩,
    ⟨⟨-21,-24,224,-336,210,-56,0,0⟩,15552,23337⟩,
    ⟨⟨59,86,14,-98,-98,-14,14,2⟩,47628,23337⟩,
    ⟨⟨12,24,-112,84,0,-14,0,3⟩,47628,2918⟩]

def genData : Fin 4 → Datum :=
  ![⟨⟨273249,218855,40355,-110054,-70168,-13496,1463,737⟩,37317,⟨3023,-2084,-490,896,-35,-112,14,4⟩,⟨560,-917,255,222,-93,-6,7,-1⟩,108⟩,
    ⟨⟨0,1,0,0,0,0,0,0⟩,1,⟨-21,-24,224,-336,210,-56,0,0⟩,⟨0,1,0,0,0,0,0,0⟩,1⟩,
    ⟨⟨-21,-815,-720,122,55,-42,14,-2⟩,127,⟨59,86,14,-98,-98,-14,14,2⟩,⟨226,-217,-357,77,28,-21,7,-1⟩,126⟩,
    ⟨⟨0,1,0,0,0,0,0,0⟩,1,⟨12,24,-112,84,0,-14,0,3⟩,⟨0,1,0,0,0,0,0,0⟩,1⟩]

def discData : Fin 4 → Datum :=
  ![⟨⟨2084,980,-2688,140,560,-84,-28,8⟩,1,⟨25602732994017925091932766208,0,-34841614129512494137344,92173582353207656448,-12700284164628480,8959636094976,-3142685952,93312⟩,⟨-18733483325720311862162080923648,29371273320618737840553984,-3802764498249175360118784,1143565491447282548736,-135778202633195136,68340532734432,-2075037750,22583⟩,6828117940782036262260502953984⟩,
    ⟨⟨24,-448,1008,-840,280,0,0,8⟩,1,⟨609040548892779900567552,0,1577651333661852696576,-13087153287088570368,63912955713159168,-212245462646784,-11771139072,-283392⟩,⟨319198298256443212276405365980536729302466560,2727018229548230181316032604353942427533312,-38291972862481772086453414319462711033856,160780874601100674114571598564392304640,-521955700916422823152334723824607232,-28953981854606398038903917534976,-697175679453412866797409840,-2460174057155493709343⟩,398667779258538429621871731242791725051150336⟩,
    ⟨⟨-86,-28,294,392,70,-84,-14,8⟩,1,⟨22487300841340403712,0,16761131684462592,3515790700412928,-56701175150592,354086111232,-529877376,-46368⟩,⟨-22869905433181305495212350753210368,-71363738861013050447517852696576,-7766129186022185126918364672000,136284247143490112787699790848,-973628981164132136162952192,1534703354352497012229504,134015875494232684260,2888286877589387⟩,13729898236067069668206215464747008⟩,
    ⟨⟨-24,224,-252,0,70,0,-21,8⟩,1,⟨7115122531830362112,0,11876464291603968,-860768001967104,-10183722179904,14870795184,-16035936,6237⟩,⟨55472398582609917081582655216008794112,-108086105488855238064442773868008960,-36770148714093136771327318003997952,-271472385136582023872994018385344,403664954697172013711335062768,-448201717216854766584701268,175973240871348831535275,-28398008286855874739⟩,41516468989882056224021092095154695168⟩]

def indexing : Fin 4 → ℤ := ![34012224,
    165888,
    1008,
    4536]

def discValue (i : Fin 4) : ℤ := if i=3 then -345808999872 else -22131775991808

def powerValue (i : Fin 4) : ℤ := -(discData i).rel.a

def lattice : Fin 4 → Fin 8 → LatticeItem :=
  ![![⟨⟨1,0,0,0,0,0,0,0⟩,1,⟨-1,8,-28,56,-70,56,-28,8⟩⟩,
    ⟨⟨0,1,0,0,0,0,0,0⟩,1,⟨3023,-2084,-490,896,-35,-112,14,4⟩⟩,
    ⟨⟨0,0,1,0,0,0,0,0⟩,1,⟨-9138529,7305596,-3763018,1150688,-198835,19712,-1162,44⟩⟩,
    ⟨⟨1,2,2,1,0,0,0,0⟩,3,⟨17244864,8912064,1559936,423360,155064,11872,-1512,0⟩⟩,
    ⟨⟨5,14,3,4,1,0,0,0⟩,18,⟨950427,1000080,315252,109872,73206,13440,-1204,-32⟩⟩,
    ⟨⟨16,3,2,5,0,1,0,0⟩,18,⟨1324799307,-158268816,487132380,81244296,2863350,-193536,-14028,-216⟩⟩,
    ⟨⟨73,13,86,13,2,1,1,0⟩,108,⟨-311740116,215197032,-96709144,23065056,-2677164,124628,168,-96⟩⟩,
    ⟨⟨227,204,167,25,11,13,0,1⟩,324,⟨1018337223,-113353224,74812808,33196926,4483269,81550,-13650,-186⟩⟩],
    ![⟨⟨1,0,0,0,0,0,0,0⟩,1,⟨-1,8,-28,56,-70,56,-28,8⟩⟩,
    ⟨⟨0,1,0,0,0,0,0,0⟩,1,⟨-21,-24,224,-336,210,-56,0,0⟩⟩,
    ⟨⟨0,0,1,0,0,0,0,0⟩,1,⟨-441,9984,-25228,21504,-6510,3584,420,0⟩⟩,
    ⟨⟨0,0,0,1,0,0,0,0⟩,1,⟨-9261,-797040,2119040,-1506120,-625254,-312032,-8736,-168⟩⟩,
    ⟨⟨1,2,0,2,1,0,0,0⟩,4,⟨-173968,1563200,-1985872,576128,-97048,249872,-6916,128⟩⟩,
    ⟨⟨21,15,22,6,3,1,0,0⟩,24,⟨1086687,-2592894,2087918,-869358,239505,-41258,1932,0⟩⟩,
    ⟨⟨15,12,21,16,3,0,1,0⟩,24,⟨-122801473,332175086,-230118910,65815610,-15018934,3588578,61754,446⟩⟩,
    ⟨⟨12,57,58,65,16,1,2,1⟩,72,⟨21664179,-1100091078,893592938,-198026430,19291062,-12691882,-184758,-834⟩⟩],
    ![⟨⟨1,0,0,0,0,0,0,0⟩,1,⟨-1,8,-28,56,-70,56,-28,8⟩⟩,
    ⟨⟨0,1,0,0,0,0,0,0⟩,1,⟨59,86,14,-98,-98,-14,14,2⟩⟩,
    ⟨⟨0,0,1,0,0,0,0,0⟩,1,⟨-3481,5744,-5488,8288,-6790,2576,-448,32⟩⟩,
    ⟨⟨0,0,0,1,0,0,0,0⟩,1,⟨205379,-600466,484358,46606,-114506,-34790,-2506,50⟩⟩,
    ⟨⟨1,0,0,0,1,0,0,0⟩,2,⟨-73441,457448,-1614298,2005892,-878983,171332,-12586,68⟩⟩,
    ⟨⟨0,1,0,0,0,1,0,0⟩,2,⟨4333019,29548214,32847458,-70861910,-25969643,-3665606,-174412,-88⟩⟩,
    ⟨⟨0,0,1,0,0,0,1,0⟩,2,⟨-255648121,1605917816,-6196279390,6825464576,-1142060479,91494704,-2497642,-1240⟩⟩,
    ⟨⟨89,91,42,49,35,21,56,1⟩,126,⟨-3237689829,7734262818,-8958497044,3962537628,-744380091,75971560,-2859276,-1206⟩⟩],
    ![⟨⟨1,0,0,0,0,0,0,0⟩,1,⟨-1,8,-28,56,-70,56,-28,8⟩⟩,
    ⟨⟨0,1,0,0,0,0,0,0⟩,1,⟨12,24,-112,84,0,-14,0,3⟩⟩,
    ⟨⟨0,0,1,0,0,0,0,0⟩,1,⟨-144,3264,-8512,6384,-2184,476,-84,9⟩⟩,
    ⟨⟨0,0,0,1,0,0,0,0⟩,1,⟨1728,146880,-461440,168672,-11256,-812,-168,-15⟩⟩,
    ⟨⟨0,0,0,0,1,0,0,0⟩,1,⟨-20736,8202240,-31408384,6658176,-63840,-42448,-2856,-87⟩⟩,
    ⟨⟨0,0,4,0,3,1,0,0⟩,6,⟨-53244,1646298,-3452652,981918,-104076,4872,-70,-32⟩⟩,
    ⟨⟨0,0,0,4,3,0,1,0⟩,6,⟨159456,25007778,-65025436,8957256,152964,-44842,-2520,-72⟩⟩,
    ⟨⟨60,42,112,14,112,7,14,1⟩,126,⟨-89381164,267622636,-156632140,11343248,381514,-14560,-2254,-65⟩⟩]]

def Valid (f : Row) (d : Datum) : Bool :=
  IntegralData f d.num d.den d.rel && Recover f d.num d.den d.back d.fac

theorem gen_valid (i : Fin 4) : Valid (original i) (genData i)=true := by
  revert i
  decide +kernel

theorem standard (i : Fin 4) : (genData i).rel=(cfg i).f := by
  fin_cases i <;> rfl

theorem disc_valid (i : Fin 4) :
    IntegralData (cfg i).f (deriv (cfg i).f) 1 (discData i).rel=true ∧
    Recover (cfg i).f (deriv (cfg i).f) 1 (discData i).back (discData i).fac=true := by
  revert i
  decide +kernel

theorem disc_identity (i : Fin 4) :
    powerValue i=indexing i^2*discValue i := by
  revert i
  decide

variable {K : Type} [Field K] [NumberField K]

def generator (i : Fin 4) (θ : 𝓞 K) (hθ : θ^8=value θ (original i)) : 𝓞 K :=
  ⟨value (θ:K) (genData i).num/((genData i).den:K), integral
    (show (θ:K)^8=value (θ:K) (original i) by
      simpa only [map_pow,value_map] using congrArg (algebraMap (𝓞 K) K) hθ)
    (Bool.and_eq_true_iff.mp (gen_valid i)).1⟩

theorem generator_eq (i : Fin 4) (θ : 𝓞 K) (hθ : θ^8=value θ (original i)) :
    (generator i θ hθ)^8=value (generator i θ hθ) (cfg i).f := by
  have he : (θ:K)^8=value (θ:K) (original i) := by
    simpa only [map_pow,value_map] using congrArg (algebraMap (𝓞 K) K) hθ
  apply IsFractionRing.injective (𝓞 K) K
  rw [map_pow,value_map,← standard]
  exact root_eq he (Bool.and_eq_true_iff.mp (gen_valid i)).1

theorem basis_generator (i : Fin 4) (θ : 𝓞 K) (hθ : θ^8=value θ (original i))
    (P : PowerBasis ℚ K) (hp : P.gen=(θ:K)) (hd : P.dim=8) :
    ∃ Q : PowerBasis ℚ K, Q.gen=(generator i θ hθ:K) ∧ Q.dim=8 := by
  have he : (θ:K)^8=value (θ:K) (original i) := by
    simpa only [map_pow,value_map] using congrArg (algebraMap (𝓞 K) K) hθ
  obtain ⟨hh,hb⟩ := Bool.and_eq_true_iff.mp (gen_valid i)
  exact recovery P hp hd he (by simpa using (Bool.and_eq_true_iff.mp hh).1) hb

theorem power_disc (i : Fin 4) (ξ : 𝓞 K) (hξ : ξ^8=value ξ (cfg i).f)
    (P : PowerBasis ℚ K) (hp : P.gen=(ξ:K)) (hd : P.dim=8) :
    Algebra.discr ℚ P.basis=(powerValue i:ℚ) := by
  have he : (ξ:K)^8=value (ξ:K) (cfg i).f := by
    simpa only [map_pow,value_map] using congrArg (algebraMap (𝓞 K) K) hξ
  rw [powerValue,Int.cast_neg]
  exact disc_eq P hp hd he (disc_valid i).1 (disc_valid i).2

private def truncRow (u : Row) : Fin 8 → Row :=
  ![⟨1,0,0,0,0,0,0,0⟩,
    ⟨u.a,1,0,0,0,0,0,0⟩,
    ⟨u.a,u.b,1,0,0,0,0,0⟩,
    ⟨u.a,u.b,u.c,1,0,0,0,0⟩,
    ⟨u.a,u.b,u.c,u.d,1,0,0,0⟩,
    ⟨u.a,u.b,u.c,u.d,u.e,1,0,0⟩,
    ⟨u.a,u.b,u.c,u.d,u.e,u.f,1,0⟩,
    ⟨u.a,u.b,u.c,u.d,u.e,u.f,u.g,1⟩]

private def triangle (u : Row) : Fin 8 → ℚ[X] :=
  ![X^0,
    X^1 + (u.a:ℚ[X])*X^0,
    X^2 + (u.a:ℚ[X])*X^0 + (u.b:ℚ[X])*X^1,
    X^3 + (u.a:ℚ[X])*X^0 + (u.b:ℚ[X])*X^1 + (u.c:ℚ[X])*X^2,
    X^4 + (u.a:ℚ[X])*X^0 + (u.b:ℚ[X])*X^1 + (u.c:ℚ[X])*X^2 + (u.d:ℚ[X])*X^3,
    X^5 + (u.a:ℚ[X])*X^0 + (u.b:ℚ[X])*X^1 + (u.c:ℚ[X])*X^2 + (u.d:ℚ[X])*X^3 + (u.e:ℚ[X])*X^4,
    X^6 + (u.a:ℚ[X])*X^0 + (u.b:ℚ[X])*X^1 + (u.c:ℚ[X])*X^2 + (u.d:ℚ[X])*X^3 + (u.e:ℚ[X])*X^4 + (u.f:ℚ[X])*X^5,
    X^7 + (u.a:ℚ[X])*X^0 + (u.b:ℚ[X])*X^1 + (u.c:ℚ[X])*X^2 + (u.d:ℚ[X])*X^3 + (u.e:ℚ[X])*X^4 + (u.f:ℚ[X])*X^5 + (u.g:ℚ[X])*X^6]

private theorem triangle_ok (u : Row) (j : Fin 8) :
    (triangle u j).Monic ∧ (triangle u j).natDegree=j.val := by
  fin_cases j <;> dsimp [triangle] <;>
    constructor <;> first | monicity! | compute_degree!

private theorem triangle_eval {F : Type} [Field F] [CharZero F] (u : Row) (j : Fin 8) (x : F) :
    aeval x (triangle u j)=value x (truncRow u j) := by
  fin_cases j <;> simp [triangle,truncRow,value] <;> ring

theorem lattice_data (i : Fin 4) (j : Fin 8) :
    IntegralData (cfg i).f (truncRow (lattice i j).num j)
      (lattice i j).den (lattice i j).rel=true := by
  revert i j
  decide +kernel

theorem index_data (i : Fin 4) :
    ∏ j : Fin 8, (lattice i j).den = indexing i := by
  simp only [Fin.prod_univ_succ,Fin.prod_univ_zero]
  revert i
  decide

theorem field_discriminant (i : Fin 4) (ξ : 𝓞 K) (hξ : ξ^8=value ξ (cfg i).f)
    (P : PowerBasis ℚ K) (hp : P.gen=(ξ:K)) (hd : P.dim=8) :
    ∃ n : ℤ, discValue i=NumberField.discr K*n^2 := by
  let F := fun j : Fin 8 => triangle (lattice i j).num j
  let m := fun j : Fin 8 => (lattice i j).den
  have hm (j : Fin 8) : m j ≠ 0 := by
    have h := (Bool.and_eq_true_iff.mp (lattice_data i j)).1
    simpa only [bne_iff_ne] using h
  have he : (ξ:K)^8=value (ξ:K) (cfg i).f := by
    simpa only [map_pow,value_map] using congrArg (algebraMap (𝓞 K) K) hξ
  have hi (j : Fin 8) : IsIntegral ℤ (aeval (((1:ℤ):K)*P.gen) (F j) / (m j:K)) := by
    rw [Int.cast_one,one_mul,hp]
    dsimp only [F,m]
    rw [triangle_eval]
    exact integral he (lattice_data i j)
  obtain ⟨n,hn⟩ := FctCubeSeven.Octic.triangular_discr P hd 1 F m
    (fun j => (triangle_ok _ _).1) (fun j => (triangle_ok _ _).2) hm hi
  have hprod : ∏ j, m j=indexing i := index_data i
  rw [power_disc i ξ hξ P hp hd,hprod,disc_identity,Int.cast_one,one_pow,one_mul,
    Int.cast_mul,Int.cast_pow,mul_assoc] at hn
  have hx : indexing i≠0 := by fin_cases i <;> decide
  have hh : (indexing i:ℚ)≠0 := by exact_mod_cast hx
  refine ⟨n,?_⟩
  apply Int.cast_injective (α:=ℚ)
  rw [Int.cast_mul,Int.cast_pow]
  exact mul_left_cancel₀ (pow_ne_zero 2 hh) hn

theorem outside (i : Fin 4) (θ : 𝓞 K) (hθ : θ^8=value θ (original i))
    (P : PowerBasis ℚ K) (hp : P.gen=(θ:K)) (hd : P.dim=8) :
    ∃ n : ℕ, NumberField.discr K∣42^n := by
  obtain ⟨Q,hq,h8⟩ := basis_generator i θ hθ P hp hd
  obtain ⟨n,hn⟩ := field_discriminant i _ (generator_eq i θ hθ) Q hq h8
  exact ⟨12,dvd_trans (show NumberField.discr K ∣ discValue i from ⟨_,hn⟩)
    (show discValue i∣42^12 by fin_cases i <;> decide)⟩

open NumberField.InfinitePlace Real

private def sqrtCeil (i : Fin 4) : ℕ := if i=3 then 588056 else 4704444

set_option maxHeartbeats 1600000 in
theorem minkowski (i : Fin 4) (ξ : 𝓞 K) (hξ : ξ^8=value ξ (cfg i).f)
    (P : PowerBasis ℚ K) (hp : P.gen=(ξ:K)) (hd : P.dim=8) :
    (4 / π) ^ nrComplexPlaces K * ((Nat.factorial (finrank ℚ K) : ℝ) /
      (finrank ℚ K) ^ (finrank ℚ K) * √|NumberField.discr K|) < (cfg i).bound := by
  have hf : finrank ℚ K = 8 := P.finrank.trans hd
  obtain ⟨n,hn⟩ := field_discriminant i ξ hξ P hp hd
  have hD : discValue i<0 := by fin_cases i <;> decide
  have hneg : NumberField.discr K < 0 := by
    by_contra! h
    exact (not_le.mpr hD) (hn.symm ▸ mul_nonneg h (sq_nonneg n))
  have hr : nrComplexPlaces K ≤ 3 := by
    have hh := card_add_two_mul_card_eq_rank K
    by_contra! h
    have h4 : nrComplexPlaces K = 4 := by omega
    have hs := sign_discr K
    rw [Int.sign_eq_neg_one_of_neg hneg, h4] at hs
    norm_num at hs
  have hD' : |NumberField.discr K| ≤ (sqrtCeil i:ℤ)^2 := by
    have hu := Int.natAbs_le_of_dvd_ne_zero
      (show NumberField.discr K ∣ discValue i from ⟨_,hn⟩) hD.ne
    rw [Int.abs_eq_natAbs]
    exact (Int.ofNat_le.mpr hu).trans (by fin_cases i <;> decide)
  have hs : √|NumberField.discr K| ≤ (sqrtCeil i:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    exact_mod_cast hD'
  have hπ : (4 / π) ^ nrComplexPlaces K ≤ ((4 : ℝ) / 3.141592) ^ 3 := by
    calc
      _ ≤ (4 / π) ^ 3 := pow_le_pow_right₀ ((one_le_div Real.pi_pos).mpr Real.pi_lt_four.le) hr
      _ ≤ _ := by gcongr; exact Real.pi_gt_d6.le
  rw [hf]
  calc
    _ ≤ ((4 : ℝ) / 3.141592) ^ 3 * ((Nat.factorial 8 : ℝ) / (8 : ℝ) ^ 8 * sqrtCeil i) := by
      simp only [Nat.cast_ofNat]
      exact mul_le_mul hπ (mul_le_mul_of_nonneg_left hs (by positivity)) (by positivity)
        (by positivity)
    _ < _ := by fin_cases i <;> norm_num [Nat.factorial,sqrtCeil,cfg]

private theorem exclude_prime (p : ℕ) (hp : p.Prime) (h5 : 5≤p) (h7 : p≠7) :
    IsCoprime ((42:ℤ)^36) (p:ℤ) := by
  apply IsCoprime.pow_left
  apply IsCoprime.symm
  apply ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd).mpr
  intro h
  have hm : p∣42 := Int.natCast_dvd_natCast.mp h
  have hh := Nat.le_of_dvd (by decide : (0:ℕ)<42) hm
  interval_cases p <;> contradiction

theorem smooth_class (i : Fin 4) (θ : 𝓞 K) (hθ : θ^8=value θ (original i))
    (P : PowerBasis ℚ K) (hp : P.gen=(θ:K)) (hd : P.dim=8)
    (proof : Covered (cfg i) 5 (cfg i).bound) : SmallClass K := by
  obtain ⟨Q,hq,h8⟩ := basis_generator i θ hθ P hp hd
  have he := generator_eq i θ hθ
  have hA : (cfg i).A∣42^36 := by fin_cases i <;> decide
  have hV : powerValue i∣42^36 := by fin_cases i <;> decide
  have hf : Within 65535 (cfg i).f := by unfold Within;fin_cases i <;> decide
  have ha : (cfg i).A≠0 := by fin_cases i <;> decide
  have hb : (cfg i).bound≤32768 := by fin_cases i <;> decide
  apply small_class (minkowski i _ he Q hq h8) hA
  intro J hn hj hN h42
  apply small_prime _ Q hq (powerValue i) (power_disc i _ he Q hq h8) he hf ha hb proof J hn hj hN h42
  intro p hP h5 h7
  have hc := exclude_prime p hP h5 h7
  exact ⟨hc.of_isCoprime_of_dvd_left hV,hc.of_isCoprime_of_dvd_left hA⟩

end FctCubeSeven.Smooth
end

end

section

/-! An explicit C9 dyadic square-residue obstruction. The seven
generator rows below are treated here as finite residue inputs; their
identification with actual contact cubics is a separate statement. -/
namespace FctCubeSeven.C9.Dyadic

open C5.Octic C5.Octic.Row

def octic : Row := Smooth.original 2

def etaRow : Row := ⟨6,-6,-51,-83,-50,1,12,3⟩

theorem ramification {A : Type} [CommRing A] {t : A} (h : t^8 = value t octic) :
    (t^2+t+1)^4 = 2*value t etaRow := by
  change t^8=value t (⟨11,-16,-112,-182,-119,-14,14,2⟩ : Row) at h
  simp only [etaRow,value,Int.cast_neg,Int.cast_ofNat] at h ⊢
  linear_combination h

def mulResidue (u v : Row) : Row := rem (Smooth.product octic u v) 4

theorem value_mulResidue {A : Type} [CommRing A] [CharP A 4] {t : A}
    (h : t^8 = value t octic) (u v : Row) :
    value t (mulResidue u v) = value t u*value t v := by
  rw [mulResidue,value_rem,Smooth.product_value h]

def globalTail (i : Fin 3) : Row :=
  match i.val with
  | 0 => ⟨3,3,1,2,3,1,0,0⟩
  | 1 => ⟨0,1,1,2,2,3,3,0⟩
  | _ => ⟨2,2,3,3,3,2,1,1⟩

def testRows (i : Fin 3) : Row :=
  match i.val with
  | 0 => ⟨2,2,3,0,1,3,2,2⟩
  | 1 => ⟨2,0,1,2,3,1,0,2⟩
  | _ => ⟨2,1,3,0,0,3,2,2⟩

def includeRow (b : Bool) (x : Row) : Row := if b then x else scalar 1

def selectedTail (n : Fin 64) : Row :=
  mulResidue (mulResidue (mulResidue
     (includeRow (n.val.testBit 0) (globalTail 0))
     (includeRow (n.val.testBit 1) (globalTail 1)))
     (mulResidue (includeRow (n.val.testBit 2) (globalTail 2))
       (includeRow (n.val.testBit 3) (testRows 0))))
     (mulResidue (includeRow (n.val.testBit 4) (testRows 1))
       (includeRow (n.val.testBit 5) (testRows 2)))

def firstBit (b c : Bool) : Bool := if b then !c else c

def firstRow : Row := ⟨0,1,0,0,0,2,0,2⟩

def selected (n : Fin 64) : Row :=
  mulResidue (includeRow (firstBit (n.val.testBit 3) (n.val.testBit 4)) firstRow)
    (selectedTail n)

def scalarCorrection (n : Fin 64) (b c : Bool) : Row :=
  mulResidue (mulResidue (selected n) (includeRow b (rem etaRow 4)))
    (includeRow c (scalar 3))

def code (u : Row) : ℕ :=
  u.a.toNat+4*(u.b.toNat+4*(u.c.toNat+4*(u.d.toNat+4*(u.e.toNat+
    4*(u.f.toNat+4*(u.g.toNat+4*u.h.toNat))))))

def squareCodes : List ℕ := [
  0,1,3,16,25,48,59,256,258,289,291,400,411,441,513,515,
  546,768,770,801,803,923,944,953,2186,2193,2217,2219,2227,2330,2440,2442,
  2712,2728,2729,2731,2744,2874,2952,2954,4096,4128,4225,4257,4281,4376,4378,4393,
  4490,4499,4520,4529,4624,4656,4739,4761,4771,4873,4920,4922,6163,6400,6434,6561,
  6576,6578,6707,6794,6808,6826,6840,6939,6969,7041,7056,7058,8194,8208,8240,8601,
  8626,8635,8729,8736,8763,9106,9113,9147,10376,10552,10633,10635,10897,10904,10922,10931,
  10936,11032,11145,11147,12288,12320,12419,12443,12451,12555,12568,12570,12816,12848,12929,12961,
  12987,13099,13112,13114,13194,13203,13224,13233,14385,14619,14649,14723,14768,14770,14865,14986,
  15000,15018,15032,15104,15138,15248,15250,15267,32792,32809,32810,32811,32824,33065,33067,33169,
  33178,33203,33288,33299,33321,33323,33329,33577,33579,33681,33715,33722,34945,34947,34976,35088,
  35457,35458,35459,35472,35483,35504,35513,35632,37041,37121,37250,37280,37386,37402,37418,37434,
  37521,37665,37787,37817,38915,38939,38947,39040,39072,39176,39187,39210,39217,39305,39425,39457,
  39483,39570,39602,39849,40979,40984,41000,41009,41016,41224,41226,41363,41393,41400,41482,41736,
  41738,41875,41880,41905,43163,43170,43193,43314,43392,43393,43394,43395,43648,43664,43696,43794,
  43904,43905,43906,43907,45203,45347,45467,45497,45578,45594,45610,45626,45747,45827,45954,45984,
  47105,47137,47161,47232,47264,47531,47619,47641,47651,47762,47794,47880,47891,47914,47921,48011
]

theorem square_residue (r : Fin 256) :
    squareCodes.contains (code (mulResidue (digits 2 r.val) (digits 2 r.val))) = true := by
  exact (by decide +kernel : ∀ x : Fin 256,
    squareCodes.contains (code (mulResidue (digits 2 x.val) (digits 2 x.val))) = true) r

theorem nontrivial_excluded (n : Fin 64) (b c : Bool) (hn : n ≠ 0) :
    squareCodes.contains (code (scalarCorrection n b c)) = false := by
  exact (by decide +kernel : ∀ x : Fin 64, ∀ b c : Bool, x ≠ 0 →
    squareCodes.contains (code (scalarCorrection x b c)) = false) n b c hn

theorem residue_obstruction (n : Fin 64) (b c : Bool) (r : Fin 256)
    (h : scalarCorrection n b c = mulResidue (digits 2 r.val) (digits 2 r.val)) :
    n = 0 := by
  by_contra hn
  have hf := nontrivial_excluded n b c hn
  rw [h, square_residue] at hf
  contradiction

end FctCubeSeven.C9.Dyadic

end

section

/-! Exact, integer arithmetic with the original C9 polynomial,
registered contact cubics, and the inherited global marker data. -/
namespace FctCubeSeven.C9.Dyadic

open C5.Octic C5.Octic.Row

def parameterRow : Row := ⟨1,1,1,0,0,0,0,0⟩

theorem value_parameter {A : Type} [CommRing A] (t : A) :
    value t parameterRow=t^2+t+1 := by simp [parameterRow,value]<;> ring

def rowPower (r : Row) : ℕ → Row
  | 0 => scalar 1
  | n+1 => Smooth.product octic (rowPower r n) r

theorem value_powerRow {A : Type} [CommRing A] {t : A} (ht : t^8=value t octic)
    (r : Row) (n : ℕ) : value t (rowPower r n)=(value t r)^n := by
  induction n with
  | zero => simp [rowPower,value_scalar]
  | succ n ih => rw [rowPower,Smooth.product_value ht,ih,pow_succ]

def scaleRow (d : ℤ) (r : Row) : Row :=
  ⟨d*r.a,d*r.b,d*r.c,d*r.d,d*r.e,d*r.f,d*r.g,d*r.h⟩

theorem value_scaleRow {A : Type} [CommRing A] (t : A) (d : ℤ) (r : Row) :
    value t (scaleRow d r)=(d:A)*value t r := by
  simp only [scaleRow,value,Int.cast_mul]
  ring

def horner (a : Row) (d : ℤ) (r : Row) : Row :=
  sub (Smooth.product octic a r) (scalar (-d))

theorem value_horner {A : Type} [CommRing A] {t : A} (ht : t^8=value t octic)
    (a : Row) (d : ℤ) (r : Row) : value t (horner a d r)=value t a*value t r+d := by
  rw [horner,value_sub,Smooth.product_value ht,value_scalar,Int.cast_neg,sub_neg_eq_add]

def homogeneous (a : Row) (d : ℤ) (u : Row) : Row :=
  horner a (u.a*d^7) (horner a (u.b*d^6) (horner a (u.c*d^5)
    (horner a (u.d*d^4) (horner a (u.e*d^3) (horner a (u.f*d^2)
      (horner a (u.g*d) (scalar u.h)))))))

theorem value_homogeneous {A : Type} [Field A] {t : A} (ht : t^8=value t octic)
    (a : Row) (d : ℤ) (hd : (d:A)≠0) (u : Row) :
    value t (homogeneous a d u)=(d:A)^7*value (value t a/(d:A)) u := by
  simp only [homogeneous,value_horner ht,value_scalar,Int.cast_mul,Int.cast_pow]
  generalize value t a = x
  let y := x/(d:A)
  change _=(d:A)^7*value y u
  have hxy : x=(d:A)*y := by
    calc
      x = (x/(d:A))*(d:A) := (div_mul_cancel₀ _ hd).symm
      _ = (d:A)*y := mul_comm _ _
  rw [hxy]
  unfold value
  ring

structure MarkerDatum where
  num : Row
  den : ℤ

/-- The four C9 marker numerators and denominators. Their identification
with the inherited global unit values is proved separately, after
the number-field unit module is available. -/
def markDatum (i : Fin 4) : MarkerDatum :=
  ![⟨⟨740,763,-21,-980,-574,147,77,-20⟩,126⟩,⟨⟨-419,-49,588,182,-203,-21,28,-4⟩,126⟩,⟨⟨-18544,-17276,5082,28483,15260,-4074,-2170,571⟩,126⟩,⟨⟨-6019,-5537,2121,8848,4655,-1239,-679,178⟩,126⟩] i

def globalNum (i : Fin 4) : Row :=
  homogeneous (Smooth.genData 2).num (Smooth.genData 2).den (markDatum i).num

def globalDen (i : Fin 4) : ℤ :=
  (markDatum i).den*(Smooth.genData 2).den^7

def globalOdd (i : Fin 4) : ℤ := globalDen i/2

theorem globalDen_twos (i : Fin 4) : globalDen i=2^1*globalOdd i := by
  fin_cases i <;> decide +kernel

theorem globalOdd_unit (i : Fin 4) : ¬ (2:ℤ)∣globalOdd i := by
  fin_cases i <;> decide +kernel

def globalOrd (i : Fin 4) : ℕ := if i=0 then 1 else 0

def globalRow (i : Fin 4) : Row :=
  ![firstRow,globalTail 0,globalTail 1,globalTail 2] i

def globalRem (i : Fin 4) : ℕ := ![3,0,0,0] i
def globalK (i : Fin 4) : ℕ := ![1,0,0,0] i

theorem local_exponents_global (i : Fin 4) : globalOrd i+globalRem i=4*globalK i := by
  fin_cases i <;> decide

theorem global_rows (i : Fin 4) :
    rem (Smooth.product octic (globalNum i) (rowPower parameterRow (globalRem i)))
      (2^(1+globalK i+2)) =
    rem (scaleRow (globalDen i*2^globalK i)
      (Smooth.product octic (rowPower etaRow (globalK i)) (globalRow i))) (2^(1+globalK i+2)) := by
  apply matched
  fin_cases i <;> decide +kernel

structure ChartForm (α : Type) where
  m300 : α
  m210 : α
  m201 : α
  m120 : α
  m111 : α
  m102 : α
  m030 : α
  m021 : α
  m012 : α
  m003 : α

namespace ChartForm

def val {α k : Type} [CommRing k] (f : α → k) (v : ChartForm α) (x y z : k) : k :=
  f v.m300*x^3+
  f v.m210*x^2*y+
  f v.m201*x^2*z+
  f v.m120*x*y^2+
  f v.m111*x*y*z+
  f v.m102*x*z^2+
  f v.m030*y^3+
  f v.m021*y^2*z+
  f v.m012*y*z^2+
  f v.m003*z^3

end ChartForm

/-- The exact ten cubic coefficients from record9. Their equality to
the registered contact cubic is checked at the comparison stage. -/
def chartN : ChartForm Row := ⟨⟨4596575150310614967274385322517276608510275820953808,0,0,0,0,0,0,0⟩,
    ⟨11450891940684947933144272479365639893984560158125056,-63833713926828841605226027472541373705354202207737392,-170856798675738724403110400137708867105712394028181040,-177425884081722620450906986926714830578522492355802384,-56168217930911070149667453288830156851453645150683072,20135078528339405079305761963906774758517068748820112,7290515579264784901161513046918760225620388773633344,-2177174446370197856769112854118101820020157211659248⟩,
    ⟨-317199959596012936277336489826858544296664385423280,53399912864947074124082930393949962162069106429358800,113779485165301522409248221489937439358726318643907472,99599692096839228702729026245618391708487829372824048,26066742538982785428885903278543744915774198004604224,-11188652760647287569423731477805302590418839171232160,-3549854726107155720942130649037264200964939855718368,1134985319122883036292703998456384664806522244266528⟩,
    ⟨3580928049120586605616752698513492939424191475742656,9181066230560451257175306514682686485397509345231504,520498340339954196309803662328451307563172615559160,-25152081903053226817147166466828466470465162517185432,-17779570028747214686004728451000182116011693662751192,2724992654836023627915052516021473329090897138908200,2243072712751438310683217154462629657674825852755744,-507975816849006078539761738268660460431111477391384⟩,
    ⟨1048321971670145110207620422044940243693342026416288,-51082759867828806639114324587940538745525285437377600,-106529927373827377367057402260270201320781053950369904,-76572701325891657911476320531381585211353286747761936,-10996949546871488351343439807943602597339584445899888,8890973333241357363993507597359119701608219026255200,1495999434671769382576180434418605764341249354984416,-667304106319720780307891841349645690140449862873696⟩,
    ⟨0,0,0,0,0,0,0,0⟩,
    ⟨10297161361522435850942648413513570659005843259624960,709612110531300840667210161400465572437489705889408,-32871504919082068503574370503850492267651758716784560,-53300855411326031849381614289125399228910188583401104,-21874168285709468219495876660457634488837684833417136,6249159330081473954911239414451175072252337714346128,2619918849649120768357766225150311497137722846624512,-721655820862105762020905624549092427319116042260848⟩,
    ⟨-16748899018074455645988209460590354329933518094125888,-38907787770683556644852587679067556555413373257781512,-31788293795382791939550363133113916757219837914265904,5626100495012073523911561918907863347996893789112400,11550574052853993113515190001585801828527665935161880,-1082146177187923592684202311123814217323195122661288,-1034208907911594880203967840475650617706388270787120,194457765346508066429503206482821580680894016126136⟩,
    ⟨-317199959596012936277336489826858544296664385423280,53399912864947074124082930393949962162069106429358800,113779485165301522409248221489937439358726318643907472,99599692096839228702729026245618391708487829372824048,26066742538982785428885903278543744915774198004604224,-11188652760647287569423731477805302590418839171232160,-3549854726107155720942130649037264200964939855718368,1134985319122883036292703998456384664806522244266528⟩,
    ⟨0,0,0,0,0,0,0,0⟩⟩

def chartCub {k : Type} [CommRing k] (t : k) (v : Fin 3 → k) : k :=
  ChartForm.val (value t) chartN (v 0) (v 1) (v 2)

def contactRow (e : ChartForm Row) (x y z : ℤ) : Row :=
  ⟨e.val (fun r => r.a) x y z,e.val (fun r => r.b) x y z,e.val (fun r => r.c) x y z,
    e.val (fun r => r.d) x y z,e.val (fun r => r.e) x y z,e.val (fun r => r.f) x y z,
    e.val (fun r => r.g) x y z,e.val (fun r => r.h) x y z⟩

theorem value_contactRow {A : Type} [CommRing A] (t : A) (e : ChartForm Row) (x y z : ℤ) :
    value t (contactRow e x y z)=e.val (value t) (x:A) (y:A) (z:A) := by
  simp only [contactRow,value,ChartForm.val,Int.cast_add,Int.cast_mul,Int.cast_pow]
  ring

def testNum (i : Fin 3) : Row :=
  Smooth.product octic (contactRow chartN (chartX i) (chartY i) (seed i)) (contactRow chartN 1 1 0)

def testOrd (i : Fin 3) : ℕ := ![35,35,28] i

def testRem (i : Fin 3) : ℕ := ![1,1,0] i

def testK (i : Fin 3) : ℕ := ![9,9,7] i

theorem local_exponents_test (i : Fin 3) : testOrd i+testRem i=4*testK i := by
  fin_cases i <;> decide

theorem test_rows (i : Fin 3) :
    rem (Smooth.product octic (testNum i) (rowPower parameterRow (testRem i))) (2^(testK i+2)) =
    rem (scaleRow (2^testK i)
      (Smooth.product octic (rowPower etaRow (testK i)) (testRows i))) (2^(testK i+2)) := by
  apply matched
  fin_cases i <;> decide +kernel

end FctCubeSeven.C9.Dyadic

end

section

/-! An explicit C8 dyadic square-residue obstruction. The seven
generator rows below are treated here as finite residue inputs; their
identification with actual contact cubics is a separate statement. -/
namespace FctCubeSeven.C8.Dyadic

open C5.Octic C5.Octic.Row

def octic : Row := ⟨27,54,0,0,-63,0,-28,10⟩
def etaRow : Row := ⟨14,29,5,8,-22,8,-9,7⟩

theorem ramification {A : Type} [CommRing A] {t : A} (h : t^8 = value t octic) :
    (t^2+t+1)^4 = 2*value t etaRow := by
  simp only [octic,etaRow,value,Int.cast_neg,Int.cast_ofNat] at h ⊢
  linear_combination h

def mulResidue (u v : Row) : Row := rem (Smooth.product octic u v) 4

theorem value_mulResidue {A : Type} [CommRing A] [CharP A 4] {t : A}
    (h : t^8 = value t octic) (u v : Row) :
    value t (mulResidue u v) = value t u*value t v := by
  rw [mulResidue,value_rem,Smooth.product_value h]

def globalTail : Fin 3 → Row :=
  ![⟨3,3,3,1,2,0,2,0⟩,⟨1,0,3,3,0,3,1,3⟩,⟨3,3,2,3,1,2,0,3⟩]

def testRows : Fin 3 → Row :=
  ![⟨2,3,2,0,3,3,0,1⟩,⟨0,2,0,0,0,2,3,0⟩,⟨1,1,0,2,3,3,3,0⟩]

def includeRow (b : Bool) (x : Row) : Row := if b then x else scalar 1

def selectedTail (n : Fin 64) : Row :=
  mulResidue (mulResidue (mulResidue
     (includeRow (n.val.testBit 0) (globalTail 0))
     (includeRow (n.val.testBit 1) (globalTail 1)))
     (mulResidue (includeRow (n.val.testBit 2) (globalTail 2))
       (includeRow (n.val.testBit 3) (testRows 0))))
     (mulResidue (includeRow (n.val.testBit 4) (testRows 1))
       (includeRow (n.val.testBit 5) (testRows 2)))

def firstBit (b d : Bool) : Bool := if b then !d else d

def firstRow : Row := ⟨3,3,0,2,1,0,1,1⟩

def selected (n : Fin 64) : Row :=
  mulResidue (includeRow (firstBit (n.val.testBit 3) (n.val.testBit 5)) firstRow)
    (selectedTail n)

def scalarCorrection (n : Fin 64) (b c : Bool) : Row :=
  mulResidue (mulResidue (selected n) (includeRow b (rem etaRow 4)))
    (includeRow c (scalar 3))

def code (u : Row) : ℕ :=
  u.a.toNat+4*(u.b.toNat+4*(u.c.toNat+4*(u.d.toNat+4*(u.e.toNat+
    4*(u.f.toNat+4*(u.g.toNat+4*u.h.toNat))))))

def squareCodes : List ℕ := [
  0,1,3,16,25,48,59,256,258,289,291,400,409,441,513,515,
  546,768,770,801,803,923,944,955,2185,2186,2187,2195,2225,2328,2441,2443,
  2697,2699,2714,2728,2746,2872,2953,2955,4096,4128,4225,4227,4281,4363,4624,4656,
  4761,4769,4771,4907,5000,5011,5034,5041,6185,6187,6195,6280,6296,6312,6328,6400,
  6434,6544,6561,6578,6665,6667,6675,6939,6969,7041,7056,7090,8194,8208,8240,8603,
  8626,8635,8729,8736,8763,9106,9113,9145,10376,10554,10664,10666,10899,10906,10922,10929,
  10938,11034,11176,11178,12288,12320,12417,12419,12443,12585,12680,12691,12714,12721,12816,12848,
  12961,12963,12987,13065,14353,14377,14379,14472,14488,14504,14520,14619,14649,14723,14738,14768,
  14857,14859,14897,15104,15138,15250,15267,15280,32785,32810,32819,33032,33033,33034,33035,33208,
  33288,33306,33338,33544,33545,33546,33547,33688,34960,34971,34976,34992,35001,35099,35120,35131,
  35233,35235,35458,35600,35609,35641,35745,35747,36874,36906,37043,37123,37248,37273,37282,37307,
  37400,37432,37523,37667,38969,39042,39056,39074,39088,39185,39219,39322,39337,39352,39449,39688,
  39722,39817,39834,39864,40969,40971,41000,41370,41481,41482,41483,41489,41498,41523,41530,41914,
  43137,43139,43152,43170,43184,43282,43289,43321,43424,43426,43648,43649,43651,43675,43705,43803,
  43826,43835,43936,43938,45066,45098,45201,45345,45592,45624,45745,45825,45952,45977,45986,46011,
  47131,47234,47248,47266,47280,47368,47402,47499,47512,47546,47675,47889,47923,48024,48043,48058
]

theorem square_residue (r : Fin 256) :
    squareCodes.contains (code (mulResidue (digits 2 r.val) (digits 2 r.val))) = true := by
  exact (by decide +kernel : ∀ x : Fin 256,
    squareCodes.contains (code (mulResidue (digits 2 x.val) (digits 2 x.val))) = true) r

theorem nontrivial_excluded (n : Fin 64) (b c : Bool) (hn : n ≠ 0) :
    squareCodes.contains (code (scalarCorrection n b c)) = false := by
  exact (by decide +kernel : ∀ x : Fin 64, ∀ b c : Bool, x ≠ 0 →
    squareCodes.contains (code (scalarCorrection x b c)) = false) n b c hn

theorem residue_obstruction (n : Fin 64) (b c : Bool) (r : Fin 256)
    (h : scalarCorrection n b c = mulResidue (digits 2 r.val) (digits 2 r.val)) :
    n = 0 := by
  by_contra hn
  have hf := nontrivial_excluded n b c hn
  rw [h, square_residue] at hf
  contradiction

end FctCubeSeven.C8.Dyadic

end

section

/-! An explicit C7 dyadic square-residue obstruction. The seven
generator rows below are treated here as finite residue inputs; their
identification with actual contact cubics is a separate statement. -/
namespace FctCubeSeven.C7.Dyadic

open C5.Octic C5.Octic.Row

def octic : Row := Smooth.original 0

def etaRow : Row := ⟨-264,-272,-93,99,118,57,12,1⟩

theorem ramification {A : Type} [CommRing A] {t : A} (h : t^8 = value t octic) :
    (t^2+t+1)^4 = 2*value t etaRow := by
  change t^8=value t (⟨-529,-548,-196,182,217,98,14,-2⟩ : Row) at h
  simp only [etaRow,value,Int.cast_neg,Int.cast_ofNat] at h ⊢
  linear_combination h

def mulResidue (u v : Row) : Row := rem (Smooth.product octic u v) 4

theorem value_mulResidue {A : Type} [CommRing A] [CharP A 4] {t : A}
    (h : t^8 = value t octic) (u v : Row) :
    value t (mulResidue u v) = value t u*value t v := by
  rw [mulResidue,value_rem,Smooth.product_value h]

def globalTail (i : Fin 3) : Row :=
  match i.val with
  | 0 => ⟨3,1,3,2,1,3,1,1⟩
  | 1 => ⟨1,3,0,2,1,1,3,1⟩
  | _ => ⟨0,0,0,1,0,2,1,1⟩

def testRows (i : Fin 3) : Row :=
  match i.val with
  | 0 => ⟨0,3,1,3,3,3,0,2⟩
  | 1 => ⟨0,2,3,2,1,2,0,2⟩
  | _ => ⟨2,0,2,3,3,2,1,0⟩

def includeRow (b : Bool) (x : Row) : Row := if b then x else scalar 1

def selected (n : Fin 64) : Row :=
  mulResidue (mulResidue (mulResidue
     (includeRow (n.val.testBit 0) (globalTail 0))
     (includeRow (n.val.testBit 1) (globalTail 1)))
     (mulResidue (includeRow (n.val.testBit 2) (globalTail 2))
       (includeRow (n.val.testBit 3) (testRows 0))))
     (mulResidue (includeRow (n.val.testBit 4) (testRows 1))
       (includeRow (n.val.testBit 5) (testRows 2)))

def scalarCorrection (n : Fin 64) (b c : Bool) : Row :=
  mulResidue (mulResidue (selected n) (includeRow b (rem etaRow 4)))
    (includeRow c (scalar 3))

def code (u : Row) : ℕ :=
  u.a.toNat+4*(u.b.toNat+4*(u.c.toNat+4*(u.d.toNat+4*(u.e.toNat+
    4*(u.f.toNat+4*(u.g.toNat+4*u.h.toNat))))))

def squareCodes : List ℕ := [
  0,1,3,16,25,48,59,256,258,289,291,400,411,441,513,515,
  546,768,770,801,803,923,944,953,2186,2193,2217,2219,2227,2330,2440,2442,
  2712,2728,2729,2731,2744,2874,2952,2954,4096,4128,4225,4257,4281,4376,4378,4393,
  4490,4499,4520,4529,4624,4656,4739,4761,4771,4873,4920,4922,6163,6400,6434,6561,
  6576,6578,6707,6794,6808,6826,6840,6939,6969,7041,7056,7058,8194,8208,8240,8601,
  8626,8635,8729,8736,8763,9106,9113,9147,10376,10552,10633,10635,10897,10904,10922,10931,
  10936,11032,11145,11147,12288,12320,12419,12443,12451,12555,12568,12570,12816,12848,12929,12961,
  12987,13099,13112,13114,13194,13203,13224,13233,14385,14619,14649,14723,14768,14770,14865,14986,
  15000,15018,15032,15104,15138,15248,15250,15267,32792,32809,32810,32811,32824,33065,33067,33169,
  33178,33203,33288,33299,33321,33323,33329,33577,33579,33681,33715,33722,34945,34947,34976,35088,
  35457,35458,35459,35472,35483,35504,35513,35632,37041,37121,37250,37280,37386,37402,37418,37434,
  37521,37665,37787,37817,38915,38939,38947,39040,39072,39176,39187,39210,39217,39305,39425,39457,
  39483,39570,39602,39849,40979,40984,41000,41009,41016,41224,41226,41363,41393,41400,41482,41736,
  41738,41875,41880,41905,43163,43170,43193,43314,43392,43393,43394,43395,43648,43664,43696,43794,
  43904,43905,43906,43907,45203,45347,45467,45497,45578,45594,45610,45626,45747,45827,45954,45984,
  47105,47137,47161,47232,47264,47531,47619,47641,47651,47762,47794,47880,47891,47914,47921,48011
]

theorem square_residue (r : Fin 256) :
    squareCodes.contains (code (mulResidue (digits 2 r.val) (digits 2 r.val))) = true := by
  exact (by decide +kernel : ∀ x : Fin 256,
    squareCodes.contains (code (mulResidue (digits 2 x.val) (digits 2 x.val))) = true) r

theorem nontrivial_excluded (n : Fin 64) (b c : Bool) (hn : n ≠ 0) :
    squareCodes.contains (code (scalarCorrection n b c)) = false := by
  exact (by decide +kernel : ∀ x : Fin 64, ∀ b c : Bool, x ≠ 0 →
    squareCodes.contains (code (scalarCorrection x b c)) = false) n b c hn

theorem residue_obstruction (n : Fin 64) (b c : Bool) (r : Fin 256)
    (h : scalarCorrection n b c = mulResidue (digits 2 r.val) (digits 2 r.val)) :
    n = 0 := by
  by_contra hn
  have hf := nontrivial_excluded n b c hn
  rw [h, square_residue] at hf
  contradiction

end FctCubeSeven.C7.Dyadic

end
