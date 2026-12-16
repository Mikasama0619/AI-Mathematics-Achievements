import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

section

/-!
Local descent on the dual elliptic curve of the fourth twist in
Poonen, Schaefer and Stoll. A covering is first made primitive at
one specified prime, without assuming a globally principal denominator.
The two tests use reduction modulo sixteen and at the cubic radical.
-/
namespace FctCubeSeven.C4

open NumberField IsDedekindDomain

section
variable {R K : Type} [CommRing R] [IsDedekindDomain R]
  [CharZero R] [Field K] [Algebra R K] [IsFractionRing R K]

theorem primitive_cover {p : ℕ} [Fact p.Prime] (g : R →+* ZMod p)
    (D A B : R) {X Y z : K} (hx : X ≠ 0)
    (he : Y^2 = X^3+algebraMap R K A*X^2+algebraMap R K B*X)
    (hz : X=algebraMap R K D*z^2) :
    ∃ x y w : R, (g x ≠ 0 ∨ g y ≠ 0) ∧
      w^2 = D^3*x^4 + A*D^2*x^2*y^2 + B*D*y^4 := by
  have hker : RingHom.ker g ≠ ⊥ := by
    intro h
    have hm : (p:R) ∈ RingHom.ker g := by
      rw [RingHom.mem_ker,map_natCast,ZMod.natCast_self]
    rw [h,Ideal.mem_bot] at hm
    exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hm
  let v : HeightOneSpectrum R := ⟨RingHom.ker g,RingHom.ker_isPrime g,hker⟩
  obtain ⟨n,d,hn⟩ := v.exists_primeCompl_mul_eq_or_mul_eq z
  have hd : g d ≠ 0 := d.prop
  have hxy : ∃ x y : R, (g x ≠ 0 ∨ g y ≠ 0) ∧ z * algebraMap R K y = algebraMap R K x := by
    rcases hn with hn|hn
    · exact ⟨n,d,Or.inr hd,hn⟩
    · exact ⟨d,n,Or.inl hd,hn⟩
  obtain ⟨x,y,hxy,hz'⟩ := hxy
  have hzn : z ≠ 0 := by
    intro hz0
    rw [hz0] at hz
    simp [hz] at hx
  let q := Y / z * (algebraMap R K y)^2
  let t := D^3*x^4 + A*D^2*x^2*y^2 + B*D*y^4
  have hs : q^2 = algebraMap R K t := by
    unfold q t
    rw [hz] at he
    simp only [map_add,map_mul,map_pow,← hz']
    field_simp
    linear_combination (algebraMap R K y)^4*he
  obtain ⟨w,hw⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (R := R)
    (K := K) (x := q) (n := 2) (by decide) (IsIntegrallyClosed.isIntegral_iff.mpr ⟨t,hs.symm⟩)
  refine ⟨x,y,w,hxy,?_⟩
  apply IsFractionRing.injective R K
  rw [map_pow,hw]
  exact hs

end

section
private def parity : ZMod 16 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 16) _

private def bad (t : ZMod 16) : Prop := t = 3 ∨ t = 7 ∨ t = 11 ∨ t = 15 ∨ t = 12

private theorem sixteen (D x y w : ZMod 16)
    (hd : D=3 ∨ D=7 ∨ D=11 ∨ D=15) (h : parity x ≠ 0 ∨ parity y ≠ 0)
    (he : w^2 = D^3*x^4+294*D^2*x^2*y^2-343*D*y^4) : False := by
  have hs : ∀ w : ZMod 16, ¬ bad (w^2) := by
    unfold bad
    decide +kernel
  apply hs w
  rw [he]
  clear he
  rcases hd with rfl|rfl|rfl|rfl <;> revert h <;> revert y x <;> unfold bad <;> decide +kernel

variable {K : Type} [Field K] [NumberField K]

private theorem no_dual_two (f : 𝓞 K →+* ZMod 16)
    (D : 𝓞 K) (hD : f D=3 ∨ f D=7 ∨ f D=11 ∨ f D=15)
    {X Y z : K} (hx : X ≠ 0) (he : Y^2=X^3+294*X^2-343*X)
    (hz : X=(D:K)*z^2) : False := by
  have hh : Y^2=X^3+algebraMap (𝓞 K) K 294*X^2+algebraMap (𝓞 K) K (-343)*X := by
    rw [map_neg,map_ofNat,map_ofNat,neg_mul,← sub_eq_add_neg]
    exact he
  obtain ⟨x,y,w,hxy,hw⟩ := primitive_cover (parity.comp f) D 294 (-343) hx hh hz
  apply sixteen (f D) (f x) (f y) (f w) hD hxy
  simpa only [map_pow,map_add,map_mul,map_neg,map_ofNat,neg_mul,sub_eq_add_neg] using congrArg f hw

private theorem residue_seven (θ : 𝓞 K) (hθ : θ^3=7)
    (hn : Ideal.absNorm (Ideal.span {θ})=7) :
    ∃ g : 𝓞 K →+* ZMod 7, ∀ x : 𝓞 K, g x = 0 ↔ θ ∣ x := by
  let I := Ideal.span {θ}
  have ht : θ ≠ 0 := by
    intro h0
    rw [h0] at hθ
    norm_num at hθ
  have hi : I ≠ ⊥ := by simpa [I, Ideal.span_singleton_eq_bot] using ht
  have hfin := Ring.HasFiniteQuotients.finiteQuotient hi
  let _ := Fintype.ofFinite (𝓞 K ⧸ I)
  let _ : Infinite (𝓞 K) := Infinite.of_injective (Nat.cast : ℕ → 𝓞 K) Nat.cast_injective
  have hs : Fintype.card (𝓞 K ⧸ I) = 7 := by
    rw [← Nat.card_eq_fintype_card]
    rw [Ideal.absNorm_apply] at hn
    exact hn
  let e := (ZMod.ringEquivOfPrime _ (by decide : Nat.Prime 7) hs).symm
  refine ⟨e.toRingHom.comp (Ideal.Quotient.mk I),?_⟩
  intro x
  change e (Ideal.Quotient.mk I x) = 0 ↔ θ ∣ x
  rw [map_eq_zero_iff e e.injective,Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_span_singleton

end

section
variable {R : Type} [CommRing R] [IsDomain R]

omit [IsDomain R] in
private theorem seven_root (g : R →+* ZMod 7) {D θ x y w a b : R}
    (hk : ∀ u : R, g u = 0 ↔ θ ∣ u) (hd : g D = -2)
    (he : w^2 = D^3*x^4 + θ*a*D^2*x^2*y^2 - θ*b*D*y^4) :
    θ ∣ x ∧ θ ∣ w := by
  have ht : g θ = 0 := (hk _).mpr (dvd_refl θ)
  have hh : g w ^ 2 = (-2)^3 * g x ^ 4 := by
    simpa only [map_pow,map_sub,map_add,map_mul,ht,hd,zero_mul,add_zero,sub_zero]
      using congrArg g he
  rw [← hk,← hk]
  exact (show ∀ x w : ZMod 7, w^2 = (-2)^3*x^4 → x=0 ∧ w=0 by decide +kernel) _ _ hh

private theorem seven_peel (g : R →+* ZMod 7) {D θ x y w a b : R}
    (hk : ∀ u : R, g u = 0 ↔ θ ∣ u) (ht : θ ≠ 0) (hd : g D = -2)
    (he : w^2 = D^3*x^4 + θ^2*a*D^2*x^2*y^2 - θ^4*b*D*y^4) :
    ∃ s t : R, x=θ*s ∧ t^2 = D^3*s^4 + a*D^2*s^2*y^2 - b*D*y^4 := by
  have h0 : w^2 = D^3*x^4 + θ*(θ*a)*D^2*x^2*y^2 - θ*(θ^3*b)*D*y^4 := by
    linear_combination he
  obtain ⟨⟨s,rfl⟩,⟨t,rfl⟩⟩ := seven_root g hk hd h0
  let e := D^3*s^4+a*D^2*s^2*y^2-b*D*y^4
  have he' : t^2 = θ^2*e := by
    apply mul_left_cancel₀ (pow_ne_zero 2 ht)
    unfold e
    linear_combination he
  have hte : g t ^ 2 = 0 := by
    have hθ : g θ = 0 := (hk _).mpr (dvd_refl θ)
    simpa [hθ]
      using congrArg g he'
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨v,rfl⟩ := (hk t).mp (eq_zero_of_pow_eq_zero hte)
  refine ⟨s,v,rfl,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 ht)
  rw [mul_pow] at he'
  exact he'

private theorem seven_end (g : R →+* ZMod 7) {D θ x y w : R}
    (hk : ∀ u : R, g u = 0 ↔ θ ∣ u) (ht : θ ≠ 0) (hd : g D = -2)
    (hy : g y ≠ 0) (he : w^2 = D^3*x^4 + θ^2*6*D^2*x^2*y^2 - θ*D*y^4) : False := by
  have h0 : w^2 = D^3*x^4 + θ*(θ*6)*D^2*x^2*y^2 - θ*1*D*y^4 := by
    linear_combination he
  obtain ⟨⟨s,rfl⟩,⟨t,rfl⟩⟩ := seven_root g hk hd h0
  have h1 : θ*t^2 = D^3*θ^3*s^4 + θ^3*6*D^2*s^2*y^2 - D*y^4 := by
    apply mul_left_cancel₀ ht
    linear_combination he
  have hθ : g θ = 0 := (hk _).mpr (dvd_refl θ)
  have hy' : (2:ZMod 7) * g y ^ 4 = 0 := by
    have hg := congrArg g h1.symm
    simp only [map_pow,map_add,map_mul,map_sub,hθ,hd] at hg
    linear_combination hg
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact (mul_ne_zero (by decide : (2:ZMod 7) ≠ 0) (pow_ne_zero 4 hy)) hy'

end

section
variable {K : Type} [Field K] [NumberField K]

private theorem no_dual_seven (θ : 𝓞 K) (hθ : θ^3=7)
    (hn : Ideal.absNorm (Ideal.span {θ})=7) {X Y z : K}
    (hx : X ≠ 0) (he : Y^2=X^3+294*X^2-343*X)
    (hz : X= -(2-(θ:K))*z^2) : False := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨g,hk⟩ := residue_seven θ hθ hn
  let D := -(2-θ)
  have hd : g D = -2 := by
    rw [show D = -(2-θ) by rfl,map_neg,map_sub,map_ofNat,(hk θ).mpr (dvd_refl θ),sub_zero]
  have ht : θ ≠ 0 := by
    intro h
    rw [h] at hθ
    norm_num at hθ
  have hh : Y^2=X^3+algebraMap (𝓞 K) K 294*X^2+algebraMap (𝓞 K) K (-343)*X := by
    rw [map_neg,map_ofNat,map_ofNat,neg_mul,← sub_eq_add_neg]
    exact he
  have hz' : X=algebraMap (𝓞 K) K D*z^2 := by
    rw [show D = -(2-θ) by rfl,map_neg,map_sub,map_ofNat]
    exact hz
  obtain ⟨x,y,w,hxy,hw⟩ := primitive_cover g D 294 (-343) hx hh hz'
  have h6 : θ^2*(θ^2*(θ^2*6)) = 294 := by
    rw [show θ^2*(θ^2*(θ^2*6)) = (θ^3)^2*6 by ring,hθ]
    norm_num
  have h9 : θ^4*(θ^4*θ) = 343 := by
    rw [show θ^4*(θ^4*θ) = (θ^3)^3 by ring,hθ]
    norm_num
  rw [← h6,← h9,neg_mul,neg_mul,← sub_eq_add_neg] at hw
  obtain ⟨s,t,hs,hst⟩ := seven_peel g hk ht hd hw
  obtain ⟨u,v,_,huv⟩ := seven_peel g hk ht hd hst
  exact seven_end g hk ht hd (hxy.resolve_left (not_not.mpr ((hk _).mpr ⟨s,hs⟩))) huv

private theorem translate {k : Type} [Field k] [CharZero k] {X Y : k}
    (hx : X ≠ 0) (he : Y^2=X^3+294*X^2-343*X) :
    (-343*Y/X^2)^2=(-343/X)^3+294*(-343/X)^2-343*(-343/X) := by
  field_simp
  linear_combination he

private theorem translate_eq {k : Type} [Field k] [CharZero k] {X r z : k}
    (hr : r^3=7) (hx : X ≠ 0) (hx' : X=(2-r)*r*z^2) :
    -343/X= -(2-r)*(r^4/((2-r)*z))^2 := by
  have hu : 2-r ≠ 0 := by
    intro hu
    rw [hu] at hx'
    simp [hx'] at hx
  have hz : z ≠ 0 := by
    intro hz
    rw [hz] at hx'
    simp [hx'] at hx
  have hr' : r ≠ 0 := by
    intro hh
    rw [hh] at hr
    norm_num at hr
  rw [hx']
  field_simp
  linear_combination (r^6+7*r^3+49)*hr

theorem dual_local (θ : 𝓞 K) (hθ : θ^3=7)
    (f : 𝓞 K →+* ZMod 16) (hf : f θ=7)
    (hn : Ideal.absNorm (Ideal.span {θ})=7)
    {X Y : K} (hx : X ≠ 0) (he : Y^2=X^3+294*X^2-343*X)
    (hc : ∃ i j : Fin 2, ∃ z : K, X=(2-(θ:K))^i.val*(θ:K)^j.val*z^2 ∨
      X= -((2-(θ:K))^i.val*(θ:K)^j.val*z^2)) :
    ∃ z : K, X=z^2 ∨ X= -343*z^2 := by
  have hr : (θ:K)^3=7 := by
    change algebraMap (𝓞 K) K θ ^ 3 = _
    rw [← map_pow,hθ,map_ofNat]
  have ht : (θ:K) ≠ 0 := by
    intro h
    rw [h] at hr
    norm_num at hr
  obtain ⟨i,j,z,hz⟩ := hc
  fin_cases i <;> fin_cases j <;> norm_num at hz
  · rcases hz with hz|hz
    · exact ⟨z,Or.inl hz⟩
    · exfalso
      refine no_dual_two f (-1) ?_ hx he (z := z) ?_
      · rw [map_neg,map_one]
        decide +kernel
      · simpa using hz
  · rcases hz with hz|hz
    · exfalso
      exact no_dual_two f θ (Or.inr (Or.inl hf)) hx he hz
    · refine ⟨z/(θ:K)^4,Or.inr ?_⟩
      rw [hz]
      field_simp
      linear_combination -(z^2*((θ:K)^6+7*(θ:K)^3+49))*hr
  · rcases hz with hz|hz
    · exfalso
      refine no_dual_two f (2-θ) ?_ hx he (z := z) ?_
      · rw [map_sub,map_ofNat,hf]
        decide +kernel
      · change X = algebraMap (𝓞 K) K (2-θ)*z^2
        rw [map_sub,map_ofNat]
        exact hz
    · exfalso
      exact no_dual_seven θ hθ hn hx he (z := z) (by simpa only [neg_mul] using hz)
  · rcases hz with hz|hz
    · exfalso
      exact no_dual_seven θ hθ hn (div_ne_zero (by norm_num) hx)
        (translate hx he) (translate_eq hr hx hz)
    · exfalso
      refine no_dual_two f (-((2-θ)*θ)) ?_ hx he (z := z) ?_
      · rw [map_neg,map_mul,map_sub,map_ofNat,hf]
        decide +kernel
      · change X = algebraMap (𝓞 K) K (-((2-θ)*θ))*z^2
        rw [map_neg,map_mul,map_sub,map_ofNat,neg_mul]
        exact hz

end

end FctCubeSeven.C4

end

section

/-!
A checked Kronecker substitution for homogeneous forms of
degree at most 72. Each term carries its own integral coefficient.
The budget is the sum of the absolute values before cancellation.
Zero at the encoded integer point forces every signed digit to
vanish, including the full exponents by homogeneity.
-/

namespace FctCubeSeven.HK.Kron

open Finset

def radix : ℤ := 19342813113834066795298816

private theorem digits {I : Type} [Fintype I] (a : I → ℤ) (e : I → ℕ)
    (hb : ∑ i, |a i| < radix) (he : ∑ i, a i * radix ^ e i = 0) (m : ℕ) :
    ∑ i ∈ univ.filter (fun i => e i = m), a i = 0 := by
  let c (n : ℕ) := ∑ i, if n ≤ e i then a i * radix ^ (e i - n) else 0
  let d (n : ℕ) := ∑ i, if e i = n then a i else 0
  have hc (n : ℕ) : c n = d n + radix * c (n+1) := by
    unfold c d
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    rcases lt_trichotomy (e i) n with h|h|h
    · simp [not_le.mpr h,h.ne,not_le.mpr (Nat.lt_succ_of_lt h)]
    · simp [h]
    · rw [ite_eq_left h.le,ite_eq_right h.ne',ite_eq_left (show n+1 ≤ e i from h),
        show e i - n = (e i - (n+1))+1 by omega,pow_succ]
      ring
  have hd (n : ℕ) (h : c n = 0) : d n = 0 := by
    apply Int.eq_zero_of_abs_lt_dvd
    · refine ⟨-c (n+1),?_⟩
      rw [mul_neg,eq_neg_iff_add_eq_zero,← hc,h]
    · unfold d
      apply lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _)
      apply lt_of_le_of_lt _ hb
      exact Finset.sum_le_sum fun i _ => by split <;> simp
  have hz (n : ℕ) : c n = 0 := by
    induction n with
    | zero => simpa [c] using he
    | succ n ih =>
      have h := hc n
      rw [hd n ih,zero_add,ih] at h
      exact (mul_eq_zero.mp h.symm).resolve_left (by decide : radix ≠ 0)
  rw [Finset.sum_filter]
  exact hd m (hz m)

variable {k : Type} [CommRing k]

def Cert (x y z : k) (d : ℕ) (b : ℤ) (f : k) (n : ℤ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (a : I → ℤ) (u v w : I → ℕ),
    (∀ i, u i + v i + w i = d) ∧
    b = ∑ i, |a i| ∧
    f = ∑ i, (a i : k)*x^u i*y^v i*z^w i ∧
    n = ∑ i, a i * radix ^ (v i + 73*w i)

variable {x y z : k} {d t : ℕ} {b c m n : ℤ} {f g : k}

theorem Cert.mono (x y z : k) (r : ℤ) (u v w : ℕ) :
    Cert x y z (u+v+w) |r| ((r:k)*x^u*y^v*z^w) (r * radix^(v+73*w)) := by
  refine ⟨Unit,inferInstance,fun _ => r,fun _ => u,fun _ => v,fun _ => w,?_⟩
  simp

theorem const (x y z : k) (r : ℤ) : Cert x y z 0 |r| (r : k) r := by
  simpa using Cert.mono x y z r 0 0 0

theorem number (x y z : k) (r : ℕ) : Cert x y z 0 (r : ℤ) (r : k) (r : ℤ) := by
  simpa only [Int.cast_natCast,abs_of_nonneg (Int.natCast_nonneg r)] using const x y z r

theorem first (x y z : k) : Cert x y z 1 1 x 1 := by
  simpa using Cert.mono x y z 1 1 0 0

theorem second (x y z : k) : Cert x y z 1 1 y radix := by
  simpa using Cert.mono x y z 1 0 1 0

theorem third (x y z : k) : Cert x y z 1 1 z (radix^73) := by
  simpa using Cert.mono x y z 1 0 0 1

theorem Cert.add (h : Cert x y z d b f n) (k' : Cert x y z d c g m) :
    Cert x y z d (b+c) (f+g) (n+m) := by
  obtain ⟨I,_,a,u,v,w,ha,rb,rf,rn⟩ := h
  obtain ⟨J,_,a',u',v',w',ha',rc,rg,rm⟩ := k'
  refine ⟨I ⊕ J,inferInstance,Sum.elim a a',Sum.elim u u',Sum.elim v v',Sum.elim w w',?_⟩
  refine ⟨fun i => ?_,?_⟩
  · cases i with
    | inl i => exact ha i
    | inr i => exact ha' i
  · simp only [rb,rf,rn,rc,rg,rm,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,and_self]

theorem Cert.neg (h : Cert x y z d b f n) : Cert x y z d b (-f) (-n) := by
  obtain ⟨I,_,a,u,v,w,ha,rb,rf,rn⟩ := h
  refine ⟨I,inferInstance,fun i => -a i,u,v,w,ha,?_⟩
  simp only [rb,rf,rn,Int.cast_neg,neg_mul,abs_neg,Finset.sum_neg_distrib,and_self]

theorem Cert.sub (h : Cert x y z d b f n) (k' : Cert x y z d c g m) :
    Cert x y z d (b+c) (f-g) (n-m) := by
  simpa only [sub_eq_add_neg] using h.add k'.neg

theorem Cert.mul (h : Cert x y z d b f n) (k' : Cert x y z t c g m) :
    Cert x y z (d+t) (b*c) (f*g) (n*m) := by
  obtain ⟨I,_,a,u,v,w,ha,rb,rf,rn⟩ := h
  obtain ⟨J,_,a',u',v',w',ha',rc,rg,rm⟩ := k'
  refine ⟨I × J,inferInstance,fun i => a i.1*a' i.2,fun i => u i.1+u' i.2,
    fun i => v i.1+v' i.2,fun i => w i.1+w' i.2,?_,?_,?_,?_⟩
  · intro i
    dsimp only
    have := ha i.1
    have := ha' i.2
    omega
  · rw [rb,rc,Fintype.sum_prod_type,Finset.sum_mul_sum]
    simp only [abs_mul]
  · rw [rf,rg,Fintype.sum_prod_type,Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Int.cast_mul,pow_add]
    ring
  · rw [rn,rm,Fintype.sum_prod_type,Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show v i + v' j + 73*(w i+w' j) = (v i+73*w i)+(v' j+73*w' j) by ring,pow_add]
    ring

theorem Cert.pow (h : Cert x y z d b f n) (p : ℕ) :
    Cert x y z (d*p) (b^p) (f^p) (n^p) := by
  induction p with
  | zero => simpa using const x y z 1
  | succ p ih => simpa only [Nat.mul_succ,pow_succ] using ih.mul h

theorem Cert.vanish (h : Cert x y z d b f n) (hd : d ≤ 72)
    (hb : b < radix) (hn : n = 0) : f = 0 := by
  obtain ⟨I,_,a,u,v,w,ha,rb,rf,rn⟩ := h
  let e := fun i => v i + 73*w i
  rw [rb] at hb
  rw [rn] at hn
  rw [rf, ← Finset.sum_fiberwise_of_maps_to (fun _ => Finset.mem_image_of_mem e)]
  refine Finset.sum_eq_zero ?_
  intro j hj
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
  have hz := digits a e hb hn (e i)
  calc
    _ = ∑ t ∈ univ.filter (fun l => e l = e i), (a t:k)*(x^u i*y^v i*z^w i) := by
      refine Finset.sum_congr rfl ?_
      intro l hl
      have he := (Finset.mem_filter.mp hl).2
      unfold e at he
      have hi := ha i
      have hl' := ha l
      rw [show u l = u i by omega,show v l = v i by omega,show w l = w i by omega]
      ring
    _ = 0 := by rw [←Finset.sum_mul,← Int.cast_sum,hz,Int.cast_zero,zero_mul]

theorem agree (h : Cert x y z d b f n) (k' : Cert x y z d c g m) (hd : d ≤ 72)
    (hb : b+c < radix) (hn : n = m) : f = g :=
  sub_eq_zero.mp ((h.sub k').vanish hd hb (sub_eq_zero.mpr hn))

end FctCubeSeven.HK.Kron

end
