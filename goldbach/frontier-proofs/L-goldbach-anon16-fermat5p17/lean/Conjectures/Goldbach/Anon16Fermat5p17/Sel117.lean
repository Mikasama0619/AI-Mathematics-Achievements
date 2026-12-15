import Conjectures.Goldbach.Anon16Fermat5p17.Sel040
import Conjectures.Goldbach.Anon16Fermat5p17.Sel107
import Mathlib.NumberTheory.NumberField.Basic
import Conjectures.Goldbach.Anon16Fermat5p17.Sel003
import Conjectures.Goldbach.Anon16Fermat5p17.Sel027
import Mathlib.RingTheory.Polynomial.GaussLemma
import Conjectures.Goldbach.Anon16Fermat5p17.SelWord
import Conjectures.Goldbach.Anon16Fermat5p17.Sel001
import Conjectures.Goldbach.Anon16Fermat5p17.Sel071

section

/- Source: adapted from Conjectures.Goldbach.Anon16Fermat5p13.A108 and Stoll section 8. -/

/- Adapted from Anon16Fermat5p11.Part108 by bangbangcow. -/
noncomputable section
namespace Fermat517.C17
open F517Half NumberField
open LocalTwo (B M up down downKer)
open scoped NumberField nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]

private theorem odd_int_unit {D : Type*} [CommRing D] {b : D}
    (hb : b^17=2) (hp : Prime b) (m : M) : ¬ b ∣ Int.castRingHom D m.val := by
  have hu : (m.val : ZMod 2) ≠ 0 := m.prop
  have he : (m.val : ZMod 2) = 1 := (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide) _ hu
  have hd : (2:ℤ) ∣ m.val-1 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (by rw [Int.cast_sub,he,Int.cast_one,sub_self])
  have hz := map_dvd (Int.castRingHom D) hd
  rw [map_sub,map_one,map_ofNat] at hz
  have h2 : b ∣ (2:D) := hb ▸ dvd_pow_self b (by decide : 17 ≠ 0)
  intro h
  apply hp.not_isUnit
  apply isUnit_of_dvd_one
  simpa only [sub_sub_cancel] using dvd_sub h (h2.trans hz)

variable {b : 𝓞 K} [(Ideal.span {b}).IsPrime]
abbrev RingAt (b : 𝓞 K) [(Ideal.span {b}).IsPrime] := Localization.AtPrime (Ideal.span {b})


theorem dyadic_at_prime (hb : b^17=2) (hp : Prime b) :
    ∃ (_alg : Algebra (RingAt b) K) (ι : B →+* (RingAt b)),
      IsScalarTower (𝓞 K) (RingAt b) K ∧ IsIntegrallyClosedIn (RingAt b) K ∧
      Dyadic ι down ((algebraMap (𝓞 K) (RingAt b)) b) ∧ Function.Injective (algebraMap (RingAt b) K) ∧
      (algebraMap (RingAt b) K).comp ι = (algebraMap ℚ K).comp up ∧
      (∀ d : (RingAt b), ¬(algebraMap (𝓞 K) (RingAt b)) b ∣ d → IsUnit d) ∧
      (∀ x : 𝓞 K, ¬ b ∣ x → ¬(algebraMap (𝓞 K) (RingAt b)) b ∣ (algebraMap (𝓞 K) (RingAt b)) x) := by
  let P : Ideal (𝓞 K) := Ideal.span {b}
  let S := P.primeCompl
  have hS : S ≤ (𝓞 K)⁰ := P.primeCompl_le_nonZeroDivisors
  have hunit (s : S) : IsUnit (algebraMap (𝓞 K) K s.val) :=
    isUnit_iff_ne_zero.mpr (map_ne_zero_iff _ (IsFractionRing.injective _ _)
      |>.mpr (nonZeroDivisors.ne_zero (hS s.property)))
  let j : (RingAt b) →+* K := IsLocalization.lift hunit
  let alg : Algebra (RingAt b) K := j.toAlgebra
  have ht : IsScalarTower (𝓞 K) (RingAt b) K :=
    IsScalarTower.of_algebraMap_eq (fun x => (IsLocalization.lift_eq (S:=(RingAt b)) hunit x).symm)
  let _ := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization S (RingAt b) K
  let _ := isIntegrallyClosed_of_isLocalization (RingAt b) S hS
  have hcl : IsIntegrallyClosedIn (RingAt b) K := inferInstance
  have hmax : Ideal.span {(algebraMap (𝓞 K) (RingAt b)) b} = IsLocalRing.maximalIdeal (RingAt b) := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (Ideal.span {b}) (RingAt b),
        Ideal.map_span,Set.image_singleton]
  have hprime : Prime ((algebraMap (𝓞 K) (RingAt b)) b) := by
    have hne := (map_ne_zero_iff _ (IsLocalization.injective (RingAt b) hS)).mpr hp.ne_zero
    rw [←Ideal.span_singleton_prime hne,hmax]
    infer_instance
  have hb' : ((algebraMap (𝓞 K) (RingAt b)) b)^17=2 := by rw [←map_pow,hb,map_ofNat]
  have hu (d : (RingAt b)) (hd : ¬(algebraMap (𝓞 K) (RingAt b)) b ∣ d) : IsUnit d := by
    rw [← IsLocalRing.notMem_maximalIdeal,←hmax,Ideal.mem_span_singleton]; exact hd
  let ι : B →+* (RingAt b) := IsLocalization.lift (fun m : M => hu _ (odd_int_unit hb' hprime m))
  have hι : Dyadic ι down ((algebraMap (𝓞 K) (RingAt b)) b) := by
    refine ⟨hprime,hb',?_,?_⟩
    · intro x hx
      simpa only [map_ofNat] using map_dvd ι (downKer.mp hx)
    · intro x hx hd
      have h1 : down x=1 := (show ∀ z : ZMod 2, z ≠ 0 → z=1 by decide) _ hx
      have h := map_dvd ι (downKer.mp (show down (x-1)=0 by rw [map_sub,map_one,h1,sub_self]))
      rw [map_ofNat,map_sub,map_one] at h
      have h2 : (algebraMap (𝓞 K) (RingAt b)) b ∣ (2:(RingAt b)) := hb' ▸ dvd_pow_self _ (by decide : 17 ≠ 0)
      apply hprime.not_isUnit
      apply isUnit_of_dvd_one
      simpa only [sub_sub_cancel] using dvd_sub hd (h2.trans h)
  refine ⟨alg,ι,ht,hcl,hι,IsFractionRing.injective _ _,?_,hu,?_⟩
  · exact IsLocalization.ringHom_ext M (RingHom.ext_int _ _)
  · intro x hx hd
    have h : IsUnit ((algebraMap (𝓞 K) (RingAt b)) x) := (IsLocalization.AtPrime.isUnit_to_map_iff (RingAt b) P x).mpr
      (show x ∉ Ideal.span {b} by rwa [Ideal.mem_span_singleton])
    exact hprime.not_isUnit (isUnit_of_dvd_one (hd.trans h.dvd))

end Fermat517.C17

end
end

section

/- Source: adapted from Conjectures.Goldbach.Anon16Fermat5p13.A109 and Stoll section 8. -/

/- Adapted from Anon16Fermat5p11.Part109 by bangbangcow. -/
/-! Extracting an ideal half, adapted from our verified 5p7 Part060. -/
section
namespace F517Half.Ideals
variable {R : Type*} [CommRing R]

theorem squareOfCoprime {H K Q : Ideal R} (hc : H ⊔ K = ⊤) (hp : H*K = Q^2) :
    (H ⊔ Q)^2 = H := by
  apply le_antisymm
  · rw [sq, Ideal.mul_sup, Ideal.sup_mul, Ideal.sup_mul]
    exact sup_le (sup_le Ideal.mul_le_left Ideal.mul_le_right)
      (sup_le Ideal.mul_le_left (by rw [← sq,← hp]; exact Ideal.mul_le_left))
  · calc
      H = H*(H ⊔ K) := by rw [hc,Ideal.mul_top]
      _ = H*H ⊔ Q^2 := by rw [Ideal.mul_sup,hp]
      _ ≤ (H ⊔ Q)^2 := by
        rw [sq,sq,Ideal.mul_sup,Ideal.sup_mul,Ideal.sup_mul]
        exact sup_le (le_sup_of_le_left le_sup_left) (le_sup_of_le_right le_sup_right)

theorem quadSpan {u l t g a : R} (hc : IsCoprime u (l+t)) :
    Ideal.span {u*a,t*a,l*a,g*a} = Ideal.span {a} := by
  apply le_antisymm
  · rw [Ideal.span_le]
    intro x hx
    rw [SetLike.mem_coe,Ideal.mem_span_singleton]
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> exact dvd_mul_left _ _
  · rw [Ideal.span_singleton_le_iff_mem]
    let P := Ideal.span {u*a,t*a,l*a,g*a}
    change a ∈ P
    obtain ⟨c,d,he⟩ := hc
    have h1 : u*a ∈ P := Ideal.subset_span (by simp)
    have h2 : l*a ∈ P := Ideal.subset_span (by simp)
    have h3 : t*a ∈ P := Ideal.subset_span (by simp)
    rw [show a=c*(u*a)+d*(l*a+t*a) by linear_combination -a*he]
    exact P.add_mem (P.mul_mem_left _ h1) (P.mul_mem_left _ (P.add_mem h2 h3))

def aux (u g m w l t : R) : Ideal R := Ideal.span {m*l-u*w,m*g-w*t}

theorem auxLeft {u g l t : R} (h : l*t = u*g) (hc : IsCoprime u (l+t)) (m w : R) :
    Ideal.span {u,l} * aux u g m w l t = Ideal.span {m*l-u*w} := by
  unfold aux
  rw [Ideal.span_pair_mul_span_pair,
    show u*(m*g-w*t)=t*(m*l-u*w) by linear_combination -m*h,
    show l*(m*g-w*t)=g*(m*l-u*w) by linear_combination -w*h]
  exact quadSpan hc

theorem auxNorm {u g l t m w q : R} (h : l*t=u*g) (hc : IsCoprime u (l+t))
    (hn : g*m^2-(l+t)*m*w+u*w^2 = q^2) :
    aux u g m w l t * aux u g m w t l = Ideal.span {q}^2 := by
  unfold aux
  rw [Ideal.span_pair_mul_span_pair,Ideal.span_singleton_pow,← hn]
  let n := g*m^2-(l+t)*m*w+u*w^2
  rw [show (m*l-u*w)*(m*t-u*w)=u*n by unfold n;linear_combination m^2*h,
    show (m*l-u*w)*(m*g-w*l)=l*n by unfold n;linear_combination m*w*h,
    show (m*g-w*t)*(m*t-u*w)=t*n by unfold n;linear_combination m*w*h,
    show (m*g-w*t)*(m*g-w*l)=g*n by unfold n;linear_combination w^2*h]
  exact quadSpan (l:=t) (t:=l) (by rw [add_comm t];exact hc)

end F517Half.Ideals
end

section
namespace F517Half.Ideals
open Polynomial

theorem vanishesTwice {f u r m q : ℚ[X]} {P : Ideal ℚ[X]}
    (hsep : IsCoprime f (derivative f)) (hn : r^2-u*q^2=f*m^2)
    (hr : r ∈ P) (hq : q ∈ P) (hm : f*m ∈ P) : m^2 ∈ P := by
  have hd := congrArg derivative hn
  simp only [map_sub, derivative_mul, derivative_pow,Nat.cast_ofNat,map_ofNat] at hd
  have h2 : derivative f * m^2 ∈ P := by
    rw [show derivative f*m^2 = (2*derivative r)*r -
        (derivative u*q+2*u*derivative q)*q - (2*derivative m)*(f*m)
      by linear_combination -hd]
    exact P.sub_mem (P.sub_mem (P.mul_mem_left _ hr) (P.mul_mem_left _ hq)) (P.mul_mem_left _ hm)
  obtain ⟨a,b,he⟩ := hsep
  rw [show m^2=(a*m)*(f*m)+b*(derivative f*m^2) by linear_combination -(m^2)*he]
  exact P.add_mem (P.mul_mem_left _ hm) (P.mul_mem_left _ h2)

theorem traceTop {f u v g m w q : ℚ[X]} (P : Ideal ℚ[X])
    (hf : f=v^2-u*g) (hsep : IsCoprime f (derivative f))
    (hp : IsCoprime m w) (hn : g*m^2+2*v*m*w+u*w^2=q^2)
    (hr : m*v+u*w ∈ P) (hk : m*g+v*w ∈ P) (hq : q^2 ∈ P) : P = ⊤ := by
  have hq' : q ∈ P.radical := ⟨2,hq⟩
  have hm : m ∈ P.radical := by
    apply Ideal.mem_radical_of_pow_mem (m:=2)
    apply vanishesTwice (u:=u) hsep _ (Ideal.le_radical hr) hq'
    · rw [show f*m = v*(m*v+u*w)-u*(m*g+v*w) by rw [hf];ring]
      exact Ideal.le_radical (P.sub_mem (P.mul_mem_left _ hr) (P.mul_mem_left _ hk))
    · rw [hf]; linear_combination u*hn
  have hw : w ∈ P.radical := by
    apply Ideal.mem_radical_of_pow_mem (m:=2)
    apply vanishesTwice (u:=g) hsep _ (Ideal.le_radical hk) hq'
    · rw [show f*w = v*(m*g+v*w)-g*(m*v+u*w) by rw [hf];ring]
      exact Ideal.le_radical (P.sub_mem (P.mul_mem_left _ hk) (P.mul_mem_left _ hr))
    · rw [hf]; linear_combination g*hn
  obtain ⟨a,b,h⟩ := hp
  rw [← Ideal.radical_eq_top,Ideal.eq_top_iff_one]
  exact h ▸ P.radical.add_mem (P.radical.mul_mem_left a hm) (P.radical.mul_mem_left b hw)

theorem traceAux {R : Type*} [CommRing R] (φ : ℚ[X] →+* R)
    {f u v g m w q : ℚ[X]} {l t : R} (hf : f=v^2-u*g)
    (hsep : IsCoprime f (derivative f)) (hp : IsCoprime m w)
    (hn : g*m^2+2*v*m*w+u*w^2=q^2)
    (hlt : l+t=φ (-2*v))
    (ha : aux (φ u) (φ g) (φ m) (φ w) l t * aux (φ u) (φ g) (φ m) (φ w) t l =
        Ideal.span {φ q}^2) :
    aux (φ u) (φ g) (φ m) (φ w) l t ⊔ aux (φ u) (φ g) (φ m) (φ w) t l = ⊤ := by
  let H := aux (φ u) (φ g) (φ m) (φ w) l t
  let K := aux (φ u) (φ g) (φ m) (φ w) t l
  let P := (H ⊔ K).comap φ
  have h2 : IsUnit (2:ℚ[X]) := by
    convert (isUnit_iff_ne_zero.mpr (show (2:ℚ) ≠ 0 by norm_num)).map (C : ℚ →+* ℚ[X]) using 1
    rw [map_ofNat]
  obtain ⟨b,hb⟩ := h2.exists_left_inv
  have hr : m*v+u*w ∈ P := by
    have h1 : φ m*l-φ u*φ w ∈ H := Ideal.subset_span (by simp)
    have h3 : φ m*t-φ u*φ w ∈ K := Ideal.subset_span (by simp)
    have h4 : -(2*(m*v+u*w)) ∈ P := by
      change φ _ ∈ H ⊔ K
      rw [show φ (-(2*(m*v+u*w))) = (φ m*l-φ u*φ w)+(φ m*t-φ u*φ w) by
        simp only [map_mul,map_add,map_neg,map_ofNat] at hlt ⊢
        linear_combination -(φ m)*hlt]
      exact Submodule.mem_sup.mpr ⟨_,h1,_,h3,rfl⟩
    have h5 := P.mul_mem_left b (P.neg_mem h4)
    rwa [neg_neg,← mul_assoc,hb,one_mul] at h5
  have hk : m*g+v*w ∈ P := by
    have h1 : φ m*φ g-φ w*t ∈ H := Ideal.subset_span (by simp)
    have h3 : φ m*φ g-φ w*l ∈ K := Ideal.subset_span (by simp)
    have h4 : 2*(m*g+v*w) ∈ P := by
      change φ _ ∈ H ⊔ K
      rw [show φ (2*(m*g+v*w)) = (φ m*φ g-φ w*t)+(φ m*φ g-φ w*l) by
        simp only [map_mul,map_add,map_neg,map_ofNat] at hlt ⊢
        linear_combination (φ w)*hlt]
      exact Submodule.mem_sup.mpr ⟨_,h1,_,h3,rfl⟩
    have h5 := P.mul_mem_left b h4
    rwa [← mul_assoc,hb,one_mul] at h5
  have hq : q^2 ∈ P := by
    change φ (q^2) ∈ H ⊔ K
    rw [map_pow,← Ideal.span_singleton_le_iff_mem,← Ideal.span_singleton_pow, ← ha]
    exact Ideal.mul_le_left.trans le_sup_left
  have htop := traceTop P hf hsep hp hn hr hk hq
  have h1 := (Ideal.eq_top_iff_one P).mp htop
  change φ 1 ∈ H ⊔ K at h1
  rw [map_one] at h1
  exact (Ideal.eq_top_iff_one _).mpr h1
end F517Half.Ideals
end

section
namespace F517Half.Ideals
open Polynomial

theorem primitiveHalf {u v g m w q : ℚ[X]} (hq : q ≠ 0)
    (hn : g*m^2 + 2*v*m*w + u*w^2 = q^2) :
    ∃ a b c : ℚ[X], c ≠ 0 ∧ IsCoprime a b ∧ g*a^2+2*v*a*b+u*b^2=c^2 := by
  let d := GCDMonoid.gcd m w
  have hm : d ∣ m := gcd_dvd_left _ _
  have hw : d ∣ w := gcd_dvd_right _ _
  have hd : d ∣ q := by
    apply (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    rw [← hn]
    obtain ⟨a,ha⟩ := hm
    obtain ⟨b,hb⟩ := hw
    rw [ha,hb]
    exact ⟨g*a^2 + 2*v*a*b + u*b^2,by ring⟩
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hq hd
  obtain ⟨c,hc⟩ := hd
  have hc0 : c ≠ 0 := by intro e; exact hq (by rw [hc,e,mul_zero])
  refine ⟨m/d,w/d,c,hc0,isCoprime_div_gcd_div_gcd_of_gcd_ne_zero hd0,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 hd0)
  calc
    _ = g*(d*(m/d))^2 + 2*v*(d*(m/d))*(d*(w/d)) + u*(d*(w/d))^2 := by ring
    _ = _ := by rw [EuclideanDomain.mul_div_cancel' hd0 hm, EuclideanDomain.mul_div_cancel' hd0 hw,
        hn,hc,mul_pow]

theorem primitiveForm {f u v : ℚ[X]} (hu : u ≠ 0) (hd : u ∣ f-v^2)
    {r m q : ℚ[X]} (hq : q ≠ 0) (hr : u ∣ r-v*m) (hn : r^2-u*q^2=f*m^2) :
    ∃ g m w q : ℚ[X], f=v^2-u*g ∧ q ≠ 0 ∧ IsCoprime m w ∧ g*m^2+2*v*m*w+u*w^2=q^2 := by
  obtain ⟨g,hg⟩ := (dvd_sub_comm.mp hd)
  have hf : f=v^2-u*g := by linear_combination -hg
  obtain ⟨w,hw⟩ := hr
  have he : r = v*m+u*w := by linear_combination hw
  rw [he,hf] at hn
  have hh : g*m^2+2*v*m*w+u*w^2=q^2 := by
    apply mul_left_cancel₀ hu
    linear_combination hn
  obtain ⟨a,b,c,hc,hcop,heq⟩ := primitiveHalf hq hh
  exact ⟨g,a,b,c,hf,hc,hcop,heq⟩

theorem halvePrimitive {f u v g m w q : ℚ[X]}
    (hu : u ≠ 0) (hcop : IsCoprime f u) (hsep : IsCoprime f (derivative f))
    (hf : f=v^2-u*g) (hq : q ≠ 0) (hp : IsCoprime m w) (hn : g*m^2+2*v*m*w+u*w^2=q^2) :
    ∃ (J : Ideal (Curve f)) (s : Curve f), s ≠ 0 ∧ pairIdeal f u v * J^2 = Ideal.span {s} := by
  let φ := embed f
  let l := sectionY f v
  let t := star l
  have hsum : l+t = φ (-2*v) := by
    change (⟨-v,1⟩ : Curve f) + star (⟨-v,1⟩ : Curve f) = (⟨-2*v,0⟩ : Curve f)
    rw [QuadraticAlgebra.star_mk]
    ext <;> simp;ring
  have hprod : l*t = φ u * φ g := by
    change l*star l = _
    rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star,← map_mul]
    apply congrArg φ
    rw [QuadraticAlgebra.norm_def]
    change (-v)*(-v) + 0*(-v)*1 - f*1*1 = u*g
    rw [hf];ring
  have hc : IsCoprime (φ u) (l+t) := by
    rw [hsum]
    apply IsCoprime.map
    have h2 : IsUnit (-2:ℚ[X]) := by
      convert (isUnit_iff_ne_zero.mpr (show (-2:ℚ) ≠ 0 by norm_num)).map (C : ℚ →+* ℚ[X]) using 1
      rw [map_neg,map_ofNat]
    apply IsCoprime.symm
    apply (isCoprime_mul_unit_left_left h2 _ _).mpr
    obtain ⟨a,b,he⟩ := hcop
    rw [hf] at he
    exact ⟨a*v,b-a*g,by linear_combination he⟩
  have hn' : φ g * φ m^2-(l+t)*φ m*φ w+φ u*φ w^2=φ q^2 := by
    rw [hsum]
    have hh := congrArg φ hn
    simp only [map_add,map_neg,map_mul,map_pow,map_ofNat] at hh ⊢
    linear_combination hh
  have he := auxNorm hprod hc hn'
  have ht := traceAux φ hf hsep hp hn hsum he
  have hs := squareOfCoprime ht he
  refine ⟨_,_,?_,hs ▸ auxLeft hprod hc (φ m) (φ w)⟩
  intro hz
  have hN : (φ m*l-φ u*φ w)*(φ m*t-φ u*φ w)=φ (u*q^2) := by
    rw [map_mul,map_pow,← hn']
    linear_combination (φ m)^2*hprod
  rw [hz,zero_mul] at hN
  have ho := congrArg QuadraticAlgebra.re hN
  exact mul_ne_zero hu (pow_ne_zero _ hq) (show 0=u*q^2 from ho).symm


theorem halveSmall {f u v : ℚ[X]} (hf : f.Monic) (hd : f.natDegree = 17)
    (hsep : IsCoprime f (derivative f)) (hu : u.Monic)
    (lo : 1 ≤ u.natDegree)
    (hcop : IsCoprime f u) (hp : u ∣ f-v^2)
    (hsq : IsSquare (AdjoinRoot.mk f ((-1)^u.natDegree*u))) :
    ∃ (J : Ideal (Curve f)) (s : Curve f), s ≠ 0 ∧ pairIdeal f u v * J^2 = Ideal.span {s} := by
  rcases Nat.even_or_odd u.natDegree with he|ho
  · rw [he.neg_one_pow,one_mul] at hsq
    obtain ⟨D⟩ := CInterp.halfFromSquare hf hd hu lo (dvd_refl u) rfl hcop hp hsq
    obtain ⟨g,m,w,q,hform,hq,hprim,hn⟩ := primitiveForm hu.ne_zero hp D.hq D.hpoint D.hnorm
    exact halvePrimitive hu.ne_zero hcop hsep hform hq hprim hn
  · rw [ho.neg_one_pow,neg_one_mul] at hsq
    obtain ⟨D⟩ := CInterp.halfFromSquare hf hd hu lo (dvd_neg.mpr (dvd_refl u))
      (natDegree_neg _) hcop hp hsq
    have hu' := neg_ne_zero.mpr hu.ne_zero
    obtain ⟨g,m,w,q,hform,hq,hprim,hn⟩ := primitiveForm hu' (neg_dvd.mpr hp)
      D.hq (neg_dvd.mpr D.hpoint) D.hnorm
    have hc : IsCoprime f (-u) := by
      obtain ⟨a,b,h⟩ := hcop
      exact ⟨a,-b, by rw [neg_mul_neg,h]⟩
    have hh := halvePrimitive hu' hc hsep hform hq hprim hn
    unfold pairIdeal at hh ⊢
    rw [map_neg,Ideal.span_insert_neg] at hh
    exact hh

end F517Half.Ideals
end

end

section

/- Source: adapted from Conjectures.Goldbach.Anon16Fermat5p13.A110 and Stoll section 8. -/

/- Adapted from Anon16Fermat5p11.Part110 by bangbangcow. -/
namespace F517Half.COverlap
open Polynomial GoodTwo CLocalTwo
open LocalTwo (B upP downP up down translate)
noncomputable section

theorem translateStar {D E : Type*} [CommRing D] [CommRing E] (φ : D →+* E)
    {A B : D} {F G : E} (c : E)
    (ha : φ A = F+G*c-c^2) (hb : φ B = G-2*c)
    (x : QuadraticAlgebra D A B) :
    translate φ c ha hb (star x) = star (translate φ c ha hb x) := by
  apply QuadraticAlgebra.ext
  · change φ (star x).re - c*φ (star x).im = φ x.re - c*φ x.im + G*φ x.im
    rw [QuadraticAlgebra.re_star,QuadraticAlgebra.im_star,map_add,map_mul,hb,map_neg]; ring
  · change φ (star x).im = -φ x.im
    rw [QuadraticAlgebra.im_star,map_neg]

theorem incStar (x : Integral) : inc (star x) = star (inc x) := by
  unfold inc
  apply translateStar

theorem redStar (x : Integral) : red (star x) = star (red x) := by
  unfold red
  apply translateStar

abbrev barFiber : Fiber ≃ₐ[K[X]] Fiber := QuadraticAlgebra.starAlgEquiv

theorem fiberConj (I : Ideal Rational) :
    (((I.map (Ideals.conjugate c17f)).comap inc).map red) =
      ((I.comap inc).map red).map barFiber := by
  apply Ideal.ext
  intro y
  rw [Ideal.mem_map_iff_of_surjective _ redSurj,
    Ideal.mem_map_iff_of_surjective _ barFiber.surjective]
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [Ideal.mem_comap,Ideal.mem_map_iff_of_surjective _
      (Ideals.conjugate c17f).surjective] at hx
    obtain ⟨z,hz,he⟩ := hx
    change star z = inc x at he
    have hm : star x ∈ I.comap inc := by
      rw [Ideal.mem_comap,incStar,←he,star_star]; exact hz
    exact ⟨red (star x),Ideal.mem_map_of_mem red hm,by
      change star (red (star x)) = red x
      rw [redStar,star_star]⟩
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨x,hx,rfl⟩ := (Ideal.mem_map_iff_of_surjective _ redSurj).mp hu
    refine ⟨star x,?_,redStar x⟩
    rw [Ideal.mem_comap,incStar]
    exact Ideal.mem_map_of_mem (Ideals.conjugate c17f) (show inc x ∈ I from hx)

theorem affineRed (p : B[X]) :
    red (affine p) = algebraMap K[X] Fiber (p.map down) := by
  apply QuadraticAlgebra.ext
  · change downP p - 0*downP 0 = downP p
    rw [zero_mul,sub_zero]
  · exact map_zero downP

theorem pin_fiber {I : Ideal Rational} {p : B[X]} (hi : Pinned I p) (hp : p.Monic)
    {g : Fiber} (hg : ((I.comap inc).map CLocalTwo.red)^exponent=Ideal.span {g}) :
    g.norm=(p.map down)^exponent := by
  let _ := ASDomain chartSeventeen
  have hn : red (affine p) ≠ 0 := by
    rw [affineRed]
    exact (map_ne_zero_iff _ QuadraticAlgebra.algebraMap_injective).mpr (hp.map down).ne_zero
  have h := congrArg (fun J : Ideal Rational => ((J.comap inc).map red)^exponent) hi
  rw [contractMul,Ideal.map_mul,fiberConj,mul_pow,←Ideal.map_pow barFiber,hg,Ideal.map_span,
      Set.image_singleton,Ideal.span_singleton_mul_span_singleton,contractPrimitive hn,
      Ideal.map_span,Set.image_singleton,affineRed,Ideal.span_singleton_pow,
      ←map_pow,Ideal.span_singleton_eq_span_singleton] at h
  obtain ⟨u,hu⟩ := h
  rw [LocalTwo.fiber_unit u.isUnit,mul_one] at hu
  change g * star g = _ at hu
  rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star] at hu
  exact QuadraticAlgebra.algebraMap_injective hu

end
end F517Half.COverlap

end

section

/- Source: adapted from Conjectures.Goldbach.Anon16Fermat5p13.A111 and Stoll section 8. -/

/- Adapted from Anon16Fermat5p11.Part111 by bangbangcow. -/
namespace F517Half.COverlap
open Polynomial Ideals CLocalTwo F517Profile
open LocalTwo (B upP up down downKer upInj)
noncomputable section

def Origin (I : Ideal Rational) (p : B[X]) (H : Integral) (k d i : ℕ) :=
  0<k ∧ (i=1 ∨ i=8) ∧ p.Monic ∧ p.natDegree=d ∧ Pinned I p ∧
    Near (I.comap inc) k H ∧ H.norm.natDegree=d ∧ IsUnit (H.norm.coeff d) ∧
    Perturb down k d i (C (H.norm.coeff d)*p) H.norm ∧
    (i = 1 → d = 2 ∧ H.norm = (X-C 5)*(X-C 5) ∧ p.eval 5 = 0)

theorem pinP : Pinned pointP (X-C 5) := by
  rw [←finiteP]
  exact pin_pair (finiteDiv (by norm_num))

theorem finite_near {x y u : B} {k : ℕ} (he : y^2+390625*y=x^17+5^16) (hz : down y=0)
    (hx : x = 5 + 2^k*u) :
    Near ((finiteI x y * pointP.map (conjugate c17f)).comap inc) k (affine (X-C 5)) := by
  have hx' := finite_lift he hz hx
  let J := pointP.map (conjugate c17f)
  have hh : (pointP*J).comap inc ≤ (finiteI x y * J).comap inc ⊔ Ideal.span {(2:Integral)^k} := by
    rw [contractMul,contractMul]
    refine le_trans (Ideal.mul_mono hx' le_rfl) ?_
    rw [Ideal.sup_mul]
    exact sup_le le_sup_left (Ideal.mul_le_left.trans le_sup_right)
  have hf : affine (X-C 5) ∈ (pointP*J).comap inc := by
    rw [Ideal.mem_comap,show pointP*J = _ from pinP]
    exact Ideal.subset_span (by simp)
  obtain ⟨t,ht,r,hr,he'⟩ := Submodule.mem_sup.mp (hh hf)
  obtain ⟨e,hd⟩ := Ideal.mem_span_singleton.mp hr
  exact ⟨t,ht,e,by rw [←he',hd]⟩

theorem finite_origin {x y : B} (he : y^2+390625*y=x^17+5^16)
    (hz : down y=0) (hn : x ≠ 5) :
    ∃ k, Origin (finiteI x y * pointP.map (conjugate c17f))
      ((X-C x)*(X-C 5)) (affine (X-C 5)) k 2 1 := by
  obtain ⟨k,u,hk,hx,hu⟩ := dyadic_finite he hn
  have hp : Pinned (finiteI x y) (X-C x) := pin_pair (finiteDiv he)
  have hct : ∀ a : B, ((X-C a)*(X-C (5:B))).natDegree=2 := by
    intro a
    rw [natDegree_mul (monic_X_sub_C _).ne_zero (monic_X_sub_C _).ne_zero,
      natDegree_X_sub_C,natDegree_X_sub_C]
  have hnorm : (affine (X-C 5)).norm = (X-C 5)*(X-C 5) := by
    rw [QuadraticAlgebra.norm_def]
    change (X-C 5)*(X-C 5)+(-390625)*(X-C 5)*0-(X^17+5^16)*0*0 = (_:B[X])
    ring
  have hm : (affine (X-C 5)).norm.coeff 2=1 := by
    rw [hnorm,←hct 5,coeff_natDegree]
    exact ((monic_X_sub_C _).mul (monic_X_sub_C _)).leadingCoeff
  refine ⟨k,hk,Or.inl rfl,(monic_X_sub_C _).mul (monic_X_sub_C _),hct _,hp.mul pinP.conj,
    finite_near he hz hx,by rw [hnorm,hct],by rw [hm];exact isUnit_one,?_,
    fun _ => ⟨rfl,hnorm,by simp⟩⟩
  rw [hm,map_one,one_mul,hnorm]
  have hq : Perturb down k 1 1 (X-C x) (X-C 5) := by
    refine ⟨C (-u),?_,?_,?_⟩
    · rw [hx,map_add,map_mul,map_pow,map_ofNat (C : B →+* B[X]) 2,map_neg];ring
    · rw [map_C,map_neg];exact C_ne_zero.mpr (neg_ne_zero.mpr hu)
    · rw [map_C,natDegree_C]
  exact hq.mul_right (m:=1) (by
    unfold Full
    rw [Polynomial.map_sub,map_X,map_C]
    exact ⟨(monic_X_sub_C _).ne_zero,natDegree_X_sub_C _⟩)

theorem pole_origin {x y : ℚ} (h : ¬∃ a : B, up a=x) (hy : y^2+390625*y=x^17+5^16) :
    ∃ (I : Ideal Rational) (p : B[X]) (k : ℕ), Origin I p z k 17 8 := by
  obtain ⟨k,hk,p,l,e,hm,hd,_,hg,_,_,hv,hnear⟩ := CPole.at_pole h hy
  have hn : z.norm = -CPole.base := by
    rw [QuadraticAlgebra.norm_def]
    change 0*0+(-390625)*0*1-(X^17+5^16)*1*1 = -(X^17+5^16:B[X])
    ring
  have hc : z.norm.coeff 17 = -1 := by rw [hn,coeff_neg,CPole.base_coeff]
  refine ⟨CPole.I p l,p,k,hk,Or.inr rfl,hm,hd,pin_pair hv,
    ⟨_,hnear,-affine (-(C e*X^9)),by ring⟩,?_,?_,?_,by intro hbad; omega⟩
  · rw [hn,natDegree_neg,CPole.base,←map_ofNat (C : B →+* B[X]) 5,←map_pow,
      natDegree_X_pow_add_C]
  · rw [hc];exact isUnit_one.neg
  · have ne : C (-1:B)*p = -p := by rw [map_neg,map_one];ring
    rw [hc,ne,hn]
    obtain ⟨E,he,hE,hD⟩ := hg
    refine ⟨-E,by rw [he];ring,?_,?_⟩
    · rw [Polynomial.map_neg];exact neg_ne_zero.mpr hE
    · rw [Polynomial.map_neg,natDegree_neg,hD]

theorem integral_y {x : B} {y : ℚ} (hy : y^2+390625*y=(up x)^17+5^16) :
    ∃ l : B, up l=y ∧ l^2+390625*l=x^17+5^16 := by
  rcases CPole.unit_or_den y with ⟨l,hl⟩|⟨n,hn,a,ha,heq⟩
  · refine ⟨l,hl,upInj ?_⟩
    simpa only [map_add,map_pow,map_mul,map_ofNat,hl] using hy
  · have hu : a^2+390625*a*2^n=(x^17+5^16)*(2^n)^2 := by
      apply upInj
      simp only [map_add,map_mul,map_pow,map_ofNat,←heq]
      linear_combination (2^n)^2*hy
    have hd := congrArg down hu
    simp only [map_pow,map_mul,map_add,map_ofNat,show (2:GoodTwo.K)=0 by decide,zero_pow hn.ne',
      zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at hd
    exact False.elim (pow_ne_zero 2 ha hd)

theorem origin_model {x y : ℚ} (hy : y^2+390625*y=x^17+5^16) (hn : x ≠ 5) :
    ∃ I p H k d i, Origin I p H k d i := by
  by_cases hx : ∃ a : B, up a=x
  · obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,_,he⟩ := integral_y hy
    have ha : a ≠ 5 := by rintro rfl;exact hn (map_ofNat up _)
    have hc : ∃ t : B, t^2+390625*t=a^17+5^16 ∧ down t=0 := by
      by_cases hb : down b=0
      · exact ⟨b,he,hb⟩
      · refine ⟨-390625-b,by linear_combination he,?_⟩
        rw [map_sub,map_neg,map_ofNat]
        exact (by decide : ∀ t : GoodTwo.K, t ≠ 0 → -390625-t=0) _ hb
    obtain ⟨t,ht,h0⟩ := hc
    obtain ⟨k,hk⟩ := finite_origin ht h0 ha
    exact ⟨_,_,_,k,2,1,hk⟩
  · obtain ⟨I,p,k,hk⟩ := pole_origin hx hy
    exact ⟨I,p,z,k,17,8,hk⟩

theorem origin_of_C17 {x y : ℚ} (hy : 5*y^2=4*x^17+1) (hn : x ≠ 1) :
    ∃ I p H k d i, Origin I p H k d i := by
  apply origin_model (x:=5*x) (y:=(5^9*y-5^8)/2)
  · linear_combination (5^17/4)*hy
  · intro he;apply hn;linarith

end
end F517Half.COverlap

end

section

/- Source: adapted from Conjectures.Goldbach.Anon16Fermat5p13.A112 and Stoll section 8. -/

/- Adapted from Anon16Fermat5p11.Part112 by bangbangcow. -/
section
namespace F517Half.COverlap
open Polynomial GoodTwo CLocalTwo F517BoundedPole F517Profile
open LocalTwo (B down downP downSurj up upP upInj translate)
noncomputable section
local instance : CharZero B := baseZero
local instance : Algebra Integral Rational := chartAlgebra

theorem polyDiv {d : B[X]} (hd : d.Monic) (t e : B[X]) (m : ℕ) :
    (d*t+2^m*e) /ₘ d=t+2^m*(e /ₘ d) := by
  rw [add_divByMonic,mul_divByMonic_cancel_left t hd,
    ←map_ofNat (C : B →+* B[X]) 2,←map_pow, C_mul',C_mul',smul_divByMonic]


theorem qaDiv {d : B[X]} (hd : d.Monic) (t e : Integral) (m : ℕ) :
    let w := affine d*t+2^m*e
    ∃ r : Integral,
      (t+2^m*r).re=w.re /ₘ d ∧ (t+2^m*r).im=w.im /ₘ d := by
  refine ⟨⟨e.re /ₘ d,e.im /ₘ d⟩,?_,?_⟩
  · rw [←map_ofNat affine 2,←map_pow]
    change t.re + (2^m * (e.re /ₘ d)+(X^17+5^16)*0*(e.im /ₘ d))=
      ((d*t.re+(X^17+5^16)*0*t.im)+(2^m*e.re+(X^17+5^16)*0*e.im)) /ₘ d
    simp only [mul_zero,zero_mul,add_zero]
    exact (polyDiv hd t.re e.re m).symm
  · rw [←map_ofNat affine 2,←map_pow]
    change t.im + (2^m*(e.im /ₘ d)+0*(e.re /ₘ d)+(-390625)*0*(e.im /ₘ d))=
      ((d*t.im+0*t.re+(-390625)*0*t.im)+(2^m*e.im+0*e.re+(-390625)*0*e.im)) /ₘ d
    simp only [mul_zero,zero_mul,add_zero]
    exact (polyDiv hd t.im e.im m).symm

theorem exactDivision {u w t e : Integral} {m M : ℕ} (hm : 0 < m) (hw : CLocalTwo.red w ≠ 0)
    (hu : IsUnit u.norm.leadingCoeff) (he : w=u*t+2^m*e)
    (hN : w.norm.natDegree ≤ M+u.norm.natDegree) :
    ∃ k : Integral, CLocalTwo.red k ≠ 0 ∧ k.norm.natDegree ≤ M ∧ ∃ d, k=t+2^m*d := by
  obtain ⟨c,hc⟩ := hu.exists_right_inv
  let D := u.norm * C c
  have hD : D.Monic := by rw [Monic.def,leadingCoeff_mul,leadingCoeff_C,hc]
  have hc' : C c ≠ 0 := fun h => hD.ne_zero (by unfold D; rw [h,mul_zero])
  have hn' : u.norm ≠ 0 := fun h => hD.ne_zero (by unfold D; rw [h,zero_mul])
  have hdeg : D.natDegree = u.norm.natDegree := by rw [natDegree_mul hn' hc',natDegree_C,add_zero]
  let v := star u*affine (C c)
  have hdeg' : v.norm.natDegree ≤ u.norm.natDegree := by
    unfold v affine
    rw [map_mul,QuadraticAlgebra.norm_star,QuadraticAlgebra.norm_algebraMap]
    have hb := natDegree_mul_le (p:=u.norm) (q:=(C c)^2)
    rw [natDegree_pow,natDegree_C] at hb
    omega
  have hv : w*v=affine D*t+2^m*(e*v) := by
    have hstar : u*star u=affine u.norm := (QuadraticAlgebra.algebraMap_norm_eq_mul_star u).symm
    rw [he]
    unfold D v
    rw [map_mul,←hstar];ring
  have hwv : Bounded (M+2*D.natDegree) (w*v).re (w*v).im := by
    rw [←integralBounds,map_mul]
    have hb := natDegree_mul_le (p:=w.norm) (q:=v.norm)
    omega
  obtain ⟨r,hr,hr'⟩ := qaDiv hD t (e*v) m
  refine ⟨t+2^m*r,?_,?_,r,rfl⟩
  · rw [map_add, redPow hm,add_zero]
    intro ht
    apply hw
    rw [he,map_add,map_mul,ht,mul_zero,redPow hm,zero_add]
  · rw [integralBounds,hr,hr']
    rw [hv] at hwv
    exact ⟨by simpa only [Nat.add_sub_cancel] using monic_div_bound hD hwv.1,
      by simpa only [Nat.add_sub_cancel] using monic_div_bound hD hwv.2⟩


theorem big_degree (I L : Ideal Integral) (u : Integral) (g l : Fiber)
    (hu : IsUnit u.norm.leadingCoeff) (hu0 : CLocalTwo.red u ≠ 0)
    (n : ℕ) (h : L^n=Ideal.span {u}*I)
    (hg : g ≠ 0) (he : (I.map CLocalTwo.red)^exponent=Ideal.span {g})
    (hl : l ≠ 0) (hf : (L.map CLocalTwo.red)^exponent=Ideal.span {l}) :
    n*l.norm.natDegree=g.norm.natDegree+exponent*u.norm.natDegree := by
  let _ := ASDomain chartSeventeen
  have hh : (L.map CLocalTwo.red)^n=Ideal.span {CLocalTwo.red u}*(I.map CLocalTwo.red) := by
    rw [←Ideal.map_pow,h,Ideal.map_mul,Ideal.map_span,Set.image_singleton]
  have hpr : Ideal.span {l^n}=Ideal.span {g*(CLocalTwo.red u)^exponent} := by
    rw [←Ideal.span_singleton_pow,←hf,←pow_mul,mul_comm exponent n,pow_mul,hh,mul_pow,
       he,Ideal.span_singleton_pow,Ideal.span_singleton_mul_span_singleton,mul_comm g]
  have hd := fiber_degree (pow_ne_zero n hl) (mul_ne_zero hg (pow_ne_zero exponent hu0)) hpr
  rw [map_pow,map_mul,map_pow,natDegree_pow,natDegree_mul (ASNormNe chartSeventeen hg)
    (pow_ne_zero _ (ASNormNe chartSeventeen hu0)),natDegree_pow,redNormDegree hu] at hd
  exact hd

theorem approxAt (I L : Ideal Rational) (hi : Good I) (hl : Good L)
    (n : ℕ) (u : Integral) (hu : CLocalTwo.red u ≠ 0)
    (hu' : ∃ p : B[X], p.Monic ∧ u ∣ affine p)
    (h : (L.comap inc)^(2^n)=Ideal.span {u}*(I.comap inc)) :
    ∃ g : Fiber, g ≠ 0 ∧ ((I.comap inc).map CLocalTwo.red)^exponent=Ideal.span {g} ∧
      Approx (I.comap inc) g.norm.natDegree (n+1) := by
  let _ := ASDomain chartSeventeen
  obtain ⟨g,hg,he⟩ := residuePrincipal I hi
  obtain ⟨l,hl,hf⟩ := residuePrincipal L hl
  obtain ⟨p,hp,hd⟩ := hu'
  have hun := normUnit hp hd
  obtain ⟨w,hw,hN,t,ht,e,he'⟩ := first _ _ hl hf
  rw [pow_one] at he'
  obtain ⟨q,hq,c,hc⟩ := powerApprox _ ht he' n
  rw [←pow_mul,mul_comm exponent (2^n),pow_mul,h,mul_pow,Ideal.span_singleton_pow] at hq
  obtain ⟨b,hb,rfl⟩ := Ideal.mem_span_singleton_mul.mp hq
  have hN' : (w^(2^n)).norm.natDegree ≤ g.norm.natDegree+(u^exponent).norm.natDegree := by
    rw [map_pow,map_pow,natDegree_pow,natDegree_pow]
    rw [←big_degree _ _ u g l hun hu (2^n) h hg he hl hf]
    exact Nat.mul_le_mul_left _ hN
  have hw' : CLocalTwo.red (w^(2^n)) ≠ 0 := by rw [map_pow];exact pow_ne_zero _ hw
  have hu' : IsUnit (u^exponent).norm.leadingCoeff := by rw [map_pow,leadingCoeff_pow];exact hun.pow _
  obtain ⟨k,hk,hk',d,hd⟩ := exactDivision (Nat.succ_pos n) hw' hu' hc hN'
  exact ⟨g,hg,he,k,hk,hk',b,hb,d,hd⟩

theorem cancelTwo (J : Ideal Rational) :
    ∀ t : Integral, 2*t ∈ (J.comap inc)^exponent → t ∈ (J.comap inc)^exponent := by
  intro t ht
  rw [←contractPow,Ideal.mem_comap,map_mul] at ht
  rw [←contractPow,Ideal.mem_comap]
  have h : IsUnit (inc 2) := by
    let _ := awayChart
    exact IsLocalization.Away.algebraMap_isUnit (2:Integral) (S:=Rational)
  exact ((J^exponent).unit_mul_mem_iff_mem h).mp ht

theorem closeTop {n k : ℕ} (J : Ideal Rational) {g : Fiber}
    (he : ((J.comap inc).map CLocalTwo.red)^exponent=Ideal.span {g})
    (ha : Approx (J.comap inc) g.norm.natDegree (n+1))
    (q : B[X]) (H : Integral) (ε : B) (hq : q.Monic)
    (hd : ∀ t ∈ (J.comap inc)^exponent, q ∣ t.norm) (hk : 0 < k) (hn : k ≤ n)
    (hH : CLocalTwo.red H ≠ 0) (hb : H.norm.natDegree ≤ q.natDegree)
    (hε : H.norm.coeff q.natDegree=ε)
    (haH : Near ((J.comap inc)^exponent) k H) :
    TopAgree k q.natDegree H.norm (C ε*q) := by
  obtain ⟨Y,hy,hy',haY⟩ := ha
  change Near ((J.comap inc)^exponent) (n+1) Y at haY
  rw [← Ideal.map_pow] at he
  have hdeg := match_degree hq he hd haY hy' hy haH hk hH hb
  obtain ⟨G,⟨t,ht,e,hGe⟩,hGn,E,hE⟩ := extend_one he (cancelTwo J)
    (haY.weaken (Nat.succ_le_succ hn)) hy' hy haH (by rwa [hdeg])
  rw [hdeg] at hGn
  apply normCoeff G H t e q ε k hq hGn (hd _ ht) hGe _ hε
  have hH' := (integralBounds _ _).mp hb
  have hG' := (integralBounds _ _).mp hGn
  obtain ⟨h1,h2⟩ := decompose hE
  have hev := bounded_diff hH' hG' h1 h2
  have heq (z : Integral) : z.norm=normPoly (X^17+5^16) 390625 z.re z.im := by
    rw [QuadraticAlgebra.norm_def,normPoly];ring
  rw [heq,heq G,h1,h2]
  exact (norm_linear_top H.re H.im E.re E.im _ hH' hev hk).symm


theorem norm_translate {D E : Type*} [CommRing D] [CommRing E] (φ : D →+* E)
    {A B : D} {F G : E} (c : E)
    (ha : φ A = F+G*c-c^2) (hb : φ B = G-2*c) (k : QuadraticAlgebra D A B) :
    QuadraticAlgebra.norm (translate φ c ha hb k) = φ (QuadraticAlgebra.norm k) := by
  rw [QuadraticAlgebra.norm_def,QuadraticAlgebra.norm_def]
  change (φ k.re - c*φ k.im)*(φ k.re-c*φ k.im) + G*(φ k.re-c*φ k.im)*φ k.im -
    F*φ k.im*φ k.im = _
  simp only [map_sub,map_mul,map_add,ha,hb]
  ring


theorem norm_inc (k : Integral) :
    (inc k).norm = k.norm.map up := by
  unfold inc
  exact norm_translate _ _ _ _ _



theorem Pinned.norm_dvd {I : Ideal Rational} {p : B[X]} (hi : Pinned I p)
    (hp : p.Monic) (n : ℕ) (t : Integral) (ht : t ∈ (I.comap inc)^n) :
    p^n ∣ t.norm := by
  have h' : I^n*(I^n).map (Ideals.conjugate c17f) = Ideal.span {Ideals.embed c17f (upP (p^n))} := by
    rw [Ideal.map_pow,←mul_pow,hi,Ideal.span_singleton_pow,inc_affine,map_pow,map_pow]
  rw [←contractPow,Ideal.mem_comap] at ht
  apply (Polynomial.map_dvd_map up upInj (hp.pow n)).mp
  rw [←norm_inc]
  apply Ideals.reflectDvd c17f
  change Ideals.embed c17f (upP (p^n)) ∣ algebraMap ℚ[X] Rational (inc t).norm
  rw [QuadraticAlgebra.algebraMap_norm_eq_mul_star,←Ideal.mem_span_singleton,←h']
  exact Ideal.mul_mem_mul ht (Ideal.mem_map_of_mem (Ideals.conjugate c17f) ht)

theorem Near.pow {I : Ideal Integral} {H : Integral} {k : ℕ} (h : Near I k H) (e : ℕ) :
    Near (I^e) k (H^e) := by
  obtain ⟨t,ht,c,hc⟩ := h
  have hh : (2:Integral)^k ∣ H-t := ⟨c,by rw [hc,add_sub_cancel_left]⟩
  obtain ⟨b,hb⟩ := dvd_trans hh (sub_dvd_pow_sub_pow H t e)
  exact ⟨t^e,Ideal.pow_mem_pow ht e,b,by linear_combination hb⟩

end
end F517Half.COverlap

end

section
namespace F517Half.COverlap
open Polynomial GoodTwo CLocalTwo F517Profile
open LocalTwo (B down)
noncomputable section
local instance : CharZero B := baseZero

variable {I L : Ideal Rational} {p : B[X]} {H u : Integral} {k n d i : ℕ}

theorem full_unit {q : B[X]} (hd : q.natDegree=d) (hu : IsUnit (q.coeff d)) :
    Full down d q := by
  subst d
  change IsUnit q.leadingCoeff at hu
  exact ⟨fun h => (hu.map down).ne_zero (by
    change down (q.coeff q.natDegree)=0
    rw [←coeff_map,h,coeff_zero]),natDegree_map_eq_of_isUnit_leadingCoeff down hu⟩

theorem Origin.power (ho : Origin I p H k d i) :
    Perturb down k (d*exponent) i (C (H.norm.coeff d ^ exponent) * p^exponent) (H^exponent).norm := by
  obtain ⟨hk,_,_,_,_,_,hd,hu,hg,_⟩ := ho
  have h := hg.odd_pow (full_unit hd hu) hk (by decide) exponent_odd
  rw [mul_pow,←map_pow] at h
  rw [map_pow QuadraticAlgebra.norm]
  exact h

theorem Origin.not_deep (ho : Origin I p H k d i)
    (hL : Good L) (hu : CLocalTwo.red u ≠ 0)
    (hu' : ∃ p : B[X], p.Monic ∧ u ∣ affine p)
    (hh : (L.comap inc)^(2^k)=Ideal.span {u}*(I.comap inc)) : False := by
  have hpw := ho.power
  obtain ⟨hk,hi,hp,hpd,hpin,hnear,hd,hlc,_⟩ := ho
  obtain ⟨g,_,he,ha⟩ := approxAt I L (hpin.good hp) hL k u hu hu' hh
  have hr : CLocalTwo.red H ≠ 0 := by
    intro h
    apply (full_unit hd hlc).1
    change LocalTwo.downP H.norm=0
    rw [←redNorm,h];simp [QuadraticAlgebra.norm_def]
  have hrr : CLocalTwo.red (H^exponent) ≠ 0 := by
    let _ := ASDomain chartSeventeen
    rw [map_pow];exact pow_ne_zero _ hr
  have hdeg : (H^exponent).norm.natDegree=(p^exponent).natDegree := by
    rw [map_pow,natDegree_pow,natDegree_pow,hpd,hd]
  have hcoeff : (H^exponent).norm.coeff (p^exponent).natDegree=H.norm.coeff d ^ exponent := by
    rw [←hdeg,coeff_natDegree,map_pow,leadingCoeff_pow,←hd,coeff_natDegree]
  have hc := closeTop I he ha (p^exponent) (H^exponent) _ (hp.pow _) (hpin.norm_dvd hp _)
    hk le_rfl hrr hdeg.le hcoeff (hnear.pow _)
  rw [natDegree_pow,hpd,mul_comm exponent d] at hc
  exact hpw.no_top (by omega) (by decide) hc.symm

theorem Origin.stop (ho : Origin I p H k d i) :
    ∃ (n : ℕ) (L : Ideal Rational) (u : Integral), n < k ∧ ¬HasHalf L ∧
      Good L ∧ CLocalTwo.red u ≠ 0 ∧ (∃ q : B[X], q.Monic ∧ u ∣ affine q) ∧
      (L.comap inc)^(2^n)=Ideal.span {u}*(I.comap inc) := by
  have hpin := ho.2.2.2.2.1
  obtain ⟨n,L,u,hn,hstop,hL,hu,hup,he⟩ := maximal k I (hpin.good ho.2.2.1)
  have hne : n ≠ k := by intro e;subst n;exact ho.not_deep hL hu hup he
  exact ⟨n,L,u,lt_of_le_of_ne hn hne,hstop.resolve_left hne,hL,hu,hup,he⟩

theorem maximal_obstruction {x y : ℚ} (hy : 5*y^2=4*x^17+1) (hn : x ≠ 1) :
    ∃ I p H k d i, Origin I p H k d i ∧
      ∃ (n : ℕ) (L : Ideal Rational) (u : Integral), n < k ∧ ¬HasHalf L ∧
        Good L ∧ CLocalTwo.red u ≠ 0 ∧ (∃ q : B[X], q.Monic ∧ u ∣ affine q) ∧
        (L.comap inc)^(2^n)=Ideal.span {u}*(I.comap inc) := by
  obtain ⟨I,p,H,k,d,i,ho⟩ := origin_of_C17 hy hn
  exact ⟨I,p,H,k,d,i,ho,ho.stop⟩
end
end F517Half.COverlap

end

end

section

/- Source: adapted from Conjectures.Goldbach.Anon16Fermat5p13.FWindow and Stoll section 8. -/

noncomputable section
namespace F517Half.COverlap
open Polynomial GoodTwo F517Profile
open LocalTwo (B down)

def Lo (n : ℕ) (p : K[X]) := p.degree < (n : WithBot ℕ)

variable {n m k : ℕ} {a b c t w : K[X]}

theorem Lo.add (ha : Lo n a) (hb : Lo n b) : Lo n (a+b) :=
  degree_add_le _ _ |>.trans_lt (max_lt ha hb)

theorem Lo.sub (ha : Lo n a) (hb : Lo n b) : Lo n (a-b) :=
  degree_sub_le _ _ |>.trans_lt (max_lt ha hb)

theorem Lo.mul (ha : Lo n a) (hb : b.natDegree ≤ m) : Lo (n+m) (a*b) := by
  unfold Lo
  rw [degree_mul,Nat.cast_add]
  exact lt_of_le_of_lt (add_le_add_right (degree_le_of_natDegree_le hb) _)
    (WithBot.add_lt_add_right (by simp) ha)

theorem Lo.shift (ha : Lo (n+4) (a*X^4)) : Lo n a := by
  rw [Lo,degree_lt_iff_coeff_zero] at ha ⊢
  intro i hi
  rw [←coeff_mul_X_pow a 4 i]
  exact ha _ (by omega)

theorem Lo.sq (ha : Lo n a) : Lo (n+n) (a^2) := by
  by_cases hz : a=0
  · simp [hz,Lo]
  rw [pow_two]
  exact ha.mul ((natDegree_lt_iff_degree_lt hz).mpr ha).le

theorem square_slice (ha : a.natDegree = n) (he : Lo n (b*X^4-a*t))
    (ht : Lo 4 (t*X^4+t^2-w*X^4)) : Lo (n*2) ((a*b+b^2)*X^4-a^2*w) := by
  have hs := (he.mul ha.le).mul (show (X^4:K[X]).natDegree ≤ 4 by rw [natDegree_X_pow])
  have hh := (hs.add (he.sq.mul (show (1:K[X]).natDegree ≤ 4 by simp))).add
    (show Lo (n+n+4) ((t*X^4+t^2-w*X^4)*a^2) by
      rw [add_comm (n+n)]
      exact ht.mul (by rw [natDegree_pow,ha,two_mul]))
  rw [mul_one,show (b*X^4-a*t)^2=(b*X^4)^2-(a*t)^2 by rw [CharTwo.sub_eq_add,CharTwo.add_sq,CharTwo.sub_eq_add]] at hh
  apply Lo.shift
  rw [mul_two]
  convert hh using 1
  ring

def Window (k n : ℕ) (f g : B[X]) (t : K[X]) : Prop :=
  ∃ E : B[X], f=g+2^k*E ∧ Lo n (E.map down*X^4-g.map down*t)

variable {f g p : B[X]}

theorem Window.mul_left (h : Window k n f g t) (hp : Full down m p) :
    Window k (m+n) (p*f) (p*g) t := by
  obtain ⟨E,he,ht⟩ := h
  refine ⟨p*E,by rw [he];ring,?_⟩
  rw [Polynomial.map_mul,Polynomial.map_mul,add_comm m n]
  convert ht.mul hp.2.le using 1
  ring

theorem Window.odd (h : Window k n f g t) (hg : Full down n g)
    (hk : 0 < k) {r : ℕ} (hr : Odd r) : Window k (n*r) (f^r) (g^r) t := by
  obtain ⟨E,he,ht⟩ := h
  have hfg : f.map down=g.map down := by
    rw [he,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_ofNat,
      two_poly (by decide : (2:K)=0),zero_pow hk.ne',zero_mul,add_zero]
  let T := ∑ j ∈ Finset.range r, f^j*g^(r-1-j)
  have hm : T.map down = (g.map down)^(r-1) := by
    change mapRingHom down (∑ j ∈ Finset.range r, f^j*g^(r-1-j)) = _
    rw [map_sum]
    simp only [map_mul,map_pow,show mapRingHom down f = f.map down from rfl,
      show mapRingHom down g = g.map down from rfl,hfg]
    rw [geom_sum₂_self]
    obtain ⟨s,rfl⟩ := hr
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,two_poly (by decide : (2:K)=0),
      zero_mul,zero_add,Nat.cast_one,one_mul]
  refine ⟨E*T,?_,?_⟩
  · rw [← sub_eq_iff_eq_add',← mul_assoc,← sub_eq_iff_eq_add'.mpr he]
    exact (Commute.all f g).mul_geom_sum₂ r |>.symm
  rw [Polynomial.map_mul,hm,Polynomial.map_pow]
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.pos.ne'
  rw [Nat.succ_sub_one,pow_succ (g.map down) s,Nat.mul_succ,add_comm]
  convert ht.mul (m:=n*s) (b:=(g.map down)^s) (by rw [natDegree_pow,hg.2,mul_comm]) using 1
  ring

end F517Half.COverlap

end
end

section

/- Source: adapted from Conjectures.Goldbach.Anon16Fermat5p13.FColor and Stoll section 8. -/

noncomputable section
namespace F517Half.COverlap
open Polynomial GoodTwo F517Profile
open LocalTwo (B down)

def Choice (t : K[X]) := t=X^3+X
def allBits : K[X] := X^3+X^2+X+1

variable {n m k : ℕ} {t w : K[X]} {f g p : B[X]}

theorem Window.sqOne (h : Window 1 n f g t) (hg : Full down n g)
    (ht : Lo 4 (t*X^4+t^2-w*X^4)) : Window 2 (n*2) (f^2) (g^2) w := by
  obtain ⟨E,he,hs⟩ := h
  refine ⟨g*E+E^2,by rw [he];ring,?_⟩
  rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_pow]
  exact square_slice hg.2 hs ht

theorem Window.sqHigh (h : Window (k+2) n f g t) (hg : Full down n g) :
    Window (k+2+1) (n*2) (f^2) (g^2) t := by
  obtain ⟨E,he,hs⟩ := h
  refine ⟨g*E+2^(k+1)*E^2,?_,?_⟩
  · rw [he,pow_succ (2:B[X]) (k+2),pow_succ (2:B[X]) (k+1)];ring
  rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_ofNat,two_poly (by decide : (2:K)=0),zero_pow (Nat.succ_ne_zero _),
    zero_mul,add_zero,Polynomial.map_pow,mul_two]
  convert hs.mul hg.2.le using 1
  ring

theorem Window.high (h : Window 2 n f g t) (hg : Full down n g) (r : ℕ) :
    Window (r+2) (n*2^r) (f^(2^r)) (g^(2^r)) t := by
  induction r with
  | zero => simpa using h
  | succ r ih =>
    rw [pow_succ (2:ℕ),pow_mul,pow_mul,← mul_assoc]
    exact ih.sqHigh (hg.pow _)

theorem Window.rise (h : Window 1 n f g t) (hg : Full down n g)
    (ht : Lo 4 (t*X^4+t^2-w*X^4)) (r : ℕ) :
    Window (r+2) (n*2^(r+1)) (f^(2^(r+1))) (g^(2^(r+1))) w := by
  rw [pow_succ' (2:ℕ),←mul_assoc,pow_mul,pow_mul g]
  exact (h.sqOne hg ht).high (hg.pow _) r

end F517Half.COverlap

end
end

section

/- Source: adapted from Conjectures.Goldbach.Anon16Fermat5p13.FMatch and Stoll section 8. -/

noncomputable section
namespace F517Half.COverlap
open Polynomial GoodTwo F517Profile
open LocalTwo (B down)

variable {n k m : ℕ} {t w : K[X]} {f g p : B[X]}

theorem Choice.ne (h : Choice t) : t ≠ allBits := by
  unfold Choice at h
  subst t
  intro e
  have h0 := congrArg (fun a : K[X] => a.coeff 0) e
  norm_num [allBits,coeff_add,coeff_X_pow,coeff_X,coeff_one] at h0

theorem Choice.change (h : Choice t) :
    ∃ w : K[X], w ≠ allBits ∧ Lo 4 (t*X^4+t^2-w*X^4) := by
  unfold Choice at h
  subst t
  refine ⟨X^3+X^2+X,?_,?_⟩
  · intro he
    have h0 := congrArg (fun a : K[X] => a.coeff 0) he
    norm_num [allBits,coeff_add,coeff_X_pow,coeff_X,coeff_one] at h0
  · rw [show (X^3+X)*X^4+(X^3+X:K[X])^2-(X^3+X^2+X)*X^4=X^2 by
        simp only [CharTwo.add_sq];ring]
    exact degree_le_natDegree.trans_lt (by norm_cast;compute_degree!)

theorem Window.lifted (h : Window 1 n f g t) (hg : Full down n g) (ht : Choice t) (r : ℕ) :
    ∃ w : K[X], w ≠ allBits ∧ Window (r+1) (n*2^r) (f^(2^r)) (g^(2^r)) w := by
  cases r with
  | zero => exact ⟨t,ht.ne,by simpa using h⟩
  | succ r =>
    obtain ⟨w,hw,hs⟩ := ht.change
    exact ⟨w,hw,h.rise hg hs r⟩

theorem Window.flip (h : Window k n f g t) (hk : 0 < k) : Window k n g f t := by
  obtain ⟨E,he,hs⟩ := h
  refine ⟨-E,by rw [he];ring,?_⟩
  rw [Polynomial.map_neg,he,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_ofNat,two_poly (by decide : (2:K)=0),zero_pow hk.ne',zero_mul,add_zero,
    CharTwo.neg_eq]
  exact hs

local instance : CharZero B := baseZero

theorem Window.agree (h : Window k n f g t) (h' : Window k n p g w)
    (hg : Full down n g) (ha : TopAgree k n f p) : t=w := by
  obtain ⟨E,rfl,hE⟩ := h
  obtain ⟨F,rfl,hF⟩ := h'
  have hs : Lo n ((E.map down-F.map down)*X^4) := by
    rw [Lo,degree_lt_iff_coeff_zero]
    intro j hj
    rw [coeff_mul_X_pow']
    split
    · rw [coeff_sub,sub_eq_zero]
      exact ha.eq_residual (by decide : (2:K)=0) _ (by omega)
    · rfl
  have hh : Lo n (g.map down*(t-w)) := by
    convert hs.sub (hE.sub hF) using 1
    ring
  by_contra hne
  have hd := (natDegree_lt_iff_degree_lt (mul_ne_zero hg.1 (sub_ne_zero.mpr hne))).mpr hh
  rw [natDegree_mul hg.1 (sub_ne_zero.mpr hne),hg.2] at hd
  omega

end F517Half.COverlap

end
end

section

/- Source: adapted from Conjectures.Goldbach.Anon16Fermat5p13.FFinite and Stoll section 8. -/

noncomputable section
namespace F517Half.COverlap
open Polynomial GoodTwo CLocalTwo F517Profile
open LocalTwo (B down)
local instance : CharZero B := baseZero

private theorem linear_at_one {a : K[X]} (ha : a.natDegree=1) (he : a.eval 1 = 0) :
    a=X-1 := by
  have hn := ne_zero_of_natDegree_gt (show 0 < a.natDegree by omega)
  have hu : a.leadingCoeff = 1 := (by decide : ∀ t : K, t≠0 → t=1) _ (leadingCoeff_ne_zero.mpr hn)
  have hd := dvd_iff_isRoot.mpr (show a.IsRoot 1 from he)
  have hm := eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le (monic_X_sub_C 1) hd
    (show a.natDegree ≤ (X-C 1:K[X]).natDegree by rw [ha,natDegree_X_sub_C])
  rwa [hu,map_one,one_mul] at hm

theorem Origin.bits {I : Ideal Rational} {p : B[X]} {H : Integral} {k d : ℕ}
    (ho : Origin I p H k d 1) :
    Window k p.natDegree (C H.norm.leadingCoeff*p) H.norm allBits := by
  obtain ⟨_,_,_,hd,_,_,hD,_,⟨E,he,hE,hn⟩,hh⟩ := ho
  obtain ⟨rfl,hg,hp⟩ := hh rfl
  have hv : E.eval 5=0 := by
    have h := congrArg (fun a : B[X] => a.eval 5) he
    simp only [eval_mul,eval_add,eval_C,eval_pow,eval_ofNat,hp,hg,eval_sub,eval_X,
      sub_self,mul_zero,zero_add] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ (by norm_num))
  have he' : E.map down=X-1 := by
    apply linear_at_one (by omega)
    rw [←show down 5=1 by rw [map_ofNat];decide,eval_map_apply,hv,map_zero]
  rw [hd,←coeff_natDegree,hD]
  refine ⟨E,he,?_⟩
  rw [he',hg,Polynomial.map_mul,Polynomial.map_sub,map_C,map_X,map_ofNat,show (5:K)=1 by decide,map_one]
  rw [show (X-1)*X^4-(X-1)*(X-1)*allBits=(X-1:K[X]) by unfold allBits;ring]
  exact degree_le_natDegree.trans_lt (by norm_cast;compute_degree!)

end F517Half.COverlap

end
end

section

/- Source: adapted from Conjectures.Goldbach.Anon16Fermat5p13.A113 and Stoll section 8. -/

/- Adapted from Anon16Fermat5p11.Part113 by bangbangcow. -/
section
namespace F517Half.COverlap
open Polynomial GoodTwo CLocalTwo F517Profile
open LocalTwo (B down)
noncomputable section
local instance : CharZero B := baseZero
abbrev barIntegral : Integral ≃ₐ[B[X]] Integral := QuadraticAlgebra.starAlgEquiv

variable {I L : Ideal Rational} {p q : B[X]} {H u : Integral} {k n d i : ℕ}

theorem Pinned.integral (hi : Pinned I p) (hp : p.Monic) :
    I.comap inc * (I.comap inc).map barIntegral = Ideal.span {affine p} := by
  have hf : (I.comap inc).map barIntegral = (I.map (Ideals.conjugate c17f)).comap inc := by
    apply Ideal.ext
    intro a
    rw [Ideal.mem_map_iff_of_surjective _ barIntegral.surjective,Ideal.mem_comap,
      Ideal.mem_map_iff_of_surjective _ (Ideals.conjugate c17f).surjective]
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨inc t,ht,(incStar t).symm⟩
    · rintro ⟨t,ht,he⟩
      change star t=inc a at he
      refine ⟨star a,?_,star_star a⟩
      rw [Ideal.mem_comap,incStar,←he,star_star]
      exact ht
  have hn : red (affine p) ≠ 0 := by
    rw [affineRed]
    exact (map_ne_zero_iff _ QuadraticAlgebra.algebraMap_injective).mpr (hp.map down).ne_zero
  rw [hf,←contractMul,hi,contractPrimitive hn]

theorem affine_dvd (h : affine p ∣ affine q) : p ∣ q := by
  obtain ⟨z,hz⟩ := h
  refine ⟨z.re,?_⟩
  have hh := congrArg QuadraticAlgebra.re hz
  change q = p*z.re+(X^17+5^16)*0*z.im at hh
  simpa using hh

theorem norm_link (hi : Pinned I p) (hp : p.Monic) (hl : Pinned L q) (hq : q.Monic)
    (hh : (L.comap inc)^n=Ideal.span {u}*(I.comap inc)) :
    u.norm*p = C u.norm.leadingCoeff*q^n := by
  have he : Ideal.span {affine (q^n)} = Ideal.span {affine (u.norm*p)} := by
    rw [map_pow,←Ideal.span_singleton_pow,←hl.integral hq,mul_pow,←Ideal.map_pow,hh,
      Ideal.map_mul,mul_mul_mul_comm,hi.integral hp,Ideal.map_span,Set.image_singleton,
      Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_mul_span_singleton,map_mul]
    have hstar : u * barIntegral u=affine u.norm :=
      (QuadraticAlgebra.algebraMap_norm_eq_mul_star u).symm
    rw [hstar]
  have h1 := affine_dvd (Ideal.span_singleton_le_span_singleton.mp he.le)
  have h2 := affine_dvd (Ideal.span_singleton_le_span_singleton.mp he.ge)
  have h := eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le (hq.pow n) h2
    (natDegree_le_of_dvd h1 (hq.pow n).ne_zero)
  rw [leadingCoeff_mul,hp.leadingCoeff,mul_one] at h
  exact h

theorem Near.scale {J : Ideal Integral} (h : Near J k H) (u : Integral) :
    Near (Ideal.span {u}*J) k (u*H) := by
  obtain ⟨t,ht,c,hc⟩ := h
  exact ⟨u*t,Ideal.mul_mem_mul (Ideal.subset_span (by simp)) ht,u*c,by rw [hc];ring⟩

theorem Near.rise {J : Ideal Integral} (h : Near J 1 H) (n : ℕ) :
    Near (J^(2^n)) (n+1) (H^(2^n)) := by
  obtain ⟨t,ht,c,hc⟩ := h
  rw [pow_one] at hc
  exact powerApprox _ ht hc n

theorem PerturbFlip {a b : B[X]} (h : Perturb down k d i a b) :
    Perturb down k d i b a := by
  obtain ⟨E,he,hE,hd⟩ := h
  exact ⟨-E,by rw [he];ring,by rw [Polynomial.map_neg];exact neg_ne_zero.mpr hE,
    by rw [Polynomial.map_neg,natDegree_neg,hd]⟩

end
end F517Half.COverlap

end

section
namespace F517Half.COverlap
open Polynomial GoodTwo CLocalTwo F517Profile
open LocalTwo (B down)
noncomputable section
local instance : CharZero B := baseZero

structure Signal (I : Ideal Integral) (p : B[X]) (H : Integral) (k i : ℕ) : Prop where
  depth : 0 < k
  gap : 0 < i ∧ i ≤ 8
  near : Near I k H
  degree : H.norm.natDegree = p.natDegree
  unit : IsUnit H.norm.leadingCoeff
  error : Perturb down k p.natDegree i (C H.norm.leadingCoeff * p) H.norm

variable {I L : Ideal Rational} {J : Ideal Integral} {p q : B[X]} {H G u : Integral} {k n d i j : ℕ}

theorem Origin.signal (ho : Origin I p H k d i) : Signal (I.comap inc) p H k i := by
  obtain ⟨hk,hi,_,hd,_,hn,hD,hu,he,_⟩ := ho
  subst d
  rw [← hD,coeff_natDegree] at hu
  rw [← hD,coeff_natDegree,hD] at he
  exact ⟨hk,by omega,hn,hD,hu,he⟩

theorem Signal.full (a : Signal J p H k i) : Full down p.natDegree H.norm := by
  apply full_unit a.degree
  rw [←a.degree,coeff_natDegree]
  exact a.unit

theorem Signal.odd (a : Signal J p H k i) :
    Signal (J^exponent) (p^exponent) (H^exponent) k i := by
  refine ⟨a.depth,a.gap,a.near.pow _,?_,?_,?_⟩
  · rw [map_pow,natDegree_pow,natDegree_pow,a.degree]
  · rw [map_pow,leadingCoeff_pow];exact a.unit.pow _
  · have h := a.error.odd_pow a.full a.depth (by decide) exponent_odd
    rw [map_pow QuadraticAlgebra.norm,leadingCoeff_pow,map_pow,natDegree_pow,mul_comm exponent]
    rw [mul_pow] at h;exact h

theorem Signal.rise (a : Signal J p H 1 i) (n : ℕ) :
    Signal (J^(2^n)) (p^(2^n)) (H^(2^n)) (n+1) i := by
  refine ⟨Nat.succ_pos n,a.gap,a.near.rise n,?_,?_,?_⟩
  · rw [map_pow,natDegree_pow,natDegree_pow,a.degree]
  · rw [map_pow,leadingCoeff_pow];exact a.unit.pow _
  · have h := a.error.pow_two a.full a.depth a.gap.1 n
    rw [map_pow QuadraticAlgebra.norm,leadingCoeff_pow,map_pow,natDegree_pow,mul_comm (2^n:ℕ)]
    rw [mul_pow,add_comm 1 n] at h;exact h

theorem Signal.scale (a : Signal J p H k i) (hu : IsUnit u.norm.leadingCoeff)
    (he : u.norm*p=C u.norm.leadingCoeff*q) (hp : p.Monic) :
    Signal (Ideal.span {u}*J) q (u*H) k i := by
  have hun : u.norm ≠ 0 := leadingCoeff_ne_zero.mp hu.ne_zero
  have hn : H.norm ≠ 0 := leadingCoeff_ne_zero.mp a.unit.ne_zero
  have hd : u.norm.natDegree+p.natDegree=q.natDegree := by
    rw [←natDegree_mul hun hp.ne_zero,he,natDegree_C_mul hu.ne_zero]
  refine ⟨a.depth,a.gap,a.near.scale _,?_,?_,?_⟩
  · rw [map_mul,natDegree_mul hun hn,a.degree,hd]
  · rw [map_mul,leadingCoeff_mul];exact hu.mul a.unit
  · have h := a.error.mul_left (full_unit (q:=u.norm) rfl (by rw [coeff_natDegree];exact hu))
    rw [map_mul QuadraticAlgebra.norm,leadingCoeff_mul,map_mul,←hd]
    rw [show C u.norm.leadingCoeff*C H.norm.leadingCoeff*q =
        u.norm*(C H.norm.leadingCoeff*p) by rw [mul_left_comm u.norm, he];ring]
    exact h

theorem scaleBits (hu : IsUnit u.norm.leadingCoeff)
    (he : u.norm*p=C u.norm.leadingCoeff*q) (hp : p.Monic)
    (ht : Window k p.natDegree (C H.norm.leadingCoeff*p) H.norm allBits) :
    Window k q.natDegree (C (u*H).norm.leadingCoeff*q) (u*H).norm allBits := by
  have hun : u.norm ≠ 0 := leadingCoeff_ne_zero.mp hu.ne_zero
  have hd : u.norm.natDegree+p.natDegree=q.natDegree := by
    rw [←natDegree_mul hun hp.ne_zero,he,natDegree_C_mul hu.ne_zero]
  rw [map_mul QuadraticAlgebra.norm,leadingCoeff_mul,map_mul,←hd]
  rw [show C u.norm.leadingCoeff*C H.norm.leadingCoeff*q =
        u.norm*(C H.norm.leadingCoeff*p) by rw [mul_left_comm u.norm, he];ring]
  exact ht.mul_left (full_unit (q:=u.norm) rfl (by rw [coeff_natDegree];exact hu))

theorem Signal.oddBits (a : Signal J p H k i)
    (ht : Window k p.natDegree (C H.norm.leadingCoeff*p) H.norm allBits) :
    Window k (p^exponent).natDegree (C (H^exponent).norm.leadingCoeff*p^exponent)
      (H^exponent).norm allBits := by
  have h := ht.odd a.full a.depth exponent_odd
  rw [map_pow QuadraticAlgebra.norm,leadingCoeff_pow,map_pow,natDegree_pow,mul_comm exponent]
  rw [mul_pow] at h
  exact h

theorem Signal.riseBits (a : Signal J p H 1 i) (n : ℕ)
    (ht : ∃ t : K[X], Choice t ∧ Window 1 p.natDegree (C H.norm.leadingCoeff*p) H.norm t) :
    ∃ w : K[X], w ≠ allBits ∧ Window (n+1) (p^(2^n)).natDegree
      (C (H^(2^n)).norm.leadingCoeff*p^(2^n)) (H^(2^n)).norm w := by
  obtain ⟨t,hc,ht⟩ := ht
  obtain ⟨w,hw,h⟩ := ht.lifted a.full hc n
  refine ⟨w,hw,?_⟩
  rw [map_pow QuadraticAlgebra.norm,leadingCoeff_pow,map_pow,natDegree_pow,mul_comm (2^n:ℕ)]
  rw [mul_pow] at h
  exact h

theorem Signal.red_ne (a : Signal J p H k i) : red H ≠ 0 := by
  intro h
  apply a.full.1
  change LocalTwo.downP H.norm=0
  rw [←redNorm,h];simp [QuadraticAlgebra.norm_def]

theorem Signal.clash (a : Signal J p H k i) (b : Signal J p G n j) (hne : i ≠ j)
    {g : Fiber} (he : J.map red = Ideal.span {g}) (hd : g.norm.natDegree=p.natDegree)
    (hs : ∀ t : Integral, 2*t ∈ J → t ∈ J) : False := by
  have htop := compare he hs (b.near.weaken (min_le_right k n))
    (b.degree.trans hd.symm).le b.red_ne (a.near.weaken (min_le_left k n))
    (a.degree.trans hd.symm).le (lt_min a.depth b.depth)
  dsimp at htop
  rw [hd,←a.degree,coeff_natDegree,a.degree,←b.degree,coeff_natDegree,b.degree] at htop
  have hA := (PerturbFlip a.error).mul_left
    (full_unit (q:=C G.norm.leadingCoeff) (natDegree_C _) (by rw [coeff_C_zero];exact b.unit))
  have hB := (PerturbFlip b.error).mul_left
    (full_unit (q:=C H.norm.leadingCoeff) (natDegree_C _) (by rw [coeff_C_zero];exact a.unit))
  rw [zero_add,mul_left_comm (C G.norm.leadingCoeff) (C H.norm.leadingCoeff)] at hA
  rw [zero_add] at hB
  exact hA.separate_min hB a.gap.2 b.gap.2 hne (by decide) htop

theorem Signal.distinguish (a : Signal J p H k i) (b : Signal J p G n j)
    (ha : Window k p.natDegree (C H.norm.leadingCoeff*p) H.norm allBits)
    {w : K[X]} (hw : w ≠ allBits)
    (hb : Window n p.natDegree (C G.norm.leadingCoeff*p) G.norm w)
    {g : Fiber} (he : J.map red = Ideal.span {g}) (hd : g.norm.natDegree=p.natDegree)
    (hs : ∀ t : Integral, 2*t ∈ J → t ∈ J) : False := by
  have htop := compare he hs (b.near.weaken (min_le_right k n))
    (b.degree.trans hd.symm).le b.red_ne (a.near.weaken (min_le_left k n))
    (a.degree.trans hd.symm).le (lt_min a.depth b.depth)
  dsimp at htop
  rw [hd,←a.degree,coeff_natDegree,a.degree,←b.degree,coeff_natDegree,b.degree] at htop
  have h1 := full_unit (q:=C G.norm.leadingCoeff) (natDegree_C _) (by rw [coeff_C_zero];exact b.unit)
  have h2 := full_unit (q:=C H.norm.leadingCoeff) (natDegree_C _) (by rw [coeff_C_zero];exact a.unit)
  have hA := (PerturbFlip a.error).mul_left h1
  have hB := (PerturbFlip b.error).mul_left h2
  have hA' := (ha.flip a.depth).mul_left h1
  have hB' := (hb.flip b.depth).mul_left h2
  rw [zero_add,mul_left_comm (C G.norm.leadingCoeff) (C H.norm.leadingCoeff)] at hA hA'
  rw [zero_add] at hB hB'
  rcases lt_trichotomy k n with hkn|rfl|hkn
  · rw [min_eq_left hkn.le] at htop
    exact hA.no_top a.gap.2 (by decide) (htop.trans (top_of_perturb hkn hB))
  · rw [min_self] at htop
    have hf := h2.mul (b.full.left b.error b.depth (by decide))
    rw [zero_add] at hf
    exact hw (hB'.agree hA' hf htop.symm)
  · rw [min_eq_right hkn.le] at htop
    exact hB.no_top b.gap.2 (by decide) (htop.symm.trans (top_of_perturb hkn hA))

end
end F517Half.COverlap

end

section
namespace F517Half.COverlap
open Polynomial GoodTwo CLocalTwo F517Profile
open LocalTwo (B down)
noncomputable section
local instance : CharZero B := baseZero

def Frontier (L : Ideal Rational) : Prop :=
  ∃ (q : B[X]) (G : Integral) (j : ℕ), q.Monic ∧ Pinned L q ∧ (j=1 ∨ j=5) ∧
    Signal ((L.comap inc)^exponent) (q^exponent) G 1 j ∧
    (j=1 → ∃ t : GoodTwo.K[X], Choice t ∧ Window 1 (q^exponent).natDegree
      (C G.norm.leadingCoeff*q^exponent) G.norm t)

theorem exact_escape {x y : ℚ} (hy : 5*y^2=4*x^17+1) (hn : x ≠ 1) :
    ∃ L : Ideal Rational, Good L ∧ ¬HasHalf L ∧ ¬Frontier L := by
  obtain ⟨I,p,H,k,d,i,ho,n,L,u,_,hstop,hL,hu,⟨r,hr,hru⟩,he⟩ := maximal_obstruction hy hn
  refine ⟨L,hL,hstop,?_⟩
  rintro ⟨q,G,j,hq,hpin,hj,hG,hbits⟩
  have hp := ho.2.2.1
  have hi := ho.2.1
  have hlink := norm_link ho.2.2.2.2.1 hp hpin hq he
  have hA := (ho.signal.scale (normUnit hr hru) hlink hp).odd
  rw [←he,←pow_mul,←pow_mul q,mul_comm (2^n:ℕ) exponent,pow_mul,pow_mul q] at hA
  have hB := hG.rise n
  obtain ⟨g,_,hg⟩ := residuePrincipal L hL
  have hg' : (((L.comap inc)^exponent)^(2^n)).map red = Ideal.span {g^(2^n)} := by
    rw [Ideal.map_pow,Ideal.map_pow,hg,Ideal.span_singleton_pow]
  have hd : (g^(2^n)).norm.natDegree=((q^exponent)^(2^n)).natDegree := by
    rw [map_pow,pin_fiber hpin hq hg,natDegree_pow,natDegree_pow,natDegree_pow,natDegree_pow,
      hq.natDegree_map]
  have hs : ∀ t : Integral, 2*t ∈ ((L.comap inc)^exponent)^(2^n) →
      t ∈ ((L.comap inc)^exponent)^(2^n) := by
    rw [←pow_mul,mul_comm exponent,pow_mul,←contractPow]
    exact cancelTwo _
  by_cases hij : i=j
  · have hi' : i=1 := by omega
    subst hi'
    obtain ⟨w,hw,hb⟩ := hG.riseBits n (hbits (by omega))
    have ha := (ho.signal.scale (normUnit hr hru) hlink hp).oddBits
      (scaleBits (normUnit hr hru) hlink hp ho.bits)
    rw [←pow_mul q,mul_comm (2^n:ℕ) exponent,pow_mul q] at ha
    exact hA.distinguish hB ha hw hb hg' hd hs
  exact hA.clash hB hij hg' hd hs

theorem c17_of_frontier (h : ∀ L : Ideal Rational, Good L → ¬HasHalf L → Frontier L)
    {x y : ℚ} (hy : 5*y^2=4*x^17+1) : x=1 := by
  by_contra hn
  obtain ⟨L,hL,hl,hf⟩ := exact_escape hy hn
  exact hf (h L hL hl)

end
end F517Half.COverlap

end

end

section

/- Source: adapted from Conjectures.Goldbach.Anon16Fermat5p13.A114 and Stoll section 8. -/

/- Adapted from Conjectures.Goldbach.Anon16Fermat5p11.Part114. -/
section
namespace F517Half.Ideals
open Polynomial Submodule.IsPrincipal

def imIdeal {f : ℚ[X]} (I : Ideal (Curve f)) : Ideal ℚ[X] := by
  refine { carrier := {b | ∃ z ∈ I, z.im = b}, zero_mem' := ⟨0,I.zero_mem,rfl⟩, add_mem' := ?_, smul_mem' := ?_ }
  · rintro x y ⟨z,hz,rfl⟩ ⟨w,hw,rfl⟩
    exact ⟨z+w,I.add_mem hz hw,rfl⟩
  · rintro a b ⟨z,hz,rfl⟩
    refine ⟨embed f a*z,I.mul_mem_left _ hz,?_⟩
    change a*z.im+0*z.re+0*0*z.im=a*z.im
    ring

theorem spanPairHNF {f : ℚ[X]} (I : Ideal (Curve f)) (hi : I ≠ ⊥) :
    ∃ (a b : ℚ[X]) (z : Curve f), b ≠ 0 ∧ z.im = b ∧ b ∣ a ∧ b ∣ z.re ∧
      (∀ t, embed f t ∈ I ↔ a ∣ t) ∧ I = Ideal.span {embed f a,z} := by
  let a := generator (I.comap (embed f))
  let b := generator (imIdeal I)
  have ha : ∀ t, embed f t ∈ I ↔ a ∣ t :=
    fun _ => mem_iff_generator_dvd (I.comap (embed f))
  have hb : ∀ z ∈ I, b ∣ z.im :=
    fun z hz => (mem_iff_generator_dvd (imIdeal I)).mp ⟨z,hz,rfl⟩
  have hb' : ∀ z ∈ I, b ∣ z.re := by
    intro z hz
    have hh := hb _ (I.mul_mem_left (⟨0,1⟩ : Curve f) hz)
    change b ∣ 0*z.im+1*z.re+0*1*z.im at hh
    simpa using hh
  have h0 : b ≠ 0 := by
    intro e
    apply hi
    apply le_antisymm _ bot_le
    intro z hz
    rw [Submodule.mem_bot]
    apply QuadraticAlgebra.ext
    · exact zero_dvd_iff.mp ((congrArg (fun q : ℚ[X] => q ∣ z.re) e).mp (hb' z hz))
    · exact zero_dvd_iff.mp ((congrArg (fun q : ℚ[X] => q ∣ z.im) e).mp (hb z hz))
  obtain ⟨z,hz,hz'⟩ := (show ∃ z ∈ I, z.im = b from generator_mem (imIdeal I))
  have ha' := (ha a).mpr (dvd_refl _)
  refine ⟨a,b,z,h0,hz',hb' _ ha',hb' z hz,ha,?_⟩
  apply le_antisymm
  · intro t ht
    obtain ⟨c,hc⟩ := hb t ht
    let w := t - embed f c * z
    have hw : w ∈ I := I.sub_mem ht (I.mul_mem_left _ hz)
    have he : embed f w.re = w := by
      apply QuadraticAlgebra.ext
      · rfl
      · change 0=t.im-(c*z.im+0*z.re+0*0*z.im)
        rw [hc,hz'];ring
    have hw' := (ha w.re).mp (he.symm ▸ hw)
    obtain ⟨d,hd⟩ := hw'
    rw [hd,map_mul] at he
    exact Ideal.mem_span_pair.mpr ⟨embed f d,embed f c,by rw [mul_comm,he];unfold w;ring⟩
  · rw [Ideal.span_le]
    intro t ht
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ht
    rcases ht with rfl|rfl
    · exact ha'
    · exact hz

theorem normalPair {f : ℚ[X]} (I : Ideal (Curve f)) (hi : I ≠ ⊥) :
    ∃ b u v : ℚ[X], b ≠ 0 ∧ u ∣ f-v^2 ∧
      I = Ideal.span {embed f b} * pairIdeal f u v := by
  obtain ⟨a,b,z,hb,hz,⟨u,hu⟩,⟨w,hw⟩,ha,hI⟩ := spanPairHNF I hi
  let v := -w
  have he : z = embed f b * sectionY f v := by
    apply QuadraticAlgebra.ext
    · change z.re=b*(-v)+f*0*1
      rw [hw];unfold v;ring
    · change z.im=b*1+0*(-v)+0*0*1
      rw [hz];ring
  refine ⟨b,u,v,hb,?_,?_⟩
  · have hl : (sectionY f v)*star (sectionY f v)=embed f (v^2-f) := by
      rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star]
      apply congrArg (embed f)
      rw [QuadraticAlgebra.norm_def]
      change (-v)*(-v)+0*(-v)*1-f*1*1=v^2-f
      ring
    have hz' : z ∈ I := by rw [hI]; exact Ideal.subset_span (by simp)
    have hh := I.mul_mem_right (star (sectionY f v)) hz'
    rw [he,mul_assoc,hl,← map_mul] at hh
    have hd := (ha _).mp hh
    rw [hu] at hd
    exact dvd_sub_comm.mp ((mul_dvd_mul_iff_left hb).mp hd)
  · rw [hI,he,hu,map_mul]
    unfold pairIdeal
    rw [Ideal.span_insert,Ideal.span_insert (embed f u),Ideal.mul_sup,
      Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_mul_span_singleton]


theorem notFSquare {f : ℚ[X]} (hd : f.natDegree=17) (v : ℚ[X]) : f-v^2 ≠ 0 := by
  intro e
  have hh := congrArg natDegree (sub_eq_zero.mp e)
  rw [hd,natDegree_pow] at hh
  omega

theorem curveNormNe {f : ℚ[X]} (hd : f.natDegree=17) {z : Curve f} (hz : z ≠ 0) :
    QuadraticAlgebra.norm z ≠ 0 := by
  intro h
  rw [QuadraticAlgebra.norm_def] at h
  have hh : z.re^2=f*z.im^2 := by linear_combination h
  by_cases he : z.im=0
  · have he' : z.re = 0 := by
      by_contra h'
      exact pow_ne_zero 2 h' (by rw [hh,he];ring)
    exact hz (QuadraticAlgebra.ext he' he)
  have hf : f ≠ 0 := by intro e; rw [e,natDegree_zero] at hd;omega
  have hh' := congrArg natDegree hh
  rw [natDegree_pow,natDegree_mul hf (pow_ne_zero 2 he),hd,natDegree_pow] at hh'
  omega

theorem curveMulNe {f : ℚ[X]} (hd : f.natDegree=17) {z w : Curve f} (hz : z ≠ 0) (hw : w ≠ 0) :
    z*w ≠ 0 := by
  intro h
  have hh := congrArg QuadraticAlgebra.norm h
  rw [map_mul,QuadraticAlgebra.norm_zero] at hh
  exact mul_ne_zero (curveNormNe hd hz) (curveNormNe hd hw) hh

theorem pairNormalize (f u v : ℚ[X]) : pairIdeal f u v = pairIdeal f (normalize u) v := by
  have he : Ideal.span {embed f u} = Ideal.span {embed f (normalize u)} := by
    apply le_antisymm
    · exact Ideal.span_singleton_le_span_singleton.mpr (map_dvd (embed f) (normalize_dvd_iff.mpr dvd_rfl))
    · exact Ideal.span_singleton_le_span_singleton.mpr (map_dvd (embed f) (dvd_normalize_iff.mpr dvd_rfl))
  unfold pairIdeal
  rw [Ideal.span_insert,Ideal.span_insert (embed f (normalize u)),he]


end F517Half.Ideals
end

namespace F517Half.COverlap
open Polynomial CLocalTwo Ideals
open LocalTwo (B down up upP upInj)
noncomputable section
local instance : CharZero B := baseZero

theorem lift_monic {p : B[X]} {q : ℚ[X]} (hp : p.Monic) (hq : q.Monic)
    (h : q ∣ upP p) : ∃ s : B[X], s.Monic ∧ upP s=q := by
  let _ : Algebra B ℚ := up.toAlgebra
  let _ : FaithfulSMul B ℚ := (faithfulSMul_iff_algebraMap_injective B ℚ).mpr upInj
  let _ : IsFractionRing B ℚ := IsFractionRing.of_field B ℚ (by
    intro z
    obtain ⟨n,b,hb⟩ := LocalTwo.clearQ z
    refine ⟨b,2^n,?_⟩
    change z=up b/up (2^n)
    rw [map_pow,map_ofNat,eq_div_iff (by positivity : (2:ℚ)^n ≠ 0),hb])
  obtain ⟨s,hs⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ hp h
  rw [hq.leadingCoeff,map_one,mul_one] at hs
  refine ⟨s,?_,hs⟩
  apply upInj
  rw [map_one,← hq.leadingCoeff,←hs]
  exact (leadingCoeff_map_of_injective upInj _).symm

theorem pin_rational {I : Ideal Rational} {b u v : ℚ[X]} (hu : u ∣ c17f-v^2)
    (hI : I = Ideal.span {embed c17f b} * pairIdeal c17f u v) :
    I*I.map (conjugate c17f)= Ideal.span {embed c17f ((normalize b)^2 * normalize u)} := by
  have HB : Ideal.span {embed c17f b} = Ideal.span {embed c17f (normalize b)} := by
    apply le_antisymm
    · exact Ideal.span_singleton_le_span_singleton.mpr
        (map_dvd _ (normalize_dvd_iff.mpr dvd_rfl))
    · exact Ideal.span_singleton_le_span_singleton.mpr
        (map_dvd _ (dvd_normalize_iff.mpr dvd_rfl))
  have he : conjugate c17f (embed c17f b) = embed c17f b := (conjugate c17f).commutes _
  rw [hI,Ideal.map_mul,mul_mul_mul_comm,Ideal.map_span,Set.image_singleton,he,HB,
    pairNormalize c17f u v,pair_conj sep17 (normalize_dvd_iff.mpr hu),
    Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_mul_span_singleton,
    map_mul,map_pow,sq]

theorem Good.normal {I : Ideal Rational} (hi : Good I) :
    ∃ (b u v : ℚ[X]) (q : B[X]), b ≠ 0 ∧ u.Monic ∧ u ∣ c17f-v^2 ∧
      I = Ideal.span {embed c17f b} * pairIdeal c17f u v ∧
      q.Monic ∧ Pinned I q ∧ upP q=(normalize b)^2 * u := by
  obtain ⟨b,u,v,hb,hu,hI⟩ := normalPair (f:=c17f) I hi.nonzero
  have ho := pin_rational hu hI
  obtain ⟨p,hp,hpI⟩ := hi
  rw [inc_affine] at hpI
  have H : embed c17f (upP p)*embed c17f (upP p) ∈ I*I.map (conjugate c17f) := by
    have hm := Ideal.mem_map_of_mem (conjugate c17f) hpI
    rw [show conjugate c17f (embed c17f (upP p)) = embed c17f (upP p) from (conjugate c17f).commutes _] at hm
    exact Ideal.mul_mem_mul hpI hm
  rw [ho,Ideal.mem_span_singleton,←map_mul] at H
  have hdiv := reflectDvd c17f _ _ H
  have hu0 : u ≠ 0 := ne_zero_of_dvd_ne_zero (notFSquare (f:=c17f)
    (by exact natDegree_X_pow_sub_C _) v) hu
  have hmu := monic_normalize hu0
  obtain ⟨q,hq,hq'⟩ := lift_monic (hp.mul hp) (((monic_normalize hb).pow 2).mul hmu)
    (by rw [map_mul];exact hdiv)
  refine ⟨b,normalize u,v,q,hb,hmu,normalize_dvd_iff.mpr hu,?_,hq,?_,hq'⟩
  · rw [hI,pairNormalize c17f u v]
  · rw [Pinned,inc_affine,hq',ho]
end
end F517Half.COverlap

end

section

/- Source: adapted from Conjectures.Goldbach.Anon16Fermat5p13.A115 and Stoll section 8. -/

/- Adapted from Conjectures.Goldbach.Anon16Fermat5p11.Part115.
   The degree-17 exceptional gap is tracked through a four-term window. -/

section
namespace F517Half.COverlap
open Polynomial GoodTwo CLocalTwo F517Profile F517BoundedPole
open LocalTwo (B down downP downPKer)
noncomputable section
local instance : CharZero B := baseZero

theorem leading_sign (G : Integral) :
    ∃ a : B, G.norm.leadingCoeff=(-1)^G.norm.natDegree*a^2 := by
  have hN : G.norm=normPoly (X^17+5^16) 390625 G.re G.im := by
    rw [QuadraticAlgebra.norm_def,normPoly];ring
  have hf : (X^17+5^16 : B[X]).natDegree=17 := by
    rw [←map_ofNat (C : B →+* B[X]) 5,←map_pow,natDegree_X_pow_add_C]
  have hm : (X^17+5^16 : B[X]).Monic := by
    rw [←map_ofNat (C : B →+* B[X]) 5,←map_pow]
    exact monic_X_pow_add_C _ (by decide)
  have hh : (390625:B[X]).natDegree ≤ 8 := by
    rw [←map_ofNat (C : B →+* B[X]) 390625,natDegree_C];decide
  rw [hN]
  by_cases him : G.im=0
  · refine ⟨G.re.leadingCoeff,?_⟩
    simp [normPoly,him,leadingCoeff_pow,natDegree_pow,pow_mul]
  by_cases hv : G.re=0 ∨ 2*G.re.natDegree < 2*G.im.natDegree+17
  · obtain ⟨hd,hl⟩ := norm_odd hf hm hh him hv
    refine ⟨G.im.leadingCoeff,?_⟩
    rw [hl,hd,pow_add,pow_mul];ring
  push Not at hv
  obtain ⟨hd,hl⟩ := norm_even hf hh hv.1 (b:=G.im) (Or.inr (by omega))
  exact ⟨G.re.leadingCoeff,by rw [hl,hd,pow_mul];ring⟩

structure Ready (L : Ideal Rational) (p : B[X]) (G : Integral) (E : B[X]) : Prop where
  near : Near ((L.comap inc)^exponent) 1 G
  degree : G.norm.natDegree = (p^exponent).natDegree
  unit : IsUnit G.norm.leadingCoeff
  error : C G.norm.leadingCoeff*p^exponent = G.norm+2*E
  height : E.natDegree ≤ (p^exponent).natDegree
  vanish : E.coeff (p^exponent).natDegree=0

theorem Pinned.prepare {L : Ideal Rational} {p : B[X]} (hi : Pinned L p) (hp : p.Monic) :
    ∃ G E, Ready L p G E := by
  obtain ⟨g,hg,hg'⟩ := residuePrincipal L (hi.good hp)
  obtain ⟨G,hG,hD,t,ht,e,he⟩ := first _ _ hg hg'
  have hnear : Near ((L.comap inc)^exponent) 1 G := ⟨t,ht,e,he⟩
  have hr := hnear.fixed (by decide : 0 < 1) (by rw [Ideal.map_pow,hg']) hG hD
  have hmod : downP G.norm=downP (p^exponent) := by
    rw [←redNorm,hr,pin_fiber hi hp hg',map_pow];rfl
  have hdeg : (downP G.norm).natDegree=(p^exponent).natDegree := by
    rw [hmod];exact (hp.pow exponent).natDegree_map down
  have hn : G.norm.natDegree=(p^exponent).natDegree := by
    rw [←hr,redNorm] at hD
    rw [hdeg] at hD
    exact hD.antisymm (by rw [←hdeg];exact natDegree_map_le)
  have hl : down G.norm.leadingCoeff=1 := by
    rw [←coeff_natDegree,hn,←coeff_map]
    change (downP G.norm).coeff _=_
    rw [hmod,←hdeg,hmod,coeff_natDegree]
    exact ((hp.pow exponent).map down).leadingCoeff
  have hu := unitLC (by rw [hl];exact one_ne_zero)
  have hz : downP (C G.norm.leadingCoeff*p^exponent - G.norm)=0 := by
    rw [map_sub,map_mul,show downP (C G.norm.leadingCoeff) = C (down G.norm.leadingCoeff) from
      map_C _,hl,map_one,one_mul,hmod,sub_self]
  obtain ⟨E,hE⟩ := downPKer.mp hz
  have h2 : (2:B[X]) ≠ 0 := by norm_num
  refine ⟨G,E,hnear,hn,hu,by linear_combination hE,?_,?_⟩
  · by_cases hE' : E=0
    · simp [hE']
    have h := natDegree_sub_le (C G.norm.leadingCoeff*p^exponent) G.norm
    rw [hE,natDegree_mul h2 hE',natDegree_C_mul hu.ne_zero,hn,max_self] at h
    exact le_trans (Nat.le_add_left _ _) h
  · have h := congrArg (fun f : B[X] => f.coeff (p^exponent).natDegree) hE
    rw [coeff_sub,coeff_C_mul,(hp.pow _).coeff_natDegree,mul_one,←hn,
      coeff_natDegree,sub_self,←map_ofNat (C:B →+* B[X]) 2,coeff_C_mul,hn] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (by norm_num)

end
end F517Half.COverlap

end

section
namespace F517Half.COverlap
open Polynomial CLocalTwo F517Profile Fermat517.C17
open LocalTwo (B down downP downPKer)
noncomputable section
local instance : CharZero B := baseZero

variable {D K : Type*} [CommRing D] [IsDomain D] [Field K] [Algebra D K] [IsIntegrallyClosedIn D K]
variable {b : D} {ι : B →+* D} {t : K} {p E : B[X]} {L : Ideal Rational} {G : Integral}

def Bad (b : D) (z : K) : Prop :=
  ∃ (c : D) (r : ℕ), Gap b r c ∧ ¬ b ∣ c ∧ (r ≤ 6 ∨ r=8 ∨ r=9 ∨ r=13) ∧ (r=9 → Word b c) ∧
    ∃ x : K, z=algebraMap D K c*x^2

omit [IsIntegrallyClosedIn D K] in
theorem signed_ne (h : Dyadic ι down b) (hl : Function.Injective (algebraMap D K))
    (ht : (algebraMap D K b)^2*t= -5) (hp : p.Monic) :
    (-1:K)^p.natDegree*p.eval₂ ((algebraMap D K).comp ι) t ≠ 0 := by
  apply mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  intro hz
  obtain ⟨u,he,hu⟩ := h.low (E:=p) (n:=p.natDegree) (i:=0) (by decide)
    (hp.map down).ne_zero (by rw [hp.natDegree_map,add_zero])
  rw [mul_zero,pow_zero,one_mul] at he
  have hw : weighted ι b p.natDegree p=0 := by
    apply hl
    rw [weighted_eval _ _ _ ht le_rfl,hz,mul_zero,map_zero]
  exact hu (by rw [←he,hw];exact dvd_zero _)

omit [IsDomain D] [IsIntegrallyClosedIn D K] in
theorem Ready.bad (a : Ready L p G E) (ι : B →+* D)
    (hc : Bad b ((-1:K)^p.natDegree*p.eval₂ ((algebraMap D K).comp ι) t)) :
    Bad b ((C G.norm.leadingCoeff*p^exponent).eval₂ ((algebraMap D K).comp ι) t) := by
  obtain ⟨c,r,hg,hu,hr,hword,x,hx⟩ := hc
  obtain ⟨v,hv⟩ := leading_sign G
  let f := (algebraMap D K).comp ι
  have he : (C G.norm.leadingCoeff*p^exponent).eval₂ f t =
      (f v)^2*((-1:K)^p.natDegree*p.eval₂ f t)^exponent := by
    rw [eval₂_mul,eval₂_C,eval₂_pow,hv,a.degree,natDegree_pow,map_mul,map_pow,map_neg,map_one,
      map_pow,mul_comm exponent,pow_mul,mul_pow]
    ring
  obtain ⟨k,hk⟩ := exponent_odd
  refine ⟨c,r,hg,hu,hr,hword,f v*(algebraMap D K c*x^2)^k*x,?_⟩
  unfold f at he
  rw [he,hx,hk,pow_succ _ (2*k),mul_comm 2 k,pow_mul]
  unfold f
  ring

theorem profile_window {n : ℕ} {q g : B[X]} (he : q=g+2*E) (hp : Profile down n q E) :
    ∃ t : GoodTwo.K[X], Choice t ∧ Window 1 n q g t := by
  obtain ⟨T,hT,ht⟩ := hp
  refine ⟨T.map down,?_,E,by rw [pow_one];exact he,?_⟩
  · unfold Choice
    subst T
    simp only [Polynomial.map_add,Polynomial.map_pow,Polynomial.map_X]
  · have hm : q.map down=g.map down := by
      rw [he,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_ofNat,
        two_poly (by decide : (2:GoodTwo.K)=0),zero_mul,add_zero]
    simp only [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,hm] at ht
    rw [Lo,degree_lt_iff_coeff_zero]
    exact ht

theorem Ready.gap (a : Ready L p G E) (h : Dyadic ι down b)
    (hl : Function.Injective (algebraMap D K)) (ht : (algebraMap D K b)^2*t= -5)
    (hu : ∀ d : D, ¬ b ∣ d → IsUnit d) (hp : p.Monic)
    (hc : Bad b ((-1:K)^p.natDegree*p.eval₂ ((algebraMap D K).comp ι) t)) :
    ∃ j : ℕ, (j=1 ∨ j=5) ∧ E.map down ≠ 0 ∧
      (E.map down).natDegree+j=(p^exponent).natDegree ∧
      (j=1 → ∃ w : GoodTwo.K[X], Choice w ∧ Window 1 (p^exponent).natDegree
        (C G.norm.leadingCoeff*p^exponent) G.norm w) := by
  let q := C G.norm.leadingCoeff*p^exponent
  let n := (p^exponent).natDegree
  have hq : q.natDegree=n := natDegree_C_mul a.unit.ne_zero
  have hfull : Full down n q := by
    apply full_unit hq
    rw [show q=C G.norm.leadingCoeff*p^exponent from rfl,coeff_C_mul,(hp.pow _).coeff_natDegree,mul_one]
    exact a.unit
  obtain ⟨u,hz,hbu⟩ := h.low (E:=q) (n:=n) (i:=0) (by decide) hfull.1
    (by rw [hfull.2,add_zero])
  rw [mul_zero,pow_zero,one_mul] at hz
  have hw : ¬ b ∣ weighted ι b n q := by rw [hz];exact hbu
  obtain ⟨c,r,hg,hbc,hr,hword,x,hx⟩ := a.bad ι hc
  have hy : ∃ y : K, algebraMap D K (weighted ι b n q) = algebraMap D K c*y^2 := by
    refine ⟨(algebraMap D K b)^n*x,?_⟩
    rw [weighted_eval _ _ _ ht hq.le]
    unfold q
    rw [hx,mul_comm 2 n,pow_mul];ring
  obtain ⟨w,hw',hbw⟩ := class_to_local hl hw (hu _ hbc) hy
  have hgab : Gap b r (weighted ι b n q) := by rw [hw'];exact hg.mul_square h.prime hbw
  have hbound := (integralBounds G n).mp a.degree.le
  have hh : q=G.re^2-5^8*G.re*G.im-(X^17+5^16)*G.im^2+2*E := by
    unfold q
    rw [a.error,QuadraticAlgebra.norm_def]
    ring
  obtain ⟨s,hs⟩ := weighted_norm ι hl ht h.two hq.le a.height hbound.1 hbound.2 hh
  obtain ⟨hne,hd,hr5⟩ := h.profile a.height hs (by omega) hgab
  have hv : (E.map down).natDegree ≠ (p^exponent).natDegree := by
    intro he
    apply leadingCoeff_ne_zero.mpr hne
    rw [←coeff_natDegree,he,coeff_map,a.vanish,map_zero]
  refine ⟨r-8,by omega,hne,hd,?_⟩
  intro hj
  have hwq : Word b (weighted ι b n q) := by
    rw [hw']
    exact (hword (by omega)).mul_square w
  exact profile_window a.error (h.word_profile hl ht hq.le a.height hs hwq)

theorem Pinned.frontier {b : D} (hi : Pinned L p) (hp : p.Monic)
    (h : Dyadic ι down b) (hl : Function.Injective (algebraMap D K))
    (ht : (algebraMap D K b)^2*t= -5) (hu : ∀ d : D, ¬ b ∣ d → IsUnit d)
    (hc : Bad b ((-1:K)^p.natDegree*p.eval₂ ((algebraMap D K).comp ι) t)) : Frontier L := by
  obtain ⟨G,E,a⟩ := hi.prepare hp
  obtain ⟨j,hj,hne,hd,hw⟩ := a.gap h hl ht hu hp hc
  refine ⟨p,G,j,hp,hi,hj,?_,hw⟩
  exact ⟨by decide,by omega,a.near,a.degree,a.unit,
      E,by rw [pow_one];exact a.error,hne,hd⟩

end
end F517Half.COverlap

end

end

section

/- Source: adapted from Conjectures.Goldbach.Anon16Fermat5p13.A116 and Stoll section 8. -/

/- Adapted from Conjectures.Goldbach.Anon16Fermat5p11.Part116. -/
/-! A square signed norm gives an ideal-class half. Only the nonvanishing
of the signed norm is required; the principal factor is not cancelled in
the ideal semiring. -/
noncomputable section
namespace F517Half.COverlap
open Polynomial CLocalTwo Ideals
open LocalTwo (B upP)

theorem signed_pin {b u : ℚ[X]} {p : B[X]} (hb : b ≠ 0) (hu : u.Monic)
    (hp : upP p=(normalize b)^2*u) :
    AdjoinRoot.mk c17f ((-1)^(upP p).natDegree*(upP p)) =
      AdjoinRoot.mk c17f ((-1)^u.natDegree*u) * (AdjoinRoot.mk c17f (normalize b))^2 := by
  rw [hp,natDegree_mul (pow_ne_zero _ (monic_normalize hb).ne_zero) hu.ne_zero,natDegree_pow,
    pow_add,pow_mul,neg_sq,one_pow,one_pow,one_mul,map_mul,map_mul,map_mul,map_pow _ (normalize b)]
  ring

theorem halve_of_square {I : Ideal Rational} {b u v : ℚ[X]} {p : B[X]}
    (hi : Irreducible c17f) (hb : b≠0) (hu : u.Monic) (hdiv : u ∣ c17f-v^2)
    (hI : I = Ideal.span {embed c17f b} * pairIdeal c17f u v)
    (hp : upP p=(normalize b)^2*u)
    (hn : AdjoinRoot.mk c17f ((-1)^(upP p).natDegree*(upP p)) ≠ 0)
    (hs : IsSquare (AdjoinRoot.mk c17f ((-1)^(upP p).natDegree*(upP p)))) :
    HasHalf I := by
  let _ : Fact (Irreducible c17f) := ⟨hi⟩
  rw [signed_pin hb hu hp] at hn hs
  have hb' : AdjoinRoot.mk c17f (normalize b) ≠ 0 := by
    intro h
    exact hn (by rw [h]; simp)
  have hcop : IsCoprime c17f u := by
    apply hi.coprime_iff_not_dvd.mpr
    intro h
    exact hn (by rw [map_mul,AdjoinRoot.mk_eq_zero.mpr h,mul_zero,zero_mul])
  have hsq : IsSquare (AdjoinRoot.mk c17f ((-1)^u.natDegree*u)) := by
    obtain ⟨s,hs⟩ := (isSquare_iff_exists_sq _).mp hs
    refine (isSquare_iff_exists_sq _).mpr ⟨s/AdjoinRoot.mk c17f (normalize b),?_⟩
    rw [div_pow,eq_div_iff (pow_ne_zero _ hb'),hs]
  have hbe : embed c17f b ≠ 0 := by
    intro he
    exact hb (congrArg QuadraticAlgebra.re he)
  have hd : c17f.natDegree=17 := natDegree_X_pow_sub_C _
  rw [hI]
  by_cases hdeg : u.natDegree=0
  · have hpair : pairIdeal c17f u v = ⊤ := by
      rw [eq_one_of_monic_natDegree_zero hu hdeg,pairIdeal,map_one,Ideal.span_insert,
          Ideal.span_singleton_one,top_sup_eq]
    refine ⟨1,embed c17f b,hbe,?_⟩
    rw [hpair,←Ideal.one_eq_top,one_pow,mul_one,mul_one]
  have hm : c17f.Monic := monic_X_pow_sub_C _ (by decide)
  obtain ⟨J,s,hs',he⟩ := halveSmall hm hd sep17 hu (by omega) hcop hdiv hsq
  refine ⟨J,embed c17f b*s,curveMulNe hd hbe hs',?_⟩
  rw [mul_assoc,he,Ideal.span_singleton_mul_span_singleton]

end F517Half.COverlap

end
end

section

/- Arithmetic port of Anon16Fermat5p13 A117 at f3ac09af5d4b to exponent seventeen. -/

/- Adapted from Conjectures.Goldbach.Anon16Fermat5p11.Part117. -/
namespace F517Half.COverlap
open Polynomial CLocalTwo Fermat517.C17 Fermat517.NormCert
open LocalTwo (B up upP down upInj)
open NumberField IsDedekindDomain
noncomputable section
local instance : Fact (Irreducible c17f) := ⟨F517C17.irreducible_twisted⟩

abbrev T := AdjoinRoot c17f
abbrev θ : T := AdjoinRoot.root c17f
def signed (p : B[X]) := AdjoinRoot.mk c17f ((-1)^(upP p).natDegree*upP p)

theorem cm : c17f.Monic := monic_X_pow_sub_C _ (by decide)
theorem cd : Module.finrank ℚ T = 17 :=
  (AdjoinRoot.powerBasis cm.ne_zero).finrank.trans
    ((AdjoinRoot.powerBasis_dim cm.ne_zero).trans (natDegree_X_pow_sub_C _))

theorem pure_exists : ∃ b : 𝓞 T, b^17=2 ∧ (b:T)^2*θ= -5 := by
  have ht : θ^17 = -(5^17/4) := F517Good.twist_equality (F:=c17f) rfl
  have hβ := twist_to_pure ht
  let b : 𝓞 T := ⟨_,integral_generator hβ⟩
  have hb : b^17=2 := by
    apply RingOfIntegers.ext
    rw [RingOfIntegers.coe_eq_algebraMap,RingOfIntegers.coe_eq_algebraMap,map_pow,map_ofNat]
    exact hβ
  have hne : (b:T) ≠ 0 := by
    intro h
    have hβ' : (b:T)^17=2 := hβ
    rw [h,zero_pow (by decide : 17 ≠ 0)] at hβ'
    norm_num at hβ'
  have hh : -5 / (b:T)^2=θ := twist_roundtrip ht
  exact ⟨b,hb,by rw [mul_comm];exact ((div_eq_iff (pow_ne_zero _ hne)).mp hh).symm⟩

theorem signed_eval (p : B[X]) :
    signed p=(-1:T)^p.natDegree*p.eval₂ ((algebraMap ℚ T).comp up) θ := by
  rw [signed,map_mul,map_pow,map_neg,map_one,←AdjoinRoot.aeval_eq]
  change (-1:T)^(p.map up).natDegree*eval₂ (algebraMap ℚ T) θ (p.map up) = _
  rw [natDegree_map_eq_of_injective upInj,eval₂_map]

theorem signed_support {a u v : ℚ[X]} {p : B[X]} (ha : a ≠ 0) (hu : u.Monic)
    (hdiv : u ∣ c17f-v^2) (hp : upP p=(normalize a)^2*u) :
    (∀ w : HeightOneSpectrum (𝓞 T), (5:𝓞 T) ∉ w.asIdeal → IsSquare (w.valuation T (signed p))) ∧
    IsSquare (Algebra.norm ℚ (signed p)) := by
  rw [signed,signed_pin ha hu hp]
  constructor
  · intro w hw
    rw [map_mul,map_pow]
    obtain ⟨z,hz⟩ := F517Good.c17_parity_except_five (F:=c17f) rfl hu hdiv w hw
    rw [hz]
    exact (IsSquare.sq _).mul (IsSquare.sq _)
  · rw [map_mul,map_pow]
    exact (F517Norm.signed_norm_square cm hu hdiv).mul (IsSquare.sq _)

theorem mapped_gap {A D : Type*} [CommRing A] [CommRing D] {a c : A} {r : ℕ}
    (h : Gap a r c) (φ : A →+* D) (hn : ∀ x : A, ¬a ∣ x → ¬φ a ∣ φ x) :
    Gap (φ a) r (φ c) := by
  obtain ⟨x,y,e,hy⟩ := h
  exact ⟨φ x,φ y,by rw [e,map_add,map_mul,map_pow,map_pow],hn _ hy⟩

end
end F517Half.COverlap

end
