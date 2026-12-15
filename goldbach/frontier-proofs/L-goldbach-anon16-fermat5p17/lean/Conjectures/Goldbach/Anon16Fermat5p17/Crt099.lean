import Conjectures.Goldbach.Anon16Fermat5p17.Crt090
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation

/- Arithmetic for x^5 + y^5 = z^17. See Stoll, Chabauty without the Mordell-Weil group, section 8.
   Adapted from the approved Anon16Fermat5p11 and Anon16Fermat5p13 series.
   The new degree-seventeen identities are checked below in the kernel. -/

section
namespace Fermat517.UnitCert
open NumberField IsDedekindDomain HeightOneSpectrum WithZero Fermat517.C17

theorem small_square {x : ℤᵐ⁰} (hx : IsSquare x) (hl : x < 1) :
    x ≤ exp (-(2:ℤ)) := by
  obtain ⟨a,rfl⟩ := hx
  induction a using expRecOn with
  | zero => simp
  | exp a =>
    rw [←exp_add,←exp_zero,exp_lt_exp] at hl
    rw [←exp_add,exp_le_exp]
    omega

variable {K : Type*} [Field K] [NumberField K] {b : 𝓞 K}

def EvenOutside (z : K) : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 K), (5:𝓞 K) ∉ v.asIdeal → IsSquare (v.valuation K z)

theorem EvenOutside.mul_square {z : K} (h : EvenOutside z) (x : K) :
    EvenOutside (z * x^2) := by
  intro v hv
  rw [map_mul,map_pow]
  exact (h v hv).mul (IsSquare.sq _)

theorem EvenOutside.div_square {z : K} (h : EvenOutside z) (x : K) :
    EvenOutside (z / x^2) := by
  intro v hv
  rw [map_div₀,map_pow]
  exact (h v hv).div (IsSquare.sq _)

theorem EvenOutside.sq_dvd {z p : 𝓞 K} (h : EvenOutside (z:K)) (hp : Prime p)
    (hd : p ∣ z) (h5 : ¬ p ∣ 5) : p^2 ∣ z := by
  let v : HeightOneSpectrum (𝓞 K) := ⟨Ideal.span {p},(Ideal.span_singleton_prime hp.ne_zero).mpr hp,
    by simpa using hp.ne_zero⟩
  have hv : IsSquare (v.intValuation z) := by
    have hh := h v (fun hm => h5 (Ideal.mem_span_singleton.mp hm))
    rw [RingOfIntegers.coe_eq_algebraMap,v.valuation_of_algebraMap] at hh
    exact hh
  have hh : v.intValuation z < 1 :=
    (v.intValuation_lt_one_iff_mem z).mpr (Ideal.mem_span_singleton.mpr hd)
  have h2 := (v.intValuation_le_pow_iff_mem z 2).mp (small_square hv hh)
  change z ∈ Ideal.span {p} ^ 2 at h2
  rw [Ideal.span_singleton_pow] at h2
  exact Ideal.mem_span_singleton.mp h2

theorem EvenOutside.remove_five {z p : 𝓞 K} (h : EvenOutside ((z*p:𝓞 K):K)) (h5 : p ∣ 5) :
    EvenOutside (z:K) := by
  intro v hv
  have he := h v hv
  have hi : p ∉ v.asIdeal := fun hm => hv (Ideal.mem_of_dvd v.asIdeal h5 hm)
  rw [RingOfIntegers.coe_eq_algebraMap,map_mul,map_mul,
    (v.valuation_eq_one_iff_notMem (K:=K)).mpr hi,mul_one] at he
  exact he

theorem EvenOutside.remove_sq {z p : 𝓞 K} (h : EvenOutside ((z*p^2:𝓞 K):K)) (hp : p ≠ 0) :
    EvenOutside (z:K) := by
  have hh := h.div_square (p:K)
  have hne : (p:K) ≠ 0 := by simpa using hp
  rw [RingOfIntegers.coe_eq_algebraMap,map_mul,map_pow,
    RingOfIntegers.coe_eq_algebraMap (x:=p),mul_div_cancel_right₀ _ (pow_ne_zero _ hne)] at hh
  exact hh

end Fermat517.UnitCert

end

section
namespace Fermat517.UnitCert
open NumberField IsDedekindDomain HeightOneSpectrum Fermat517.C17

variable {K : Type*} [Field K] [NumberField K] {b : 𝓞 K}

def Supported (b t : 𝓞 K) : Prop :=
  ∃ (u : (𝓞 K)ˣ) (i j : ℕ), t = (u:𝓞 K) * piA b ^ i * piB b ^ j

theorem Supported.mul_prime {t p : 𝓞 K} (h : Supported b t)
    (hd : Module.finrank ℚ K = 17) (he : b^17=2) (hp : Prime p) (h5 : p ∣ 5) :
    Supported b (t*p) := by
  obtain ⟨u,i,j,ht⟩ := h
  obtain ⟨ha,hb⟩ := prime_five hd he
  rw [←five_split he] at h5
  rcases hp.dvd_or_dvd h5 with ha'|hb'
  · obtain ⟨d,hp'⟩ := (hp.associated_of_dvd ha ha').symm
    refine ⟨u*d,i+1,j,?_⟩
    rw [ht,←hp',pow_succ,Units.val_mul];ring
  · obtain ⟨d,hp'⟩ := (hp.associated_of_dvd hb hb').symm
    refine ⟨u*d,i,j+1,?_⟩
    rw [ht,←hp',pow_succ,Units.val_mul];ring

theorem integral_support (hclass : NumberField.classNumber K = 1)
    (hd : Module.finrank ℚ K = 17) (he : b^17=2)
    (z : 𝓞 K) (hz : z ≠ 0) (hv : EvenOutside (z:K)) :
    ∃ t x : 𝓞 K, Supported b t ∧ z=t*x^2 := by
  let _ : IsPrincipalIdealRing (𝓞 K) := NumberField.classNumber_eq_one_iff.mp hclass
  induction z using (wellFounded_dvdNotUnit (α := 𝓞 K)).induction with
  | h z ih =>
    by_cases hu : IsUnit z
    · exact ⟨z,1,⟨hu.unit,0,0,by simp⟩,by simp⟩
    obtain ⟨p,hi,hp⟩ := WfDvdMonoid.exists_irreducible_factor hu hz
    have hprime := UniqueFactorizationMonoid.irreducible_iff_prime.mp hi
    by_cases h5 : p ∣ 5
    · obtain ⟨y,hy⟩ := hp
      rw [mul_comm] at hy
      have hy0 : y ≠ 0 := left_ne_zero_of_mul (hy ▸ hz : y*p ≠ 0)
      rw [hy] at hv
      obtain ⟨t,x,h1,h2⟩ := ih y ⟨hy0,p,hi.not_isUnit,hy⟩ hy0 (hv.remove_five h5)
      exact ⟨t*p,x,h1.mul_prime hd he hprime h5,by rw [hy,h2];ring⟩
    obtain ⟨y,hy⟩ := hv.sq_dvd hprime hp h5
    rw [mul_comm] at hy
    have hy0 : y ≠ 0 := left_ne_zero_of_mul (hy ▸ hz : y*p^2 ≠ 0)
    have hn : ¬ IsUnit (p^2) := fun e => hi.not_isUnit
      (isUnit_of_dvd_unit (dvd_pow_self _ (by decide : 2 ≠ 0)) e)
    rw [hy] at hv
    obtain ⟨t,x,h1,h2⟩ := ih y ⟨hy0,p^2,hn,hy⟩ hy0 (hv.remove_sq hprime.ne_zero)
    exact ⟨t,x*p,h1,by rw [hy,h2];ring⟩

theorem field_support (hclass : NumberField.classNumber K = 1)
    (hd : Module.finrank ℚ K = 17) (he : b^17=2)
    (z : K) (hz : z ≠ 0) (hv : EvenOutside z) :
    ∃ (t : 𝓞 K) (x : K), Supported b t ∧ z=(t:K)*x^2 := by
  obtain ⟨a,d,hn,had⟩ := IsFractionRing.div_surjective (𝓞 K) z
  have hd' : d ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hn
  have hdk : (d:K) ≠ 0 := by simpa using hd'
  have ha : ((a*d:𝓞 K):K) = z*(d:K)^2 := by
    rw [←had,RingOfIntegers.coe_eq_algebraMap,map_mul]
    change (a:K)*(d:K)=(a:K)/(d:K)*(d:K)^2
    field_simp
  have hne : a*d ≠ 0 := fun e => (mul_ne_zero hz (pow_ne_zero _ hdk)) (by rw [←ha,e];simp)
  obtain ⟨t,x,hs,hx⟩ := integral_support hclass hd he (a*d) hne (by rw [ha]; exact hv.mul_square _)
  refine ⟨t,(x:K)/(d:K),hs,?_⟩
  rw [div_pow,←mul_div_assoc,eq_div_iff (pow_ne_zero _ hdk),←ha,hx]
  simp only [RingOfIntegers.coe_eq_algebraMap,map_mul,map_pow]

end Fermat517.UnitCert

end

section
namespace Fermat517.UnitCert
open NumberField IsDedekindDomain HeightOneSpectrum Fermat517.C17

variable {K : Type*} [Field K] [NumberField K] {b : 𝓞 K}

theorem norm_parity (hd : Module.finrank ℚ K = 17) (he : b^17=2)
    (u : (𝓞 K)ˣ) (i j : ℕ)
    (hn : IsSquare (Algebra.norm ℤ ((u:𝓞 K) * piA b^i * piB b^j))) :
    Even i := by
  obtain ⟨ha,hb⟩ := norm_five hd he
  have hu := Int.isUnit_iff_natAbs_eq.mp (u.isUnit.map (Algebra.norm ℤ))
  have hs : IsSquare ((Algebra.norm ℤ ((u:𝓞 K) * piA b^i * piB b^j)).natAbs) := by
    obtain ⟨n,hm⟩ := hn
    exact ⟨n.natAbs,by rw [hm,Int.natAbs_mul]⟩
  simp only [map_mul,map_pow,Int.natAbs_mul,Int.natAbs_pow,ha,hb,hu,one_mul] at hs
  rw [←pow_mul,←pow_add] at hs
  have hf := Nat.isSquare_iff_even_factorization.mp hs 5 (by decide)
  rw [(show Nat.Prime 5 by decide).factorization_pow,Finsupp.single_eq_same] at hf
  rw [even_iff_two_dvd] at hf ⊢
  omega

theorem integral_norm_square (t : 𝓞 K) (x : K) (hx : x ≠ 0)
    (hn : IsSquare (Algebra.norm ℚ ((t:K)*x^2))) :
    IsSquare (Algebra.norm ℤ t) := by
  rw [map_mul,map_pow] at hn
  apply Rat.isSquare_intCast_iff.mp
  rw [Algebra.coe_norm_int]
  have hh := hn.div (IsSquare.sq (Algebra.norm ℚ x))
  rwa [mul_div_cancel_right₀ _ (pow_ne_zero _ (Algebra.norm_ne_zero_iff.mpr hx))] at hh

theorem square_classes (hclass : NumberField.classNumber K = 1)
    (hd : Module.finrank ℚ K = 17) (he : b^17=2)
    (z : K) (hz : z ≠ 0)
    (hv : ∀ v : HeightOneSpectrum (𝓞 K), (5:𝓞 K) ∉ v.asIdeal → IsSquare (v.valuation K z))
    (hn : IsSquare (Algebra.norm ℚ z)) :
    ∃ (u : (𝓞 K)ˣ) (x : K) (c : 𝓞 K),
      (c=1 ∨ c=delta b) ∧ z=(u.val:K)*(c:K)*x^2 := by
  obtain ⟨t,x,⟨u,i,j,ht⟩,hx⟩ := field_support hclass hd he z hz hv
  have hnx : x ≠ 0 := by intro h;apply hz;rw [hx,h];ring
  rw [hx] at hn
  have hn' := integral_norm_square t x hnx hn
  rw [ht] at hn'
  obtain ⟨l,hl⟩ := norm_parity hd he u i j hn'
  have h : ∃ m, j=m*2 ∨ j=m*2+1 := ⟨j/2,by omega⟩
  obtain ⟨m,hm⟩ := h
  let y := piA b^l * piB b^m
  have ha : ((piA b : 𝓞 K) : K) ≠ 0 := by
    simpa using (prime_five hd he).1.ne_zero
  have hδ : delta b = piB b * (piA b)^2 := by
    change (5:𝓞 K) * piA b = _
    rw [←five_split he]
    ring
  rcases hm with rfl|rfl
  · have hy : t = (u:𝓞 K)*y^2 := by
      rw [ht,hl,pow_add,pow_mul]
      unfold y
      ring
    refine ⟨u,(y:K)*x,1,Or.inl rfl,?_⟩
    rw [hx,hy]
    simp only [RingOfIntegers.coe_eq_algebraMap,map_mul,map_pow,map_one]
    ring
  · have hy : t = (u:𝓞 K)*piB b*y^2 := by
      rw [ht,hl,pow_add,pow_succ (piB b),pow_mul]
      unfold y
      ring
    refine ⟨u,(y:K)*x/((piA b:𝓞 K):K),delta b,Or.inr rfl,?_⟩
    rw [hx,hy,hδ,div_pow,←mul_div_assoc,eq_div_iff (pow_ne_zero _ ha)]
    simp only [RingOfIntegers.coe_eq_algebraMap,map_mul,map_pow]
    ring

end Fermat517.UnitCert

end
