import Conjectures.Goldbach.Anon16Fermat5p17.Sel004
import Mathlib.RingTheory.Filtration
import Conjectures.Goldbach.Anon16Fermat5p17.Sel005

/- Source: adapted from Conjectures.Goldbach.Anon16Fermat5p13.A026 and Stoll section 8. -/

/- Adapted from Anon16Fermat5p11.Part026 by bangbangcow. -/
namespace F517Half.GoodTwo
open Polynomial Submodule.IsPrincipal

abbrev K := ZMod 2
abbrev Curve (f : K[X]) := QuadraticAlgebra K[X] f 1
noncomputable abbrev embed (f : K[X]) : K[X] →+* Curve f := algebraMap _ _
noncomputable def sectionY (f v : K[X]) : Curve f := ⟨-v,1⟩
noncomputable def pairIdeal (f u v : K[X]) : Ideal (Curve f) :=
  Ideal.span {embed f u, sectionY f v}

def imIdeal {f : K[X]} (I : Ideal (Curve f)) : Ideal K[X] := by
  refine { carrier := {b | ∃ z ∈ I, z.im = b}, zero_mem' := ⟨0,I.zero_mem,rfl⟩, add_mem' := ?_, smul_mem' := ?_ }
  · rintro x y ⟨z,hz,rfl⟩ ⟨w,hw,rfl⟩
    exact ⟨z+w,I.add_mem hz hw,rfl⟩
  · rintro a b ⟨z,hz,rfl⟩
    refine ⟨embed f a*z,I.mul_mem_left _ hz,?_⟩
    change a*z.im+0*z.re+1*0*z.im=a*z.im
    ring

theorem spanPairHNF {f : K[X]} (I : Ideal (Curve f)) (hi : I ≠ ⊥) :
    ∃ (a b : K[X]) (z : Curve f), b ≠ 0 ∧ z.im = b ∧ b ∣ a ∧ b ∣ z.re ∧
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
    change b ∣ 0*z.im+1*z.re+1*1*z.im at hh
    apply (dvd_add_left (hb z hz)).mp
    simpa using hh
  have h0 : b ≠ 0 := by
    intro e
    apply hi
    apply le_antisymm _ bot_le
    intro z hz
    rw [Submodule.mem_bot]
    apply QuadraticAlgebra.ext
    · exact zero_dvd_iff.mp ((congrArg (fun q : K[X] => q ∣ z.re) e).mp (hb' z hz))
    · exact zero_dvd_iff.mp ((congrArg (fun q : K[X] => q ∣ z.im) e).mp (hb z hz))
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
      · change 0=t.im-(c*z.im+0*z.re+1*0*z.im)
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

theorem normalPair {f : K[X]} (I : Ideal (Curve f)) (hi : I ≠ ⊥) :
    ∃ b u v : K[X], b ≠ 0 ∧ u ∣ f-(v^2-v) ∧
      I = Ideal.span {embed f b} * pairIdeal f u v := by
  obtain ⟨a,b,z,hb,hz,⟨u,hu⟩,⟨w,hw⟩,ha,hI⟩ := spanPairHNF I hi
  let v := -w
  have he : z = embed f b * sectionY f v := by
    apply QuadraticAlgebra.ext
    · change z.re=b*(-v)+f*0*1
      rw [hw];unfold v;ring
    · change z.im=b*1+0*(-v)+1*0*1
      rw [hz];ring
  refine ⟨b,u,v,hb,?_,?_⟩
  · have hl : (sectionY f v)*star (sectionY f v)=embed f (v^2-v-f) := by
      rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star]
      apply congrArg (embed f)
      rw [QuadraticAlgebra.norm_def]
      change (-v)*(-v)+1*(-v)*1-f*1*1=v^2-v-f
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


theorem ASNormNe {f : K[X]} (hd : f.natDegree=17) {z : Curve f} (hz : z ≠ 0) :
    QuadraticAlgebra.norm z ≠ 0 := by
  intro h
  rw [QuadraticAlgebra.norm_def] at h
  have hh : z.re^2+z.re*z.im=f*z.im^2 := by linear_combination h
  by_cases he : z.im=0
  · have he' : z.re = 0 := by
      by_contra h'
      exact pow_ne_zero 2 h' (by simpa [he] using hh)
    exact hz (QuadraticAlgebra.ext he' he)
  have hf : f ≠ 0 := by intro e; rw [e,natDegree_zero] at hd;omega
  have hA := natDegree_pow z.re 2
  have hB := natDegree_mul_le (p:=z.re) (q:=z.im)
  have hC := natDegree_mul hf (pow_ne_zero 2 he)
  rw [hd,natDegree_pow] at hC
  have h0 := natDegree_add_le (z.re^2) (z.re*z.im)
  rw [hh] at h0
  have hlt : (z.re*z.im).natDegree < (z.re^2).natDegree := by omega
  have ht := congrArg natDegree hh
  rw [natDegree_add_eq_left_of_natDegree_lt hlt] at ht
  omega

theorem ASDomain {f : K[X]} (hd : f.natDegree = 17) : IsDomain (Curve f) := by
  apply (isDomain_iff_noZeroDivisors_and_nontrivial _).mpr
  refine ⟨⟨?_⟩, inferInstance⟩
  intro a b h
  by_contra! hh
  have hn := congrArg QuadraticAlgebra.norm h
  rw [map_mul,QuadraticAlgebra.norm_zero] at hn
  exact mul_ne_zero (ASNormNe hd hh.1) (ASNormNe hd hh.2) hn

theorem ASInverse {f : K[X]} (hd : f.natDegree = 17) (I : Ideal (Curve f)) (hi : I ≠ ⊥) :
    ∃ (J : Ideal (Curve f)) (d : Curve f), d ≠ 0 ∧ I*J = Ideal.span {d} := by
  obtain ⟨b,u,v,hb,hp,hI⟩ := normalPair I hi
  let l := sectionY f v
  let t := star l
  have hl : l ≠ 0 := fun e => one_ne_zero (show (1:K[X]) = 0 from congrArg QuadraticAlgebra.im e)
  have hn : QuadraticAlgebra.norm l = v^2-v-f := by
    rw [QuadraticAlgebra.norm_def]
    change (-v)*(-v)+1*(-v)*1-f*1*1=v^2-v-f
    ring
  have hu : u ≠ 0 := by
    intro e
    apply ASNormNe hd hl
    rw [hn]
    exact zero_dvd_iff.mp (by simpa [e] using (dvd_sub_comm.mp hp))
  have hs : l+t=1 := by
    change (⟨-v,1⟩ : Curve f) + star (⟨-v,1⟩ : Curve f) = 1
    rw [QuadraticAlgebra.star_mk]
    apply QuadraticAlgebra.ext
    · change -v+(-v+1*1)=1
      have h0 : (2:K[X])=0 := by
        rw [← map_ofNat (C : K →+* K[X]) 2,show (2:K)=0 by decide,map_zero]
      linear_combination -v*h0
    · change (1:K[X])+(-1)=0
      ring
  have hh : embed f u ∣ l*t := by
    change embed f u ∣ l * star l
    rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star,hn]
    exact map_dvd (embed f) (dvd_sub_comm.mp hp)
  have he := Ideals.productPair hh (by rw [hs]; exact isUnit_one)
  refine ⟨Ideal.span {embed f u,t},embed f (b*u),?_,?_⟩
  · exact fun e => mul_ne_zero hb hu (congrArg QuadraticAlgebra.re e)
  · rw [hI,mul_assoc,show pairIdeal f u v * Ideal.span {embed f u,t}=Ideal.span {embed f u} from he,
      Ideal.span_singleton_mul_span_singleton,map_mul]

variable {R T : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [CommRing T] [Algebra R T] {π : R} [IsLocalization.Away π T]

theorem underNonzero {k : Type*} [CommRing k] [IsDomain k] {φ : R →+* k}
    (hφ : RingHom.ker φ = Ideal.span {π}) {I : Ideal T} (hi : I ≠ ⊥) :
    (I.under R).map φ ≠ ⊥ := by
  intro e
  have hl := (Ideal.map_eq_bot_iff_le_ker φ).mp e
  have hs := Saturation.underSat hφ I
  have hle : I.under R ≤ RingHom.ker φ * I.under R := fun x hx => hs x hx (hl hx)
  have hall : I.under R ≤ ⨅ n : ℕ, RingHom.ker φ ^ n := by
    apply le_iInf
    intro n
    induction n with
    | zero => rw [pow_zero,Ideal.one_eq_top]; exact le_top
    | succ n ih =>
      rw [pow_succ']
      exact hle.trans (Ideal.mul_mono le_rfl ih)
  rw [Ideal.iInf_pow_eq_bot_of_isDomain _ (RingHom.ker_ne_top φ)] at hall
  apply hi
  rw [← IsLocalization.map_under (.powers π) T I,eq_bot_iff.mpr hall,Ideal.map_bot]

theorem underMulGoodTwo {f : K[X]} (hd : f.natDegree = 17) {φ : R →+* Curve f}
    (surj : Function.Surjective φ) (hπ : π ≠ 0) (hφ : RingHom.ker φ = Ideal.span {π})
    (I J : Ideal T) :
    (I*J).under R = I.under R * J.under R := by
  let _ := ASDomain hd
  by_cases hi : I = ⊥
  · rw [hi,Ideal.bot_mul]
    have h0 : (⊥ : Ideal T).under R = ⊥ := by
      apply le_antisymm _ bot_le
      intro x hx
      rw [Ideal.mem_under,Submodule.mem_bot] at hx
      rw [Submodule.mem_bot]
      obtain ⟨m,hm⟩ := (IsLocalization.map_eq_zero_iff (.powers π) T x).mp hx
      obtain ⟨n,hn⟩ := m.prop
      rw [← hn] at hm
      exact (mul_eq_zero.mp hm).resolve_left (pow_ne_zero n hπ)
    rw [h0,Ideal.bot_mul]
  obtain ⟨C,d,hd0,hc⟩ := ASInverse hd _ (underNonzero hφ hi)
  exact Saturation.underMul surj hπ hφ I J hd0 hc


theorem underPowGoodTwo {f : K[X]} (hd : f.natDegree = 17) {φ : R →+* Curve f}
    (surj : Function.Surjective φ) (hπ : π ≠ 0) (hφ : RingHom.ker φ = Ideal.span {π})
    (I : Ideal T) (n : ℕ) : (I^n).under R = (I.under R)^n := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero,Ideal.one_eq_top,Ideal.one_eq_top]
    exact Ideal.comap_top
  | succ n ih => rw [pow_succ,pow_succ,underMulGoodTwo hd surj hπ hφ,ih]

end F517Half.GoodTwo
