import Mathlib.Tactic.NormNum.Prime
import Conjectures.Goldbach.FctCube7.C5Bound
import Conjectures.Goldbach.FctCube7.C5Row

/- Source: small ideal test for the octic of Poonen, Schaefer and Stoll,
section 11. Given u,v with uv=p and p dividing v times the small-degree
polynomial in the generator, u divides both this polynomial and p. The
norm bound follows by a linear or a quadratic resultant, independently
of how the candidate generator was found. -/

namespace FctCubeSeven.C5.Octic
open NumberField Polynomial Module

namespace Row

def centered (p n : ℕ) : Row :=
  let w := digits p n
  let k : ℤ := p / 2
  ⟨w.a-k,w.b-k,w.c-k,w.d-k,w.e-k,w.f-k,w.g-k,w.h-k⟩

def transform (w : Row) : Row :=
  ⟨w.a-194*w.c-176*w.d-340*w.e-224*w.f-34*w.g+30*w.h,
   w.b-269*w.c-247*w.d-470*w.e-310*w.f-43*w.g+41*w.h,
   -86*w.c-80*w.d-150*w.e-100*w.f-14*w.g+15*w.h,
   369*w.c+339*w.d+644*w.e+427*w.f+61*w.g-58*w.h,
   406*w.c+373*w.d+709*w.e+470*w.f+67*w.g-64*w.h,
   -304*w.c-279*w.d-531*w.e-352*w.f-50*w.g+48*w.h,
   -146*w.c-134*w.d-255*w.e-169*w.f-24*w.g+23*w.h,
   -1933*w.c-1775*w.d-3376*w.e-2238*w.f-318*w.g+305*w.h⟩

def scaled (w : Row) : Row :=
  ⟨19949*w.a-2077*w.h, 19949*w.b-2737*w.h, 19949*w.c-858*w.h, 19949*w.d+3784*w.h,
   19949*w.e+4191*w.h, 19949*w.f-3138*w.h, 19949*w.g-1506*w.h, w.h⟩

noncomputable def actual {K : Type} [Field K] [NumberField K] (θ : 𝓞 K) (hθ : Rel θ) (w : Row) : 𝓞 K :=
  (w.a:𝓞 K) + (w.b:𝓞 K)*θ + (w.c:𝓞 K)*θ^2 + (w.d:𝓞 K)*θ^3 +
    (w.e:𝓞 K)*θ^4 + (w.f:𝓞 K)*θ^5 + (w.g:𝓞 K)*θ^6 + (w.h:𝓞 K)*basisSeven θ hθ

variable {K : Type} [Field K] [NumberField K]

theorem scale_eq (θ : 𝓞 K) (hθ : Rel θ) (w : Row) :
    value θ (scaled w) = 19949 * actual θ hθ w := by
  simp only [value,scaled,actual,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
  have h := basisSeven_eq θ hθ
  unfold lift7 at h
  linear_combination -(w.h:𝓞 K)*h

def testRow (j : ℤ) : Row :=
  if j = -5000000 then ⟨1,1,1,0,0,0,0,0⟩
  else if j = -4000000 then ⟨13,5,1,0,0,0,0,0⟩
  else if j = -3000000 then ⟨17,15,1,0,0,0,0,0⟩
  else if j = -2000000 then ⟨17,21,1,0,0,0,0,0⟩
  else if j = -1000000 then ⟨22,7,1,0,0,0,0,0⟩
  else ⟨j,1,0,0,0,0,0,0⟩

def testNorm (j : ℤ) : ℤ :=
  if j = -5000000 then 33348
  else if j = -4000000 then 601233892
  else if j = -3000000 then -11046719772
  else if j = -2000000 then -1200652321596
  else if j = -1000000 then 33528058617
  else j^8 - 2*j^7 - 21*j^4 + 84*j^2 + 30*j - 123

set_option maxHeartbeats 1200000 in
private theorem quadratic (θ : 𝓞 K) (hθ : Rel θ) (P : PowerBasis ℚ K) (hp : P.gen = (θ:K))
    (b c u v N : ℚ) (q : ℚ[X]) (hq : q.natDegree ≤ 6) (hu : u ≠ 0)
    (he : poly ℚ = C u * X + C v + (X^2+C b*X+C c)*q) (hN : v^2 - b*u*v + c*u^2 = N) :
    Algebra.norm ℚ ((θ:K)^2 + algebraMap ℚ K b * (θ:K) + algebraMap ℚ K c) = N := by
  let g := X^2+C b*X+C c
  have hg : g.natDegree = 2 := by unfold g; compute_degree!
  have hc : g.coeff 2 = 1 := by unfold g; compute_degree!
  have ha : aeval P.gen g = (θ:K)^2 + algebraMap ℚ K b * (θ:K) + algebraMap ℚ K c := by
    simp only [g,hp,map_add,map_mul,map_pow,aeval_C,aeval_X]
  have hv : C u * X + C v = C u * (X - C (-v/u)) := by
    rw [mul_sub,← map_mul,mul_div_cancel₀ _ hu,map_neg,sub_neg_eq_add]
  rw [← ha,FctCubeSeven.Octic.norm_resultant,minimal θ hθ P hp,degree,hg,he,hv,
    resultant_add_mul_left _ g _ _ _ (by omega) hg.le,resultant_C_mul_left,
    resultant_add_left_deg _ _ 1 2 7 (natDegree_X_sub_C_le _),hc,
    resultant_X_sub_C_left _ _ _ hg.le,← hN]
  simp only [g,eval_pow,eval_mul,eval_add,eval_C,eval_X]
  field_simp
  ring

set_option maxHeartbeats 2500000 in
theorem test_norm (θ : 𝓞 K) (hθ : Rel θ) (P : PowerBasis ℚ K)
    (hp : P.gen = (θ:K)) (hd : P.dim = 8) (j : ℤ) :
    Algebra.norm ℤ (value θ (testRow j)) = testNorm j := by
  apply Int.cast_injective (α := ℚ)
  rw [Algebra.coe_norm_int]
  change Algebra.norm ℚ (algebraMap (𝓞 K) K _) = _
  rw [value_map]
  unfold testRow testNorm
  split
  · have h := quadratic θ hθ P hp 1 1 (-134) (-208) (33348)
      (X^6+X^5-2*X^4+X^3-20*X^2+19*X+85) (by compute_degree!) (by norm_num)
      (by simp only [poly, map_neg, map_one, map_ofNat]; ring) (by norm_num)
    norm_num [value,show algebraMap (𝓞 K) K θ = (θ:K) by rfl] at h ⊢
    rw [← h]
    apply congrArg (Algebra.norm ℚ)
    ring
  split
  · have h := quadratic θ hθ P hp 5 13 (-5934) (4232) (601233892)
      (X^6-3*X^5+2*X^4+29*X^3-192*X^2+583*X-335) (by compute_degree!) (by norm_num)
      (by simp only [poly, map_neg, map_ofNat]; ring) (by norm_num)
    norm_num [value,show algebraMap (𝓞 K) K θ = (θ:K) by rfl] at h ⊢
    rw [← h]
    apply congrArg (Algebra.norm ℚ)
    ring
  split
  · have h := quadratic θ hθ P hp 15 17 (-87857746) (-108505904) (-11046719772)
      (X^6-13*X^5+178*X^4-2449*X^3+33688*X^2-463687*X+6382693) (by compute_degree!) (by norm_num)
      (by simp only [poly, map_neg, map_ofNat]; ring) (by norm_num)
    norm_num [value,show algebraMap (𝓞 K) K θ = (θ:K) by rfl] at h ⊢
    rw [← h]
    apply congrArg (Algebra.norm ℚ)
    ring
  split
  · have h := quadratic θ hθ P hp 21 17 (-1270694110) (-1071698432) (-1200652321596)
      (X^6-19*X^5+382*X^4-7699*X^3+155164*X^2-3127561*X+63041077) (by compute_degree!) (by norm_num)
      (by simp only [poly, map_neg, map_ofNat]; ring) (by norm_num)
    norm_num [value,show algebraMap (𝓞 K) K θ = (θ:K) by rfl] at h ⊢
    rw [← h]
    apply congrArg (Algebra.norm ℚ)
    ring
  split
  · have h := quadratic θ hθ P hp 7 22 (3496) (195017) (33528058617)
      (X^6-5*X^5+13*X^4+19*X^3-440*X^2+2662*X-8870) (by compute_degree!) (by norm_num)
      (by simp only [poly, map_ofNat]; ring) (by norm_num)
    norm_num [value,show algebraMap (𝓞 K) K θ = (θ:K) by rfl] at h ⊢
    rw [← h]
    apply congrArg (Algebra.norm ℚ)
    ring
  have h := shifted_norm θ hθ P hp hd (-(j:ℚ))
  norm_num [value,show algebraMap (𝓞 K) K θ = (θ:K) by rfl] at h ⊢
  rw [add_comm (j:K), h]
  ring

def price (j : ℤ) : ℕ := if j ≤ -1000000 then 2 else 1

def valid (p : ℕ) (j : ℤ) (u v : Row) : Bool :=
  exactEq (prod (scaled u) (scaled v)) (scalar (19949^2*p)) &&
  exactEq (rem (prod (scaled v) (testRow j)) p) (scalar 0) &&
  decide (¬ (p:ℤ)^(price j + 1) ∣ testNorm j)

theorem index_coprime (p : ℕ) (hp : p.Prime) (hb : p < 7779) : Nat.Coprime p 19949 := by
  rw [Nat.coprime_comm]
  apply (show Nat.Prime 19949 by norm_num).coprime_iff_not_dvd.mpr
  intro h
  have := Nat.le_of_dvd hp.pos h
  omega

private theorem norm_principal (θ : 𝓞 K) (hθ : Rel θ) (P : PowerBasis ℚ K)
    (hp : P.gen = (θ:K)) (hd : P.dim = 8)
    (J : Ideal (𝓞 K)) (u : 𝓞 K) (p n : ℕ) (hpr : p.Prime)
    (j : ℤ) (hprice : price j ≤ n) (hJ : J.absNorm = p^n)
    (hu : u ∈ J) (hup : u ∣ (p:𝓞 K)) (huγ : u ∣ value θ (testRow j))
    (hcap : ¬ (p:ℤ)^(price j + 1) ∣ testNorm j) : Submodule.IsPrincipal J := by
  let I := Ideal.span {u}
  have hN : I.absNorm ∣ p ^ 8 := by
    have h := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem I).mpr
      (Ideal.mem_span_singleton.mpr hup))
    rwa [Ideal.absNorm_span_natCast,RingOfIntegers.rank,P.finrank,hd] at h
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow hpr).mp hN
  have hkn : k ≤ n := by
    by_contra! h
    have hv : (I.absNorm:ℤ) ∣ Algebra.norm ℤ (value θ (testRow j)) :=
      Ideal.absNorm_dvd_norm_of_mem (Ideal.mem_span_singleton.mpr huγ)
    rw [hk, Nat.cast_pow, test_norm θ hθ P hp hd] at hv
    exact hcap (dvd_trans (pow_dvd_pow _ (by omega)) hv)
  have hde : J ∣ I := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem J).mpr hu)
  obtain ⟨D,hD⟩ := hde
  rw [hD,map_mul,hJ] at hk
  have h1 : D.absNorm = 1 := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hpr.pos n)
    rw [hk,mul_one]
    exact le_antisymm (Nat.pow_le_pow_right hpr.pos hkn)
      (Nat.le_of_dvd (pow_pos hpr.pos k) ⟨_,hk.symm⟩)
  rw [(Ideal.absNorm_eq_one_iff.mp h1).trans Ideal.one_eq_top.symm,mul_one] at hD
  exact ⟨u,hD.symm⟩

set_option maxHeartbeats 1400000 in
theorem principal (θ : 𝓞 K) (hθ : Rel θ) (P : PowerBasis ℚ K)
    (hp : P.gen = (θ:K)) (hd : P.dim = 8)
    (J : Ideal (𝓞 K)) (p n : ℕ) (hpr : p.Prime) (hb : p < 7779)
    (j : ℤ) (u v : Row) (hprice : price j ≤ n) (hJ : J.absNorm = p^n)
    (hv : valid p j u v = true) (hpJ : (p:𝓞 K) ∈ J)
    (hu : value θ (scaled u) ∈ J) : Submodule.IsPrincipal J := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨hprod,hdiv⟩,hcap⟩ := hv
  have hcop : IsCoprime (p:𝓞 K) 19949 := by
    simpa using
      (index_coprime p hpr hb).isCoprime.map (Int.castRingHom (𝓞 K))
  have hmul : actual θ hθ u * actual θ hθ v = p := by
    have he := congrArg (value θ) (matched hprod)
    rw [value_prod hθ,scale_eq θ hθ,scale_eq θ hθ,value_scalar,Int.cast_mul,
      Int.cast_natCast, Int.cast_pow,Int.cast_ofNat] at he
    apply mul_left_cancel₀ (by norm_num : (19949:𝓞 K)^2 ≠ 0)
    linear_combination he
  have hdiv' : (p:𝓞 K) ∣ actual θ hθ v * value θ (testRow j) := by
    apply hcop.dvd_of_dvd_mul_left
    have he := value_quot θ p (prod (scaled v) (testRow j))
    rw [matched hdiv,value_scalar,Int.cast_zero,zero_add,value_prod hθ,scale_eq θ hθ,
      mul_assoc] at he
    exact ⟨_,he⟩
  apply norm_principal θ hθ P hp hd J (actual θ hθ u) p n hpr j hprice hJ _
    ⟨_,hmul.symm⟩ _ hcap
  · rw [scale_eq θ hθ] at hu
    obtain ⟨a,b,he⟩ := hcop
    have hm := J.add_mem (J.mul_mem_left (a*actual θ hθ u) hpJ) (J.mul_mem_left b hu)
    rw [show a*actual θ hθ u*p+b*(19949*actual θ hθ u) =
        actual θ hθ u by linear_combination actual θ hθ u * he] at hm
    exact hm
  · have hn : actual θ hθ v ≠ 0 := (mul_ne_zero_iff.mp
      (hmul.trans_ne (Nat.cast_ne_zero.mpr hpr.ne_zero))).2
    obtain ⟨x,hx⟩ := hdiv'
    refine ⟨x, mul_left_cancel₀ hn ?_⟩
    rw [hx,← hmul]
    ring

end Row
end FctCubeSeven.C5.Octic
