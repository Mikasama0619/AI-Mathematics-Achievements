import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.Tactic

/-
The elementary field and norm proof pattern adapts Anon16Fermat5p17 BField and BClass
from Goldbach Proofs revision 6b72fc203463f2dc8101e36f771914fc1f8d9803.
All polynomial and norm coefficients here are recomputed for conductor seven.
-/

section
noncomputable section
namespace CubeSeven.Real
open Polynomial NumberField Module
open scoped NumberField

def fZ : ℤ[X] := X^3-7*X^2+14*X-7
def f : ℚ[X] := fZ.map (Int.castRingHom ℚ)
theorem fZ_mon : fZ.Monic := by unfold fZ; monicity!
theorem fZ_deg : fZ.natDegree = 3 := by unfold fZ; compute_degree!
theorem f_mon : f.Monic := fZ_mon.map _
theorem f_deg : f.natDegree = 3 := (fZ_mon.natDegree_map _).trans fZ_deg
theorem f_rat : f = X^3-7*X^2+14*X-7 := by
  unfold f fZ
  simp

theorem p7 : Prime (7:ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 7)

theorem f_irred : Irreducible f := by
  unfold f
  rw [← IsPrimitive.Int.irreducible_iff_irreducible_map_cast fZ_mon.isPrimitive]
  apply irreducible_of_eisenstein_criterion (Ideal.isPrime_span_singleton_of_prime p7)
  · rw [fZ_mon.leadingCoeff,Ideal.mem_span_singleton]
    decide
  · intro n hn
    have hl := coe_lt_degree.mp hn
    rw [fZ_deg] at hl
    rw [Ideal.mem_span_singleton]
    interval_cases n <;> norm_num [fZ, coeff_add,coeff_sub,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_X]
  · rw [← natDegree_pos_iff_degree_pos,fZ_deg]
    decide
  · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    norm_num [fZ]
  · exact fZ_mon.isPrimitive

instance hir : Fact (Irreducible f) := ⟨f_irred⟩
abbrev K := AdjoinRoot f
abbrev R := 𝓞 K
def L : K := AdjoinRoot.root f
theorem degree : finrank ℚ K = 3 :=
  (AdjoinRoot.powerBasis f_mon.ne_zero).finrank.trans
    ((AdjoinRoot.powerBasis_dim f_mon.ne_zero).trans f_deg)

theorem L_eq : L^3-7*L^2+14*L-7=0 := by
  have h := (congrArg (AdjoinRoot.mk f) f_rat.symm).trans AdjoinRoot.mk_self
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,AdjoinRoot.mk_X] at h
  exact h

theorem L_int : IsIntegral ℤ L := by
  refine ⟨fZ, fZ_mon, ?_⟩
  simpa only [fZ,eval₂_add,eval₂_sub,eval₂_mul,eval₂_ofNat,eval₂_pow,eval₂_X] using L_eq

def lam : R := ⟨L,L_int⟩
theorem lam_eq : lam^3-7*lam^2+14*lam-7=0 := by
  apply Subtype.ext
  exact L_eq

end CubeSeven.Real
end
end

section
noncomputable section
namespace CubeSeven.Real
open NumberField Module
open scoped NumberField

theorem lam_ramified : Associated (lam^3) (7:R) := by
  let u := (lam-1)^2
  have e : lam^3=7*u := by unfold u; linear_combination lam_eq
  have hu : IsCoprime lam u := by
    refine ⟨2-lam,1,?_⟩
    unfold u
    ring
  have hud : u ∣ lam^3 := ⟨7,by rw [e,mul_comm]⟩
  have h : IsUnit u := hu.pow_left.isUnit_of_dvd' hud (dvd_refl u)
  exact (show Associated (7:R) (lam^3) from ⟨h.unit,e.symm⟩).symm

theorem lam_norm : Ideal.absNorm (Ideal.span {lam}) = 7 := by
  apply Nat.pow_left_injective (by decide : (3:ℕ) ≠ 0)
  dsimp only
  rw [← map_pow, Ideal.span_singleton_pow,
    Ideal.span_singleton_eq_span_singleton.mpr lam_ramified]
  simpa only [Nat.cast_ofNat,RingOfIntegers.rank,degree] using
    Ideal.absNorm_span_natCast (S:=R) 7

theorem lam_prime : Prime lam := by
  apply Ideal.prime_of_irreducible_absNorm_span
  rw [lam_norm]
  exact (Nat.prime_iff.mp (by decide : Nat.Prime 7)).irreducible

theorem lam_dvd_iff (n : ℤ) : lam ∣ (n:R) ↔ (7:ℤ) ∣ n := by
  have h := lam_norm
  rw [Ideal.absNorm_span_singleton] at h
  have hp : Prime (Algebra.norm ℤ lam) := Int.prime_iff_natAbs_prime.mpr (h ▸ by decide)
  rw [← Ideal.norm_dvd_iff hp, ← Int.natAbs_dvd, h]
  norm_num

theorem lam_residue (x:R) : ∃ n:ℤ, lam ∣ x-n := by
  let I := Ideal.span {lam}
  have h : Nat.card (R ⧸ I) = 7 := (Ideal.absNorm_eq_natCard I).symm.trans lam_norm
  let : Finite (R ⧸ I) := Nat.finite_of_card_ne_zero (by rw [h]; decide)
  let := Fintype.ofFinite (R ⧸ I)
  let e := ZMod.ringEquivOfPrime (R ⧸ I) (by decide : Nat.Prime 7)
    (by rw [← Nat.card_eq_fintype_card,h])
  obtain ⟨y,hy⟩ := e.surjective (Ideal.Quotient.mk I x)
  obtain ⟨m,rfl⟩ := ZMod.natCast_zmod_surjective y
  refine ⟨m,Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp ?_)⟩
  rw [map_natCast] at hy
  rw [map_sub, Int.cast_natCast, map_natCast, ←hy,sub_self]

end CubeSeven.Real
end
end

section
noncomputable section
namespace CubeSeven.Real
open NumberField
open scoped ComplexConjugate

private theorem real_root (t : ℂ)
    (ht : t^3-7*t^2+14*t-7=0) : conj t = t := by
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq ((2-t)^2-4) (by decide : 0 < 2)
  let u := (2-t+v)/2
  have hu : u^2+(t-2)*u+1=0 := by
    unfold u
    linear_combination hv/4
  have h0 : u ≠ 0 := by intro he; rw [he] at hu; norm_num at hu
  have htu : t=2-u-u⁻¹ := by
    field_simp
    linear_combination hu
  have hpow : u^7=1 := by
    have he : u^7-1=(1-u)*u^3*
        (t^3-7*t^2+14*t-7) := by
      rw [htu]
      field_simp
      ring
    rw [ht,mul_zero] at he
    exact sub_eq_zero.mp he
  have hn := Complex.norm_eq_one_of_pow_eq_one hpow (by decide)
  have hc : conj u=u⁻¹ := by
    apply mul_left_cancel₀ h0
    rw [Complex.mul_conj',hn,mul_inv_cancel₀ h0]
    norm_num
  rw [htu,map_sub,map_sub,map_ofNat,map_inv₀,hc,inv_inv]
  ring

theorem real_embed (φ : K →+* ℂ) : ComplexEmbedding.IsReal φ := by
  apply ComplexEmbedding.isReal_iff.mpr
  suffices (ComplexEmbedding.conjugate φ).toRatAlgHom = φ.toRatAlgHom from
    congrArg AlgHom.toRingHom this
  apply AdjoinRoot.algHom_ext
  apply real_root (φ L)
  simpa only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero] using congrArg φ L_eq

instance realK : IsTotallyReal K where
  isReal _ := InfinitePlace.isReal_iff.mpr (real_embed _)

end CubeSeven.Real
end
end

section
noncomputable section
namespace CubeSeven.Real
open Polynomial NumberField Module
open scoped NumberField nonZeroDivisors

private theorem f_deriv :
    aeval lam (derivative fZ) = 3*lam^2-14*lam+14 := by
  norm_num [fZ,derivative_pow,derivative_mul,derivative_ofNat,map_ofNat]
  ring

theorem different : lam^2 ∈ differentIdeal ℤ R := by
  have had : Algebra.adjoin ℚ ({algebraMap R K lam} : Set K) = ⊤ :=
    AdjoinRoot.adjoinRoot_eq_top (f := f)
  have h := aeval_derivative_mem_differentIdeal ℤ ℚ K lam had
  have h₁ : aeval lam (derivative fZ) ∈ differentIdeal ℤ R := by
    have he : aeval lam fZ = 0 := by
      simp only [fZ,map_add,map_mul,map_pow,map_sub,map_ofNat,aeval_X]
      exact lam_eq
    obtain ⟨q,hq⟩ := minpoly.isIntegrallyClosed_dvd lam.isIntegral he
    rw [hq, derivative_mul, map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero]
    exact Ideal.mul_mem_right _ _ h
  rw [f_deriv] at h₁
  have h₂ : lam^2 = (2*lam^2-8*lam+5)*(3*lam^2-14*lam+14) := by
    linear_combination (10-6*lam)*lam_eq
  rw [h₂]
  exact Ideal.mul_mem_left _ _ h₁

theorem discr_bound : (NumberField.discr K).natAbs ≤ 49 := by
  have h := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr different)
  rw [← Ideal.span_singleton_pow,map_pow,lam_norm] at h
  rw [NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow ℚ ℤ K R,
    NumberField.discr_rat, Int.natAbs_one, one_pow, mul_one]
  exact Nat.le_of_dvd (by decide) h

theorem pid : IsPrincipalIdealRing R := by
  apply NumberField.RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le
  intro I hm
  have hd' : |(NumberField.discr K:ℝ)| ≤ 49 := by
    have hc : |NumberField.discr K| ≤ 49 := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast discr_bound
    exact_mod_cast hc
  have hs : Real.sqrt |(NumberField.discr K:ℝ)| ≤ 7 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,hd'.trans (by norm_num)⟩
  have ht : (Ideal.absNorm (I:Ideal R):ℝ) < 2 := by
    rw [degree,IsTotallyReal.nrComplexPlaces_eq_zero] at hm
    norm_num [Nat.factorial] at hm
    linarith
  have hn : Ideal.absNorm (I:Ideal R) < 2 := by exact_mod_cast ht
  have hp := Ideal.absNorm_ne_zero_of_nonZeroDivisors I
  have htop := Ideal.absNorm_eq_one_iff.mp (by omega : Ideal.absNorm (I:Ideal R) = 1)
  refine ⟨1, ?_⟩
  change (I : Ideal R) = Ideal.span ({1} : Set R)
  rw [htop, Ideal.span_singleton_one]

end CubeSeven.Real
end
end

section
noncomputable section
namespace CubeSeven.Real
open NumberField InfinitePlace
open scoped NumberField

def ht (x : R) := (Algebra.norm ℤ x).natAbs

theorem ht_mul (x y : R) : ht (x*y)=ht x*ht y := by
  unfold ht
  rw [map_mul,Int.natAbs_mul]

theorem ht_pow (x : R) (n : ℕ) : ht (x^n)=ht x^n := by
  unfold ht
  rw [map_pow,Int.natAbs_pow]

theorem ht_assoc {x y : R} (h : Associated x y) : ht x=ht y := by
  unfold ht
  rw [← Ideal.absNorm_span_singleton, ← Ideal.absNorm_span_singleton,
    Ideal.span_singleton_eq_span_singleton.mpr h]

theorem ht_dvd {x y : R} (h : x ∣ y) : ht x ∣ ht y :=
  Int.natAbs_dvd_natAbs.mpr (map_dvd (Algebra.norm ℤ (S:=R)) h)

theorem ht_lam : ht lam=7 := by
  unfold ht
  rw [← Ideal.absNorm_span_singleton]
  exact lam_norm

set_option maxHeartbeats 1500000 in
private theorem root_bound (x y : ℝ) (hxy : y ≤ x) :
    |x-y|^7 ≤ 2^6 * |x^7-y^7| := by
  have hx : 0 ≤ x-y := sub_nonneg.mpr hxy
  rw [abs_of_nonneg hx]
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
  have he : 2^6*(x^7-y^7) - (x-y)^7 =
    21*(x-y)^5*(x+y)^2 + 35*(x-y)^3*(x+y)^4 + 7*(x-y)*(x+y)^6 := by ring
  rw [←sub_nonneg,he]
  positivity

private theorem all_bound (x y : ℝ) :
    |x-y|^7 ≤ 2^6 * |x^7-y^7| := by
  rcases le_total y x with h|h
  · exact root_bound _ _ h
  · rw [abs_sub_comm,abs_sub_comm (x^7)]
    exact root_bound _ _ h

theorem ht_prod (x : R) : (∏ w : InfinitePlace K, w (x:K)) = (ht x:ℝ) := by
  have he := InfinitePlace.prod_eq_abs_norm (x:K)
  simp only [IsTotallyReal.mult_eq,pow_one,← Algebra.coe_norm_int] at he
  rw [he]
  unfold ht
  norm_cast
  rw [← Int.natCast_natAbs,Int.cast_natCast]

theorem ht_bound (x y : R) : ht (x-y)^7 ≤ 2^18 * ht (x^7-y^7) := by
  have hc : Fintype.card (InfinitePlace K) = 3 := by
    rw [card_eq_nrRealPlaces_add_nrComplexPlaces,IsTotallyReal.nrComplexPlaces_eq_zero,add_zero,
      ← IsTotallyReal.finrank,degree]
  have hb (w : InfinitePlace K) :
      w ((↑(x-y):K)) ^ 7 ≤ (2:ℝ)^6 * w ((↑(x^7-y^7):K)) := by
    have hr := IsTotallyReal.isReal w
    rw [←norm_embedding_of_isReal hr, ←norm_embedding_of_isReal hr]
    change |embedding_of_isReal hr ((x:K)-(y:K))|^7 ≤
      2^6 * |embedding_of_isReal hr ((x:K)^7-(y:K)^7)|
    rw [map_sub,map_sub,map_pow,map_pow]
    exact all_bound _ _
  have h :
      (∏ w : InfinitePlace K, w ((↑(x-y):K)) ^ 7) ≤
      ∏ w : InfinitePlace K, ((2:ℝ)^6*w ((↑(x^7-y^7):K))) :=
    Finset.prod_le_prod₀ (fun i _ => pow_nonneg (apply_nonneg _ _) _) (fun i _ => hb i)
  rw [Finset.prod_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hc,
      ← pow_mul, ht_prod, ht_prod] at h
  exact_mod_cast h


theorem ht_bound_sum (x y : R) : ht (x+y)^7 ≤ 2^18 * ht (x^7+y^7) := by
  simpa only [show (-y)^7= -(y^7) by ring,sub_neg_eq_add] using ht_bound x (-y)

theorem ht_descend {d e x y : R} (hn : d ≠ 0) (hl : lam^4 ∣ d) (he : lam*e=d^2)
    (ha : Associated e (x^7+y^7)) : ht (x+y) < ht d := by
  have hp : 0 < ht d := Int.natAbs_pos.mpr (mt Algebra.norm_eq_zero_iff.mp hn)
  have hq : 7^4 ≤ ht d := by
    have htq := ht_dvd hl
    rw [ht_pow,ht_lam] at htq
    exact Nat.le_of_dvd hp htq
  have h2 : ht (x^7+y^7) ≤ ht d^2 := by
    have h := congrArg ht he
    rw [ht_mul,ht_lam,ht_pow, ht_assoc ha] at h
    omega
  by_contra! h
  have h3 := (Nat.pow_le_pow_left h 7).trans ((ht_bound_sum x y).trans (Nat.mul_le_mul_left _ h2))
  have h4 : 2^18 < ht d^5 :=
    lt_of_lt_of_le (by decide : 2^18 < ((7:ℕ)^4)^5) (Nat.pow_le_pow_left hq _)
  rw [show ht d^7=ht d^5*ht d^2 by ring] at h3
  exact h4.not_ge (Nat.le_of_mul_le_mul_right h3 (by positivity))

end CubeSeven.Real
end
end

