import Conjectures.Goldbach.Anon16Fermat5p17.BReal
import Conjectures.Goldbach.Anon16Fermat5p17.BOctave
import Conjectures.Goldbach.Anon16Fermat5p17.Sel012
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Tactic

/- Based on the different and small ideal argument of Anon16Fermat5p13.BClass.
   For conductor seventeen primes of norm sixteen now occur. We exhibit
   the two conjugate quadratic periods, compute their norms in degree eight,
   and use the splitting criterion for all other primes below the bound. -/
noncomputable section
namespace F517Real
open Polynomial NumberField Module
open scoped NumberField Real nonZeroDivisors

private def period {A : Type*} [CommRing A] (t : A) :=
  t^7-15*t^6+90*t^5-274*t^4+442*t^3-357*t^2+119*t-6

private theorem period_mul : period lam * (5-period lam) = 2 := by
  unfold period
  linear_combination (-lam^6+13*lam^5-65*lam^4+154*lam^3-170*lam^2+71*lam-4)*lam_eq

set_option maxHeartbeats 2500000 in
private theorem period_conjugate : ∃ σ : K ≃ₐ[ℚ] K, σ (period L) = 5 - period L := by
  let t := L*(3-L)^2
  have hl : f.eval₂ (Algebra.ofId ℚ K) t = 0 := by
    refine (congrArg (Polynomial.eval₂ (Algebra.ofId ℚ K).toRingHom t) f_rat).trans ?_
    simp only [eval₂_add,eval₂_sub,eval₂_mul,eval₂_ofNat,eval₂_pow,eval₂_X]
    unfold t
    linear_combination (L^16 - 31*L^15 + 434*L^14 - 3628*L^13 + 20175*L^12 -
      78705*L^11 + 221355*L^10 - 454195*L^9 + 680390*L^8 - 737276*L^7 +
      566618*L^6 - 298870*L^5 + 102752*L^4 - 21204*L^3 + 2280*L^2 - 96*L + 1)*L_eq
  let σ := AdjoinRoot.liftAlgHom f (Algebra.ofId ℚ K) t hl
  have hbij : Function.Bijective σ :=
    ⟨σ.injective, LinearMap.surjective_of_injective (f:=σ.toLinearMap) σ.injective⟩
  refine ⟨AlgEquiv.ofBijective σ hbij, ?_⟩
  change σ (period L) = _
  have he : σ L=t := AdjoinRoot.liftAlgHom_root _ _ _ _
  unfold period
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,he]
  unfold t
  linear_combination (L^13 - 25*L^12 + 275*L^11 - 1751*L^10 + 7144*L^9 - 19532*L^8 +
    36366*L^7 - 45942*L^6 + 38532*L^5 - 20539*L^4 + 6441*L^3 - 1026*L^2 +
    58*L - 1)*L_eq

private theorem period_norm :
    (Algebra.norm ℤ (period lam)).natAbs = 16 ∧ (Algebra.norm ℤ (5-period lam)).natAbs = 16 := by
  obtain ⟨σ,hσ⟩ := period_conjugate
  have hn : Algebra.norm ℤ (5-period lam) = Algebra.norm ℤ (period lam) := by
    apply Int.cast_injective (α:=ℚ)
    rw [Algebra.coe_norm_int,Algebra.coe_norm_int]
    change Algebra.norm ℚ (5-period L) = Algebra.norm ℚ (period L)
    rw [←hσ, Algebra.norm_eq_of_algEquiv]
  have h := congrArg (Algebra.norm ℤ) period_mul
  rw [map_mul,hn] at h
  have hh : (Algebra.norm ℤ (2:R)).natAbs = 2^8 := by
    rw [← Ideal.absNorm_span_singleton]
    simpa only [Nat.cast_ofNat,RingOfIntegers.rank,degree] using
      Ideal.absNorm_span_natCast (S:=R) 2
  rw [← h, Int.natAbs_mul, ←pow_two] at hh
  have hx : (Algebra.norm ℤ (period lam)).natAbs = 16 :=
    Nat.pow_left_injective (by decide : (2:ℕ) ≠ 0) (hh.trans (by decide))
  exact ⟨hx,by rw [hn,hx]⟩

private theorem principal_small {I : (Ideal R)⁰} (h : (I:Ideal R).IsPrime)
    (hm : Ideal.absNorm (I:Ideal R) ≤ 48) : Submodule.IsPrincipal (I:Ideal R) := by
  let P : Ideal R := I
  let hM := h.isMaximal (nonZeroDivisors.coe_ne_zero I)
  let _ := Ideal.Quotient.field P
  have hcard := Ideal.absNorm_eq_natCard P
  let _ : Finite (R ⧸ P) :=
    Nat.finite_of_card_ne_zero (by rw [← hcard]; exact Ideal.absNorm_ne_zero_of_nonZeroDivisors I)
  let _ := Fintype.ofFinite (R ⧸ P)
  rw [Nat.card_eq_fintype_card] at hcard
  by_cases hd : lam ∈ P
  · have hp : (Ideal.span {lam}).IsPrime := Ideal.span_singleton_prime lam_prime.ne_zero |>.mpr lam_prime
    have hmax := hp.isMaximal (Ideal.span_singleton_eq_bot.not.mpr lam_prime.ne_zero)
    exact ⟨lam,(hmax.eq_of_le h.ne_top ((Ideal.span_singleton_le_iff_mem P).mpr hd)).symm⟩
  have hf : Fintype.card (R ⧸ P) = 16 := by
    apply tiny (Ideal.Quotient.mk P lam) _ ((mt Ideal.Quotient.eq_zero_iff_mem.mp) hd)
      (hcard ▸ hm)
    simpa only [map_add,map_mul,map_pow,map_sub,map_ofNat,map_one,map_zero] using
      congrArg (Ideal.Quotient.mk P) lam_eq
  have he : P.absNorm = 16 := hcard.trans hf
  have h2 : (2:R) ∈ P := by
    apply h.mem_of_pow_mem (n:=4)
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_pow,map_ofNat]
    have hc := Nat.cast_card_eq_zero (R ⧸ P)
    rw [hf] at hc
    norm_num at hc ⊢
    exact hc
  rw [← period_mul] at h2
  rcases h.mem_or_mem h2 with h1|h1
  · apply Fermat517.Field.principal_of_small_element (period lam) h1
    · rw [period_norm.1]; decide
    · exact (period_norm.1.trans he.symm).le
  · apply Fermat517.Field.principal_of_small_element (5-period lam) h1
    · rw [period_norm.2]; decide
    · exact (period_norm.2.trans he.symm).le

private theorem f_deriv :
    aeval lam (derivative fZ) =
    8*lam^7-119*lam^6+714*lam^5-2210*lam^4+3740*lam^3-3366*lam^2+1428*lam-204 := by
  norm_num [fZ,derivative_pow,derivative_mul,derivative_ofNat,map_ofNat]
  ring

theorem different : lam^7 ∈ differentIdeal ℤ R := by
  have had : Algebra.adjoin ℚ ({algebraMap R K lam} : Set K) = ⊤ :=
    AdjoinRoot.adjoinRoot_eq_top (f := f)
  have h := aeval_derivative_mem_differentIdeal ℤ ℚ K lam had
  have h₁ : aeval lam (derivative fZ) ∈ differentIdeal ℤ R := by
    have he : aeval lam fZ = 0 := by
      simp only [fZ,map_add,map_sub,map_mul,map_pow,map_ofNat,aeval_X]
      exact lam_eq
    obtain ⟨q,hq⟩ := minpoly.isIntegrallyClosed_dvd lam.isIntegral he
    rw [hq, derivative_mul, map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero]
    exact Ideal.mul_mem_right _ _ h
  rw [f_deriv] at h₁
  have h₂ : lam^7 =
      (286*lam^7-3874*lam^6+20696*lam^5-55390*lam^4+77904*lam^3-55044*lam^2+16731*lam-1430) *
      (8*lam^7-119*lam^6+714*lam^5-2210*lam^4+3740*lam^3-3366*lam^2+1428*lam-204) := by
    linear_combination (-2288*lam^6+26130*lam^5-114296*lam^4+240242*lam^3-248688*lam^2+
      114972*lam-17160)*lam_eq
  rw [h₂]
  exact Ideal.mul_mem_left _ _ h₁

theorem discr_bound : (NumberField.discr K).natAbs ≤ 17^7 := by
  have h := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr different)
  rw [← Ideal.span_singleton_pow,map_pow,lam_norm] at h
  rw [NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow ℚ ℤ K R,
    NumberField.discr_rat, Int.natAbs_one, one_pow, mul_one]
  exact Nat.le_of_dvd (by decide) h

theorem pid : IsPrincipalIdealRing R := by
  have hd := discr_bound
  apply NumberField.RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le_of_isPrime
  intro I hI hm
  have hd' : |(NumberField.discr K:ℝ)| ≤ 17^7 := by
    have hc : |NumberField.discr K| ≤ 17^7 := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hd
    exact_mod_cast hc
  have hs : √|(NumberField.discr K:ℝ)| ≤ 20257 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,hd'.trans (by norm_num)⟩
  rw [degree,IsTotallyReal.nrComplexPlaces_eq_zero] at hm
  norm_num [Nat.factorial] at hm
  apply principal_small hI
  have hx : (Ideal.absNorm (I:Ideal R):ℝ) < 49 := by linarith
  have hx' : Ideal.absNorm (I:Ideal R) < 49 := by exact_mod_cast hx
  exact Nat.le_of_lt_succ hx'

end F517Real
