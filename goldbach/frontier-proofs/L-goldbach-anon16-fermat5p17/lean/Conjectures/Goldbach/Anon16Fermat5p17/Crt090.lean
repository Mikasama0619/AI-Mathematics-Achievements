import Conjectures.Goldbach.Anon16Fermat5p17.Crt084
import Mathlib.FieldTheory.Finite.Basic

/- Arithmetic for x^5 + y^5 = z^17. See Stoll, Chabauty without the Mordell-Weil group, section 8.
   Adapted from the approved Anon16Fermat5p11 and Anon16Fermat5p13 series.
   The new degree-seventeen identities are checked below in the kernel. -/

section
namespace Fermat517.UnitCert
open NumberField Fermat517.NormCert Fermat517.C17

theorem not_small {F : Type*} [Field F] [Fintype F] (x : F) (hx : x^17=2)
    (hne : x ≠ 2) (hf : (5:F)=0) : 17 ∣ Fintype.card F - 1 := by
  have h3 : (2:F) ≠ 0 := by
    intro h
    have : (1:F) = 0 := by linear_combination 3*h-hf
    exact one_ne_zero this
  have ht : (2:F)^17=2 := by linear_combination 26214*hf
  have ho : orderOf (x/2)=17 := by
    let _ : Fact (Nat.Prime 17) := ⟨by decide⟩
    apply orderOf_eq_prime
    · rw [div_pow,hx,ht,div_self h3]
    · exact fun he => hne ((div_eq_one_iff_eq h3).mp he)
  have hx' : x ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide : 17 ≠ 0)] at hx
    exact pow_ne_zero 17 h3 (ht.trans hx.symm)
  rw [←ho,orderOf_dvd_iff_pow_eq_one]
  exact FiniteField.pow_card_sub_one_eq_one _ (div_ne_zero hx' h3)

theorem five_power_small (d : ℕ) (hp : 0 < d) (hd : d ≤ 16)
    (h : 17 ∣ 5^d-1) : d = 16 := by
  have : ∀ i : Fin 17, 0 < i.val → 17 ∣ 5^i.val-1 → i.val=16 := by decide
  exact this ⟨d,by omega⟩ hp h

variable {K : Type*} [Field K] [NumberField K] {b : 𝓞 K}

theorem degree_sixteen_prime (he : b^17=2) (z : 𝓞 K)
    (hn : (Algebra.norm ℤ z).natAbs=5^16)
    (hw : ∃ u v w : 𝓞 K, 1=u*z+v*(b-2)+w*5) : Prime z := by
  classical
  let I := Ideal.span {z}
  have hi : I.absNorm=5^16 := (Ideal.absNorm_span_singleton z).trans hn
  obtain ⟨P,hP,hu,hPi⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm'
    (by decide : Nat.Prime 5) I (by rw [hi];decide)
  have hp5 : (5:𝓞 K) ∈ P := by
    have hm : (5:ℤ) ∈ P.under ℤ := by
      rw [hu]
      exact Ideal.subset_span (by simp)
    rw [Ideal.mem_under,map_ofNat] at hm
    exact hm
  have hnP : P ≠ ⊥ := fun h => (by norm_num : (5:𝓞 K) ≠ 0)
    (Ideal.mem_bot.mp (h ▸ hp5))
  have hzP : z ∈ P := (Ideal.span_singleton_le_iff_mem P).mp (Ideal.dvd_iff_le.mp hPi)
  let _ : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
  let _ : Finite (𝓞 K ⧸ P) := Ring.HasFiniteQuotients.finiteQuotient hnP
  let _ : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite _
  have h5 : (5 : 𝓞 K ⧸ P)=0 := by
    rw [←map_ofNat (Ideal.Quotient.mk P) 5]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hp5
  let _ : CharP (𝓞 K ⧸ P) 5 :=
    (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 5)).mpr (by simpa using h5)
  have hx : (Ideal.Quotient.mk P b)^17 = 2 := by rw [← map_pow,he,map_ofNat]
  have hne : Ideal.Quotient.mk P b ≠ 2 := by
    intro h
    have hh : b-2 ∈ P := Ideal.Quotient.eq_zero_iff_mem.mp
      (by rw [map_sub,h,map_ofNat,sub_self])
    obtain ⟨u,v,w,hw⟩ := hw
    apply hP.ne_top
    rw [Ideal.eq_top_iff_one,hw]
    exact P.add_mem (P.add_mem (P.mul_mem_left u hzP) (P.mul_mem_left v hh)) (P.mul_mem_left w hp5)
  have h17 := not_small (Ideal.Quotient.mk P b) hx hne h5
  have hq : P.absNorm = Fintype.card (𝓞 K ⧸ P) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  obtain ⟨d,_,hd⟩ := FiniteField.card (𝓞 K ⧸ P) 5
  have hdvd := map_dvd Ideal.absNorm hPi
  rw [hq,hd,hi] at hdvd
  rw [hd] at h17
  have hd5 := five_power_small d d.pos ((Nat.pow_dvd_pow_iff_le_right (by decide : 1<5)).mp hdvd) h17
  rw [hd,hd5] at hq
  have heq : I = P := by
    obtain ⟨J,hJ⟩ := hPi
    rw [hJ,map_mul,hq] at hi
    have ht : J.absNorm = 1 := by omega
    rw [hJ,Ideal.absNorm_eq_one_iff.mp ht,Ideal.mul_top]
  have hz : z ≠ 0 := by
    intro h
    apply hnP
    rw [←heq]
    simp [I,h]
  apply (Ideal.span_singleton_prime hz).mp
  change I.IsPrime
  rw [heq]
  infer_instance

end Fermat517.UnitCert

end

section
namespace Fermat517.UnitCert
open NumberField Fermat517.NormCert Fermat517.C17

def piA {R : Type*} [CommRing R] (b : R) := 1+b^2

def piB {R : Type*} [CommRing R] (b : R) :=
  b^16 + 2*b^15 - b^14 - 2*b^13 + b^12 + 2*b^11 - b^10 - 2*b^9 + b^8 + 2*b^7 - b^6 - 2*b^5 + b^4 + 2*b^3 - b^2 - 2*b + 1

theorem five_split {R : Type*} [CommRing R] {b : R} (he : b^17=2) :
    piA b * piB b = 5 := by
  unfold piA piB
  linear_combination (b + 2) * he

variable {K : Type*} [Field K] [NumberField K] {b : 𝓞 K}
open Polynomial

private theorem four_irred : Irreducible (X^17 - C (4:ℚ)) := by
  apply irreducible_X_pow_sub_C_of_prime (show Nat.Prime 17 by decide)
  intro x h
  have hint : IsIntegral ℤ x := by
    refine IsIntegral.of_pow (n:=17) (by decide) ?_
    rw [h]
    exact isIntegral_natCast 4
  obtain ⟨m,hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  rw [←hm,←map_pow] at h
  have hpow : m^17 = 4 := by
    apply (IsFractionRing.injective ℤ ℚ)
    rw [map_ofNat,h]
  have hab : m.natAbs^17 = 4 := by
    rw [←Int.natAbs_pow,hpow]
    rfl
  rcases le_or_gt m.natAbs 1 with hm1|hm1
  · have hh := Nat.pow_le_pow_left hm1 17
    rw [hab] at hh
    exact (by decide : ¬ (4:ℕ) ≤ 1^17) hh
  · have hh := Nat.pow_le_pow_left (show 2 ≤ m.natAbs from hm1) 17
    omega

set_option maxHeartbeats 2000000 in
private theorem norm_a (hd : Module.finrank ℚ K = 17) (he : b^17=2) :
    Algebra.norm ℤ (piA b) = 5 := by
  have hx : (b:K)^17=2 := by
    rw [RingOfIntegers.coe_eq_algebraMap,←map_pow,he,map_ofNat]
  obtain ⟨pb,hpd,_⟩ := has_power_basis hd hx
  have hm : minpoly ℚ ((b:K)^2) = X^17 - C 4 := by
    symm
    apply minpoly.eq_of_irreducible_of_monic four_irred _ (monic_X_pow_sub_C _ (by decide))
    rw [map_sub,map_pow,aeval_X,aeval_C,map_ofNat,←pow_mul,mul_comm 2 17,pow_mul,hx]
    norm_num
  have hs : minpoly ℚ ((piA b : 𝓞 K) : K) = (X^17-C (4:ℚ)).comp (X-C 1) := by
    rw [←hm,←minpoly.add_algebraMap]
    simp only [piA,RingOfIntegers.coe_eq_algebraMap,map_add,map_one,map_pow,add_comm]
  have hc : (Algebra.leftMulMatrix pb.basis ((piA b : 𝓞 K) : K)).charpoly = minpoly ℚ ((piA b : 𝓞 K) : K) := by
    apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      (minpoly.monic (Algebra.IsIntegral.isIntegral _)) (Matrix.charpoly_monic _)
    · exact minpoly.dvd _ _ (Algebra.aeval_charpoly_leftMulMatrix _ _)
    · rw [Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin,hpd,hs,natDegree_comp,
          natDegree_X_pow_sub_C,natDegree_X_sub_C,mul_one]
  apply Int.cast_injective (α:=ℚ)
  rw [Algebra.coe_norm_int,Algebra.norm_eq_matrix_det pb.basis,Matrix.det_eq_sign_charpoly_coeff,
    Fintype.card_fin,hc,hpd,hs,coeff_zero_eq_eval_zero,eval_comp]
  simp only [eval_sub,eval_pow,eval_X,eval_C]
  norm_num

theorem norm_five (hd : Module.finrank ℚ K = 17) (he : b^17=2) :
    (Algebra.norm ℤ (piA b)).natAbs=5 ∧
    (Algebra.norm ℤ (piB b)).natAbs=5^16 := by
  have h : Algebra.norm ℤ (piA b) * Algebra.norm ℤ (piB b) = (5:ℤ)^17 := by
    rw [←map_mul,five_split he]
    simpa only [Nat.cast_ofNat,RingOfIntegers.rank,hd] using
      (Algebra.norm_natCast ℤ (S := 𝓞 K) 5)
  rw [norm_a hd he] at h ⊢
  have h' : Algebra.norm ℤ (piB b) = 5^16 := by omega
  rw [h']
  decide

theorem prime_five (hd : Module.finrank ℚ K = 17) (he : b^17=2) :
    Prime (piA b) ∧ Prime (piB b) := by
  obtain ⟨ha,hb⟩ := norm_five hd he
  refine ⟨?_,degree_sixteen_prime he _ hb ?_⟩
  · apply Ideal.prime_of_irreducible_absNorm_span
    rw [Ideal.absNorm_span_singleton,ha]
    exact (by decide : Nat.Prime 5).prime.irreducible
  · refine ⟨3,-3*b^15 - 12*b^14 - 21*b^13 - 36*b^12 - 75*b^11 - 156*b^10 - 309*b^9 - 612*b^8 - 1227*b^7 - 2460*b^6 - 4917*b^5 - 9828*b^4 - 19659*b^3 - 39324*b^2 - 78645*b - 157284,-62914,?_⟩
    unfold piB
    ring

end Fermat517.UnitCert

end
