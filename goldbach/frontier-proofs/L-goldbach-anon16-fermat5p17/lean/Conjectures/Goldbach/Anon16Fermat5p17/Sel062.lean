import Conjectures.Goldbach.Anon16Fermat5p17.ZimSeven
import Conjectures.Goldbach.Anon16Fermat5p17.NJoin
import Conjectures.Goldbach.Anon16Fermat5p17.Sel054
import Conjectures.Goldbach.Anon16Fermat5p17.Sel033
import Conjectures.Goldbach.Anon16Fermat5p17.Sel012
import Conjectures.Goldbach.Anon16Fermat5p17.Sel044
import Conjectures.Goldbach.Anon16Fermat5p17.Sel031

/- Source: adapted for 5p17 from Anon16Fermat5p13.A062 at f3ac09af5d4b. -/
/- Adapted from Conjectures.Goldbach.Anon16Fermat5p11.Part062. -/
namespace Fermat517.NormCert

open NumberField

theorem finite_field_coverage {F : Type*} [Field F] [Fintype F] (x : F) (hx : x^17 = 2)
    (hb : Fintype.card F ≤ 393216) :
    ∃ u : ℕ × List ℤ, validNorm u = true ∧ u.1 ≤ Fintype.card F ∧ valAt x u.2 = 0 := by
  obtain ⟨n,hp,hq⟩ := FiniteField.card F (ringChar F)
  let f := (n:ℕ).pred
  have hpow : Fintype.card F = (ringChar F) ^ (f+1) := by
    rw [show f + 1 = (n:ℕ) from Nat.succ_pred_eq_of_pos n.pos]
    exact hq
  have hn : ringChar F < 393217 := by
    have h := Nat.le_self_pow (n := (n:ℕ)) n.pos.ne' (ringChar F)
    omega
  obtain ⟨us,_,hvs,hc⟩ := full_coverage (ringChar F) hp hp.two_le hn f (hpow ▸ hb)
  rw [← hpow] at hc
  obtain ⟨u,hu,hb',hz⟩ := covered_root hx hc
  exact ⟨u,hvs u hu,hb',hz⟩

variable {K : Type*} [Field K] [NumberField K]

theorem ideal_coverage {b : 𝓞 K} (hb : b^17 = 2) (P : Ideal (𝓞 K))
    (hP : P ≠ ⊥) (hp : P.IsPrime) (hN : P.absNorm ≤ 393216) :
    ∃ u : ℕ × List ℤ, validNorm u = true ∧ u.1 ≤ P.absNorm ∧ valAt b u.2 ∈ P := by
  let : P.IsMaximal := hp.isMaximal hP
  let : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
  let : Finite (𝓞 K ⧸ P) := Ring.HasFiniteQuotients.finiteQuotient hP
  let : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite _
  have hq : P.absNorm = Fintype.card (𝓞 K ⧸ P) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  have hx : (Ideal.Quotient.mk P b)^17 = 2 := by rw [← map_pow,hb,map_ofNat]
  obtain ⟨u,hv,hu,hz⟩ := finite_field_coverage (Ideal.Quotient.mk P b) hx (hq ▸ hN)
  have hz' : valAt b u.2 ∈ P := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [valAt_map,hz]
  exact ⟨u,hv,hq.symm ▸ hu,hz'⟩

theorem class_one_general (pb : PowerBasis ℚ K) (hd : pb.dim = 17)
    (b : 𝓞 K) (hgen : pb.gen = (b:K)) (hb : b^17 = 2) :
    NumberField.classNumber K = 1 := by
  apply Fermat517.Field.class_one_of_small_certificates (pb.finrank.trans hd)
    (field_discr_bound pb hd b hgen hb)
  intro P hP hp hN
  obtain ⟨u,hv,hu,hz⟩ := ideal_coverage hb P hP hp hN
  obtain ⟨hpos,hval⟩ := witness_norm pb hd b hgen hb u hv
  exact ⟨valAt b u.2,hz,hval.symm ▸ hpos,hval.symm ▸ hu⟩

theorem class_one : NumberField.classNumber (AdjoinRoot binomial) = 1 :=
  class_one_general genBasis genBasis_dim theta genBasis_gen theta_pow

theorem principal_ring : IsPrincipalIdealRing (𝓞 (AdjoinRoot binomial)) :=
  NumberField.classNumber_eq_one_iff.mp class_one

end Fermat517.NormCert
