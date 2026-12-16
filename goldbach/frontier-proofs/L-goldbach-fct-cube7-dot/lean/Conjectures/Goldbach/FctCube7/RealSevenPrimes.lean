import Conjectures.Goldbach.FctCube7.RealSeven
import Mathlib.FieldTheory.Finite.Basic

/- The local certificates use the cubic integral equation in RealSeven.
The norm test ensures primality in the maximal order without assuming monogenicity. -/
noncomputable section
namespace CubeSeven.Real
open NumberField
open scoped NumberField

private theorem norm_span (p : ℕ) : Ideal.absNorm (Ideal.span {(p:R)}) = p^3 := by
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, degree]

private theorem eq_of_absNorm {P J : Ideal R} (h : J ≤ P)
    (hn : Ideal.absNorm P = Ideal.absNorm J) (hp : Ideal.absNorm P ≠ 0) : P = J := by
  obtain ⟨A,hA⟩ := Ideal.dvd_iff_le.mpr h
  rw [hA,map_mul] at hn
  have he : A = ⊤ := Ideal.absNorm_eq_one_iff.mp <|
    mul_left_cancel₀ hp (hn.symm.trans (mul_one _).symm)
  rw [hA,he,Ideal.mul_top]

private theorem inert (p : ℕ) (hp : p.Prime)
    (check : ∀ (F : Type) [Field F] [Fintype F] (x : F), (p:F) = 0 →
      x^3-7*x^2+14*x-7=0 → Fintype.card F ∣ p^3 → Fintype.card F = p^3) :
    (Ideal.span {(p:R)}).IsMaximal := by
  let J : Ideal R := Ideal.span {(p:R)}
  have hnJ : Ideal.absNorm J = p^3 := norm_span p
  have hJtop : J ≠ ⊤ := by
    intro h
    have h' := (Ideal.absNorm_eq_one_iff.mpr h).symm.trans hnJ
    exact hp.ne_one ((Nat.pow_left_injective (by decide : (3:ℕ) ≠ 0)) (by simpa using h'.symm))
  obtain ⟨P,hP,hJP⟩ := J.exists_le_maximal hJtop
  have hpm : (p:R) ∈ P := hJP (Ideal.subset_span (by simp))
  have hP0 : P ≠ ⊥ := by
    intro h
    rw [h,Ideal.mem_bot] at hpm
    exact hp.ne_zero (Nat.cast_eq_zero.mp hpm)
  have hnP0 : Ideal.absNorm P ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp hP0
  let : P.IsMaximal := hP
  let : Field (R ⧸ P) := Ideal.Quotient.field P
  let : Finite (R ⧸ P) := (Ideal.absNorm_ne_zero_iff P).mp hnP0
  let : Fintype (R ⧸ P) := Fintype.ofFinite _
  have hc := Ideal.absNorm_eq_natCard P
  rw [Nat.card_eq_fintype_card] at hc
  have hpF : (p:R ⧸ P) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk P)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hpm
  have hx := congrArg (Ideal.Quotient.mk P) lam_eq
  simp only [map_pow,map_add,map_sub,map_mul,map_ofNat,map_zero] at hx
  have hdiv := Ideal.absNorm_dvd_absNorm_of_le hJP
  rw [hc,hnJ] at hdiv
  have hnP := hc.trans (check (R ⧸ P) (Ideal.Quotient.mk P lam) hpF hx hdiv)
  change J.IsMaximal
  rw [← eq_of_absNorm hJP (hnP.trans hnJ.symm) hnP0]
  exact hP

private theorem test_two : ∀ n : Fin 9, n.val ∣ 8 → n.val ≠ 1 →
    n.val = 2 ∨ n.val = 4 ∨ n.val=8 := by decide +kernel

private theorem test_three : ∀ n : Fin 28, n.val ∣ 27 → n.val ≠ 1 →
    n.val = 3 ∨ n.val = 9 ∨ n.val=27 := by decide +kernel

private theorem check_two (F : Type) [Field F] [Fintype F] (x : F) (hc : (2:F) = 0)
    (h : x^3-7*x^2+14*x-7=0) (hdiv : Fintype.card F ∣ 2^3) : Fintype.card F=2^3 := by
  have hn : Fintype.card F < 9 := by
    exact (Nat.le_of_dvd (by decide : 0 < (2:ℕ)^3) hdiv).trans_lt (by decide)
  have hr := test_two ⟨Fintype.card F,hn⟩ hdiv (by
    change Fintype.card F ≠ 1
    exact ne_of_gt Fintype.one_lt_card)
  dsimp only at hr
  rcases hr with h2 | h4 | h8
  · have hp := FiniteField.pow_card x
    rw [h2] at hp
    apply False.elim
    apply one_ne_zero (α:=F)
    linear_combination h+x*hp+(-x^3+4*x^2-7*x+4)*hc
  · have hp := FiniteField.pow_card x
    rw [h4] at hp
    apply False.elim
    apply one_ne_zero (α:=F)
    linear_combination (x^3+x+1)*h+(x^2+x+1)*hp+
      (-x^6+3*x^5-8*x^4+7*x^3-3*x^2-3*x+4)*hc
  · exact h8

private theorem check_three (F : Type) [Field F] [Fintype F] (x : F) (hc : (3:F) = 0)
    (h : x^3-7*x^2+14*x-7=0) (hdiv : Fintype.card F ∣ 3^3) : Fintype.card F=3^3 := by
  have hn : Fintype.card F < 28 := by
    exact (Nat.le_of_dvd (by decide : 0 < (3:ℕ)^3) hdiv).trans_lt (by decide)
  have hr := test_three ⟨Fintype.card F,hn⟩ hdiv (by
    change Fintype.card F ≠ 1
    exact ne_of_gt Fintype.one_lt_card)
  dsimp only at hr
  rcases hr with h3 | h9 | h27
  · have hp := FiniteField.pow_card x
    rw [h3] at hp
    apply False.elim
    apply one_ne_zero (α:=F)
    linear_combination (-x^2-1)*h+(x^2-x+1)*hp+(-2*x^4+5*x^3-5*x^2+5*x-2)*hc
  · have hp := FiniteField.pow_card x
    rw [h9] at hp
    apply False.elim
    apply one_ne_zero (α:=F)
    linear_combination (-x^8+x^7+x^4+x^3-x^2+x-1)*h+(x^2+x)*hp+
      (-3*x^10+7*x^9-7*x^8+2*x^7+2*x^6-2*x^5-5*x^4+10*x^3-9*x^2+7*x-2)*hc
  · exact h27

theorem maximal_two : (Ideal.span {(2:R)}).IsMaximal :=
  inert 2 (by decide) check_two

theorem maximal_three : (Ideal.span {(3:R)}).IsMaximal :=
  inert 3 (by decide) check_three

theorem prime_two : Prime (2:R) :=
  (Ideal.span_singleton_prime (by norm_num)).mp maximal_two.isPrime

theorem prime_three : Prime (3:R) :=
  (Ideal.span_singleton_prime (by norm_num)).mp maximal_three.isPrime

theorem three_dvd_sum_of_dvd_pow_sum {a b : R} (h : (3:R) ∣ a^7+b^7) : (3:R) ∣ a+b := by
  let P : Ideal R := Ideal.span {(3:R)}
  let : P.IsMaximal := maximal_three
  let : Field (R ⧸ P) := Ideal.Quotient.field P
  have hn : Ideal.absNorm P = 27 := norm_span 3
  let : Finite (R ⧸ P) := (Ideal.absNorm_ne_zero_iff P).mp (by rw [hn]; decide)
  let : Fintype (R ⧸ P) := Fintype.ofFinite _
  have hcard : Fintype.card (R ⧸ P) = 27 := by
    rw [← Nat.card_eq_fintype_card, ← Ideal.absNorm_eq_natCard]
    exact hn
  have invert (t : R ⧸ P) : (t^7)^15=t := by
    have ht := FiniteField.pow_card t
    rw [hcard] at ht
    linear_combination (t^78+t^52+t^26+1)*ht
  let A := Ideal.Quotient.mk P a
  let B := Ideal.Quotient.mk P b
  have hz : A^7+B^7=0 := by
    simpa only [A,B,map_add,map_pow] using
      (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr h) :
        Ideal.Quotient.mk P (a^7+b^7)=0)
  have ht : A^7=(-B)^7 := by
    linear_combination hz
  have hab := congrArg (fun x : R ⧸ P => x^15) ht
  rw [invert A,invert (-B)] at hab
  apply Ideal.mem_span_singleton.mp
  apply (Ideal.Quotient.eq_zero_iff_mem (I := P)).mp
  rw [map_add]
  change A+B=0
  rw [hab,neg_add_cancel]

end CubeSeven.Real

