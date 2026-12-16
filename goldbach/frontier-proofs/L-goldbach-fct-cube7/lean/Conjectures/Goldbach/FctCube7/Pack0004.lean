import Conjectures.Goldbach.FctCube7.RealSeven
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.FieldTheory.Finite.Basic

section

/-
The digit extraction and finite rank argument adapt Anon16Fermat5p17 BPrimary
from Goldbach Proofs revision 6b72fc203463f2dc8101e36f771914fc1f8d9803.
The two explicit unit and inverse certificates are new in the real cubic field.
-/

section
noncomputable section
namespace CubeSeven.Real.Digits

def Digit (i : ℕ) (u : R) : Prop :=
  ∃ e : R, ¬ lam ∣ e ∧ u = 1 + lam^i*e

theorem mk_digit {i : ℕ} (hi : i+1 ≤ 3) (u : R) (c : ℤ) (hc : ¬ (7:ℤ) ∣ c)
    (d w : R) (h : u = 1 + lam^i*(c:R) + lam^(i+1)*w + 7*d) : Digit i u := by
  obtain ⟨t,ht⟩ := dvd_trans (pow_dvd_pow lam hi) lam_ramified.dvd
  refine ⟨c+lam*(w+t*d),?_,?_⟩
  · intro hd
    apply hc
    apply (lam_dvd_iff c).mp
    simpa only [add_sub_cancel_right] using dvd_sub hd (dvd_mul_right lam (w+t*d))
  · rw [h,ht,pow_succ]
    ring

theorem power {i : ℕ} (hi : 0 < i) {u : R} (h : Digit i u) (a : ℕ) :
    ∃ e : R, ¬ lam ∣ e ∧ ∃ t : R, u^a=1+lam^i*(a*e+lam*t) := by
  obtain ⟨e,he,rfl⟩ := h
  refine ⟨e,he,?_⟩
  obtain ⟨b,hb⟩ := dvd_pow_self lam hi.ne'
  induction a with
  | zero => exact ⟨0,by simp⟩
  | succ a ih =>
    obtain ⟨t,ht⟩ := ih
    refine ⟨t+b*e*(a*e+lam*t),?_⟩
    rw [pow_succ,ht,Nat.cast_succ,hb]
    ring

theorem near {i : ℕ} (hi : 0 < i) {u : R} (h : Digit i u) (a : ℕ) :
    lam^i ∣ u^a - 1 := by
  obtain ⟨e,_,t,ht⟩ := power hi h a
  rw [ht,add_sub_cancel_left]
  exact dvd_mul_right _ _

theorem sep {i : ℕ} (hi : 0 < i) {u : R} (h : Digit i u)
    {a : ℕ} (ha : a<7) (hd : lam^(i+1) ∣ u^a - 1) : a=0 := by
  obtain ⟨e,he,t,ht⟩ := power hi h a
  rw [ht,add_sub_cancel_left,pow_succ] at hd
  have hm := (mul_dvd_mul_iff_left (pow_ne_zero _ lam_prime.ne_zero)).mp hd
  have hd' : lam ∣ (a:R)*e := by
    simpa only [add_sub_cancel_right] using dvd_sub hm (dvd_mul_right lam t)
  have hc := (lam_dvd_iff a).mp (by rw [Int.cast_natCast]; exact (lam_prime.dvd_or_dvd hd').resolve_right he)
  omega

theorem mul_near {d x y : R} (hx : d ∣ x-1) (hy : d ∣ y-1) : d ∣ x*y-1 := by
  rw [show x*y-1 = (x-1)*y+(y-1) by ring]
  exact dvd_add (dvd_mul_of_dvd_left hx _) hy

theorem peel {i : ℕ} (hi : 0 < i) (hj : i+1 ≤ 3) {u : R} (hu : IsUnit u)
    (h : Digit i u) {x y : R} (hx : lam^(i+1) ∣ x-1) (hy : lam^(i+1) ∣ y-1)
    {a b : Fin 7} (hd : lam^3 ∣ u^a.val*x-u^b.val*y) :
    a=b ∧ lam^3 ∣ x-y := by
  have hd' : lam^(i+1) ∣ u^a.val-u^b.val := by
    rw [show u^a.val-u^b.val = u^a.val*x-u^b.val*y-u^a.val*(x-1)+u^b.val*(y-1) by ring]
    exact dvd_add (dvd_sub ((pow_dvd_pow lam hj).trans hd) (dvd_mul_of_dvd_right hx _))
      (dvd_mul_of_dvd_right hy _)
  have step {a b : Fin 7} (hab : b.val ≤ a.val) (hh : lam^(i+1) ∣ u^a.val-u^b.val) : a=b := by
    have he : u^a.val-u^b.val = (u^(a.val-b.val)-1)*u^b.val := by
      rw [sub_mul,←pow_add,Nat.sub_add_cancel hab,one_mul]
    rw [he] at hh
    have hd'' := (hu.pow b.val).dvd_mul_right.mp hh
    have := sep hi h (a:=a.val-b.val) (by omega) hd''
    omega
  have he : a=b := by
    rcases le_total b.val a.val with hh|hh
    · exact step hh hd'
    · exact (step hh (dvd_sub_comm.mp hd')).symm
  subst b
  rw [←mul_sub] at hd
  exact ⟨rfl,(hu.pow a.val).dvd_mul_left.mp hd⟩

theorem rational_pow (x : R) : ∃ n : ℤ, lam^3 ∣ x^7-n := by
  obtain ⟨n,y,hy⟩ := lam_residue x
  let a : R := n
  let b := lam*y
  have he : x = a+b := by unfold a b; linear_combination hy
  refine ⟨n^7,?_⟩
  rw [he,Int.cast_pow]
  change lam^3 ∣ (a+b)^7-a^7
  rw [show (a+b)^7-a^7 = b^7+7*(a^6*b+3*a^5*b^2+5*a^4*b^3+
    5*a^3*b^4+3*a^2*b^5+a*b^6) by ring]
  exact dvd_add ((pow_dvd_pow lam (by decide : 3≤7)).trans (pow_dvd_pow_of_dvd
    (dvd_mul_right lam y) _)) (dvd_mul_of_dvd_left lam_ramified.dvd _)

theorem rigid {x y t : R} (hx : lam ∣ x-1) (hy : lam ∣ y-1)
    (he : x=y*t) (ht : ∃ n : ℤ, lam^3 ∣ t-n) : lam^3 ∣ x-y := by
  obtain ⟨n,hn⟩ := ht
  have hn' : lam ∣ ((n-1:ℤ):R) := by
    rw [Int.cast_sub,Int.cast_one]
    rw [show (n:R)-1=x-1-(y-1)*t-(t-n) by rw [he];ring]
    exact dvd_sub (dvd_sub hx (dvd_mul_of_dvd_left hy _))
      ((dvd_pow_self lam (by decide : 3≠0)).trans hn)
  have h6 : lam^3 ∣ (n:R)-1 := by
    obtain ⟨k,hk⟩ := (lam_dvd_iff _).mp hn'
    apply lam_ramified.dvd.trans
    exact ⟨k,by exact_mod_cast hk⟩
  rw [he,show y*t-y=y*((t-n)+((n:R)-1)) by ring]
  exact dvd_mul_of_dvd_right (dvd_add hn h6) _

end CubeSeven.Real.Digits
end
end


section
noncomputable section
namespace CubeSeven.Real.Digits

theorem unit1 : ∃ u : Rˣ, Digit 1 (u:R) := by
  let x : R := lam^2-4*lam+1
  let y : R := lam^2-3*lam+1
  have he : x*y=1 := by
    unfold x y
    linear_combination lam * lam_eq
  refine ⟨⟨x,y,he,by rw [mul_comm,he]⟩,?_⟩
  change Digit 1 x
  refine mk_digit (by decide) _ (-4) (by decide) (0) (1) ?_
  unfold x
  norm_num
  ring

theorem unit2 : ∃ u : Rˣ, Digit 2 (u:R) := by
  let x : R := 4*lam^2-21*lam+22
  let y : R := -11*lam^2+35*lam-20
  have he : x*y=1 := by
    unfold x y
    linear_combination (63-44*lam) * lam_eq
  refine ⟨⟨x,y,he,by rw [mul_comm,he]⟩,?_⟩
  change Digit 2 x
  refine mk_digit (by decide) _ 4 (by decide) (3-3*lam) 0 ?_
  unfold x
  norm_num
  ring

end CubeSeven.Real.Digits
end
end

section
noncomputable section
namespace CubeSeven.Real.Digits
open NumberField NumberField.InfinitePlace

theorem real_places : nrRealPlaces K = 3 := (IsTotallyReal.finrank K).symm.trans degree

theorem tor (x : NumberField.Units.torsion K) : x.val^7 = x.val := by
  by_cases! hc : 2 < orderOf x.val
  · rw [← orderOf_units] at hc
    have hroot := (IsPrimitiveRoot.orderOf (x.val:R)).map_of_injective
      (f:=algebraMap R K) (IsFractionRing.injective R K)
    linarith [IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt hc hroot,real_places]
  · interval_cases hi : orderOf x.val
    · linarith [orderOf_pos_iff.2 ((CommGroup.mem_torsion x.1).1 x.2)]
    · rw [orderOf_eq_one_iff.1 hi, one_pow]
    · have he := pow_orderOf_eq_one x.val
      rw [hi] at he
      rw [show (7:ℕ)=2*3+1 by decide,pow_succ,pow_mul,he,one_pow,one_mul]

abbrev Bucket := Fin (NumberField.Units.rank K) → Fin 7

theorem card : Fintype.card Bucket = 7^2 := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,NumberField.Units.rank,
    card_eq_nrRealPlaces_add_nrComplexPlaces,real_places,IsTotallyReal.nrComplexPlaces_eq_zero]

def represent (c : Bucket) : Rˣ :=
  ∏ i, NumberField.Units.fundSystem K i ^ (c i).val

theorem decomp (u : Rˣ) : ∃ c : Bucket, ∃ v : Rˣ, u = represent c * v^7 := by
  obtain ⟨⟨ζ,e⟩,hu,_⟩ := NumberField.Units.exist_unique_eq_mul_prod K u
  refine ⟨fun i => ⟨(e i % 7).toNat,by omega⟩,
    ζ.val * ∏ i, NumberField.Units.fundSystem K i ^ (e i / 7),?_⟩
  change u = ζ.val * ∏ i, NumberField.Units.fundSystem K i ^ (e i) at hu
  rw [hu,represent,mul_pow,tor,mul_left_comm _ ζ.val,←Finset.prod_pow,←Finset.prod_mul_distrib]
  apply congrArg (ζ.val * ·)
  apply Finset.prod_congr rfl
  intro i _
  dsimp only
  rw [←zpow_natCast,←zpow_natCast,←zpow_mul,←zpow_add]
  congr 1
  norm_num
  omega

theorem cover {I : Type} [Fintype I] (hc : Fintype.card I = 7^2)
    (f : I → Rˣ) (hinj : ∀ i j (v : Rˣ), f i = f j * v^7 → i=j)
    (u : Rˣ) : ∃ i, ∃ v : Rˣ, f i = u * v^7 := by
  classical
  choose t v hv using fun i => decomp (f i)
  have hi : Function.Injective t := by
    intro i j he
    apply hinj i j (v i/v j)
    rw [hv i,hv j,he,div_pow]
    simp [mul_assoc]
  have hs := ((Fintype.bijective_iff_injective_and_card t).mpr ⟨hi,hc.trans card.symm⟩).2
  obtain ⟨c,w,hw⟩ := decomp u
  obtain ⟨i,hi'⟩ := hs c
  refine ⟨i,v i/w,?_⟩
  rw [hw,hv i,hi',div_pow]
  simp [mul_assoc]

end CubeSeven.Real.Digits
end
end


section
noncomputable section
namespace CubeSeven.Real
open Digits

theorem primary {x : R} (hx : IsUnit x) (h : ∃ n : ℤ, (7:R) ∣ x - n) : ∃ y : R, x = y^7 := by
  let I := Fin 7 × Fin 7
  have hc : Fintype.card I = 7^2 := by
    simp only [I,Fintype.card_prod,Fintype.card_fin]
    decide
  obtain ⟨u1,hu1⟩ := unit1
  obtain ⟨u2,hu2⟩ := unit2
  let f : I → Rˣ := fun a => u1 ^ a.1.val * (u2 ^ a.2.val * 1)

  have h3 (_ : I) : lam^3 ∣ (1:R)-1 := by simp
  have h2 (a : I) : lam^2 ∣ (u2:R) ^ a.2.val * (1)-1 :=
    mul_near (near (by decide) hu2 _) ((pow_dvd_pow lam (by decide : 2 ≤ 3)).trans (h3 a))
  have h1 (a : I) : lam^1 ∣ (u1:R) ^ a.1.val * ((u2:R) ^ a.2.val * (1))-1 :=
    mul_near (near (by decide) hu1 _) ((pow_dvd_pow lam (by decide : 1 ≤ 2)).trans (h2 a))
  have hf (a : I) : lam ∣ (f a : R)-1 := by
    simpa only [f,Units.val_mul,Units.val_pow_eq_pow_val,Units.val_one,pow_one] using h1 a
  have inj (a b : I) (hd : lam^3 ∣ (f a : R)-(f b : R)) : a=b := by
    simp only [f,Units.val_mul,Units.val_pow_eq_pow_val,Units.val_one] at hd
    obtain ⟨he1,hd⟩ := peel (by decide) (by decide) u1.isUnit hu1 (h2 a) (h2 b) hd
    obtain ⟨he2,_⟩ := peel (by decide) (by decide) u2.isUnit hu2 (h3 a) (h3 b) hd
    exact Prod.ext he1 he2
  have hi (a b : I) (v : Rˣ) (e : f a = f b * v^7) : a=b := by
    apply inj
    exact rigid (hf a) (hf b) (by rw [e,Units.val_mul,Units.val_pow_eq_pow_val]) (rational_pow (v:R))
  obtain ⟨a,v,he⟩ := cover hc f hi hx.unit
  have hval : (f a:R) = x*(v:R)^7 := by
    rw [he,Units.val_mul,Units.val_pow_eq_pow_val,hx.unit_spec]
  obtain ⟨n,hn⟩ := h
  obtain ⟨m,hm⟩ := rational_pow (v:R)
  have ht : lam^3 ∣ (f a:R)-((n*m:ℤ):R) := by
    rw [hval,Int.cast_mul,show x*(v:R)^7-(n:R)*m=(x-n)*(v:R)^7+n*((v:R)^7-m) by ring]
    exact dvd_add (dvd_mul_of_dvd_left (lam_ramified.dvd.trans hn) _) (dvd_mul_of_dvd_right hm _)
  let z : I := (0,0)
  have hz : f z = 1 := by simp [f,z]
  have ha : a=z := inj _ _ (rigid (hf a) (hf z) (t:=(f a:R))
    (by rw [hz,Units.val_one,one_mul]) ⟨n*m,ht⟩)
  have hunit : hx.unit = (v⁻¹)^7 := by
    rw [ha,hz] at he
    rw [inv_pow,eq_inv_iff_mul_eq_one]
    exact he.symm
  exact ⟨↑v⁻¹,by rw [←hx.unit_spec,hunit,Units.val_pow_eq_pow_val]⟩

end CubeSeven.Real
end
end

end

section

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

end
end

section

/-!
The real cubic factorization in the diagonal descent, following the
cyclotomic pairing method of Patel.  The three coefficients and the
certificates for their pairwise differences are computed directly
modulo the defining cubic of the real septic subfield.
-/
noncomputable section
namespace CubeSeven.Real

def invθ : Fin 3 → R := ![1, lam^2-3*lam+2, (-lam^2+4*lam-2)^2]

def piece (i : Fin 3) (a b e : R) := invθ i * e - a*b

def prodPieces (a b e : R) :=
  piece 0 a b e * (piece 1 a b e * piece 2 a b e)

set_option maxHeartbeats 1400000 in
private theorem prod_eval (e t : R) :
    7*((invθ 0*e-t)*((invθ 1*e-t)*(invθ 2*e-t))) =
    (lam*e)^3-7*(lam*e)^2*t+14*(lam*e)*t^2-7*t^3 := by
  change 7*((1*e-t)*(((lam^2-3*lam+2)*e-t)*((-lam^2+4*lam-2)^2*e-t))) = _
  linear_combination ((7*lam^3-28*lam^2+28*lam-8)*e^3+
    (-7*lam^3+28*lam^2-35*lam+14)*e^2*t+(7*lam-7)*e*t^2)*lam_eq

theorem factor_pow {a b e : R} (he : lam*e=(a+b)^2) :
    a^7+b^7=(7:R)*(a+b)*prodPieces a b e := by
  rw [mul_comm (7:R),mul_assoc]
  unfold prodPieces piece
  rw [prod_eval,he]
  ring

private theorem diff₀₁ : IsUnit (invθ 0 - invθ 1) := by
  change IsUnit ((1:R)-(lam^2-3*lam+2))
  refine isUnit_iff_exists_inv.mpr ⟨-lam^2+4*lam-1,?_⟩
  linear_combination lam*lam_eq

private theorem diff₀₂ : IsUnit (invθ 0 - invθ 2) := by
  change IsUnit ((1:R)-(-lam^2+4*lam-2)^2)
  refine isUnit_iff_exists_inv.mpr ⟨2-lam,?_⟩
  linear_combination (lam^2-3*lam+1)*lam_eq

private theorem diff₁₂ : IsUnit (invθ 1 - invθ 2) := by
  change IsUnit ((lam^2-3*lam+2)-(-lam^2+4*lam-2)^2)
  refine isUnit_iff_exists_inv.mpr ⟨2*lam^2-12*lam+17,?_⟩
  linear_combination (-2*lam^3+14*lam^2-25*lam+5)*lam_eq

private theorem swap_diff {x y : R} (h : IsUnit (x-y)) : IsUnit (y-x) := by
  rw [← neg_sub]
  exact h.neg

theorem piece_diff_unit {i j : Fin 3} (hij : i ≠ j) :
    IsUnit (invθ i - invθ j) := by
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact diff₀₁
  · exact diff₀₂
  · exact swap_diff diff₀₁
  · exact (hij rfl).elim
  · exact diff₁₂
  · exact swap_diff diff₀₂
  · exact swap_diff diff₁₂
  · exact (hij rfl).elim

theorem piece_cp_d {a b e : R} (h : IsCoprime a b) (he : lam*e=(a+b)^2)
    (i : Fin 3) : IsCoprime (a+b) (piece i a b e) := by
  have ha : IsCoprime (a+b) a := by simpa only [mul_one] using h.symm.mul_add_left_left 1
  have hb : IsCoprime (a+b) b := by simpa only [mul_one] using h.add_mul_left_left 1
  have hd : lam ∣ a+b := lam_prime.dvd_of_dvd_pow ⟨e,he.symm⟩
  obtain ⟨u,hu⟩ := hd
  have he' : e = (a+b)*u := by
    apply mul_left_cancel₀ lam_prime.ne_zero
    rw [he,hu]
    ring
  unfold piece
  rw [he',← mul_assoc,mul_comm (invθ i),mul_assoc,IsCoprime.mul_sub_left_right_iff]
  exact ha.mul_right hb

theorem piece_cp_other {a b e : R} (h : IsCoprime a b) (he : lam*e=(a+b)^2)
    {i j : Fin 3} (hij : i ≠ j) : IsCoprime (piece i a b e) (piece j a b e) := by
  have hi : IsCoprime (piece i a b e) e :=
    ((piece_cp_d h he i).symm.pow_right (n:=2)).of_isCoprime_of_dvd_right
      ⟨lam,he.symm.trans (mul_comm _ _)⟩
  have hc := (isCoprime_mul_unit_left_right (piece_diff_unit (Ne.symm hij)) _ _).mpr hi
  have heq : (invθ j - invθ i)*e + piece i a b e * 1 = piece j a b e := by
    unfold piece
    ring
  rw [←heq]
  exact hc.add_mul_left_right 1

end CubeSeven.Real

end
end

section

/- Source: the Kummer descent for the first diagonal septic of
Poonen, Schaefer and Stoll, Corollary 10.1. The residual prime factors
are recorded explicitly, including the possible factor over two. -/

namespace CubeSeven.Real

def Almost (x : R) : Prop :=
  ∃ u v m : ℕ, ∃ z : R, Associated (z ^ 7) (x * (2 : R) ^ u * (3 : R) ^ v * lam ^ m)

private theorem take_left {x y z : R} (h : IsCoprime x y) (he : Associated (z ^ 7) (x * y)) :
    ∃ w : R, Associated (w ^ 7) x := by
  let _ : IsPrincipalIdealRing R := pid
  exact exists_associated_pow_of_associated_pow_mul h he

set_option maxHeartbeats 1600000 in
theorem almost_factor_left {x B1 B2 B3 : R} (hx : IsCoprime x (B1 * (B2 * B3)))
    (h3 : IsCoprime (3 : R) (B1 * (B2 * B3))) (h7 : IsCoprime lam (B1 * (B2 * B3)))
    (h2 : (2 : R) ∣ x → IsCoprime (2 : R) (B1 * (B2 * B3)))
    (h : Almost (x * (B1 * (B2 * B3)))) : Almost x := by
  let _ : IsPrincipalIdealRing R := pid
  obtain ⟨u, v, m, z, hz⟩ := h
  let B := B1 * (B2 * B3)
  by_cases he : (2 : R) ∣ x
  · have hc : IsCoprime (x * 2 ^ u * 3 ^ v * lam ^ m) B :=
      ((hx.mul_left (h2 he).pow_left).mul_left h3.pow_left).mul_left h7.pow_left
    refine ⟨u, v, m, take_left (z := z) hc ?_⟩
    rw [show x * 2 ^ u * 3 ^ v * lam ^ m * B = x * B * 2 ^ u * 3 ^ v * lam ^ m by ring]
    exact hz
  · have h23 : IsCoprime (2 : R) 3 := ⟨-1, 1, by ring⟩
    have h2l : IsCoprime (2 : R) lam :=
      ⟨-3, lam ^ 2 - 7 * lam + 14, by linear_combination lam_eq⟩
    have h2x := prime_two.coprime_iff_not_dvd.mpr he
    have hcop : IsCoprime (2 : R) (x * 3 ^ v * lam ^ m) :=
      (h2x.mul_right h23.pow_right).mul_right h2l.pow_right
    have hc : IsCoprime (x * 3 ^ v * lam ^ m) (B * 2 ^ u) :=
      ((hx.mul_left h3.pow_left).mul_left h7.pow_left).mul_right hcop.symm.pow_right
    refine ⟨0, v, m, ?_⟩
    rw [pow_zero, mul_one]
    apply take_left (z := z) hc
    rw [show x * 3 ^ v * lam ^ m * (B * 2 ^ u) = x * B * 2 ^ u * 3 ^ v * lam ^ m by ring]
    exact hz

theorem clean_factor {x y : R} (hc : IsCoprime x y)
    (h2 : IsCoprime (2 : R) x) (h3 : IsCoprime (3 : R) x) (h7 : IsCoprime lam x)
    (h : Almost (x * y)) : ∃ z : R, Associated (z ^ 7) x := by
  obtain ⟨u, v, m, z, hz⟩ := h
  have hd : IsCoprime x (y * 2 ^ u * 3 ^ v * lam ^ m) :=
    ((hc.mul_right h2.symm.pow_right).mul_right h3.symm.pow_right).mul_right h7.symm.pow_right
  apply take_left (z := z) hd
  rw [show x * (y * 2 ^ u * 3 ^ v * lam ^ m) = x * y * 2 ^ u * 3 ^ v * lam ^ m by ring]
  exact hz

theorem almost_next {x e t : R} (he : lam * e = x ^ 2)
    (ha : Associated e t) (h : Almost x) : Almost t := by
  obtain ⟨u, v, m, z, hz⟩ := h
  refine ⟨2 * u, 2 * v, 2 * m + 1, z ^ 2, ?_⟩
  have ht := hz.pow_pow (n := 2)
  have hx : (x * 2 ^ u * 3 ^ v * lam ^ m) ^ 2 =
      e * 2 ^ (2 * u) * 3 ^ (2 * v) * lam ^ (2 * m + 1) := by
    rw [mul_pow, mul_pow, mul_pow, ← he, pow_succ lam (2 * m), mul_comm 2 u, mul_comm 2 v, mul_comm 2 m,
      pow_mul, pow_mul, pow_mul]
    ring
  rw [hx, show (z ^ 7) ^ 2 = (z ^ 2) ^ 7 by ring] at ht
  exact ht.trans (((ha.mul_right _).mul_right _).mul_right _)

end CubeSeven.Real

end

section

/- Adapted from Anon16Fermat5p17/BConclusion in Goldbach Proofs at
   6b72fc203463f2dc8101e36f771914fc1f8d9803. This version works in the
   real cubic field of conductor seven, with general paired factors. -/

noncomputable section
namespace CubeSeven.Real

theorem ratio_power {x y u : R} (hu : IsUnit u) (hx : ¬lam ∣ x ^ 7)
    (he : (7 : R) ∣ x ^ 7 * u - y ^ 7) : ∃ v : R, u = v ^ 7 := by
  obtain ⟨m, hm⟩ := Digits.rational_pow x
  obtain ⟨n, hn⟩ := Digits.rational_pow y
  have hcm : IsCoprime (7 : ℤ) m := by
    apply p7.coprime_iff_not_dvd.mpr
    intro h
    exact hx ((dvd_sub_left ((lam_dvd_iff m).mpr h)).mp
      ((dvd_pow_self lam (by decide : 3 ≠ 0)).trans hm))
  obtain ⟨a, b, hb⟩ := hcm
  have hbi : (a : R) * 7 + (b : R) * m = 1 := by exact_mod_cast hb
  obtain ⟨r, hr⟩ := lam_ramified.symm.dvd.trans hm
  obtain ⟨s, hs⟩ := lam_ramified.symm.dvd.trans hn
  obtain ⟨t, ht⟩ := he
  apply primary hu
  refine ⟨b * n, a * u + b * (t - r * u + s), ?_⟩
  rw [Int.cast_mul]
  linear_combination -u * hbi + b * (ht - u * hr + hs)

theorem pair_power {B C : R} (h : IsCoprime B C) (h7 : (7 : R) ∣ B - C)
    (hlam : ¬lam ∣ B) (hB : ∃ x : R, Associated (x ^ 7) B)
    (hC : ∃ y : R, Associated (y ^ 7) C) :
    ∃ x y : R, IsCoprime x y ∧ Associated (B - C) (x ^ 7 + y ^ 7) := by
  obtain ⟨x, ε, hx⟩ := hB
  obtain ⟨y, η, hy⟩ := hC
  have hx0 : ¬lam ∣ x ^ 7 := by
    intro hd
    exact hlam (hx ▸ hd.mul_right (ε : R))
  let u := (ε : R) * (↑η⁻¹ : R)
  have hu : IsUnit u := ε.isUnit.mul (η⁻¹).isUnit
  have hx' : x ^ 7 * u = B * (↑η⁻¹ : R) := by rw [← hx, mul_assoc]
  have hy' : y ^ 7 = C * (↑η⁻¹ : R) := by rw [← hy, mul_assoc, η.mul_inv, mul_one]
  have he : x ^ 7 * u - y ^ 7 = (B - C) * (↑η⁻¹ : R) := by rw [hx', hy', sub_mul]
  obtain ⟨v, hv⟩ := ratio_power (x := x) (y := y) hu hx0 (by rw [he]; exact h7.mul_right _)
  refine ⟨x * v, -y, ?_, ?_⟩
  · have h' := (isCoprime_mul_unit_right (η⁻¹).isUnit _ _).mpr h
    rw [← hx', ← hy', hv, ← mul_pow] at h'
    exact ((h'.of_isCoprime_of_dvd_left (dvd_pow_self _ (by decide : 7 ≠ 0))).of_isCoprime_of_dvd_right
      (dvd_pow_self _ (by decide : 7 ≠ 0))).neg_right
  · refine ⟨η⁻¹, ?_⟩
    rw [← he, mul_pow, ← hv]
    ring

theorem split_next {Bi Bj e w : R} (hw : IsUnit w) (he : Bi - Bj = e * w)
    (hm : (7 : R) ∣ e) (hc : IsCoprime Bi Bj) (hlam : ¬lam ∣ Bi)
    (hi : ∃ x : R, Associated (x ^ 7) Bi) (hj : ∃ y : R, Associated (y ^ 7) Bj) :
    ∃ a b : R, IsCoprime a b ∧ Associated e (a ^ 7 + b ^ 7) := by
  have h7 : (7 : R) ∣ Bi - Bj := by rw [he]; exact hm.mul_right _
  obtain ⟨a, b, hcop, hp⟩ := pair_power hc h7 hlam hi hj
  have hu : Associated e (Bi - Bj) := ⟨hw.unit, by rw [hw.unit_spec, he]⟩
  exact ⟨a, b, hcop, hu.trans hp⟩

end CubeSeven.Real
end

end
