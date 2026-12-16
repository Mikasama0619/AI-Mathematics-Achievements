import Conjectures.Goldbach.FctCube7.RealSeven
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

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

