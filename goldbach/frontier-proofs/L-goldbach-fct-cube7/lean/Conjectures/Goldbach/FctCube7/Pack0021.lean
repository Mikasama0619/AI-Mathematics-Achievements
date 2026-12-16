import Conjectures.Goldbach.FctCube7.C9DyadicResidue
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Conjectures.Goldbach.FctCube7.Pack0019

section

/-! Strip a rational dyadic scalar from a square in the actual C9
fraction field. Retain both possible odd scalar residues. -/
namespace FctCubeSeven.C9.Dyadic

open C5.Octic C5.Octic.Row IsDiscreteValuationRing
noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

abbrev LocalScalarSquare (x : LocalField) : Prop :=
  ∃ q : ℚ_[2], q≠0 ∧ IsSquare (x*algebraMap ℚ_[2] LocalField q)

private theorem residue_criterion (u : LocalOrder) (hu : IsUnit u) (n : ℕ)
    (h : IsSquare (algebraMap LocalOrder LocalField (u*pi^n))) :
    Even n ∧ IsSquare u := by
  obtain ⟨w,hw⟩ := (isSquare_iff_exists_sq _).mp h
  obtain ⟨z,rfl⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (R:=LocalOrder) (show 0<2 by decide) (show IsIntegral LocalOrder (w^2) by
      rw [←hw]
      exact isIntegral_algebraMap)
  rw [←map_pow] at hw
  have hz := IsFractionRing.injective LocalOrder LocalField hw
  have hn : z≠0 := by
    intro h0
    rw [h0,zero_pow two_ne_zero] at hz
    exact (mul_ne_zero hu.ne_zero (pow_ne_zero _ pi_prime.ne_zero)) hz
  obtain ⟨m,v,rfl⟩ := eq_unit_mul_pow_irreducible hn pi_prime.irreducible
  obtain ⟨a,rfl⟩ := hu
  rw [mul_pow,←pow_mul] at hz
  have hh : (a:LocalOrder)*pi^n = ((v^2:LocalOrderˣ):LocalOrder)*pi^(m*2) := by
    simpa only [Units.val_pow_eq_pow_val] using hz
  have he := unit_mul_pow_congr_pow pi_prime.irreducible pi_prime.irreducible a (v^2) _ _ hh
  have hi := unit_mul_pow_congr_unit pi_prime.irreducible a (v^2) _ _ hh
  exact ⟨⟨m,by omega⟩,(isSquare_iff_exists_sq _).mpr ⟨(v:LocalOrder),by
    rw [hi,Units.val_pow_eq_pow_val]⟩⟩

private theorem scalar_sign (u : ℤ_[2]ˣ) :
    redScalar u=1 ∨ redScalar u=3 := by
  let s : ℤ_[2] →+* ZMod 4 := PadicInt.toZModPow 2
  have h : ∀ a : (ZMod 4)ˣ, (a:ZMod 4)=1 ∨ (a:ZMod 4)=3 := by decide +kernel
  rcases h (Units.map s u) with hu|hu
  · left
    change s (u:ℤ_[2])=1 at hu
    simp only [redScalar,RingHom.comp_apply,show (PadicInt.toZModPow (p:=2) 2)=s from rfl,
      hu,map_one]
  · right
    change s (u:ℤ_[2])=3 at hu
    simp only [redScalar,RingHom.comp_apply,show (PadicInt.toZModPow (p:=2) 2)=s from rfl,
      hu,map_ofNat]

private theorem strip_scalar (u : LocalOrder)
    (h : LocalScalarSquare (algebraMap LocalOrder LocalField u)) :
    ∃ a : ℤ_[2]ˣ, ∃ n : ℕ,
      IsSquare (algebraMap LocalOrder LocalField (u*algebraMap ℤ_[2] LocalOrder (a:ℤ_[2])*2^n)) := by
  obtain ⟨q,hq,hq_sq⟩ := h
  obtain ⟨s,t,ht,rfl⟩ := IsFractionRing.div_surjective ℤ_[2] q
  have hs : s≠0 := by intro hs; rw [hs,map_zero,zero_div] at hq; exact hq rfl
  have ht' := mem_nonZeroDivisors_iff_ne_zero.mp ht
  have ht'' := (map_ne_zero_iff _ (IsFractionRing.injective ℤ_[2] ℚ_[2])).mpr ht'
  let a := PadicInt.unitCoeff (mul_ne_zero hs ht')
  have hu : (a:ℤ_[2])*2^(s*t).valuation=s*t := by
    simpa only [Nat.cast_ofNat] using (PadicInt.unitCoeff_spec (mul_ne_zero hs ht')).symm
  refine ⟨a,(s*t).valuation,?_⟩
  have h' := hq_sq.mul (IsSquare.sq (algebraMap ℚ_[2] LocalField (algebraMap ℤ_[2] ℚ_[2] t)))
  have hc : algebraMap ℤ_[2] ℚ_[2] s/algebraMap ℤ_[2] ℚ_[2] t*
      algebraMap ℤ_[2] ℚ_[2] t ^2=algebraMap ℤ_[2] ℚ_[2] (s*t) := by
    rw [map_mul,sq,←mul_assoc,div_mul_cancel₀ _ ht'']
  rw [mul_assoc,←map_pow,←map_mul,hc,←IsScalarTower.algebraMap_apply] at h'
  rw [mul_assoc,←show algebraMap ℤ_[2] LocalOrder 2=2 by exact map_ofNat _ _,←map_pow,←map_mul,
    hu,map_mul,←IsScalarTower.algebraMap_apply]
  exact h'

theorem strip_to_four (u : LocalOrder) (hu : IsUnit u) (m : ℕ)
    (h : LocalScalarSquare (algebraMap LocalOrder LocalField (u*pi^m))) :
    Even m ∧ ∃ b c : Bool, IsSquare
      (redFour u*(if b then redFour eta else 1)*(if c then (3:ModFour) else 1)) := by
  obtain ⟨a,n,h⟩ := strip_scalar _ h
  let g : LocalOrder := ↑eta_unit.unit⁻¹
  have hg : IsUnit g := Units.isUnit _
  have hge : g*eta=1 := by
    change (↑eta_unit.unit⁻¹ : LocalOrder)*eta=1
    rw [mul_comm,eta_unit.mul_val_inv]
  let w := algebraMap ℤ_[2] LocalOrder (a:ℤ_[2])
  have hw : IsUnit w := a.isUnit.map _
  have heq : u*pi^m*w*2^n = u*g^n*w*pi^(m+4*n) := by
    rw [←two_factor,mul_pow,pow_add,pow_mul]
    change u*pi^m*w*((pi^4)^n*g^n)=_
    ring
  rw [heq] at h
  obtain ⟨hm,hs⟩ := residue_criterion _ ((hu.mul (hg.pow n)).mul hw) _ h
  have hm' : Even m := by
    obtain ⟨k,hk⟩ := hm
    exact ⟨m/2,by omega⟩
  let b : Bool := decide (HMod.hMod n 2=1)
  let j : LocalOrder := if b then g else 1
  have hc : g^n=j*(g^(n/2))^2 := by
    rcases Nat.mod_two_eq_zero_or_one n with h0|h1
    · have hb : b=false := by simp [b,h0]
      simp only [j,hb,Bool.false_eq_true,ite_false,one_mul,←pow_mul]
      congr 1
      omega
    · have hb : b=true := by simp [b,h1]
      simp only [j,hb,ite_true,←pow_mul,←pow_succ']
      congr 1
      omega
  rw [hc,show u*(j*(g^(n/2))^2)*w=u*j*w*(g^(n/2))^2 by ring] at hs
  have hk := (IsSquare.of_mul_right (pow_ne_zero _ (pow_ne_zero _ hg.ne_zero))
    hs (IsSquare.sq _)).map redFour
  rw [map_mul,map_mul,show redFour w=redScalar a from redFour_base _] at hk
  have hh : IsSquare
      (redFour u*(if b then redFour eta else 1)*redScalar a) := by
    cases hb:b
    · simpa only [j,hb,Bool.false_eq_true,ite_false,map_one] using hk
    · have hk' := hk.mul (IsSquare.sq (redFour eta))
      have e : redFour g*redFour eta=1 := by simpa only [map_mul,map_one] using congrArg redFour hge
      simp only [j,hb,ite_true] at hk' ⊢
      rw [show redFour u*redFour g*redScalar a*(redFour eta)^2=
        redFour u*(redFour g*redFour eta)*redFour eta*redScalar a by ring,e,mul_one] at hk'
      exact hk'
  refine ⟨hm',b,?_⟩
  rcases scalar_sign a with ha|ha
  · exact ⟨false,by simpa only [ha,Bool.false_eq_true,ite_false] using hh⟩
  · exact ⟨true,by simpa only [ha,ite_true] using hh⟩

structure Witness (m : ℕ) (r : Row) (x : LocalField) : Prop where
  factored : ∃ u : LocalOrder, IsUnit u ∧ redFour u=value resGen r ∧
    x=algebraMap LocalOrder LocalField (u*pi^m)

theorem Witness.ne_zero {m : ℕ} {r : Row} {x : LocalField} (h : Witness m r x) : x≠0 := by
  obtain ⟨u,hu,_,rfl⟩ := h.factored
  exact (map_ne_zero_iff _ (IsFractionRing.injective LocalOrder LocalField)).mpr
    (mul_ne_zero hu.ne_zero (pow_ne_zero _ pi_prime.ne_zero))

theorem Witness.mul {m n : ℕ} {r s : Row} {x y : LocalField}
    (hx : Witness m r x) (hy : Witness n s y) : Witness (m+n) (mulResidue r s) (x*y) := by
  obtain ⟨u,hu,heu,rfl⟩ := hx.factored
  obtain ⟨v,hv,hev,rfl⟩ := hy.factored
  refine ⟨u*v,hu.mul hv,?_,?_⟩
  · rw [map_mul,heu,hev,value_mulResidue resGen_eq]
  · rw [←map_mul,pow_add]
    congr 1
    ring

theorem Witness.choose {m : ℕ} {r : Row} {x : LocalField} (hx : Witness m r x) (b : Bool) :
    Witness (if b then m else 0) (includeRow b r) (if b then x else 1) := by
  cases b
  · refine ⟨1,isUnit_one,?_,?_⟩
    · simp [includeRow,value_scalar]
    · simp
  · exact hx

theorem correct_residue (n : Fin 64) (b c : Bool) :
    value resGen (scalarCorrection n b c)=
      value resGen (selected n)*(if b then redFour eta else 1)*(if c then (3:ModFour) else 1) := by
  cases b <;> cases c <;>
    simp only [scalarCorrection,value_mulResidue resGen_eq,includeRow,ite_true,Bool.false_eq_true,ite_false,value_rem,
    eta,redFour_value,value_scalar,Int.cast_ofNat,Int.cast_one]

theorem witness_tail_even (n : Fin 64) (m : ℕ) (x : LocalField)
    (hx : Witness m (selected n) x) (hs : LocalScalarSquare x) : Even m ∧ n=0 := by
  obtain ⟨u,hu,he,rfl⟩ := hx.factored
  obtain ⟨hm,b,c,hb⟩ := strip_to_four _ hu m hs
  rw [he,←correct_residue] at hb
  exact ⟨hm,actual_square_obstruction n b c hb⟩

end
end FctCubeSeven.C9.Dyadic

end

section

/-! The seven data rows normalize actual elements of the completion.
All margins are tracked in the original integral power order. -/
namespace FctCubeSeven.C9.Dyadic

open Polynomial C5.Octic C5.Octic.Row IsDiscreteValuationRing
noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance : Fact (1 < (4:ℕ)) := ⟨by decide⟩

private theorem local_mod_nontrivial : (0:ModFour)≠1 := by
  let mp := AdjoinRoot.of resPoly
  have hm : resPoly.Monic := Smooth.form_monic _ _
  have hd : resPoly.natDegree=8 := Smooth.form_degree _ _
  have hinj := AdjoinRoot.of.injective_of_monic_of_degree_pos hm
    (Polynomial.natDegree_pos_iff_degree_pos.mp (by rw [hd];decide))
  intro h
  exact (by decide : (0:ZMod 4)≠1) (hinj (by simpa only [map_zero,map_one] using h))

private theorem units_from_four {u : LocalOrder} (h : IsUnit (redFour u)) : IsUnit u := by
  have : Nontrivial ModFour := ⟨⟨0,1,local_mod_nontrivial⟩⟩
  have hn : u≠0 := by
    intro h0
    rw [h0,map_zero] at h
    exact h.ne_zero rfl
  obtain ⟨n,v,rfl⟩ := eq_unit_mul_pow_irreducible hn pi_prime.irreducible
  cases n with
  | zero => simpa using v.isUnit
  | succ n =>
    have hpi : IsUnit (redFour pi) := isUnit_of_dvd_unit
      (map_dvd redFour (dvd_mul_of_dvd_right (dvd_pow_self pi (Nat.succ_ne_zero n)) _)) h
    have hg : IsUnit (↑eta_unit.unit⁻¹ : LocalOrder) := Units.isUnit _
    have h2 : IsUnit (redFour ((pi^4 * (↑eta_unit.unit⁻¹ : LocalOrder))^2)) := by
      rw [map_pow,map_mul,map_pow]
      exact ((hpi.pow _).mul (hg.map redFour)).pow _
    rw [two_factor,map_pow,map_ofNat,show (2:ModFour)^2=4 by norm_num,four_zero] at h2
    exact (h2.ne_zero rfl).elim

private def globalInverse (i : Fin 4) : Row :=
  ![⟨0,0,2,3,2,0,2,3⟩,⟨3,2,1,3,3,2,2,2⟩,⟨1,3,3,0,3,3,3,3⟩,⟨3,1,0,0,2,0,3,2⟩] i

private def testInverse (i : Fin 3) : Row :=
  ![⟨0,3,0,3,1,0,0,1⟩,⟨2,1,2,3,3,0,0,3⟩,⟨2,3,3,3,1,1,2,1⟩] i

private theorem globalRow_unit (i : Fin 4) : IsUnit (value resGen (globalRow i)) := by
  have h : mulResidue (globalRow i) (globalInverse i)=scalar 1 := by
    apply matched
    fin_cases i <;> decide +kernel
  apply IsUnit.of_mul_eq_one (b:=value resGen (globalInverse i))
  rw [←value_mulResidue resGen_eq,h,value_scalar,Int.cast_one]

private theorem testRow_unit (i : Fin 3) : IsUnit (value resGen (testRows i)) := by
  have h : mulResidue (testRows i) (testInverse i)=scalar 1 := by
    apply matched
    fin_cases i <;> decide +kernel
  apply IsUnit.of_mul_eq_one (b:=value resGen (testInverse i))
  rw [←value_mulResidue resGen_eq,h,value_scalar,Int.cast_one]

private theorem oddUnit (a : ℤ) (ha : ¬(2:ℤ)∣a) : IsUnit (a:ℤ_[2]) := by
  apply PadicInt.isUnit_iff.mpr
  exact le_antisymm (PadicInt.norm_le_one _)
    (le_of_not_gt (mt (PadicInt.norm_int_lt_one_iff_dvd a).mp ha))

private theorem same_remainders (a b : Row) (M : ℕ) (h : rem a M=rem b M) :
    ∃ v : LocalOrder, value gen a=value gen b+(M:LocalOrder)*v := by
  refine ⟨value gen (quotient a M)-value gen (quotient b M),?_⟩
  have ha := value_quot gen M a
  have hb := value_quot gen M b
  rw [h] at ha
  linear_combination ha-hb

theorem normalize {a r k d : ℕ} (hk : a+r=4*k) (N : LocalOrder) (D : ℤ)
    (Du : ℤ_[2]ˣ)
    (hd : (D:LocalOrder)=algebraMap ℤ_[2] LocalOrder (Du:ℤ_[2])*2^d)
    (U : Row) (hU : IsUnit (value resGen U))
    (h : ∃ v : LocalOrder,
      N*pi^r=(D:LocalOrder)*(2*eta)^k*value gen U+2^(d+k+2)*v) :
    Witness a U (algebraMap LocalOrder LocalField N/(D:LocalField)) := by
  obtain ⟨v,hv⟩ := h
  obtain ⟨w,hw⟩ := (Du.isUnit.map (algebraMap ℤ_[2] LocalOrder)).mul (eta_unit.pow k)
  let u : LocalOrder := value gen U+4*(↑w⁻¹ : LocalOrder)*v
  have hu4 : redFour u=value resGen U := by
    simp only [u,map_add,redFour_value,map_mul,map_ofNat,four_zero,zero_mul,add_zero]
  have hu := units_from_four (hu4.symm ▸ hU)
  have hD : (D:LocalOrder)≠0 := by
    rw [hd]
    exact mul_ne_zero (Du.isUnit.map (algebraMap ℤ_[2] LocalOrder)).ne_zero (pow_ne_zero _ (by norm_num))
  have hd' : (D:LocalField)≠0 := by
    simpa only [map_intCast] using (map_ne_zero_iff _ (IsFractionRing.injective LocalOrder LocalField)).mpr hD
  have hram : pi^(a+r)=(2*eta)^k := by rw [hk,pow_mul,pi_ram]
  have hwp : (D:LocalOrder)*pi^(a+r)=2^(d+k)*(w:LocalOrder) := by
    rw [hd,hram,mul_pow,pow_add,hw]
    ring
  have hw1 : (w:LocalOrder)*(↑w⁻¹:LocalOrder)=1 := by
    rw [←Units.val_mul,mul_inv_cancel] <;> rfl
  have hmul : (D:LocalOrder)*pi^(a+r)*(4*(↑w⁻¹:LocalOrder)*v)=2^(d+k+2)*v := by
    rw [hwp,pow_add _ (d+k) 2,show (2:LocalOrder)^2=4 by norm_num]
    linear_combination 4*2^(d+k)*v*hw1
  have hA : N*pi^r=(D:LocalOrder)*pi^(a+r)*u := by
    unfold u; rw [mul_add,hmul,hram]
    exact hv
  have hB : N=(D:LocalOrder)*(u*pi^a) := by
    apply mul_right_cancel₀ (pow_ne_zero r pi_prime.ne_zero)
    rw [hA,pow_add]
    ring
  refine ⟨u,hu,hu4,(div_eq_iff hd').mpr ?_⟩
  conv_lhs => rw [hB]
  rw [map_mul,map_intCast,mul_comm]

theorem global_num_witness (i : Fin 4) :
    Witness (globalOrd i) (globalRow i)
      (value uniformRoot (globalNum i)/(globalDen i:LocalField)) := by
  have hU := globalRow_unit i
  obtain ⟨Du,hDu⟩ := oddUnit (globalOdd i) (globalOdd_unit i)
  have he : (globalDen i:LocalOrder)=algebraMap ℤ_[2] LocalOrder (Du:ℤ_[2])*2^1 := by
    rw [globalDen_twos,hDu,map_intCast,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,mul_comm]
  have h := same_remainders _ _ _ (global_rows i)
  obtain ⟨v,hv⟩ := h
  simp only [Smooth.product_value gen_eq,value_powerRow gen_eq,value_parameter,
    value_scaleRow,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat] at hv
  have hh : ∃ v : LocalOrder,
      value gen (globalNum i)*pi^globalRem i=
        (globalDen i:LocalOrder)*(2*eta)^globalK i*value gen (globalRow i)+2^(1+globalK i+2)*v := by
    refine ⟨v,?_⟩
    unfold pi eta
    rw [mul_pow]
    convert hv using 1 <;> ring
  have proof := normalize (d:=1) (local_exponents_global i) (value gen (globalNum i))
    (globalDen i) Du he _ hU hh
  simpa only [value_map,uniformRoot] using proof

def zLocal (i : Fin 3) (w : ℤ_[2]) : LocalOrder :=
  (seed i:LocalOrder)+((stride i:LocalOrder)*2^30)*algebraMap ℤ_[2] LocalOrder w

def contact (i : Fin 3) (w : ℤ_[2]) : LocalOrder :=
  chartCub gen ![(chartX i:LocalOrder),(chartY i:LocalOrder),zLocal i w]*
    chartCub gen ![1,1,0]

private theorem base_cubic {A : Type} [CommRing A] (t : A) :
    chartCub t ![1,1,0]=value t (contactRow chartN 1 1 0) := by
  rw [value_contactRow,Int.cast_one,Int.cast_zero]
  rfl

private theorem seed_contact (i : Fin 3) :
    value gen (testNum i)=
      chartCub gen ![(chartX i:LocalOrder),(chartY i:LocalOrder),(seed i:LocalOrder)]*
        chartCub gen ![1,1,0] := by
  rw [testNum,Smooth.product_value gen_eq,value_contactRow,base_cubic]
  rfl

private theorem cub_image {A B : Type} [CommRing A] [CommRing B] (f : A→+*B)
    (t x y z : A) :
    f (chartCub t ![x,y,z])=chartCub (f t) ![f x,f y,f z] := by
  change f (ChartForm.val (value t) chartN x y z) =
    ChartForm.val (value (f t)) chartN (f x) (f y) (f z)
  simp only [ChartForm.val,map_add,map_mul,map_pow,value_map]

private theorem contact_precision (i : Fin 3) (w : ℤ_[2]) :
    ∃ v : LocalOrder, contact i w=value gen (testNum i)+(2:LocalOrder)^30*v := by
  let I : Ideal LocalOrder := Ideal.span {(2:LocalOrder)^30}
  let f := Ideal.Quotient.mk I
  have hz0 : f ((2:LocalOrder)^30)=0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp [I]))
  have hz : f (zLocal i w)=f (seed i:LocalOrder) := by
    simp only [zLocal,map_add,map_mul,hz0,mul_zero,zero_mul,add_zero]
  have he : f (contact i w)=f (value gen (testNum i)) := by
    simp only [contact,seed_contact,map_mul,cub_image,hz]
  have hh : contact i w-value gen (testNum i)∈I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change f (contact i w-value gen (testNum i))=0
    rw [map_sub,he,sub_self]
  obtain ⟨v,hv⟩ := (Ideal.mem_span_singleton.mp hh)
  exact ⟨v,(sub_eq_iff_eq_add.mp hv).trans (add_comm _ _)⟩

theorem test_contact_witness (i : Fin 3) (w : ℤ_[2]) :
    Witness (testOrd i) (testRows i) (algebraMap LocalOrder LocalField (contact i w)) := by
  have hh := same_remainders _ _ _ (test_rows i)
  obtain ⟨v,hv⟩ := hh
  simp only [Smooth.product_value gen_eq,value_powerRow gen_eq,value_parameter,
    value_scaleRow,Int.cast_pow,Int.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat] at hv
  have ht : value gen (testNum i)*pi^testRem i=
      (2*eta)^testK i*value gen (testRows i)+2^(testK i+2)*v := by
    unfold pi eta
    rw [mul_pow]
    convert hv using 1 <;> ring
  have hk : testK i+2≤30 := by fin_cases i <;> decide
  obtain ⟨c,hc⟩ := pow_dvd_pow (2:LocalOrder) hk
  obtain ⟨e,he⟩ := contact_precision i w
  have hp : ∃ u : LocalOrder, contact i w*pi^testRem i=
      (1:LocalOrder)*(2*eta)^testK i*value gen (testRows i)+2^(0+testK i+2)*u := by
    refine ⟨v+c*e*pi^testRem i,?_⟩
    rw [he,add_mul,ht,hc,zero_add,one_mul]
    ring
  have h := normalize (d:=0) (local_exponents_test i) (contact i w) 1 1
    (by simp) _ (testRow_unit i) (by simpa only [Int.cast_one] using hp)
  simpa only [Int.cast_one,div_one] using h

end
end FctCubeSeven.C9.Dyadic

end
