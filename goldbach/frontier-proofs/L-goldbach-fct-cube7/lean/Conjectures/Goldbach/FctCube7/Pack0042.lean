import Conjectures.Goldbach.FctCube7.Pack0041
import Conjectures.Goldbach.FctCube7.C8DyadicScalar
import Conjectures.Goldbach.FctCube7.Pack0030
import Conjectures.Goldbach.FctCube7.Pack0029
import Conjectures.Goldbach.FctCube7.Pack0031

section

/-! The seven data rows normalize actual elements of the completion.
All margins are tracked in the original integral power order. -/
namespace FctCubeSeven.C8.Dyadic

open Polynomial C5.Octic C5.Octic.Row KleinTensor IsDiscreteValuationRing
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
  ![⟨1,0,1,3,2,3,3,3⟩,⟨0,2,0,0,1,3,2,0⟩,⟨1,3,0,2,1,0,3,1⟩,⟨3,0,1,0,1,0,1,1⟩] i

private def testInverse (i : Fin 3) : Row :=
  ![⟨1,0,1,1,0,2,2,3⟩,⟨0,0,0,2,0,0,1,0⟩,⟨1,1,0,2,2,3,0,1⟩] i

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
    unfold u
    rw [mul_add,hmul,hram]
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
  have he : (globalDen i:LocalOrder)=algebraMap ℤ_[2] LocalOrder (Du:ℤ_[2])*2^3 := by
    rw [globalDen_twos,hDu,map_intCast,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,mul_comm]
  have h := same_remainders _ _ _ (global_rows i)
  obtain ⟨v,hv⟩ := h
  simp only [Smooth.product_value gen_eq,value_powerRow gen_eq,value_parameter,
    value_scaleRow,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat] at hv
  have hh : ∃ v : LocalOrder,
      value gen (globalNum i)*pi^globalRem i=
        (globalDen i:LocalOrder)*(2*eta)^globalK i*value gen (globalRow i)+2^(3+globalK i+2)*v := by
    refine ⟨v,?_⟩
    unfold pi eta
    rw [mul_pow]
    convert hv using 1 <;> ring
  have proof := normalize (d:=3) (local_exponents_global i) (value gen (globalNum i))
    (globalDen i) Du he _ hU hh
  simpa only [value_map,uniformRoot] using proof

def zLocal (i : Fin 3) (w : ℤ_[2]) : LocalOrder :=
  (seed i:LocalOrder)+((stride i:LocalOrder)*2^40)*algebraMap ℤ_[2] LocalOrder w

def evalCubic {A : Type} [CommRing A] (t x y z : A) : A :=
  liftedCubic.val (value t) x y z

def contact (i : Fin 3) (w : ℤ_[2]) : LocalOrder :=
  evalCubic gen (chartX i:LocalOrder) (chartY i:LocalOrder) (zLocal i w)*
    evalCubic gen 2 (-1) 0

private theorem seed_contact (i : Fin 3) :
    value gen (testNum i)=
      evalCubic gen (chartX i:LocalOrder) (chartY i:LocalOrder) (seed i:LocalOrder)*
        evalCubic gen 2 (-1) 0 := by
  rw [testNum,Smooth.product_value gen_eq,value_contactRow,baseNum,value_contactRow]
  simp only [evalCubic,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero]

theorem cub_image {A B : Type} [CommRing A] [CommRing B] (f : A→+*B)
    (t x y z : A) :
    f (evalCubic t x y z)=evalCubic (f t) (f x) (f y) (f z) := by
  simp only [evalCubic,Form3.val,map_add,map_mul,map_pow,value_map]

theorem evalCubic_scale (x y z : LocalField) :
    evalCubic uniformRoot x y z =
      (rootDen:LocalField)^7 * record8.cub originalRoot ![x,y,z] := by
  change liftedCubic.val (value uniformRoot) x y z =
    (rootDen:LocalField)^7 * Form3.val (value originalRoot) record8.N x y z
  rw [liftedCubic,Form3.map_val]
  simp only [Form3.val,scaled_value]
  ring

theorem map_contact_cub {A B : Type} [CommRing A] [CommRing B] (f : A→+*B)
    (t x y z : A) :
    f (record8.cub t ![x,y,z])=record8.cub (f t) ![f x,f y,f z] := by
  change f (Form3.val (value t) record8.N x y z) =
    Form3.val (value (f t)) record8.N (f x) (f y) (f z)
  simp only [Form3.val,map_add,map_mul,map_pow,value_map]

private theorem contact_precision (i : Fin 3) (w : ℤ_[2]) :
    ∃ v : LocalOrder, contact i w=value gen (testNum i)+(2:LocalOrder)^40*v := by
  let I : Ideal LocalOrder := Ideal.span {(2:LocalOrder)^40}
  let f := Ideal.Quotient.mk I
  have hz0 : f ((2:LocalOrder)^40)=0 :=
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
  have hk : testK i+2≤40 := by fin_cases i <;> decide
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
end FctCubeSeven.C8.Dyadic

end

section

/-! Three invariant local degree-zero sources for the actual C8 frame.
The contact-ratio formula is kept separate from integral normalization. -/
namespace FctCubeSeven.C8.Dyadic

open Matrix Octic Octic.Pull NumberField Cyclic.Special KleinDiv.Fibre KleinTensor
open GridFrames C5.Realization
open scoped Classical
noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

variable {K k L : Type} [Field K] [NumberField K] [Field k] [CharZero k] [IsAlgClosed k]
    [Field L] [CharZero L] [Algebra ℚ_[2] L] [IsAlgClosed L]
    {θ : 𝓞 K} {ζ : k} {φ : k→ₐ[ℚ]L}

def sourceX (i : Fin 3) (w : ℤ_[2]) : Pull.V L :=
  ![(chartX i:L),(chartY i:L),(seed i:L)+((stride i:L)*2^40)*algebraMap ℚ_[2] L (w:ℚ_[2])]

def sourceBase : Pull.V L := Pull.incl record8.anchor

private theorem sourceBase_vector : (sourceBase : Pull.V L)=![2,-1,0] := by
  funext i
  fin_cases i <;> norm_num [sourceBase,Pull.incl,Entry.anchor,KleinTensor.embed,record8]

def chartOK (i : Fin 3) (w : ℤ_[2]) : Prop :=
  curve (chartX i:ℤ_[2]) (chartY i:ℤ_[2]) ((seed i:ℤ_[2])+((stride i:ℤ_[2])*2^40)*w)=0

theorem exists_chart (i : Fin 3) : ∃ w : ℤ_[2], chartOK i w := point_near i

private theorem form_source (i : Fin 3) (w : ℤ_[2]) (hw : chartOK i w) :
    curve ((sourceX (L:=L) i w) 0) ((sourceX (L:=L) i w) 1) ((sourceX (L:=L) i w) 2)=0 := by
  let f := (algebraMap ℚ_[2] L).comp (algebraMap ℤ_[2] ℚ_[2])
  unfold chartOK at hw
  have h := congrArg f hw
  have hwf : f w=algebraMap ℚ_[2] L (w:ℚ_[2]) := rfl
  change curve (chartX i:L) (chartY i:L)
    ((seed i:L)+((stride i:L)*2^40)*algebraMap ℚ_[2] L (w:ℚ_[2]))=0
  simpa only [curve,map_add,map_sub,map_mul,map_pow,map_intCast,map_ofNat,
    map_neg,map_zero,hwf] using h

private theorem fixed_sourceX (g : Gal(L/ℚ_[2])) (i : Fin 3) (w : ℤ_[2]) :
    restrictionQ g ∘ sourceX (L:=L) i w=sourceX i w := by
  have hw : restrictionQ g (algebraMap ℚ_[2] L (w:ℚ_[2])) =
      algebraMap ℚ_[2] L (w:ℚ_[2]) := g.commutes _
  have htwo : restrictionQ g (2:L)=2 := map_ofNat _ _
  funext j
  fin_cases j <;> simp [sourceX,hw,htwo]

def divisorAt (m : C8Pair θ ζ φ) (i : Fin 3) (w : ℤ_[2]) : Divisor L :=
  relativeSource (m.N.map φ) (sourceX i w) sourceBase

theorem local_source (m : C8Pair θ ζ φ) (hz : IsPrimitiveRoot ζ 7)
    (i : Fin 3) (w : ℤ_[2]) (hi : chartOK i w) :
    let D := divisorAt m i w
    Away D ∧ weight D=0 ∧
      (∀ g : Gal(L/ℚ_[2]), push (Cyclic.Passport.move (m.N.map φ) (restrictionQ g)) D=D) ∧
      (∀ s : K→ₐ[ℚ]L, record8.cub (s (θ:K)) (sourceX i w)≠0 ∧
        record8.cub (s (θ:K)) sourceBase≠0) ∧
      ∀ s t : K→ₐ[ℚ]L, s≠t →
        dpair (φ ζ) (m.loc s) (m.loc t) D=
          (record8.cub (t (θ:K)) (sourceX i w)/record8.cub (t (θ:K)) sourceBase)/
            (record8.cub (s (θ:K)) (sourceX i w)/record8.cub (s (θ:K)) sourceBase) := by
  let N := m.N.map φ
  let X := sourceX (L:=L) i w
  let Y := sourceBase (L:=L)
  have hN : record8.Represents (φ m.t) N := m.localRep
  have hreg : record8.Registered 7 := record8_registered
  have hη := hz.map_of_injective φ.injective
  have hh : curve (X 0) (X 1) (X 2)=0 := form_source i w hi
  have hX : record8.form X=0 := (curve_agrees X).trans hh
  have hY : record8.form Y=0 := by
    change record8.form (Pull.incl record8.anchor : Pull.V L)=0
    rw [record8.form_eq,hreg.agrees,hreg.on_curve,Rat.cast_zero]
  have hXH : Pull.H (N *ᵥ X)≠0 := away_at hN i (z:=X 2) hh
  have hYH : Pull.H (N *ᵥ Y)≠0 := (hN.above hreg).six
  have hXS : record8.scale X≠0 := scale_at i (z:=X 2) hh
  have hYS : record8.scale Y≠0 := by
    have e : record8.scale Y=((record8.scale record8.anchor:ℚ):L) := by
      simp only [Y,sourceBase,KleinTensor.Entry.scale,Form3.val,Pull.incl]
      push_cast
      rfl
    rw [e]
    exact_mod_cast record8_scale_anchor
  have hc (s : K→ₐ[ℚ]L) : record8.cub (s (θ:K)) X≠0 ∧ record8.cub (s (θ:K)) Y≠0 :=
    ⟨cub_nonzero (m.localLabels s) hX hXH hXS,cub_nonzero (m.localLabels s) hY hYH hYS⟩
  refine ⟨?_,source_weight N X Y,?_,hc,?_⟩
  · intro v hv
    change v∈relativeSource N X Y at hv
    simp only [relativeSource,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl
    · exact ⟨(hN.quartic X).trans hX,hXH⟩
    · exact ⟨(hN.quartic Y).trans hY,hYH⟩
  · intro g
    have h1 : restrictionQ g ∘ X=X := fixed_sourceX g i w
    have h2 : restrictionQ g ∘ Y=Y := by
      funext j
      exact map_ratCast (restrictionQ g) _
    change push (Cyclic.Passport.move N (restrictionQ g)) (relativeSource N X Y)=relativeSource N X Y
    simp [relativeSource,push,Cyclic.Passport.move_vec _ hN.unit,h1,h2]
  intro s t hst
  exact sourceContact hη (m.loc.injective.ne hst) hN (m.localLabels s)
    (m.localLabels t) hreg record8_scale_anchor X Y hX hY hXH hYH hXS hYS

def cubStart : LocalField := evalCubic uniformRoot 2 (-1) 0

def cubEnd (i : Fin 3) (w : ℤ_[2]) : LocalField :=
  evalCubic uniformRoot (chartX i:LocalField) (chartY i:LocalField)
    ((seed i:LocalField)+((stride i:LocalField)*2^40)*algebraMap ℚ_[2] LocalField (w:ℚ_[2]))

def quotientContact (i : Fin 3) (w : ℤ_[2]) : LocalField :=
  cubEnd i w/cubStart

theorem contact_product (i : Fin 3) (w : ℤ_[2]) :
    algebraMap LocalOrder LocalField (contact i w)=cubEnd i w*cubStart := by
  have ht : algebraMap LocalOrder LocalField (algebraMap ℤ_[2] LocalOrder w)=
      algebraMap ℚ_[2] LocalField (w:ℚ_[2]) := by
    rw [←IsScalarTower.algebraMap_apply ℤ_[2] LocalOrder LocalField,
      IsScalarTower.algebraMap_apply ℤ_[2] ℚ_[2] LocalField] <;> rfl
  simp only [contact,cubEnd,cubStart,zLocal,cub_image,map_mul,map_pow,
    map_add,map_ofNat,map_zero,map_one,map_neg,map_intCast,uniformRoot,ht]

theorem cubStart_ne_zero : cubStart≠0 := by
  intro hz
  have hh := test_contact_witness 0 0
  rw [contact_product,hz,mul_zero] at hh
  exact hh.ne_zero rfl

theorem quotient_ne_zero (i : Fin 3) (w : ℤ_[2]) : quotientContact i w≠0 := by
  have hh := (test_contact_witness i w).ne_zero
  rw [contact_product] at hh
  exact div_ne_zero (fun h => hh (by rw [h,zero_mul])) cubStart_ne_zero

theorem ratio_of_exact_cubic (i : Fin 3) (w : ℤ_[2]) :
    quotientContact i w*cubStart^2=algebraMap LocalOrder LocalField (contact i w) := by
  rw [quotientContact,contact_product,sq,←mul_assoc,div_mul_cancel₀ _ cubStart_ne_zero]

theorem image_quotient (σ : LocalField →ₐ[ℚ_[2]] L) (i : Fin 3) (w : ℤ_[2]) :
    σ (quotientContact i w)=record8.cub (σ originalRoot) (sourceX i w)/
      record8.cub (σ originalRoot) sourceBase := by
  have e := sourceBase_vector (L:=L)
  rw [e]
  rw [quotientContact,cubEnd,cubStart,evalCubic_scale,evalCubic_scale,
    mul_div_mul_left _ _ (pow_ne_zero _ den_ne)]
  have hv (x y z : LocalField) : σ (record8.cub originalRoot ![x,y,z])=
      record8.cub (σ originalRoot) ![σ x,σ y,σ z] :=
    map_contact_cub σ.toRingHom originalRoot x y z
  rw [map_div₀,hv,hv]
  simp only [sourceX,map_mul,map_pow,map_add,map_ofNat,map_zero,map_one,map_neg,map_intCast,AlgHom.commutes]

end
end FctCubeSeven.C8.Dyadic

end
