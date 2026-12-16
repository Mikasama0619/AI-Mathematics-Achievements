import Conjectures.Goldbach.FctCube7.Pack0019
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Positivity

/-! The original integral power order at two is already a DVR for C7.
The quotient by the quadratic parameter has exactly the four usual
residues. We do not assume a completion, prime decomposition or rank. -/
namespace FctCubeSeven.C7.Dyadic

open Polynomial C5.Octic.Row IsLocalRing
open scoped Classical IntermediateField

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

def octicPoly : ℤ_[2][X] := X^8-value X octic

private theorem octic_monic : octicPoly.Monic := by
  unfold octicPoly octic Smooth.original value
  norm_num
  monicity!

theorem octic_degree : octicPoly.natDegree = 8 := by
  unfold octicPoly octic Smooth.original value
  norm_num
  compute_degree!

abbrev LocalOrder := AdjoinRoot octicPoly

def gen : LocalOrder := AdjoinRoot.root octicPoly

theorem gen_eq : gen^8=value gen octic := by
  have h := AdjoinRoot.mk_self (f:=octicPoly)
  change AdjoinRoot.mk octicPoly (X^8-value X octic)=0 at h
  rw [map_sub,map_pow,AdjoinRoot.mk_X,value_map,AdjoinRoot.mk_X,sub_eq_zero] at h
  exact h

instance : Module.Free ℤ_[2] LocalOrder := octic_monic.free_adjoinRoot
instance : Module.Finite ℤ_[2] LocalOrder := octic_monic.finite_adjoinRoot

private theorem order_injective : Function.Injective (algebraMap ℤ_[2] LocalOrder) :=
  AdjoinRoot.of.injective_of_monic_of_degree_pos octic_monic
    (Polynomial.natDegree_pos_iff_degree_pos.mp (by rw [octic_degree];decide))

instance : CharZero LocalOrder := charZero_of_injective_ringHom order_injective

def pi : LocalOrder := gen^2+gen+1
def eta : LocalOrder := value gen etaRow
def cut : Ideal LocalOrder := Ideal.span {pi}
abbrev Residue := LocalOrder ⧸ cut
def reduce : LocalOrder →+* Residue := Ideal.Quotient.mk cut
def tau : Residue := reduce gen
def baseRed : ℤ_[2] →+* Residue := reduce.comp (algebraMap ℤ_[2] LocalOrder)

theorem pi_ram : pi^4=2*eta := ramification gen_eq

theorem tau_relation : tau^2+tau+1=0 := by
  have h : reduce pi=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp [cut]))
  simpa only [tau,pi,map_pow,map_add,map_one] using h

private theorem remainder_identity :
    gen^8-value gen octic =
      pi*(295+19*gen-118*gen^2-83*gen^3-16*gen^4+gen^5+gen^6)+234*(1+gen) := by
  change gen^8-value gen (⟨-529,-548,-196,182,217,98,14,-2⟩ : C5.Octic.Row) = _
  simp only [value,pi,Int.cast_neg,Int.cast_ofNat]
  ring

private theorem eta_identity :
    eta=pi*(-147-8*gen+62*gen^2+45*gen^3+11*gen^4+gen^5)-117*(1+gen) := by
  simp only [eta,etaRow,value,pi,Int.cast_neg,Int.cast_ofNat]
  ring

private theorem odd117 : IsUnit (117 : ℤ_[2]) := by
  apply PadicInt.isUnit_iff.mpr
  refine le_antisymm (PadicInt.norm_le_one _) (le_of_not_gt ?_)
  have h : ¬(2:ℤ)∣117 := by decide
  simpa only [Int.cast_ofNat] using
    (mt (PadicInt.norm_int_lt_one_iff_dvd (117:ℤ)).mp h)

private theorem one_plus_tau_unit : IsUnit (1+tau) := by
  apply IsUnit.of_mul_eq_one (b:=-tau)
  linear_combination -tau_relation

theorem two_in_residue : (2:Residue)=0 := by
  have h := remainder_identity
  rw [gen_eq,sub_self] at h
  have hm := congrArg reduce h
  have hp : reduce pi=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp [cut]))
  simp only [map_zero,map_add,map_mul,map_sub,map_pow,map_ofNat,map_one,hp,zero_mul,zero_add,
    tau] at hm
  have h234 : (234:Residue)=0 :=
    one_plus_tau_unit.mul_left_injective (by simpa only [tau,zero_mul] using hm.symm)
  have hu : IsUnit (117:Residue) := by
    simpa only [baseRed,RingHom.comp_apply,map_ofNat] using odd117.map baseRed
  apply hu.mul_left_injective
  change (2:Residue)*117=(0:Residue)*117
  rw [zero_mul,show (2:Residue)*117=234 by norm_num]
  exact h234

private theorem padic_residue (a : ℤ_[2]) : baseRed a=0 ∨ baseRed a=1 := by
  let n := PadicInt.zmodRepr a
  have hc := (PadicInt.zmodRepr_spec a).2
  rw [PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton] at hc
  obtain ⟨c,hc⟩ := hc
  have he := congrArg baseRed hc
  change baseRed (a-(n:ℤ_[2]))=baseRed ((2:ℤ_[2])*c) at he
  rw [map_sub,map_mul,map_ofNat,two_in_residue,zero_mul,sub_eq_zero] at he
  have hn : n<2 := (PadicInt.zmodRepr_spec a).1
  have ho : n=0 ∨ n=1 := by omega
  rcases ho with h|h
  · left; simpa only [h,Nat.cast_zero,map_zero] using he
  · right; simpa only [h,Nat.cast_one,map_one] using he

private theorem powers_linear (n : ℕ) :
    ∃ a b : ℤ_[2], tau^n=baseRed a+baseRed b*tau := by
  induction n with
  | zero => exact ⟨1,0,by simp [baseRed]⟩
  | succ n ih =>
    obtain ⟨a,b,h⟩ := ih
    refine ⟨-b,a-b,?_⟩
    rw [pow_succ,h,map_neg,map_sub]
    linear_combination (baseRed b)*tau_relation

private theorem residue_linear (x : LocalOrder) :
    ∃ a b : ℤ_[2], reduce x=baseRed a+baseRed b*tau := by
  obtain ⟨p,rfl⟩ := (AdjoinRoot.mk_surjective (g:=octicPoly)) x
  induction p using Polynomial.induction_on' with
  | add u v hu hv =>
    obtain ⟨a,b,ha⟩ := hu
    obtain ⟨c,d,hc⟩ := hv
    refine ⟨a+c,b+d,?_⟩
    rw [map_add,map_add,ha,hc,map_add,map_add]
    ring
  | monomial n a =>
    obtain ⟨b,c,h⟩ := powers_linear n
    refine ⟨a*b,a*c,?_⟩
    rw [←C_mul_X_pow_eq_monomial,map_mul,map_mul,map_pow,AdjoinRoot.mk_X,map_pow]
    change baseRed a*tau^n=_
    rw [h,map_mul,map_mul]
    ring

theorem four_residues (x : LocalOrder) :
    reduce x=0 ∨ reduce x=1 ∨ reduce x=tau ∨ reduce x=1+tau := by
  obtain ⟨a,b,h⟩ := residue_linear x
  rcases padic_residue a with ha|ha <;> rcases padic_residue b with hb|hb <;>
    simp only [h,ha,hb,zero_mul,one_mul,add_zero,zero_add,or_true,true_or]

private theorem max_two (J : Ideal LocalOrder) [J.IsMaximal] : (2:LocalOrder)∈J := by
  have hmax : (J.under ℤ_[2]).IsMaximal := Ideal.isMaximal_under_of_isIntegral_of_isMaximal J
  have hx : (2:ℤ_[2])∈J.under ℤ_[2] := by
    rw [IsLocalRing.eq_maximalIdeal hmax,PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.subset_span (by simp)
  change algebraMap ℤ_[2] LocalOrder 2∈J at hx
  rwa [map_ofNat] at hx

theorem every_maximal (J : Ideal LocalOrder) [hJ : J.IsMaximal] : J=cut := by
  have hπJ : pi∈J := by
    apply hJ.isPrime.mem_of_pow_mem 4
    rw [pi_ram]
    exact J.mul_mem_right _ (max_two J)
  have hj : cut≤J := (Ideal.span_singleton_le_iff_mem _).mpr hπJ
  apply le_antisymm ?_ hj
  intro x hx
  let r := Ideal.Quotient.mk J
  let m := Ideal.Quotient.factor hj
  have rx : r x=0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
  have rπ : r gen^2+r gen+1=0 := by
    have he : r pi=0 := Ideal.Quotient.eq_zero_iff_mem.mpr hπJ
    simpa only [pi,map_pow,map_add,map_one] using he
  have hprod : r gen*(1+r gen)= -1 := by linear_combination rπ
  rcases four_residues x with h|h|h|h
  · exact Ideal.Quotient.eq_zero_iff_mem.mp h
  · have e := congrArg m h
    change Ideal.Quotient.factor hj (Ideal.Quotient.mk cut x)=m 1 at e
    rw [Ideal.Quotient.factor_mk,map_one] at e
    exact False.elim (zero_ne_one (rx.symm.trans e))
  · have e := congrArg m h
    change Ideal.Quotient.factor hj (Ideal.Quotient.mk cut x)=
      Ideal.Quotient.factor hj (Ideal.Quotient.mk cut gen) at e
    rw [Ideal.Quotient.factor_mk,Ideal.Quotient.factor_mk] at e
    have ez : r gen=0 := e.symm.trans rx
    rw [ez,zero_mul] at hprod
    exact False.elim ((neg_ne_zero.mpr one_ne_zero) hprod.symm)
  · have e := congrArg m h
    change Ideal.Quotient.factor hj (Ideal.Quotient.mk cut x)=m (1+reduce gen) at e
    rw [Ideal.Quotient.factor_mk,map_add,map_one] at e
    change r x=1+Ideal.Quotient.factor hj (Ideal.Quotient.mk cut gen) at e
    rw [Ideal.Quotient.factor_mk] at e
    have ez : 1+r gen=0 := e.symm.trans rx
    rw [ez,mul_zero] at hprod
    exact False.elim ((neg_ne_zero.mpr one_ne_zero) hprod.symm)

instance : IsLocalRing LocalOrder :=
  IsLocalRing.of_unique_max_ideal (by
    obtain ⟨J,hJ⟩ := Ideal.exists_maximal LocalOrder
    letI := hJ
    exact ⟨J,hJ,fun I hI => by
      letI := hI
      exact (every_maximal I).trans (every_maximal J).symm⟩)

theorem maximal_eq : maximalIdeal LocalOrder=cut := every_maximal _

theorem eta_unit : IsUnit eta := by
  letI : Nontrivial Residue := Ideal.Quotient.nontrivial_iff.mpr (by
    rw [←maximal_eq]
    exact (IsLocalRing.maximalIdeal.isMaximal LocalOrder).ne_top)
  rw [←IsLocalRing.notMem_maximalIdeal,maximal_eq]
  intro h
  have h0 : reduce eta=0 := Ideal.Quotient.eq_zero_iff_mem.mpr h
  have hp : reduce pi=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp [cut]))
  have h1 := congrArg reduce eta_identity
  simp only [map_sub,map_mul,map_add,map_neg,map_pow,map_ofNat,map_one,hp,zero_mul,zero_sub,
    tau] at h1
  have h117 : IsUnit (117:Residue) := by
    simpa only [baseRed,RingHom.comp_apply,map_ofNat] using odd117.map baseRed
  exact ((h117.mul one_plus_tau_unit).neg.ne_zero) (h1.symm.trans h0)


theorem two_factor : pi^4 * (↑eta_unit.unit⁻¹ : LocalOrder) = 2 := by
  rw [pi_ram,mul_assoc,eta_unit.mul_val_inv,mul_one]

private theorem pi_dvd_two : pi∣(2:LocalOrder) := by
  rw [←two_factor]
  exact dvd_mul_of_dvd_left (dvd_pow_self pi (by decide : (4:ℕ)≠0)) _

private theorem pi_pow_ne_zero (n : ℕ) : pi^n≠0 := by
  intro he
  obtain ⟨w,hw⟩ := pow_dvd_pow_of_dvd pi_dvd_two n
  rw [he,zero_mul] at hw
  have hn : (2:ℕ)^n≠0 := pow_ne_zero n (by decide)
  have ht : (((2:ℕ)^n:ℕ):LocalOrder)≠0 := Nat.cast_ne_zero.mpr hn
  exact ht (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using hw)

theorem valuation_factor {x : LocalOrder} (hx : x≠0) :
    ∃ n : ℕ, Associated (pi^n) x := by
  have hf : FiniteMultiplicity pi x := by
    by_contra h
    apply hx
    have hx' : x ∈ ⨅ n : ℕ, (maximalIdeal LocalOrder)^n := by
      refine Ideal.mem_iInf.mpr fun n => ?_
      rw [maximal_eq,cut,Ideal.span_singleton_pow,Ideal.mem_span_singleton]
      exact FiniteMultiplicity.not_iff_forall.mp h n
    rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (IsLocalRing.maximalIdeal.isMaximal LocalOrder).ne_top,
      Ideal.mem_bot] at hx'
    exact hx'
  let n := multiplicity pi x
  obtain ⟨z,hz⟩ := pow_multiplicity_dvd pi x
  have hu : IsUnit z := by
    rw [←IsLocalRing.notMem_maximalIdeal,maximal_eq,cut,Ideal.mem_span_singleton]
    intro hd
    apply hf.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _)
    rw [pow_succ]
    exact (mul_dvd_mul (dvd_refl (pi^multiplicity pi x)) hd).trans (dvd_of_eq hz.symm)
  exact ⟨n,hu.unit,by rw [hu.unit_spec]; exact hz.symm⟩

instance : NoZeroDivisors LocalOrder := by
  constructor
  intro x y h
  by_contra! hxy
  obtain ⟨m,hm⟩ := valuation_factor hxy.1
  obtain ⟨n,hn⟩ := valuation_factor hxy.2
  exact pi_pow_ne_zero (m+n) (by rw [pow_add]; exact (hm.mul_mul hn).eq_zero_iff.mpr h)

instance : IsDomain LocalOrder := NoZeroDivisors.to_isDomain LocalOrder

theorem pi_prime : Prime pi := by
  have hne : pi≠0 := by simpa using pi_pow_ne_zero 1
  rw [←Ideal.span_singleton_prime hne]
  change cut.IsPrime
  rw [←maximal_eq]
  infer_instance

instance : IsDiscreteValuationRing LocalOrder :=
  IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    ⟨pi,pi_prime.irreducible,valuation_factor⟩

abbrev LocalField := FractionRing LocalOrder

private theorem scalar_injective : Function.Injective (algebraMap ℤ_[2] LocalField) :=
  (IsFractionRing.injective LocalOrder LocalField).comp order_injective

instance : Algebra ℚ_[2] LocalField := (IsFractionRing.lift scalar_injective : ℚ_[2]→+*LocalField).toAlgebra

instance : IsScalarTower ℤ_[2] ℚ_[2] LocalField :=
  IsScalarTower.of_algebraMap_eq fun x => (IsFractionRing.lift_algebraMap scalar_injective x).symm

theorem order_rank : Module.finrank ℤ_[2] LocalOrder=8 :=
  (AdjoinRoot.powerBasis' octic_monic).finrank.trans octic_degree

theorem field_rank : Module.finrank ℚ_[2] LocalField=8 :=
  (IsFractionRing.finrank_eq ℤ_[2] ℚ_[2] LocalOrder LocalField).trans order_rank

instance : FiniteDimensional ℚ_[2] LocalField :=
  Module.finite_of_finrank_pos (by rw [field_rank];decide)

def uniformRoot : LocalField := algebraMap LocalOrder LocalField gen

theorem root_adjoins : ℚ_[2]⟮uniformRoot⟯=(⊤:IntermediateField ℚ_[2] LocalField) := by
  let F := ℚ_[2]⟮uniformRoot⟯
  have ht : uniformRoot∈F := IntermediateField.mem_adjoin_simple_self _ _
  have hbase (a : ℤ_[2]) : algebraMap LocalOrder LocalField (algebraMap ℤ_[2] LocalOrder a)∈F := by
    rw [←IsScalarTower.algebraMap_apply ℤ_[2] LocalOrder LocalField,
      IsScalarTower.algebraMap_apply ℤ_[2] ℚ_[2] LocalField]
    exact F.algebraMap_mem _
  have hs (x : LocalOrder) : algebraMap LocalOrder LocalField x∈F := by
    obtain ⟨p,rfl⟩ := (AdjoinRoot.mk_surjective (g:=octicPoly)) x
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add,map_add]; exact F.add_mem hp hq
    | monomial n a =>
      rw [←C_mul_X_pow_eq_monomial,map_mul,map_mul,map_pow,AdjoinRoot.mk_X,map_pow]
      exact F.mul_mem (hbase a) (F.pow_mem ht n)
  apply top_unique
  intro x _
  obtain ⟨u,v,_,rfl⟩ := IsFractionRing.div_surjective LocalOrder x
  exact F.div_mem (hs u) (hs v)

def dyadicBasis : PowerBasis ℚ_[2] LocalField :=
  PowerBasis.ofAdjoinSimpleEqTop (Algebra.IsIntegral.isIntegral uniformRoot) root_adjoins

theorem basis_gen : dyadicBasis.gen=uniformRoot :=
  PowerBasis.ofAdjoinSimpleEqTop_gen _ _

theorem basis_dim : dyadicBasis.dim=8 := dyadicBasis.finrank.symm.trans field_rank

end
end FctCubeSeven.C7.Dyadic
