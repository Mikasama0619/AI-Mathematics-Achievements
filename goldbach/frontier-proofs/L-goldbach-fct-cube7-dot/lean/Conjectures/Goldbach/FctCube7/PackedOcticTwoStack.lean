import Conjectures.Goldbach.FctCube7.SmoothPrepared
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Nonunits
import Mathlib.Tactic.Positivity
import Conjectures.Goldbach.FctCube7.ReductionRadical
import Conjectures.Goldbach.FctCube7.ReductionArithmetic
import Conjectures.Goldbach.FctCube7.C5Global

section JoinOcticTwoOrder

/-! A common integral model at two for the eighth and ninth octics.
A monic degree-eight generator has quadratic parameter with fourth
power twice a residue unit. This proves the order is a DVR without
assuming an integral basis or a prior prime decomposition. -/
namespace FctCubeSeven.OcticTwo

open Polynomial C5.Octic.Row IsLocalRing
open scoped Classical IntermediateField

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

structure Profile where
  octic : C5.Octic.Row
  etaRow : C5.Octic.Row
  ram : ∀ {A : Type} [CommRing A] {x : A}, x^8 = value x octic →
    (x^2+x+1)^4 = 2*value x etaRow
  etaChar : ∀ {A : Type} [CommRing A] (x : A), (2 : A)=0 →
    x^2+x+1=0 → value x etaRow=1

variable (S : Profile)

def octicPoly : ℤ_[2][X] := Smooth.form ℤ_[2] S.octic

private theorem octic_monic : (octicPoly S).Monic := Smooth.form_monic _ _

theorem octic_degree : (octicPoly S).natDegree = 8 := Smooth.form_degree _ _

abbrev LocalOrder := AdjoinRoot (octicPoly S)

def gen : (LocalOrder S) := AdjoinRoot.root (octicPoly S)

theorem gen_eq : (gen S)^8=value (gen S) S.octic := by
  have h := AdjoinRoot.mk_self (f:=(octicPoly S))
  change AdjoinRoot.mk (octicPoly S) (X^8-value X S.octic)=0 at h
  rw [map_sub,map_pow,AdjoinRoot.mk_X,value_map,AdjoinRoot.mk_X,sub_eq_zero] at h
  exact h

instance : Module.Free ℤ_[2] (LocalOrder S) := (octic_monic S).free_adjoinRoot
instance : Module.Finite ℤ_[2] (LocalOrder S) := (octic_monic S).finite_adjoinRoot

private theorem order_injective : Function.Injective (algebraMap ℤ_[2] (LocalOrder S)) :=
  AdjoinRoot.of.injective_of_monic_of_degree_pos (octic_monic S)
    (Polynomial.natDegree_pos_iff_degree_pos.mp (by rw [(octic_degree S)];decide))

instance : CharZero (LocalOrder S) := charZero_of_injective_ringHom (order_injective S)

def pi : (LocalOrder S) := (gen S)^2+(gen S)+1
def eta : (LocalOrder S) := value (gen S) S.etaRow
def cut : Ideal (LocalOrder S) := Ideal.span {(pi S)}
abbrev Residue := (LocalOrder S) ⧸ (cut S)
def reduce : (LocalOrder S) →+* (Residue S) := Ideal.Quotient.mk (cut S)
def tau : (Residue S) := (reduce S) (gen S)
def baseRed : ℤ_[2] →+* (Residue S) := (reduce S).comp (algebraMap ℤ_[2] (LocalOrder S))

theorem pi_ram : (pi S)^4=2*(eta S) := S.ram (gen_eq S)

theorem tau_relation : (tau S)^2+(tau S)+1=0 := by
  have h : (reduce S) (pi S)=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  simpa only [tau,pi,map_pow,map_add,map_one] using h

private theorem max_two (J : Ideal (LocalOrder S)) [J.IsMaximal] : (2:(LocalOrder S))∈J := by
  have hmax : (J.under ℤ_[2]).IsMaximal := Ideal.isMaximal_under_of_isIntegral_of_isMaximal J
  have hx : (2:ℤ_[2])∈J.under ℤ_[2] := by
    rw [IsLocalRing.eq_maximalIdeal hmax,PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.subset_span (by simp)
  change algebraMap ℤ_[2] (LocalOrder S) 2∈J at hx
  rwa [map_ofNat] at hx

theorem eta_unit : IsUnit (eta S) := by
  by_contra hn
  obtain ⟨J,hJ,hη⟩ := exists_max_ideal_of_mem_nonunits
    (show (eta S) ∈ nonunits (LocalOrder S) from hn)
  let _ := hJ
  let f := Ideal.Quotient.mk J
  have h2 : (2 : (LocalOrder S) ⧸ J)=0 := by
    have h : f 2=0 := Ideal.Quotient.eq_zero_iff_mem.mpr ((max_two S) J)
    rwa [map_ofNat] at h
  have hp : (pi S) ∈ J := by
    apply hJ.isPrime.mem_of_pow_mem 4
    rw [(pi_ram S)]
    exact J.mul_mem_right _ ((max_two S) J)
  have hp' : f (gen S)^2+f (gen S)+1=0 := by
    have he : f (pi S)=0 := Ideal.Quotient.eq_zero_iff_mem.mpr hp
    simpa only [pi,map_pow,map_add,map_one] using he
  have hη' : f (eta S)=0 := Ideal.Quotient.eq_zero_iff_mem.mpr hη
  change f (value (gen S) S.etaRow)=0 at hη'
  rw [value_map,S.etaChar (f (gen S)) h2 hp'] at hη'
  exact one_ne_zero hη'

theorem two_in_residue : (2:(Residue S))=0 := by
  have h := congrArg (reduce S) (pi_ram S)
  have hπ : (reduce S) (pi S)=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  rw [map_pow,hπ,zero_pow (by decide : (4:ℕ)≠0),map_mul,map_ofNat] at h
  apply ((eta_unit S).map (reduce S)).mul_left_injective
  change (2 : Residue S)*reduce S (eta S) = 0*reduce S (eta S)
  rw [zero_mul]
  exact h.symm

private theorem padic_residue (a : ℤ_[2]) : (baseRed S) a=0 ∨ (baseRed S) a=1 := by
  let n := PadicInt.zmodRepr a
  have hc := (PadicInt.zmodRepr_spec a).2
  rw [PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton] at hc
  obtain ⟨c,hc⟩ := hc
  have he := congrArg (baseRed S) hc
  change (baseRed S) (a-(n:ℤ_[2]))=(baseRed S) ((2:ℤ_[2])*c) at he
  rw [map_sub,map_mul,map_ofNat,(two_in_residue S),zero_mul,sub_eq_zero] at he
  have hn : n<2 := (PadicInt.zmodRepr_spec a).1
  have ho : n=0 ∨ n=1 := by omega
  rcases ho with h|h
  · left; simpa only [h,Nat.cast_zero,map_zero] using he
  · right; simpa only [h,Nat.cast_one,map_one] using he

private theorem powers_linear (n : ℕ) :
    ∃ a b : ℤ_[2], (tau S)^n=(baseRed S) a+(baseRed S) b*(tau S) := by
  induction n with
  | zero => exact ⟨1,0,by simp [baseRed]⟩
  | succ n ih =>
    obtain ⟨a,b,h⟩ := ih
    refine ⟨-b,a-b,?_⟩
    rw [pow_succ,h,map_neg,map_sub]
    linear_combination ((baseRed S) b)*(tau_relation S)

private theorem residue_linear (x : (LocalOrder S)) :
    ∃ a b : ℤ_[2], (reduce S) x=(baseRed S) a+(baseRed S) b*(tau S) := by
  obtain ⟨p,rfl⟩ := (AdjoinRoot.mk_surjective (g:=(octicPoly S))) x
  induction p using Polynomial.induction_on' with
  | add u v hu hv =>
    obtain ⟨a,b,ha⟩ := hu
    obtain ⟨c,d,hc⟩ := hv
    refine ⟨a+c,b+d,?_⟩
    rw [map_add,map_add,ha,hc,map_add,map_add]
    ring
  | monomial n a =>
    obtain ⟨b,c,h⟩ := (powers_linear S) n
    refine ⟨a*b,a*c,?_⟩
    rw [←C_mul_X_pow_eq_monomial,map_mul,map_mul,map_pow,AdjoinRoot.mk_X,map_pow]
    change (baseRed S) a*(tau S)^n=_
    rw [h,map_mul,map_mul]
    ring

theorem four_residues (x : (LocalOrder S)) :
    (reduce S) x=0 ∨ (reduce S) x=1 ∨ (reduce S) x=(tau S) ∨ (reduce S) x=1+(tau S) := by
  obtain ⟨a,b,h⟩ := (residue_linear S) x
  rcases (padic_residue S) a with ha|ha <;> rcases (padic_residue S) b with hb|hb <;>
    simp only [h,ha,hb,zero_mul,one_mul,add_zero,zero_add,or_true,true_or]

theorem every_maximal (J : Ideal (LocalOrder S)) [hJ : J.IsMaximal] : J=(cut S) := by
  have hπJ : (pi S)∈J := by
    apply hJ.isPrime.mem_of_pow_mem 4
    rw [(pi_ram S)]
    exact J.mul_mem_right _ ((max_two S) J)
  have hj : (cut S)≤J := (Ideal.span_singleton_le_iff_mem _).mpr hπJ
  apply le_antisymm ?_ hj
  intro x hx
  let r := Ideal.Quotient.mk J
  let m := Ideal.Quotient.factor hj
  have rx : r x=0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
  have rπ : r (gen S)^2+r (gen S)+1=0 := by
    have he : r (pi S)=0 := Ideal.Quotient.eq_zero_iff_mem.mpr hπJ
    simpa only [pi,map_pow,map_add,map_one] using he
  have hprod : r (gen S)*(1+r (gen S))= -1 := by linear_combination rπ
  rcases (four_residues S) x with h|h|h|h
  · exact Ideal.Quotient.eq_zero_iff_mem.mp h
  · have e := congrArg m h
    change Ideal.Quotient.factor hj (Ideal.Quotient.mk (cut S) x)=m 1 at e
    rw [Ideal.Quotient.factor_mk,map_one] at e
    exact False.elim (zero_ne_one (rx.symm.trans e))
  · have e := congrArg m h
    change Ideal.Quotient.factor hj (Ideal.Quotient.mk (cut S) x)=
      Ideal.Quotient.factor hj (Ideal.Quotient.mk (cut S) (gen S)) at e
    rw [Ideal.Quotient.factor_mk,Ideal.Quotient.factor_mk] at e
    have ez : r (gen S)=0 := e.symm.trans rx
    rw [ez,zero_mul] at hprod
    exact False.elim ((neg_ne_zero.mpr one_ne_zero) hprod.symm)
  · have e := congrArg m h
    change Ideal.Quotient.factor hj (Ideal.Quotient.mk (cut S) x)=m (1+(reduce S) (gen S)) at e
    rw [Ideal.Quotient.factor_mk,map_add,map_one] at e
    change r x=1+Ideal.Quotient.factor hj (Ideal.Quotient.mk (cut S) (gen S)) at e
    rw [Ideal.Quotient.factor_mk] at e
    have ez : 1+r (gen S)=0 := e.symm.trans rx
    rw [ez,mul_zero] at hprod
    exact False.elim ((neg_ne_zero.mpr one_ne_zero) hprod.symm)

instance : IsLocalRing (LocalOrder S) :=
  IsLocalRing.of_unique_max_ideal (by
    obtain ⟨J,hJ⟩ := Ideal.exists_maximal (LocalOrder S)
    let _ := hJ
    exact ⟨J,hJ,fun I hI => by
      let _ := hI
      exact ((every_maximal S) I).trans ((every_maximal S) J).symm⟩)

theorem maximal_eq : maximalIdeal (LocalOrder S)=(cut S) := (every_maximal S) _

theorem two_factor : (pi S)^4 * (↑(eta_unit S).unit⁻¹ : (LocalOrder S)) = 2 := by
  rw [(pi_ram S),mul_assoc,(eta_unit S).mul_val_inv,mul_one]

private theorem pi_dvd_two : (pi S)∣(2:(LocalOrder S)) := by
  rw [←(two_factor S)]
  exact dvd_mul_of_dvd_left (dvd_pow_self (pi S) (by decide : (4:ℕ)≠0)) _

private theorem pi_pow_ne_zero (n : ℕ) : (pi S)^n≠0 := by
  intro he
  obtain ⟨w,hw⟩ := pow_dvd_pow_of_dvd (pi_dvd_two S) n
  rw [he,zero_mul] at hw
  have hn : (2:ℕ)^n≠0 := pow_ne_zero n (by decide)
  have ht : (((2:ℕ)^n:ℕ):(LocalOrder S))≠0 := Nat.cast_ne_zero.mpr hn
  exact ht (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using hw)

theorem valuation_factor {x : (LocalOrder S)} (hx : x≠0) :
    ∃ n : ℕ, Associated ((pi S)^n) x := by
  have hf : FiniteMultiplicity (pi S) x := by
    by_contra h
    apply hx
    have hx' : x ∈ ⨅ n : ℕ, (maximalIdeal (LocalOrder S))^n := by
      refine Ideal.mem_iInf.mpr fun n => ?_
      rw [(maximal_eq S),cut,Ideal.span_singleton_pow,Ideal.mem_span_singleton]
      exact FiniteMultiplicity.not_iff_forall.mp h n
    rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (IsLocalRing.maximalIdeal.isMaximal (LocalOrder S)).ne_top,
      Ideal.mem_bot] at hx'
    exact hx'
  let n := multiplicity (pi S) x
  obtain ⟨z,hz⟩ := pow_multiplicity_dvd (pi S) x
  have hu : IsUnit z := by
    rw [←IsLocalRing.notMem_maximalIdeal,(maximal_eq S),cut,Ideal.mem_span_singleton]
    intro hd
    apply hf.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _)
    rw [pow_succ]
    exact (mul_dvd_mul (dvd_refl ((pi S)^multiplicity (pi S) x)) hd).trans (dvd_of_eq hz.symm)
  exact ⟨n,hu.unit,by rw [hu.unit_spec]; exact hz.symm⟩

instance : NoZeroDivisors (LocalOrder S) := by
  constructor
  intro x y h
  by_contra! hxy
  obtain ⟨m,hm⟩ := (valuation_factor S) hxy.1
  obtain ⟨n,hn⟩ := (valuation_factor S) hxy.2
  exact (pi_pow_ne_zero S) (m+n) (by rw [pow_add]; exact (hm.mul_mul hn).eq_zero_iff.mpr h)

instance : IsDomain (LocalOrder S) := NoZeroDivisors.to_isDomain (LocalOrder S)

theorem pi_prime : Prime (pi S) := by
  have hne : (pi S)≠0 := by simpa using (pi_pow_ne_zero S) 1
  rw [←Ideal.span_singleton_prime hne]
  change (cut S).IsPrime
  rw [←(maximal_eq S)]
  infer_instance

instance : IsDiscreteValuationRing (LocalOrder S) :=
  IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    ⟨(pi S),(pi_prime S).irreducible,(valuation_factor S)⟩

abbrev LocalField := FractionRing (LocalOrder S)

private theorem scalar_injective : Function.Injective (algebraMap ℤ_[2] (LocalField S)) :=
  (IsFractionRing.injective (LocalOrder S) (LocalField S)).comp (order_injective S)

instance : Algebra ℚ_[2] (LocalField S) := (IsFractionRing.lift (scalar_injective S) : ℚ_[2]→+*(LocalField S)).toAlgebra

instance : IsScalarTower ℤ_[2] ℚ_[2] (LocalField S) :=
  IsScalarTower.of_algebraMap_eq fun x => (IsFractionRing.lift_algebraMap (scalar_injective S) x).symm

theorem order_rank : Module.finrank ℤ_[2] (LocalOrder S)=8 :=
  (AdjoinRoot.powerBasis' (octic_monic S)).finrank.trans (octic_degree S)

theorem field_rank : Module.finrank ℚ_[2] (LocalField S)=8 :=
  (IsFractionRing.finrank_eq ℤ_[2] ℚ_[2] (LocalOrder S) (LocalField S)).trans (order_rank S)

instance : FiniteDimensional ℚ_[2] (LocalField S) :=
  Module.finite_of_finrank_pos (by rw [(field_rank S)];decide)

def uniformRoot : (LocalField S) := algebraMap (LocalOrder S) (LocalField S) (gen S)

theorem root_adjoins : ℚ_[2]⟮(uniformRoot S)⟯=(⊤:IntermediateField ℚ_[2] (LocalField S)) := by
  let F := ℚ_[2]⟮(uniformRoot S)⟯
  have ht : (uniformRoot S)∈F := IntermediateField.mem_adjoin_simple_self _ _
  have hbase (a : ℤ_[2]) : algebraMap (LocalOrder S) (LocalField S) (algebraMap ℤ_[2] (LocalOrder S) a)∈F := by
    rw [←IsScalarTower.algebraMap_apply ℤ_[2] (LocalOrder S) (LocalField S),
      IsScalarTower.algebraMap_apply ℤ_[2] ℚ_[2] (LocalField S)]
    exact F.algebraMap_mem _
  have hs (x : (LocalOrder S)) : algebraMap (LocalOrder S) (LocalField S) x∈F := by
    obtain ⟨p,rfl⟩ := (AdjoinRoot.mk_surjective (g:=(octicPoly S))) x
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add,map_add]; exact F.add_mem hp hq
    | monomial n a =>
      rw [←C_mul_X_pow_eq_monomial,map_mul,map_mul,map_pow,AdjoinRoot.mk_X,map_pow]
      exact F.mul_mem (hbase a) (F.pow_mem ht n)
  apply top_unique
  intro x _
  obtain ⟨u,v,_,rfl⟩ := IsFractionRing.div_surjective (LocalOrder S) x
  exact F.div_mem (hs u) (hs v)

def dyadicBasis : PowerBasis ℚ_[2] (LocalField S) :=
  PowerBasis.ofAdjoinSimpleEqTop (Algebra.IsIntegral.isIntegral (uniformRoot S)) (root_adjoins S)

theorem basis_gen : (dyadicBasis S).gen=(uniformRoot S) :=
  PowerBasis.ofAdjoinSimpleEqTop_gen _ _

theorem basis_dim : (dyadicBasis S).dim=8 := (dyadicBasis S).finrank.symm.trans (field_rank S)

end
end FctCubeSeven.OcticTwo

end JoinOcticTwoOrder

section JoinOcticTwoEmbedding

/-! Transfer the original octic into the degree-eight local field.
Both changes of generator are checked in the original integer row engine. -/
namespace FctCubeSeven.OcticTwo

open Polynomial NumberField C5.Octic.Row
open scoped IntermediateField
noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

structure Link (S : Profile) (i : Fin 4) where
  datum : Smooth.Datum
  valid : Smooth.Valid S.octic datum=true
  rel : datum.rel=Smooth.original i

theorem uniformRoot_eq (S : Profile) : (uniformRoot S)^8=value (uniformRoot S) S.octic := by
  have h := congrArg (algebraMap (LocalOrder S) (LocalField S)) (gen_eq S)
  rw [map_pow,value_map] at h
  exact h

namespace Link
variable {S : Profile} {i : Fin 4} (l : Link S i)

def origin : LocalField S := value (uniformRoot S) l.datum.num/(l.datum.den:LocalField S)

theorem origin_eq : l.origin^8=value l.origin (Smooth.original i) := by
  rw [←l.rel]
  exact Smooth.root_eq (uniformRoot_eq S) (Bool.and_eq_true_iff.mp l.valid).1

theorem original_recovers :
    value l.origin l.datum.back/(l.datum.fac:LocalField S)=uniformRoot S := by
  obtain ⟨hd,hr⟩ := Bool.and_eq_true_iff.mp l.valid
  have hn : l.datum.den≠0 := by simpa using (Bool.and_eq_true_iff.mp hd).1
  exact Smooth.recover_eq (uniformRoot_eq S) hn hr

theorem origin_adjoins : ℚ_[2]⟮l.origin⟯=(⊤:IntermediateField ℚ_[2] (LocalField S)) := by
  let E := ℚ_[2]⟮l.origin⟯
  have hx : l.origin∈E := IntermediateField.mem_adjoin_simple_self _ _
  have hv : value l.origin l.datum.back∈E := by
    let t : E := ⟨l.origin,hx⟩
    have hv : algebraMap E (LocalField S) (value t l.datum.back) ∈ E :=
      (value t l.datum.back).property
    rw [value_map] at hv
    exact hv
  apply top_unique
  rw [←root_adjoins S,IntermediateField.adjoin_simple_le_iff,←l.original_recovers]
  exact E.div_mem hv (intCast_mem E _)

def originalBasis : PowerBasis ℚ_[2] (LocalField S) :=
  PowerBasis.ofAdjoinSimpleEqTop (Algebra.IsIntegral.isIntegral l.origin) l.origin_adjoins

theorem basis_original : l.originalBasis.gen=l.origin :=
  PowerBasis.ofAdjoinSimpleEqTop_gen _ _

theorem dim_original : l.originalBasis.dim=8 :=
  l.originalBasis.finrank.symm.trans (field_rank S)

variable {K : Type} [Field K] [NumberField K]

private theorem global_minpoly (θ : 𝓞 K) (hθ : θ^8=value θ (Smooth.original i))
    (P : PowerBasis ℚ K) (hp : P.gen=(θ:K)) :
    Smooth.form ℚ (Smooth.original i)=minpoly ℚ P.gen := by
  apply minpoly.eq_of_irreducible_of_monic (Smooth.irreducible_form i)
  · have h := congrArg (algebraMap (𝓞 K) K) hθ
    rw [map_pow,value_map] at h
    rw [Smooth.form_eval,hp,sub_eq_zero]
    exact h
  · exact Smooth.form_monic _ _

private theorem local_root (θ : 𝓞 K) (hθ : θ^8=value θ (Smooth.original i))
    (P : PowerBasis ℚ K) (hp : P.gen=(θ:K)) :
    aeval l.origin (minpoly ℚ P.gen)=0 := by
  rw [←global_minpoly θ hθ P hp,Smooth.form_eval,sub_eq_zero]
  exact l.origin_eq

def globalEmbedding (θ : 𝓞 K) (hθ : θ^8=value θ (Smooth.original i))
    (P : PowerBasis ℚ K) (hp : P.gen=(θ:K)) : K →ₐ[ℚ] LocalField S :=
  P.lift l.origin (l.local_root θ hθ P hp)

theorem globalEmbedding_gen (θ : 𝓞 K) (hθ : θ^8=value θ (Smooth.original i))
    (P : PowerBasis ℚ K) (hp : P.gen=(θ:K)) :
    l.globalEmbedding θ hθ P hp (θ:K)=l.origin := by
  show P.lift l.origin _ (θ:K)=l.origin
  rw [←hp,PowerBasis.lift_gen]

theorem all_labels (θ : 𝓞 K) (hθ : θ^8=value θ (Smooth.original i))
    (P : PowerBasis ℚ K) (hp : P.gen=(θ:K)) (hd : P.dim=8)
    (L : Type) [Field L] [CharZero L] [Algebra ℚ_[2] L] [IsAlgClosure ℚ_[2] L] :
    Function.Bijective (fun σ : LocalField S →ₐ[ℚ_[2]] L =>
      (σ.toRingHom.comp (l.globalEmbedding θ hθ P hp).toRingHom).toRatAlgHom) := by
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed ℚ_[2]
  exact C5.Octic.restrict_bijective θ P hp hd (l.globalEmbedding θ hθ P hp).toRingHom
    l.originalBasis (l.basis_original.trans (l.globalEmbedding_gen θ hθ P hp).symm) l.dim_original

include l in
theorem label_transitive (θ : 𝓞 K) (hθ : θ^8=value θ (Smooth.original i))
    (P : PowerBasis ℚ K) (hp : P.gen=(θ:K)) (hd : P.dim=8)
    (L : Type) [Field L] [CharZero L] [Algebra ℚ_[2] L] [IsAlgClosure ℚ_[2] L]
    (s t : K →ₐ[ℚ] L) :
    ∃ g : Gal(L/ℚ_[2]), (g.toRingHom.comp s.toRingHom).toRatAlgHom=t := by
  obtain ⟨σ,rfl⟩ := (l.all_labels θ hθ P hp hd L).2 s
  obtain ⟨τ,rfl⟩ := (l.all_labels θ hθ P hp hd L).2 t
  obtain ⟨g,rfl⟩ := C5.Octic.conjugate_emb σ τ
  exact ⟨g,rfl⟩

end Link
end
end FctCubeSeven.OcticTwo

end JoinOcticTwoEmbedding

section JoinOcticTwoRows

/-! Shared integer numerators for octic changes of variable and contact cubics. -/
namespace FctCubeSeven.OcticTwo

open C5.Octic C5.Octic.Row KleinTensor

def parameterRow : Row := ⟨1,1,1,0,0,0,0,0⟩

theorem value_parameter {A : Type} [CommRing A] (t : A) :
    value t parameterRow=t^2+t+1 := by simp [parameterRow,value]<;> ring

def rowPower (f r : Row) : ℕ → Row
  | 0 => scalar 1
  | n+1 => Smooth.product f (rowPower f r n) r

theorem value_powerRow {A : Type} [CommRing A] {t : A} {f : Row} (ht : t^8=value t f)
    (r : Row) (n : ℕ) : value t (rowPower f r n)=(value t r)^n := by
  induction n with
  | zero => simp [rowPower,value_scalar]
  | succ n ih => rw [rowPower,Smooth.product_value ht,ih,pow_succ]

def scaleRow (d : ℤ) (r : Row) : Row :=
  ⟨d*r.a,d*r.b,d*r.c,d*r.d,d*r.e,d*r.f,d*r.g,d*r.h⟩

theorem value_scaleRow {A : Type} [CommRing A] (t : A) (d : ℤ) (r : Row) :
    value t (scaleRow d r)=(d:A)*value t r := by
  simp only [scaleRow,value,Int.cast_mul]
  ring

def transform (f u : Row) (d : ℤ) (r : Row) : Row :=
  Smooth.collect f u (Smooth.by_degree d r) 0

theorem value_transform_at {A : Type} [CommRing A] {t : A} {f : Row}
    (ht : t^8=value t f) (u : Row) {d : ℤ} {z : A}
    (he : value t u=(d:A)*z) (r : Row) :
    value t (transform f u d r)=(d:A)^8*value z r := by
  unfold transform Smooth.collect Smooth.xstep
  simp only [value_sub,Smooth.product_value ht,value_scalar,Int.cast_neg,sub_neg_eq_add,he]
  simp only [Smooth.by_degree,value,Int.cast_zero,Int.cast_mul,Int.cast_pow]
  ring

theorem value_transform {A : Type} [Field A] [CharZero A] {t : A} {f : Row}
    (ht : t^8=value t f) (u : Row) {d : ℤ} (hd : d≠0) (r : Row) :
    value t (transform f u d r)=(d:A)^8*value (value t u/(d:A)) r := by
  apply value_transform_at ht u
  have hd' : (d:A)≠0 := by exact_mod_cast hd
  rw [mul_comm,div_mul_cancel₀ _ hd']

def contactRow (e : Form3 Row) (x y z : ℤ) : Row :=
  ⟨e.val (fun r => r.a) x y z,e.val (fun r => r.b) x y z,e.val (fun r => r.c) x y z,
    e.val (fun r => r.d) x y z,e.val (fun r => r.e) x y z,e.val (fun r => r.f) x y z,
    e.val (fun r => r.g) x y z,e.val (fun r => r.h) x y z⟩

theorem value_contactRow {A : Type} [CommRing A] (t : A) (e : Form3 Row) (x y z : ℤ) :
    value t (contactRow e x y z)=e.val (value t) (x:A) (y:A) (z:A) := by
  simp only [contactRow,value,Form3.val,Int.cast_add,Int.cast_mul,Int.cast_pow]
  ring

end FctCubeSeven.OcticTwo

end JoinOcticTwoRows

section JoinOcticTwoResidue

/-! The concrete residue ring modulo four and the link from actual
squares in it to the independent 256-entry finite enumeration. -/
namespace FctCubeSeven.OcticTwo

open Polynomial C5.Octic C5.Octic.Row Module
noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance : Fact (1 < (4:ℕ)) := ⟨by decide⟩

variable (S : Profile)

def mulResidue (u v : Row) : Row := rem (Smooth.product S.octic u v) 4

theorem value_mulResidue {A : Type} [CommRing A] [CharP A 4] {t : A}
    (h : t^8=value t S.octic) (u v : Row) :
    value t ((mulResidue S) u v) = value t u*value t v := by
  rw [mulResidue,value_rem,Smooth.product_value h]

def resPoly : (ZMod 4)[X] := Smooth.form (ZMod 4) S.octic
abbrev ModFour := AdjoinRoot (resPoly S)
def resGen : (ModFour S) := AdjoinRoot.root (resPoly S)

private theorem res_monic : (resPoly S).Monic := Smooth.form_monic _ _
private theorem res_degree : (resPoly S).natDegree=8 := Smooth.form_degree _ _

private theorem resScalar_inj : Function.Injective (AdjoinRoot.of (resPoly S)) :=
  AdjoinRoot.of.injective_of_monic_of_degree_pos (res_monic S)
    (Polynomial.natDegree_pos_iff_degree_pos.mp (by rw [(res_degree S)];decide))

instance : CharP (ModFour S) 4 := charP_of_injective_ringHom (resScalar_inj S) 4

theorem resGen_eq : (resGen S)^8=value (resGen S) S.octic := by
  have e := AdjoinRoot.mk_self (f:=(resPoly S))
  change AdjoinRoot.mk (resPoly S) (X^8-value X S.octic)=0 at e
  rw [map_sub,map_pow,AdjoinRoot.mk_X,value_map,AdjoinRoot.mk_X,sub_eq_zero] at e
  exact e

def redScalar : ℤ_[2] →+* (ModFour S) :=
  (AdjoinRoot.of (resPoly S)).comp (PadicInt.toZModPow (p:=2) 2)

private theorem local_eval : (octicPoly S).eval₂ (redScalar S) (resGen S)=0 := by
  change (eval₂RingHom (redScalar S) (resGen S)) (X^8-value X S.octic)=0
  rw [map_sub,map_pow,value_map,coe_eval₂RingHom,eval₂_X,sub_eq_zero]
  exact (resGen_eq S)

def redFour : (LocalOrder S) →+* (ModFour S) := AdjoinRoot.lift (redScalar S) (resGen S) (local_eval S)

theorem redFour_gen : (redFour S) (gen S)=(resGen S) := AdjoinRoot.lift_root (local_eval S)

theorem redFour_base (a : ℤ_[2]) : (redFour S) (algebraMap ℤ_[2] (LocalOrder S) a)=(redScalar S) a :=
  AdjoinRoot.lift_of (local_eval S)

theorem redFour_value (u : Row) : (redFour S) (value (gen S) u)=value (resGen S) u := by
  rw [value_map,(redFour_gen S)]

theorem four_zero : (4:(ModFour S))=0 := CharP.cast_eq_zero _ 4

private def coord (u : Row) : Fin 8 → ℤ :=
  ![u.a,u.b,u.c,u.d,u.e,u.f,u.g,u.h]

private theorem coord_ext {u v : Row} (h : ∀ i, coord u i=coord v i) : u=v := by
  have h0 : u.a=v.a := h 0
  have h1 : u.b=v.b := h 1
  have h2 : u.c=v.c := h 2
  have h3 : u.d=v.d := h 3
  have h4 : u.e=v.e := h 4
  have h5 : u.f=v.f := h 5
  have h6 : u.g=v.g := h 6
  have h7 : u.h=v.h := h 7
  cases u
  cases v
  congr 1

private theorem coord_rem (u : Row) (i : Fin 8) :
    coord (rem u 4) i=Int.emod (coord u i) 4 := by fin_cases i <;> rfl

private theorem rem_idempotent (r : Row) (k : ℕ) : rem (rem r k) k=rem r k := by
  cases r
  simp [rem]

theorem reduced_mul (u v : Row) : rem ((mulResidue S) u v) 4=(mulResidue S) u v :=
  rem_idempotent _ 4

private def resBasis : Basis (Fin 8) (ZMod 4) (ModFour S) :=
  (AdjoinRoot.powerBasis' (res_monic S)).basis.reindex (finCongr (res_degree S))

private theorem resBasis_eval (i : Fin 8) : (resBasis S) i=(resGen S)^i.val := by
  rw [resBasis,Basis.reindex_apply,PowerBasis.basis_eq_pow]
  rfl

private theorem sum_vector (a : Fin 8 → ℤ) :
    (∑ i, (a i:ZMod 4) • (resBasis S) i)=
      value (resGen S) ⟨a 0,a 1,a 2,a 3,a 4,a 5,a 6,a 7⟩ := by
  simp [Fin.sum_univ_succ,(resBasis_eval S),Algebra.smul_def,value]
  ring

private theorem row_eval (u : Row) :
    value (resGen S) u=∑ i, (coord u i:ZMod 4) • (resBasis S) i := by
  have h := ((sum_vector S) (coord u)).symm
  cases u
  exact h

theorem rem_eq_of_value_eq {u v : Row} (h : value (resGen S) u=value (resGen S) v) :
    rem u 4=rem v 4 := by
  apply coord_ext
  intro i
  have e := congrArg (fun x : (ModFour S) => (resBasis S).repr x i) h
  rw [(row_eval S) u,(row_eval S) v,Basis.repr_sum_self,Basis.repr_sum_self] at e
  rw [coord_rem,coord_rem]
  exact (ZMod.intCast_eq_intCast_iff' _ _ 4).mp e

private def mask (d : Fin 8 → ℕ) : ℕ :=
  d 0 + 2*(d 1 + 2*(d 2 + 2*(d 3 + 2*(d 4 + 2*(d 5 + 2*(d 6 + 2*d 7))))))

private theorem mask_bound (d : Fin 8 → ℕ) (h : ∀ i, d i<2) : mask d<256 := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7
  unfold mask
  omega

private theorem mask_digits (d : Fin 8 → ℕ) (h : ∀ i, d i<2) :
    digits 2 (mask d)=⟨d 0,d 1,d 2,d 3,d 4,d 5,d 6,d 7⟩ := by
  have divBit (i : Fin 8) (y : ℕ) : (d i+2*y)/2=y := by
    have hi := h i
    omega
  unfold digits mask
  simp only [divBit,←Int.natCast_mod,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (h 0),Nat.mod_eq_of_lt (h 1),Nat.mod_eq_of_lt (h 2),Nat.mod_eq_of_lt (h 3),
    Nat.mod_eq_of_lt (h 4),Nat.mod_eq_of_lt (h 5),Nat.mod_eq_of_lt (h 6),Nat.mod_eq_of_lt (h 7)]

theorem square_cover (w : (ModFour S)) :
    ∃ r : Fin 256, w^2=value (resGen S) ((mulResidue S) (digits 2 r.val) (digits 2 r.val)) := by
  let c (i : Fin 8) := ((resBasis S).repr w i).val
  let d (i : Fin 8) := Nat.mod (c i) 2
  have dh (i : Fin 8) : d i<2 := Nat.mod_lt _ (by decide)
  let r : Fin 256 := ⟨mask d,mask_bound d dh⟩
  let v : (ModFour S) := ∑ i : Fin 8, ((c i/2:ℕ):ZMod 4) • (resBasis S) i
  have he (i : Fin 8) : (resBasis S).repr w i=(d i:ZMod 4)+2*((c i/2:ℕ):ZMod 4) := by
    have eq : c i=d i+2*(c i/2) := (Nat.mod_add_div _ _).symm
    have h := congrArg (fun n : ℕ => (n:ZMod 4)) eq
    simpa only [c,ZMod.natCast_zmod_val,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using h
  have h := (resBasis S).sum_repr w
  simp only [he,add_smul,mul_smul,
    Finset.sum_add_distrib,←Finset.smul_sum] at h
  have hc :
      (∑ i : Fin 8, (d i:ZMod 4) • (resBasis S) i)=value (resGen S) (digits 2 r.val) := by
    simpa only [r,mask_digits d dh,Int.cast_natCast] using ((sum_vector S) (fun i => (d i:ℤ)))
  change (∑ i : Fin 8, (d i:ZMod 4) • (resBasis S) i)+(2:ZMod 4) • v=w at h
  rw [hc,Algebra.smul_def,map_ofNat] at h
  refine ⟨r,?_⟩
  rw [←h,(value_mulResidue S) (resGen_eq S)]
  linear_combination (v*value (resGen S) (digits 2 r.val)+v^2)*(four_zero S)

theorem actual_square_hit (x : Row) (hx : rem x 4=x)
    (h : IsSquare (value (resGen S) x)) :
    ∃ r : Fin 256, x=(mulResidue S) (digits 2 r.val) (digits 2 r.val) := by
  obtain ⟨w,hw⟩ := (isSquare_iff_exists_sq _).mp h
  obtain ⟨r,hr⟩ := (square_cover S) w
  have hh := (rem_eq_of_value_eq S) (hw.trans hr)
  rw [hx,(reduced_mul S)] at hh
  exact ⟨r,hh⟩

end
end FctCubeSeven.OcticTwo

end JoinOcticTwoResidue

section JoinOcticTwoScalar

/-! Strip a rational dyadic scalar from a square in the degree-eight local
fraction field. Retain both possible odd scalar residues. -/
namespace FctCubeSeven.OcticTwo

open C5.Octic C5.Octic.Row IsDiscreteValuationRing
noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance : Fact (1 < (4:ℕ)) := ⟨by decide⟩

def includeRow (b : Bool) (x : Row) : Row := if b then x else scalar 1

variable (S : Profile)

private theorem residue_criterion (u : (LocalOrder S)) (hu : IsUnit u) (n : ℕ)
    (h : IsSquare (algebraMap (LocalOrder S) (LocalField S) (u*(pi S)^n))) :
    Even n ∧ IsSquare u := by
  obtain ⟨w,hw⟩ := (isSquare_iff_exists_sq _).mp h
  obtain ⟨z,rfl⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (R:=(LocalOrder S)) (show 0<2 by decide) (show IsIntegral (LocalOrder S) (w^2) by
      rw [←hw]
      exact isIntegral_algebraMap)
  rw [←map_pow] at hw
  have hz := IsFractionRing.injective (LocalOrder S) (LocalField S) hw
  have hn : z≠0 := by
    intro h0
    rw [h0,zero_pow two_ne_zero] at hz
    exact (mul_ne_zero hu.ne_zero (pow_ne_zero _ (pi_prime S).ne_zero)) hz
  obtain ⟨m,v,rfl⟩ := eq_unit_mul_pow_irreducible hn (pi_prime S).irreducible
  obtain ⟨a,rfl⟩ := hu
  rw [mul_pow,←pow_mul] at hz
  have hh : (a:(LocalOrder S))*(pi S)^n = ((v^2:(LocalOrder S)ˣ):(LocalOrder S))*(pi S)^(m*2) := by
    simpa only [Units.val_pow_eq_pow_val] using hz
  have he := unit_mul_pow_congr_pow (pi_prime S).irreducible (pi_prime S).irreducible a (v^2) _ _ hh
  have hi := unit_mul_pow_congr_unit (pi_prime S).irreducible a (v^2) _ _ hh
  exact ⟨⟨m,by omega⟩,(isSquare_iff_exists_sq _).mpr ⟨(v:(LocalOrder S)),by
    rw [hi,Units.val_pow_eq_pow_val]⟩⟩

private theorem scalar_sign (u : ℤ_[2]ˣ) :
    (redScalar S) u=1 ∨ (redScalar S) u=3 := by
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

private theorem strip_scalar (u : (LocalOrder S))
    (h : ScalarSquare (algebraMap (LocalOrder S) (LocalField S) u)) :
    ∃ a : ℤ_[2]ˣ, ∃ n : ℕ,
      IsSquare (algebraMap (LocalOrder S) (LocalField S) (u*algebraMap ℤ_[2] (LocalOrder S) (a:ℤ_[2])*2^n)) := by
  obtain ⟨q,hq,hq_sq⟩ := h
  obtain ⟨s,t,ht,rfl⟩ := IsFractionRing.div_surjective ℤ_[2] q
  have hs : s≠0 := by intro hs; rw [hs,map_zero,zero_div] at hq; exact hq rfl
  have ht' := mem_nonZeroDivisors_iff_ne_zero.mp ht
  have ht'' := (map_ne_zero_iff _ (IsFractionRing.injective ℤ_[2] ℚ_[2])).mpr ht'
  let a := PadicInt.unitCoeff (mul_ne_zero hs ht')
  have hu : (a:ℤ_[2])*2^(s*t).valuation=s*t := by
    simpa only [Nat.cast_ofNat] using (PadicInt.unitCoeff_spec (mul_ne_zero hs ht')).symm
  refine ⟨a,(s*t).valuation,?_⟩
  have h' := hq_sq.mul (IsSquare.sq (algebraMap ℚ_[2] (LocalField S) (algebraMap ℤ_[2] ℚ_[2] t)))
  have hc : algebraMap ℤ_[2] ℚ_[2] s/algebraMap ℤ_[2] ℚ_[2] t*
      algebraMap ℤ_[2] ℚ_[2] t ^2=algebraMap ℤ_[2] ℚ_[2] (s*t) := by
    rw [map_mul,sq,←mul_assoc,div_mul_cancel₀ _ ht'']
  rw [mul_assoc,←map_pow,←map_mul,hc,←IsScalarTower.algebraMap_apply] at h'
  rw [mul_assoc,←show algebraMap ℤ_[2] (LocalOrder S) 2=2 by exact map_ofNat _ _,←map_pow,←map_mul,
    hu,map_mul,←IsScalarTower.algebraMap_apply]
  exact h'

theorem strip_to_four (u : (LocalOrder S)) (hu : IsUnit u) (m : ℕ)
    (h : ScalarSquare (algebraMap (LocalOrder S) (LocalField S) (u*(pi S)^m))) :
    Even m ∧ ∃ b c : Bool, IsSquare
      ((redFour S) u*(if b then (redFour S) (eta S) else 1)*(if c then (3:(ModFour S)) else 1)) := by
  obtain ⟨a,n,h⟩ := (strip_scalar S) _ h
  let g : (LocalOrder S) := ↑(eta_unit S).unit⁻¹
  have hg : IsUnit g := Units.isUnit _
  have hge : g*(eta S)=1 := by
    change (↑(eta_unit S).unit⁻¹ : (LocalOrder S))*(eta S)=1
    rw [mul_comm,(eta_unit S).mul_val_inv]
  let w := algebraMap ℤ_[2] (LocalOrder S) (a:ℤ_[2])
  have hw : IsUnit w := a.isUnit.map _
  have heq : u*(pi S)^m*w*2^n = u*g^n*w*(pi S)^(m+4*n) := by
    rw [←(two_factor S),mul_pow,pow_add,pow_mul]
    change u*(pi S)^m*w*(((pi S)^4)^n*g^n)=_
    ring
  rw [heq] at h
  obtain ⟨hm,hs⟩ := (residue_criterion S) _ ((hu.mul (hg.pow n)).mul hw) _ h
  have hm' : Even m := by
    obtain ⟨k,hk⟩ := hm
    exact ⟨m/2,by omega⟩
  let b : Bool := decide (Nat.mod n 2=1)
  let j : (LocalOrder S) := if b then g else 1
  have hc : g^n=j*(g^(n/2))^2 := by
    rcases Nat.mod_two_eq_zero_or_one n with h0|h1
    · have hb : b=false := by
        have hc : Nat.mod n 2=0 := h0
        simp [b,hc]
      simp only [j,hb,Bool.false_eq_true,ite_false,one_mul,←pow_mul]
      congr 1
      omega
    · have hb : b=true := by
        have hc : Nat.mod n 2=1 := h1
        simp [b,hc]
      simp only [j,hb,ite_true,←pow_mul,←pow_succ']
      congr 1
      omega
  rw [hc,show u*(j*(g^(n/2))^2)*w=u*j*w*(g^(n/2))^2 by ring] at hs
  have hk := (IsSquare.of_mul_right (pow_ne_zero _ (pow_ne_zero _ hg.ne_zero))
    hs (IsSquare.sq _)).map (redFour S)
  rw [map_mul,map_mul,show (redFour S) w=(redScalar S) a from (redFour_base S) _] at hk
  have hh : IsSquare
      ((redFour S) u*(if b then (redFour S) (eta S) else 1)*(redScalar S) a) := by
    cases hb:b
    · simpa only [j,hb,Bool.false_eq_true,ite_false,map_one] using hk
    · have hk' := hk.mul (IsSquare.sq ((redFour S) (eta S)))
      have e : (redFour S) g*(redFour S) (eta S)=1 := by simpa only [map_mul,map_one] using congrArg (redFour S) hge
      simp only [j,hb,ite_true] at hk' ⊢
      rw [show (redFour S) u*(redFour S) g*(redScalar S) a*((redFour S) (eta S))^2=
        (redFour S) u*((redFour S) g*(redFour S) (eta S))*(redFour S) (eta S)*(redScalar S) a by ring,e,mul_one] at hk'
      exact hk'
  refine ⟨hm',b,?_⟩
  rcases (scalar_sign S) a with ha|ha
  · exact ⟨false,by simpa only [ha,Bool.false_eq_true,ite_false] using hh⟩
  · exact ⟨true,by simpa only [ha,ite_true] using hh⟩

structure Witness (m : ℕ) (r : Row) (x : (LocalField S)) : Prop where
  factored : ∃ u : (LocalOrder S), IsUnit u ∧ (redFour S) u=value (resGen S) r ∧
    x=algebraMap (LocalOrder S) (LocalField S) (u*(pi S)^m)

variable {S}

theorem Witness.ne_zero {m : ℕ} {r : Row} {x : (LocalField S)} (h : Witness S m r x) : x≠0 := by
  obtain ⟨u,hu,_,rfl⟩ := h.factored
  exact (map_ne_zero_iff _ (IsFractionRing.injective (LocalOrder S) (LocalField S))).mpr
    (mul_ne_zero hu.ne_zero (pow_ne_zero _ (pi_prime S).ne_zero))

theorem Witness.mul {m n : ℕ} {r s : Row} {x y : (LocalField S)}
    (hx : Witness S m r x) (hy : Witness S n s y) : Witness S (m+n) ((mulResidue S) r s) (x*y) := by
  obtain ⟨u,hu,heu,rfl⟩ := hx.factored
  obtain ⟨v,hv,hev,rfl⟩ := hy.factored
  refine ⟨u*v,hu.mul hv,?_,?_⟩
  · rw [map_mul,heu,hev,(value_mulResidue S) (resGen_eq S)]
  · rw [←map_mul,pow_add]
    congr 1
    ring

theorem Witness.choose {m : ℕ} {r : Row} {x : (LocalField S)} (hx : Witness S m r x) (b : Bool) :
    Witness S (if b then m else 0) (includeRow b r) (if b then x else 1) := by
  cases b
  · refine ⟨1,isUnit_one,?_,?_⟩
    · simp [includeRow,value_scalar]
    · simp
  · exact hx

variable (S)

def corrected (r : Row) (b c : Bool) : Row :=
  mulResidue S (mulResidue S r (includeRow b (rem S.etaRow 4))) (includeRow c (scalar 3))

theorem correct_residue (r : Row) (b c : Bool) :
    value (resGen S) (corrected S r b c)=
      value (resGen S) r*(if b then redFour S (eta S) else 1)*(if c then (3:ModFour S) else 1) := by
  have hη : value (resGen S) (rem S.etaRow 4)=redFour S (eta S) := by
    rw [value_rem,eta,redFour_value]
  cases b <;> cases c <;>
    simp [corrected,value_mulResidue S (resGen_eq S),includeRow,hη,value_scalar]

theorem obstruction {m : ℕ} {r : Row} {x : LocalField S}
    (hx : Witness S m r x) (hs : ScalarSquare x) :
    Even m ∧ ∃ b c : Bool, ∃ t : Fin 256, corrected S r b c =
      mulResidue S (digits 2 t.val) (digits 2 t.val) := by
  obtain ⟨u,hu,he,rfl⟩ := hx.factored
  obtain ⟨hm,b,c,hb⟩ := strip_to_four S _ hu m hs
  rw [he,←correct_residue S] at hb
  exact ⟨hm,b,c,actual_square_hit S (corrected S r b c) (reduced_mul S _ _) hb⟩

end
end FctCubeSeven.OcticTwo

end JoinOcticTwoScalar

section JoinOcticTwoNormalize

/-! The seven data rows normalize actual elements of the completion.
All margins are tracked in the original integral power order. -/
namespace FctCubeSeven.OcticTwo

open Polynomial C5.Octic C5.Octic.Row KleinTensor IsDiscreteValuationRing
noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance : Fact (1 < (4:ℕ)) := ⟨by decide⟩

variable (S : Profile)

private theorem local_mod_nontrivial : (0:(ModFour S))≠1 := by
  have hm : (resPoly S).Monic := Smooth.form_monic _ _
  have hd : (resPoly S).natDegree=8 := Smooth.form_degree _ _
  have hinj := AdjoinRoot.of.injective_of_monic_of_degree_pos hm
    (Polynomial.natDegree_pos_iff_degree_pos.mp (by rw [hd];decide))
  intro h
  exact (by decide : (0:ZMod 4)≠1) (hinj (by simpa only [map_zero,map_one] using h))

private theorem units_from_four {u : (LocalOrder S)} (h : IsUnit ((redFour S) u)) : IsUnit u := by
  have : Nontrivial (ModFour S) := ⟨⟨0,1,(local_mod_nontrivial S)⟩⟩
  have hn : u≠0 := by
    intro h0
    rw [h0,map_zero] at h
    exact h.ne_zero rfl
  obtain ⟨n,v,rfl⟩ := eq_unit_mul_pow_irreducible hn (pi_prime S).irreducible
  cases n with
  | zero => simp
  | succ n =>
    have hpi : IsUnit ((redFour S) (pi S)) := isUnit_of_dvd_unit
      (map_dvd (redFour S) (dvd_mul_of_dvd_right (dvd_pow_self (pi S) (Nat.succ_ne_zero n)) _)) h
    have hg : IsUnit (↑(eta_unit S).unit⁻¹ : (LocalOrder S)) := Units.isUnit _
    have h2 : IsUnit ((redFour S) (((pi S)^4 * (↑(eta_unit S).unit⁻¹ : (LocalOrder S)))^2)) := by
      rw [map_pow,map_mul,map_pow]
      exact ((hpi.pow _).mul (hg.map (redFour S))).pow _
    rw [(two_factor S),map_pow,map_ofNat,show (2:(ModFour S))^2=4 by norm_num,(four_zero S)] at h2
    exact (h2.ne_zero rfl).elim

theorem oddUnit (a : ℤ) (ha : ¬(2:ℤ)∣a) : IsUnit (a:ℤ_[2]) := by
  apply PadicInt.isUnit_iff.mpr
  exact le_antisymm (PadicInt.norm_le_one _)
    (le_of_not_gt (mt (PadicInt.norm_int_lt_one_iff_dvd a).mp ha))

theorem same_remainders (a b : Row) (M : ℕ) (h : rem a M=rem b M) :
    ∃ v : (LocalOrder S), value (gen S) a=value (gen S) b+(M:(LocalOrder S))*v := by
  refine ⟨value (gen S) (quotient a M)-value (gen S) (quotient b M),?_⟩
  have ha := value_quot (gen S) M a
  have hb := value_quot (gen S) M b
  rw [h] at ha
  linear_combination ha-hb

theorem normalize {a r k d : ℕ} (hk : a+r=4*k) (N : (LocalOrder S)) (D : ℤ)
    (Du : ℤ_[2]ˣ)
    (hd : (D:(LocalOrder S))=algebraMap ℤ_[2] (LocalOrder S) (Du:ℤ_[2])*2^d)
    (U : Row) (hU : IsUnit (value (resGen S) U))
    (h : ∃ v : (LocalOrder S),
      N*(pi S)^r=(D:(LocalOrder S))*(2*(eta S))^k*value (gen S) U+2^(d+k+2)*v) :
    Witness S a U (algebraMap (LocalOrder S) (LocalField S) N/(D:(LocalField S))) := by
  obtain ⟨v,hv⟩ := h
  obtain ⟨w,hw⟩ := (Du.isUnit.map (algebraMap ℤ_[2] (LocalOrder S))).mul ((eta_unit S).pow k)
  let u : (LocalOrder S) := value (gen S) U+4*(↑w⁻¹ : (LocalOrder S))*v
  have hu4 : (redFour S) u=value (resGen S) U := by
    simp only [u,map_add,(redFour_value S),map_mul,map_ofNat,(four_zero S),zero_mul,add_zero]
  have hu := (units_from_four S) (hu4.symm ▸ hU)
  have hD : (D:(LocalOrder S))≠0 := by
    rw [hd]
    exact mul_ne_zero (Du.isUnit.map (algebraMap ℤ_[2] (LocalOrder S))).ne_zero (pow_ne_zero _ (by norm_num))
  have hd' : (D:(LocalField S))≠0 := by
    simpa only [map_intCast] using (map_ne_zero_iff _ (IsFractionRing.injective (LocalOrder S) (LocalField S))).mpr hD
  have hram : (pi S)^(a+r)=(2*(eta S))^k := by rw [hk,pow_mul,(pi_ram S)]
  have hwp : (D:(LocalOrder S))*(pi S)^(a+r)=2^(d+k)*(w:(LocalOrder S)) := by
    rw [hd,hram,mul_pow,pow_add,hw]
    ring
  have hw1 : (w:(LocalOrder S))*(↑w⁻¹:(LocalOrder S))=1 := by
    rw [←Units.val_mul,mul_inv_cancel]; rfl
  have hmul : (D:(LocalOrder S))*(pi S)^(a+r)*(4*(↑w⁻¹:(LocalOrder S))*v)=2^(d+k+2)*v := by
    rw [hwp,pow_add (2:(LocalOrder S)) (d+k) 2,show (2:(LocalOrder S))^2=4 by norm_num]
    linear_combination 4*2^(d+k)*v*hw1
  have hA : N*(pi S)^r=(D:(LocalOrder S))*(pi S)^(a+r)*u := by
    unfold u
    rw [mul_add,hmul,hram]
    exact hv
  have hB : N=(D:(LocalOrder S))*(u*(pi S)^a) := by
    apply mul_right_cancel₀ (pow_ne_zero r (pi_prime S).ne_zero)
    rw [hA,pow_add]
    ring
  refine ⟨u,hu,hu4,(div_eq_iff hd').mpr ?_⟩
  conv_lhs => rw [hB]
  rw [map_mul,map_intCast,mul_comm]

theorem row_unit {U V : Row} (h : mulResidue S U V=scalar 1) :
    IsUnit (value (resGen S) U) := by
  apply IsUnit.of_mul_eq_one (b:=value (resGen S) V)
  rw [←value_mulResidue S (resGen_eq S),h,value_scalar,Int.cast_one]

theorem global_witness {a r k d : ℕ} {D odd : ℤ} {U V N : Row}
    (hk : a+r=4*k) (hd : D=2^d*odd) (ho : ¬(2:ℤ)∣odd)
    (hu : mulResidue S U V=scalar 1)
    (he : rem (Smooth.product S.octic N (rowPower S.octic parameterRow r)) (2^(d+k+2)) =
      rem (scaleRow (D*2^k) (Smooth.product S.octic (rowPower S.octic S.etaRow k) U)) (2^(d+k+2))) :
    Witness S a U (value (uniformRoot S) N/(D:LocalField S)) := by
  obtain ⟨Du,hDu⟩ := oddUnit odd ho
  have hd' : (D:LocalOrder S)=algebraMap ℤ_[2] (LocalOrder S) (Du:ℤ_[2])*2^d := by
    rw [hd,hDu,map_intCast,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,mul_comm]
  obtain ⟨v,hv⟩ := same_remainders S _ _ _ he
  simp only [Smooth.product_value (gen_eq S),value_powerRow (gen_eq S),value_parameter,
    value_scaleRow,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat] at hv
  have hh : ∃ v : LocalOrder S, value (gen S) N*pi S^r=
      (D:LocalOrder S)*(2*eta S)^k*value (gen S) U+2^(d+k+2)*v := by
    refine ⟨v,?_⟩
    unfold pi eta
    rw [mul_pow]
    convert hv using 1 <;> ring
  have hp := normalize S hk (value (gen S) N) D Du hd' _ (row_unit S hu) hh
  simpa only [value_map,uniformRoot] using hp

end
end FctCubeSeven.OcticTwo

end JoinOcticTwoNormalize

section JoinOcticTwoContact

/-! Transfer the normalized leading unit from an integer centre to
its entire dyadic contact chart. The denominator does not enter
this step: integrality follows directly from the original monic octic. -/
namespace FctCubeSeven.OcticTwo
open KleinTensor C5.Octic C5.Octic.Row IsLocalRing
noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

variable {S : Profile} {i : Fin 4}

theorem Link.integral_origin (l : Link S i) :
    ∃ z : LocalOrder S, algebraMap (LocalOrder S) (LocalField S) z=l.origin := by
  apply IsIntegrallyClosed.algebraMap_eq_of_integral
  refine ⟨Smooth.form (LocalOrder S) (Smooth.original i),Smooth.form_monic _ _,?_⟩
  change Polynomial.aeval l.origin (Smooth.form (LocalOrder S) (Smooth.original i))=0
  rw [Smooth.form_eval,l.origin_eq,sub_self]

private theorem unit_shift (u v : LocalOrder S) (hu : IsUnit u) : IsUnit (u+4*v) := by
  let J := maximalIdeal (LocalOrder S)
  have h2 : (2 : LocalOrder S) ∈ J := by
    change (2 : LocalOrder S) ∈ maximalIdeal (LocalOrder S)
    rw [maximal_eq,cut,Ideal.mem_span_singleton,←two_factor S]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : (4:ℕ)≠0)) _
  have h4 : (4 : LocalOrder S) ∈ J := by
    rw [show (4 : LocalOrder S)=2*2 by norm_num]
    exact J.mul_mem_right _ h2
  rw [←notMem_maximalIdeal] at hu ⊢
  intro h
  apply hu
  simpa only [add_sub_cancel_right] using J.sub_mem h (J.mul_mem_right v h4)

theorem Witness.shift {a k M : ℕ} {U : Row} {x : LocalField S}
    (hw : Witness S a U x) (hk : a≤4*k) (hm : k+2≤M) (e : LocalOrder S) :
    Witness S a U (x+algebraMap (LocalOrder S) (LocalField S) (2^M*e)) := by
  obtain ⟨u,hu,hr,rfl⟩ := hw.factored
  obtain ⟨b,hb⟩ := pow_dvd_pow (2:LocalOrder S) hm
  have hdiv : pi S^a∣(2:LocalOrder S)^k := by
    rw [←two_factor S,mul_pow,←pow_mul]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ hk) _
  obtain ⟨c,hc⟩ := hdiv
  let z := c*b*e
  refine ⟨u+4*z,unit_shift u z hu,?_,?_⟩
  · rw [map_add,map_mul,map_ofNat,four_zero,zero_mul,add_zero,hr]
  · rw [←map_add,hb,pow_add,hc]
    congr 1
    unfold z
    ring

theorem map_cubic (E : Entry) {A B : Type} [CommRing A] [CommRing B] (f : A→+*B)
    (t x y z : A) :
    f (E.cub t ![x,y,z])=E.cub (f t) ![f x,f y,f z] := by
  change f (Form3.val (value t) E.N x y z)=Form3.val (value (f t)) E.N (f x) (f y) (f z)
  simp only [Form3.val,map_add,map_mul,map_pow,value_map]

private theorem move_contact {R : Type} [CommRing R] (E : Entry)
    (t x y z dx dy dz X Y Z w : R) (M : ℕ) :
    ∃ e : R,
      E.cub t ![x+dx*2^M*w,y+dy*2^M*w,z+dz*2^M*w]*E.cub t ![X,Y,Z] =
        E.cub t ![x,y,z]*E.cub t ![X,Y,Z]+2^M*e := by
  let I : Ideal R := Ideal.span {(2:R)^M}
  let f := Ideal.Quotient.mk I
  have h2 : f ((2:R)^M)=0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hp : E.cub t ![x+dx*2^M*w,y+dy*2^M*w,z+dz*2^M*w]*E.cub t ![X,Y,Z] -
      E.cub t ![x,y,z]*E.cub t ![X,Y,Z] ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simp only [←show f=Ideal.Quotient.mk I from rfl,map_sub,map_mul,map_add,map_cubic,
      h2,mul_zero,zero_mul,add_zero,sub_self]
  obtain ⟨v,hv⟩ := Ideal.mem_span_singleton.mp hp
  exact ⟨v,(sub_eq_iff_eq_add.mp hv).trans (add_comm _ _)⟩

theorem contact_witness (l : Link S i) (E : Entry) {a k M : ℕ} {U : Row}
    (hk : a≤4*k) (hm : k+2≤M) (x y z dx dy dz X Y Z : ℤ) (w : ℤ_[2])
    (hw : Witness S a U
      (E.cub l.origin ![(x:LocalField S),(y:LocalField S),(z:LocalField S)] *
        E.cub l.origin ![(X:LocalField S),(Y:LocalField S),(Z:LocalField S)])) :
    Witness S a U
      (E.cub l.origin ![(x:LocalField S)+((dx:LocalField S)*2^M)*algebraMap ℚ_[2] (LocalField S) (w:ℚ_[2]),
        (y:LocalField S)+((dy:LocalField S)*2^M)*algebraMap ℚ_[2] (LocalField S) (w:ℚ_[2]),
        (z:LocalField S)+((dz:LocalField S)*2^M)*algebraMap ℚ_[2] (LocalField S) (w:ℚ_[2])] *
          E.cub l.origin ![(X:LocalField S),(Y:LocalField S),(Z:LocalField S)]) := by
  obtain ⟨t,ht⟩ := l.integral_origin
  obtain ⟨e,he⟩ := move_contact E t x y z dx dy dz X Y Z
    (algebraMap ℤ_[2] (LocalOrder S) w) M
  have hw' : algebraMap (LocalOrder S) (LocalField S) (algebraMap ℤ_[2] (LocalOrder S) w)=
      algebraMap ℚ_[2] (LocalField S) (w:ℚ_[2]) := by
    rw [←IsScalarTower.algebraMap_apply ℤ_[2] (LocalOrder S) (LocalField S),
      IsScalarTower.algebraMap_apply ℤ_[2] ℚ_[2] (LocalField S),PadicInt.algebraMap_apply]
  have he' := congrArg (algebraMap (LocalOrder S) (LocalField S)) he
  simp only [map_add,map_mul,map_cubic,map_intCast,map_pow,map_ofNat,hw',ht] at he'
  rw [he']
  simpa only [map_mul,map_pow,map_ofNat] using hw.shift hk hm e

end
end FctCubeSeven.OcticTwo

end JoinOcticTwoContact

section JoinOcticTwoSeven

/-! Unpack the simultaneous four global markers and three local tests.
All seven bits, including the leading global one, are retained. -/
namespace FctCubeSeven.OcticTwo
open C5.Octic C5.Octic.Row
noncomputable section

private def bit (b : Bool) : ℕ := if b then 1 else 0

private def assemble (a b c d e f g : Bool) : Fin 128 :=
  ⟨bit a+2*(bit b+2*(bit c+2*(bit d+2*(bit e+2*(bit f+2*bit g))))),
    by have h : ∀ x, bit x≤1 := by decide
       have ha:=h a; have hb:=h b; have hc:=h c; have hd:=h d
       have he:=h e; have hf:=h f; have hg:=h g
       omega⟩

private theorem assemble_bits (a b c d e f g : Bool) :
    let n := assemble a b c d e f g
    n.val.testBit 0=a ∧ n.val.testBit 1=b ∧ n.val.testBit 2=c ∧ n.val.testBit 3=d ∧
      n.val.testBit 4=e ∧ n.val.testBit 5=f ∧ n.val.testBit 6=g := by
  revert a b c d e f g
  decide +kernel

def selectedRows (S : Profile) (R : Fin 7→Row) (n : Fin 128) : Row :=
  (List.finRange 7).foldl
    (fun r i => mulResidue S r (includeRow (n.val.testBit i.val) (R i))) (scalar 1)

def selectedOrder (O : Fin 7→ℕ) (n : Fin 128) : ℕ :=
  (List.finRange 7).foldl (fun m i => m + if n.val.testBit i.val then O i else 0) 0

def pick {A : Type} [One A] (b : Bool) (x : A) : A := if b then x else 1

private def selectedProduct (S : Profile) (X : Fin 7→LocalField S) (n : Fin 128) : LocalField S :=
  (List.finRange 7).foldl (fun x i => x*pick (n.val.testBit i.val) (X i)) 1

private theorem selected_witness (S : Profile) (R : Fin 7→Row) (O : Fin 7→ℕ)
    (X : Fin 7 → LocalField S) (n : Fin 128)
    (h : ∀ i, Witness S (O i) (R i) (X i)) :
    Witness S (selectedOrder O n) (selectedRows S R n) (selectedProduct S X n) := by
  have aux (L : List (Fin 7)) (m : ℕ) (r : Row) (x : LocalField S) (hx : Witness S m r x) :
      Witness S
        (L.foldl (fun a i => a + if n.val.testBit i.val then O i else 0) m)
        (L.foldl (fun a i => mulResidue S a (includeRow (n.val.testBit i.val) (R i))) r)
        (L.foldl (fun a i => a*pick (n.val.testBit i.val) (X i)) x) := by
    induction L generalizing m r x with
    | nil => exact hx
    | cons j L ih =>
      simp only [List.foldl_cons]
      exact ih _ _ _ (hx.mul ((h j).choose _))
  apply aux (List.finRange 7) 0 (scalar 1) 1
  exact ⟨1,isUnit_one,by simp [value_scalar],by simp⟩

private theorem select_seven (S : Profile) (A : Fin 4→LocalField S) (T : Fin 3→LocalField S)
    (e : Fin 4→Bool) (b c d : Bool) :
    selectedProduct S ![A 0,A 1,A 2,A 3,T 0,T 1,T 2] (assemble (e 0) (e 1) (e 2) (e 3) b c d)=
      (∏ i, pick (e i) (A i))*(pick b (T 0)*pick c (T 1)*pick d (T 2)) := by
  let n := assemble (e 0) (e 1) (e 2) (e 3) b c d
  obtain ⟨a0,a1,a2,a3,a4,a5,a6⟩ := assemble_bits (e 0) (e 1) (e 2) (e 3) b c d
  change 1*pick (n.val.testBit 0) (A 0)*pick (n.val.testBit 1) (A 1)*
    pick (n.val.testBit 2) (A 2)*pick (n.val.testBit 3) (A 3)*pick (n.val.testBit 4) (T 0)*
    pick (n.val.testBit 5) (T 1)*pick (n.val.testBit 6) (T 2)=_
  rw [a0,a1,a2,a3,a4,a5,a6,Fin.prod_univ_four,one_mul]
  simp only [mul_assoc]

theorem seven_bits (S : Profile) (R : Fin 7→Row) (O : Fin 7→ℕ) (P : Fin 128→Bool)
    (hp : ∀ n, Nat.mod (selectedOrder O n) 2=0 → P n=true)
    (ht : ∀ (n : Fin 128) (b c : Bool) (t : Fin 256), P n=true →
      corrected S (selectedRows S R n) b c=mulResidue S (digits 2 t.val) (digits 2 t.val) → n=0)
    (A : Fin 4→LocalField S) (T : Fin 3→LocalField S)
    (ha : ∀ i : Fin 4, Witness S (O (Fin.castLE (by decide : (4:ℕ)≤7) i))
      (R (Fin.castLE (by decide : (4:ℕ)≤7) i)) (A i))
    (hb : ∀ i : Fin 3, Witness S (O (Fin.natAdd 4 i)) (R (Fin.natAdd 4 i)) (T i))
    (e : Fin 4→Bool) (b c d : Bool)
    (hs : ScalarSquare ((∏ i, pick (e i) (A i))*(pick b (T 0)*pick c (T 1)*pick d (T 2)))) :
    b=false ∧ c=false ∧ d=false ∧ ∀ i,e i=false := by
  let n := assemble (e 0) (e 1) (e 2) (e 3) b c d
  let X : Fin 7→LocalField S := ![A 0,A 1,A 2,A 3,T 0,T 1,T 2]
  have hw (j : Fin 7) : Witness S (O j) (R j) (X j) := by
    fin_cases j
    · exact ha 0
    · exact ha 1
    · exact ha 2
    · exact ha 3
    · exact hb 0
    · exact hb 1
    · exact hb 2
  rw [←select_seven S A T e b c d] at hs
  obtain ⟨hm,u,v,z,hz⟩ := obstruction S (selected_witness S R O X n hw) hs
  have hn := ht n u v z (hp n (Nat.mod_eq_zero_of_dvd (even_iff_two_dvd.mp hm))) hz
  have h : ∀ j, n.val.testBit j=false := by
    intro j
    rw [hn]
    exact Nat.zero_testBit j
  obtain ⟨a0,a1,a2,a3,a4,a5,a6⟩ := assemble_bits (e 0) (e 1) (e 2) (e 3) b c d
  refine ⟨a4.symm.trans (h 4),a5.symm.trans (h 5),a6.symm.trans (h 6),?_⟩
  intro j
  fin_cases j
  · exact a0.symm.trans (h 0)
  · exact a1.symm.trans (h 1)
  · exact a2.symm.trans (h 2)
  · exact a3.symm.trans (h 3)

end
end FctCubeSeven.OcticTwo

end JoinOcticTwoSeven
