import Conjectures.Goldbach.FctCube7.C7DyadicOrder

/-! The concrete residue ring modulo four and the link from actual
squares in it to the independent 256-entry finite enumeration. -/
namespace FctCubeSeven.C7.Dyadic

open Polynomial C5.Octic C5.Octic.Row Module
noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance : Fact (1 < (4:ℕ)) := ⟨by decide⟩

def resPoly : (ZMod 4)[X] := Smooth.form (ZMod 4) octic
abbrev ModFour := AdjoinRoot resPoly
def resGen : ModFour := AdjoinRoot.root resPoly

private theorem res_monic : resPoly.Monic := Smooth.form_monic _ _
private theorem res_degree : resPoly.natDegree=8 := Smooth.form_degree _ _

private theorem resScalar_inj : Function.Injective (AdjoinRoot.of resPoly) :=
  AdjoinRoot.of.injective_of_monic_of_degree_pos res_monic
    (Polynomial.natDegree_pos_iff_degree_pos.mp (by rw [res_degree];decide))

instance : CharP ModFour 4 := charP_of_injective_ringHom resScalar_inj 4

theorem resGen_eq : resGen^8=value resGen octic := by
  have e := AdjoinRoot.mk_self (f:=resPoly)
  change AdjoinRoot.mk resPoly (X^8-value X octic)=0 at e
  rw [map_sub,map_pow,AdjoinRoot.mk_X,value_map,AdjoinRoot.mk_X,sub_eq_zero] at e
  exact e

def redScalar : ℤ_[2] →+* ModFour :=
  (AdjoinRoot.of resPoly).comp (PadicInt.toZModPow (p:=2) 2)

private theorem local_eval : octicPoly.eval₂ redScalar resGen=0 := by
  change (eval₂RingHom redScalar resGen) (X^8-value X octic)=0
  rw [map_sub,map_pow,value_map,coe_eval₂RingHom,eval₂_X,sub_eq_zero]
  exact resGen_eq

def redFour : LocalOrder →+* ModFour := AdjoinRoot.lift redScalar resGen local_eval

theorem redFour_gen : redFour gen=resGen := AdjoinRoot.lift_root local_eval

theorem redFour_base (a : ℤ_[2]) : redFour (algebraMap ℤ_[2] LocalOrder a)=redScalar a :=
  AdjoinRoot.lift_of local_eval

theorem redFour_value (u : Row) : redFour (value gen u)=value resGen u := by
  rw [value_map,redFour_gen]

theorem four_zero : (4:ModFour)=0 := CharP.cast_eq_zero _ 4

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
  congr 1 <;> assumption

private theorem coord_rem (u : Row) (i : Fin 8) :
    coord (rem u 4) i=Int.emod (coord u i) 4 := by fin_cases i <;> rfl

private theorem rem_idempotent (r : Row) (k : ℕ) : rem (rem r k) k=rem r k := by
  cases r
  simp [rem,Int.emod_emod]

private theorem reduced_mul (u v : Row) : rem (mulResidue u v) 4=mulResidue u v :=
  rem_idempotent _ 4

private def resBasis : Basis (Fin 8) (ZMod 4) ModFour :=
  (AdjoinRoot.powerBasis' res_monic).basis.reindex (finCongr res_degree)

private theorem resBasis_eval (i : Fin 8) : resBasis i=resGen^i.val := by
  rw [resBasis,Basis.reindex_apply,PowerBasis.basis_eq_pow]
  rfl

private theorem sum_vector (a : Fin 8 → ℤ) :
    (∑ i, (a i:ZMod 4) • resBasis i)=
      value resGen ⟨a 0,a 1,a 2,a 3,a 4,a 5,a 6,a 7⟩ := by
  simp [Fin.sum_univ_succ,resBasis_eval,Algebra.smul_def,value]
  ring

private theorem row_eval (u : Row) :
    value resGen u=∑ i, (coord u i:ZMod 4) • resBasis i := by
  have h := (sum_vector (coord u)).symm
  cases u
  exact h

theorem rem_eq_of_value_eq {u v : Row} (h : value resGen u=value resGen v) :
    rem u 4=rem v 4 := by
  apply coord_ext
  intro i
  have e := congrArg (fun x : ModFour => resBasis.repr x i) h
  rw [row_eval u,row_eval v,Basis.repr_sum_self,Basis.repr_sum_self] at e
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
  simp only [divBit,←Int.natCast_emod,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (h _)]

theorem square_cover (w : ModFour) :
    ∃ r : Fin 256, w^2=value resGen (mulResidue (digits 2 r.val) (digits 2 r.val)) := by
  let c (i : Fin 8) := (resBasis.repr w i).val
  let d (i : Fin 8) := Nat.mod (c i) 2
  have dh (i : Fin 8) : d i<2 := Nat.mod_lt _ (by decide)
  let r : Fin 256 := ⟨mask d,mask_bound d dh⟩
  let v : ModFour := ∑ i : Fin 8, ((c i/2:ℕ):ZMod 4) • resBasis i
  have he (i : Fin 8) : resBasis.repr w i=(d i:ZMod 4)+2*((c i/2:ℕ):ZMod 4) := by
    have eq : c i=d i+2*(c i/2) := (Nat.mod_add_div _ _).symm
    have h := congrArg (fun n : ℕ => (n:ZMod 4)) eq
    simpa only [c,ZMod.natCast_zmod_val,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using h
  have h := resBasis.sum_repr w
  simp only [he,add_smul,mul_smul,
    Finset.sum_add_distrib,←Finset.smul_sum] at h
  have hc :
      (∑ i : Fin 8, (d i:ZMod 4) • resBasis i)=value resGen (digits 2 r.val) := by
    simpa only [r,mask_digits d dh,Int.cast_natCast] using (sum_vector (fun i => (d i:ℤ)))
  change (∑ i : Fin 8, (d i:ZMod 4) • resBasis i)+(2:ZMod 4) • v=w at h
  rw [hc,Algebra.smul_def,map_ofNat] at h
  refine ⟨r,?_⟩
  rw [←h,value_mulResidue resGen_eq]
  linear_combination (v*value resGen (digits 2 r.val)+v^2)*four_zero

theorem actual_square_obstruction (n : Fin 64) (b c : Bool)
    (h : IsSquare (value resGen (scalarCorrection n b c))) :
    n=0 := by
  obtain ⟨w,hw⟩ := (isSquare_iff_exists_sq _).mp h
  obtain ⟨r,hr⟩ := square_cover w
  have hh := rem_eq_of_value_eq (hw.trans hr)
  have hn : rem (scalarCorrection n b c) 4=scalarCorrection n b c := reduced_mul _ _
  rw [hn,reduced_mul] at hh
  exact residue_obstruction n b c r hh

end
end FctCubeSeven.C7.Dyadic
