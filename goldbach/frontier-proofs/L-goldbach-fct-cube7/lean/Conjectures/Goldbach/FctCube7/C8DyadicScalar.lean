import Conjectures.Goldbach.FctCube7.C8DyadicResidue
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-! Strip a rational dyadic scalar from a square in the actual C8
fraction field. Retain both possible odd scalar residues. -/
namespace FctCubeSeven.C8.Dyadic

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
end FctCubeSeven.C8.Dyadic
