import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Polynomial.Tower
import Conjectures.Goldbach.FctCube7.Pack0001
import Mathlib.Algebra.BigOperators.Field

section

/-! The C10 septic Newton edge and distinct norms in its weighted power basis. -/
namespace FctCubeSeven.GridFrames.C10Dyadic

open scoped Classical BigOperators

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

private theorem short_sum {L:Type*} [NormedField L] [IsUltrametricDist L]
    {ι:Type*} {z:ι→L} {s:Finset ι} {r:ℝ} (hr:0<r) (h:∀ i∈s, ‖z i‖<r) :
    ‖∑ i∈s,z i‖<r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert i u hi ih =>
    rw [Finset.sum_insert hi]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt
      (h _ (Finset.mem_insert_self _ _)) (ih (fun j hj=>h _ (Finset.mem_insert_of_mem hj))))

private theorem tail_bound {r c:ℝ} (hr:0≤r) (_hc:0≤c)
    {n:ℕ} (hn:0<n) (hn':n<7)
    (hlo:n≤3 → c≤1/4) (hhi:3<n → c≤1/2) :
    c*r^n<max (r^7) (1/4) := by
  have hc1 : c≤1 := by by_cases h:n≤3 <;> first | linarith [hlo h] | linarith [hhi (by omega)]
  by_cases hr1:1<r
  · exact ((mul_le_mul_of_nonneg_right hc1 (pow_nonneg hr _)).trans_lt
      (by simpa using pow_lt_pow_right₀ hr1 hn')).trans_le (le_max_left _ _)
  have hr1' : r≤1 := le_of_not_gt hr1
  by_cases hs:r^7≤(1/4:ℝ)
  · have hlt : r<1 := by
      rcases hr1'.lt_or_eq with h|h
      · exact h
      rw [h,one_pow] at hs
      linarith
    have h1 : r^n<1 := pow_lt_one₀ hr hlt (Nat.ne_of_gt hn)
    by_cases has:n≤3
    · exact ((mul_le_mul_of_nonneg_right (hlo has) (pow_nonneg hr _)).trans_lt
        (by simpa only [mul_one] using mul_lt_mul_of_pos_left h1 (by norm_num : (0:ℝ)<1/4))).trans_le
          (le_max_right _ _)
    have h8 : r^8<1/4 := by
      rw [pow_succ]
      exact (mul_le_mul_of_nonneg_right hs hr).trans_lt (by nlinarith)
    have h4 : r^4<1/2 := by
      apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
      rw [←pow_mul,show 4*2=8 by decide]
      nlinarith
    have hN := (pow_le_pow_of_le_one hr hr1' (by omega : 4≤n)).trans_lt h4
    exact ((mul_le_mul_of_nonneg_right (hhi (by omega)) (pow_nonneg hr _)).trans_lt
      (by nlinarith)).trans_le (le_max_right _ _)
  have hs' : (1/4:ℝ)<r^7 := lt_of_not_ge hs
  by_cases has:n≤3
  · have hm : c*r^n≤1/4 := by
      calc
        _ ≤ (1/4)*r^n := mul_le_mul_of_nonneg_right (hlo has) (pow_nonneg hr _)
        _ ≤ 1/4 := by simpa using
          mul_le_mul_of_nonneg_left (pow_le_one₀ hr hr1') (by norm_num : (0:ℝ)≤1/4)
    exact (hm.trans_lt hs').trans_le (le_max_left _ _)
  have h6 := hs'.trans_le (pow_le_pow_of_le_one hr hr1' (by decide : (6:ℕ)≤7))
  have h3 : (1/2:ℝ)<r^3 := by
    apply lt_of_pow_lt_pow_left₀ 2 (pow_nonneg hr _)
    rw [←pow_mul,show 3*2=6 by decide]
    nlinarith
  have hp : 1/2<r^(7-n) := h3.trans_le (pow_le_pow_of_le_one hr hr1' (by omega))
  have hr' : 0<r := by
    rcases hr.lt_or_eq with h|h
    · exact h
    rw [←h,zero_pow (by decide : (7:ℕ)≠0)] at hs'
    linarith
  have hh := mul_lt_mul_of_pos_right ((hhi (by omega)).trans_lt hp) (pow_pos hr' n)
  rw [←pow_add,Nat.sub_add_cancel (by omega : n≤7)] at hh
  exact hh.trans_le (le_max_left _ _)

theorem septic_norm {L:Type*} [NormedField L] [IsUltrametricDist L] {t c₀:L}
    (c:Fin 6→L) (h0:‖c₀‖=1/4)
    (hlo:∀ i : Fin 6, i.val < 3 → ‖c i‖≤1/4)
    (hhi:∀ i : Fin 6, 3 ≤ i.val → ‖c i‖≤1/2)
    (h:t^7+c₀+(∑ i:Fin 6,c i*t^(i.val+1))=0) :
    ‖t‖^7=1/4 := by
  have hs : ‖∑ i:Fin 6,c i*t^(i.val+1)‖<max (‖t‖^7) (1/4) := by
    apply short_sum (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/4) (le_max_right _ _))
    intro i _
    rw [norm_mul,norm_pow]
    exact tail_bound (n:=i.val+1) (norm_nonneg _) (norm_nonneg _) (by omega) (by omega)
      (fun hi=>hlo i (by omega)) (fun hi=>hhi i (by omega))
  have he : t^7+c₀= -(∑ i:Fin 6,c i*t^(i.val+1)) := eq_neg_of_add_eq_zero_left h
  have hh : ‖t^7+c₀‖<max ‖t^7‖ ‖c₀‖ := by
    simpa only [he,norm_neg,norm_pow,h0] using hs
  simpa only [norm_pow,h0] using IsUltrametricDist.norm_eq_of_add_norm_lt_max hh

variable {L:Type*} [NormedField L] [NormedAlgebra ℚ_[2] L] [IsUltrametricDist L]

def weight (i:Fin 7) : ℕ := 2*i.val/7
def basisTerm (t:L) (i:Fin 7) : L := t^i.val/(2:L)^weight i

private theorem norm_two : ‖(2:L)‖=1/2 := by
  have h := norm_algebraMap' L (2:ℚ_[2])
  rw [map_ofNat] at h
  rw [h]
  simpa only [Nat.cast_ofNat,one_div] using (Padic.norm_p (p:=2))

theorem basis_norm {t:L} (ht:‖t‖^7=1/4) (i:Fin 7) :
    ‖basisTerm t i‖^7 = (2:ℝ)^(7*(weight i:ℤ)-2*(i.val:ℤ)) := by
  unfold basisTerm
  rw [norm_div,norm_pow,norm_pow,norm_two,div_pow,←pow_mul,←pow_mul,Nat.mul_comm i.val 7,
    Nat.mul_comm (weight i) 7,pow_mul _ 7,pow_mul _ 7,ht]
  have h1 : (1/4:ℝ)^i.val=(2:ℝ)^(-2*(i.val:ℤ)) := by
    rw [zpow_mul,zpow_natCast]
    norm_num
  have h2 : (((1:ℝ)/2)^7)^weight i = (2:ℝ)^(-7*(weight i:ℤ)) := by
    rw [zpow_mul,zpow_natCast]
    norm_num
  rw [h1,h2,←zpow_sub₀ (by norm_num : (2:ℝ)≠0)]
  congr 1
  ring

theorem summand_norm {t:L} (ht:‖t‖^7=1/4) {a:ℚ_[2]} (ha:a≠0) (i:Fin 7) :
    ‖algebraMap ℚ_[2] L a*basisTerm t i‖^7=
      (2:ℝ)^(7*(-a.valuation+(weight i:ℤ))-2*(i.val:ℤ)) := by
  rw [norm_mul,mul_pow,norm_algebraMap',Padic.norm_eq_zpow_neg_valuation ha,basis_norm ht]
  simp only [Nat.cast_ofNat]
  rw [←zpow_natCast ((2:ℝ)^(-a.valuation)) 7,←zpow_mul,←zpow_add₀ (by norm_num : (2:ℝ)≠0)]
  congr 1
  ring

theorem basis_norm_distinct {t:L} (ht:‖t‖^7=1/4) {a b:ℚ_[2]} (ha:a≠0) (hb:b≠0)
    {i j:Fin 7} (hij:i≠j) :
    ‖algebraMap ℚ_[2] L a*basisTerm t i‖≠‖algebraMap ℚ_[2] L b*basisTerm t j‖ := by
  intro h
  have he := congrArg (fun x:ℝ=>x^7) h
  simp only [summand_norm ht ha,summand_norm ht hb] at he
  have hh := (zpow_right_inj₀ (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≠1)).mp he
  apply hij
  apply Fin.ext
  have h₁ := i.isLt
  have h₂ := j.isLt
  omega

theorem coefficient_integral {t:L} (ht:‖t‖^7=1/4) {a:Fin 7→ℚ_[2]}
    (h:‖∑ i:Fin 7, algebraMap ℚ_[2] L (a i)*basisTerm t i‖≤1) :
    ∀ i:Fin 7, ‖a i‖≤1 := by
  let z := fun i:Fin 7=>algebraMap ℚ_[2] L (a i)*basisTerm t i
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image (Finset.univ:Finset (Fin 7))
    (fun i=>‖z i‖) Finset.univ_nonempty
  have hbound : ‖z j‖≤1 := by
    by_contra! hno
    have haj : a j≠0 := by
      intro he
      simp [z,he] at hno
      linarith
    have ht' : ∀ i∈Finset.univ.erase j, ‖z i‖<‖z j‖ := by
      intro i hi
      have hij := (Finset.mem_erase.mp hi).1
      by_cases hi':a i=0
      · simpa [z,hi'] using (show 0<‖z j‖ by linarith)
      exact (hj i (Finset.mem_univ _)).lt_of_ne (basis_norm_distinct ht hi' haj hij)
    have hs := short_sum (show 0<‖z j‖ by linarith) ht'
    have hf := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (Ne.symm hs.ne) (x:=z j)
    have hsum : ‖∑ i:Fin 7,z i‖=‖z j‖ := by
      rw [← Finset.add_sum_erase _ z (Finset.mem_univ j),hf,max_eq_left hs.le]
    exact hno.not_ge (hsum ▸ h)
  intro i
  by_contra! hi
  have ha : a i≠0 := fun he=>by
    simp [he] at hi
    linarith
  have hn : (a i).valuation < 0 := lt_of_not_ge (mt (Padic.norm_le_one_iff_val_nonneg _).mpr hi.not_ge)
  have h7 : ‖z i‖^7≤1 := by
    simpa using pow_le_pow_left₀ (norm_nonneg _) ((hj i (Finset.mem_univ _)).trans hbound) 7
  have hr := summand_norm ht ha i
  change ‖z i‖^7=_ at hr
  rw [hr,←zpow_zero (2:ℝ),zpow_le_zpow_iff_right₀ (by norm_num : (1:ℝ)<2)] at h7
  unfold weight at h7
  have hq := Nat.mod_lt (2*i.val) (by decide : 0<7)
  have hd := Nat.mod_add_div (2*i.val) 7
  omega

end
end FctCubeSeven.GridFrames.C10Dyadic

end

section

/-! A square root fixed by the stabilizer of the septic root has coordinates
    in the weighted power basis, and bounded norm makes them padic integers. -/
namespace FctCubeSeven.GridFrames.C10Dyadic

open Polynomial IntermediateField
open scoped Classical BigOperators

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

variable {L:Type*} [NormedField L] [NormedAlgebra ℚ_[2] L] [IsUltrametricDist L]

theorem in_septic {t u:L} [IsAlgClosure ℚ_[2] L]
    (hf:∀ g:Gal(L/ℚ_[2]), g t=t → g u=u) :
    u ∈ ℚ_[2]⟮t⟯ := by
  rw [←InfiniteGalois.fixedField_fixingSubgroup (ℚ_[2]⟮t⟯),IntermediateField.mem_fixedField_iff]
  intro g hg
  apply hf g
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg t
    (IntermediateField.subset_adjoin ℚ_[2] {t} (Set.mem_singleton t))

theorem weighted_repr {t u:L} {g:ℚ_[2][X]} (hg:g.Monic) (hd:g.natDegree=7)
    (ht:g.aeval t=0) (hu:u ∈ ℚ_[2]⟮t⟯) :
    ∃ a:Fin 7→ℚ_[2], u=∑ i:Fin 7,algebraMap ℚ_[2] L (a i)*basisTerm t i := by
  have hInt : IsIntegral ℚ_[2] t := ⟨g,hg,ht⟩
  have hu' : u∈(aeval t : ℚ_[2][X] →ₐ[ℚ_[2]] L).range := by
    rw [←Algebra.adjoin_singleton_eq_range_aeval,
      ←IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hInt.isAlgebraic]
    exact hu
  obtain ⟨p,hp⟩ := hu'
  let r:=p %ₘ g
  have hg1 : g≠1 := by
    intro h
    rw [h,natDegree_one] at hd
    omega
  have hrd : r.natDegree<7 := by
    rw [←hd]
    exact natDegree_modByMonic_lt p hg hg1
  have hval : r.aeval t=u := (aeval_modByMonic_eq_self_of_root ht).trans hp
  refine ⟨fun i=>r.coeff i.val*(2:ℚ_[2])^weight i,?_⟩
  have hr := congrArg (aeval t : ℚ_[2][X] →ₐ[ℚ_[2]] L) (r.as_sum_range_C_mul_X_pow' hrd)
  rw [hval,map_sum,←Fin.sum_univ_eq_sum_range] at hr
  rw [hr]
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_mul,aeval_C,map_pow,aeval_X,basisTerm,map_ofNat]
  have h2 : (2:L)≠0 := by
    have h := (map_ne_zero (algebraMap ℚ_[2] L)).mpr (show (2:ℚ_[2])≠0 by norm_num)
    simpa only [map_ofNat] using h
  field_simp [h2] <;> ring

theorem weighted_integral_repr {t u:L} {g:ℚ_[2][X]} (hg:g.Monic) (hd:g.natDegree=7)
    (ht:g.aeval t=0) (hn:‖t‖^7=1/4) (hu:u∈ℚ_[2]⟮t⟯) (h:‖u‖≤1) :
    ∃ a:Fin 7→ℤ_[2], u=∑ i:Fin 7,algebraMap ℚ_[2] L (a i:ℚ_[2])*basisTerm t i := by
  obtain ⟨a,ha⟩ := weighted_repr hg hd ht hu
  have hh : ‖∑ i:Fin 7,algebraMap ℚ_[2] L (a i)*basisTerm t i‖≤1 := ha ▸ h
  have hai := coefficient_integral hn hh
  exact ⟨fun i=>⟨a i,hai i⟩,ha⟩

end
end FctCubeSeven.GridFrames.C10Dyadic

end

section

/-! The actual rational-factor/septic coefficients at 2 for C10.
    The output supplies the exact norm edge, not just a parity factorization. -/
namespace FctCubeSeven.GridFrames.C10Dyadic

open Polynomial
open scoped Classical BigOperators

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

def rowAtRoot {R:Type*} [CommRing R] (a:R) : Fin 7→R :=
  let c₆ := a-3
  let c₅ := a*c₆
  let c₄ := 14+a*c₅
  let c₃ := a*c₄
  let c₂ := -84+a*c₃
  let c₁ := 112+a*c₂
  let c₀ := -24+a*c₁
  ![c₀,c₁,c₂,c₃,c₄,c₅,c₆]

theorem row_map {R S:Type*} [CommRing R] [CommRing S] (g:R→+*S) (a:R) :
    g ∘ rowAtRoot a=rowAtRoot (g a) := by
  funext i
  fin_cases i <;> simp [rowAtRoot,map_ofNat]

def septicPoly (a:ℚ_[2]) : ℚ_[2][X] :=
  X^7+∑ i:Fin 7,C (rowAtRoot a i)*X^i.val

private theorem tail_degree (a:ℚ_[2]) :
    (∑ i:Fin 7,C (rowAtRoot a i)*X^i.val : ℚ_[2][X]).degree ≤ 6 := by
  refine (degree_sum_le _ _).trans (Finset.sup_le ?_)
  intro i _
  apply (degree_mul_le _ _).trans
  have hC : (C (rowAtRoot a i)).degree ≤ 0 := degree_C_le
  have hX : (X^i.val:ℚ_[2][X]).degree ≤ (6:WithBot ℕ) := by
    rw [degree_X_pow]
    exact_mod_cast (show i.val≤6 by omega)
  simpa only [zero_add] using (add_le_add hC hX)

theorem septic_monic (a:ℚ_[2]) : (septicPoly a).Monic := by
  apply monic_X_pow_add
  exact (tail_degree a).trans_lt (by decide)

theorem septic_degree (a:ℚ_[2]) : (septicPoly a).natDegree=7 := by
  have h := tail_degree a
  have h' : (∑ i:Fin 7,C (rowAtRoot a i)*X^i.val : ℚ_[2][X]).degree <
      (X^7:ℚ_[2][X]).degree := by
    rw [degree_X_pow]
    exact h.trans_lt (by decide)
  unfold septicPoly
  rw [natDegree_add_eq_left_of_degree_lt h',natDegree_X_pow]

theorem factor_with (α:ℤ_[2]) (hα:(f 0).aeval α=0) :
    (f 0).map (Int.castRingHom ℚ_[2])=(X-C (α:ℚ_[2]))*septicPoly (α:ℚ_[2]) := by
  have hb : (f 0).aeval (α:ℚ_[2])=0 := by
    change (f 0).aeval (algebraMap ℤ_[2] ℚ_[2] α)=0
    rw [aeval_algebraMap_apply,hα,map_zero]
  have hC := congrArg (C : ℚ_[2] → ℚ_[2][X]) hb
  simp [f, map_ofNat, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    septicPoly,Fin.sum_univ_succ,rowAtRoot] at hC ⊢
  linear_combination hC

theorem exact_root (j:Fin 3) :
    ∃ x:ℤ_[2], (f j).aeval x=0 ∧ PadicInt.toZModPow (p:=2) 72 x=(centre j:Base) := by
  obtain ⟨w,hw⟩ := root_near j
  refine ⟨(centre j:ℤ_[2])+2^72*w,hw,?_⟩
  simp only [map_add,map_mul,map_pow,map_ofNat,map_intCast,
    show (2:Base)^72=0 by decide +kernel,zero_mul,add_zero]

theorem staged_coeffs {α:ℤ_[2]} (ha:PadicInt.toZModPow (p:=2) 72 α=alphaSeed) :
    PadicInt.toZModPow (p:=2) 72 ∘ rowAtRoot α=septic := by
  rw [row_map,ha]
  decide +kernel

private theorem norm_close_int {x y:ℤ_[2]} {n:ℕ}
    (h:PadicInt.toZModPow n x=PadicInt.toZModPow n y) :
    ‖x-y‖≤(2:ℝ)^(-(n:ℤ)) := by
  have hh : x-y∈RingHom.ker (PadicInt.toZModPow (p:=2) n) := by
    rw [RingHom.mem_ker,map_sub,h,sub_self]
  rw [PadicInt.ker_toZModPow] at hh
  exact (PadicInt.norm_le_pow_iff_mem_span_pow _ _).mpr hh

theorem septic_limits {α:ℤ_[2]} (ha:PadicInt.toZModPow (p:=2) 3 α=(5:ZMod 8)) :
    ‖rowAtRoot α 0‖=1/4 ∧
    (∀ i:Fin 6, i.val<3 → ‖rowAtRoot α i.succ‖≤1/4) ∧
    (∀ i:Fin 6, 3 ≤ i.val → ‖rowAtRoot α i.succ‖≤1/2) := by
  let a : Fin 7→ℤ_[2] := ![4,4,4,0,0,2,2]
  have hmap : PadicInt.toZModPow (p:=2) 3 ∘ rowAtRoot α=
      PadicInt.toZModPow (p:=2) 3 ∘ a := by
    rw [row_map,ha]
    funext i
    fin_cases i <;> simp [Function.comp_def,a,map_ofNat] <;> decide +kernel
  have h (i:Fin 7) : ‖rowAtRoot α i-a i‖≤1/8 := by
    have h := norm_close_int (congrFun hmap i)
    norm_num at h ⊢
    exact h
  have h2 : ‖(2:ℤ_[2])‖=1/2 := by
    simpa only [Nat.cast_ofNat,one_div] using (PadicInt.norm_p (p:=2))
  have h4 : ‖(4:ℤ_[2])‖=1/4 := by rw [show (4:ℤ_[2])=2^2 by norm_num,norm_pow,h2];norm_num
  have hbnd (i:Fin 7) := (IsUltrametricDist.norm_add_le_max
    (rowAtRoot α i-a i) (a i)).trans (max_le_max (h i) le_rfl)
  simp only [sub_add_cancel] at hbnd
  refine ⟨?_,?_,?_⟩
  · have h4' : ‖a 0‖=1/4 := h4
    have hlt := (h 0).trans_lt (by norm_num : (1/8:ℝ)<1/4)
    rw [←h4'] at hlt
    have e := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne
    rw [sub_add_cancel,max_eq_right hlt.le,h4'] at e
    exact e
  · intro i hi
    have h := hbnd i.succ
    fin_cases i <;> norm_num at hi <;> apply h.trans <;> norm_num [a,h4,h2]
  · intro i hi
    have h := hbnd i.succ
    fin_cases i <;> norm_num at hi <;> apply h.trans <;> norm_num [a,h4,h2]

end
end FctCubeSeven.GridFrames.C10Dyadic

end

section

/-! Orbit of the roots on a simple-plus-septic factorization, proved by
distinct powers of the dyadic norm, not by counting approximate roots. -/
namespace FctCubeSeven.GridFrames.C10Dyadic

open scoped Classical BigOperators

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

variable {L:Type*} [NormedField L] [CharZero L] [NormedAlgebra ℚ_[2] L] [IsUltrametricDist L]

private theorem sum_short {ι:Type*} (s:Finset ι) (x:ι→L) (r:ℝ) (hr:0<r)
    (h:∀ i∈s,‖x i‖<r) : ‖∑ i∈s,x i‖<r := by
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert i u hi ih =>
    rw [Finset.sum_insert hi]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt
      (h _ (Finset.mem_insert_self _ _)) (ih (fun j hj=>h _ (Finset.mem_insert_of_mem hj))))

theorem weighted_sum_faithful {t:L} (ht:‖t‖^7=1/4)
    (a:Fin 7→ℚ_[2])
    (h:∑ i:Fin 7,algebraMap ℚ_[2] L (a i)*basisTerm t i=0) : ∀ i, a i=0 := by
  let Z:=fun i:Fin 7=>algebraMap ℚ_[2] L (a i)*basisTerm t i
  have ht0 : t≠0 := by
    intro h
    rw [h,norm_zero,zero_pow (by decide : (7:ℕ)≠0)] at ht
    norm_num at ht
  have hnon (i:Fin 7) (hi:a i≠0) : Z i≠0 := by
    apply mul_ne_zero ((map_ne_zero (algebraMap ℚ_[2] L)).mpr hi)
    exact div_ne_zero (pow_ne_zero _ ht0) (pow_ne_zero _ (by norm_num))
  intro i
  by_contra hi
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image (Finset.univ:Finset (Fin 7))
    (fun i=>‖Z i‖) Finset.univ_nonempty
  have hjp := (norm_pos_iff.mpr (hnon i hi)).trans_le (hj i (Finset.mem_univ _))
  have hja : a j≠0 := by intro h; simp [Z,h] at hjp
  have ht' : ∀ i∈Finset.univ.erase j, ‖Z i‖<‖Z j‖ := by
    intro k hk
    have hkj := (Finset.mem_erase.mp hk).1
    by_cases hka:a k=0
    · simpa [Z,hka] using hjp
    exact (hj k (Finset.mem_univ _)).lt_of_ne (basis_norm_distinct ht hka hja hkj)
  have hs := sum_short (Finset.univ.erase j) Z ‖Z j‖ hjp ht'
  have hr := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hs.ne.symm
  have hsum : ‖∑ i:Fin 7,Z i‖=‖Z j‖ := by
    rw [←Finset.add_sum_erase _ Z (Finset.mem_univ j),hr,max_eq_left hs.le]
  change (∑ i:Fin 7,Z i)=0 at h
  rw [h,norm_zero] at hsum
  exact hjp.ne' hsum.symm

end
end FctCubeSeven.GridFrames.C10Dyadic

end

section

/-! Norm errors at most one quarter give exact equality of all seven
    weighted coefficients modulo four. -/
namespace FctCubeSeven.GridFrames.C10Dyadic

open scoped Classical BigOperators

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

variable {L:Type*} [NormedField L] [NormedAlgebra ℚ_[2] L] [IsUltrametricDist L]

def expansion (t:L) (a:Fin 7→ℤ_[2]) : L :=
  ∑ i:Fin 7,algebraMap ℚ_[2] L (a i:ℚ_[2])*basisTerm t i

abbrev modFour : ℤ_[2]→+* ZMod 4 := PadicInt.toZModPow (p:=2) 2

private theorem norm_four : ‖(4:L)‖=1/4 := by
  have h := norm_algebraMap' L (2:ℚ_[2])
  rw [map_ofNat] at h
  have hQ : ‖(2:ℚ_[2])‖=1/2 := by
    simpa only [Nat.cast_ofNat,one_div] using (Padic.norm_p (p:=2))
  have h2 : ‖(2:L)‖=1/2 := h.trans hQ
  rw [show (4:L)=2^2 by norm_num,norm_pow,h2]
  norm_num

theorem approx_modFour {t:L} {a b:Fin 7→ℤ_[2]} (ht:‖t‖^7=1/4)
    (hn:‖expansion t a-expansion t b‖≤1/4) :
    (modFour ∘ a)=(modFour ∘ b) := by
  let d : Fin 7→ℚ_[2] := fun i => ((a i:ℚ_[2])-(b i:ℚ_[2]))/4
  have he : (∑ i:Fin 7,algebraMap ℚ_[2] L (d i)*basisTerm t i) =
      (expansion t a-expansion t b)/4 := by
    rw [expansion,expansion,←Finset.sum_sub_distrib,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    simp only [d,map_div₀,map_ofNat,map_sub]
    ring
  have hh : ‖∑ i:Fin 7,algebraMap ℚ_[2] L (d i)*basisTerm t i‖≤1 := by
    rw [he,norm_div,norm_four,div_le_iff₀ (by norm_num)]
    simpa only [one_mul] using hn
  have hC := coefficient_integral ht hh
  funext i
  have hi := hC i
  have hfourQ : ‖(4:ℚ_[2])‖=1/4 := norm_four
  simp only [d,norm_div,hfourQ,div_le_iff₀ (by norm_num : (0:ℝ)<1/4),one_mul] at hi
  have hi' : ‖a i-b i‖≤ (2:ℝ)^(-(2:ℕ):ℤ) := by
    rw [PadicInt.norm_def,PadicInt.coe_sub]
    norm_num at hi ⊢
    exact hi
  change modFour (a i)=modFour (b i)
  rw [←sub_eq_zero,←map_sub,←RingHom.mem_ker,PadicInt.ker_toZModPow]
  exact (PadicInt.norm_le_pow_iff_mem_span_pow _ _).mp hi'

end
end FctCubeSeven.GridFrames.C10Dyadic

end

section

/-! Weighted coefficient divisibility gives a certified ambient norm
error for a quotient of two local polynomial evaluations. -/
namespace FctCubeSeven.GridFrames.C10Dyadic

open scoped Classical BigOperators

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

theorem norm_mod_bound {m n:ℕ} (hm:m≤n) {x:ℤ_[2]}
    (h:2^m∣(PadicInt.toZModPow (p:=2) n x).val) : ‖x‖≤(2:ℝ)^(-(m:ℤ)) := by
  have h0 : PadicInt.toZModPow (p:=2) m x=0 := by
    rw [←PadicInt.cast_toZModPow m n hm x,ZMod.cast_eq_val,ZMod.natCast_eq_zero_iff]
    exact h
  have hmem : x ∈ RingHom.ker (PadicInt.toZModPow (p:=2) m) := h0
  rw [PadicInt.ker_toZModPow] at hmem
  exact (PadicInt.norm_le_pow_iff_mem_span_pow _ _).mpr hmem

theorem norm_mod_exact {m n:ℕ} (hm:m+1≤n) {x:ℤ_[2]}
    (h:2^m∣(PadicInt.toZModPow (p:=2) n x).val)
    (h':¬2^(m+1)∣(PadicInt.toZModPow (p:=2) n x).val) : ‖x‖=(2:ℝ)^(-(m:ℤ)) := by
  apply le_antisymm (norm_mod_bound (by omega) h)
  by_contra! hlt
  have hle := (PadicInt.norm_lt_pow_iff_norm_le_pow_sub_one x (-(m:ℤ))).mp hlt
  have he : ‖x‖≤(2:ℝ)^(-((m+1:ℕ):ℤ)) := by
    rw [Nat.cast_add,Nat.cast_one,neg_add_rev,add_comm,←sub_eq_add_neg]
    simpa only [Nat.cast_ofNat] using hle
  have hm' := (PadicInt.norm_le_pow_iff_mem_span_pow _ _).mp he
  rw [←PadicInt.ker_toZModPow,RingHom.mem_ker,
    ←PadicInt.cast_toZModPow (m+1) n hm x,ZMod.cast_eq_val,ZMod.natCast_eq_zero_iff] at hm'
  exact h' hm'

variable {L:Type*} [NormedField L] [NormedAlgebra ℚ_[2] L] [IsUltrametricDist L]

private theorem norm_t_pow_bound {t:L} (ht:‖t‖^7=1/4) (i:Fin 7) :
    ‖t^i.val‖≤(2:ℝ)^(-(weight i:ℤ)) := by
  have h : ‖(2:L)‖=1/2 := by
    have hh := norm_algebraMap' L (2:ℚ_[2])
    have hp : ‖(2:ℚ_[2])‖=1/2 := by
      simpa only [Nat.cast_ofNat,one_div] using (Padic.norm_p (p:=2))
    rw [map_ofNat] at hh
    exact hh.trans hp
  have hm := basis_norm ht i
  have hn : (7*(weight i:ℤ)-2*(i.val:ℤ))≤0 := by
    unfold weight
    omega
  have hz : ‖basisTerm t i‖≤1 := by
    by_contra! he
    have hf := one_lt_pow₀ he (by decide : (7:ℕ)≠0)
    rw [hm] at hf
    exact ((zpow_le_zpow_iff_right₀ (by norm_num : (1:ℝ)<2)).mpr hn).not_gt (by simpa using hf)
  rw [basisTerm,norm_div,norm_pow,norm_pow,h,div_le_iff₀ (pow_pos (by norm_num) _),one_mul] at hz
  rw [norm_pow]
  simpa only [zpow_neg,zpow_natCast,inv_pow,one_div] using hz

theorem weighted_error {t:L} (ht:‖t‖^7=1/4) {N:ℕ} (x:Fin 7→ℤ_[2])
    (hw:∀ i, weight i≤N)
    (hx:∀ i, ‖x i‖≤(2:ℝ)^(-((N-weight i:ℕ):ℤ))) :
    ‖∑ i:Fin 7,algebraMap ℚ_[2] L (x i:ℚ_[2])*t^i.val‖≤(2:ℝ)^(-(N:ℤ)) := by
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (le_of_lt (zpow_pos (by norm_num : (0:ℝ)<2) _))
  intro i _
  rw [norm_mul,norm_algebraMap',PadicInt.norm_coe]
  refine (mul_le_mul (hx i) (norm_t_pow_bound ht i) (norm_nonneg _) (le_of_lt (zpow_pos (by norm_num : (0:ℝ)<2) _))).trans ?_
  rw [←zpow_add₀ (by norm_num : (2:ℝ)≠0)]
  have h : -((N-weight i:ℕ):ℤ) - (weight i:ℤ)= -(N:ℤ) := by
    rw [Nat.cast_sub (hw i)]
    ring
  rw [←h,sub_eq_add_neg]

theorem compare_ratio {t A B:L} (ht:‖t‖^7=1/4) (hB:B≠0)
    (a:Fin 7→ℤ_[2]) (x:Fin 7→ℤ_[2]) {N:ℕ}
    (hw:∀ i, weight i≤N+2)
    (hx:∀ i, ‖x i‖≤(2:ℝ)^(-((N+2-weight i:ℕ):ℤ)))
    (hNormB:‖B‖=(2:ℝ)^(-(N:ℤ)))
    (hEq:A-B*expansion t a=∑ i:Fin 7,algebraMap ℚ_[2] L (x i:ℚ_[2])*t^i.val) :
    ‖A/B-expansion t a‖≤1/4 := by
  have hb : (A-B*expansion t a)/B=A/B-expansion t a := by field_simp [hB]
  rw [←hb,norm_div,hNormB,div_le_iff₀ (zpow_pos (by norm_num : (0:ℝ)<2) _),hEq]
  have hh := weighted_error ht x hw hx
  convert hh using 1
  rw [show (1/4:ℝ)=(2:ℝ)^(-2:ℤ) by norm_num,←zpow_add₀ (by norm_num : (2:ℝ)≠0)]
  congr 1
  push_cast
  ring

end
end FctCubeSeven.GridFrames.C10Dyadic

end

section

/-! Apply the exact finite division certificate to any actual septic
root and dyadic inputs with the prescribed 72 low bits. -/
namespace FctCubeSeven.GridFrames.C10Dyadic

open scoped Classical BigOperators

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

abbrev modData : ℤ_[2]→+*Base := PadicInt.toZModPow (p:=2) 72

private theorem step_match (v:Vec) : step7 septic v=mulT v := by
  funext j
  fin_cases j <;> simp [step7,mulT]

theorem power_mod (n:ℕ) (hn:n<13) : power7 septic n=smallPowers ⟨n,hn⟩ := by
  induction n with
  | zero => exact small_zero.symm
  | succ n ih =>
    rw [power7,ih (by omega),step_match]
    exact small_succ ⟨n,by omega⟩

private theorem product_mod (v w:Vec) : mul7 septic v w=product v w := by
  funext k
  simp only [mul7,product]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [power_mod (a.val+b.val) (by omega)]

def binaryP {R:Type*} [CommRing R] (c:Row7 R) : ℕ→Row7 R
  | 0 => power7 c 1
  | j+1 => mul7 c (binaryP c j) (binaryP c j)

private theorem binary_map {R S:Type*} [CommRing R] [CommRing S] (g:R→+*S) (c:Row7 R) (j:ℕ) :
    g ∘ binaryP c j=binaryP (g ∘ c) j := by
  induction j with
  | zero => exact power7_map g c 1
  | succ j ih => rw [binaryP,binaryP,mul7_map,ih]

private theorem binary_mod (j:ℕ) (hj:j≤6) :
    binaryP septic j=largePowers ⟨j,by omega⟩ := by
  induction j with
  | zero => rw [binaryP,power_mod 1 (by decide)]; exact large_one.symm
  | succ j ih =>
    rw [binaryP,ih (by omega),product_mod]
    exact large_twice ⟨j,by omega⟩

def mon120 {R:Type*} [CommRing R] (c:Row7 R) : Row7 R :=
  mul7 c (mul7 c (mul7 c (binaryP c 6) (binaryP c 5)) (binaryP c 4)) (binaryP c 3)

private theorem mon_mod : mon120 septic=largePowers 9 := by
  rw [mon120,product_mod,product_mod,product_mod,binary_mod 6 (by decide),
    binary_mod 5 (by decide),binary_mod 4 (by decide),binary_mod 3 (by decide)]
  change product (product (product (largePowers 6) (largePowers 5)) (largePowers 4)) (largePowers 3) = _
  rw [large_sum₁, large_sum₂, large_sum₃]

def low {R:Type*} [CommRing R] (c:Row7 R) (P:Fin 8→R) : Row7 R :=
  fun j=>∑ i:Fin 8,P i*power7 c i.val j

def high {R:Type*} [CommRing R] (c:Row7 R) (P:Fin 8→R) (i:Fin 5) : Row7 R :=
  if i=3 then mul7 c (mon120 c) (low c P)
  else if i=4 then mul7 c (binaryP c 3) (low c P) else low c P

private theorem low_map {R S:Type*} [CommRing R] [CommRing S]
    (g:R→+*S) (c:Row7 R) (P:Fin 8→R) :
    g ∘ low c P=low (g ∘ c) (g ∘ P) := by
  funext j
  simp only [low,Function.comp_apply,map_sum,map_mul]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  exact congrFun (power7_map g c i.val) j

private theorem high_map {R S:Type*} [CommRing R] [CommRing S]
    (g:R→+*S) (c:Row7 R) (P:Fin 8→R) (i:Fin 5) :
    g ∘ high c P i=high (g ∘ c) (g ∘ P) i := by
  by_cases h:i=3
  · simp only [high,ite_eq_left h,mon120,mul7_map,binary_map,low_map]
  by_cases h':i=4
  · simp only [high,ite_eq_right h,ite_eq_left h',mul7_map,binary_map,low_map]
  simp only [high,ite_eq_right h,ite_eq_right h',low_map]

theorem high_spec (c:Row7 ℤ_[2]) (hc:modData ∘ c=septic)
    (P:Fin 8→ℤ_[2]) (i:Fin 5) (hP:modData ∘ P=poly i) :
    modData ∘ high c P i=highEval i := by
  rw [high_map,hc,hP]
  have hl : low septic (poly i)=lowEval i := by
    funext j
    simp only [low,lowEval]
    apply Finset.sum_congr rfl
    intro l _
    rw [power_mod l.val (by omega)]
  have hm : binaryP septic 3=largePowers 3 := binary_mod 3 (by decide)
  simp only [high,highEval,mon_mod,product_mod,hl,hm]

variable {L:Type*} [NormedField L] [NormedAlgebra ℚ_[2] L] [IsUltrametricDist L]

def rawHop (i:Fin 5) : ℕ := if i=3 then 120 else if i=4 then 8 else 0

private theorem eval_binary {R:Type*} [CommRing R] (ι:R→+*L) (t:L) (c:Row7 R)
    (ht:t^7+eval7 ι t c=0) (j:ℕ) :
    eval7 ι t (binaryP c j)=t^(2^j) := by
  induction j with
  | zero => simp only [binaryP,pow_zero,eval_power7 ι t c ht]
  | succ j ih =>
    rw [binaryP,eval_mul7 ι t c _ _ ht,ih,←pow_add,pow_succ,Nat.mul_two]

theorem high_eval {R:Type*} [CommRing R] (ι:R→+*L) (t:L) (c:Row7 R)
    (ht:t^7+eval7 ι t c=0) (P:Fin 8→R) (i:Fin 5) :
    eval7 ι t (high c P i) = t^(rawHop i)*(∑ k:Fin 8,ι (P k)*t^k.val) := by
  have hl : eval7 ι t (low c P)=∑ k:Fin 8,ι (P k)*t^k.val := by
    simp only [eval7,low,map_sum,map_mul,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    simp only [mul_assoc]
    rw [←Finset.mul_sum]
    exact congrArg (ι (P k)*·) (eval_power7 ι t c ht k.val)
  by_cases h:i=3
  · rw [high,rawHop,ite_eq_left h,ite_eq_left h,eval_mul7 ι t c _ _ ht,hl]
    simp only [mon120,eval_mul7 ι t c _ _ ht,eval_binary ι t c ht,←pow_add]
    rfl
  by_cases h':i=4
  · rw [high,rawHop,ite_eq_right h,ite_eq_right h,ite_eq_left h',ite_eq_left h',eval_mul7 ι t c _ _ ht,hl,
      eval_binary ι t c ht]
    rfl
  rw [high,rawHop,ite_eq_right h,ite_eq_right h,ite_eq_right h',ite_eq_right h',hl,pow_zero,one_mul]

end
end FctCubeSeven.GridFrames.C10Dyadic

end

section

/-! The actual power-basis multiplication in the degree-seven field
    reduces to the mod-four law, retaining factors of four first. -/
namespace FctCubeSeven.GridFrames.C10Dyadic

open scoped Classical BigOperators

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

variable {L:Type*} [NormedField L] [CharZero L] [NormedAlgebra ℚ_[2] L] [IsUltrametricDist L]

def ambient : ℤ_[2]→+*L := (algebraMap ℚ_[2] L).comp (algebraMap ℤ_[2] ℚ_[2])

def doubled (a:Fin 7→ℤ_[2]) (i:Fin 7) : ℤ_[2] :=
  (2:ℤ_[2])^(1-weight i)*a i

private theorem weight_small (i:Fin 7) : weight i=0 ∨ weight i=1 := by
  unfold weight
  have h:=i.isLt
  omega

private theorem double_exp (t:L) (a:Fin 7→ℤ_[2]) :
    2*expansion t a=eval7 ambient t (doubled a) := by
  rw [expansion,eval7,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rcases weight_small j with h|h <;>
    simp [ambient,doubled,basisTerm,h,PadicInt.algebraMap_apply, map_ofNat,show ((2:ℤ_[2]):ℚ_[2])=2 from rfl] <;>
    field_simp <;> ring

private theorem reweight (t:L) (v:Row7 ℤ_[2]) :
    eval7 ambient t v=expansion t (fun j=>(2:ℤ_[2])^weight j*v j) := by
  rw [expansion,eval7]
  apply Finset.sum_congr rfl
  intro j _
  rcases weight_small j with h|h <;>
    simp [ambient,basisTerm,h,PadicInt.algebraMap_apply, map_ofNat,show ((2:ℤ_[2]):ℚ_[2])=2 from rfl] <;>
    field_simp <;> ring

abbrev mod16 : ℤ_[2]→+*ZMod 16 := PadicInt.toZModPow (p:=2) 4
abbrev reduce4 : ZMod 16→+*ZMod 4 :=
  ZMod.castHom (show (4:ℕ)∣16 by decide) (ZMod 4)

private theorem low_base (x:ℤ_[2]) : low16 (modData x)=mod16 x :=
  PadicInt.cast_toZModPow 4 72 (by decide) x

private theorem low_4 (x:ℤ_[2]) : reduce4 (mod16 x)=modFour x :=
  PadicInt.cast_toZModPow 2 4 (by decide) x

private theorem basis_eq_weights (j:Fin 7) : div2 j=weight j := rfl

theorem product_coordinates {t:L} (ht:‖t‖^7=1/4)
    (c:Row7 ℤ_[2]) (hc:modData ∘ c=septic)
    (hroot:t^7+eval7 ambient t c=0) {a b d:Fin 7→ℤ_[2]}
    (hprod:expansion t d=expansion t a*expansion t b) :
    (modFour ∘ d)=mulFour (modFour ∘ a) (modFour ∘ b) := by
  let raw := mul7 c (doubled a) (doubled b)
  have he : (4:L)*expansion t d=eval7 ambient t raw := by
    rw [hprod,show (4:L)=2*2 by norm_num,mul_mul_mul_comm,double_exp,double_exp]
    exact (eval_mul7 ambient t c _ _ hroot).symm
  have hf : expansion t (fun j => (4:ℤ_[2])*d j)=
      expansion t (fun j => (2:ℤ_[2])^weight j*raw j) := by
    rw [←reweight]
    simpa only [expansion,PadicInt.coe_mul,show ((4:ℤ_[2]):ℚ_[2])=4 from rfl,
      map_mul,map_ofNat,Finset.mul_sum,mul_assoc] using he
  have hz : ∑ i:Fin 7,
      algebraMap ℚ_[2] L (((4:ℤ_[2])*d i-2^weight i*raw i:ℤ_[2]):ℚ_[2])*basisTerm t i=0 := by
    simp only [PadicInt.coe_sub,map_sub,sub_mul,Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr hf
  have hd (j:Fin 7) : (4:ℤ_[2])*d j=(2:ℤ_[2])^weight j*raw j := by
    have h := weighted_sum_faithful ht _ hz j
    exact sub_eq_zero.mp (PadicInt.coe_eq_zero.mp h)
  have hp (n:ℕ) (hn:n<13) : mod16 ∘ power7 c n=low16 ∘ smallPowers ⟨n,hn⟩ := by
    funext i
    change mod16 (power7 c n i)=low16 (smallPowers ⟨n,hn⟩ i)
    rw [←low_base]
    apply congrArg low16
    have h := power7_map modData c n
    rw [hc,power_mod n hn] at h
    exact congrFun h i
  funext k
  change modFour (d k)=mulFour (modFour ∘ a) (modFour ∘ b) k
  rw [←low_4]
  let rhs : ZMod 16 :=
    ∑ i:Fin 7, ∑ j:Fin 7,mod16 (a i)*mod16 (b j)*((weightTable i j k).val:ZMod 16)
  have hrhs : reduce4 rhs=mulFour (modFour ∘ a) (modFour ∘ b) k := by
    simp only [rhs,mulFour,map_sum,map_mul,low_4,Function.comp_apply,map_natCast,
      ZMod.natCast_zmod_val]
  rw [←hrhs]
  apply four_cancel_low
  have h16 := congrArg mod16 (hd k)
  simp only [map_mul,map_ofNat,map_pow] at h16
  rw [h16]
  simp only [raw,mul7,map_sum,map_mul,Finset.mul_sum,rhs]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hpow := congrFun (hp (i.val+j.val) (by omega)) k
  change mod16 (power7 c (i.val+j.val) k)=_ at hpow
  rw [hpow]
  simp only [doubled,map_mul,map_pow,map_ofNat,Function.comp_apply]
  have hh := checked_weight i j k
  rcases weight_small i with h₁|h₁ <;> rcases weight_small j with h₂|h₂ <;>
    rcases weight_small k with h₃|h₃ <;>
    simp only [basis_eq_weights,h₁,h₂,h₃,Nat.sub_zero,Nat.reduceSub,Nat.zero_add,
      Nat.reduceAdd,pow_zero,pow_succ,one_mul] at hh ⊢ <;>
    linear_combination mod16 (a i)*mod16 (b j)*hh

end
end FctCubeSeven.GridFrames.C10Dyadic

end

section

/-! Lift the finite exclusion to actual squares, provided the five
normalizations are within the checked radius in the true weighted basis. -/
namespace FctCubeSeven.GridFrames.C10Dyadic

open Polynomial IntermediateField
open scoped Classical BigOperators

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

variable {L:Type*} [NormedField L] [CharZero L] [NormedAlgebra ℚ_[2] L] [IsUltrametricDist L]

structure ResidueRep (t x:L) (c:Coeff) : Prop where
  approx : ∃ a:Fin 7→ℤ_[2], ‖x-expansion t a‖≤1/4 ∧ modFour ∘ a=c

private theorem basis_in (t:L) (i:Fin 7) : basisTerm t i ∈ ℚ_[2]⟮t⟯ := by
  have ht : t∈ℚ_[2]⟮t⟯ := IntermediateField.subset_adjoin ℚ_[2] {t} (Set.mem_singleton t)
  have ht2 : (2:L) ∈ ℚ_[2]⟮t⟯ := by
    simpa only [map_ofNat] using (ℚ_[2]⟮t⟯).algebraMap_mem (2:ℚ_[2])
  exact (ℚ_[2]⟮t⟯).div_mem (pow_mem ht i.val) (pow_mem ht2 (weight i))

private theorem exp_in (t:L) (a:Fin 7→ℤ_[2]) : expansion t a∈ℚ_[2]⟮t⟯ := by
  apply (ℚ_[2]⟮t⟯).sum_mem
  intro i _
  exact (ℚ_[2]⟮t⟯).mul_mem ((ℚ_[2]⟮t⟯).algebraMap_mem _) (basis_in t i)

private theorem basis_bound {t:L} (ht:‖t‖^7=1/4) (i:Fin 7) : ‖basisTerm t i‖≤1 := by
  have h : (7*(weight i:ℤ)-2*(i.val:ℤ))≤0 := by unfold weight; omega
  by_contra! h'
  have hf := one_lt_pow₀ h' (by decide : (7:ℕ)≠0)
  rw [basis_norm ht i] at hf
  have he := (zpow_le_zpow_iff_right₀ (by norm_num : (1:ℝ)<2)).mpr h
  exact (by simpa using he : (2:ℝ)^(7*(weight i:ℤ)-2*(i.val:ℤ))≤1).not_gt hf

private theorem exp_bound {t:L} (ht:‖t‖^7=1/4) (a:Fin 7→ℤ_[2]) :
    ‖expansion t a‖≤1 := by
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
  intro i _
  rw [norm_mul,norm_algebraMap',PadicInt.norm_coe]
  exact mul_le_one₀ (PadicInt.norm_le_one _) (norm_nonneg _) (basis_bound ht i)

theorem ResidueRep.norm_le_one {t x:L} {c:Coeff} (h:ResidueRep t x c) (ht:‖t‖^7=1/4) :
    ‖x‖≤1 := by
  obtain ⟨a,ha,_⟩ := h.approx
  have h := IsUltrametricDist.norm_add_le_max (x-expansion t a) (expansion t a)
  rw [sub_add_cancel] at h
  exact h.trans (max_le (ha.trans (by norm_num)) (exp_bound ht a))

theorem one_rep (t:L) : ResidueRep t (1:L) oneFour := by
  refine ⟨⟨![1,0,0,0,0,0,0],?_,?_⟩⟩
  · simp [expansion,Fin.sum_univ_succ,basisTerm,weight]
  · funext j
    fin_cases j <;> simp [Function.comp_apply,oneFour]

theorem ResidueRep.mul {t x y:L} {a b:Coeff} (ht:‖t‖^7=1/4)
    {g:ℚ_[2][X]} (hg:g.Monic) (hg':g.natDegree=7) (hgt:g.aeval t=0)
    (c:Row7 ℤ_[2]) (hc:modData ∘ c=septic) (hroot:t^7+eval7 ambient t c=0)
    (hx:ResidueRep t x a) (hy:ResidueRep t y b) :
    ResidueRep t (x*y) (mulFour a b) := by
  obtain ⟨a',ha,ha'⟩ := hx.approx
  obtain ⟨b',hb,hb'⟩ := hy.approx
  have he : ‖expansion t a'*expansion t b'‖≤1 := by
    rw [norm_mul]
    exact mul_le_one₀ (exp_bound ht a') (norm_nonneg _) (exp_bound ht b')
  obtain ⟨D,hD⟩ := weighted_integral_repr hg hg' hgt ht
    ((ℚ_[2]⟮t⟯).mul_mem (exp_in t a') (exp_in t b')) he
  have hd : expansion t D=expansion t a'*expansion t b' := hD.symm
  refine ⟨⟨D,?_,?_⟩⟩
  · rw [hd,show x*y-expansion t a'*expansion t b' =
        (x-expansion t a')*y+expansion t a'*(y-expansion t b') by ring]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    apply max_le
    · rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (hy.norm_le_one ht) (norm_nonneg _)).trans (by simpa using ha)
    · rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (exp_bound ht a') (norm_nonneg _)).trans (by simpa using hb)
  rw [product_coordinates ht c hc hroot hd,ha',hb']

theorem residue_square {t y:L} (ht:‖t‖^7=1/4)
    {g:ℚ_[2][X]} (hg:g.Monic) (hg':g.natDegree=7) (hgt:g.aeval t=0)
    (c:Row7 ℤ_[2]) (hc:modData ∘ c=septic) (hroot:t^7+eval7 ambient t c=0)
    (hy:y∈ℚ_[2]⟮t⟯) {v:Coeff} (hs:ResidueRep t (y^2) v) :
    ∃ a:Coeff, square a=v := by
  have hY : ‖y‖≤1 := by
    have h := hs.norm_le_one ht
    rw [norm_pow] at h
    by_contra! h'
    exact h.not_gt (one_lt_pow₀ h' (by decide : (2:ℕ)≠0))
  obtain ⟨a,ha⟩ := weighted_integral_repr hg hg' hgt ht hy hY
  have ha' : ResidueRep t y (modFour ∘ a) := ⟨⟨a,by rw [ha,show expansion t a=∑ i:Fin 7,
    algebraMap ℚ_[2] L (a i:ℚ_[2])*basisTerm t i from rfl,sub_self,norm_zero];norm_num,rfl⟩⟩
  have hp := ha'.mul ht hg hg' hgt c hc hroot ha'
  rw [←pow_two] at hp
  obtain ⟨b,hb,hb'⟩ := hp.approx
  obtain ⟨d,hd,hd'⟩ := hs.approx
  have he : ‖expansion t b-expansion t d‖≤1/4 := by
    rw [show expansion t b-expansion t d = -(y^2-expansion t b)+(y^2-expansion t d) by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (by simpa only [norm_neg] using hb) hd)
  refine ⟨modFour ∘ a,?_⟩
  have hn := approx_modFour ht he
  rw [hb',hd'] at hn
  rw [←hn]
  funext k
  exact (square_table (modFour ∘ a) k).symm

end
end FctCubeSeven.GridFrames.C10Dyadic

end
