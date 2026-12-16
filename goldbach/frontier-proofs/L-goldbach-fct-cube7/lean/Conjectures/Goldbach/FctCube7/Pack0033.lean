import Conjectures.Goldbach.FctCube7.Pack0032
import Conjectures.Goldbach.FctCube7.RegularSeven
import Conjectures.Goldbach.FctCube7.Pack0009
import Conjectures.Goldbach.FctCube7.Pack0030

section

/-! From a single primitive integer presentation to a chart row and to
the common signed-divisor relation. No independence assumption between primes. -/
namespace FctCubeSeven.C5.Realization

open Matrix FctCubeSeven.Octic FctCubeSeven.Octic.Flex Cyclic Cyclic.Family Cyclic.Special FctCubeSeven.TripleTrace
open scoped Classical
noncomputable section

private theorem form_eq {S : Type*} [CommRing S] (x y z : S) :
    Two.F x y z = (6*x^2*y*z+3*x*y^3+3*x*y*z^2+3*y^3*z) -
      (2*x^3*y+2*x^3*z+9*x*y^2*z+x*z^3+y*z^3) := by
  unfold Two.F Two.A Two.B Two.D
  ring

private theorem scale_four {S : Type*} [CommRing S] (s x y z : S) :
    Two.F (s*x) (s*y) (s*z) = s^4 * Two.F x y z := by
  simp only [form_eq]
  ring

theorem chart_rep {p : ℕ} [Fact (Nat.Prime p)] (x y z : ZMod p)
    (h : Two.F x y z = 0) (hn : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    ∃ a : ZMod p, a ≠ 0 ∧ ∃ q ∈ C5.chart p,
      ((q.1 : ZMod p) = a*x) ∧ ((q.2.1 : ZMod p) = a*y) ∧ ((q.2.2 : ZMod p) = a*z) := by
  by_cases hx : x = 0
  · by_cases hy : y = 0
    · have hz : z ≠ 0 := by simpa [hx,hy] using hn
      refine ⟨z⁻¹,inv_ne_zero hz,(0,0,1),?_,?_,?_,?_⟩
      · simp [C5.chart]
      · simp [hx]
      · simp [hy]
      · simpa using (inv_mul_cancel₀ hz).symm
    · let b := y⁻¹*z
      have h₁ := scale_four y⁻¹ x y z
      rw [h,mul_zero,hx,mul_zero,inv_mul_cancel₀ hy] at h₁
      have hb : (3 * b.val) % p = b.val^3 % p := by
        apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
        rw [form_eq] at h₁
        have hb' : 3*b=b^3 := by
          apply sub_eq_zero.mp
          simpa [b] using h₁
        simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,ZMod.natCast_zmod_val] using hb'
      refine ⟨y⁻¹,inv_ne_zero hy,(0,1,b.val),?_,?_,?_,?_⟩
      · have hs : (0,1,b.val) ∈
            (((List.range p).filter fun t => (3*t) % p == t^3 % p).map fun t => (0,1,t)) :=
          List.mem_map.mpr ⟨b.val,List.mem_filter.mpr ⟨List.mem_range.mpr (ZMod.val_lt _),
            beq_iff_eq.mpr hb⟩,rfl⟩
        simp only [C5.chart,List.mem_append,hs,true_or,or_true]
      · simp [hx]
      · simpa using (inv_mul_cancel₀ hy).symm
      · exact ZMod.natCast_zmod_val b
  · let b := x⁻¹*y
    let c := x⁻¹*z
    have h₁ := scale_four x⁻¹ x y z
    rw [h, mul_zero, inv_mul_cancel₀ hx] at h₁
    have hc :
        (6*b.val*c.val+3*b.val^3+3*b.val*c.val^2+3*b.val^3*c.val) % p =
        (2*b.val+2*c.val+9*b.val^2*c.val+c.val^3+b.val*c.val^3) % p := by
      apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
      rw [form_eq] at h₁
      have h₃ :
          6*b*c+3*b^3+3*b*c^2+3*b^3*c =
          2*b+2*c+9*b^2*c+c^3+b*c^3 := by
        apply sub_eq_zero.mp
        simpa only [one_pow,one_mul,mul_one,b,c] using h₁
      simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,ZMod.natCast_zmod_val] using h₃
    refine ⟨x⁻¹,inv_ne_zero hx,(1,b.val,c.val),?_,?_,?_,?_⟩
    · have hs : (1,b.val,c.val) ∈ ((List.range p).flatMap fun u =>
            ((List.range p).filter fun t =>
              (6*u*t+3*u^3+3*u*t^2+3*u^3*t) % p ==
              (2*u+2*t+9*u^2*t+t^3+u*t^3) % p).map fun t => (1,u,t)) :=
        List.mem_flatMap.mpr ⟨b.val,List.mem_range.mpr (ZMod.val_lt _),
          List.mem_map.mpr ⟨c.val,List.mem_filter.mpr ⟨List.mem_range.mpr (ZMod.val_lt _),
            beq_iff_eq.mpr hc⟩,rfl⟩⟩
      simp only [C5.chart,List.mem_append,hs,true_or]
    · simpa using (inv_mul_cancel₀ hx).symm
    · exact ZMod.natCast_zmod_val b
    · exact ZMod.natCast_zmod_val c

theorem int_chart_rep {p : ℕ} [Fact (Nat.Prime p)] {x y z : ℤ}
    (h : Two.F x y z = 0) (hn : PrimitiveRep x y z) :
    ∃ a : ZMod p, a ≠ 0 ∧ ∃ q ∈ C5.chart p,
      ((q.1 : ZMod p) = a*x) ∧ ((q.2.1 : ZMod p) = a*y) ∧ ((q.2.2 : ZMod p) = a*z) := by
  apply chart_rep
  · let g := Int.castRingHom (ZMod p)
    have he : Two.F (g x) (g y) (g z) = 0 := by
      rw [← CutNorm.map_F,h,map_zero]
    simpa only [g,Int.coe_castRingHom] using he
  · exact hn p Fact.out

section Valuation

variable {k F : Type} [Field k] [Field F] {V : ValuationSubring k}
    (ρ : V →+* F) (hs : Function.Surjective ρ)

include hs in
theorem near_scaled_integral_matrix [CharZero k]
    (A : Octic.Pull.M V) (D : Octic.Pull.M F) (hA : ∀ i j, ρ (A i j) = D i j)
    {d : k} (hd : d ≠ 0) (u : Fin 3 → ℤ)
    {a : F} (ha : a ≠ 0) (w : Fin 3 → F) (hw : ∀ i, w i = a * (u i : F)) :
    ∃ e : k, e ≠ 0 ∧
      Good.Near ρ (e • ((d • A.map V.subtype) *ᵥ Octic.Pull.incl (fun i => (u i : ℚ))))
        (D *ᵥ w) := by
  obtain ⟨b, hb⟩ := hs a
  have hb₀ : b ≠ 0 := by
    intro h
    exact ha (hb.symm.trans (by rw [h,map_zero]))
  have hf : V.subtype b ≠ 0 := fun h => hb₀ (V.subtype_injective (by simpa using h))
  have hb' : Good.Maps ρ (V.subtype b) a := ⟨b,rfl,hb⟩
  refine ⟨V.subtype b/d,div_ne_zero hf hd,?_⟩
  have h₁ : (fun i : Fin 3 => (u i:k)) = Octic.Pull.incl (fun i => (u i:ℚ)) := by
    ext i
    simp [Octic.Pull.incl]
  have h₂ : w = a • (fun i : Fin 3 => (u i:F)) := by ext i; exact hw i
  rw [smul_mulVec,smul_smul,div_mul_cancel₀ _ hd,h₂,mulVec_smul,←h₁]
  exact fun i => hb'.mul (near_integral_matrix ρ A D hA u i)

end Valuation

theorem unmarked_reduction {k F : Type} [Field k] [Field F] [CharZero k] [IsAlgClosed k]
    {V : ValuationSubring k} (ρ : V →+* F) [IsLocalHom ρ] (hs : Function.Surjective ρ)
    (h₂ : (2:F) ≠ 0) (h₇ : (7:F) ≠ 0)
    {ζ : k} (hz : IsPrimitiveRoot ζ 7) {i : Fin 10} {N M : Octic.Pull.M k}
    (hN : Octic.Pull.Compatible i N 1) (hM : Octic.Pull.Compatible i M 1) (hd : M.det ≠ 0)
    (p : Octic.Pull.V ℚ) {j : k} (hv : Above (N *ᵥ Octic.Pull.incl p) j)
    (hw : Above (M *ᵥ Octic.Pull.incl p) j) :
    ∃ a b : Idx, ∀ q : Octic.Pull.V ℚ, Octic.Pull.fi i q = 0 →
      ∀ e : k, e ≠ 0 → ∀ w : Fin 3 → F, w ≠ 0 →
        Good.Near ρ (e • (M *ᵥ Octic.Pull.incl q)) w →
        Good.red ρ hs h₂ h₇ (projection ζ (N *ᵥ Octic.Pull.incl q) a b) =
          Good.finite (w 0) (w 1) (w 2) h₂ h₇ := by
  obtain ⟨a, d, hd', hM'⟩ := Passport.transport_word hz hN hM hd p hv hw
  refine ⟨act a none, act a (some 0), ?_⟩
  intro q hq e he w hw' hm
  have hv' : Clean (N *ᵥ Octic.Pull.incl q) := by
    have hq' := hN q
    rw [hq,Rat.cast_zero,one_mul] at hq'
    exact hq'.symm
  rw [hM',smul_mulVec,←mulVec_mulVec,smul_smul] at hm
  have ha := Good.reduce hs h₂ h₇ hm (scale (word_ok hz hv' a) (e*d)) hw'
  rw [value_invariant _ (mul_ne_zero he hd')] at ha
  rw [recorded hz hv hv']
  exact ha

section Coefficients

def coeff (p : ℕ) (m x y z : ℤ) : C5.RelationCoeffs p := ⟨m,x,y,z⟩

theorem coeff_nonzero {p : ℕ} {m x y z : ℤ}
    (h : ¬ ((p:ℤ) ∣ m ∧ (p:ℤ) ∣ x ∧ (p:ℤ) ∣ y ∧ (p:ℤ) ∣ z)) :
    (coeff p m x y z).Nonzero := by
  intro h'
  exact h ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h'.1,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h'.2.1,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h'.2.2.1,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h'.2.2.2⟩

theorem coeff_vanishing {J : Type} [AddCommGroup J] {p : ℕ} (f : J →+ ZMod p)
    {m x y z : ℤ} {P A B C : J} (h : m • P + x • A + y • B + z • C = 0) :
    (coeff p m x y z).vanishes (f P) (f A) (f B) (f C) := by
  simpa only [coeff,C5.RelationCoeffs.vanishes,map_zero,map_add,map_zsmul,zsmul_eq_mul]
    using congrArg f h

end Coefficients

end
end FctCubeSeven.C5.Realization

end

section

/-!
Transport a single characteristic-three elliptic projection to the
signed words used by the C5 rank relation.  The analytic input is
isolated as a chart: five explicit rescalings reduce to coordinate
vertices of the standard Klein curve.  The array indices, place,
signed coefficients, and finite group character are not interchanged.
-/
namespace FctCubeSeven.C5.Third
open Matrix IsLocalRing FctCubeSeven.Octic FctCubeSeven.Octic.Flex KleinTensor Cyclic Cyclic.Family
open Cyclic.Special C5.Realization
open scoped Classical
noncomputable section

def origin : V0 := ![1,0,0]
def markerA : V0 := ![0,1,0]
def markerB : V0 := ![0,0,1]
def markerC : V0 := ![1,1,1]

def marksAt (P : V0) : Fin 5 → V0 := ![origin,P,markerA,markerB,markerC]
def axisAt : Fin 5 → Fin 3 := ![1,2,2,1,0]

variable {k : Type} [Field k] [CharZero k]

def Chart (V : ValuationSubring k) (P : V0) : Prop :=
  ∃ M : Pull.M k, Pull.Compatible 4 M 1 ∧ M.det ≠ 0 ∧
    Above (M *ᵥ Pull.incl record5.anchor) (97336/81:k) ∧
    ∀ i : Fin 5, ∃ b : k, b ≠ 0 ∧
      Good.Near (residue V) (b • (M *ᵥ Pull.incl (marksAt P i))) (basis (axisAt i))

private theorem basis_nonzero {F : Type} [Field F] (i : Fin 3) : (basis (F:=F) i) ≠ 0 := by
  intro he
  have h := congrFun he i
  simp [basis] at h

private theorem char_ne {F : Type} [Field F] [CharP F 3] :
    (2:F) ≠ 0 ∧ (7:F) ≠ 0 := by
  constructor
  · simpa only [Nat.cast_ofNat] using
      mt (CharP.cast_eq_zero_iff F 3 2).mp (by decide : ¬ 3 ∣ (2:ℕ))
  · simpa only [Nat.cast_ofNat] using
      mt (CharP.cast_eq_zero_iff F 3 7).mp (by decide : ¬ 3 ∣ (7:ℕ))

variable [IsAlgClosed k] {ζ : k} {N : Pull.M k} {P : V0}

set_option maxHeartbeats 1200000 in
theorem vanishes_of_chart (V : ValuationSubring k) [CharP (ResidueField V) 3]
    (hV : Chart V P) (hz : IsPrimitiveRoot ζ 7) (hN : Pull.Compatible 4 N 1)
    (hv : Above (N *ᵥ Pull.incl record5.anchor) (97336/81:k))
    (hP : Pull.fi 4 P=0) {m x y z : ℤ}
    (hrel : periods ζ (push (fun q => N *ᵥ Pull.incl q)
      (marks origin P markerA markerB markerC m x y z))=0) :
    (⟨m,x,y,z⟩ : C5.RelationCoeffs 7).vanishes 1 1 0 3 := by
  let F := ResidueField V
  let ρ : V →+* F := residue V
  have hs : Function.Surjective ρ := residue_surjective
  obtain ⟨h₂,h₇⟩ := char_ne (F:=F)
  obtain ⟨η,_,hη⟩ := Good.root_seven ρ h₇ hz
  obtain ⟨M,hM,hMd,hMb,hc⟩ := hV
  obtain ⟨J,hJ⟩ := Good.reduce_models hs h₂ h₇ hz hη
    hN hM hMd record5.anchor hv hMb
  let W := J false true
  let f (q : V0) := projection ζ (N *ᵥ Pull.incl q) W.1 W.2
  let red := Good.red ρ hs h₂ h₇
  let g (q : V0) := red (f q)
  have hf (i : Fin 5) : Pull.fi 4 (marksAt P i)=0 := by
    fin_cases i
    · norm_num [marksAt,origin,Pull.fi,Quartic]
    · simpa [marksAt] using hP
    · norm_num [marksAt,markerA,Pull.fi,Quartic]
    · norm_num [marksAt,markerB,Pull.fi,Quartic]
    · norm_num [marksAt,markerC,Pull.fi,Quartic]
  have hg (i : Fin 5) : g (marksAt P i)=Good.model η (basis (axisAt i)) h₂ h₇ true := by
    obtain ⟨b,hb,hnear⟩ := hc i
    exact hJ false true (marksAt P i) (hf i) b hb _ (basis_nonzero _) hnear
  have ho : g origin=Good.model η (basis 1) h₂ h₇ true := by simpa [marksAt,axisAt] using hg 0
  have hp : g P=Good.model η (basis 2) h₂ h₇ true := by simpa [marksAt,axisAt] using hg 1
  have ha : g markerA=Good.model η (basis 2) h₂ h₇ true := by simpa [marksAt,axisAt] using hg 2
  have hb : g markerB=Good.model η (basis 1) h₂ h₇ true := by simpa [marksAt,axisAt] using hg 3
  have hc' : g markerC=Good.model η (basis 0) h₂ h₇ true := by simpa [marksAt,axisAt] using hg 4
  obtain ⟨T,hT,h21,h01⟩ := residue_lines η hη h₂ h₇
  have hh := congrFun (congrFun hrel W.1) W.2
  simp only [periods,total_push,Pi.zero_apply] at hh
  change total f (marks origin P markerA markerB markerC m x y z)=0 at hh
  have hsum := marks_sum f origin P markerA markerB markerC m x y z
  change total f (marks origin P markerA markerB markerC m x y z)=_ at hsum
  rw [hsum] at hh
  have he := congrArg red hh
  simp only [map_add,map_sub,map_zsmul,map_zero] at he
  change m • (g P-g origin)+x • (g markerA-g origin)+y • (g markerB-g origin)+
    z • (g markerC-g origin)=0 at he
  simp only [hp,ha,hb,hc',ho,h21,h01,sub_self,zsmul_zero,add_zero] at he
  have h3 : (3:ℤ) • T = (3:ℕ) • T := natCast_zsmul T 3
  have he' : (m+x+3*z) • T=0 := by
    calc
      (m+x+3*z) • T = m • T + x • T + z • ((3:ℤ) • T) := by
        rw [add_zsmul,add_zsmul,mul_comm (3:ℤ) z,mul_zsmul]
      _ = m • T + x • T + z • ((3:ℕ) • T) := by rw [h3]
      _ = 0 := by with_unfolding_all exact he
  have hd := addOrderOf_dvd_iff_zsmul_eq_zero.mpr he'
  rw [hT] at hd
  have hZ := (ZMod.intCast_zmod_eq_zero_iff_dvd (m+x+3*z) 7).mpr hd
  simpa [C5.RelationCoeffs.vanishes,Int.cast_add,Int.cast_mul,mul_comm] using hZ

end
end FctCubeSeven.C5.Third

end

section

/-!
At three the C5 tensor has a rank-one projective leading term.
The integral model below keeps the three row depths (1, 0, 3)
and the actual divisibility by 3 before taking residues.
-/
namespace FctCubeSeven.C5.Third
open IsLocalRing Matrix FctCubeSeven.Octic FctCubeSeven.Octic.Flex KleinTensor Cyclic.Special C5.Realization
open scoped Classical
noncomputable section

variable {k : Type} [Field k] [CharZero k]

structure Shape (V : ValuationSubring k) where
  π : V
  l : Vˣ
  b : Vˣ
  U : Pull.M V
  powπ : π^7=3
  congr : ∀ i j : Fin 3, (3:V) ∣ U i j - (leading i j : V)

variable {V : ValuationSubring k} [CharP (ResidueField V) 3]

private theorem res3 : (residue V) (3:V)=0 := by
  rw [map_ofNat]
  exact_mod_cast CharP.cast_eq_zero (ResidueField V) 3

theorem Shape.pi_ne (D : Shape V) : D.π≠0 := by
  intro hh
  have he := D.powπ
  rw [hh,zero_pow (by decide : (7:ℕ)≠0)] at he
  exact (by norm_num : (0:V)≠3) he

theorem Shape.res_pi (D : Shape V) : residue V D.π=0 := by
  apply eq_zero_of_pow_eq_zero (n:=7)
  rw [←map_pow,D.powπ,res3]

theorem Shape.res_U (D : Shape V) (i j : Fin 3) :
    residue V (D.U i j)=(leading i j : ResidueField V) := by
  obtain ⟨a,ha⟩ := D.congr i j
  have h := congrArg (residue V) ha
  rw [map_sub,map_intCast,map_mul,res3,zero_mul] at h
  exact sub_eq_zero.mp h

def Shape.matrix (D : Shape V) : Pull.M V :=
  Matrix.diagonal ![D.π,(D.l:V),D.π^3*(D.b:V)] * D.U

theorem Shape.mulVec (D : Shape V) (v : Pull.V V) :
    D.matrix *ᵥ v =
      ![D.π*(D.U *ᵥ v) 0,(D.l:V)*(D.U *ᵥ v) 1,D.π^3*(D.b:V)*(D.U *ᵥ v) 2] := by
  rw [Shape.matrix,←Matrix.mulVec_mulVec]
  funext i
  fin_cases i <;> rw [Matrix.mulVec_diagonal] <;> rfl

private theorem Shape.res_eval (D : Shape V) (v : Pull.V V) (i : Fin 3) :
    residue V ((D.U *ᵥ v) i)=
      (leading i 0 : ResidueField V)*residue V (v 0)+
      (leading i 1 : ResidueField V)*residue V (v 1)+
      (leading i 2 : ResidueField V)*residue V (v 2) := by
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_three,map_add,map_mul,D.res_U]

private theorem Shape.mat3 (D : Shape V) (i : Fin 3) (hi : i=0 ∨ i=1) :
    (3:V)∣D.U i 1 := by
  rcases hi with rfl|rfl
  · simpa [leading] using D.congr 0 1
  · simpa [leading] using D.congr 1 1

private theorem Shape.rowC (D : Shape V) :
    ∃ e : V, D.U 1 0+D.U 1 1+D.U 1 2=3*e := by
  obtain ⟨a,ha⟩ := D.congr 1 0
  obtain ⟨b,hb⟩ := D.congr 1 1
  obtain ⟨c,hc⟩ := D.congr 1 2
  refine ⟨1+a+b+c,?_⟩
  norm_num [leading] at ha hb hc
  linear_combination ha+hb+hc

private theorem scaled_from_axis (M : Pull.M k) (q : V0) (s : k)
    (hs : s≠0) (v : Pull.V V) (hm : ∀ j, V.subtype (v j)=s*((M *ᵥ Pull.incl q) j))
    (i : Fin 3) (hi : residue V (v i)≠0)
    (hz : ∀ j, j≠i → residue V (v j)=0) :
    ∃ a : k, a≠0 ∧ Good.Near (residue V) (a • (M *ᵥ Pull.incl q)) (basis i) := by
  have hv := isUnit_of_map_unit (residue V) (v i) (isUnit_iff_ne_zero.mpr hi)
  obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mp hv
  have hu₀ : u≠0 := fun h => zero_ne_one (by simpa only [h,mul_zero] using hu)
  refine ⟨V.subtype u*s,mul_ne_zero ((map_ne_zero_iff _ V.subtype_injective).mpr hu₀) hs,
    fun j => ⟨u*v j,?_,?_⟩⟩
  · rw [map_mul,hm j,Pi.smul_apply,smul_eq_mul,mul_assoc]
  · rw [map_mul]
    by_cases hej : j=i
    · subst j
      rw [basis,ite_eq_left (rfl : i=i),←map_mul,mul_comm u,hu,map_one]
    · rw [basis,ite_eq_right hej,hz _ hej,mul_zero]

private theorem Shape.axis (D : Shape V) (M : Pull.M k) (s : k)
    (hM : M=s • D.matrix.map V.subtype) (hs : s≠0)
    (q : V0) (u v : Pull.V V) (hq : ∀ i, V.subtype (u i)=Pull.incl q i)
    (d : V) (hd : d≠0) (hvec : D.matrix *ᵥ u=d • v)
    (i : Fin 3) (hi : residue V (v i)≠0) (hz : ∀ j, j≠i → residue V (v j)=0) :
    ∃ a : k, a≠0 ∧ Good.Near (residue V) (a • (M *ᵥ Pull.incl q)) (basis i) := by
  let e : k := s*V.subtype d
  have he : e≠0 := mul_ne_zero hs ((map_ne_zero_iff _ V.subtype_injective).mpr hd)
  apply scaled_from_axis M q e⁻¹ (inv_ne_zero he) v _ i hi hz
  intro j
  have hh := congrArg (fun f : Pull.V V => V.subtype (f j)) hvec
  simp only [Matrix.mulVec,dotProduct,map_sum,map_mul,Pi.smul_apply,smul_eq_mul,hq] at hh
  rw [hM,smul_mulVec,Pi.smul_apply,smul_eq_mul]
  simp only [Matrix.mulVec,dotProduct,map_apply]
  rw [hh,←mul_assoc s,←show e=s*V.subtype d from rfl,←mul_assoc,inv_mul_cancel₀ he,one_mul]

private theorem Shape.special (D : Shape V) (M : Pull.M k) (s : k)
    (hM : M=s • D.matrix.map V.subtype) (hs : s≠0)
    (q : V0) (u : Pull.V V) (hq : ∀ j, V.subtype (u j)=Pull.incl q j)
    (hx : (3:V)∣u 0) (hy : residue V (u 1)≠0) (hz : (3:V)∣u 2) :
    ∃ a : k, a≠0 ∧ Good.Near (residue V) (a • (M *ᵥ Pull.incl q)) (basis 2) := by
  obtain ⟨x,hx⟩ := hx
  obtain ⟨z,hz⟩ := hz
  obtain ⟨a,ha⟩ := D.mat3 0 (Or.inl rfl)
  obtain ⟨b,hb⟩ := D.mat3 1 (Or.inr rfl)
  let v0 := D.U 0 0*x+a*u 1+D.U 0 2*z
  let v1 := D.U 1 0*x+b*u 1+D.U 1 2*z
  have h0 : (D.U *ᵥ u) 0=3*v0 := by
    simp only [v0,Matrix.mulVec,dotProduct,Fin.sum_univ_three,hx,hz,ha]
    ring
  have h1 : (D.U *ᵥ u) 1=3*v1 := by
    simp only [v1,Matrix.mulVec,dotProduct,Fin.sum_univ_three,hx,hz,hb]
    ring
  let v : Pull.V V := ![D.π^5*v0,D.π^4*(D.l:V)*v1,(D.b:V)*(D.U *ᵥ u) 2]
  refine D.axis M s hM hs q u v hq (D.π^3) (pow_ne_zero _ D.pi_ne) ?_ 2 ?_ ?_
  · rw [D.mulVec,h0,h1,←D.powπ]
    funext j
    fin_cases j <;> simp [v,Pi.smul_apply,smul_eq_mul] <;> ring
  · have hxu : residue V (u 0)=0 := by rw [hx,map_mul,res3,zero_mul]
    have hzu : residue V (u 2)=0 := by rw [hz,map_mul,res3,zero_mul]
    have he := D.res_eval u 2
    rw [hxu,hzu] at he
    have he' : residue V ((D.U *ᵥ u) 2)=residue V (u 1) := by
      simpa [leading] using he
    have hu : residue V (D.b:V)≠0 := (D.b.map (residue V).toMonoidHom).ne_zero
    change residue V ((D.b:V)*(D.U *ᵥ u) 2)≠0
    rw [map_mul,he']
    exact mul_ne_zero hu hy
  · intro j hj
    fin_cases j
    · simp [v,D.res_pi]
    · simp [v,D.res_pi]
    · exact (hj rfl).elim

private theorem Shape.nearC (D : Shape V) (M : Pull.M k) (s : k)
    (hM : M=s • D.matrix.map V.subtype) (hs : s≠0) :
    ∃ a : k, a≠0 ∧ Good.Near (residue V) (a • (M *ᵥ Pull.incl markerC)) (basis 0) := by
  let u : Pull.V V := ![1,1,1]
  obtain ⟨b,hb⟩ := D.rowC
  have he : (D.U *ᵥ u) 1=3*b := by simpa [u,Matrix.mulVec,dotProduct,Fin.sum_univ_three] using hb
  let v : Pull.V V := ![(D.U *ᵥ u) 0,D.π^6*(D.l:V)*b,D.π^2*(D.b:V)*(D.U *ᵥ u) 2]
  refine D.axis M s hM hs markerC u v ?_ D.π D.pi_ne ?_ 0 ?_ ?_
  · intro j
    fin_cases j <;> simp [u,markerC,Pull.incl]
  · rw [D.mulVec,he,←D.powπ]
    funext j
    fin_cases j <;> simp [v,Pi.smul_apply,smul_eq_mul] <;> ring
  · have hr : residue V ((D.U *ᵥ u) 0)=2+0+2 := by
      simpa [u,leading] using D.res_eval u 0
    have h₃ : (3:ResidueField V)=0 := by exact_mod_cast CharP.cast_eq_zero (ResidueField V) 3
    have hres : residue V ((D.U *ᵥ u) 0)=1 := by linear_combination hr+h₃
    simpa only [v,Matrix.cons_val_zero,hres] using (one_ne_zero : (1:ResidueField V)≠0)
  · intro j hj
    fin_cases j
    · exact (hj rfl).elim
    · simp [v,D.res_pi]
    · simp [v,D.res_pi]

private theorem Shape.axis_column (D : Shape V) (M : Pull.M k) (s : k)
    (hM : M=s • D.matrix.map V.subtype) (hs : s≠0)
    (j : Fin 3) (hj : j=0 ∨ j=2) (q : V0) (hq : q=basis j) :
    ∃ a : k, a≠0 ∧ Good.Near (residue V) (a • (M *ᵥ Pull.incl q)) (basis 1) := by
  subst q
  let u : Pull.V V := Pi.single j (1:V)
  let v : Pull.V V := D.matrix *ᵥ u
  have hU (i : Fin 3) : (D.U *ᵥ u) i=D.U i j := by
    change (D.U *ᵥ Pi.single j (1:V)) i=D.U i j
    rw [Matrix.mulVec_single_one] <;> rfl
  refine D.axis M s hM hs (basis j) u v ?_ 1 (by simp) (by simp [v]) 1 ?_ ?_
  · intro i
    by_cases hi : i=j
    · subst i
      simp [u,Pull.incl,basis]
    · simp [u,Pull.incl,basis,Pi.single_apply,hi,Ne.symm hi]
  · rw [show v=D.matrix *ᵥ u from rfl,D.mulVec]
    change residue V ((D.l:V)*(D.U *ᵥ u) 1)≠0
    rw [hU,map_mul,D.res_U]
    have hu : residue V (D.l:V)≠0 := (D.l.map (residue V).toMonoidHom).ne_zero
    apply mul_ne_zero hu
    rcases hj with rfl|rfl
    · simpa [leading] using (one_ne_zero : (1:ResidueField V)≠0)
    · have h' : (2:ResidueField V)≠0 := by
        simpa using mt (CharP.cast_eq_zero_iff (ResidueField V) 3 2).mp (by decide : ¬ 3 ∣ (2:ℕ))
      simpa [leading] using h'
  · intro i hi
    rw [show v=D.matrix *ᵥ u from rfl,D.mulVec]
    fin_cases i
    · simp [D.res_pi]
    · exact (hi rfl).elim
    · simp [D.res_pi]

variable [IsAlgClosed k]

theorem chart_of_shape (D : Shape V) (M : Pull.M k) (s t : k) (hs : s≠0)
    (hM : M=s • D.matrix.map V.subtype) (hrep : record5.Represents t M)
    (x y z : ℤ) (hx : (3:ℤ)∣x) (hy : ¬ (3:ℤ)∣y) (hz : (3:ℤ)∣z) :
    Chart V ![(x:ℚ),y,z] := by
  have hbase : Above (M *ᵥ Pull.incl record5.anchor) (97336/81:k) := by
    rw [anchor_eq]
    exact above hrep
  refine ⟨M,hrep.compatible record5_base.1,hrep.unit,hbase,?_⟩
  intro i
  fin_cases i
  · change ∃ a : k, a≠0 ∧ Good.Near (residue V) (a • (M *ᵥ Pull.incl origin)) (basis 1)
    exact D.axis_column M s hM hs 0 (Or.inl rfl) origin (by
      ext j; fin_cases j <;> simp [origin,basis])
  · change ∃ a : k, a≠0 ∧ Good.Near (residue V)
        (a • (M *ᵥ Pull.incl ![(x:ℚ),y,z])) (basis 2)
    apply D.special M s hM hs _ ![(x:V),y,z]
    · intro j
      fin_cases j <;> simp [Pull.incl]
    · obtain ⟨b,hb⟩ := hx
      refine ⟨(b:V),?_⟩
      change (x:V)=3*b
      exact_mod_cast hb
    · change residue V (y:V)≠0
      rw [map_intCast]
      exact mt (CharP.intCast_eq_zero_iff (ResidueField V) 3 y).mp hy
    · obtain ⟨b,hb⟩ := hz
      refine ⟨(b:V),?_⟩
      change (z:V)=3*b
      exact_mod_cast hb
  · change ∃ a : k, a≠0 ∧ Good.Near (residue V) (a • (M *ᵥ Pull.incl markerA)) (basis 2)
    apply D.special M s hM hs _ ![(0:V),1,0]
    · intro j
      fin_cases j <;> simp [markerA,Pull.incl]
    · simp
    · simp
    · simp
  · change ∃ a : k, a≠0 ∧ Good.Near (residue V) (a • (M *ᵥ Pull.incl markerB)) (basis 1)
    exact D.axis_column M s hM hs 2 (Or.inr rfl) markerB (by
      ext j; fin_cases j <;> simp [markerB,basis])
  · exact D.nearC M s hM hs

end
end FctCubeSeven.C5.Third

end

section

/-!
Realize the mod-seven C5 character at the prime three by a reduction of
an actual elliptic quotient.  The root and matrix data are used in
characteristic zero before reduction.  No Néron component table,
principal-divisor reciprocity assertion, or group-counting oracle is
needed for this one character.
-/
namespace FctCubeSeven.C5.Third
open IsLocalRing Matrix Polynomial FctCubeSeven.Octic FctCubeSeven.Octic.Flex FctCubeSeven.C5.Octic KleinTensor
open Good.Seeds Cyclic.Special C5.Realization
open scoped Classical
noncomputable section

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
variable {V : ValuationSubring k} [CharP (ResidueField V) 3]

private theorem prime_three_root :
    ∃ π : V, π^7=3 := by
  let f : V[X] := X^7-Polynomial.C (3:V)
  have hm : f.Monic := by unfold f; monicity!
  have hρ : residue V (3:V)=0 := by
    rw [map_ofNat]
    exact_mod_cast CharP.cast_eq_zero (ResidueField V) 3
  obtain ⟨π,hπ,_⟩ := lift_any (ρ:=residue V) f hm 0 (by
    simp [f,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,hρ])
  exact ⟨π,by simpa [f,sub_eq_zero] using hπ⟩

private theorem coeff_unit (x : V) (n : ℤ) (hx : (3:V)∣x-(n:V)) (hn : ¬ (3:ℤ)∣n) :
    IsUnit x := by
  obtain ⟨b,hb⟩ := hx
  have hρ : residue V (3:V)=0 := by
    rw [map_ofNat]
    exact_mod_cast CharP.cast_eq_zero (ResidueField V) 3
  have h := congrArg (residue V) hb
  rw [map_sub,map_intCast,map_mul,hρ,zero_mul] at h
  apply isUnit_of_map_unit (residue V) x
  rw [sub_eq_zero.mp h,isUnit_iff_ne_zero,Ne,CharP.intCast_eq_zero_iff (ResidueField V) 3]
  exact hn

private theorem unit_root (a : Vˣ) :
    ∃ L : Vˣ, L^7=a := by
  letI : IsAlgClosed (ResidueField V) := Good.closed (ρ:=residue V) residue_surjective
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (residue V (a:V)) (by decide : 0<(7:ℕ))
  have ha : residue V (a:V)≠0 := (a.map (residue V).toMonoidHom).ne_zero
  have hu₀ : u≠0 := by
    intro he
    rw [he,zero_pow (by decide : (7:ℕ)≠0)] at hu
    exact ha hu.symm
  let f : V[X] := X^7-Polynomial.C (a:V)
  have hm : f.Monic := by unfold f; monicity!
  obtain ⟨l,hl,hlr⟩ := lift_any (ρ:=residue V) f hm u (by simp [f,hu])
  obtain ⟨L,rfl⟩ := isUnit_of_map_unit (residue V) l (by rw [hlr]; exact isUnit_iff_ne_zero.mpr hu₀)
  refine ⟨L,Units.ext ?_⟩
  simpa [f,sub_eq_zero] using hl

private theorem divide_ratio {p a b c L B : k}
    (hp : p≠0) (ha : a≠0) (hc : c≠0) (hL : L≠0)
    (h : L^7*(a^2*c)=b^3) (h' : B*(a*L^2)=b) :
    (L/p^8)^7=(p^63*b)^3/((p^91*a)^2*(p^63*c)) ∧
      B/p^12=(p^63*b)/((p^91*a)*(L/p^8)^2) := by
  constructor
  · apply (eq_div_iff (mul_ne_zero (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ hp) ha))
      (mul_ne_zero (pow_ne_zero _ hp) hc))).mpr
    calc
      (L/p^8)^7*((p^91*a)^2*(p^63*c)) = (L^7*(a^2*c))*p^189 := by
        rw [div_pow,←pow_mul]
        field_simp [hp] <;> ring
      _ = (p^63*b)^3 := by rw [h]; ring
  · apply (eq_div_iff (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hp) ha)
      (pow_ne_zero _ (div_ne_zero hL (pow_ne_zero _ hp))))).mpr
    calc
      (B/p^12)*((p^91*a)*(L/p^8)^2)=(B*(a*L^2))*p^63 := by
        rw [div_pow,←pow_mul]
        field_simp [hp] <;> ring
      _ = p^63*b := by rw [h']; ring

set_option maxHeartbeats 12000000 in
theorem actual_chart (x y z : ℤ) (hx : (3:ℤ)∣x) (hy : ¬ (3:ℤ)∣y) (hz : (3:ℤ)∣z) :
    Chart V ![(x:ℚ),y,z] := by
  obtain ⟨π,hπ⟩ := prime_three_root (V:=V)
  have π₀ : π≠0 := by
    intro hh
    rw [hh,zero_pow (by decide : (7:ℕ)≠0)] at hπ
    exact (by norm_num : (0:V)≠3) hπ
  obtain ⟨t,r,ht,hr,U,B,hU,hB⟩ := normalized_entry (V:=V)
  have h0 : (3:V)∣U 0-((2:ℤ):V) := by with_unfolding_all exact (hU 0).2
  have h1 : (3:V)∣U 1-((1:ℤ):V) := by with_unfolding_all exact (hU 1).2
  have h2 : (3:V)∣U 2-((2:ℤ):V) := by with_unfolding_all exact (hU 2).2
  have ua := coeff_unit (U 0) 2 h0 (by decide)
  have ub := coeff_unit (U 1) 1 h1 (by decide)
  have uc := coeff_unit (U 2) 2 h2 (by decide)
  let A : Vˣ := ua.unit
  let B₁ : Vˣ := ub.unit
  let C : Vˣ := uc.unit
  obtain ⟨L,hL⟩ := unit_root (B₁^3/(A^2*C))
  let W : Vˣ := B₁/(A*L^2)
  let D : Shape V := ⟨π,L,W,B,hπ,fun i j => (hB i j).2⟩
  let p : k := V.subtype π
  let l : k := (V.subtype (L:V))/p^8
  let b : k := (V.subtype (W:V))/p^12
  have hp : p≠0 := (map_ne_zero_iff _ V.subtype_injective).mpr π₀
  have hA : (A:V)=U 0 := IsUnit.unit_spec ua
  have hB₁ : (B₁:V)=U 1 := IsUnit.unit_spec ub
  have hC : (C:V)=U 2 := IsUnit.unit_spec uc
  have hπK : p^7=(3:k) := by
    change (V.subtype π)^7=(3:k)
    simpa only [map_pow,map_ofNat] using congrArg V.subtype hπ
  have hpows (n : ℕ) : (3:k)^n=p^(7*n) := by rw [pow_mul p 7 n,hπK]
  have ca : Tri.value (V.subtype t) (V.subtype r) record5.a=p^91*(V.subtype (A:V)) := by
    have h := congrArg V.subtype
      (show Tri.value t r record5.a=(3:V)^13*U 0 from (hU 0).1)
    rw [←hA] at h
    simpa only [tri_map,map_mul,map_pow,map_ofNat,hpows 13] using h
  have cb : Tri.value (V.subtype t) (V.subtype r) record5.b=p^63*(V.subtype (B₁:V)) := by
    have h := congrArg V.subtype
      (show Tri.value t r record5.b=(3:V)^9*U 1 from (hU 1).1)
    rw [←hB₁] at h
    simpa only [tri_map,map_mul,map_pow,map_ofNat,hpows 9] using h
  have cc : Tri.value (V.subtype t) (V.subtype r) record5.c=p^63*(V.subtype (C:V)) := by
    have h := congrArg V.subtype
      (show Tri.value t r record5.c=(3:V)^9*U 2 from (hU 2).1)
    rw [←hC] at h
    simpa only [tri_map,map_mul,map_pow,map_ofNat,hpows 9] using h
  let f : Vˣ →* k := V.subtype.toMonoidHom.comp (Units.coeHom V)
  have f_apply (u : Vˣ) : f u=V.subtype (u:V) := rfl
  have neU (u : Vˣ) : V.subtype (u:V)≠0 := (u.map V.subtype.toMonoidHom).ne_zero
  have hL' : (V.subtype (L:V))^7*((V.subtype (A:V))^2*(V.subtype (C:V)))=(V.subtype (B₁:V))^3 := by
    have h := congrArg f (show L^7*(A^2*C)=B₁^3 by rw [hL,div_mul_cancel])
    simp only [map_mul,map_pow] at h
    simpa only [f_apply] using h
  have hW' : (V.subtype (W:V))*((V.subtype (A:V))*(V.subtype (L:V))^2)=(V.subtype (B₁:V)) := by
    have h := congrArg f (show W*(A*L^2)=B₁ by exact div_mul_cancel _ _)
    simp only [map_mul,map_pow] at h
    simpa only [f_apply] using h
  have hlb := divide_ratio hp (neU A) (neU C) (neU L) hL' hW'
  have hl : l^7=(Tri.value (V.subtype t) (V.subtype r) record5.b)^3/
      ((Tri.value (V.subtype t) (V.subtype r) record5.a)^2*Tri.value (V.subtype t) (V.subtype r) record5.c) := by
    rw [ca,cb,cc]
    exact hlb.1
  have hb : b=Tri.value (V.subtype t) (V.subtype r) record5.b/(Tri.value (V.subtype t) (V.subtype r) record5.a*l^2) := by
    rw [ca,cb]
    exact hlb.2
  have htK : (V.subtype t)^8=Row.value (V.subtype t) record5.T := by
    simpa only [map_pow,Row.value_map] using congrArg V.subtype ht
  have hrK : (V.subtype r)^3=Tri.value (V.subtype t) (V.subtype r) record5.A := by
    simpa only [map_pow,tri_map] using congrArg V.subtype hr
  obtain ⟨d,hd,hrep⟩ := record5_ok.rep_scaled htK hrK hl hb
  let G : Pull.M k := Matrix.diagonal ![(1:k),l,b]*record5.model (V.subtype t) (V.subtype r)
  have hG : G=p^27 • D.matrix.map V.subtype := by
    ext i j
    simp only [G,Shape.matrix,diagonal_mul,Matrix.smul_apply,smul_eq_mul,Matrix.map_apply,
      map_mul]
    have hh := congrArg V.subtype (hB i j).1
    simp only [model_map,map_mul,map_pow,map_ofNat] at hh
    fin_cases i
    · with_unfolding_all change (1:k)*record5.model (V.subtype t) (V.subtype r) 0 j=
        p^27*(p*V.subtype (B 0 j))
      with_unfolding_all change record5.model (V.subtype t) (V.subtype r) 0 j=
        (3:k)^4*V.subtype (B 0 j) at hh
      rw [one_mul,hh,hpows 4]
      ring
    · with_unfolding_all change l*record5.model (V.subtype t) (V.subtype r) 1 j=
        p^27*(V.subtype (L:V)*V.subtype (B 1 j))
      with_unfolding_all change record5.model (V.subtype t) (V.subtype r) 1 j=
        (3:k)^5*V.subtype (B 1 j) at hh
      rw [hh,hpows 5]
      unfold l
      field_simp [hp] <;> ring
    · with_unfolding_all change b*record5.model (V.subtype t) (V.subtype r) 2 j=
        p^27*(V.subtype (π^3*(W:V))*V.subtype (B 2 j))
      with_unfolding_all change record5.model (V.subtype t) (V.subtype r) 2 j=
        (3:k)^6*V.subtype (B 2 j) at hh
      rw [hh,hpows 6,map_mul,map_pow,show V.subtype π=p from rfl]
      unfold b
      field_simp [hp] <;> ring
  have hs : d*p^27≠0 := mul_ne_zero hd (pow_ne_zero _ hp)
  exact chart_of_shape D (d • G) (d*p^27) t hs
    (by rw [hG,smul_smul]) hrep x y z hx hy hz

theorem vanishes_at_three {ζ : k} {N : Pull.M k}
    (hζ : IsPrimitiveRoot ζ 7) (hN : Pull.Compatible 4 N 1)
    (hbase : Above (N *ᵥ Pull.incl record5.anchor) (97336/81:k))
    (X Y Z : ℤ) (hx : (3:ℤ)∣X) (hy : ¬ (3:ℤ)∣Y) (hz : (3:ℤ)∣Z)
    (hP : Quartic 4 X Y Z=0) {m x y z : ℤ}
    (hrel : periods ζ (push (fun q => N *ᵥ Pull.incl q)
       (marks origin ![(X:ℚ),Y,Z] markerA markerB markerC m x y z))=0) :
    (⟨m,x,y,z⟩ : C5.RelationCoeffs 7).vanishes 1 1 0 3 := by
  obtain ⟨V,hV⟩ := Good.over_prime k 3 (by decide)
  letI := hV
  exact vanishes_of_chart V (actual_chart (V:=V) X Y Z hx hy hz) hζ hN hbase
    (by simpa [Pull.fi] using hP) hrel

end
end FctCubeSeven.C5.Third

end
