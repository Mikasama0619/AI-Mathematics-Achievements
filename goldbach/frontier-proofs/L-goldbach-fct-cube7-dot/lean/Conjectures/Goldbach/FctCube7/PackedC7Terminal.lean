import Conjectures.Goldbach.FctCube7.PackedJointGrid
import Conjectures.Goldbach.FctCube7.ReductionRank
import Conjectures.Goldbach.FctCube7.SmoothPrepared
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Positivity
import Conjectures.Goldbach.FctCube7.C5Global
import Conjectures.Goldbach.FctCube7.ReductionRadical
import Conjectures.Goldbach.FctCube7.SmoothUnits
import Conjectures.Goldbach.FctCube7.PackedThreeOutsideCosets
import Conjectures.Goldbach.FctCube7.ReductionIndex
import Conjectures.Goldbach.FctCube7.Smooth7D
import Conjectures.Goldbach.FctCube7.PackedGridMarkedRelation
import Conjectures.Goldbach.FctCube7.PackedJointOddBase
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Conjectures.Goldbach.FctCube7.Points
import Conjectures.Goldbach.FctCube7.PackedJointOddLift

section JoinC7DyadicPair

/-! Paired global and dyadic models for C7. This stage uses the
actual registered curve and is independent of the arithmetic
classification and the separate odd-prime reduction grids. -/
namespace FctCubeSeven.GridFrames

open Matrix NumberField Octic Octic.Flex Cyclic Cyclic.Special KleinTensor
open C5.Realization
open scoped Classical

noncomputable section

variable {K k L:Type} [Field K] [NumberField K] [Field k] [CharZero k] [IsAlgClosed k]
    [Field L] [CharZero L] [Algebra ℚ_[2] L] [IsAlgClosed L]

structure C7Pair (θ:𝓞 K) (ζ:k) (φ:k→ₐ[ℚ]L) where
  N : Pull.M k
  t : k
  lab : (K→ₐ[ℚ]k)≃Idx
  loc : (K→ₐ[ℚ]L)≃Idx
  globalRep : record7.Represents t N
  localRep : record7.Represents (φ t) (N.map φ)
  globalLabels : ∀ t, record7.Linked 6 ζ N (t (θ:K)) (lab t)
  localLabels : ∀ t, record7.Linked 6 (φ ζ) (N.map φ) (t (θ:K)) (loc t)
  labelAgreement : ∀ t, loc (φ.comp t)=lab t
  s : ∀ g:Gal(k/ℚ), Motion ζ g (Cyclic.Passport.move N g)
  u : ∀ g:Gal(L/ℚ_[2]), Motion (φ ζ) (restrictionQ g) (Cyclic.Passport.move (N.map φ) (restrictionQ g))

theorem c7_pair (θ:𝓞 K) (hθ:θ^8=C5.Octic.Row.value θ (Smooth.original 0))
    (P:PowerBasis ℚ K) (hp:P.gen=(θ:K)) (hd:P.dim=8) {ζ:k} (hz:IsPrimitiveRoot ζ 7)
    (φ:k→ₐ[ℚ]L) : Nonempty (C7Pair θ ζ φ) := by
  have hθ' : (θ:K)^8=C5.Octic.Row.value (θ:K) record7.T := by
    rw [show record7.T=Smooth.original 0 from rfl]
    simpa only [map_pow,C5.Octic.Row.value_map] using
      congrArg (algebraMap (𝓞 K) K) hθ
  obtain ⟨N,t,lab,loc,hN,hL,hG,hD,hC⟩ := record7_registered.paired record7_ok hθ' P hp hd hz φ
  let s := fun g:Gal(k/ℚ) => Classical.choice (motions hz (hN.compatible record7_registered)
    hN.unit record7.anchor (hN.above record7_registered) g)
  let u := fun g:Gal(L/ℚ_[2]) => Classical.choice
    (motions (hz.map_of_injective φ.injective) (hL.compatible record7_registered)
      hL.unit record7.anchor (hL.above record7_registered) (restrictionQ g))
  exact ⟨⟨N,t,lab,loc,hN,hL,hG,hD,hC,s,u⟩⟩

variable {θ:𝓞 K} {ζ:k} {φ:k→ₐ[ℚ]L}

theorem C7Pair.global_action (m:C7Pair θ ζ φ) (hz:IsPrimitiveRoot ζ 7)
    (g:Gal(k/ℚ)) (t:K→ₐ[ℚ]k) : (m.s g).label (m.lab t)=m.lab (g.toAlgHom.comp t) :=
  Entry.Linked.motion record7_registered record7_ok hz m.globalRep m.globalLabels g (m.s g) t

theorem C7Pair.local_action (m:C7Pair θ ζ φ) (hz:IsPrimitiveRoot ζ 7)
    (g:Gal(L/ℚ_[2])) (t:K→ₐ[ℚ]L) :
    (m.u g).label (m.loc t)=m.loc (translate g t) :=
  Entry.Linked.motion record7_registered record7_ok
    (hz.map_of_injective φ.injective)
    m.localRep m.localLabels (restrictionQ g) (m.u g) t

theorem C7Pair.restrict [IsAlgClosure ℚ k] (m:C7Pair θ ζ φ) (hz:IsPrimitiveRoot ζ 7) :
    Nonempty (Restriction φ (fun g:Gal(k/ℚ)=>g) (fun g=>(m.s g).label)
      restrictionQ (fun g=>(m.u g).label)) := by
  obtain ⟨r,hr,hr'⟩ := restrict_motion hz m.globalRep.unit record7.anchor
    (m.globalRep.above record7_registered) φ restrictionQ m.s m.u
  exact ⟨⟨r,hr,hr'⟩⟩


end
end FctCubeSeven.GridFrames

end JoinC7DyadicPair

section JoinC7ResidueGrid

/-! An explicit C7 dyadic square-residue obstruction. The seven
generator rows below are treated here as finite residue inputs; their
identification with actual contact cubics is a separate statement. -/
namespace FctCubeSeven.C7.Dyadic

open C5.Octic C5.Octic.Row

def octic : Row := Smooth.original 0

def etaRow : Row := ⟨-264,-272,-93,99,118,57,12,1⟩

theorem ramification {A : Type} [CommRing A] {t : A} (h : t^8 = value t octic) :
    (t^2+t+1)^4 = 2*value t etaRow := by
  change t^8=value t (⟨-529,-548,-196,182,217,98,14,-2⟩ : Row) at h
  simp only [etaRow,value,Int.cast_neg,Int.cast_ofNat] at h ⊢
  linear_combination h

def mulResidue (u v : Row) : Row := rem (Smooth.product octic u v) 4

theorem value_mulResidue {A : Type} [CommRing A] [CharP A 4] {t : A}
    (h : t^8 = value t octic) (u v : Row) :
    value t (mulResidue u v) = value t u*value t v := by
  rw [mulResidue,value_rem,Smooth.product_value h]

def globalTail (i : Fin 3) : Row :=
  match i.val with
  | 0 => ⟨3,1,3,2,1,3,1,1⟩
  | 1 => ⟨1,3,0,2,1,1,3,1⟩
  | _ => ⟨0,0,0,1,0,2,1,1⟩

def testRows (i : Fin 3) : Row :=
  match i.val with
  | 0 => ⟨0,3,1,3,3,3,0,2⟩
  | 1 => ⟨0,2,3,2,1,2,0,2⟩
  | _ => ⟨2,0,2,3,3,2,1,0⟩

def includeRow (b : Bool) (x : Row) : Row := if b then x else scalar 1

def selected (n : Fin 64) : Row :=
  mulResidue (mulResidue (mulResidue
     (includeRow (n.val.testBit 0) (globalTail 0))
     (includeRow (n.val.testBit 1) (globalTail 1)))
     (mulResidue (includeRow (n.val.testBit 2) (globalTail 2))
       (includeRow (n.val.testBit 3) (testRows 0))))
     (mulResidue (includeRow (n.val.testBit 4) (testRows 1))
       (includeRow (n.val.testBit 5) (testRows 2)))

def scalarCorrection (n : Fin 64) (b c : Bool) : Row :=
  mulResidue (mulResidue (selected n) (includeRow b (rem etaRow 4)))
    (includeRow c (scalar 3))

def code (u : Row) : ℕ :=
  u.a.toNat+4*(u.b.toNat+4*(u.c.toNat+4*(u.d.toNat+4*(u.e.toNat+
    4*(u.f.toNat+4*(u.g.toNat+4*u.h.toNat))))))

def squareCodes : List ℕ := [
  0,1,3,16,25,48,59,256,258,289,291,400,411,441,513,515,
  546,768,770,801,803,923,944,953,2186,2193,2217,2219,2227,2330,2440,2442,
  2712,2728,2729,2731,2744,2874,2952,2954,4096,4128,4225,4257,4281,4376,4378,4393,
  4490,4499,4520,4529,4624,4656,4739,4761,4771,4873,4920,4922,6163,6400,6434,6561,
  6576,6578,6707,6794,6808,6826,6840,6939,6969,7041,7056,7058,8194,8208,8240,8601,
  8626,8635,8729,8736,8763,9106,9113,9147,10376,10552,10633,10635,10897,10904,10922,10931,
  10936,11032,11145,11147,12288,12320,12419,12443,12451,12555,12568,12570,12816,12848,12929,12961,
  12987,13099,13112,13114,13194,13203,13224,13233,14385,14619,14649,14723,14768,14770,14865,14986,
  15000,15018,15032,15104,15138,15248,15250,15267,32792,32809,32810,32811,32824,33065,33067,33169,
  33178,33203,33288,33299,33321,33323,33329,33577,33579,33681,33715,33722,34945,34947,34976,35088,
  35457,35458,35459,35472,35483,35504,35513,35632,37041,37121,37250,37280,37386,37402,37418,37434,
  37521,37665,37787,37817,38915,38939,38947,39040,39072,39176,39187,39210,39217,39305,39425,39457,
  39483,39570,39602,39849,40979,40984,41000,41009,41016,41224,41226,41363,41393,41400,41482,41736,
  41738,41875,41880,41905,43163,43170,43193,43314,43392,43393,43394,43395,43648,43664,43696,43794,
  43904,43905,43906,43907,45203,45347,45467,45497,45578,45594,45610,45626,45747,45827,45954,45984,
  47105,47137,47161,47232,47264,47531,47619,47641,47651,47762,47794,47880,47891,47914,47921,48011
]

theorem square_residue (r : Fin 256) :
    squareCodes.contains (code (mulResidue (digits 2 r.val) (digits 2 r.val))) = true := by
  exact (by decide +kernel : ∀ x : Fin 256,
    squareCodes.contains (code (mulResidue (digits 2 x.val) (digits 2 x.val))) = true) r

theorem nontrivial_excluded (n : Fin 64) (b c : Bool) (hn : n ≠ 0) :
    squareCodes.contains (code (scalarCorrection n b c)) = false := by
  exact (by decide +kernel : ∀ x : Fin 64, ∀ b c : Bool, x ≠ 0 →
    squareCodes.contains (code (scalarCorrection x b c)) = false) n b c hn

theorem residue_obstruction (n : Fin 64) (b c : Bool) (r : Fin 256)
    (h : scalarCorrection n b c = mulResidue (digits 2 r.val) (digits 2 r.val)) :
    n = 0 := by
  by_contra hn
  have hf := nontrivial_excluded n b c hn
  rw [h, square_residue] at hf
  contradiction

end FctCubeSeven.C7.Dyadic

end JoinC7ResidueGrid

section JoinC7DyadicPoints

/-! The three degree-zero dyadic test points for the seventh curve
come from simple Hensel roots, including the replacement third point. -/
namespace FctCubeSeven.C7.Dyadic

open Polynomial

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

def chartX : Fin 3 → ℤ := ![2,2,-3]
def chartY : Fin 3 → ℤ := ![2,-1,1]
def chartZ : Fin 3 → ℤ := ![-1,3,-3]
def stride : Fin 3 → ℤ := ![8,8,4]
def factor : Fin 3 → ℤ := ![32,16,16]

def curve {R : Type} [CommRing R] (x y z : R) : R :=
  -3*x^4-6*x^3*z+6*x^2*y^2-6*x^2*y*z+15*x^2*z^2-4*x*y^3
    -6*x*y*z^2-4*x*z^3+6*y^2*z^2-6*y*z^3

def cubic : Fin 3 → ℤ[X] := ![(C (5 : ℤ) + C (-69 : ℤ)*X^1 + C (240 : ℤ)*X^2 + C (-320 : ℤ)*X^3),(C (35 : ℤ) + C (195 : ℤ)*X^1 + C (240 : ℤ)*X^2 + C (-64 : ℤ)*X^3),(C (48 : ℤ) + C (-171 : ℤ)*X^1 + C (105 : ℤ)*X^2 + C (24 : ℤ)*X^3)]
def centre : Fin 3 → ℤ := ![594312881,648942031,2098080656]
private def shifted : Fin 3 → ℤ[X] := ![(C (-62559826748164418936 : ℤ) + C (-339079488216349171749 : ℤ)*X^1 + C (-612613052739071508480 : ℤ)*X^2 + C (-368934881474191032320 : ℤ)*X^3),(C (-16289127121030393796 : ℤ) + C (-80856145531401577437 : ℤ)*X^1 + C (-133784870149253234688 : ℤ)*X^2 + C (-73786976294838206464 : ℤ)*X^3),(C (206432423729910439914 : ℤ) + C (316939856054457041781 : ℤ)*X^1 + C (162201380546766962688 : ℤ)*X^2 + C (27670116110564327424 : ℤ)*X^3)]
private def constant : Fin 3 → ℤ := ![-62559826748164418936,-16289127121030393796,206432423729910439914]
private def linear : Fin 3 → ℤ := ![-339079488216349171749,-80856145531401577437,316939856054457041781]

theorem chart_equation {R : Type} [CommRing R] (i : Fin 3) (w : R) :
    curve (chartX i : R) (chartY i : R) ((chartZ i : R)+(stride i : R)*w)
      = (factor i : R)*(cubic i).aeval w := by
  fin_cases i <;>
    simp [curve,chartX,chartY,chartZ,stride,factor,cubic,aeval_X,map_ofNat] <;> ring

private theorem scaled (j : Fin 3) :
    (cubic j).comp (C (centre j)+C ((2:ℤ)^30)*X)=C ((2:ℤ)^30)*shifted j := by
  fin_cases j <;> simp [cubic,shifted,centre,add_comp,mul_comp,pow_comp] <;> ring

private theorem atZero (j : Fin 3) : (shifted j).aeval (0:ℤ_[2])=(constant j:ℤ_[2]) := by
  fin_cases j <;> simp [shifted,constant,map_ofNat]

private theorem derivZero (j : Fin 3) :
    (shifted j).derivative.aeval (0:ℤ_[2])=(linear j:ℤ_[2]) := by
  fin_cases j <;> simp [shifted,linear,derivative_mul,derivative_pow,map_ofNat]

private theorem constant_even (j : Fin 3) : (2:ℤ)∣constant j := by
  fin_cases j <;> decide +kernel

private theorem linear_odd (j : Fin 3) : ¬ (2:ℤ)∣linear j := by
  fin_cases j <;> decide +kernel

theorem root_near (j : Fin 3) :
    ∃ w : ℤ_[2], (cubic j).aeval ((centre j:ℤ_[2])+2^30*w)=0 := by
  have hB : ‖(linear j:ℤ_[2])‖=1 := le_antisymm (PadicInt.norm_le_one _)
    (le_of_not_gt (mt (PadicInt.norm_int_lt_one_iff_dvd (linear j)).mp (linear_odd j)))
  have h : ‖(shifted j).aeval (0:ℤ_[2])‖ < ‖(shifted j).derivative.aeval (0:ℤ_[2])‖^2 := by
    rw [atZero,derivZero,hB,one_pow]
    exact (PadicInt.norm_int_lt_one_iff_dvd _).mpr (constant_even j)
  obtain ⟨u,hu,_⟩ := hensels_lemma h
  have he := congrArg (fun p : ℤ[X] => p.aeval u) (scaled j)
  have harg : (C (centre j)+C ((2:ℤ)^30)*X : ℤ[X]).aeval u =
      (centre j:ℤ_[2])+2^30*u := by
    rw [map_add,map_mul,aeval_C,aeval_C,aeval_X]
    change (centre j:ℤ_[2])+(((2:ℤ)^30:ℤ):ℤ_[2])*u=_
    simp only [Int.cast_pow,Int.cast_ofNat]
  rw [aeval_comp,harg,map_mul,hu,mul_zero] at he
  exact ⟨u,he⟩

def seed (i : Fin 3) : ℤ := chartZ i+stride i*centre i

theorem point_near (i : Fin 3) :
    ∃ w : ℤ_[2], curve (chartX i : ℤ_[2]) (chartY i : ℤ_[2])
      ((seed i : ℤ_[2])+((stride i : ℤ_[2])*2^30)*w) = 0 := by
  obtain ⟨w,hw⟩ := root_near i
  refine ⟨w,?_⟩
  have hz : (seed i : ℤ_[2])+((stride i : ℤ_[2])*2^30)*w =
      (chartZ i:ℤ_[2])+(stride i:ℤ_[2])*((centre i:ℤ_[2])+2^30*w) := by
    simp only [seed,Int.cast_add,Int.cast_mul]
    ring
  rw [hz,chart_equation,hw,mul_zero]

end
end FctCubeSeven.C7.Dyadic

end JoinC7DyadicPoints

section JoinC7DyadicData

/-! Exact, integer arithmetic with the original C7 polynomial,
registered contact cubics, and the inherited global marker data. -/
namespace FctCubeSeven.C7.Dyadic

open C5.Octic C5.Octic.Row KleinTensor

def parameterRow : Row := ⟨1,1,1,0,0,0,0,0⟩

theorem value_parameter {A : Type} [CommRing A] (t : A) :
    value t parameterRow=t^2+t+1 := by simp [parameterRow,value]<;> ring

def rowPower (r : Row) : ℕ → Row
  | 0 => scalar 1
  | n+1 => Smooth.product octic (rowPower r n) r

theorem value_powerRow {A : Type} [CommRing A] {t : A} (ht : t^8=value t octic)
    (r : Row) (n : ℕ) : value t (rowPower r n)=(value t r)^n := by
  induction n with
  | zero => simp [rowPower,value_scalar]
  | succ n ih => rw [rowPower,Smooth.product_value ht,ih,pow_succ]

def scaleRow (d : ℤ) (r : Row) : Row :=
  ⟨d*r.a,d*r.b,d*r.c,d*r.d,d*r.e,d*r.f,d*r.g,d*r.h⟩

theorem value_scaleRow {A : Type} [CommRing A] (t : A) (d : ℤ) (r : Row) :
    value t (scaleRow d r)=(d:A)*value t r := by
  simp only [scaleRow,value,Int.cast_mul]
  ring

def horner (a : Row) (d : ℤ) (r : Row) : Row :=
  sub (Smooth.product octic a r) (scalar (-d))

theorem value_horner {A : Type} [CommRing A] {t : A} (ht : t^8=value t octic)
    (a : Row) (d : ℤ) (r : Row) : value t (horner a d r)=value t a*value t r+d := by
  rw [horner,value_sub,Smooth.product_value ht,value_scalar,Int.cast_neg,sub_neg_eq_add]

def homogeneous (a : Row) (d : ℤ) (u : Row) : Row :=
  horner a (u.a*d^7) (horner a (u.b*d^6) (horner a (u.c*d^5)
    (horner a (u.d*d^4) (horner a (u.e*d^3) (horner a (u.f*d^2)
      (horner a (u.g*d) (scalar u.h)))))))

theorem value_homogeneous {A : Type} [Field A] {t : A} (ht : t^8=value t octic)
    (a : Row) (d : ℤ) (hd : (d:A)≠0) (u : Row) :
    value t (homogeneous a d u)=(d:A)^7*value (value t a/(d:A)) u := by
  simp only [homogeneous,value_horner ht,value_scalar,Int.cast_mul,Int.cast_pow]
  generalize value t a = x
  let y := x/(d:A)
  change _=(d:A)^7*value y u
  have hxy : x=(d:A)*y := by
    calc
      x = (x/(d:A))*(d:A) := (div_mul_cancel₀ _ hd).symm
      _ = (d:A)*y := mul_comm _ _
  rw [hxy]
  unfold value
  ring

structure MarkerDatum where
  num : Row
  den : ℤ

/-- The four C7 marker numerators and denominators. Their identification
with the inherited global unit values is proved separately, after
the number-field unit module is available. -/
def markDatum (i : Fin 4) : MarkerDatum :=
  ![⟨⟨526,-595,-231,234,57,-18,-1,1⟩,108⟩,
    ⟨⟨1781,-1195,-86,377,-26,-19,5,0⟩,108⟩,
    ⟨⟨4735,-5235,1366,953,-458,-7,27,-4⟩,324⟩,
    ⟨⟨-92251,103179,-26794,-17843,8906,37,-507,82⟩,324⟩] i

def globalNum (i : Fin 4) : Row :=
  homogeneous (Smooth.genData 0).num (Smooth.genData 0).den (markDatum i).num

def globalDen (i : Fin 4) : ℤ :=
  (markDatum i).den*(Smooth.genData 0).den^7

def globalOdd (i : Fin 4) : ℤ := globalDen i/4

theorem globalDen_twos (i : Fin 4) : globalDen i=2^2*globalOdd i := by
  fin_cases i <;> decide +kernel

theorem globalOdd_unit (i : Fin 4) : ¬ (2:ℤ)∣globalOdd i := by
  fin_cases i <;> decide +kernel

def globalOrd (i : Fin 4) : ℕ := if i=0 then 1 else 0

def globalRow (i : Fin 4) : Row :=
  ![⟨2,3,3,1,1,3,2,0⟩,globalTail 0,globalTail 1,globalTail 2] i

def globalRem (i : Fin 4) : ℕ := ![3,0,0,0] i
def globalK (i : Fin 4) : ℕ := ![1,0,0,0] i

theorem local_exponents_global (i : Fin 4) : globalOrd i+globalRem i=4*globalK i := by
  fin_cases i <;> decide

theorem global_rows (i : Fin 4) :
    rem (Smooth.product octic (globalNum i) (rowPower parameterRow (globalRem i)))
      (2^(2+globalK i+2)) =
    rem (scaleRow (globalDen i*2^globalK i)
      (Smooth.product octic (rowPower etaRow (globalK i)) (globalRow i))) (2^(2+globalK i+2)) := by
  apply matched
  fin_cases i <;> decide +kernel

def contactRow (e : Form3 Row) (x y z : ℤ) : Row :=
  ⟨e.val (fun r => r.a) x y z,e.val (fun r => r.b) x y z,e.val (fun r => r.c) x y z,
    e.val (fun r => r.d) x y z,e.val (fun r => r.e) x y z,e.val (fun r => r.f) x y z,
    e.val (fun r => r.g) x y z,e.val (fun r => r.h) x y z⟩

theorem value_contactRow {A : Type} [CommRing A] (t : A) (e : Form3 Row) (x y z : ℤ) :
    value t (contactRow e x y z)=e.val (value t) (x:A) (y:A) (z:A) := by
  simp only [contactRow,value,Form3.val,Int.cast_add,Int.cast_mul,Int.cast_pow]
  ring

def testNum (i : Fin 3) : Row :=
  Smooth.product octic (contactRow record7.N (chartX i) (chartY i) (seed i)) record7.N.m003

def testOrd (i : Fin 3) : ℕ := ![84,78,92] i

def testRem (i : Fin 3) : ℕ := ![0,2,0] i

def testK (i : Fin 3) : ℕ := ![21,20,23] i

theorem local_exponents_test (i : Fin 3) : testOrd i+testRem i=4*testK i := by
  fin_cases i <;> decide

theorem test_rows (i : Fin 3) :
    rem (Smooth.product octic (testNum i) (rowPower parameterRow (testRem i))) (2^(testK i+2)) =
    rem (scaleRow (2^testK i)
      (Smooth.product octic (rowPower etaRow (testK i)) (testRows i))) (2^(testK i+2)) := by
  apply matched
  fin_cases i <;> decide +kernel

end FctCubeSeven.C7.Dyadic

end JoinC7DyadicData

section JoinC7DyadicOrder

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

end JoinC7DyadicOrder

section JoinC7DyadicResidue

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
  simp only [divBit,←Int.natCast_mod,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (h 0),Nat.mod_eq_of_lt (h 1),Nat.mod_eq_of_lt (h 2),Nat.mod_eq_of_lt (h 3),
    Nat.mod_eq_of_lt (h 4),Nat.mod_eq_of_lt (h 5),Nat.mod_eq_of_lt (h 6),Nat.mod_eq_of_lt (h 7)]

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

end JoinC7DyadicResidue

section JoinC7DyadicScalar

/-! Strip a rational dyadic scalar from a square in the actual C7
fraction field. Retain both possible odd scalar residues. -/
namespace FctCubeSeven.C7.Dyadic

open C5.Octic C5.Octic.Row IsDiscreteValuationRing
noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance : Fact (1 < (4:ℕ)) := ⟨by decide⟩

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
    (h : ScalarSquare (algebraMap LocalOrder LocalField u)) :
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
    (h : ScalarSquare (algebraMap LocalOrder LocalField (u*pi^m))) :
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
  let b : Bool := decide (Nat.mod n 2=1)
  let j : LocalOrder := if b then g else 1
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
  have hη : value resGen (rem etaRow 4)=redFour eta := by
    rw [value_rem,eta,redFour_value]
  cases b <;> cases c <;>
    simp [scalarCorrection,value_mulResidue resGen_eq,includeRow,hη,value_scalar]

theorem witness_tail_even (n : Fin 64) (m : ℕ) (x : LocalField)
    (hx : Witness m (selected n) x) (hs : ScalarSquare x) : Even m ∧ n=0 := by
  obtain ⟨u,hu,he,rfl⟩ := hx.factored
  obtain ⟨hm,b,c,hb⟩ := strip_to_four _ hu m hs
  rw [he,←correct_residue] at hb
  exact ⟨hm,actual_square_obstruction n b c hb⟩

end
end FctCubeSeven.C7.Dyadic

end JoinC7DyadicScalar

section JoinC7DyadicNormalize

/-! The seven data rows normalize actual elements of the completion.
All margins are tracked in the original integral power order. -/
namespace FctCubeSeven.C7.Dyadic

open Polynomial C5.Octic C5.Octic.Row KleinTensor IsDiscreteValuationRing
noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance : Fact (1 < (4:ℕ)) := ⟨by decide⟩

private theorem local_mod_nontrivial : (0:ModFour)≠1 := by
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
  | zero => simp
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
  ![⟨2,1,1,3,3,1,2,0⟩,⟨2,3,1,2,0,3,3,0⟩,⟨0,2,3,1,2,0,3,1⟩,⟨1,2,3,2,0,1,2,3⟩] i

private def testInverse (i : Fin 3) : Row :=
  ![⟨0,1,3,1,1,1,0,2⟩,⟨2,2,1,0,1,0,2,0⟩,⟨3,0,0,1,0,1,2,0⟩] i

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
    rw [hwp,pow_add (2:LocalOrder) (d+k) 2,show (2:LocalOrder)^2=4 by norm_num]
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
  have he : (globalDen i:LocalOrder)=algebraMap ℤ_[2] LocalOrder (Du:ℤ_[2])*2^2 := by
    rw [globalDen_twos,hDu,map_intCast,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,mul_comm]
  have h := same_remainders _ _ _ (global_rows i)
  obtain ⟨v,hv⟩ := h
  simp only [Smooth.product_value gen_eq,value_powerRow gen_eq,value_parameter,
    value_scaleRow,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat] at hv
  have hh : ∃ v : LocalOrder,
      value gen (globalNum i)*pi^globalRem i=
        (globalDen i:LocalOrder)*(2*eta)^globalK i*value gen (globalRow i)+2^(2+globalK i+2)*v := by
    refine ⟨v,?_⟩
    unfold pi eta
    rw [mul_pow]
    convert hv using 1
    ring
  have proof := normalize (d:=2) (local_exponents_global i) (value gen (globalNum i))
    (globalDen i) Du he _ hU hh
  simpa only [value_map,uniformRoot] using proof

def zLocal (i : Fin 3) (w : ℤ_[2]) : LocalOrder :=
  (seed i:LocalOrder)+((stride i:LocalOrder)*2^30)*algebraMap ℤ_[2] LocalOrder w

def contact (i : Fin 3) (w : ℤ_[2]) : LocalOrder :=
  record7.cub gen ![(chartX i:LocalOrder),(chartY i:LocalOrder),zLocal i w]*
    record7.cub gen ![0,0,1]

private theorem base_cubic {A : Type} [CommRing A] (t : A) :
    record7.cub t ![0,0,1]=value t record7.N.m003 := by
  simp [KleinTensor.Entry.cub,Form3.val]

private theorem seed_contact (i : Fin 3) :
    value gen (testNum i)=
      record7.cub gen ![(chartX i:LocalOrder),(chartY i:LocalOrder),(seed i:LocalOrder)]*
        record7.cub gen ![0,0,1] := by
  rw [testNum,Smooth.product_value gen_eq,value_contactRow,base_cubic]
  rfl

private theorem cub_image {A B : Type} [CommRing A] [CommRing B] (f : A→+*B)
    (t x y z : A) :
    f (record7.cub t ![x,y,z])=record7.cub (f t) ![f x,f y,f z] := by
  change f (Form3.val (value t) record7.N x y z)=
    Form3.val (value (f t)) record7.N (f x) (f y) (f z)
  simp only [Form3.val,map_add,map_mul,map_pow,value_map]

private theorem contact_precision (i : Fin 3) (w : ℤ_[2]) :
    ∃ v : LocalOrder, contact i w=value gen (testNum i)+(2:LocalOrder)^30*v := by
  let I : Ideal LocalOrder := Ideal.span {(2:LocalOrder)^30}
  let f := Ideal.Quotient.mk I
  have hz0 : f ((2:LocalOrder)^30)=0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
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
    convert hv using 1
    ring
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
end FctCubeSeven.C7.Dyadic

end JoinC7DyadicNormalize

section JoinC7DyadicEmbedding

/-! The original C7 power basis maps into the explicit degree-eight
dyadic field. The induced comparison uses every global embedding. -/
namespace FctCubeSeven.C7.Dyadic

open Polynomial NumberField C5.Octic.Row
noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

variable {K : Type} [Field K] [NumberField K]

theorem uniformRoot_eq : uniformRoot^8=value uniformRoot octic := by
  have h := congrArg (algebraMap LocalOrder LocalField) gen_eq
  rw [map_pow,value_map] at h
  exact h

theorem global_minpoly (θ : 𝓞 K) (hθ : θ^8=value θ (Smooth.original 0))
    (P : PowerBasis ℚ K) (hp : P.gen=(θ:K)) :
    Smooth.form ℚ (Smooth.original 0)=minpoly ℚ P.gen := by
  apply minpoly.eq_of_irreducible_of_monic (Smooth.irreducible_form 0)
  · have h := congrArg (algebraMap (𝓞 K) K) hθ
    rw [map_pow,value_map] at h
    rw [Smooth.form_eval,hp,sub_eq_zero]
    exact h
  · exact Smooth.form_monic _ _

private theorem local_root (θ : 𝓞 K) (hθ : θ^8=value θ (Smooth.original 0))
    (P : PowerBasis ℚ K) (hp : P.gen=(θ:K)) :
    aeval uniformRoot (minpoly ℚ P.gen)=0 := by
  rw [←global_minpoly θ hθ P hp,Smooth.form_eval,sub_eq_zero]
  exact uniformRoot_eq

def globalEmbedding (θ : 𝓞 K) (hθ : θ^8=value θ (Smooth.original 0))
    (P : PowerBasis ℚ K) (hp : P.gen=(θ:K)) : K →ₐ[ℚ] LocalField :=
  P.lift uniformRoot (local_root θ hθ P hp)

theorem globalEmbedding_gen (θ : 𝓞 K) (hθ : θ^8=value θ (Smooth.original 0))
    (P : PowerBasis ℚ K) (hp : P.gen=(θ:K)) :
    globalEmbedding θ hθ P hp (θ:K)=uniformRoot := by
  show P.lift uniformRoot _ (θ:K)=uniformRoot
  rw [←hp,PowerBasis.lift_gen]

theorem all_labels (θ : 𝓞 K) (hθ : θ^8=value θ (Smooth.original 0))
    (P : PowerBasis ℚ K) (hp : P.gen=(θ:K)) (hd : P.dim=8)
    (L : Type) [Field L] [CharZero L] [Algebra ℚ_[2] L] [IsAlgClosure ℚ_[2] L] :
    Function.Bijective (fun σ : LocalField →ₐ[ℚ_[2]] L =>
      (σ.toRingHom.comp (globalEmbedding θ hθ P hp).toRingHom).toRatAlgHom) := by
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed ℚ_[2]
  exact C5.Octic.restrict_bijective θ P hp hd (globalEmbedding θ hθ P hp).toRingHom
    dyadicBasis (basis_gen.trans (globalEmbedding_gen θ hθ P hp).symm) basis_dim

theorem label_transitive (θ : 𝓞 K) (hθ : θ^8=value θ (Smooth.original 0))
    (P : PowerBasis ℚ K) (hp : P.gen=(θ:K)) (hd : P.dim=8)
    (L : Type) [Field L] [CharZero L] [Algebra ℚ_[2] L] [IsAlgClosure ℚ_[2] L]
    (s t : K →ₐ[ℚ] L) :
    ∃ g : Gal(L/ℚ_[2]), (g.toRingHom.comp s.toRingHom).toRatAlgHom=t := by
  obtain ⟨σ,rfl⟩ := (all_labels θ hθ P hp hd L).2 s
  obtain ⟨τ,rfl⟩ := (all_labels θ hθ P hp hd L).2 t
  obtain ⟨g,rfl⟩ := C5.Octic.conjugate_emb σ τ
  exact ⟨g,rfl⟩

end
end FctCubeSeven.C7.Dyadic

end JoinC7DyadicEmbedding

section JoinC7DyadicAway

/-! The three C7 charts lie away from the flex contacts and the
scale denominator. Integer Bezout identities prove nonvanishing
on the entire three exact univariate zero loci. -/
namespace FctCubeSeven.C7.Dyadic

open FctCubeSeven.Octic FctCubeSeven.Octic.Pull Matrix Cyclic.Family KleinTensor
open scoped Classical

noncomputable section

variable {L : Type} [Field L] [CharZero L]

def hessian (x y z : L) : Pull.M L := sym ((-36*x^2)+(-36*x*z)+(12*y^2)+(-12*y*z)+(30*z^2)) ((12*x^2)+(-24*x*y)+(12*z^2)) ((30*x^2)+(-12*x*y)+(-24*x*z)+(12*y^2)+(-36*y*z)) ((24*x*y)+(-12*x*z)+(-12*y^2)+(-6*z^2)) ((-18*x^2)+(-12*x*y)+(60*x*z)+(-12*y*z)+(-12*z^2)) ((-6*x^2)+(-12*x*z)+(24*y*z)+(-18*z^2))

theorem curve_agrees (v : Pull.V L) :
    record7.form v=curve (v 0) (v 1) (v 2) := by
  norm_num [KleinTensor.Entry.form,Form4.val,record7,curve]
  ring

theorem hessian_pull {t : L} {N : Pull.M L} (hN : record7.Represents t N) (v : Pull.V L) :
    hessian (v 0) (v 1) (v 2)=Octic.Pull.mat N (D (N *ᵥ v)) 1 := by
  unfold hessian
  apply ext_m (symm _ _ _ _ _ _) (self_adjoint N _ 1 (symm _ _ _ _ _ _))
  intro q
  rw [form_mat,one_mul]
  change form (sym _ _ _ _ _ _) (incl q)=form (D (N *ᵥ v)) (N *ᵥ incl q)
  rw [D_formula,←mulVec_add,←mulVec_sub]
  simp only [hN.quartic,curve_agrees,Pi.add_apply,Pi.sub_apply,form_sym,curve]
  ring

theorem away_at {t : L} {N : Pull.M L} (hN : record7.Represents t N)
    (j : Fin 3) {z : L} (hq : curve (chartX j : L) (chartY j : L) z=0) :
    Pull.H (N *ᵥ ![(chartX j : L),(chartY j : L),z]) ≠ 0 := by
  intro hh
  have hr := congrArg (fun A : Pull.M L => six A)
    (hessian_pull hN ![(chartX j : L),(chartY j : L),z])
  simp only [six_mat,six_D,one_pow,one_mul,hh,mul_zero,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] at hr
  have he : (hessian (chartX j : L) (chartY j : L) z).det=0 := by
    unfold six at hr
    simpa using (div_eq_iff (by norm_num : (54:L)≠0)).mp hr
  fin_cases j <;> norm_num [chartX,chartY,curve,hessian,det_fin_three,sym] at hq he
  · have h0 : (742350917673331200 : L)=0 := by linear_combination ((-10105845052871520)+(-766142191414080*z)+(375851182693680*z^2)+(337851873346320*z^3)+(333832653428130*z^4)+(-83009009374200*z^5))*hq+((446846524105)+(-328191819275*z)+(118246452100*z^2))*he
    norm_num at h0
  · have h0 : (-438447304239632908903222200000 : L)=0 := by linear_combination ((-12676634565620719685220000)+(-2172982083176868745241700000*z)+(-599943513017615116415400000*z^2)+(-17024776239779624103300000*z^3)+(23656709136465554234962500*z^4)+(7493263577279005564350000*z^5))*hq+((155449145798137247545625)+(37274033004372732295625*z)+(-1067416463999858342500*z^2))*he
    norm_num at h0
  · have h0 : (-291662557605818354286212688960938278256088 : L)=0 := by linear_combination ((-492142301477461569978061435662138790488)+(297894838271565890144064522727107762912*z)+(-194043400856430145083550264751708035536*z^2)+(5267659242491976533310955482738943392*z^3)+(471893302640846550395129697019500552*z^4)+(-846557058723133121838450750462736320*z^5))*hq+((16330839588810223047807294612435993)+(-8684124126100111789871158401101190*z)+(-361776520821851761469423397633648*z^2))*he
    norm_num at h0

theorem scale_at (j : Fin 3) {z : L} (hq : curve (chartX j : L) (chartY j : L) z=0) :
    record7.scale ![(chartX j : L),(chartY j : L),z] ≠ 0 := by
  intro he
  fin_cases j <;> norm_num [chartX,chartY,curve,KleinTensor.Entry.scale,Form3.val,record7] at hq he
  · have h0 : (462046874670079064959163380895517005008094997953608747307568911675855284506215815091075835494400 : L)=0 := by linear_combination ((300811767363332724582788659437185550135478514292714028195031843538968284183734254616585830400)+(-4161229448526102690061909788881066776874119447715877390031273835622394597874990522196103987200*z)+(150405883681666362291394329718592775067739257146357014097515921769484142091867127308292915200*z^2))*hq+((4850)+(-3625*z)+(125*z^2))*he
    norm_num at h0
  · have h0 : (212462011737824422368601136052649041140971455342862350943457755231370198868525839765010653800826929152 : L)=0 := by linear_combination ((3590809716040746906238317975456918348927341874568680954644416815804684373709558678879696612871241728)+(-759598550385552457850486462760382005956766243977493390957312962339132947528093836108897073191518208*z)+(755788037376595264784015626269538753812795078929591388852754276129892636052748661354158446623981568*z^2))*hq+((2804026850)+(-2502342877*z)+(62812373*z^2))*he
    norm_num at h0
  · have h0 : (3149465513376148933116643991977475745136844871051115091230825558286521570955869067599136586674995200 : L)=0 := by linear_combination ((26548535589360284362814134649143808649658833304162152371349376859807203505860133387279481467437056)+(3822278759884664220438351297942705261455464064191037792581487888080598988167214547217529961316352*z)+(2436118081756602803379222302678858434061170038429258703056901484263463870096288186327328015777792*z^2))*hq+((-28360059)+(-16745027*z)+(-607386*z^2))*he
    norm_num at h0

end
end FctCubeSeven.C7.Dyadic

end JoinC7DyadicAway

section JoinC7DyadicSources

/-! Three invariant local degree-zero sources for the actual C7 frame.
The contact-ratio formula is kept separate from integral normalization. -/
namespace FctCubeSeven.C7.Dyadic

open Matrix Octic Octic.Pull NumberField Cyclic.Special KleinDiv.Fibre KleinTensor
open GridFrames C5.Realization
open scoped Classical
noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

variable {K k L : Type} [Field K] [NumberField K] [Field k] [CharZero k] [IsAlgClosed k]
    [Field L] [CharZero L] [Algebra ℚ_[2] L] [IsAlgClosed L]
    {θ : 𝓞 K} {ζ : k} {φ : k→ₐ[ℚ]L}

def sourceX (i : Fin 3) (w : ℤ_[2]) : Pull.V L :=
  ![(chartX i:L),(chartY i:L),(seed i:L)+((stride i:L)*2^30)*algebraMap ℚ_[2] L (w:ℚ_[2])]

def sourceBase : Pull.V L := Pull.incl record7.anchor

omit [CharZero L] [Algebra ℚ_[2] L] [IsAlgClosed L] in
private theorem sourceBase_vector : (sourceBase : Pull.V L)=![0,0,1] := by
  rw [sourceBase,Entry.anchor_eq]
  change KleinTensor.embed (⟨0,0,1⟩ : Form1 ℤ)=(![0,0,1] : Pull.V L)
  simp [KleinTensor.embed]

def chartOK (i : Fin 3) (w : ℤ_[2]) : Prop :=
  curve (chartX i:ℤ_[2]) (chartY i:ℤ_[2]) ((seed i:ℤ_[2])+((stride i:ℤ_[2])*2^30)*w)=0

theorem exists_chart (i : Fin 3) : ∃ w : ℤ_[2], chartOK i w := point_near i

omit [CharZero L] [IsAlgClosed L] in
private theorem form_source (i : Fin 3) (w : ℤ_[2]) (hw : chartOK i w) :
    curve ((sourceX (L:=L) i w) 0) ((sourceX (L:=L) i w) 1) ((sourceX (L:=L) i w) 2)=0 := by
  let f := (algebraMap ℚ_[2] L).comp (algebraMap ℤ_[2] ℚ_[2])
  unfold chartOK at hw
  have h := congrArg f hw
  change curve (chartX i:L) (chartY i:L)
    ((seed i:L)+((stride i:L)*2^30)*algebraMap ℚ_[2] L (w:ℚ_[2]))=0
  simpa only [curve,map_add,map_sub,map_mul,map_pow,map_intCast,map_ofNat,
    map_neg,map_zero,RingHom.comp_apply,PadicInt.algebraMap_apply,f] using h

private theorem fixed_sourceX (g : Gal(L/ℚ_[2])) (i : Fin 3) (w : ℤ_[2]) :
    restrictionQ g ∘ sourceX (L:=L) i w=sourceX i w := by
  have hw : restrictionQ g (algebraMap ℚ_[2] L (w:ℚ_[2]))=algebraMap ℚ_[2] L (w:ℚ_[2]) :=
    g.commutes _
  funext j
  fin_cases j <;> simp [Function.comp_apply,sourceX,hw,map_ofNat]

def divisorAt (m : C7Pair θ ζ φ) (i : Fin 3) (w : ℤ_[2]) : Divisor L :=
  relativeSource (m.N.map φ) (sourceX i w) sourceBase

theorem local_source (m : C7Pair θ ζ φ) (hz : IsPrimitiveRoot ζ 7)
    (i : Fin 3) (w : ℤ_[2]) (hi : chartOK i w) :
    let D := divisorAt m i w
    Away D ∧ weight D=0 ∧
      (∀ g : Gal(L/ℚ_[2]), push (Cyclic.Passport.move (m.N.map φ) (restrictionQ g)) D=D) ∧
      (∀ s : K→ₐ[ℚ]L, record7.cub (s (θ:K)) (sourceX i w)≠0 ∧
        record7.cub (s (θ:K)) sourceBase≠0) ∧
      ∀ s t : K→ₐ[ℚ]L, s≠t →
        dpair (φ ζ) (m.loc s) (m.loc t) D=
          (record7.cub (t (θ:K)) (sourceX i w)/record7.cub (t (θ:K)) sourceBase)/
            (record7.cub (s (θ:K)) (sourceX i w)/record7.cub (s (θ:K)) sourceBase) := by
  let N := m.N.map φ
  let X := sourceX (L:=L) i w
  let Y := sourceBase (L:=L)
  have hN : record7.Represents (φ m.t) N := m.localRep
  have hreg : record7.Registered 6 := record7_registered
  have hη := hz.map_of_injective φ.injective
  have hh : curve (X 0) (X 1) (X 2)=0 := form_source i w hi
  have hX : record7.form X=0 := (curve_agrees X).trans hh
  have hY : record7.form Y=0 := by
    rw [show Y=Pull.incl record7.anchor from rfl,record7.form_eq,hreg.agrees,hreg.on_curve,Rat.cast_zero]
  have hXH : Pull.H (N *ᵥ X)≠0 := away_at hN i (z:=X 2) hh
  have hYH : Pull.H (N *ᵥ Y)≠0 := (hN.above hreg).six
  have hXS : record7.scale X≠0 := scale_at i (z:=X 2) hh
  have hYS : record7.scale Y≠0 := by
    have e : record7.scale Y=(record7.scale record7.anchor:ℚ) := by
      simp only [Y,sourceBase,KleinTensor.Entry.scale,Form3.val,Pull.incl]
      push_cast
      rfl
    rw [e]
    exact_mod_cast record7_scale_anchor
  have hc (s : K→ₐ[ℚ]L) : record7.cub (s (θ:K)) X≠0 ∧ record7.cub (s (θ:K)) Y≠0 :=
    ⟨cub_nonzero (m.localLabels s) hX hXH hXS,cub_nonzero (m.localLabels s) hY hYH hYS⟩
  refine ⟨?_,source_weight N X Y,?_,hc,?_⟩
  · intro v hv
    simp only [divisorAt,relativeSource,List.mem_cons,List.mem_nil_iff,or_false] at hv
    rcases hv with rfl|rfl
    · exact ⟨(hN.quartic X).trans hX,hXH⟩
    · exact ⟨(hN.quartic Y).trans hY,hYH⟩
  · intro g
    have h1 : restrictionQ g ∘ X=X := fixed_sourceX g i w
    have h2 : restrictionQ g ∘ Y=Y := by
      funext j
      exact map_ratCast (restrictionQ g) _
    change push (Cyclic.Passport.move N (restrictionQ g)) (relativeSource N X Y)=relativeSource N X Y
    have hx := Cyclic.Passport.move_vec (restrictionQ g) hN.unit X
    have hy := Cyclic.Passport.move_vec (restrictionQ g) hN.unit Y
    rw [h1] at hx
    rw [h2] at hy
    simp [relativeSource,push,hx,hy]
  intro s t hst
  exact sourceContact hη (m.loc.injective.ne hst) hN (m.localLabels s)
    (m.localLabels t) hreg record7_scale_anchor X Y hX hY hXH hYH hXS hYS

def cubStart : LocalField := record7.cub uniformRoot ![0,0,1]

def cubEnd (i : Fin 3) (w : ℤ_[2]) : LocalField :=
  record7.cub uniformRoot ![(chartX i:LocalField),(chartY i:LocalField),
    (seed i:LocalField)+((stride i:LocalField)*2^30)*algebraMap ℚ_[2] LocalField (w:ℚ_[2])]

def quotientContact (i : Fin 3) (w : ℤ_[2]) : LocalField :=
  cubEnd i w/cubStart

private theorem map_cubic {A B : Type} [CommRing A] [CommRing B] (f : A→+*B)
    (t x y z : A) :
    f (record7.cub t ![x,y,z])=record7.cub (f t) ![f x,f y,f z] := by
  change f (Form3.val (C5.Octic.Row.value t) record7.N x y z)=
    Form3.val (C5.Octic.Row.value (f t)) record7.N (f x) (f y) (f z)
  simp only [Form3.val,map_add,map_mul,map_pow,C5.Octic.Row.value_map]

theorem contact_product (i : Fin 3) (w : ℤ_[2]) :
    algebraMap LocalOrder LocalField (contact i w)=cubEnd i w*cubStart := by
  have hZ : algebraMap LocalOrder LocalField (algebraMap ℤ_[2] LocalOrder w)=
      algebraMap ℚ_[2] LocalField (w:ℚ_[2]) := by
    rw [←IsScalarTower.algebraMap_apply ℤ_[2] LocalOrder LocalField,
      IsScalarTower.algebraMap_apply ℤ_[2] ℚ_[2] LocalField,PadicInt.algebraMap_apply]
  rw [contact,map_mul,map_cubic,map_cubic]
  simp only [cubEnd,cubStart,zLocal,map_mul,map_pow,map_add,map_ofNat,map_zero,map_one,
    map_intCast,uniformRoot,hZ]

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
    σ (quotientContact i w)=record7.cub (σ uniformRoot) (sourceX i w)/
      record7.cub (σ uniformRoot) sourceBase := by
  have hw : σ.toRingHom (algebraMap ℚ_[2] LocalField (w:ℚ_[2]))=
      algebraMap ℚ_[2] L (w:ℚ_[2]) := σ.commutes _
  rw [sourceBase_vector (L:=L)]
  change σ.toRingHom (cubEnd i w/cubStart)=_
  rw [map_div₀,cubEnd,cubStart,map_cubic,map_cubic]
  simp only [sourceX,map_mul,map_pow,map_add,map_ofNat,map_zero,map_one,map_intCast,hw]
  <;> rfl

end
end FctCubeSeven.C7.Dyadic

end JoinC7DyadicSources

section JoinC7DyadicMarkers

/-! Identify all four inherited global square-class markers in the
concrete completion. In particular the change of generator is accounted
for homogeneously instead of evaluating the rows on the wrong root. -/
namespace FctCubeSeven.C7.Dyadic

open C5.Octic C5.Octic.Row NumberField
noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

private theorem datum_agrees (i : Fin 4) :
    (markDatum i).num=(Smooth.markers 0 (Smooth.markIndex 0 i)).num ∧
      (markDatum i).den=(Smooth.markers 0 (Smooth.markIndex 0 i)).den := by
  fin_cases i <;> exact ⟨rfl,rfl⟩

theorem value_global_mark {K : Type} [Field K] [NumberField K]
    (θ : 𝓞 K) (hθ : θ^8=value θ (Smooth.original 0))
    (P : PowerBasis ℚ K) (hp : P.gen=(θ:K)) (i : Fin 4) :
    globalEmbedding θ hθ P hp (Smooth.unitVal 0 θ hθ i)=
      value uniformRoot (globalNum i)/(globalDen i:LocalField) := by
  let j := globalEmbedding θ hθ P hp
  have hjv (t : K) (u : Row) : j (value t u)=value (j t) u := value_map j.toRingHom t u
  have hj : j (θ:K)=uniformRoot := globalEmbedding_gen θ hθ P hp
  have hα : j (Smooth.generator 0 θ hθ:K)=
      value uniformRoot (Smooth.genData 0).num/((Smooth.genData 0).den:LocalField) := by
    change j (value (θ:K) (Smooth.genData 0).num/((Smooth.genData 0).den:K))=_
    rw [map_div₀,hjv,hj,map_intCast]
  have hfalse : ¬ ((0:Fin 4)=3 ∧ i=0) := fun h => (by decide : (0:Fin 4)≠3) h.1
  unfold Smooth.unitVal
  rw [if_neg hfalse]
  change j (value (Smooth.generator 0 θ hθ:K) (Smooth.markers 0 (Smooth.markIndex 0 i)).num/
    ((Smooth.markers 0 (Smooth.markIndex 0 i)).den:K))=_
  rw [←(datum_agrees i).1,←(datum_agrees i).2]
  have hd : ((Smooth.genData 0).den:LocalField)≠0 := by
    exact_mod_cast (by decide +kernel : (Smooth.genData 0).den≠0)
  rw [map_div₀,hjv,map_intCast,hα,globalNum,value_homogeneous uniformRoot_eq _ _ hd,
    globalDen,Int.cast_mul,Int.cast_pow]
  symm
  rw [mul_comm (_^7),mul_div_mul_right _ _ (pow_ne_zero _ hd)]

end
end FctCubeSeven.C7.Dyadic

end JoinC7DyadicMarkers

section JoinC7DyadicSeparate

/-! The explicit local characters exclude all seven imported bits,
including both scalar corrections, once genuine cyclic root ratios exist. -/
namespace FctCubeSeven.C7.Dyadic

open C5.Octic C5.Octic.Row NumberField GridFrames
noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

def pick {A : Type} [One A] (b : Bool) (x : A) : A := if b then x else 1

def pointProd {A : Type} [Monoid A] (f : Fin 3→A) (b c d : Bool) : A :=
  pick b (f 0)*pick c (f 1)*pick d (f 2)

def unitProd {K : Type} [Field K] [NumberField K] (θ : 𝓞 K)
    (hθ : θ^8=value θ (Smooth.original 0)) (e : Fin 4→Bool) : K :=
  ∏ i, pick (e i) (Smooth.unitVal 0 θ hθ i)

private def numBit (b : Bool) : ℕ := if b then 1 else 0

private def tailMask (a b c d e f : Bool) : Fin 64 :=
  ⟨numBit a+2*(numBit b+2*(numBit c+2*(numBit d+2*(numBit e+2*numBit f)))),
    by have h : ∀ b, numBit b≤1 := by decide
       have ha:=h a; have hb:=h b; have hc:=h c; have hd:=h d; have he:=h e; have hf:=h f
       omega⟩

private theorem tailBits (a b c d e f : Bool) :
    (tailMask a b c d e f).val.testBit 0=a ∧
    (tailMask a b c d e f).val.testBit 1=b ∧
    (tailMask a b c d e f).val.testBit 2=c ∧
    (tailMask a b c d e f).val.testBit 3=d ∧
    (tailMask a b c d e f).val.testBit 4=e ∧
    (tailMask a b c d e f).val.testBit 5=f := by
  revert a b c d e f
  decide +kernel

private theorem global_tail_row :
    globalRow 1=globalTail 0 ∧ globalRow 2=globalTail 1 ∧ globalRow 3=globalTail 2 := by
  exact ⟨rfl,rfl,rfl⟩

private def tailOrd (b c d : Bool) : ℕ :=
  (if b then testOrd 0 else 0)+((if c then testOrd 1 else 0)+(if d then testOrd 2 else 0))

private theorem even_tail (b c d : Bool) : Even (tailOrd b c d) := by
  revert b c d
  decide +kernel

theorem unit_and_contact_bits {K : Type} [Field K] [NumberField K]
    (θ : 𝓞 K) (hθ : θ^8=value θ (Smooth.original 0))
    (P : PowerBasis ℚ K) (hp : P.gen=(θ:K)) (e : Fin 4→Bool)
    (w : Fin 3→ℤ_[2]) (b c d : Bool)
    (h : ScalarSquare (globalEmbedding θ hθ P hp (unitProd θ hθ e)*
      pointProd (fun i => algebraMap LocalOrder LocalField (contact i (w i))) b c d)) :
    b=false ∧ c=false ∧ d=false ∧ ∀ i,e i=false := by
  let j := globalEmbedding θ hθ P hp
  let A (i : Fin 4) := j (Smooth.unitVal 0 θ hθ i)
  let T (i : Fin 3) := algebraMap LocalOrder LocalField (contact i (w i))
  let tX := ((pick (e 1) (A 1)*pick (e 2) (A 2))*(pick (e 3) (A 3)*pick b (T 0)))*
    (pick c (T 1)*pick d (T 2))
  let n := tailMask (e 1) (e 2) (e 3) b c d
  have hv (i : Fin 4) : Witness (globalOrd i) (globalRow i) (A i) := by
    dsimp only [A,j]
    rw [value_global_mark]
    exact global_num_witness i
  have ht (i : Fin 3) : Witness (testOrd i) (testRows i) (T i) := test_contact_witness i (w i)
  have hr := (((hv 1).choose (e 1)).mul ((hv 2).choose (e 2))).mul
    (((hv 3).choose (e 3)).mul ((ht 0).choose b))
  have hrt := hr.mul (((ht 1).choose c).mul ((ht 2).choose d))
  obtain ⟨a0,a1,a2,a3,a4,a5⟩ := tailBits (e 1) (e 2) (e 3) b c d
  have hre : Witness (tailOrd b c d) (selected n) tX := by
    have hO (y : Bool) : (if y then (0:ℕ) else 0)=0 := by cases y <;> rfl
    rw [selected,a0,a1,a2,a3,a4,a5]
    rw [global_tail_row.1,global_tail_row.2.1,global_tail_row.2.2] at hrt
    have h1 : globalOrd 1=0 := rfl
    have h2 : globalOrd 2=0 := rfl
    have h3 : globalOrd 3=0 := rfl
    simpa only [h1,h2,h3,hO,zero_add,tailOrd,tX,pick] using hrt
  have heq : j (unitProd θ hθ e)*pointProd T b c d=pick (e 0) (A 0)*tX := by
    rw [unitProd,Fin.prod_univ_four]
    simp only [pointProd,tX,A,map_mul,apply_ite j,map_one,pick]
    ring
  change ScalarSquare (j (unitProd θ hθ e)*pointProd T b c d) at h
  rw [heq] at h
  have hwhole := ((hv 0).choose (e 0)).mul hre
  obtain ⟨v,hv,_,hval⟩ := hwhole.factored
  change pick (e 0) (A 0)*tX=algebraMap LocalOrder LocalField
    (v*pi^((if e 0 then globalOrd 0 else 0)+tailOrd b c d)) at hval
  have hp0 : Even ((if e 0 then globalOrd 0 else 0)+tailOrd b c d) :=
    (strip_to_four _ hv _ (hval ▸ h)).1
  have he0 : e 0=false := by
    have hzero : globalOrd 0=1 := rfl
    by_cases he : e 0=true
    · rw [if_pos he,hzero] at hp0
      obtain ⟨r,hr⟩ := hp0
      obtain ⟨s,hs⟩ := even_tail b c d
      omega
    · cases h0:e 0 with
      | false => rfl
      | true => exact (he h0).elim
  rw [he0] at h
  simp only [pick,Bool.false_eq_true,ite_false,one_mul] at h
  have hn := (witness_tail_even n _ _ hre h).2
  have h0 : n.val.testBit 0=false := by rw [hn];decide
  have h1 : n.val.testBit 1=false := by rw [hn];decide
  have h2 : n.val.testBit 2=false := by rw [hn];decide
  have h3 : n.val.testBit 3=false := by rw [hn];decide
  have h4 : n.val.testBit 4=false := by rw [hn];decide
  have h5 : n.val.testBit 5=false := by rw [hn];decide
  exact ⟨a3.symm.trans h3,a4.symm.trans h4,a5.symm.trans h5,fun i=>by
    fin_cases i
    · exact he0
    · exact a0.symm.trans h0
    · exact a1.symm.trans h1
    · exact a2.symm.trans h2⟩

private theorem prod_scaled {F : Type} [Field F] (U V : Fin 3→F) (t : F)
    (hu : ∀ i, U i=V i*t^2) (b c d : Bool) :
    pointProd U b c d=pointProd V b c d*(pointProd (fun _=>t) b c d)^2 := by
  have he (i : Fin 3) (a : Bool) : pick a (U i)=pick a (V i)*(pick a t)^2 := by
    cases a
    · simp [pick]
    · exact hu i
  simp only [pointProd,he,mul_pow]
  ac_rfl

private theorem cancel_scaled {F : Type} [Field F] [CharZero F] [Algebra ℚ_[2] F]
    (q : ℚ) (r : ℚ_[2]) (x u z p v : F) (hz : z≠0) (hj : x=(q:F)*u*z^2)
    (hs : IsSquare (x*p*algebraMap ℚ_[2] F r)) :
    IsSquare (u*(p*v^2)*algebraMap ℚ_[2] F (r*(q:ℚ_[2]))) := by
  have e : x*p*algebraMap ℚ_[2] F r =
      (u*p*algebraMap ℚ_[2] F (r*(q:ℚ_[2])))*z^2 := by
    rw [hj,map_mul,map_ratCast]
    ring
  rw [e] at hs
  have hs' : IsSquare (u*p*algebraMap ℚ_[2] F (r*(q:ℚ_[2]))) :=
    IsSquare.of_mul_right (pow_ne_zero _ hz) hs (IsSquare.sq _)
  rw [show u*(p*v^2)*algebraMap ℚ_[2] F (r*(q:ℚ_[2]))=
    (u*p*algebraMap ℚ_[2] F (r*(q:ℚ_[2])))*v^2 by ring]
  exact hs'.mul (IsSquare.sq v)

theorem remove_global_square {K : Type} [Field K] [NumberField K]
    (θ : 𝓞 K) (hθ : θ^8=value θ (Smooth.original 0))
    (P : PowerBasis ℚ K) (hp : P.gen=(θ:K)) (e : Fin 4→Bool)
    (q : ℚ) (hq : q≠0) (x z : K) (hx : x≠0)
    (hxval : x=(q:K)*unitProd θ hθ e*z^2)
    (w : Fin 3→ℤ_[2]) (b c d : Bool)
    (h : ScalarSquare (globalEmbedding θ hθ P hp x*pointProd (fun i => quotientContact i (w i)) b c d)) :
    b=false ∧ c=false ∧ d=false ∧ ∀ i,e i=false := by
  let j := globalEmbedding θ hθ P hp
  let p := pointProd (fun i=>quotientContact i (w i)) b c d
  let p' := pointProd (fun i=>algebraMap LocalOrder LocalField (contact i (w i))) b c d
  let v := pointProd (fun _=>cubStart) b c d
  have hV : p'=p*v^2 :=
    prod_scaled (fun i => algebraMap LocalOrder LocalField (contact i (w i)))
      (fun i=>quotientContact i (w i)) cubStart
      (fun i=>(ratio_of_exact_cubic i (w i)).symm) b c d
  have hz : z≠0 := by
    rintro rfl
    apply hx
    rw [hxval]
    simp
  have hjz : j z≠0 := (map_ne_zero j).mpr hz
  obtain ⟨r,hr,hs⟩ := h
  have hq2 : (q:ℚ_[2])≠0 := by exact_mod_cast hq
  refine unit_and_contact_bits θ hθ P hp e w b c d ⟨r*(q:ℚ_[2]),mul_ne_zero hr hq2,?_⟩
  have hj : j x=(q:LocalField)*j (unitProd θ hθ e)*(j z)^2 := by
    rw [hxval,map_mul,map_mul,map_ratCast,map_pow]
  change IsSquare (j (unitProd θ hθ e)*p'*algebraMap ℚ_[2] LocalField (r*(q:ℚ_[2])))
  rw [hV]
  exact cancel_scaled q r (j x) (j (unitProd θ hθ e)) (j z) p v hjz hj hs

end
end FctCubeSeven.C7.Dyadic

end JoinC7DyadicSeparate

section JoinC7DyadicRankCore

/-! Refine the C7 fixed-period mod-two index by the three actual local
sources. The global kernel vanishes by reflection along the single
dyadic embedding orbit, not by an extra rank assumption. -/
namespace FctCubeSeven.C7.Dyadic

open C5.Octic.Row NumberField GridFrames KleinTensor
open Octic Octic.Flex Cyclic Cyclic.Special KleinDiv.Fibre C5.Realization
open scoped Classical
noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

variable {K k L : Type} [Field K] [NumberField K] [Field k] [CharZero k]
    [IsAlgClosure ℚ k] [IsAlgClosed k] [NormedField L] [CharZero L]
    [NormedAlgebra ℚ_[2] L] [IsAlgClosure ℚ_[2] L] [IsAlgClosed L]
    {θ : 𝓞 K} {ζ : k} {φ : k→ₐ[ℚ]L}

private theorem choose_ratio (b : Bool) (x y : L) :
    pick b x/pick b y=pick b (x/y) := by cases b <;> simp [pick]

theorem roots_to_scalar (m : C7Pair θ ζ φ) (hz : IsPrimitiveRoot ζ 7)
    (hθ : θ^8=value θ (Smooth.original 0)) (P : PowerBasis ℚ K) (hp : P.gen=(θ:K)) (hd : P.dim=8)
    (w : Fin 3→ℤ_[2]) (hw : ∀ i, chartOK i (w i)) (x : K) (hx : x≠0)
    (b c d : Bool)
    (h : Roots restrictionQ (fun g=>(m.u g).label) (fun i l =>
      φ (m.lab.symm l x/m.lab.symm i x)*
      (if b then dpair (φ ζ) i l (divisorAt m 0 (w 0)) else 1)*
      (if c then dpair (φ ζ) i l (divisorAt m 1 (w 1)) else 1)*
      (if d then dpair (φ ζ) i l (divisorAt m 2 (w 2)) else 1))) :
    C5.Octic.ScalarSquare (globalEmbedding θ hθ P hp x*
      pointProd (fun i=>quotientContact i (w i)) b c d) := by
  let j := globalEmbedding θ hθ P hp
  let s (σ : LocalField →ₐ[ℚ_[2]] L) : K→ₐ[ℚ]L := (σ.toRingHom.comp j.toRingHom).toRatAlgHom
  let l (σ : LocalField →ₐ[ℚ_[2]] L) := m.loc (s σ)
  let Q (i : Fin 3) := quotientContact i (w i)
  let z := j x*pointProd Q b c d
  have hp0 (i : Fin 3) : Q i≠0 := quotient_ne_zero i _
  have hbit (e : Bool) (i : Fin 3) : pick e (Q i)≠0 := by
    cases e <;> simp [pick,hp0]
  have hz0 : z≠0 := mul_ne_zero ((map_ne_zero j).mpr hx)
    (mul_ne_zero (mul_ne_zero (hbit b 0) (hbit c 1)) (hbit d 2))
  have hs : Function.Injective s := (all_labels θ hθ P hp hd L).1
  have hθs (σ : LocalField →ₐ[ℚ_[2]] L) : s σ (θ:K)=σ uniformRoot := by
    change σ (j (θ:K))=_
    rw [show j (θ:K)=uniformRoot from globalEmbedding_gen θ hθ P hp]
  have hmove (g : Gal(L/ℚ_[2])) (σ : LocalField →ₐ[ℚ_[2]] L) :
      (m.u g).label (l σ)=l (g.toAlgHom.comp σ) := by
    dsimp only [l]
    exact m.local_action hz g (s σ)
  have hpair (σ τ : LocalField →ₐ[ℚ_[2]] L) (hστ : σ≠τ) (i : Fin 3) :
      dpair (φ ζ) (l σ) (l τ) (divisorAt m i (w i))=τ (Q i)/σ (Q i) := by
    obtain ⟨_,_,_,_,he⟩ := local_source m hz i (w i) (hw i)
    have e := he (s σ) (s τ) (hs.ne hστ)
    simpa only [l,Q,hθs,image_quotient] using e
  obtain ⟨u,hu₀,hu₁,hu₂,hu₃⟩ := h
  let U (σ τ : LocalField →ₐ[ℚ_[2]] L) := u (l σ) (l τ)
  have hU₀ (σ : LocalField→ₐ[ℚ_[2]]L) : U σ σ=1 := hu₀ (l σ)
  have hU₁ (σ τ ρ : LocalField→ₐ[ℚ_[2]]L) : U σ τ*U τ ρ=U σ ρ := hu₁ (l σ) (l τ) (l ρ)
  have hU₂ (σ τ : LocalField→ₐ[ℚ_[2]]L) : (U σ τ)^2=τ z/σ z := by
    by_cases hστ : σ=τ
    · subst τ
      rw [hU₀,one_pow,div_self ((map_ne_zero σ).mpr hz0)]
    have h := hu₂ (l σ) (l τ) ((m.loc.injective.comp hs).ne hστ)
    dsimp only at h
    have entry (ρ : LocalField→ₐ[ℚ_[2]]L) : φ (m.lab.symm (l ρ) x)=ρ (j x) :=
      matching_entry m.labelAgreement (s ρ) x
    rw [hpair σ τ hστ 0,hpair σ τ hστ 1,hpair σ τ hστ 2,
      map_div₀,entry τ,entry σ] at h
    have bitMap (ρ : LocalField→ₐ[ℚ_[2]]L) (i : Fin 3) (t : Bool) :
        ρ (pick t (Q i))=pick t (ρ (Q i)) := by cases t <;> simp [pick]
    rw [show U σ τ=u (l σ) (l τ) from rfl,h]
    simp only [z,pointProd,map_mul,bitMap,mul_div_mul_comm,choose_ratio,mul_assoc]
    <;> rfl
  have hU₃ (g : Gal(L/ℚ_[2])) (σ τ : LocalField→ₐ[ℚ_[2]]L) :
      g (U σ τ)=U (g.toAlgHom.comp σ) (g.toAlgHom.comp τ) := by
    change restrictionQ g (u (l σ) (l τ))=_
    exact (hu₃ g (l σ) (l τ)).trans (congrArg₂ u (hmove g σ) (hmove g τ))
  have hUn (σ τ : LocalField→ₐ[ℚ_[2]]L) : U σ τ≠0 := by
    intro he
    have hh := hU₁ σ τ σ
    rw [he,zero_mul,hU₀] at hh
    exact zero_ne_one hh
  let σ₀ : LocalField→ₐ[ℚ_[2]]L := IsAlgClosed.lift
  let a (σ : LocalField→ₐ[ℚ_[2]]L) := U σ₀ σ
  have ha (σ τ : LocalField→ₐ[ℚ_[2]]L) : U σ τ=a τ/a σ := by
    apply (eq_div_iff (hUn σ₀ σ)).mpr
    rw [mul_comm]
    exact hU₁ σ₀ σ τ
  apply (C5.Octic.base_ratio_descent ℚ_[2] L z hz0).mpr
  refine ⟨a,?_,?_⟩
  · intro σ τ
    rw [←ha τ σ,hU₂]
  · intro g σ τ
    rw [←ha τ σ,hU₃,ha]

variable [IsUltrametricDist L]

theorem rank_four_of_covered (m : C7Pair θ ζ φ) (hz : IsPrimitiveRoot ζ 7)
    (hθ : θ^8=value θ (Smooth.original 0)) (P : PowerBasis ℚ K) (hp : P.gen=(θ:K)) (hd : P.dim=8)
    (hcov : Smooth.Covered (Smooth.cfg 0) 5 (Smooth.cfg 0).bound) :
    Finite ((fixedPeriods m.s) ⧸ (nsmulAddMonoidHom (α:=fixedPeriods m.s) 2).range) ∧
      Nat.card (ModN (fixedPeriods m.s) 2)≤4 := by
  let G := fixedPeriods m.s
  let H := localGroup m.u
  have hG := m.globalRep.above record7_registered
  have hH := m.localRep.above record7_registered
  have hζ := hz.map_of_injective φ.injective
  have hOrb (i l : Idx) : ∃ g : Gal(L/ℚ_[2]), (m.u g).label i=l := by
    obtain ⟨s,rfl⟩ := m.loc.surjective i
    obtain ⟨t,rfl⟩ := m.loc.surjective l
    obtain ⟨g,hg⟩ := label_transitive θ hθ P hp hd L s t
    exact ⟨g,(m.local_action hz g s).trans (congrArg m.loc hg)⟩
  obtain ⟨F⟩ := m.restrict hz
  obtain ⟨finH,capH⟩ := KleinTangent.Deep.local_index hζ m.localRep.unit
    record7.anchor hH m.u hOrb H (fun _=>Iff.rfl)
  letI : Finite (ModN H 2) := finH
  choose w hw using exists_chart
  let D (i : Fin 3) := divisorAt m i (w i)
  obtain ⟨hu,wu,iu,_,_⟩ := local_source m hz 0 (w 0) (hw 0)
  obtain ⟨hv,wv,iv,_,_⟩ := local_source m hz 1 (w 1) (hw 1)
  obtain ⟨ht,wt,it,_,_⟩ := local_source m hz 2 (w 2) (hw 2)
  let f : G→+ModN H 2 := (ModN.mkQ 2).comp (F.transport hz)
  let loc (i : Fin 3) := located (φ ζ) restrictionQ (fun g=>(m.u g).label) (D i)
  have huL : periods (φ ζ) (D 0)∈H :=
    ⟨effective.periods hu.valid wu _,Preserved.location m.u hζ hH hu.valid iu⟩
  have hvL : periods (φ ζ) (D 1)∈H :=
    ⟨effective.periods hv.valid wv _,Preserved.location m.u hζ hH hv.valid iv⟩
  have htL : periods (φ ζ) (D 2)∈H :=
    ⟨effective.periods ht.valid wt _,Preserved.location m.u hζ hH ht.valid it⟩
  apply eight_cosets f (loc 0) (loc 1) (loc 2) capH two_zero
  intro X b c d h
  obtain ⟨R,hR,hRf,he⟩ := three_locations F hz huL hvL htL X b c d h
  obtain ⟨W,x,hW,hx,hn,hvs,hLift⟩ := global_supported hz m.globalRep.unit record7.anchor hG
    m.s X.property.1 X.property.2 m.lab (m.global_action hz) (P.finrank.trans hd)
    (Smooth.outside 0 θ hθ P hp hd)
  obtain ⟨q,hq,e,_,v,hxval⟩ := Smooth.global_of_class 0 θ hθ P hp hd
    (Smooth.smooth_class 0 θ hθ P hp hd hcov) x hx hn hvs
  have hsq := roots_to_scalar m hz hθ P hp hd w hw x hx b c d
    (Restriction.four_roots m.u F hz hH hW X.property.2 hLift hu wu iu hv wv iv ht wt it
      b c d hR hRf he)
  obtain ⟨hb,hc,hdel,hebit⟩ := remove_global_square θ hθ P hp e q hq x v hx
    (by simpa only [unitProd,pick] using hxval) w b c d hsq
  refine ⟨hb,hc,hdel,?_⟩
  have hxq : IsSquare (x*(q:K)) := by
    refine ⟨(q:K)*v,?_⟩
    simp only [hebit,Bool.false_eq_true,ite_false,Finset.prod_const_one,mul_one] at hxval
    rw [hxval]
    ring
  rw [hb,hc,hdel] at he
  simp only [Bool.false_eq_true,ite_false,add_zero] at he
  obtain ⟨Z,hZ,hZsum,hZfixed⟩ := recover_half m.s F hz hG hH
    (fun g => ⟨(m.u g).label_inj,(m.u g).label_surj⟩) hOrb (m.global_action hz)
    hW X.property.2 hLift hR hRf he hx q hq hxq
  exact ⟨⟨Z,hZ,hZfixed⟩,Subtype.ext hZsum⟩

end
end FctCubeSeven.C7.Dyadic

end JoinC7DyadicRankCore

section JoinC7DyadicRank

/-! Supply the archived, kernel-computed prime-ideal covering to the
dyadic bound. The statement has no rank or covering assumption. -/
namespace FctCubeSeven.C7.Dyadic

open C5.Octic.Row NumberField GridFrames KleinTensor
open Octic Octic.Flex Cyclic Cyclic.Special KleinDiv.Fibre C5.Realization
open scoped Classical
noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

variable {K k L : Type} [Field K] [NumberField K] [Field k] [CharZero k]
    [IsAlgClosure ℚ k] [IsAlgClosed k] [NormedField L] [CharZero L]
    [NormedAlgebra ℚ_[2] L] [IsAlgClosure ℚ_[2] L] [IsAlgClosed L]
    {θ : 𝓞 K} {ζ : k} {φ : k→ₐ[ℚ]L}

variable [IsUltrametricDist L]

theorem rank_four (m : C7Pair θ ζ φ) (hz : IsPrimitiveRoot ζ 7)
    (hθ : θ^8=value θ (Smooth.original 0)) (P : PowerBasis ℚ K) (hp : P.gen=(θ:K)) (hd : P.dim=8) :
    Finite ((fixedPeriods m.s) ⧸ (nsmulAddMonoidHom (α:=fixedPeriods m.s) 2).range) ∧
      Nat.card (ModN (fixedPeriods m.s) 2)≤4 := by
  exact rank_four_of_covered m hz hθ P hp hd Smooth.field7_covered

end
end FctCubeSeven.C7.Dyadic

end JoinC7DyadicRank

section JoinC7MarkedLift

/-! Supply the actual number field, common frame and primitive relation
of the first lane. The caller handles the odd-place comparison. -/
namespace FctCubeSeven.GridFrames
open Matrix NumberField Octic Octic.Flex Cyclic Cyclic.Special KleinTensor
open Smooth.OddFrame
open scoped Classical
noncomputable section

theorem c7_with_relation (w : Pull.V ℤ) (hprim : PrimitiveRep (w 0) (w 1) (w 2))
    (hq : Quartic 6 (w 0) (w 1) (w 2)=0) {R : Prop}
    (body : ∀ {k : Type} [Field k] [CharZero k] [IsAlgClosure ℚ k],
      ∀ {ζ t : k} {N : Pull.M k}, IsPrimitiveRoot ζ 7 → record7.Represents t N →
      ∀ {a h b : ℤ}, (¬3∣a ∨ ¬3∣h ∨ ¬3∣b) → (¬7∣a ∨ ¬7∣h ∨ ¬7∣b) →
      GlobalRelation ζ N 0 (castVec ℚ w) (castVec ℚ (Marks.point 0 0))
        (castVec ℚ (Marks.point 0 1)) (castVec ℚ (Marks.point 0 2)) a h b → R) : R := by
  apply Smooth.with_field 0
  intro K _ _ θ hθ P hp hd
  apply C5.Realization.with_dyadic
  intro k L _ _ _ _ _ _ _ _ ζ hz φ
  letI : IsAlgClosed k := IsAlgClosure.isAlgClosed ℚ
  letI : IsAlgClosed L := IsAlgClosure.isAlgClosed ℚ_[2]
  obtain ⟨m⟩ := c7_pair θ hθ P hp hd hz φ
  obtain ⟨hFin,hRank⟩ := C7.Dyadic.rank_four m hz hθ P hp hd
  obtain ⟨a,h,b,h3,h7,hR⟩ := relation_at_marks 0 hz m.globalRep m.s m.lab
    (m.global_action hz) θ hθ P hp hFin hRank w hprim hq
  exact body hz m.globalRep h3 h7 hR

end
end FctCubeSeven.GridFrames

end JoinC7MarkedLift

section JoinC7OddFinite

/-! Ordered C7 charts, anchor and tangent options, and inverse
determinants in the quadratic residue algebra. All triples use
the same ordering as the main-lane projection indices. -/
namespace FctCubeSeven.C7.Odd

open Matrix Octic GridFrames Smooth.Grid251 Smooth.OddFrame

abbrev frame7 : Pull.M ℤ := GridSeeds.frame7_251

def markZ (s : Fin 3) : Pull.V ℤ := Marks.point 0 s

def mark (s : Fin 3) : Pull.V ℚ := castVec ℚ (markZ s)

theorem mark_cast (s : Fin 3) : castVec ℚ (markZ s) = mark s := rfl

theorem mark_fi (s : Fin 3) : Pull.fi 6 (mark s) = 0 := Marks.mark_quartic 0 s

def rawMark251 : Fin 3 → Triple R := ![baseO,baseA,baseB]

def normMark251 : Fin 3 → Triple R := ![(1,37279,16411),(1,34270,29132),(1,5877,33446)]

def anchorDigits251 : Fin 3 → Triple S :=
  ![(⟨66,76⟩,⟨66,175⟩,⟨242,153⟩),
    (⟨250,226⟩,⟨250,25⟩,⟨93,126⟩),
    (⟨120,124⟩,⟨120,127⟩,⟨176,70⟩)]

def tangentDigits251 : Fin 3 → Triple S :=
  ![(⟨183,224⟩,⟨183,27⟩,⟨156,200⟩),
    (⟨127,132⟩,⟨127,119⟩,⟨26,126⟩),
    (⟨185,48⟩,⟨185,203⟩,⟨71,113⟩)]

def trial251 (s : Fin 3) : Triple R :=
  let (x,y,z) := normMark251 s
  (x,y+251*(y^3+3*z^2),z-251*(1+3*y^2*z))

def dyInverse251 : Fin 3 → R := ![⟨39027,0⟩,⟨19974,0⟩,⟨49478,0⟩]

theorem dy_check (s : Fin 3) :
    unitInv (1+3*(normMark251 s).2.1^2*(normMark251 s).2.2) = some (dyInverse251 s) := by
  fin_cases s <;> decide +kernel

theorem frame_mul_mark (s : Fin 3) :
    coordsTriple (castVec R (frame7 *ᵥ markZ s)) = rawMark251 s := by
  fin_cases s <;> decide +kernel

theorem normalize_marks (s : Fin 3) : normalize (rawMark251 s) = some (normMark251 s) := by
  fin_cases s <;> decide +kernel

def firstOrd : Fin 3 → ℕ := ![252,36,252]

def lastOrd : Fin 3 → ℕ := ![42,126,126]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
theorem anchor_certificate251 (s : Fin 3) :
    vectorAnchor (firstOrd s) (lastOrd s) (normMark251 s) = some (anchorDigits251 s) := by
  fin_cases s <;> decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
theorem tangent_certificate251 (s : Fin 3) :
    vectorTangent (trial251 s) (normMark251 s) = some (tangentDigits251 s) := by
  fin_cases s <;> decide +kernel

def leadingMatrix251 (s : Fin 3) : Matrix (Fin 3) (Fin 3) S :=
  fun i j => ![tripleAt (anchorDigits251 1) i - tripleAt (anchorDigits251 0) i,
    tripleAt (anchorDigits251 2) i - tripleAt (anchorDigits251 0) i,
    tripleAt (tangentDigits251 s) i] j

def determinant251 : Fin 3 → S := ![⟨50,198⟩,⟨17,238⟩,⟨96,89⟩]

def determinantInv251 : Fin 3 → S := ![⟨107,8⟩,⟨108,245⟩,⟨176,46⟩]

theorem finite_matrix_det (s : Fin 3) : (leadingMatrix251 s).det = determinant251 s := by
  rw [Matrix.det_fin_three]
  fin_cases s <;> decide +kernel

theorem finite_matrix_unit (s : Fin 3) : IsUnit (leadingMatrix251 s).det := by
  rw [finite_matrix_det]
  refine IsUnit.of_mul_eq_one (determinantInv251 s) ?_
  fin_cases s <;> decide +kernel

end FctCubeSeven.C7.Odd

end JoinC7OddFinite

section JoinC7OddJets

/-! The first lane uses two genuine point differences. Centering at B
alters the second coefficient, not the first. -/
open scoped Classical
noncomputable section

namespace FctCubeSeven.C7.Odd
open Matrix Octic Cyclic Cyclic.Family Smooth.OddFrame

abbrev lane : Fin 4 := 0

private def pivot (s : Fin 3) : Fin 3 := ![1,2,1] s

private def markRatio (s : Fin 3) : ℤ × ℕ :=
  ![(-1,8),(2827145944,4902227890625),(-443688652450511,410338673)] s

private theorem mark_pivot (s : Fin 3) : mark s (pivot s) = 1 := by
  fin_cases s <;> decide +kernel

private theorem mark_table (s : Fin 3) :
    ((6 : Fin 10),mark s 0,mark s 1,mark s 2,markRatio s) ∈ PointTable := by
  fin_cases s <;> decide +kernel

variable {K : Type} [Field K] [CharZero K]

theorem known_of_field_scale (s : Fin 3) (q : Pull.V ℚ) {u v : K} (hu : u ≠ 0) (hv : v ≠ 0)
    (he : ∀ i : Fin 3, u * (q i : K) = v * (mark s i : K)) :
    KnownPoint 6 (q 0) (q 1) (q 2) := by
  have hs : u * (q (pivot s) : K) = v := by
    simpa only [mark_pivot,Rat.cast_one,mul_one] using he (pivot s)
  have hq : q (pivot s) ≠ 0 := by
    intro hz
    rw [hz,Rat.cast_zero,mul_zero] at hs
    exact hv hs.symm
  have hloc (i : Fin 3) : (q i : K) = (q (pivot s) : K) * (mark s i : K) := by
    apply mul_left_cancel₀ hu
    rw [←mul_assoc,hs]
    exact he i
  have hrat (i : Fin 3) : q i = q (pivot s) * mark s i := by
    exact_mod_cast hloc i
  exact ⟨mark s 0,mark s 1,mark s 2,markRatio s,mark_table s,
    q (pivot s),hq,hrat 0,hrat 1,hrat 2⟩

variable {V : ValuationSubring K} {ζ : K} {N : Pull.M K} {D : Pull.M ℤ}
variable (M : ActualFrame V ζ N 6 D)

abbrev SharedRelation (q : Pull.V ℚ) (a h k : ℤ) : Prop :=
  GridFrames.GlobalRelation ζ N lane q (mark 0) (mark 1) (mark 2) a h k

def firstCoeff (s : Fin 3) (a h : ℤ) : ℤ := if s = 1 then h-a else h

def secondCoeff (s : Fin 3) (a k : ℤ) : ℤ := if s = 2 then k-a else k

def coeffs (s : Fin 3) (a h k : ℤ) : Fin 3 → ℤ := ![firstCoeff s a h,secondCoeff s a k,-a]

private theorem at_projection {q : Pull.V ℚ} {a h k : ℤ}
    (hR : SharedRelation (ζ:=ζ) (N:=N) q a h k) (i : Fin 3) :
    a • (M.proj q i-M.proj (mark 0) i) =
      h • (M.proj (mark 1) i-M.proj (mark 0) i) + k • (M.proj (mark 2) i-M.proj (mark 0) i) := by
  unfold SharedRelation GridFrames.GlobalRelation GridFrames.AtPoint at hR
  rw [if_pos (show lane = 0 from rfl)] at hR
  let d := direction i
  let J := M.J d.1 d.2
  have h := congrFun (congrFun hR J.1) J.2
  simpa only [ActualFrame.proj,d,J,Pi.add_apply,Pi.sub_apply,Pi.smul_apply] using h

private theorem shift {A : Type} [AddCommGroup A] (a : ℤ) (X Y Z : A) :
    a • (X-Z)=a • (X-Y)-a • (Z-Y) := by
  rw [←smul_sub]
  congr 1
  abel

theorem recentered {q : Pull.V ℚ} {a h k : ℤ}
    (hR : SharedRelation (ζ:=ζ) (N:=N) q a h k) (s : Fin 3) (i : Fin 3) :
    a • (M.proj q i-M.proj (mark s) i) = firstCoeff s a h •
      (M.proj (mark 1) i-M.proj (mark 0) i) +
      secondCoeff s a k • (M.proj (mark 2) i-M.proj (mark 0) i) := by
  have h₀ := at_projection M hR i
  fin_cases s
  · exact h₀
  · change a • (M.proj q i-M.proj (mark 1) i) = (h-a) •
      (M.proj (mark 1) i-M.proj (mark 0) i) + k • (M.proj (mark 2) i-M.proj (mark 0) i)
    rw [shift a (M.proj q i) (M.proj (mark 0) i),h₀,sub_smul]
    abel
  · change a • (M.proj q i-M.proj (mark 2) i) = h •
      (M.proj (mark 1) i-M.proj (mark 0) i) + (k-a) • (M.proj (mark 2) i-M.proj (mark 0) i)
    rw [shift a (M.proj q i) (M.proj (mark 0) i),h₀,sub_smul]
    abel

def columns (s : Fin 3) (q : Pull.V ℚ) (i j : Fin 3) : (Cyclic.E K).Point :=
  (252:ℕ) • (![M.proj (mark 1) i-M.proj (mark 0) i,
    M.proj (mark 2) i-M.proj (mark 0) i,
    M.proj q i-M.proj (mark s) i] : Fin 3 → (Cyclic.E K).Point) j

theorem projected_relation {q : Pull.V ℚ} {a h k : ℤ}
    (hR : SharedRelation (ζ:=ζ) (N:=N) q a h k) (s : Fin 3) (i : Fin 3) :
    ∑ j, coeffs s a h k j • columns M s q i j = 0 := by
  let f : (Cyclic.E K).Point →+ (Cyclic.E K).Point := nsmulAddMonoidHom (252:ℕ)
  have hh : firstCoeff s a h • (M.proj (mark 1) i-M.proj (mark 0) i) +
      secondCoeff s a k • (M.proj (mark 2) i-M.proj (mark 0) i) +
      (-a) • (M.proj q i-M.proj (mark s) i) = 0 := by
    rw [←recentered M hR s i,neg_smul,add_neg_cancel]
  have he := congrArg f hh
  rw [Fin.sum_univ_three]
  change firstCoeff s a h • f (M.proj (mark 1) i-M.proj (mark 0) i) +
    secondCoeff s a k • f (M.proj (mark 2) i-M.proj (mark 0) i) +
    (-a) • f (M.proj q i-M.proj (mark s) i) = 0
  simpa only [map_add,map_zsmul,map_zero] using he

theorem known_of_chart_eq {q : Pull.V ℚ} (s : Fin 3)
    (hq : M.raw q 0 ≠ 0) (hm : M.raw (mark s) 0 ≠ 0) (he : M.chart q = M.chart (mark s)) :
    KnownPoint 6 (q 0) (q 1) (q 2) := by
  apply known_of_field_scale s q (inv_ne_zero hq) (inv_ne_zero hm)
  intro i
  have h := congrFun (M.chart_eq_projective he) i
  simpa only [Pi.smul_apply,smul_eq_mul,Pull.incl] using h

def scale (d : K) : Fin 3 → K := ![251,251,d]

end FctCubeSeven.C7.Odd

end
end JoinC7OddJets

section JoinC7OddRadius

/-! The C7 protected rays control the actual 251-adic chart radius.
The bound uses divisibility of an integer cross numerator, not a
discreteness assumption on the norm of the ambient field. -/
open scoped Classical
noncomputable section

namespace FctCubeSeven.C7.Odd

open Matrix Octic Grid Grid.Sieve GridFrames Smooth.OddFrame Smooth.NormResidue

local instance : Fact (Nat.Prime 251) := ⟨Marks.prime251⟩

abbrev mainRow (s : Fin 3) : ℕ := Marks.label (main lane) s

theorem mark_row (s : Fin 3) :
    RowAt (ZMod 251) frame7 (main lane).g (mainRow s) (markZ s) :=
  Marks.mark_main lane s

theorem anchor_to_row {r : ℕ} (hr : Grid.Sieve.anchor lane r) : ∃ s : Fin 3, r = mainRow s := by
  rcases hr with ho | ha | ⟨_,hb⟩
  · exact ⟨0,ho⟩
  · exact ⟨1,ha⟩
  · exact ⟨2,hb⟩

private theorem seed_coords (w : Pull.V ℤ) :
    coordinates (ZMod 251) frame7 (w 0) (w 1) (w 2) =
      castVec (ZMod 251) (frame7 *ᵥ w) := by
  let f := Int.castRingHom (ZMod 251)
  have hw : f ∘ w = vint (ZMod 251) (w 0) (w 1) (w 2) := by
    funext j
    fin_cases j <;> rfl
  funext j
  have he := (RingHom.map_mulVec f frame7 w j).symm
  rw [hw] at he
  exact he

private theorem seed_ray {s : Fin 3} {w : Pull.V ℤ}
    (hw : RowAt (ZMod 251) frame7 (main lane).g (mainRow s) w) :
    ∃ d : ZMod 251, d ≠ 0 ∧ ∀ j : Fin 3,
      ((frame7 *ᵥ w) j : ZMod 251) = d * rowPoint (ZMod 251) (main lane).g (mainRow s) j := by
  obtain ⟨d, hd, hv⟩ := hw
  rw [seed_coords] at hv
  exact ⟨d, hd, fun j => congrFun hv j⟩

private theorem row_first (s : Fin 3) : rowPoint (ZMod 251) (main lane).g (mainRow s) 0 = 1 := by
  fin_cases s <;> decide +kernel

variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K] {ζ : K} {N : Pull.M K}

theorem actual_row_disk (M : ActualFrame (integers K) ζ N 6 frame7)
    {s : Fin 3} (w : Pull.V ℤ) (hr : ‖(251 : K)‖ < 1)
    (hw : RowAt (ZMod 251) frame7 (main lane).g (mainRow s) w) :
    M.raw (castVec ℚ w) 0 ≠ 0 ∧
      ∀ j : Fin 3, ‖M.chart (castVec ℚ w) j - M.chart (mark s) j‖ ≤ ‖(251 : K)‖ := by
  obtain ⟨a, ha, hRow⟩ := seed_ray hw
  obtain ⟨b, hb, hMark⟩ := seed_ray (mark_row s)
  have hw0 := hRow 0
  have hm0 := hMark 0
  rw [row_first, mul_one] at hw0 hm0
  have hW : ((frame7 *ᵥ w) 0 : ZMod 251) ≠ 0 := by rw [hw0]; exact ha
  have hM : ((frame7 *ᵥ markZ s) 0 : ZMod 251) ≠ 0 := by rw [hm0]; exact hb
  have h1 := M.first_unit hr w hW
  refine ⟨norm_pos_iff.mp (by rw [h1]; exact zero_lt_one), ?_⟩
  intro j
  apply M.chart_close_of_cross hr w (markZ s) hW hM j
  rw [hRow j, hMark j, hw0, hm0]
  ring

end FctCubeSeven.C7.Odd

end
end JoinC7OddRadius

section JoinC7OddAnchors

/-! First two actual group columns for all three protected disks
of C7. Here the second difference uses the third mark, not a
multiple of the first baseline point. -/
open scoped Classical
noncomputable section

namespace FctCubeSeven.C7.Odd

open Matrix Octic Smooth.Grid251 Smooth.OddFrame Smooth.NormResidue

variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K]
    {ζ : K} {N : Pull.M K}
variable (M : ActualFrame (integers K) ζ N 6 frame7)

theorem mark_chart_match (hr : ‖(251:K)‖ < 1) (s : Fin 3) :
    M.raw (mark s) 0 ≠ 0 ∧
      MatchTriple q251 M.coefficients (coordsTriple (M.chart (mark s))) (normMark251 s) := by
  have hN : normalize (coordsTriple (castVec R (frame7 *ᵥ markZ s))) = some (normMark251 s) := by
    rw [frame_mul_mark]
    exact normalize_marks s
  exact M.chart_match hr (markZ s) hN

theorem actual_mark_digit (hr : 0 < ‖(251:K)‖) (hs : ‖(251:K)‖ ≤ 1/4)
    (h₂ : ‖(2:K)‖ = 1) (s : Fin 3) (j : Fin 3) :
    M.AnchorFit ((252:ℕ) • M.proj (mark s) j) (tripleAt (anchorDigits251 s) j) := by
  have hsmall : ‖(251:K)‖ < 1 := by linarith
  obtain ⟨h0,hM⟩ := mark_chart_match M hsmall s
  exact M.anchor_vector_sound hr hs h₂ (mark_fi s) h0 hM (anchor_certificate251 s) j

private theorem actual_difference (hr : 0 < ‖(251:K)‖) (hs : ‖(251:K)‖ ≤ 1/4)
    (h₂ : ‖(2:K)‖ = 1) (r j : Fin 3) :
    M.AnchorFit ((252:ℕ) • (M.proj (mark r) j - M.proj (mark 0) j))
      (tripleAt (anchorDigits251 r) j - tripleAt (anchorDigits251 0) j) := by
  rw [smul_sub]
  exact M.anchor_fit_sub hr hs (actual_mark_digit M hr hs h₂ r j)
    (actual_mark_digit M hr hs h₂ 0 j)

theorem actual_anchor_U (hr : 0 < ‖(251:K)‖) (hs : ‖(251:K)‖ ≤ 1/4)
    (h₂ : ‖(2:K)‖ = 1) (s j : Fin 3) :
    M.AnchorFit ((252:ℕ) • (M.proj (mark 1) j - M.proj (mark 0) j)) (leadingMatrix251 s j 0) :=
  actual_difference M hr hs h₂ 1 j

theorem actual_anchor_V (hr : 0 < ‖(251:K)‖) (hs : ‖(251:K)‖ ≤ 1/4)
    (h₂ : ‖(2:K)‖ = 1) (s j : Fin 3) :
    M.AnchorFit ((252:ℕ) • (M.proj (mark 2) j - M.proj (mark 0) j)) (leadingMatrix251 s j 1) :=
  actual_difference M hr hs h₂ 2 j

end FctCubeSeven.C7.Odd

end
end JoinC7OddAnchors

section JoinC7OddDiskFit

/-! Apply the shared true tangent comparison to the three C7 disks.
Disk proximity of the unknown point and the original common global
period relation are explicit inputs, not finite-table conclusions. -/
open scoped Classical
noncomputable section

namespace FctCubeSeven.C7.Odd
open Matrix Octic Smooth.Grid251 Smooth.OddFrame Smooth.NormResidue C5.Formal

variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K]
    {ζ : K} {N : Pull.M K}
variable (M : ActualFrame (integers K) ζ N 6 frame7)

private theorem last_digit (s : Fin 3) (i : Fin 3) :
    leadingMatrix251 s i 2 = tripleAt (tangentDigits251 s) i := by
  fin_cases i <;> rfl

def FitsFinite (s : Fin 3) (q : Pull.V ℚ) (d : K) : Prop :=
  d ≠ 0 ∧ ‖d‖ ≤ ‖(251:K)‖ ∧ ∀ i j,
    Near ‖scale d j‖ (columns M s q i j) ∧
    ‖t (columns M s q i j) / scale d j - (M.digitVal (leadingMatrix251 s i j) : K)‖ < 1

theorem fit_of_actual_disk (hr : 0 < ‖(251:K)‖) (hr' : ‖(251:K)‖ ≤ 1/4)
    (h₂ : ‖(2:K)‖ = 1) (s : Fin 3) {q : Pull.V ℚ}
    (hq : Pull.fi 6 q = 0) (hq0 : M.raw q 0 ≠ 0)
    (hne : M.chart q ≠ M.chart (mark s))
    (hy : ‖M.chart q 1-M.chart (mark s) 1‖ ≤ ‖(251:K)‖)
    (hz : ‖M.chart q 2-M.chart (mark s) 2‖ ≤ ‖(251:K)‖) :
    ∃ d : K, FitsFinite M s q d := by
  have hr₁ : ‖(251:K)‖ < 1 := by linarith
  letI : IsLocalHom (q251 (K:=K)) := q251_local hr₁
  obtain ⟨hm0,hm⟩ := mark_chart_match M hr₁ s
  have hdy : ‖Smooth.KleinJet.dy (M.chart (mark s) 1) (M.chart (mark s) 2)‖ = 1 :=
    M.dy_unit_of_inverse hm (dy_check s)
  have htrial : vectorTangent (trialSource (normMark251 s)) (normMark251 s) = some (tangentDigits251 s) :=
    tangent_certificate251 s
  obtain ⟨d,hd,hd',hTan⟩ := M.tangent_vector_of_disk hr hr' h₂ hq (mark_fi s)
    hq0 hm0 hne hy hz hm (Or.inl hdy) htrial
  refine ⟨d,hd,hd',?_⟩
  intro i j
  fin_cases j
  · exact actual_anchor_U M hr hr' h₂ s i
  · exact actual_anchor_V M hr hr' h₂ s i
  · change Near ‖d‖ (columns M s q i 2) ∧
      ‖t (columns M s q i 2) / d - (M.digitVal (leadingMatrix251 s i 2) : K)‖ < 1
    rw [last_digit]
    exact hTan i

theorem known_on_actual_disk (hr : 0 < ‖(251:K)‖) (hr' : ‖(251:K)‖ ≤ 1/4)
    (h₂ : ‖(2:K)‖ = 1) (s : Fin 3) {q : Pull.V ℚ} {a h k : ℤ}
    (hq : Pull.fi 6 q = 0) (hq0 : M.raw q 0 ≠ 0)
    (hy : ‖M.chart q 1-M.chart (mark s) 1‖ ≤ ‖(251:K)‖)
    (hz : ‖M.chart q 2-M.chart (mark s) 2‖ ≤ ‖(251:K)‖)
    (ha : a ≠ 0) (hR : SharedRelation (ζ:=ζ) (N:=N) q a h k) :
    KnownPoint 6 (q 0) (q 1) (q 2) := by
  classical
  have hr₁ : ‖(251:K)‖ < 1 := by linarith
  have hm0 := (mark_chart_match M hr₁ s).1
  by_cases he : M.chart q = M.chart (mark s)
  · exact known_of_chart_eq M s hq0 hm0 he
  exfalso
  obtain ⟨d,hd,hd',hFit⟩ := fit_of_actual_disk M hr hr' h₂ s hq hq0 he hy hz
  have hne : ∀ j, scale d j ≠ 0 := by
    intro j
    fin_cases j
    · exact norm_pos_iff.mp hr
    · exact norm_pos_iff.mp hr
    · exact hd
  have hdepth : ∀ j, ‖scale d j‖ ≤ ‖(251:K)‖ := by
    intro j
    fin_cases j
    · exact le_rfl
    · exact le_rfl
    · exact hd'
  have hc : ∃ j : Fin 3, (coeffs s a h k j : K) ≠ 0 := by
    refine ⟨2,?_⟩
    change ((-a:ℤ):K) ≠ 0
    exact_mod_cast (neg_ne_zero.mpr ha)
  let A := M.digits (leadingMatrix251 s)
  have hA : Smooth.Leading.ResidueIndependent A :=
    Smooth.Anchor.independent_of_unit_det A (M.digit_entry_norm _) (M.digit_det_norm hr₁ _ (finite_matrix_unit s))
  exact Smooth.Leading.excludes_relation 251 hr hr' (columns M s q) (scale d) A hne hdepth
    (fun i j => (hFit i j).1) (fun i j => (hFit i j).2) hA _ hc (projected_relation M hR s)

end FctCubeSeven.C7.Odd

end
end JoinC7OddDiskFit

section JoinC7OddEndpoint

/-! From a single primitive global C7 relation to its three actual
protected disks. This lemma does not construct the rank bound that
supplies the relation. -/
open scoped Classical
noncomputable section

namespace FctCubeSeven.C7.Odd

open Matrix Octic Grid Grid.Sieve GridFrames Smooth.OddFrame Smooth.NormResidue

local instance : Fact (Nat.Prime 251) := ⟨Marks.prime251⟩

private theorem toRat_cast (w : Pull.V ℤ) : toRat w = castVec ℚ w := by
  funext j
  fin_cases j <;> rfl

private theorem shared_to_sieve {K : Type} [Field K] [CharZero K] {ζ : K} {N : Pull.M K}
    {w : Pull.V ℤ} {a h k : ℤ} (hR : SharedRelation (ζ:=ζ) (N:=N) (castVec ℚ w) a h k) :
    GlobalRelation ζ N lane (toRat w) (toRat (Marks.point lane 0))
      (toRat (Marks.point lane 1)) (toRat (Marks.point lane 2)) a h k := by
  rw [toRat_cast,toRat_cast,toRat_cast,toRat_cast]
  exact hR

variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K] [IsAlgClosed K]
    {ζ t₀ : K} {N : Pull.M K}

theorem known_of_global (hζ : IsPrimitiveRoot ζ 7) (hN : KleinTensor.record7.Represents t₀ N)
    (hsmall : ‖(251 : K)‖ ≤ 1 / 4) (w : Pull.V ℤ)
    (hprim : PrimitiveRep (w 0) (w 1) (w 2)) (hq : Quartic 6 (w 0) (w 1) (w 2) = 0)
    {a h k : ℤ} (h3 : ¬3 ∣ a ∨ ¬3 ∣ h ∨ ¬3 ∣ k) (h7 : ¬7 ∣ a ∨ ¬7 ∣ h ∨ ¬7 ∣ k)
    (hR : SharedRelation (ζ:=ζ) (N:=N) (castVec ℚ w) a h k) :
    KnownPoint 6 (w 0) (w 1) (w 2) := by
  have hr : 0 < ‖(251 : K)‖ := norm_pos_iff.mpr (by norm_num)
  have hr₁ : ‖(251 : K)‖ < 1 := by linarith
  let V := integers K
  let F := IsLocalRing.ResidueField V
  letI : CharP F 251 := residue_char K Marks.prime251 (by simpa only [Nat.cast_ofNat] using hr₁)
  let ρ : V →+* F := IsLocalRing.residue V
  have h2F : (2 : F) ≠ 0 := fun he =>
    (by decide : ¬ (251 : ℕ) ∣ 2) ((CharP.cast_eq_zero_iff F 251 2).mp he)
  have h₂ : ‖(2 : K)‖ = 1 := by
    have he : ρ (2 : V) ≠ 0 := by simpa only [map_ofNat] using h2F
    have hh := (norm_one_iff K (2 : V)).mpr he
    change ‖V.subtype (2 : V)‖ = 1 at hh
    rwa [map_ofNat] at hh
  have seed : Good.Seeds.Matches KleinTensor.record7 251 23673 28632 29272 54923 frame7 :=
    GridSeeds.matches7_251
  obtain ⟨M⟩ := Smooth.OddFrame.realize ρ hζ KleinTensor.record7_ok KleinTensor.record7_registered hN seed
  obtain ⟨ha, r, hr', hrow⟩ := two_lane_filter hζ lane hN w hprim hq h3 h7 (shared_to_sieve hR)
  obtain ⟨s, hs⟩ := anchor_to_row hr'
  have hrow' : RowAt (ZMod 251) frame7 (main lane).g (mainRow s) w := by
    rw [← hs]
    exact hrow
  obtain ⟨hw0, hd⟩ := actual_row_disk M (s:=s) w hr₁ hrow'
  have hq' : Pull.fi 6 (castVec ℚ w) = 0 := by
    simpa only [Pull.fi, castVec] using hq
  exact known_on_actual_disk M hr hsmall h₂ s hq' hw0 (hd 1) (hd 2) ha hR

end FctCubeSeven.C7.Odd

end
end JoinC7OddEndpoint

section JoinC7OddEmbedding

/-! Preserve the exact rank relation into the normed 251-adic image.
The integer coefficients and the rational marks are unchanged. -/
open scoped Classical
noncomputable section

namespace FctCubeSeven.C7.Odd

open Matrix Octic Cyclic Cyclic.Family Cyclic.Special GridFrames Smooth.OddEmbedding Smooth.OddFrame

section Algebraic

variable {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]
    {ζ t₀ : K} {N : Pull.M K}

private theorem marked_clean (hN : KleinTensor.record7.Represents t₀ N)
    {q : Pull.V ℚ} (hq : Pull.fi 6 q = 0) : Clean (N *ᵥ Pull.incl q) := by
  have he := (hN.compatible KleinTensor.record7_registered) q
  rw [hq, Rat.cast_zero, one_mul] at he
  exact he.symm

theorem map_shared_relation (φ : K →ₐ[ℚ] L) (hζ : IsPrimitiveRoot ζ 7)
    (hN : KleinTensor.record7.Represents t₀ N) {q : Pull.V ℚ} (hq : Pull.fi 6 q = 0)
    {a h k : ℤ} (hR : SharedRelation (ζ:=ζ) (N:=N) q a h k) :
    SharedRelation (ζ:=φ ζ) (N:=N.map φ) q a h k := by
  have hq₀ := marked_clean hN hq
  have ho := marked_clean hN (mark_fi 0)
  have hA := marked_clean hN (mark_fi 1)
  have hB := marked_clean hN (mark_fi 2)
  unfold SharedRelation GlobalRelation at hR ⊢
  rw [ite_eq_left (show lane = 0 from rfl)] at hR ⊢
  funext i j
  have he := congrArg (pointMap φ) (congrFun (congrFun hR i) j)
  simpa only [AtPoint, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    map_add, map_sub, map_zsmul, projection_of_embedding φ hζ hq₀,
    projection_of_embedding φ hζ ho, projection_of_embedding φ hζ hA,
    projection_of_embedding φ hζ hB] using he

end Algebraic

theorem known_from_algebraic_relation {K : Type} [Field K] [CharZero K] [IsAlgClosure ℚ K]
    {ζ t₀ : K} {N : Pull.M K} (hζ : IsPrimitiveRoot ζ 7) (hN : KleinTensor.record7.Represents t₀ N)
    (w : Pull.V ℤ) (hprim : PrimitiveRep (w 0) (w 1) (w 2))
    (hq : Quartic 6 (w 0) (w 1) (w 2) = 0)
    {a h k : ℤ} (h3 : ¬3 ∣ a ∨ ¬3 ∣ h ∨ ¬3 ∣ k) (h7 : ¬7 ∣ a ∨ ¬7 ∣ h ∨ ¬7 ∣ k)
    (hR : SharedRelation (ζ:=ζ) (N:=N) (castVec ℚ w) a h k) :
    KnownPoint 6 (w 0) (w 1) (w 2) := by
  apply with_odd_image (k:=K)
  intro L _ _ _ _ φ hSurj hrad
  have hζ' := hζ.map_of_injective φ.injective
  have hN' := represents_of_surjective φ.toRingHom hSurj hN
  have hq' : Pull.fi 6 (castVec ℚ w) = 0 := by
    simpa only [Pull.fi, castVec] using hq
  have hR' := map_shared_relation φ hζ hN hq' hR
  exact known_of_global hζ' hN' (by rw [hrad]; norm_num) w hprim hq h3 h7 hR'

end FctCubeSeven.C7.Odd

end
end JoinC7OddEmbedding

section JoinC7Terminal

/-! The first marked lane returns the rational representative itself,
not just a finite candidate row. The final statement unfolds OnCurve. -/
namespace FctCubeSeven.GridFrames
open Octic Smooth.OddFrame
open scoped Classical
noncomputable section

theorem c7_known (w : Pull.V ℤ) (hprim : PrimitiveRep (w 0) (w 1) (w 2))
    (hq : Quartic 6 (w 0) (w 1) (w 2)=0) :
    KnownPoint 6 (w 0) (w 1) (w 2) := by
  apply c7_with_relation w hprim hq
  intro k _ _ _ ζ t N hz hN a h b h3 h7 hR
  exact C7.Odd.known_from_algebraic_relation hz hN w hprim hq h3 h7 hR

theorem c7_onCurve : ∀ (a b c : ℤ), PrimitiveRep a b c → Quartic 6 a b c = 0 →
    IsListed (TwistJ 6 a b c) := by
  intro a b c hp hq
  exact listed_of_known (c7_known (![a,b,c] : Fin 3 → ℤ) hp hq)

end
end FctCubeSeven.GridFrames

end JoinC7Terminal
