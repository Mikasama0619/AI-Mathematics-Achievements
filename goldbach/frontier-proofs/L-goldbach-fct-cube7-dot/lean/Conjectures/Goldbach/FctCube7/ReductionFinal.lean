import Conjectures.Goldbach.FctCube7.ReductionSieve
import Conjectures.Goldbach.FctCube7.ReductionSquares
import Conjectures.Goldbach.FctCube7.OcticPolar
import Mathlib.Data.Int.GCD
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Conjectures.Goldbach.FctCube7.ReductionMirrors
import Mathlib.Tactic.Choose
import Conjectures.Goldbach.FctCube7.ReductionGeometry
import Conjectures.Goldbach.FctCube7.OcticPull
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Find
import Conjectures.Goldbach.FctCube7.PrimitiveRep
import Conjectures.Goldbach.FctCube7.ReductionHeight
import Conjectures.Goldbach.FctCube7.ReductionA
import Conjectures.Goldbach.FctCube7.ReductionB
import Conjectures.Goldbach.FctCube7.ReductionC
import Conjectures.Goldbach.FctCube7.C5Two
import Conjectures.Goldbach.FctCube7.C4Analytic
import Conjectures.Goldbach.FctCube7.C6Analytic

/-!
Prime power charts of the exact orbit sieve.
-/

namespace FctCubeSeven.HK.Local

def localMask8 : ℕ :=
  3273390608658287512203834664486550146927761634335442809000460108578169646540358015059509391385573084942030109238963885906495019775819556609192735464723

private def ps8 : List (Param 8) :=
  [(0,1,0,1),(0,1,1,0),(0,1,1,4),(0,1,2,1),(0,1,4,1),
   (0,1,5,2),(0,1,6,1),(0,3,1,0),(0,3,1,4),(0,3,5,2),
   (0,5,1,0),(0,5,1,4),(0,5,5,2),(0,7,1,0),(0,7,1,4),
   (0,7,5,2),(1,0,3,0),(1,2,3,0),(1,4,3,0),(1,6,3,0)]

set_option maxHeartbeats 8700000 in
theorem local8 {a b c : ℤ} (s : Candidate a b c) (hc : c ≠ 0) :
    localMask8 / 2 ^ (((s.f:ZMod 8).val*8+(s.g:ZMod 8).val)*8+(s.h:ZMod 8).val) % 2 = 1 := by
  apply eq_of_beq
  apply sieve s hc (4:ZMod 8) localMask8 ps8 (by decide)
  · apply restrict (4:ZMod 8)
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end FctCubeSeven.HK.Local

/-!
Prime power charts of the exact orbit sieve.
-/

namespace FctCubeSeven.HK.Local

def localMask9 : ℕ :=
  405963699713714927365310520689370527582312299329634735239463084540798729235032155917731880524230598955295856234688340412486678511584784610998902012403979440913342780137316208245818028205275085760370563231972128288070291

private def ps9 : List (Param 9) :=
  [(0,1,0,1),(0,1,1,0),(0,1,1,3),(0,1,3,1),(0,1,6,1),
   (0,2,2,4),(0,4,0,4),(0,4,3,4),(0,4,6,4),(0,5,2,4),
   (0,7,0,2),(0,7,3,2),(0,7,6,2),(0,8,1,0),(0,8,1,3),
   (0,8,2,4),(1,0,0,5),(1,3,0,5),(1,6,0,5)]

set_option maxHeartbeats 8700000 in
theorem local9 {a b c : ℤ} (s : Candidate a b c) (hc : c ≠ 0) :
    localMask9 / 2 ^ (((s.f:ZMod 9).val*9+(s.g:ZMod 9).val)*9+(s.h:ZMod 9).val) % 2 = 1 := by
  apply eq_of_beq
  apply sieve s hc (3:ZMod 9) localMask9 ps9 (by decide)
  · apply restrict (3:ZMod 9)
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end FctCubeSeven.HK.Local

/-!
Eliminate the boundary of the real Klein quartic inequality.
Equality puts its coordinates in a pair of homogeneous conics,
on which the sextic and fourteenth covariants are forced.
The resulting integer residues do not occur modulo eight.
-/

namespace FctCubeSeven.HK
open Octic Octic.Pull

private theorem conics (x y z : ℝ) (hb : (x^2+y^2+z^2)^2 ≤ 12) (hf : klein x y z = 4) :
    x^2-x*y-x*z-y^2+2*y*z = 0 ∧ -x*y+2*x*z+y^2-y*z-z^2 = 0 := by
  let A := x^2-x*y-x*z-y^2+2*y*z
  let B := -x*y+2*x*z+y^2-y*z-z^2
  have hi : 2*((x^2+y^2+z^2)^2-3*klein x y z) = A^2+B^2+(A+B)^2 := by
    unfold A B klein
    ring
  change A = 0 ∧ B = 0
  have hs : A^2+B^2+(A+B)^2 ≤ 0 := by linarith only [hb,hf,hi]
  constructor
  · nlinarith only [hs,sq_nonneg B,sq_nonneg (A+B)]
  · nlinarith only [hs,sq_nonneg A,sq_nonneg (A+B)]

private theorem end_nonzero (x y z : ℝ) (hb : (x^2+y^2+z^2)^2 ≤ 12) (hf : klein x y z = 4) :
    z ≠ 0 := by
  obtain ⟨ha,hc⟩ := conics x y z hb hf
  rintro rfl
  have h : y*(y-x)=0 := by linear_combination hc
  rcases mul_eq_zero.mp h with hy|hy
  · norm_num [klein,hy] at hf
  · rw [sub_eq_zero.mp hy] at ha hf
    have hx : x^2=0 := by linear_combination -ha
    norm_num [klein,eq_zero_of_pow_eq_zero hx] at hf

private theorem neg_term (x y z : ℝ) (hb : (x^2+y^2+z^2)^2 ≤ 12) (hf : klein x y z = -4) :
    x^3*y < 0 := by
  have he : klein x y (-z) = 4+2*(x^3*y) := by
    unfold klein at hf ⊢
    linear_combination -hf
  have h := bound_F x y (-z)
  rw [neg_sq] at h
  by_contra! hn
  have h0 : x^3*y = 0 := by linarith only [hb,he,h,hn,le_abs_self (klein x y (-z))]
  have hy := end_nonzero (-z) x y (by simpa only [neg_sq,add_assoc,add_left_comm,add_comm] using hb) (by
    have ha : klein (-z) x y = klein x y (-z) := by unfold klein;ring
    rw [ha,he,h0]
    norm_num)
  have hx := end_nonzero y (-z) x (by simpa only [neg_sq,add_assoc,add_left_comm,add_comm] using hb) (by
    have ha : klein y (-z) x = klein x y (-z) := by unfold klein;ring
    rw [ha,he,h0]
    norm_num)
  exact mul_ne_zero (pow_ne_zero 3 hx) hy h0

private theorem not_neg_four (x y z : ℝ) (hb : (x^2+y^2+z^2)^2 ≤ 12) :
    klein x y z ≠ -4 := by
  intro hf
  have h₁ := neg_term x y z hb hf
  have h₂ := neg_term y z x (by simpa only [add_assoc,add_left_comm,add_comm] using hb) (by unfold klein at hf ⊢; linarith only [hf])
  have h₃ := neg_term z x y (by simpa only [add_assoc,add_left_comm,add_comm] using hb) (by unfold klein at hf ⊢; linarith only [hf])
  have hp := mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg h₁ h₂) h₃
  rw [show x^3*y*(y^3*z)*(z^3*x)=(x*y*z)^4 by ring] at hp
  exact (show 0 ≤ (x*y*z)^4 by positivity).not_gt hp

set_option maxHeartbeats 1600000 in
private theorem covariant_end (x y z : ℝ)
    (ha : x^2-x*y-x*z-y^2+2*y*z = 0) (hb : -x*y+2*x*z+y^2-y*z-z^2 = 0) :
    27 * phi6 x y z ^ 2 = 4 * klein x y z ^ 3 ∧
      3 * phi14 x y z = 8 * klein x y z ^ 2 * phi6 x y z := by
  constructor
  · unfold phi6 klein
    linear_combination (4*x^9*y - 8*x^9*z + 23*x^8*z^2 + 16*x^7*y^2*z - 27*x^7*z^3 - 42*x^6*y^3*z -
      82*x^6*y^2*z^2 - 113*x^6*y*z^3 + 912*x^6*z^4 + 204*x^5*y^2*z^3 + 230*x^5*y*z^4 -
      1417*x^5*z^5 - 1113*x^4*y^2*z^4 + 1796*x^4*y*z^5 - 85*x^4*z^6 + 255*x^3*y^5*z^2 +
      402*x^3*y^4*z^3 + 480*x^3*y^3*z^4 - 1135*x^3*y^2*z^5 - 25*x^3*y*z^6 - 13603*x^3*z^7 -
      27*x^2*y^8 - 54*x^2*y^7*z - 108*x^2*y^6*z^2 - 216*x^2*y^5*z^3 - 432*x^2*y^4*z^4 -
      864*x^2*y^3*z^5 - 2089*x^2*y^2*z^6 + 6601*x^2*y*z^7 + 14105*x^2*z^8 - 38*x*y^4*z^5 -
      60*x*y^3*z^6 + 3608*x*y^2*z^7 - 7349*x*y*z^8 + 5003*x*z^9 + 4*y^7*z^3 + 8*y^6*z^4 +
      16*y^5*z^5 + 32*y^4*z^6 + 64*y^3*z^7 + 3933*y^2*z^8 - 4519*y*z^9 - 4290*z^10) * ha +
      (4*x^10 + 32*x^8*y*z + 25*x^8*z^2 - 26*x^7*y^2*z - 180*x^7*y*z^2 - 457*x^7*z^3 +
      2*x^6*y^2*z^2 + 461*x^6*y*z^3 + 936*x^6*z^4 + 204*x^5*y^2*z^3 - 1804*x^5*y*z^4 -
      198*x^5*z^5 + 255*x^4*y^4*z^2 + 912*x^4*y^3*z^3 + 1587*x^4*y^2*z^4 + 4635*x^4*y*z^5 +
      6660*x^4*z^6 - 27*x^3*y^7 - 108*x^3*y^6*z - 324*x^3*y^5*z^2 - 864*x^3*y^4*z^3 -
      2160*x^3*y^3*z^4 - 6415*x^3*y^2*z^5 - 9644*x^3*y*z^6 - 10524*x^3*z^7 - 38*x^2*y^3*z^5 -
      497*x^2*y^2*z^6 + 17190*x^2*y*z^7 - 713*x^2*z^8 + 4*x*y^6*z^3 + 16*x*y^5*z^4 +
      48*x*y^4*z^5 + 128*x*y^3*z^6 + 4000*x*y^2*z^7 - 2635*x*y*z^8 + 4290*x*z^9 + 3805*y^2*z^8 -
      8580*y*z^9) * hb
  · unfold phi14 phi6 klein
    linear_combination (3*x^12 + 9*x^11*z - 6*x^10*y^2 + 3*x^10*y*z + 48*x^10*z^2 + 74*x^9*y^2*z + 116*x^9*y*z^2 -
      833*x^9*z^3 - 1042*x^8*y^2*z^2 - 2036*x^8*y*z^3 + 6605*x^8*z^4 - 46*x^7*y^5 -
      92*x^7*y^4*z - 184*x^7*y^3*z^2 + 965*x^7*y^2*z^3 - 4*x^7*y*z^4 - 971*x^7*z^5 -
      7515*x^6*y^2*z^4 + 5858*x^6*y*z^5 + 30733*x^6*z^6 + 1088*x^5*y^4*z^3 + 5240*x^5*y^3*z^4 -
      5237*x^5*y^2*z^5 + 61060*x^5*y*z^6 - 76635*x^5*z^7 + 766*x^4*y^7*z + 1532*x^4*y^6*z^2 +
      3064*x^4*y^5*z^3 + 6128*x^4*y^4*z^4 + 12256*x^4*y^3*z^5 - 72519*x^4*y^2*z^6 +
      58776*x^4*y*z^7 - 116593*x^4*z^8 - 720*x^3*y^3*z^6 - 61909*x^3*y^2*z^7 + 49690*x^3*y*z^8 +
      107683*x^3*z^9 - 1042*x^2*y^6*z^4 - 1668*x^2*y^5*z^5 - 2136*x^2*y^4*z^6 -
      1232*x^2*y^3*z^7 + 30464*x^2*y^2*z^8 - 3313*x^2*y*z^9 + 30417*x^2*z^10 + 107*x*y^9*z^2 +
      202*x*y^8*z^3 + 368*x*y^7*z^4 + 640*x*y^6*z^5 + 1040*x*y^5*z^6 + 1504*x*y^4*z^7 +
      1664*x*y^3*z^8 + 210*x*y^2*z^9 - 84597*x*y*z^10 + 40196*x*z^11 - 3*y^12 - 6*y^11*z -
      12*y^10*z^2 - 24*y^9*z^3 - 48*y^8*z^4 - 96*y^7*z^5 - 192*y^6*z^6 - 430*y^5*z^7 -
      860*y^4*z^8 - 1720*y^3*z^9 + 42311*y^2*z^10 - 25108*y*z^11 - 31991*z^12) * ha +
      (-3*x^12 - 12*x^11*y - 21*x^11*z - 6*x^10*y^2 + 157*x^10*y*z + 430*x^10*z^2 + 74*x^9*y^2*z -
      847*x^9*y*z^2 - 3504*x^9*z^3 - 46*x^8*y^4 - 184*x^8*y^3*z - 399*x^8*y^2*z^2 +
      1579*x^8*y*z^3 + 2036*x^8*z^4 + 1333*x^7*y^2*z^3 - 15631*x^7*y*z^4 - 14834*x^7*z^5 +
      1088*x^6*y^3*z^3 - 99*x^6*y^2*z^4 - 3351*x^6*y*z^5 + 46290*x^6*z^6 + 766*x^5*y^6*z +
      3064*x^5*y^5*z^2 + 9192*x^5*y^4*z^3 + 24512*x^5*y^3*z^4 + 36371*x^5*y^2*z^5 -
      24877*x^5*y*z^6 + 43124*x^5*z^7 - 97751*x^4*y^2*z^6 - 13283*x^4*y*z^7 - 90576*x^4*z^8 -
      1042*x^3*y^5*z^4 - 3752*x^3*y^4*z^5 - 9640*x^3*y^3*z^6 - 77229*x^3*y^2*z^7 +
      141679*x^3*y*z^8 - 6655*x^3*z^9 + 107*x^2*y^8*z^2 + 416*x^2*y^7*z^3 + 1200*x^2*y^6*z^4 +
      3040*x^2*y^5*z^5 + 7120*x^2*y^4*z^6 + 15744*x^2*y^3*z^7 + 58960*x^2*y^2*z^8 +
      11571*x^2*y*z^9 - 8217*x^2*z^10 - 3*x*y^11 - 12*x*y^10*z - 36*x*y^9*z^2 - 96*x*y^8*z^3 -
      240*x*y^7*z^4 - 576*x*y^6*z^5 - 1344*x*y^5*z^6 - 3118*x*y^4*z^7 - 7096*x*y^3*z^8 -
      16678*x*y^2*z^9 - 22449*x*y*z^10 + 31985*x*z^11 + 45751*y^2*z^10 - 63979*y*z^11 -
      3*z^12) * hb

theorem Candidate.strict_four {a b c : ℤ} (s : Candidate a b c) (hc : c ≠ 0) :
    |s.f| ≤ 3 := by
  have hbd := s.bounds.1
  by_contra! hs
  obtain ⟨hf,hg,hh⟩ := s.values
  change (s.f:ℝ) = - F s.w at hf
  change 4*(s.g:ℝ) = -s.N.det^2*H s.w at hg
  change 2304*(s.h:ℝ) = s.N.det^6*J s.w at hh
  have hn : (s.w 0 ^2+s.w 1 ^2+s.w 2 ^2)^2 ≤ 12 := s.size
  have hm : s.f= -4 ∨ s.f=4 := by
    by_cases hz : 0 ≤ s.f
    · rw [abs_of_nonneg hz] at hbd hs
      omega
    · rw [abs_of_neg (lt_of_not_ge hz)] at hbd hs
      omega
  rcases hm with hm|hm
  · have k : F s.w = 4 := by rw [hm] at hf; push_cast at hf;linarith only [hf]
    obtain ⟨ha,hb⟩ := conics _ _ _ hn k
    obtain ⟨h₁,h₂⟩ := covariant_end _ _ _ ha hb
    change 27*(H s.w)^2=4*(F s.w)^3 at h₁
    change 3*J s.w=8*(F s.w)^2*H s.w at h₂
    rw [k] at h₁ h₂
    have had : (s.g:ℝ)^2 = 256 := by
      have h4 : (4*(s.g:ℝ))^2=s.N.det^4*(H s.w)^2 := by rw [hg];ring
      rw [s.determinant] at h4
      linarith only [h4,h₁]
    have hb' : (s.h:ℝ)+32*s.g=0 := by
      rw [show s.N.det^6=432*s.N.det^2 by rw [←s.determinant];ring] at hh
      linear_combination hh/2304 + 8*hg + (s.N.det^2/16)*h₂
    have hgi : s.g^2=256 := by exact_mod_cast had
    have hhi : s.h+32*s.g=0 := by exact_mod_cast hb'
    have hg' : s.g = 16 ∨ s.g = -16 := by
      have he : (s.g-16)*(s.g+16)=0 := by linear_combination hgi
      rcases mul_eq_zero.mp he with hg'|hg' <;> omega
    have hu := Local.local8 s hc
    rcases hg' with hg'|hg' <;> rw [hm,show s.h= -32*s.g by omega,hg'] at hu <;>
      revert hu <;> decide +kernel
  · apply not_neg_four _ _ _ hn
    change F s.w = -4
    rw [hm] at hf
    push_cast at hf
    linarith only [hf]

end FctCubeSeven.HK

/-!
Exhaustive list for every genuine short-vector invariant triple.
The local tables and the square test are independently certified.
-/
namespace FctCubeSeven.HK.Squares

def entries : List (ℤ × ℤ × ℤ) :=
  (List.finRange 7).flatMap (fun i =>
    (rows i).zipIdx.flatMap (fun d =>
      d.1.hits.map (fun h => (((i.val:ℤ)-3),((d.2:ℤ)-72),h))))

theorem mem_entries (f g h : ℤ) (hf : |f| ≤ 3) (hg : |g| ≤ 72) (hh : |h| ≤ 34992)
    (hs : IsSquare (relation f g h)) (hl : locally frozenLocals f g h) :
    (f,g,h) ∈ entries := by
  have hf' := abs_le.mp hf
  have hg' := abs_le.mp hg
  let i : Fin 7 := ⟨(f+3).toNat,by omega⟩
  let j : ℕ := (g+72).toNat
  have hj : j < (rows i).length := by rw [rows_length]; dsimp [j]; omega
  have e1 : (i.val:ℤ)-3 = f := by dsimp [i]; omega
  have e2 : (j:ℤ)-72 = g := by dsimp [j]; omega
  have e3 : -72 + (j:ℤ) = g := by omega
  have hb := run_at frozenLocals _ (-72) (rows i) j hj (rows_ok i)
  rw [e1,e3] at hb
  have hm := complete frozenLocals f g h _ _ hb hh hs hl
  apply List.mem_flatMap_of_mem (List.mem_finRange i)
  have hd : ((rows i)[j],j) ∈ (rows i).zipIdx := by
    apply List.mk_mem_zipIdx_iff_getElem?.mpr
    exact List.getElem?_eq_getElem hj
  apply List.mem_flatMap_of_mem hd
  exact List.mem_map.mpr ⟨h,hm,by simp only [e1,e2]⟩

private theorem residue_val (n : ℕ) [NeZero n] (z : ℤ) :
    residue n z = (z : ZMod n).val := by
  rw [residue, ← ZMod.val_intCast (n := n) z, Int.toNat_natCast]

theorem candidate_mem {a b c : ℤ} (s : Candidate a b c) (hc : c ≠ 0) :
    (s.f,s.g,s.h) ∈ entries := by
  apply mem_entries s.f s.g s.h (s.strict_four hc) s.bounds.2.1 s.bounds.2.2 s.square
  refine ⟨?_,?_,?_,?_⟩
  · apply decide_eq_true
    simpa only [residue_val,frozenLocals,Local.localMask8] using Local.local8 s hc
  · apply decide_eq_true
    simpa only [residue_val,frozenLocals,Local.localMask9] using Local.local9 s hc
  · apply decide_eq_true
    simpa only [residue_val,frozenLocals,Local.localMask5] using Local.local5 s hc
  · apply decide_eq_true
    simpa only [residue_val,frozenLocals,Local.localMask7] using Local.local7 s hc

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 20000 in
theorem entries_length : entries.length = 457 := by decide +kernel

end FctCubeSeven.HK.Squares

/-!
Integral hyperbolic directions in the exceptional Hessian plane.
The skew perturbation of a ternary Gram matrix has rank two.
Its adjugate factors over the integers into two primitive vectors,
and the resulting trace fixes the possible mixed products.
-/

namespace FctCubeSeven.HK.Binary
open Matrix Octic.Pull

private theorem divide (v : V ℤ) (hv : v ≠ 0) :
    ∃ (d : ℤ) (u r : V ℤ), 0 < d ∧ v = d • u ∧ r ⬝ᵥ u = 1 := by
  let b : ℤ := Int.gcd (v 0) (v 1)
  let d : ℤ := Int.gcd b (v 2)
  have h₀ : b ∣ v 0 := Int.gcd_dvd_left _ _
  have h₁ : b ∣ v 1 := Int.gcd_dvd_right _ _
  have h₂ : d ∣ b := Int.gcd_dvd_left _ _
  have h₃ : d ∣ v 2 := Int.gcd_dvd_right _ _
  have h (i : Fin 3) : d ∣ v i := by
    fin_cases i
    · exact h₂.trans h₀
    · exact h₂.trans h₁
    · exact h₃
  choose u hu using h
  have he : v = d • u := funext hu
  have hd : d ≠ 0 := by
    intro hz
    apply hv
    rw [he,hz,zero_smul]
  let r : V ℤ := ![Int.gcdA (v 0) (v 1) * Int.gcdA b (v 2),
      Int.gcdB (v 0) (v 1) * Int.gcdA b (v 2),Int.gcdB b (v 2)]
  have hr : r ⬝ᵥ v = d := by
    have e : b = _ := Int.gcd_eq_gcd_ab (v 0) (v 1)
    have f : d = _ := Int.gcd_eq_gcd_ab b (v 2)
    simp [r,dotProduct,Fin.sum_univ_three]
    linear_combination -(Int.gcdA b (v 2))*e - f
  refine ⟨d,u,r,lt_of_le_of_ne (Int.natCast_nonneg _) hd.symm,he,?_⟩
  rw [he,dotProduct_smul,smul_eq_mul] at hr
  exact mul_left_cancel₀ hd (hr.trans (mul_one d).symm)

private theorem cross_image (A : M ℤ) (x y : V ℤ) :
    exterior (A *ᵥ x) (A *ᵥ y) = A.adjugateᵀ *ᵥ exterior x y := by
  rw [adjugate_fin_three]
  ext i
  fin_cases i <;> simp [exterior,mulVec,dotProduct,Fin.sum_univ_three] <;> ring

private theorem proportional (u r y : V ℤ) (hu : r ⬝ᵥ u = 1) (he : exterior u y = 0) :
    y = (r ⬝ᵥ y) • u := by
  have h : exterior (exterior u y) r = (r ⬝ᵥ u) • y - (r ⬝ᵥ y) • u := by
    ext i
    fin_cases i <;> simp [exterior,dotProduct,Fin.sum_univ_three] <;> ring
  have hz : exterior 0 r = 0 := by ext i; fin_cases i <;> simp [exterior]
  rw [he,hz,hu,one_smul] at h
  exact sub_eq_zero.mp h.symm

private theorem rank_one (A : M ℤ) (hn : A ≠ 0) (ha : A.adjugate = 0) :
    ∃ (k : ℤ) (u w : V ℤ), 0 < k ∧ (∃ r : V ℤ, r ⬝ᵥ u = 1) ∧ (∃ r : V ℤ, r ⬝ᵥ w = 1) ∧
      ∀ i j, A i j = k * u i * w j := by
  obtain ⟨x,hx⟩ : ∃ x : V ℤ, A *ᵥ x ≠ 0 := by
    by_contra! hh
    apply hn
    apply Matrix.mulVec_injective
    funext x
    rw [hh,zero_mulVec]
  obtain ⟨d,u,r,hd,hu,hr⟩ := divide _ hx
  have eq (y : V ℤ) : A *ᵥ y = (y ⬝ᵥ (Aᵀ *ᵥ r)) • u := by
    rw [dotProduct_transpose_mulVec]
    apply proportional u r _ hr
    have h := cross_image A x y
    rw [hu,ha,transpose_zero,zero_mulVec] at h
    have hc : exterior (d • u) (A *ᵥ y) = d • exterior u (A *ᵥ y) := by
      ext i
      fin_cases i <;> simp [exterior] <;> ring
    rw [hc] at h
    exact (smul_eq_zero.mp h).resolve_left hd.ne'
  have hw : Aᵀ *ᵥ r ≠ 0 := by
    intro hz
    apply hx
    rw [eq,hz,dotProduct_zero,zero_smul]
  obtain ⟨k,w,t,hk,hw',ht⟩ := divide _ hw
  refine ⟨k,u,w,hk,⟨r,hr⟩,⟨t,ht⟩,?_⟩
  intro i j
  have h := eq (Pi.single j 1)
  rw [mulVec_single_one,hw',single_one_dotProduct] at h
  have h' := congrFun h i
  change A i j = k * w j * u i at h'
  rw [h']
  ring

private def pert (S : M ℤ) (v : V ℤ) : M ℤ :=
  S + !![0,-3*v 2,3*v 1;3*v 2,0,-3*v 0;-3*v 1,3*v 0,0]

private theorem invariants (S : M ℤ) (v : V ℤ) (hs : S.IsSymm)
    (hd : S.det = -54) (hv : v ⬝ᵥ (S *ᵥ v) = 6) :
    (pert S v).det = 0 ∧ ((pert S v).adjugate*S).trace = -108 := by
  have h₀ := hs.apply 0 1
  have h₁ := hs.apply 0 2
  have h₂ := hs.apply 1 2
  rw [det_fin_three,h₀,h₁,h₂] at hd
  simp [mulVec,dotProduct,Fin.sum_univ_three,h₀,h₁,h₂] at hv
  constructor
  · simp [pert,det_fin_three,h₀,h₁,h₂]
    linear_combination hd + 9*hv
  · rw [adjugate_fin_three]
    simp [trace,vecMul,dotProduct,Fin.sum_univ_three,pert,h₀,h₁,h₂]
    linear_combination 3*hd + 9*hv

private theorem symmetric (S : M ℤ) (hs : S.IsSymm) (u v : V ℤ) :
    u ⬝ᵥ (S *ᵥ v) = v ⬝ᵥ (S *ᵥ u) := by
  simpa only [hs.eq] using dotProduct_transpose_mulVec S u v

private theorem isotropic (S : M ℤ) (v u : V ℤ) (hs : S.IsSymm)
    (h : pert S v *ᵥ u = 0 ∨ (pert S v)ᵀ *ᵥ u = 0) :
    u ⬝ᵥ (S *ᵥ u) = 0 ∧ v ⬝ᵥ (S *ᵥ u) = 0 := by
  rcases h with h | h
  · have h₀ : u ⬝ᵥ (pert S v *ᵥ u) = 0 := by rw [h,dotProduct_zero]
    have h₁ : v ⬝ᵥ (pert S v *ᵥ u) = 0 := by rw [h,dotProduct_zero]
    simp [pert,mulVec,dotProduct,Fin.sum_univ_three] at h₀ h₁ ⊢
    constructor
    · linear_combination h₀
    · linear_combination h₁
  · have h₀ : u ⬝ᵥ ((pert S v)ᵀ *ᵥ u) = 0 := by rw [h,dotProduct_zero]
    have h₁ : v ⬝ᵥ ((pert S v)ᵀ *ᵥ u) = 0 := by rw [h,dotProduct_zero]
    rw [dotProduct_transpose_mulVec] at h₀ h₁
    rw [symmetric S hs v u]
    simp [pert,mulVec,dotProduct,Fin.sum_univ_three] at h₀ h₁ ⊢
    constructor
    · linear_combination h₀
    · linear_combination h₁

private theorem null_vector (Q A : M ℤ) (u w r : V ℤ) (k : ℤ) (hk : 0 < k)
    (he : ∀ i j, A i j = k * u i * w j) (hr : r ⬝ᵥ w = 1)
    (hn : Q*A = 0) : Q *ᵥ u = 0 := by
  have h : A *ᵥ r = k • u := by
    ext i
    rw [dotProduct_comm] at hr
    change (∑ j, A i j * r j) = k * u i
    simp_rw [he,mul_assoc (k * u i)]
    rw [← Finset.mul_sum,show ∑ j, w j * r j = 1 from hr,mul_one]
  have hz : Q *ᵥ (A *ᵥ r) = 0 := by rw [mulVec_mulVec,hn,zero_mulVec]
  rw [h,mulVec_smul] at hz
  exact (smul_eq_zero.mp hz).resolve_left hk.ne'

private theorem trace_element (S A : M ℤ) (u w : V ℤ) (k : ℤ)
    (he : ∀ i j, A i j = k * u i * w j) (hs : S.IsSymm) :
    (A*S).trace = k * (u ⬝ᵥ (S *ᵥ w)) := by
  change (∑ i, ∑ j, A i j*S j i) = k * (∑ i, u i*(∑ j,S i j*w j))
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_assoc,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [he,hs.apply i j]
  ring

theorem directions (S : M ℤ) (v : V ℤ) (hs : S.IsSymm)
    (hd : S.det = -54) (hv : v ⬝ᵥ (S *ᵥ v) = 6) :
    ∃ u w : V ℤ, ∃ m : ℤ, m ∣ 108 ∧ 0 < m ∧
      (∃ r : V ℤ, r ⬝ᵥ u = 1) ∧ (∃ r : V ℤ, r ⬝ᵥ w = 1) ∧
      let B := (Matrix.of ![u,w,v])ᵀ
      Bᵀ*S*B = !![0,-m,0;-m,0,0;0,0,6] := by
  let Q := pert S v
  let A := Q.adjugate
  obtain ⟨hQ,hT⟩ : Q.det = 0 ∧ (A*S).trace = -108 := invariants S v hs hd hv
  have hA : A ≠ 0 := by intro h; rw [h] at hT; norm_num at hT
  have ha : A.adjugate = 0 := by
    change Q.adjugate.adjugate = 0
    rw [adjugate_adjugate',hQ]
    norm_num
  obtain ⟨k,u,w,hk,⟨x,hx⟩,⟨y,hy⟩,he⟩ := rank_one A hA ha
  have hu : Q *ᵥ u = 0 := by
    apply null_vector Q A u w y k hk he hy
    change Q * Q.adjugate = 0
    rw [mul_adjugate,hQ,zero_smul]
  have hw : Qᵀ *ᵥ w = 0 := by
    have he' (i j : Fin 3) : Aᵀ i j = k * w i * u j := by rw [transpose_apply,he]; ring
    apply null_vector Qᵀ Aᵀ w u x k hk he' hx
    rw [← transpose_mul]
    change (Q.adjugate * Q)ᵀ = 0
    rw [adjugate_mul,hQ,zero_smul,transpose_zero]
  obtain ⟨hu₀,hu₁⟩ := isotropic S v u hs (Or.inl hu)
  obtain ⟨hw₀,hw₁⟩ := isotropic S v w hs (Or.inr hw)
  let m := -(u ⬝ᵥ (S *ᵥ w))
  have hm : 108 = m * k := by
    rw [trace_element S A u w k he hs] at hT
    unfold m
    linear_combination hT
  have hp : 0 < m := by
    by_contra! h
    have h' := mul_nonpos_of_nonpos_of_nonneg h hk.le
    omega
  refine ⟨u,w,m,⟨k,hm⟩,hp,⟨x,hx⟩,⟨y,hy⟩,?_⟩
  have huw : u ⬝ᵥ (S *ᵥ w) = -m := (neg_neg _).symm
  have hwu := (symmetric S hs w u).trans huw
  have huv := (symmetric S hs u v).trans hu₁
  have hwv := (symmetric S hs w v).trans hw₁
  let B := (Matrix.of ![u,w,v])ᵀ
  have entry (i j : Fin 3) : (Bᵀ*S*B) i j = ![u,w,v] i ⬝ᵥ (S *ᵥ ![u,w,v] j) := by
    rw [Matrix.mul_assoc]
    rfl
  change Bᵀ*S*B = _
  ext i j
  rw [entry]
  fin_cases i <;> fin_cases j <;> simp [hu₀,hu₁,hw₀,hw₁,huw,hwu,huv,hwv,hv]

end FctCubeSeven.HK.Binary

namespace FctCubeSeven.HK
open Matrix Octic.Pull

theorem d4_gram_strong (S : M ℤ) (v : V ℤ) (hs : S.IsSymm)
    (hd : S.det = -54) (hv : v ⬝ᵥ (S *ᵥ v) = 6) :
    ∃ u w : V ℤ, ∃ m : ℤ, m ∣ 108 ∧ 0 < m ∧
      (∃ r : V ℤ, r ⬝ᵥ u = 1) ∧ (∃ r : V ℤ, r ⬝ᵥ w = 1) ∧
      let B := (Matrix.of ![u,w,v])ᵀ
      Bᵀ*S*B = !![0,-m,0;-m,0,0;0,0,6] :=
  Binary.directions S v hs hd hv

theorem d4_gram (S : M ℤ) (v : V ℤ) (hs : S.IsSymm)
    (hd : S.det = -54) (hv : v ⬝ᵥ (S *ᵥ v) = 6) :
    ∃ u w : V ℤ, ∃ m : ℤ, m ∣ 108 ∧ 0 < m ∧
      let B := (Matrix.of ![u,w,v])ᵀ
      Bᵀ*S*B = !![0,-m,0;-m,0,0;0,0,6] := by
  obtain ⟨u,w,m,hm,hp,_,_,he⟩ := d4_gram_strong S v hs hd hv
  exact ⟨u,w,m,hm,hp,he⟩

end FctCubeSeven.HK

/-!
D4 ramification in the Klein quotient. The two polar identities below
follow from explicit ideal membership in the marked gradient equations.
A rotation of each monomial gives all other coefficients. Source of the
Klein forms: Poonen, Schaefer and Stoll, section 7.
-/
namespace FctCubeSeven.HK.D4
open Matrix Octic.Pull
open Octic (klein)
open Octic.Flex (grad4 grad6)
open Mirror (deriv)

private structure Marked (x y z : ℝ) : Prop where
  f : klein x y z = -1
  a : grad6 x y z = 3*grad4 x y z
  b : grad6 y z x = 3*grad4 y z x
  c : grad6 z x y = 3*grad4 z x y

private theorem rotate {x y z : ℝ} (h : Marked x y z) : Marked y z x := by
  refine ⟨?_, h.b, h.c, h.a⟩
  have hf := h.f
  unfold klein at hf ⊢
  linear_combination hf

private theorem marked {v : V ℝ} (hf : F v = -1) (hg : G v = (3:ℝ) • deriv v) :
    Marked (v 0) (v 1) (v 2) :=
  ⟨hf, congrFun hg 0, congrFun hg 1, congrFun hg 2⟩

set_option maxHeartbeats 1600000 in
private theorem q300 {x y z : ℝ} (h : Marked x y z) :
    27*x^6*y^3 + 27*x^4*y^2*z^3 + 36*x^3*y^2 + 9*x^2*y*z^6 + 12*x*y*z^3 + 8*y + z^9 = 0 := by
  obtain ⟨hf,hx,hy,hz⟩ := h
  unfold klein at hf
  unfold grad6 grad4 at hx hy hz
  apply mul_left_cancel₀ (show (1470:ℝ) ≠ 0 by norm_num)
  linear_combination
    (37254*x*y^6 + 92358*x*y*z^3 - 44982*y^4*z - 31962*y^2*z^5 + 11760*y) * hf +
    (-2089*x^4*y^2 + 105*x^3*z - 1459*x^2*y*z^3 + 1061*x*y^4*z - 2194*x*y - 210*y^2*z^2) * hx +
    (-7033*x^3*y^3 - 525*x^2*y*z - 4513*x*y^2*z^3 - 7663*y^5*z - 7138*y^2 + 1470*z^4) * hy +
    (10445*x^3*y^2*z - 525*x^2*z^2 - 210*x*y^3 + 7295*x*y*z^4 + 7925*y^4*z^2 + 10340*y*z) * hz

set_option maxHeartbeats 1600000 in
private theorem q210 {x y z : ℝ} (h : Marked x y z) :
    27*x^7*y^2 + 18*x^5*y*z^3 + 81*x^4*y^4*z + 48*x^4*y + 3*x^3*z^6 + 54*x^2*y^3*z^4 + 12*x^2*z^3 + 36*x*y^3*z + 24*x + 9*y^2*z^7 = 0 := by
  obtain ⟨hf,hx,hy,hz⟩ := h
  unfold klein at hf
  unfold grad6 grad4 at hx hy hz
  apply mul_left_cancel₀ (show (98:ℝ) ≠ 0 by norm_num)
  linear_combination
    (-17199*x^2*z^3 + 39711*x*y^3*z + 9093*x*y*z^5 + 2352*x - 3633*y^4*z^3) * hf +
    (498*x^3*z^3 - 325*x^2*y^3*z - 1819*x^2 - 341*x*y*z^2 + 1620*y^4 + 933*y^2*z^4) * hx +
    (-108*x^4*y^2 - 3423*x^3*z + 3357*x^2*y*z^3 + 1145*x*y^4*z + 4673*x*y - 1274*y^2*z^2) * hy +
    (2322*x^2*y^2 - 2490*x^2*z^4 + 545*x*y^3*z^2 - 1174*x*z + 540*y^6 + 991*y*z^3) * hz

set_option maxHeartbeats 1600000 in
private theorem q201 {x y z : ℝ} (h : Marked x y z) :
    81*x^5*y^2*z^2 + 27*x^4*y^5 + 54*x^3*y*z^5 + 18*x^2*y^4*z^3 + 72*x^2*y*z^2 + 12*x*y^4 + 9*x*z^8 + 3*y^3*z^6 + 12*z^5 = 0 := by
  obtain ⟨hf,hx,hy,hz⟩ := h
  unfold klein at hf
  unfold grad6 grad4 at hx hy hz
  apply mul_left_cancel₀ (show (70:ℝ) ≠ 0 by norm_num)
  linear_combination
    (5688*x^2*y*z^2 + 1650*x*y^4 + 1260*x*y^2*z^4 - 252*y^5*z^2 + 246*z^5) * hf +
    (-98*x^3*y*z^2 + 25*x^2*y^4 - 270*x*y^2*z + 17*x*z^5 + 252*y^3*z^3 - 198*z^2) * hx +
    (90*x^3*y - 140*x^2*y^2*z^2 - 5*x*y^5 - 330*x*z^3 - 360*y^3*z + 425*y*z^5) * hy +
    (490*x^2*y*z^3 - 125*x*y^4*z + 270*x*y + 930*y^2*z^2 - 85*z^6) * hz

set_option maxHeartbeats 1600000 in
private theorem q111 {x y z : ℝ} (h : Marked x y z) :
    54*x^6*y*z^2 + 18*x^5*y^4 + 18*x^4*z^5 + 168*x^3*y^3*z^3 + 48*x^3*z^2 + 54*x^2*y^6*z + 48*x^2*y^3 + 54*x*y^2*z^6 + 18*y^5*z^4 + 48*y^2*z^3 = 0 := by
  obtain ⟨hf,hx,hy,hz⟩ := h
  unfold klein at hf
  unfold grad6 grad4 at hx hy hz
  apply mul_left_cancel₀ (show (21:ℝ) ≠ 0 by norm_num)
  linear_combination
    (-70476*x*y^4*z^2 + 12900*y^7 - 166572*y^2*z^3 + 1152*z^7) * hf +
    (546*x^4*z^2 + 2470*x^3*y^3 - 52*x^2*y*z - 2914*x*y^2*z^3 - 12900*y^5*z - 2067*y^2 - 5593*z^4) * hx +
    (1955*x^4 + 978*x^3*y*z^2 - 3074*x^2*y^4 - 28704*x*y^2*z - 1152*x*z^5 - 13702*y^3*z^3 - 17931*z^2) * hy +
    (-2730*x^3*z^3 - 12350*x^2*y^3*z + 5865*x^2 + 28792*x*y*z^2 + 3611*y^4 + 2510*y^2*z^4) * hz

set_option maxHeartbeats 2800000 in
theorem cubic {v : V ℝ} (hf : F v = -1) (hg : G v = (3:ℝ) • deriv v) (Y : V ℝ) :
    8*(deriv Y ⬝ᵥ v) + 2*(deriv v ⬝ᵥ Y)*Octic.Pull.form (D v) Y + (deriv v ⬝ᵥ Y)^3 = 0 := by
  have h := marked hf hg
  have h1 := rotate h
  have h2 := rotate h1
  simp [Mirror.deriv,grad4,D,form_sym,dotProduct,Fin.sum_univ_three]
  linear_combination
    Y 0^3 * q300 h +
    Y 1^3 * q300 h1 +
    Y 2^3 * q300 h2 +
    Y 0^2*Y 1 * q210 h +
    Y 1^2*Y 2 * q210 h1 +
    Y 0*Y 2^2 * q210 h2 +
    Y 0^2*Y 2 * q201 h +
    Y 0*Y 1^2 * q201 h1 +
    Y 1*Y 2^2 * q201 h2 +
    Y 0*Y 1*Y 2 * q111 h

set_option maxHeartbeats 1600000 in
private theorem q200 {x y z : ℝ} (h : Marked x y z) :
    -243*x^4*y^2 - 108*x^3*z - 162*x^2*y*z^3 - 54*x*y + 54*y^2*z^2 - 27*z^6 = 0 := by
  obtain ⟨hf,hx,hy,hz⟩ := h
  unfold klein at hf
  unfold grad6 grad4 at hx hy hz
  apply mul_left_cancel₀ (show (8:ℝ) ≠ 0 by norm_num)
  linear_combination
    (27*x^4*y^2 + 2826*x^2*y*z^3 - 1656*x*y^4*z - 432*x*y + 3024*y^2*z^2 - 261*z^6) * hf +
    (9*x^4*z + 189*x^2*y - 99*x*y^2*z^2 + 81*z^3) * hx +
    (270*x^3*y*z - 54*x*y^2 + 261*x*z^4 + 351*y^3*z^2 + 288*z) * hy +
    (-45*x^3*z^2 - 27*x^2*y^3 - 54*x*y*z - 18*y^2*z^3) * hz

set_option maxHeartbeats 1600000 in
private theorem q110 {x y z : ℝ} (h : Marked x y z) :
    -162*x^5*y - 54*x^3*z^3 - 486*x^2*y^3*z - 54*x^2 + 216*x*y*z^2 - 54*y^4 - 162*y^2*z^4 = 0 := by
  obtain ⟨hf,hx,hy,hz⟩ := h
  unfold klein at hf
  unfold grad6 grad4 at hx hy hz
  apply mul_left_cancel₀ (show (20:ℝ) ≠ 0 by norm_num)
  linear_combination
    (-405*x^3*z^3 - 675*x^2*y^3*z - 1080*x^2 + 3105*x*y*z^2 - 1485*y^4 + 1080*y^2*z^4) * hf +
    (27*x^3 + 90*x^2*y*z^2 + 180*x*y^4 + 486*y^2*z + 81*z^5) * hx +
    (594*x^2*y - 45*x*y^2*z^2 - 36*y^5 + 243*z^3) * hy +
    (-135*x^2*z - 45*x*y*z^3 - 225*y^4*z - 135*y) * hz

set_option maxHeartbeats 2800000 in
theorem quadratic {v : V ℝ} (hf : F v = -1) (hg : G v = (3:ℝ) • deriv v) (Y : V ℝ) :
    mixed (D v) (D Y) - 27*(deriv v ⬝ᵥ Y)^2 - 9*Octic.Pull.form (D v) Y = 0 := by
  have h := marked hf hg
  have h1 := rotate h
  have h2 := rotate h1
  simp [Mirror.deriv,grad4,D,form_sym,mixed_sym,dotProduct,Fin.sum_univ_three]
  linear_combination
    Y 0^2 * q200 h +
    Y 1^2 * q200 h1 +
    Y 2^2 * q200 h2 +
    Y 0*Y 1 * q110 h +
    Y 1*Y 2 * q110 h1 +
    Y 0*Y 2 * q110 h2


structure Chart (T : M ℝ) (v : V ℝ) (r m : ℝ) : Prop where
  root : r^4 = 3
  nonzero : m ≠ 0
  axis : Tᵀ 2 = r • v
  quartic : F v = -1
  sextic : H v = -2
  gradient : G v = (3:ℝ) • deriv v
  gram : mat T (D (Tᵀ 2)) (-1) = sym 0 0 36 (-6*m) 0 0

variable {T : M ℝ} {v : V ℝ} {r m : ℝ}

private theorem hess_mul (r : ℝ) (v : V ℝ) : D (r • v) = r^2 • D v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [D,sym] <;> ring

private theorem grad_mul (r : ℝ) (v : V ℝ) : deriv (r • v) = r^3 • deriv v := by
  ext i
  fin_cases i <;> simp [Mirror.deriv,grad4] <;> ring

private theorem F_mul (r : ℝ) (v : V ℝ) : F (r • v) = r^4 * F v := by
  simp [F,klein]
  ring

private theorem swap (u w : V ℝ) : Octic.Pull.form (D u) w = Octic.Pull.form (D w) u := by
  simp only [D,form_sym]
  ring

private theorem hess_axis (u w : V ℝ) : u ⬝ᵥ (D u *ᵥ w) = 3 * (deriv u ⬝ᵥ w) := by
  simp [D,sym,mulVec,dotProduct,Fin.sum_univ_three,Mirror.deriv,grad4]
  ring

theorem Chart.det_sq (h : Chart T v r m) : T.det^2 * r^2 = 4*m^2 := by
  have hd := six_D v
  rw [six,h.sextic] at hd
  have he : (D v).det = 108 := by linear_combination -54*hd
  have ht := congrArg Matrix.det h.gram
  rw [h.axis,hess_mul,mat,det_smul,det_mul,det_mul,det_transpose,det_smul,
    Fintype.card_fin,he] at ht
  have hm : (sym (0:ℝ) 0 36 (-6*m) 0 0).det = -1296*m^2 := by
    simp [sym,det_fin_three]
    ring
  rw [hm] at ht
  linear_combination (-1/324 : ℝ)*ht - (T.det^2*r^2/3)*h.root

theorem Chart.det_fourth (h : Chart T v r m) : 3*T.det^4 = 16*m^4 := by
  linear_combination (T.det^2*r^2+4*m^2)*h.det_sq - T.det^4*h.root

private theorem chart_entry (T A : M ℝ) (i j : Fin 3) :
    mat T A (-1) i j = -(Tᵀ i ⬝ᵥ (A *ᵥ (Tᵀ j))) := by
  rw [mat,Matrix.mul_assoc]
  change (-1:ℝ) * ((Tᵀ * (A*T)) i j) = _
  rw [neg_one_mul]
  rfl

private theorem chart_mixed (m : ℝ) (A : M ℝ) (ha : A.IsSymm) :
    mixed (sym 0 0 36 (-6*m) 0 0) A = 432*m*A 0 1 - 36*m^2*A 2 2 := by
  have hs : A 1 0 = A 0 1 := congrFun (congrArg (fun B : M ℝ => B 0) ha.eq) 1
  unfold mixed sym
  rw [adjugate_fin_three_of]
  simp [trace,vecMul,dotProduct,Fin.sum_univ_three,hs]
  ring

private theorem col (T : M ℝ) (x y z : ℝ) :
    T *ᵥ ![x,y,z] = (x • Tᵀ 0 + y • Tᵀ 1) + z • Tᵀ 2 := by
  ext i
  simp [mulVec,dotProduct,Fin.sum_univ_three,mul_comm]

private theorem Chart.tangent (h : Chart T v r m) (x y : ℝ) :
    deriv v ⬝ᵥ (x • Tᵀ 0 + y • Tᵀ 1) = 0 := by
  have hz (i : Fin 3) (hi : i = 0 ∨ i = 1) : deriv v ⬝ᵥ Tᵀ i = 0 := by
    have h0 : mat T (D (Tᵀ 2)) (-1) 2 i = 0 := by
      rw [h.gram]
      rcases hi with rfl | rfl <;> rfl
    rw [chart_entry,hess_axis,h.axis,grad_mul,smul_dotProduct,smul_eq_mul] at h0
    have hr : r ≠ 0 := by
      intro he
      have := h.root
      rw [he] at this
      norm_num at this
    exact (mul_eq_zero.mp ((mul_eq_zero.mp (neg_eq_zero.mp h0)).resolve_left
      (by norm_num))).resolve_left (pow_ne_zero _ hr)
  rw [dotProduct_add,dotProduct_smul,dotProduct_smul,hz 0 (Or.inl rfl),hz 1 (Or.inr rfl)]
  simp

private theorem Chart.norm (h : Chart T v r m) (x y : ℝ) :
    Octic.Pull.form (D (Tᵀ 2)) (x • Tᵀ 0 + y • Tᵀ 1) = 12*m*x*y := by
  have hv := form_mat T (D (Tᵀ 2)) (-1) ![x,y,0]
  rw [col,zero_smul,add_zero,h.gram,form_sym] at hv
  simp only [cons_val_zero,cons_val_one,show (![x,y,0] : V ℝ) 2 = 0 from rfl] at hv
  linear_combination hv

private theorem Chart.mixed (h : Chart T v r m) (x y : ℝ) :
    Octic.Pull.mixed (D (Tᵀ 2)) (D (x • Tᵀ 0 + y • Tᵀ 1)) = 108*r^2*m*x*y := by
  let Y := x • Tᵀ 0 + y • Tᵀ 1
  have hq := quadratic h.quartic h.gradient Y
  have hd := h.norm x y
  have hz : deriv v ⬝ᵥ Y = 0 := h.tangent x y
  rw [hz] at hq
  rw [h.axis,hess_mul,Octic.Pull.form,smul_mulVec,dotProduct_smul,smul_eq_mul] at hd
  change r^2 * Octic.Pull.form (D v) Y = 12*m*x*y at hd
  change Octic.Pull.mixed _ (D Y) = _
  rw [h.axis,hess_mul,Octic.Pull.mixed,adjugate_smul,Fintype.card_fin,smul_mul_assoc,
    trace_smul,smul_eq_mul]
  unfold Octic.Pull.mixed at hq
  linear_combination r^4*hq + 9*r^2*hd

private theorem Chart.polar (h : Chart T v r m) (x y : ℝ) :
    Tᵀ 0 ⬝ᵥ (D (x • Tᵀ 0 + y • Tᵀ 1) *ᵥ Tᵀ 1) = 2*m^2*x*y := by
  let Y := x • Tᵀ 0 + y • Tᵀ 1
  have hs : (D Y).IsSymm := symm _ _ _ _ _ _
  have hv : mat T (D Y) (-1) 2 2 = -(12*m*x*y) := by
    rw [chart_entry]
    change -Octic.Pull.form (D Y) (Tᵀ 2) = _
    rw [swap,h.norm]
  have he := mixed_mat T (D (Tᵀ 2)) (D Y) (-1)
  rw [h.gram,chart_mixed _ _ (self_adjoint _ _ _ hs),hv,chart_entry,h.mixed] at he
  apply mul_left_cancel₀ (show 432*m ≠ 0 by exact mul_ne_zero (by norm_num) h.nonzero)
  linear_combination -he + 108*m*x*y*h.det_sq

private theorem separate (Y Z : V ℝ) (z : ℝ) :
    F (Y + z • Z) = F Y + z*(deriv Y ⬝ᵥ Z) + z^2/2 * Octic.Pull.form (D Z) Y +
      z^3*(deriv Z ⬝ᵥ Y) + z^4 * F Z := by
  simp [D,form_sym,F,klein,Mirror.deriv,grad4,dotProduct,Fin.sum_univ_three]
  ring

private theorem binary (U W : V ℝ) (x y : ℝ) :
    F (x • U + y • W) =
    F U*x^4 + F W*y^4 + x^3*y/3*(U ⬝ᵥ (D U *ᵥ W)) + x*y^3/3*(U ⬝ᵥ (D W *ᵥ W)) +
    x^2*y^2/4*(U ⬝ᵥ (D (U+W) *ᵥ W) - U ⬝ᵥ (D U *ᵥ W) - U ⬝ᵥ (D W *ᵥ W)) := by
  simp [D,sym,F,klein,mulVec,dotProduct,Fin.sum_univ_three]
  ring

theorem Chart.normal (h : Chart T v r m) (x y z : ℝ) :
    -F (T *ᵥ ![x,y,z]) =
      (-F (Tᵀ 0))*x^4 + (-F (Tᵀ 1))*y^4 + 3*z^4 - 6*m*x*y*z^2 - m^2/2*x^2*y^2 := by
  have hx := h.polar 1 0
  have hy := h.polar 0 1
  have hxy := h.polar 1 1
  simp only [one_smul,zero_smul,add_zero,zero_add] at hx hy hxy
  have ha := cubic h.quartic h.gradient (x • Tᵀ 0 + y • Tᵀ 1)
  rw [h.tangent] at ha
  have hb : deriv (x • Tᵀ 0 + y • Tᵀ 1) ⬝ᵥ v = 0 := by linear_combination (1/8 : ℝ)*ha
  rw [col,separate,h.norm,h.axis,grad_mul,F_mul,h.root,h.quartic,
    smul_dotProduct,dotProduct_smul,h.tangent,hb,binary,hxy,hx,hy]
  simp only [smul_eq_mul]
  ring

/- Waring contraction for the binary-normalized model.
The integer coefficient normalization is the one in OcticInvariant. -/
private noncomputable def pw (A B m : ℝ) : Powers ℝ :=
  ⟨![24*A+2*m^2,24*B+2*m^2,72,6*m-m^2,-6*m-m^2,-3*m,-3*m,3*m,3*m,0,0,0,0,0,0],
    ![![1,0,0], ![0,1,0], ![0,0,1], ![1,1,0], ![1,-1,0],
      ![1,1,1], ![1,1,-1], ![1,-1,1], ![1,-1,-1],
      ![0,0,0], ![0,0,0], ![0,0,0], ![0,0,0], ![0,0,0], ![0,0,0]]⟩

set_option maxHeartbeats 1800000 in
private theorem pw_formula (A B m : ℝ) (X : V ℝ) :
    quart (pw A B m) X =
    24*(A*X 0^4+B*X 1^4+3*X 2^4-6*m*X 0*X 1*X 2^2-m^2/2*X 0^2*X 1^2) := by
  simp [pw,quart,Fin.sum_univ_succ,dotProduct]
  ring

private noncomputable def dual4 (A B m x y z : ℝ) :=
  48*A*B*z^4 + 144*A*y^4 + 144*B*x^4 + m^4*z^4 + 48*m^3*x*y*z^2 + 72*m^2*x^2*y^2

set_option maxHeartbeats 3200000 in
private theorem pw_dual (A B m : ℝ) (X : V ℝ) :
    ∑ i, (pw A B m).coeff i * quart (pw A B m) (exterior X ((pw A B m).row i)) =
      24 * dual4 A B m (X 0) (X 1) (X 2) := by
  simp only [pw_formula]
  simp [pw,Fin.sum_univ_succ,exterior,dual4]
  ring

set_option maxHeartbeats 1800000 in
private theorem pw_cube (A B m : ℝ) :
    cube (pw A B m) = 5184*(48*A*B-3*m^4) := by
  rw [cube,contraction_eval]
  simp only [mul_assoc,← Finset.mul_sum,pw_dual]
  simp [pw,Fin.sum_univ_succ,dual4]
  ring

theorem Chart.product (h : Chart T v r m) :
    144*(-F (Tᵀ 0))*(-F (Tᵀ 1)) = -7*m^4 := by
  have he : ∀ x : V ℝ, quart (pw (-F (Tᵀ 0)) (-F (Tᵀ 1)) m) x =
      quart (rescale T (-1) (embed (table 10))) x := by
    intro x
    have hx : ![x 0,x 1,x 2] = x := by ext i; fin_cases i <;> rfl
    have hn := h.normal (x 0) (x 1) (x 2)
    rw [hx] at hn
    rw [quart_rescale,quart_table,pw_formula,← hn]
    change 24 * -F (T *ᵥ x) = -1 * (24 * F (T *ᵥ x))
    ring
  have ht := cube_ext he
  rw [pw_cube,cube_rescale,certified_cube,show cv 10 = 1 from rfl,Int.cast_one] at ht
  linear_combination (1/1728 : ℝ)*ht - h.det_fourth

private theorem int_seed (c q : ℤ) (u : Six ℤ) :
    ∃ S : M ℤ, S.IsSymm ∧ S.map (Int.castRingHom ℝ) = seed c q u := by
  refine ⟨sym u.a (c*u.e+3*u.l) (c^2*q*u.d+3*u.m) u.d u.e (c^3*q*u.a+3*u.n),
    symm _ _ _ _ _ _,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem int_form (S : M ℤ) (x : V ℤ) :
    ((x ⬝ᵥ (S *ᵥ x) : ℤ) : ℝ) =
      Octic.Pull.form (S.map (Int.castRingHom ℝ)) (liftV x) := by
  let f := Int.castRingHom ℝ
  change f (x ⬝ᵥ (S *ᵥ x)) = _
  rw [RingHom.map_dotProduct]
  change liftV x ⬝ᵥ (f ∘ (S *ᵥ x)) = liftV x ⬝ᵥ (_ *ᵥ liftV x)
  congr 1
  exact funext (f.map_mulVec S x)

private theorem radial (X : V ℝ) : Octic.Pull.form (D X) X = 12 * F X := by
  simp only [D,form_sym,F,klein]
  ring

variable {a b c : ℤ}

theorem seed_data (s : Candidate a b c) (hf : s.f = 3) (hg : s.g = 54) :
    ∃ S : M ℤ, S.IsSymm ∧ S.det = -54 ∧ s.v ⬝ᵥ (S *ᵥ s.v) = 6 ∧
      (6:ℝ) • S.map (Int.castRingHom ℝ) = mat s.N (D s.w) (-1) := by
  obtain ⟨S,hs,he⟩ := int_seed c s.q (rawv s.t c s.p s.q s.v)
  have h : (6:ℝ) • S.map (Int.castRingHom ℝ) = mat s.N (D s.w) (-1) := by
    rw [he]
    exact scaled_eq s.t c s.p s.q s.N s.shape s.v
  refine ⟨S,hs,?_,?_,h⟩
  · have hd : (S.map (Int.castRingHom ℝ)).det = (S.det:ℝ) :=
      ((Int.castRingHom ℝ).map_det S).symm
    have ht := congrArg six h
    rw [six_mat,six_D,six,det_smul,Fintype.card_fin,hd] at ht
    have hv : 4*(s.g:ℝ) = -s.N.det^2 * H s.w := s.values.2.1
    rw [hg] at hv
    push_cast at hv
    have hr : (S.det:ℝ) = -54 := by linear_combination (hv - ht)/4
    exact_mod_cast hr
  · have ht := form_mat s.N (D s.w) (-1) (liftV s.v)
    rw [← h,Octic.Pull.form,smul_mulVec,dotProduct_smul,smul_eq_mul] at ht
    change 6 * Octic.Pull.form (S.map (Int.castRingHom ℝ)) (liftV s.v) =
      -1 * Octic.Pull.form (D s.w) s.w at ht
    rw [← int_form,radial] at ht
    have hv : (s.f:ℝ) = -F s.w := s.values.1
    rw [hf] at hv
    push_cast at hv
    have hr : ((s.v ⬝ᵥ (S *ᵥ s.v) : ℤ) : ℝ) = 6 := by
      linear_combination ht/6 - 2*hv
    exact_mod_cast hr

private theorem transform (N B A : M ℝ) :
    mat (N*B) A (-1) = Bᵀ * mat N A (-1) * B := by
  simp only [mat,transpose_mul,smul_mul_assoc,mul_smul_comm,Matrix.mul_assoc]

private theorem col_product (N B : M ℝ) (i : Fin 3) :
    (N * B)ᵀ i = N *ᵥ (Bᵀ i) := by
  ext
  rfl

private theorem gram_map (B S : M ℤ) (m : ℤ)
    (h : Bᵀ * S * B = !![0,-m,0;-m,0,0;0,0,6]) :
    let C := B.map (Int.castRingHom ℝ)
    Cᵀ * ((6:ℝ) • S.map (Int.castRingHom ℝ)) * C = sym 0 0 36 (-6*(m:ℝ)) 0 0 := by
  have he := congrArg (fun A : M ℤ => A.map (Int.castRingHom ℝ)) h
  dsimp only at he ⊢
  rw [Matrix.map_mul,Matrix.map_mul,Matrix.transpose_map] at he
  rw [mul_smul_comm,smul_mul_assoc,he]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sym]; ring

private theorem gram_det (B S : M ℤ) (m : ℤ) (hs : S.det = -54)
    (h : Bᵀ * S * B = !![0,-m,0;-m,0,0;0,0,6]) :
    9*B.det^2 = m^2 := by
  have he := congrArg Matrix.det h
  rw [det_mul,det_mul,det_transpose,hs] at he
  have hd : (!![0,-m,0;-m,0,0;0,0,6]).det = -6*m^2 := by
    simp [det_fin_three]
    ring
  rw [hd] at he
  apply mul_left_cancel₀ (by decide : (-6:ℤ) ≠ 0)
  linear_combination he

private theorem chart_from (s : Candidate a b c) (hs : Signed a b c)
    (hf : s.f = 3) (hg : s.g = 54) (hh : s.h = 26244)
    (B S : M ℤ) (m : ℤ) (hm : 0 < m)
    (hp : (6:ℝ) • S.map (Int.castRingHom ℝ) = mat s.N (D s.w) (-1))
    (hz : Bᵀ 2 = s.v) (h : Bᵀ * S * B = !![0,-m,0;-m,0,0;0,0,6]) :
    ∃ r : ℝ, Chart (s.N * B.map (Int.castRingHom ℝ)) (r⁻¹ • s.w) r m := by
  let y := Real.sqrt (Real.sqrt 3)
  have hy : y^4 = 3 := by
    rw [show y^4 = (y^2)^2 by ring]
    exact (congrArg (fun x : ℝ => x^2) (Real.sq_sqrt (Real.sqrt_nonneg 3))).trans
      (Real.sq_sqrt (by norm_num))
  have hy0 : y ≠ 0 := by intro he; rw [he] at hy; norm_num at hy
  have hz' : (s.N * B.map (Int.castRingHom ℝ))ᵀ 2 = s.w := by
    rw [col_product]
    change s.N *ᵥ liftV (Bᵀ 2) = s.w
    rw [hz]
    rfl
  obtain ⟨h1,h2,h3⟩ := s.d4_vector hs hf hg hh y hy
  refine ⟨y,hy,by exact_mod_cast hm.ne',?_,h1,h2,h3,?_⟩
  · rw [hz',smul_smul,mul_inv_cancel₀ hy0,one_smul]
  · rw [hz',transform,← hp]
    exact gram_map B S m h

private theorem cast_red (t c p q : ℤ) (u : V ℤ) :
    ((red t c (3*p) (2*q) (u 0) (u 1) (u 2) : ℤ) : ℝ) =
      red (t:ℝ) c (3*p) (2*q) (liftV u 0) (liftV u 1) (liftV u 2) := by
  simp [red,liftV]

theorem integral (s : Candidate a b c) (B : M ℤ) (m A C : ℤ)
    (h : ∀ X : V ℝ, let Y := B.map (Int.castRingHom ℝ) *ᵥ X
      red (s.t:ℝ) c (3*s.p) (2*s.q) (Y 0) (Y 1) (Y 2) =
        A*X 0^4 + C*X 1^4 + 3*X 2^4 - 6*m*X 0*X 1*X 2^2 - (m:ℝ)^2/2*X 0^2*X 1^2)
    (X : V ℤ) : let Y := B *ᵥ X
      2 * red s.t c (3*s.p) (2*s.q) (Y 0) (Y 1) (Y 2) =
        2*A*X 0^4 + 2*C*X 1^4 + 6*X 2^4 - 12*m*X 0*X 1*X 2^2 - m^2*X 0^2*X 1^2 := by
  have he := h (liftV X)
  have hv : liftV (B *ᵥ X) = B.map (Int.castRingHom ℝ) *ᵥ liftV X :=
    funext ((Int.castRingHom ℝ).map_mulVec B X)
  dsimp only at he ⊢
  rw [← hv,← cast_red] at he
  apply Int.cast_injective (α := ℝ)
  push_cast
  unfold liftV at he
  linear_combination 2*he

end FctCubeSeven.HK.D4

namespace FctCubeSeven.HK
open Matrix Octic.Pull D4

theorem Candidate.d4_normal {a b c : ℤ} (s : Candidate a b c) (hs : Signed a b c)
    (hf : s.f = 3) (hg : s.g = 54) (hh : s.h = 26244) :
    ∃ B : M ℤ, ∃ m A C : ℤ, m ∣ 108 ∧ 0 < m ∧ 9*B.det^2 = m^2 ∧
      144*A*C = -7*m^4 ∧ Bᵀ 2 = s.v ∧
      (∃ l : V ℤ, l ⬝ᵥ Bᵀ 0 = 1) ∧ (∃ l : V ℤ, l ⬝ᵥ Bᵀ 1 = 1) ∧
      (∃ S : M ℤ, Bᵀ * S * B = !![0,-m,0;-m,0,0;0,0,6]) ∧
      (∀ X : V ℝ, let Y := B.map (Int.castRingHom ℝ) *ᵥ X
        red (s.t:ℝ) c (3*s.p) (2*s.q) (Y 0) (Y 1) (Y 2) =
          A*X 0^4 + C*X 1^4 + 3*X 2^4 - 6*m*X 0*X 1*X 2^2 - (m:ℝ)^2/2*X 0^2*X 1^2) ∧
      ∀ X : V ℤ, let Y := B *ᵥ X
        2 * red s.t c (3*s.p) (2*s.q) (Y 0) (Y 1) (Y 2) =
          2*A*X 0^4 + 2*C*X 1^4 + 6*X 2^4 - 12*m*X 0*X 1*X 2^2 - m^2*X 0^2*X 1^2 := by
  obtain ⟨S,hS,hd,hv,hp⟩ := seed_data s hf hg
  obtain ⟨u,w,m,hdiv,hm,hu,hw,hgram⟩ := d4_gram_strong S s.v hS hd hv
  let B : M ℤ := (Matrix.of ![u,w,s.v])ᵀ
  have ht : Bᵀ * S * B = !![0,-m,0;-m,0,0;0,0,6] := hgram
  obtain ⟨r,h⟩ := chart_from s hs hf hg hh B S m hm hp rfl ht
  obtain ⟨A,_,_,ha,_,_⟩ := integral_values s.t c s.p s.q s.N s.shape u
  obtain ⟨C,_,_,hc,_,_⟩ := integral_values s.t c s.p s.q s.N s.shape w
  let T := s.N * B.map (Int.castRingHom ℝ)
  have hu' : (A:ℝ) = -F (Tᵀ 0) := by
    unfold T
    rw [col_product]
    exact ha
  have hw' : (C:ℝ) = -F (Tᵀ 1) := by
    unfold T
    rw [col_product]
    exact hc
  have he : 144*(A:ℝ)*C = -7*(m:ℝ)^4 := by
    rw [hu',hw']
    exact h.product
  have hn (X : V ℝ) : let Y := B.map (Int.castRingHom ℝ) *ᵥ X
      red (s.t:ℝ) c (3*s.p) (2*s.q) (Y 0) (Y 1) (Y 2) =
        A*X 0^4 + C*X 1^4 + 3*X 2^4 - 6*m*X 0*X 1*X 2^2 - (m:ℝ)^2/2*X 0^2*X 1^2 := by
    have hz := h.normal (X 0) (X 1) (X 2)
    have hx : ![X 0,X 1,X 2] = X := by ext i; fin_cases i <;> rfl
    rw [hx] at hz
    dsimp only
    rw [s.shape,mulVec_mulVec,hu',hw']
    exact hz
  exact ⟨B,m,A,C,hdiv,hm,gram_det B S m hd ht,by exact_mod_cast he,rfl,hu,hw,⟨S,ht⟩,hn,
    D4.integral s B m A C hn⟩

end FctCubeSeven.HK

namespace FctCubeSeven.HK.D4
open Matrix Octic.Pull

/- Only integer directional derivatives are needed for the local tests.
The four evaluations in polar kill all terms except the cubic part in X.
Every directional derivative of the integral family is even. -/
private def polar (Q : V ℤ → ℤ) (X Y : V ℤ) :=
  Q (2 • X + Y) - Q (2 • X - Y) - 2*(Q (X+Y) - Q (X-Y))

private def P (m A C : ℤ) (X : V ℤ) :=
  2*A*X 0^4 + 2*C*X 1^4 + 6*X 2^4 - 12*m*X 0*X 1*X 2^2 - m^2*X 0^2*X 1^2

private def dP (m A C : ℤ) (X Y : V ℤ) :=
    (8*A*X 0^3 - 12*m*X 1*X 2^2 - 2*m^2*X 0*X 1^2)*Y 0 +
    (8*C*X 1^3 - 12*m*X 0*X 2^2 - 2*m^2*X 1*X 0^2)*Y 1 +
    (24*X 2^3 - 24*m*X 0*X 1*X 2)*Y 2

private structure Coeff where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  f : ℤ
  g : ℤ
  h : ℤ
  i : ℤ
  j : ℤ

private def Coeff.Q (q : Coeff) (X : V ℤ) :=
  let u := X 0
  let v := X 1
  let w := X 2
  2*u^3*w + 2*q.a*u*v^3 + 3*q.b*u^2*v^2 + q.c*u^2*w^2 +
  2*q.d*u*v*w^2 + 2*q.e*u*w^3 + q.f*v^4 + 2*q.g*v^3*w + q.h*v^2*w^2 +
  2*q.i*v*w^3 + q.j*w^4

private def Coeff.dQ (q : Coeff) (X Y : V ℤ) :=
  let u := X 0
  let v := X 1
  let w := X 2
  (3*u^2*w + q.a*v^3 + 3*q.b*u*v^2 + q.c*u*w^2 + q.d*v*w^2 + q.e*w^3)*Y 0 +
  (3*q.a*u*v^2 + 3*q.b*u^2*v + q.d*u*w^2 + 2*q.f*v^3 + 3*q.g*v^2*w +
    q.h*v*w^2 + q.i*w^3)*Y 1 +
  (u^3 + q.c*u^2*w + 2*q.d*u*v*w + 3*q.e*u*w^2 + q.g*v^3 + q.h*v^2*w +
    3*q.i*v*w^2 + 2*q.j*w^3)*Y 2

private def params (t c p q : ℤ) : Coeff :=
  ⟨-3*t,c,9*c^4*p,-9*c^3*p*t-6*c^3*q,9*c^8*p^2-9*c*p*t^2-6*c*q*t,
    3*c^6*p,6*c^4*p*t+7*c^4*q,-27*c^9*p^2+81*c^2*p*t^2+54*c^2*q*t,
    -36*c^7*p^2*t-15*c^7*p*q+54*p*t^3+36*q*t^2,-9*c^5*p^2*t^2-30*c^5*p*q*t-16*c^5*q^2⟩

private theorem family (t c p q : ℤ) (X : V ℤ) :
    (params t c p q).Q X = red t c (3*p) (2*q) (X 0) (X 1) (X 2) := by
  simp only [params,Coeff.Q,red]
  ring

set_option maxHeartbeats 2200000 in
private theorem polar_P (m A C : ℤ) (X Y : V ℤ) :
    polar (P m A C) X Y = 12*dP m A C X Y := by
  simp [polar,P,dP,two_smul]
  ring

set_option maxHeartbeats 4200000 in
private theorem polar_Q (q : Coeff) (X Y : V ℤ) :
    polar q.Q X Y = 24*q.dQ X Y := by
  simp [polar,Coeff.Q,Coeff.dQ,two_smul]
  ring

private theorem hom_Q (q : Coeff) (X : V ℤ) (d : ℤ) :
    q.Q (d • X) = d^4 * q.Q X := by
  simp [Coeff.Q]
  ring

private theorem hom_dQ (q : Coeff) (X Y : V ℤ) (d : ℤ) :
    q.dQ (d • X) Y = d^3 * q.dQ X Y := by
  simp [Coeff.dQ]
  ring

private structure Record (B : M ℤ) (m A C : ℤ) (q : Coeff) : Prop where
  div : m ∣ 108
  pos : 0 < m
  index : 9*B.det^2 = m^2
  product : 144*A*C = -7*m^4
  prim_u : ∃ l : V ℤ, l ⬝ᵥ Bᵀ 0 = 1
  prim_w : ∃ l : V ℤ, l ⬝ᵥ Bᵀ 1 = 1
  gram : ∃ S : M ℤ, Bᵀ * S * B = !![0,-m,0;-m,0,0;0,0,6]
  pull : ∀ X, 2 * q.Q (B *ᵥ X) = P m A C X

variable {B : M ℤ} {m A C : ℤ} {q : Coeff}

private theorem Record.deriv (h : Record B m A C q) (X Y : V ℤ) :
    4 * q.dQ (B *ᵥ X) (B *ᵥ Y) = dP m A C X Y := by
  have hp : polar (P m A C) X Y = 2 * polar q.Q (B *ᵥ X) (B *ᵥ Y) := by
    simp only [polar,← h.pull,two_smul,mulVec_add,mulVec_sub]
    ring
  rw [polar_P,polar_Q] at hp
  apply mul_left_cancel₀ (by decide : (-12:ℤ) ≠ 0)
  linear_combination hp

private theorem Record.values (h : Record B m A C q) {d : ℤ} {X Y : V ℤ}
    (he : B *ᵥ X = d • Y) :
    2*d^4 ∣ P m A C X ∧
    4*d^3 ∣ 8*A*X 0^3 - 12*m*X 1*X 2^2 - 2*m^2*X 0*X 1^2 ∧
    4*d^3 ∣ 8*C*X 1^3 - 12*m*X 0*X 2^2 - 2*m^2*X 1*X 0^2 ∧
    d^2 ∣ 6*X 2^2 - 2*m*X 0*X 1 := by
  have hv (Z : V ℤ) : 4*d^3 ∣ dP m A C X Z := by
    rw [← h.deriv,he,hom_dQ,← mul_assoc]
    exact dvd_mul_right _ _
  refine ⟨?_,?_,?_,?_⟩
  · rw [← h.pull,he,hom_Q,← mul_assoc]
    exact dvd_mul_right _ _
  · simpa [dP] using hv ![1,0,0]
  · simpa [dP] using hv ![0,1,0]
  · obtain ⟨S,hs⟩ := h.gram
    refine ⟨Y ⬝ᵥ (S *ᵥ Y),?_⟩
    have ha : X ⬝ᵥ ((Bᵀ * S * B) *ᵥ X) = d^2*(Y ⬝ᵥ (S *ᵥ Y)) := by
      rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_transpose_mulVec,he,mulVec_smul,
        smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
        dotProduct_comm (S *ᵥ Y) Y]
      ring
    rw [hs] at ha
    rw [← ha]
    simp [mulVec,dotProduct,Fin.sum_univ_three]
    ring

private theorem syzygy (B : M ℤ) (l : V ℤ) (hl : l ⬝ᵥ Bᵀ 1 = 1) :
    B *ᵥ ![0,-(l ⬝ᵥ Bᵀ 2),1] = exterior (B.adjugate 0) l := by
  ext i
  rw [adjugate_fin_three]
  fin_cases i <;> simp [mulVec,dotProduct,exterior,Fin.sum_univ_three] at hl ⊢
  · linear_combination (-(B 0 2))*hl
  · linear_combination (-(B 1 2))*hl
  · linear_combination (-(B 2 2))*hl

private theorem kol (B : M ℤ) (l X : V ℤ) (hl : l ⬝ᵥ Bᵀ 0 = 1) :
    l ⬝ᵥ (B *ᵥ X) = X 0 + (l ⬝ᵥ Bᵀ 1)*X 1 + (l ⬝ᵥ Bᵀ 2)*X 2 := by
  simp [mulVec,dotProduct,Fin.sum_univ_three] at hl ⊢
  linear_combination (X 0)*hl

private theorem Record.primitive_kernel (h : Record B m A C q)
    (p d : ℤ) (hp : Prime p) (pd : p ∣ d) (hd : d ∣ B.det)
    (he : p^2 ∣ 2*m) (hn : ¬ p^2 ∣ 6) :
    ∃ X Y : V ℤ, B *ᵥ X = d • Y ∧ ¬ p ∣ X 0 ∧ ¬ p ∣ X 1 ∧ p ∣ X 2 := by
  have hz {X Y : V ℤ} (hh : B *ᵥ X = p • Y) : p ∣ X 2 := by
    have hu : p^2 ∣ 6*X 2^2 := by
      have ha := (h.values hh).2.2.2
      simpa only [sub_add_cancel] using dvd_add ha ((he.mul_right (X 0)).mul_right (X 1))
    by_contra h0
    have hc : IsCoprime (p^2) (X 2^2) := (hp.coprime_iff_not_dvd.mpr h0).pow_left.pow_right
    exact hn (hc.dvd_of_dvd_mul_right hu)
  have hj : ∃ j : Fin 3, ¬ p ∣ B.adjugate 0 j := by
    by_contra! hc
    obtain ⟨l,hl⟩ := h.prim_w
    choose r hr using hc
    have ha : B.adjugate 0 = p • r := funext hr
    have hb := syzygy B l hl
    rw [ha] at hb
    have hw : exterior (p • r) l = p • exterior r l := by
      ext i
      fin_cases i <;> simp [exterior] <;> ring
    rw [hw] at hb
    have hu : p ∣ (1:ℤ) := hz hb
    exact hp.not_isUnit (isUnit_of_dvd_one hu)
  obtain ⟨j,hj⟩ := hj
  obtain ⟨k,hk⟩ := hd
  obtain ⟨t,ht⟩ := pd
  let e : V ℤ := Pi.single j 1
  let X := B.adjugate *ᵥ e
  have hX : B *ᵥ X = d • (k • e) := by
    unfold X
    rw [mulVec_mulVec,mul_adjugate,smul_mulVec,one_mulVec,hk,smul_smul]
  have h0 : ¬ p ∣ X 0 := by
    simpa [X,e,mulVec,dotProduct,Pi.single_apply] using hj
  have h2 : p ∣ X 2 := by
    rw [ht,← smul_smul] at hX
    exact hz hX
  refine ⟨X,k • e,hX,h0,?_,h2⟩
  intro h1
  obtain ⟨l,hl⟩ := h.prim_u
  have ha : p ∣ l ⬝ᵥ (B *ᵥ X) := by
    rw [hX,dotProduct_smul,smul_eq_mul]
    exact (show p ∣ d from ⟨t,ht⟩).mul_right _
  rw [kol B l X hl] at ha
  have hh := dvd_sub ha (h2.mul_left (l ⬝ᵥ Bᵀ 2))
  rw [add_sub_cancel_right] at hh
  exact h0 (by simpa using dvd_sub hh (h1.mul_left (l ⬝ᵥ Bᵀ 1)))

private theorem c3 : Prime (3:ℤ) := by norm_num

private theorem cancel3 {a b : ℤ} (ha : ¬ 3 ∣ a) (hab : 3 ∣ a*b) : 3 ∣ b :=
  (c3.coprime_iff_not_dvd.mpr ha).dvd_of_dvd_mul_left hab

private theorem Record.even (h : Record B m A C q) : 2 ∣ m := by
  have hp : Prime (2:ℤ) := by norm_num
  apply hp.dvd_of_dvd_pow (n := 4)
  apply (hp.coprime_iff_not_dvd.mpr (by decide : ¬ (2:ℤ) ∣ 7)).dvd_of_dvd_mul_left
  refine ⟨-72*A*C,?_⟩
  linear_combination h.product

private theorem Record.index_sign (h : Record B m A C q) :
    3*B.det = m ∨ 3*B.det = -m := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  linear_combination h.index

private theorem center (k A C : ℤ) (X Y : V ℤ)
    (hc : 3 ∣ A*C) (h : P (3*k) A C X = 0) : 3 ∣ dP (3*k) A C X Y := by
  have hs : 3 ∣ A*X 0^4+C*X 1^4 := by
    apply cancel3 (by decide : ¬ (3:ℤ) ∣ 2)
    refine ⟨-2*X 2^4+12*k*X 0*X 1*X 2^2+3*k^2*X 0^2*X 1^2,?_⟩
    unfold P at h
    linear_combination h
  have hu : 3 ∣ A*X 0^4 ∧ 3 ∣ C*X 1^4 := by
    rcases c3.dvd_or_dvd hc with ha|hc
    · exact ⟨ha.mul_right _,by have hz := dvd_sub hs (ha.mul_right (X 0^4)); rw [add_sub_cancel_left] at hz; exact hz⟩
    · exact ⟨by have hz := dvd_sub hs (hc.mul_right (X 1^4)); rw [add_sub_cancel_right] at hz; exact hz,hc.mul_right _⟩
  have lower (u x : ℤ) (hp : 3 ∣ u*x^4) : 3 ∣ u*x^3 := by
    rcases c3.dvd_or_dvd hp with hv|hv
    · exact hv.mul_right _
    · obtain ⟨t,ht⟩ := c3.dvd_of_dvd_pow hv
      refine ⟨u*t*x^2,?_⟩
      linear_combination u*x^2*ht
  obtain ⟨i,hi⟩ := lower _ _ hu.1
  obtain ⟨j,hj⟩ := lower _ _ hu.2
  refine ⟨(8*i - 12*k*X 1*X 2^2 - 6*k^2*X 0*X 1^2)*Y 0 +
    (8*j - 12*k*X 0*X 2^2 - 6*k^2*X 1*X 0^2)*Y 1 +
    (8*X 2^3 - 24*k*X 0*X 1*X 2)*Y 2,?_⟩
  unfold dP
  linear_combination 8*Y 0*hi + 8*Y 1*hj

private theorem Record.nine (h : Record B m A C q) : 9 ∣ m := by
  have hm : 3 ∣ m := by rcases h.index_sign with hs|hs <;> omega
  obtain ⟨k,hk⟩ := hm
  have ht := h.product
  rw [hk] at ht
  have hc : 3 ∣ A*C := by
    refine ⟨-5*A*C-21*k^4,?_⟩
    apply mul_left_cancel₀ (by decide : (9:ℤ) ≠ 0)
    linear_combination ht
  let X := B.adjugate *ᵥ ![1,0,0]
  let Y := B.adjugate *ᵥ ![0,0,1]
  have hx : B *ᵥ X = B.det • (![1,0,0] : V ℤ) := by
    rw [show B *ᵥ X = (B * B.adjugate) *ᵥ ![1,0,0] from mulVec_mulVec _ _ _,
      mul_adjugate,smul_mulVec,one_mulVec]
  have hy : B *ᵥ Y = B.det • (![0,0,1] : V ℤ) := by
    rw [show B *ᵥ Y = (B * B.adjugate) *ᵥ ![0,0,1] from mulVec_mulVec _ _ _,
      mul_adjugate,smul_mulVec,one_mulVec]
  have h0 := (h.pull X).symm
  rw [hx,hk] at h0
  have h1 : P (3*k) A C X = 0 := by rw [h0]; simp [Coeff.Q]
  have h2 : 4 * B.det^4 = dP (3*k) A C X Y := by
    have he := h.deriv X Y
    rw [hx,hy,hk] at he
    rw [← he]
    simp [Coeff.dQ]
    ring
  have h3 := center k A C X Y hc h1
  rw [← h2] at h3
  have hd : 3 ∣ B.det := c3.dvd_of_dvd_pow (cancel3 (by decide : ¬ (3:ℤ) ∣ 4) h3)
  rcases h.index_sign with he|he <;> omega

private theorem derivative_three {d x y z a m : ℤ}
    (hd : d = 3 ∨ d = 9) (h1 : d^2 ∣ 3*m) (h2 : d^3 ∣ m^2)
    (hx : ¬ 3 ∣ x) (hz : 3 ∣ z)
    (hv : 4*d^3 ∣ 8*a*x^3 - 12*m*y*z^2 - 2*m^2*x*y^2) : d^3 ∣ a := by
  have hd' : IsCoprime d (8*x^3) := by
    have hc : IsCoprime (3:ℤ) (8*x^3) :=
      (c3.coprime_iff_not_dvd.mpr (by decide : ¬ (3:ℤ) ∣ 8)).mul_right
        (c3.coprime_iff_not_dvd.mpr hx).pow_right
    rcases hd with rfl|rfl
    · exact hc
    · exact (show IsCoprime ((3:ℤ)^2) _ from hc.pow_left)
  have hw : d ∣ z^2 := by
    apply dvd_trans _ (pow_dvd_pow_of_dvd hz 2)
    rcases hd with rfl|rfl <;> decide
  obtain ⟨u,hu⟩ := h1
  obtain ⟨v,hv'⟩ := h2
  obtain ⟨w,hw⟩ := hw
  obtain ⟨t,ht⟩ := hv
  apply (show IsCoprime (d^3) _ from hd'.pow_left).dvd_of_dvd_mul_left
  refine ⟨4*t + 4*u*y*w + 2*v*x*y^2,?_⟩
  linear_combination ht + 4*y*z^2*hu + 4*d^2*u*y*hw + 2*x*y^2*hv'

private theorem Record.three (h : Record B m A C q) :
    (m = 18 ∨ m = 36) ∧ 27 ∣ A ∧ 27 ∣ C := by
  have hm := h.nine
  have hv : m = 18 ∨ m = 36 ∨ m = 54 ∨ m = 108 := by
    have h1 := h.even
    have h2 := h.pos
    have h3 := Int.le_of_dvd (by decide : (0:ℤ) < 108) h.div
    have h4 : m ≠ 72 := by
      intro he
      have hp := h.div
      rw [he] at hp
      exact (by decide : ¬ (72:ℤ) ∣ 108) hp
    have h5 : m ≠ 90 := by
      intro he
      have hp := h.div
      rw [he] at hp
      exact (by decide : ¬ (90:ℤ) ∣ 108) hp
    omega
  have hd (d : ℤ) (h0 : d = 3 ∨ d = 9) (h1 : d^2 ∣ 3*m) (h2 : d^3 ∣ m^2)
      (hd : d ∣ B.det) : d^3 ∣ A ∧ d^3 ∣ C := by
    obtain ⟨X,Y,he,hx,hy,hz⟩ := h.primitive_kernel 3 d c3
      (by rcases h0 with rfl|rfl <;> decide) hd (by norm_num; omega) (by decide)
    have ht := (h.values he).2
    exact ⟨derivative_three h0 h1 h2 hx hz ht.1,derivative_three h0 h1 h2 hy hz ht.2.1⟩
  have ht : m = 18 ∨ m = 36 := by
    by_contra hn
    have he : m = 54 ∨ m = 108 := by omega
    obtain ⟨ha,hc⟩ := hd 9 (Or.inr rfl) (by rcases he with rfl|rfl <;> decide)
      (by rcases he with rfl|rfl <;> decide) (by rcases h.index_sign with hs|hs <;> omega)
    have hp : (144*9^3*9^3 : ℤ) ∣ -7*m^4 := by
      rw [← h.product]
      exact mul_dvd_mul (mul_dvd_mul (dvd_refl _) ha) hc
    rcases he with rfl|rfl <;> norm_num at hp
  refine ⟨ht,?_⟩
  exact hd 3 (Or.inl rfl) (by rcases ht with rfl|rfl <;> decide)
    (by rcases ht with rfl|rfl <;> decide) (by rcases h.index_sign with hs|hs <;> omega)

/- At two the mixed Gram entry determines the denominator.
Changing a kernel lift by a multiple of that denominator keeps
all three directional divisibilities, so only eight small lifts
and the four signed factors of seven need to be considered. -/
private theorem signed_seven (a c : ℤ) (h : a*c = -7) :
    (a = -1 ∧ c = 7) ∨ (a = 7 ∧ c = -1) ∨
    (a = 1 ∧ c = -7) ∨ (a = -7 ∧ c = 1) := by
  have hu : a.natAbs ∣ 7 := by
    refine ⟨c.natAbs,?_⟩
    rw [← Int.natAbs_mul,h]
    rfl
  have he := (Nat.dvd_prime (by decide : Nat.Prime 7)).mp hu
  have ha : a = -1 ∨ a = 7 ∨ a = 1 ∨ a = -7 := by omega
  rcases ha with rfl | rfl | rfl | rfl <;> omega

private theorem shift_kernel (d : ℤ) (X Y Z : V ℤ)
    (he : B *ᵥ X = d • Y) (hh : ∀ i, d ∣ X i - Z i) :
    ∃ W : V ℤ, B *ᵥ Z = d • W := by
  choose D hD using hh
  have hu : X-Z = d • D := funext hD
  refine ⟨Y - B *ᵥ D,?_⟩
  rw [← sub_sub_cancel X Z,hu,mulVec_sub,mulVec_smul,he,smul_sub]

private theorem Record.twice (h : Record B 18 A C q) (ha : 27 ∣ A) (hc : 27 ∣ C) :
    (A = -27 ∧ C = 189) ∨ (A = 189 ∧ C = -27) := by
  have hd : 2 ∣ B.det := by
    have he := h.index
    have hp : (B.det-6)*(B.det+6)=0 := by linarith only [he]
    rcases mul_eq_zero.mp hp with ht | ht <;> omega
  obtain ⟨X,Y,he,hx,hy,hz⟩ := h.primitive_kernel 2 2 (by norm_num)
    (by decide) hd (by decide) (by decide)
  obtain ⟨W,hW⟩ := shift_kernel 2 X Y ![1,1,0] he
    (by
      intro i
      fin_cases i
      · change (2:ℤ) ∣ X 0 - 1
        omega
      · change (2:ℤ) ∣ X 1 - 1
        omega
      · change (2:ℤ) ∣ X 2 - 0
        omega)
  have hdX := (h.values hW).2.1
  norm_num at hdX
  obtain ⟨a,rfl⟩ := ha
  obtain ⟨c,rfl⟩ := hc
  have hs : a*c = -7 := by linarith only [h.product]
  rcases signed_seven a c hs with h' | h' | h' | h' <;> omega

private theorem odd_mod_four (x : ℤ) (hx : ¬ 2 ∣ x) :
    ∃ t : ℤ, (t = 1 ∨ t = -1) ∧ 4 ∣ x - t := by
  by_cases h : 4 ∣ x - 1
  · exact ⟨1,Or.inl rfl,h⟩
  · exact ⟨-1,Or.inr rfl,by omega⟩

set_option maxHeartbeats 1000000 in
private theorem Record.fourfold (h : Record B 36 A C q) (ha : 27 ∣ A) (hc : 27 ∣ C) :
    False := by
  have hd : 4 ∣ B.det := by
    have he := h.index
    have hp : (B.det-12)*(B.det+12)=0 := by linarith only [he]
    rcases mul_eq_zero.mp hp with ht | ht <;> omega
  obtain ⟨X,Y,he,hx,hy,hz⟩ := h.primitive_kernel 2 4 (by norm_num)
    (by decide) hd (by decide) (by decide)
  obtain ⟨x,ex,dx⟩ := odd_mod_four _ hx
  obtain ⟨y,ey,dy⟩ := odd_mod_four _ hy
  obtain ⟨z,ez,dz⟩ : ∃ z : ℤ, (z = 0 ∨ z = 2) ∧ 4 ∣ X 2 - z := by
    by_cases hh : 4 ∣ X 2
    · exact ⟨0,Or.inl rfl,by omega⟩
    · exact ⟨2,Or.inr rfl,by omega⟩
  obtain ⟨W,hW⟩ := shift_kernel 4 X Y ![x,y,z] he (by
    intro i
    fin_cases i
    · exact dx
    · exact dy
    · exact dz)
  obtain ⟨hp,hdx,hdy,hs⟩ := h.values hW
  obtain ⟨a,rfl⟩ := ha
  obtain ⟨c,rfl⟩ := hc
  have h4 : 4 ∣ a ∧ 4 ∣ c := by
    rcases ex with rfl | rfl <;> rcases ey with rfl | rfl <;> rcases ez with rfl | rfl <;>
      norm_num at hdx hdy <;> omega
  obtain ⟨⟨aa,rfl⟩,⟨cc,rfl⟩⟩ := h4
  have h7 : aa*cc = -7 := by linarith only [h.product]
  have ha' : aa + cc = 6 ∨ aa + cc = -6 := by
    rcases signed_seven aa cc h7 with h' | h' | h' | h' <;> omega
  rcases ex with rfl | rfl <;> rcases ey with rfl | rfl <;> rcases ez with rfl | rfl <;>
    norm_num [P] at hp hs <;> omega

private theorem Record.two (h : Record B m A C q) :
    m = 18 ∧ ((A = -27 ∧ C = 189) ∨ (A = 189 ∧ C = -27)) := by
  obtain ⟨hm,ha,hc⟩ := h.three
  rcases hm with rfl | rfl
  · exact ⟨rfl,h.twice ha hc⟩
  · exact (h.fourfold ha hc).elim



theorem unique_form {a b c : ℤ} (s : Candidate a b c) (B : M ℤ) (m A C : ℤ)
    (hd : m ∣ 108) (hp : 0 < m) (hi : 9*B.det^2 = m^2) (hm : 144*A*C = -7*m^4)
    (hu : ∃ l : V ℤ, l ⬝ᵥ Bᵀ 0 = 1) (hw : ∃ l : V ℤ, l ⬝ᵥ Bᵀ 1 = 1)
    (hg : ∃ S : M ℤ, Bᵀ * S * B = !![0,-m,0;-m,0,0;0,0,6])
    (he : ∀ X : V ℤ, let Y := B *ᵥ X
        2 * red s.t c (3*s.p) (2*s.q) (Y 0) (Y 1) (Y 2) =
          2*A*X 0^4 + 2*C*X 1^4 + 6*X 2^4 - 12*m*X 0*X 1*X 2^2 - m^2*X 0^2*X 1^2) :
    m = 18 ∧ ((A = -27 ∧ C = 189) ∨ (A = 189 ∧ C = -27)) := by
  have h : Record B m A C (params s.t c s.p s.q) := by
    refine ⟨hd,hp,hi,hm,hu,hw,hg,fun X => ?_⟩
    rw [family]
    exact he X
  exact h.two

private theorem mapped (B : M ℤ) (r : V ℚ) :
    B.map (Int.castRingHom ℝ) *ᵥ incl r = (incl (B.map (Int.castRingHom ℚ) *ᵥ r) : V ℝ) := by
  ext i
  simp [incl,mulVec,dotProduct,Fin.sum_univ_three]

private def shift (e : Bool) : M ℚ :=
  if e then !![1/3,1/6,0;0,1/6,0;0,0,1] else !![0,1/6,0;1/3,1/6,0;0,0,1]

private theorem shift_det (e : Bool) : (shift e).det ≠ 0 := by
  cases e <;> norm_num [shift,det_fin_three]

private theorem shift_form (e : Bool) (r : V ℚ) :
    let X := shift e *ᵥ r
    (if e then -27 else 189)*X 0^4 + (if e then 189 else -27)*X 1^4 + 3*X 2^4 -
      6*18*X 0*X 1*X 2^2 - 18^2/2*X 0^2*X 1^2 = (-1/3)*fi 5 r := by
  cases e <;> simp [shift,mulVec,dotProduct,Fin.sum_univ_three,fi,Quartic] <;> ring

end FctCubeSeven.HK.D4

namespace FctCubeSeven.HK
open Matrix Octic.Pull D4

theorem Candidate.identify6_d4 {a b c : ℤ} (s : Candidate a b c) (hs : Signed a b c)
    (hf : s.f = 3) (hg : s.g = 54) (hh : s.h = 26244) :
    ∃ C : M ℚ, C.det ≠ 0 ∧ ∀ r : V ℚ, let u := C *ᵥ r
      red (s.t:ℚ) c (3*s.p) (2*s.q) (u 0) (u 1) (u 2) =
        (-1/3)*fi 5 r := by
  obtain ⟨B,m,A,C,hd,hp,hi,hm,_,hu,hw,hG,hr,he⟩ := s.d4_normal hs hf hg hh
  obtain ⟨rfl,hfactors⟩ := unique_form s B m A C hd hp hi hm hu hw hG he
  obtain ⟨e,ha,hc⟩ : ∃ e : Bool,
      A = (if e then -27 else 189) ∧ C = (if e then 189 else -27) := by
    rcases hfactors with h|h
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩
  have hn : B.det ≠ 0 := by intro hz; rw [hz] at hi; norm_num at hi
  have hdq : (B.map (Int.castRingHom ℚ)).det ≠ 0 := by
    have hd' : (B.map (Int.castRingHom ℚ)).det = (B.det:ℚ) :=
      ((Int.castRingHom ℚ).map_det B).symm
    rw [hd']
    exact_mod_cast hn
  have hq (X : V ℚ) : let Y := B.map (Int.castRingHom ℚ) *ᵥ X
      red (s.t:ℚ) c (3*s.p) (2*s.q) (Y 0) (Y 1) (Y 2) =
        A*X 0^4 + C*X 1^4 + 3*X 2^4 - 6*18*X 0*X 1*X 2^2 - (18:ℚ)^2/2*X 0^2*X 1^2 := by
    have hv := hr (incl X)
    dsimp only at hv ⊢
    rw [mapped] at hv
    apply Rat.cast_injective (α := ℝ)
    simpa [red,incl] using hv
  refine ⟨B.map (Int.castRingHom ℚ) * D4.shift e,?_,fun r => ?_⟩
  · rw [det_mul]
    exact mul_ne_zero hdq (shift_det e)
  dsimp only
  have ht := hq (D4.shift e *ᵥ r)
  dsimp only at ht
  rw [← mulVec_mulVec,ht,ha,hc]
  cases e
  · simpa using shift_form false r
  · simpa using shift_form true r

end FctCubeSeven.HK

/-!
A rational lattice with determinant fifty-six has an integral
vector primitive at seven whose image is divisible by seven.
Using the known integral column, a single translated vector then
excludes a mirror form. The certificate uses just two chart values.
Source of the quartic invariant: Poonen, Schaefer and Stoll, section 7.
-/
namespace FctCubeSeven.HK.Grid
open Matrix Octic.Pull

def rational (v : V ℤ) : V ℚ := fun i => (v i : ℚ)

def integral (B : M ℤ) : M ℚ := B.map (Int.castRingHom ℚ)

private theorem start (A : M ℚ) (ha : A.det ≠ 0) :
    ∃ n : ℕ, ∃ m : ℤ, ∃ B : M ℤ,
      m ≠ 0 ∧ A * integral B = (m:ℚ) • (1 : M ℚ) ∧ m.natAbs = n := by
  obtain ⟨b,h⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors ℤ) (fun ij : Fin 3 × Fin 3 => A⁻¹ ij.1 ij.2)
  have he (i j : Fin 3) : ∃ v : ℤ, (v:ℚ) = (b.val:ℚ) * (A⁻¹ i j) := by
    obtain ⟨u,hu⟩ := h (i,j)
    refine ⟨u,?_⟩
    rw [Algebra.smul_def] at hu
    exact hu
  choose f hf using he
  let B : M ℤ := Matrix.of f
  have hm : integral B = (b.val:ℚ) • A⁻¹ := by
    ext i j
    exact hf i j
  refine ⟨b.val.natAbs,b.val,B,nonZeroDivisors.ne_zero b.property,?_,rfl⟩
  rw [hm,Matrix.mul_smul,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha)]

private theorem multiple (A : M ℚ) (ha : A.det = -56) (B : M ℤ) (m : ℤ)
    (h : A * integral B = (m:ℚ) • (1 : M ℚ)) : (7:ℤ) ∣ m := by
  have hd := congrArg Matrix.det h
  have hb : (integral B).det = (B.det:ℚ) := (Int.castRingHom ℚ).map_det B |>.symm
  rw [det_mul,ha,hb,det_smul,det_one,Fintype.card_fin,mul_one] at hd
  have hi : -56 * B.det = m^3 := by exact_mod_cast hd
  have ht : ((m:ZMod 7))^3 = 0 := by
    rw [←Int.cast_pow,←hi,Int.cast_mul,Int.cast_neg,Int.cast_ofNat]
    rw [show -(56:ZMod 7) = 0 by decide,zero_mul]
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp (eq_zero_of_pow_eq_zero ht)

theorem common (A : M ℚ) (ha : A.det ≠ 0) :
    ∃ m : ℤ, ∃ B : M ℤ, m ≠ 0 ∧ A * integral B = (m:ℚ) • (1 : M ℚ) ∧
      ∀ p : ℕ, p.Prime → (p:ℤ) ∣ m → ∃ i j, (B i j : ZMod p) ≠ 0 := by
  classical
  have hs := start A ha
  obtain ⟨m,B,hm,h,hn⟩ := Nat.find_spec hs
  refine ⟨m,B,hm,h,?_⟩
  rintro p hp ⟨q,hq⟩
  by_contra! h0
  have hv (i j : Fin 3) : ∃ k : ℤ, B i j = (p:ℤ)*k :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (h0 i j)
  choose f hf using hv
  let C : M ℤ := Matrix.of f
  have hb : integral B = (p:ℚ) • integral C := by
    ext i j
    change (B i j:ℚ) = (p:ℚ) * (f i j:ℚ)
    rw [hf,Int.cast_mul,Int.cast_natCast]
  have he : A * integral C = (q:ℚ) • (1 : M ℚ) := by
    rw [hb,Matrix.mul_smul,hq,Int.cast_mul,Int.cast_natCast,mul_smul] at h
    exact smul_right_injective _ (Nat.cast_ne_zero.mpr hp.ne_zero : (p:ℚ) ≠ 0) h
  have hq0 : q ≠ 0 := by intro hz; rw [hz,mul_zero] at hq; exact hm hq
  have he' : Nat.find hs ≤ q.natAbs := Nat.find_min' hs ⟨q,C,hq0,he,rfl⟩
  rw [hq,Int.natAbs_mul,Int.natAbs_natCast] at hn
  rw [←hn] at he'
  have hlt := Nat.mul_lt_mul_of_pos_right hp.one_lt (Int.natAbs_pos.mpr hq0)
  rw [one_mul] at hlt
  exact (not_lt_of_ge he') hlt

theorem witness (A : M ℚ) (ha : A.det = -56) :
    ∃ u v : V ℤ, (∃ i, (u i : ZMod 7) ≠ 0) ∧
      A *ᵥ rational u = (7:ℚ) • rational v := by
  obtain ⟨m,B,_,h,hB⟩ := common A (by rw [ha]; norm_num)
  have h7 := multiple A ha B m h
  obtain ⟨i,j,hij⟩ := hB 7 (by decide) h7
  obtain ⟨q,hq⟩ := h7

  let e : V ℤ := Pi.single j q
  refine ⟨B.col j,e,⟨i,hij⟩,?_⟩
  change A *ᵥ (integral B).col j = _
  rw [←mulVec_single_one,mulVec_mulVec,h,smul_mulVec,one_mulVec,hq]
  ext k
  simp [rational,e,Pi.single_apply]

def shape {k : Type} [CommRing k] (x y z : k) :=
  -206928*x^4 - 6624*x^3*y - 1944*x^2*y^2 - 4536*x^2*z^2 -
  88*x*y^3 + 2520*x*y*z^2 + 3*y^4 + 42*y^2*z^2 + 147*z^4

private def up {k : Type} [CommRing k] (x y z : k) :=
  -4096*x^4 - 1344*x^2*y^2 - 192*x^2*z^2 - 784*x*y^3 + 336*x*y*z^2 +
  147*y^4 + 42*y^2*z^2 + 3*z^4

private def dif {k : Type} [CommRing k] (x y z : k) :=
  -384*x^2*y - 192*x^2 - 336*x*y^2 - 336*x*y + 48*x*z^2 - 112*x +
  84*y^3 + 126*y^2 + 12*y*z^2 + 84*y + 6*z^2 + 21

private theorem step1 (x y z : ℤ) :
    shape x (-2*x+7*y) z = 49 * up x y z := by unfold shape up; ring

private theorem step2 (x y z : ℤ) :
    up x (y+1) z - up x y z = 7 * dif x y z := by unfold up dif; ring

theorem obstruction (x y z : ℤ) (h : (2401:ℤ) ∣ shape x y z)
    (h' : (2401:ℤ) ∣ shape x (y+7) z) :
    (x:ZMod 7) = 0 ∧ (y:ZMod 7) = 0 ∧ (z:ZMod 7) = 0 := by
  have h1 : shape (x:ZMod 7) y z = 0 := by
    obtain ⟨u,hu⟩ := h
    have hc := congrArg (Int.castRingHom (ZMod 7)) hu
    simpa [shape,show (2401:ZMod 7)=0 by decide] using hc
  have h2 : ∀ a b c : ZMod 7, shape a b c = 0 → b+2*a=0 := by decide +kernel
  have h3 := h2 _ _ _ h1
  obtain ⟨t,ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (y+2*x) 7).mp
    (by push_cast; exact h3)
  change y+2*x=7*t at ht
  rw [show y= -2*x+7*t by omega,step1] at h
  rw [show y+7= -2*x+7*(t+1) by omega,step1] at h'
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := h'
  have h4 : (7:ℤ) ∣ up x t z := ⟨7*u, by omega⟩
  have h5 : (7:ℤ) ∣ dif x t z := by
    have hd := step2 x t z
    exact ⟨v-u, by omega⟩
  have h6 : up (x:ZMod 7) t z = 0 := by
    simpa [up] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr h4
  have h7 : dif (x:ZMod 7) t z = 0 := by
    simpa [dif] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr h5
  have h8 : ∀ a b c : ZMod 7, up a b c = 0 → dif a b c = 0 → a = 0 ∧ c = 0 := by
    decide +kernel
  obtain ⟨hx,hz⟩ := h8 _ _ _ h6 h7
  rw [hx,mul_zero,add_zero] at h3
  exact ⟨hx,h3,hz⟩

end FctCubeSeven.HK.Grid

/-!
Two nonzero branches of the mirror yield quartics that cannot
have a rational marked point. Their obstruction already occurs
over the prime eleven, after taking out a forced linear factor
twice in the value of the quartic.
Source of the invariant quotient: Poonen, Schaefer and Stoll,
section 7. The two congruence obstructions are direct calculations.
-/
namespace FctCubeSeven.HK
open Matrix Octic.Pull

namespace Mirror

private def first_form {k : Type} [CommRing k] (e x y z : k) :=
  -2420173*x^4 + 252*x^3*y - 5790*x^2*y^2 + 52206*e*x^2*z^2 -
  100*x*y^3 - 14388*e*x*y*z^2 + 3*y^4 - 66*e*y^2*z^2 + 1452*z^4

private theorem clear_eleven (e x y z : ℤ) (he : e = 1 ∨ e = -1)
    (hp : PrimitiveRep x y z) (hf : first_form e x y z = 0) : False := by
  unfold first_form at hf
  have h1 : (11:ℤ) ∣ 3*(y-x)^4 := by
    refine ⟨220016*x^4-24*x^3*y+528*x^2*y^2-4746*e*x^2*z^2+
      8*x*y^3+1308*e*x*y*z^2+6*e*y^2*z^2-132*z^4,?_⟩
    linear_combination hf
  have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mpr h1
  push_cast at h2
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hy : (y:ZMod 11) = x := by
    have h3 := (mul_eq_zero.mp h2).resolve_left (by decide)
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero h3)
  obtain ⟨m,hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (y-x) 11).mp
    (by rw [Int.cast_sub,hy,sub_self])
  change y-x=11*m at hm
  rw [show y=x+11*m by omega] at hf
  have h3 : (11:ℤ) ∣ 5*x^4+4*e*x^2*z^2+z^4 := by
    refine ⟨1823*x^4+96*x^3*m+552*x^2*m^2-28*e*x^2*z^2+
      88*x*m^3+120*e*x*m*z^2-33*m^4+6*e*m^2*z^2-z^4,?_⟩
    apply mul_left_cancel₀ (show (121:ℤ) ≠ 0 by decide)
    linear_combination hf
  have h4 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mpr h3
  push_cast at h4
  have h5 : ∀ a b : ZMod 11, 5*a^4+4*(e:ZMod 11)*a^2*b^2+b^4=0 → a=0 ∧ b=0 := by
    rcases he with rfl | rfl <;> norm_num <;> decide +kernel
  obtain ⟨ha,hb⟩ := h5 _ _ h4
  rcases hp 11 (by decide) with h | h | h
  · exact h ha
  · exact h (hy.trans ha)
  · exact h hb

private theorem no_eleven (e : ℤ) (he : e = 1 ∨ e = -1)
    (x y z : ℚ) (hn : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0)
    (hf : first_form (e:ℚ) x y z = 0) : False := by
  obtain ⟨a,b,c,t,ht,rfl,rfl,rfl,hp⟩ := primitive_rep hn
  apply clear_eleven e a b c he hp
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_zero]
  apply mul_left_cancel₀ (pow_ne_zero 4 ht)
  unfold first_form at hf ⊢
  push_cast
  linear_combination hf

end Mirror

variable {a b c : ℤ}

theorem Candidate.mirror_point (s : Candidate a b c)
    (ht : relation s.f s.g s.h = 0) (hc : 648*(4*s.g)^3-36*s.f*(2304*s.h) ≠ 0) :
    ∃ x y z : ℚ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
      Mirror.full (432:ℚ) s.f (4*s.g) (2304*s.h) x y z = 0 := by
  obtain ⟨P,hP,hR⟩ := s.mirror_general ht hc
  let r : V ℚ := P⁻¹ *ᵥ ![1,0,0]
  have he : P *ᵥ r = ![1,0,0] := by
    unfold r
    rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hP),one_mulVec]
  refine ⟨r 0,r 1,r 2,?_,?_⟩
  · by_contra! h
    have hr : r = 0 := by
      ext i
      fin_cases i
      · exact h.1
      · exact h.2.1
      · exact h.2.2
    have h1 := congrFun he 0
    simp [hr] at h1
  · have hu := hR r
    dsimp only at hu
    rw [←hu,he]
    simp [red]

theorem Candidate.excludes_ten (s : Candidate a b c) (hf : s.f = 3)
    (he : (s.g = -10 ∧ s.h = 772) ∨ (s.g = 10 ∧ s.h = -772)) : False := by
  have ht : relation s.f s.g s.h = 0 := by
    rcases he with ⟨hg,hh⟩ | ⟨hg,hh⟩ <;> rw [hf,hg,hh] <;> decide
  have hc : 648*(4*s.g)^3-36*s.f*(2304*s.h) ≠ 0 := by
    rcases he with ⟨hg,hh⟩ | ⟨hg,hh⟩ <;> rw [hf,hg,hh] <;> decide
  obtain ⟨x,y,z,hn,hu⟩ := s.mirror_point ht hc
  have hn' : 1728*x ≠ 0 ∨ y ≠ 0 ∨ 768*z ≠ 0 := by simpa using hn
  rcases he with ⟨hg,hh⟩|⟨hg,hh⟩
  · apply Mirror.no_eleven 1 (.inl rfl) _ _ _ hn'
    rw [hf,hg,hh] at hu
    unfold Mirror.full at hu
    unfold Mirror.first_form
    push_cast at hu ⊢
    linear_combination hu
  · apply Mirror.no_eleven (-1) (.inr rfl) _ _ _ hn'
    rw [hf,hg,hh] at hu
    unfold Mirror.full at hu
    unfold Mirror.first_form
    push_cast at hu ⊢
    linear_combination hu


namespace Grid

private def shrink : M ℚ :=
  !![1/12096,0,0;5/7,1,0;0,0,1/2688]

private theorem eval_shrink (r : V ℚ) :
    let u := shrink *ᵥ r
    Mirror.full (432:ℚ) 3 (4*26) (2304*(-4388)) (u 0) (u 1) (u 2) =
      shape (r 0) (r 1) (r 2) := by
  simp [shrink,mulVec,dotProduct,Fin.sum_univ_three,Mirror.full,shape]
  ring

private theorem divisible {a b c : ℤ} (s : Candidate a b c) (A : M ℚ)
    (hA : ∀ r : V ℚ, let w := A *ᵥ r
      red (s.t:ℚ) c (3*s.p) (2*s.q) (w 0) (w 1) (w 2) = shape (r 0) (r 1) (r 2))
    (u v : V ℤ) (he : A *ᵥ rational u = (7:ℚ) • rational v) :
    (2401:ℤ) ∣ shape (u 0) (u 1) (u 2) := by
  refine ⟨red s.t c (3*s.p) (2*s.q) (v 0) (v 1) (v 2),?_⟩
  have h := hA (rational u)
  change red (s.t:ℚ) c (3*s.p) (2*s.q) ((A *ᵥ rational u) 0)
    ((A *ᵥ rational u) 1) ((A *ᵥ rational u) 2) = _ at h
  rw [he] at h
  apply Int.cast_injective (α := ℚ)
  simp only [rational,Pi.smul_apply,smul_eq_mul,shape,red] at h ⊢
  push_cast at h ⊢
  linear_combination -h

theorem reject {a b c : ℤ} (s : Candidate a b c) (A : M ℚ)
    (ha : A.det = -56) (hc : A.col 1 = rational s.v)
    (hA : ∀ r : V ℚ, let w := A *ᵥ r
      red (s.t:ℚ) c (3*s.p) (2*s.q) (w 0) (w 1) (w 2) = shape (r 0) (r 1) (r 2)) : False := by
  obtain ⟨u,v,⟨j,hj⟩,he⟩ := witness A ha
  have h1 := divisible s A hA u v he
  let u' : V ℤ := ![u 0,u 1+7,u 2]
  have hu : rational u' = rational u + (7:ℚ) • (Pi.single 1 1 : V ℚ) := by
    ext i
    fin_cases i <;> simp [rational,u']
  have he' : A *ᵥ rational u' = (7:ℚ) • rational (v+s.v) := by
    rw [hu,mulVec_add,mulVec_smul,mulVec_single_one,hc,he,←smul_add]
    congr 1
    ext i
    simp [rational]
  have h2 := divisible s A hA u' (v+s.v) he'
  have ho := obstruction _ _ _ h1 h2
  apply hj
  fin_cases j
  · exact ho.1
  · exact ho.2.1
  · exact ho.2.2

end Grid

theorem Candidate.excludes_twenty_six (s : Candidate a b c) (hf : s.f = 3)
    (hg : s.g = 26) (hh : s.h = -4388) : False := by
  have ht : relation s.f s.g s.h = 0 := by rw [hf,hg,hh]; decide
  have hc : 648*(4*s.g)^3-36*s.f*(2304*s.h) ≠ 0 := by rw [hf,hg,hh]; decide
  obtain ⟨P,hP,hv,hR⟩ := s.mirror_marked ht hc
  apply Grid.reject s (P*Grid.shrink)
  · rw [det_mul,hP,hf,hg,hh]
    norm_num [Grid.shrink,det_fin_three]
  · have hj : Grid.shrink.col 1 = Pi.single 1 1 := by
      ext i
      fin_cases i <;> simp [Grid.shrink]
    rw [←mulVec_single_one,←mulVec_mulVec,mulVec_single_one,hj,mulVec_single_one,hv]
    rfl
  intro r
  have hu := hR (Grid.shrink *ᵥ r)
  simp only [mulVec_mulVec,hf,hg,hh,Int.cast_ofNat,Int.cast_neg] at hu
  exact hu.trans (Grid.eval_shrink r)

end FctCubeSeven.HK

/-!
Two remaining zero-quartic mirror branches become quadratic
twists of the sixth quartic of Poonen, Schaefer and Stoll.
Neither twist permits the integral local lattice required by
the family. All Hessian divisibilities are over the integers.
-/
namespace FctCubeSeven.HK.Scaled
open Matrix Octic.Pull Mirror

variable {R : Type} [CommRing R]

def P4 (d x y z : R) :=
  -d^2*(x^4+2*x^3*y+3*x^2*y^2+2*x*y^3) - 18*d*x*y*z^2 - 9*d*y^2*z^2 + 9*z^4

def G6 (d x y z : R) :=
  2*d^3*x^5*y + 5*d^3*x^4*y^2 - 5*d^3*x^2*y^4 - 4*d^3*x*y^5 - d^3*y^6 -
    30*d^2*x^4*z^2 - 60*d^2*x^3*y*z^2 - 30*d^2*x^2*y^2*z^2 + 15*d^2*y^4*z^2 +
    90*d*x*y*z^4 + 45*d*y^2*z^4 + 54*z^6

private def hess (d : ℤ) (v : V ℤ) : M ℤ :=
  let x := v 0
  let y := v 1
  let z := v 2
  sym (-d^2*(2*x^2+2*x*y+y^2)) (-d^2*(x^2+2*x*y)-3*d*z^2)
    (-6*d*x*y-3*d*y^2+18*z^2) (-d^2*(x^2+2*x*y+y^2)-3*d*z^2)
    (-6*d*y*z) (-6*d*x*z-6*d*y*z)

private theorem hess_det (d : ℤ) (v : V ℤ) :
    (hess d v).det = -3*d^2*G6 d (v 0) (v 1) (v 2) := by
  simp [hess,sym,det_fin_three,G6]
  ring

private def vecP (d : ℤ) (v : V ℤ) := P4 d (v 0) (v 1) (v 2)

private theorem polar (d : ℤ) (v w : V ℤ) :
    6*(w ⬝ᵥ (hess d v *ᵥ w)) =
      vecP d (v+w)+vecP d (v-w)-2*vecP d v-2*vecP d w := by
  simp [hess,vecP,P4,sym,mulVec,dotProduct,Fin.sum_univ_three]
  ring

private def family (t c p q : ℤ) (v : V ℤ) := red t c (3*p) (2*q) (v 0) (v 1) (v 2)

private def normal (t c p q : ℤ) (v : V ℤ) : M ℤ :=
  let w := rawv t c p q v
  sym w.a (c*w.e+3*w.l) (c^2*q*w.d+3*w.m) w.d w.e (c^3*q*w.a+3*w.n)

private theorem sym_form (a b c d e f : ℤ) (v : V ℤ) :
    v ⬝ᵥ (sym a b c d e f *ᵥ v) =
    a*v 0^2+b*v 1^2+c*v 2^2+2*(d*v 0*v 1+e*v 0*v 2+f*v 1*v 2) := by
  simp [sym,mulVec,dotProduct,Fin.sum_univ_three]
  ring

set_option maxHeartbeats 2500000 in
private theorem polar_model (t c p q : ℤ) (v w : V ℤ) :
    6*(w ⬝ᵥ (normal t c p q v *ᵥ w)) =
      family t c p q (v+w)+family t c p q (v-w)-2*family t c p q v-2*family t c p q w := by
  simp [normal,rawv,raw6,sym_form,family,red]
  ring

private theorem cross_term (A : M ℤ) (ha : A.IsSymm) (x y : V ℤ) :
    (x+y) ⬝ᵥ (A *ᵥ (x+y)) - x ⬝ᵥ (A *ᵥ x) - y ⬝ᵥ (A *ᵥ y) = 2 * (x ⬝ᵥ (A *ᵥ y)) := by
  simp only [mulVec_add,add_dotProduct,dotProduct_add]
  rw [ha.dotProduct_mulVec_comm (x := y) (y := x)]
  ring

private theorem matrix_eq (A B : M ℤ) (ha : A.IsSymm) (hb : B.IsSymm)
    (h : ∀ w : V ℤ, w ⬝ᵥ (A *ᵥ w) = w ⬝ᵥ (B *ᵥ w)) : A = B := by
  ext i j
  have he := cross_term A ha (Pi.single i 1) (Pi.single j 1)
  rw [h,h,h,cross_term B hb] at he
  rw [single_one_dotProduct,single_one_dotProduct,mulVec_single_one,mulVec_single_one] at he
  exact (mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0) he).symm

private theorem twisted_hessian (t c p q d m : ℤ) (B : M ℤ)
    (h : ∀ v, vecP d (B *ᵥ v) = 3*m^4*family t c p q v) (v : V ℤ) :
    Bᵀ * hess d (B *ᵥ v) * B = (3*m^4) • normal t c p q v := by
  have hs : (hess d (B *ᵥ v)).IsSymm := symm _ _ _ _ _ _
  have hs' : (Bᵀ * hess d (B *ᵥ v) * B).IsSymm := by
    unfold IsSymm
    rw [transpose_mul,transpose_mul,transpose_transpose,hs.eq,Matrix.mul_assoc]
  have hu : (normal t c p q v).IsSymm := symm _ _ _ _ _ _
  apply matrix_eq _ _ hs' (IsSymm.smul hu _)
  intro w
  rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_transpose_mulVec,dotProduct_comm,
    smul_mulVec,dotProduct_smul,smul_eq_mul]
  apply mul_left_cancel₀ (by decide : (6:ℤ) ≠ 0)
  rw [polar,mul_left_comm (6:ℤ),polar_model,← mulVec_add,← mulVec_sub,h,h,h,h]
  ring

private theorem divides (t c p q d m : ℤ) (B : M ℤ)
    (hm : m ≠ 0) (hb : -d*B.det = 3*m^3)
    (h : ∀ v, vecP d (B *ᵥ v) = 3*m^4*family t c p q v) (v : V ℤ) :
    let w := B *ᵥ v
    m^6 ∣ G6 d (w 0) (w 1) (w 2) := by
  have hd := congrArg Matrix.det (twisted_hessian t c p q d m B h v)
  rw [det_mul,det_mul,det_transpose,hess_det,det_smul,Fintype.card_fin] at hd
  let w := B *ᵥ v
  let g := G6 d (w 0) (w 1) (w 2)
  refine ⟨-(normal t c p q v).det,?_⟩
  change g = _
  apply mul_left_cancel₀ (show (-27:ℤ)*m^6 ≠ 0 by exact mul_ne_zero (by decide) (pow_ne_zero _ hm))
  have hs := congrArg (fun n : ℤ => n^2) hb
  change B.det * (-3*d^2*g) * B.det = (3*m^4)^3 * (normal t c p q v).det at hd
  change (-d * B.det)^2 = (3*m^3)^2 at hs
  linear_combination hd + 3*g*hs

private def gtwo (x y z : R) :=
  2*x^5*y + 5*x^4*y^2 - 5*x^2*y^4 - 4*x*y^5 - y^6 -
    60*x^4*z^2 - 120*x^3*y*z^2 - 60*x^2*y^2*z^2 + 30*y^4*z^2 +
    360*x*y*z^4 + 180*y^2*z^4 + 432*z^6

private def ptwo (x y z : R) :=
  -(x^4+2*x^3*y+3*x^2*y^2+2*x*y^3) - 36*x*y*z^2 - 18*y^2*z^2 + 36*z^4

private def gthree (x y z : R) :=
  2*x^5*y + 5*x^4*y^2 - 5*x^2*y^4 - 4*x*y^5 - y^6 -
    10*x^4*z^2 - 20*x^3*y*z^2 - 10*x^2*y^2*z^2 + 5*y^4*z^2 +
    10*x*y*z^4 + 5*y^2*z^4 + 2*z^6

private def pthree (x y z : R) :=
  -(x^4+2*x^3*y+3*x^2*y^2+2*x*y^3) - 6*x*y*z^2 - 3*y^2*z^2 + z^4

private theorem at_two (x y z : ℤ) (h : 16 ∣ P4 2 x y z) (k : 64 ∣ G6 2 x y z) :
    (x:ZMod 2) = 0 ∧ (y:ZMod 2) = 0 ∧ (z:ZMod 2) = 0 := by
  have hz : P4 2 (x:ZMod 2) y z = 0 := by
    simpa only [P4,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_ofNat] using
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (dvd_trans (by decide : (2:ℤ) ∣ 16) h)
  have hl : ∀ x y z : ZMod 2, P4 2 x y z = 0 → z = 0 := by decide +kernel
  have hz' := hl _ _ _ hz
  obtain ⟨w,hw⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z 2).mp hz'
  change z = 2*w at hw
  rw [hw,show P4 2 x y (2*w) = 4*ptwo x y w by unfold P4 ptwo; ring] at h
  rw [hw,show G6 2 x y (2*w) = 8*gtwo x y w by unfold G6 gtwo; ring] at k
  have hp : (2:ℤ) ∣ ptwo x y w := by omega
  have hg : (2:ℤ) ∣ gtwo x y w := by omega
  have hp' : ptwo (x:ZMod 2) y w = 0 := by
    simpa [ptwo] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hp
  have hg' : gtwo (x:ZMod 2) y w = 0 := by
    simpa [gtwo] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hg
  have ht : ∀ a b c : ZMod 2, ptwo a b c = 0 → gtwo a b c = 0 → a = 0 ∧ b = 0 := by
    decide +kernel
  exact ⟨(ht _ _ _ hp' hg').1,(ht _ _ _ hp' hg').2,hz'⟩

private theorem at_three (x y z : ℤ) (h : 81 ∣ P4 3 x y z) (k : 729 ∣ G6 3 x y z) :
    (x:ZMod 3) = 0 ∧ (y:ZMod 3) = 0 ∧ (z:ZMod 3) = 0 := by
  rw [show P4 3 x y z = 9*pthree x y z by unfold P4 pthree; ring] at h
  rw [show G6 3 x y z = 27*gthree x y z by unfold G6 gthree; ring] at k
  have hp : (3:ℤ) ∣ pthree x y z := by omega
  have hg : (3:ℤ) ∣ gthree x y z := by omega
  have hp' : pthree (x:ZMod 3) y z = 0 := by
    simpa [pthree] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr hp
  have hg' : gthree (x:ZMod 3) y z = 0 := by
    simpa [gthree] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr hg
  have ht : ∀ a b c : ZMod 3, pthree a b c = 0 → gthree a b c = 0 → a = 0 ∧ b = 0 ∧ c = 0 := by
    decide +kernel
  exact ht _ _ _ hp' hg'


private theorem multiple2 (m : ℤ) (B : M ℤ) (hb : -2*B.det = 3*m^3) : 2 ∣ m := by
  have hd : (2:ℤ) ∣ m^3 := by omega
  have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hd
  rw [Int.cast_pow] at he
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (eq_zero_of_pow_eq_zero he)

private theorem multiple3 (t c p q m : ℤ) (B : M ℤ)
    (h : ∀ v, vecP 3 (B *ᵥ v) = 3*m^4*family t c p q v) : 3 ∣ m := by
  have hp (v : V ℤ) : 3 ∣ m^4*family t c p q v := by
    let w := B *ᵥ v
    refine ⟨pthree (w 0) (w 1) (w 2),?_⟩
    have h' : 9*pthree (w 0) (w 1) (w 2) = 3*m^4*family t c p q v := by
      rw [←h]
      change _ = P4 3 (w 0) (w 1) (w 2)
      unfold P4 pthree
      ring
    rw [mul_assoc (3:ℤ)] at h'
    omega
  obtain ⟨u,hu⟩ := hp ![1,0,1]
  obtain ⟨w,hw⟩ := hp ![0,0,1]
  have h' : (3:ℤ) ∣ 2*m^4 := by
    refine ⟨u-w-m^4*(3*c^4*p+6*c^8*p^2-6*c*p*t^2-4*c*q*t),?_⟩
    simp [family,red] at hu hw
    linear_combination hu - hw
  have hd : (3:ℤ) ∣ m^4 := by omega
  have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr hd
  rw [Int.cast_pow] at he
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp (eq_zero_of_pow_eq_zero he)

private theorem even_test (t c p q m : ℤ) (B : M ℤ) (hm : m ≠ 0)
    (hb : -2*B.det = 3*m^3) (h : ∀ v, vecP 2 (B *ᵥ v) = 3*m^4*family t c p q v)
    (hB : ∃ i j, (B i j : ZMod 2) ≠ 0) : False := by
  obtain ⟨i,j,hij⟩ := hB
  have he := multiple2 m B hb
  let v : V ℤ := Pi.single j 1
  have hp : (16:ℤ) ∣ vecP 2 (B *ᵥ v) := by
    rw [h]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd he 4) _) _
  have hg := (pow_dvd_pow_of_dvd he 6).trans (divides t c p q 2 m B hm hb h v)
  unfold v vecP at hp
  unfold v at hg
  rw [mulVec_single_one] at hp hg
  obtain ⟨hx,hy,hz⟩ := at_two (B 0 j) (B 1 j) (B 2 j) hp hg
  apply hij
  fin_cases i
  · exact hx
  · exact hy
  · exact hz

private theorem triple_test (t c p q m : ℤ) (B : M ℤ) (hm : m ≠ 0)
    (hb : -3*B.det = 3*m^3) (h : ∀ v, vecP 3 (B *ᵥ v) = 3*m^4*family t c p q v)
    (hB : ∃ i j, (B i j : ZMod 3) ≠ 0) : False := by
  obtain ⟨i,j,hij⟩ := hB
  have he := multiple3 t c p q m B h
  let v : V ℤ := Pi.single j 1
  have hp : (81:ℤ) ∣ vecP 3 (B *ᵥ v) := by
    rw [h]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd he 4) _) _
  have hg := (pow_dvd_pow_of_dvd he 6).trans (divides t c p q 3 m B hm hb h v)
  unfold v vecP at hp
  unfold v at hg
  rw [mulVec_single_one] at hp hg
  obtain ⟨hx,hy,hz⟩ := at_three (B 0 j) (B 1 j) (B 2 j) hp hg
  apply hij
  fin_cases i
  · exact hx
  · exact hy
  · exact hz

private theorem obstruction (t c p q d : ℤ) (hd : d = 2 ∨ d = 3)
    (T : M ℚ) (ht : T.det = -(d:ℚ)/3)
    (he : ∀ v : V ℚ, let u := T *ᵥ v
      3*red (t:ℚ) c (3*p) (2*q) (u 0) (u 1) (u 2) = P4 (d:ℚ) (v 0) (v 1) (v 2)) :
    False := by
  have hn : T.det ≠ 0 := by rw [ht]; rcases hd with rfl|rfl <;> norm_num
  obtain ⟨m,B,hm,hB,hw⟩ := Grid.common T hn
  have hb : -d*B.det = 3*m^3 := by
    have h := congrArg Matrix.det hB
    have hi : (Grid.integral B).det = (B.det:ℚ) := ((Int.castRingHom ℚ).map_det B).symm
    rw [det_mul,ht,hi,det_smul,det_one,Fintype.card_fin,mul_one] at h
    apply Int.cast_injective (α := ℚ)
    simp only [Int.cast_mul,Int.cast_neg,Int.cast_ofNat,Int.cast_pow]
    linear_combination 3*h
  have eq (v : V ℤ) : vecP d (B *ᵥ v) = 3*m^4*family t c p q v := by
    have he' := he (Grid.rational (B *ᵥ v))
    have hv : T *ᵥ Grid.rational (B *ᵥ v) = (m:ℚ) • Grid.rational v := by
      have hv' : Grid.rational (B *ᵥ v) = Grid.integral B *ᵥ Grid.rational v :=
        funext ((Int.castRingHom ℚ).map_mulVec B v)
      rw [hv',mulVec_mulVec,hB,smul_mulVec,one_mulVec]
    dsimp only at he'
    rw [hv] at he'
    apply Int.cast_injective (α := ℚ)
    unfold vecP family P4 red
    push_cast
    simp [Grid.rational,P4,red] at he'
    linear_combination -he'
  rcases hd with rfl|rfl
  · exact even_test t c p q m B hm hb eq (hw 2 (by decide) (multiple2 m B hb))
  · exact triple_test t c p q m B hm hb eq (hw 3 (by decide) (multiple3 t c p q m B eq))

private def adapt (e : Bool) (d : ℚ) : M ℚ :=
  if e then !![1728*d^4,1,0;864*d^4,-1,0;0,0,-48*d^4]
  else !![2592*d^4,0,0;-864*d^4,1,0;0,0,-48*d^4]

private theorem adapt_eval (e : Bool) (d : ℚ) (r : V ℚ) :
    3*lifted 432 (4*(if e then d^3 else -d^3)) (2304*(if e then -d^7 else d^7))
      (r 0) (r 1) (r 2) = let w := adapt e d *ᵥ r; P4 d (w 0) (w 1) (w 2) := by
  cases e <;> simp [adapt,mulVec,dotProduct,Fin.sum_univ_three,P4,lifted] <;> ring

theorem excludes {a b c : ℤ} (s : Candidate a b c) (hf : s.f = 0)
    (d : ℤ) (hd : d = 2 ∨ d = 3) (e : Bool)
    (hg : s.g = if e then d^3 else -d^3) (hh : s.h = if e then -d^7 else d^7) :
    False := by
  have ht : relation s.f s.g s.h = 0 := by
    rw [hf,hg,hh]
    cases e <;> simp [relation] <;> ring
  have hc : 648*(4*s.g)^3-36*s.f*(2304*s.h) ≠ 0 := by
    rw [hf,hg,hh]
    rcases hd with rfl|rfl <;> cases e <;> decide
  obtain ⟨P,hP,_,hR⟩ := s.mirror_marked ht hc
  let A := adapt e d
  have ha : A.det ≠ 0 := by
    rcases hd with rfl|rfl <;> cases e <;> norm_num [A,adapt,det_fin_three]
  have detP : P.det = -(d:ℚ)/3 * A.det := by
    rw [hP,hf,hg]
    cases e <;> simp [A,adapt,det_fin_three] <;> ring
  apply obstruction s.t c s.p s.q d hd (P*A⁻¹)
  · rw [det_mul,detP,det_nonsing_inv,Ring.inverse_eq_inv,mul_assoc,mul_inv_cancel₀ ha,mul_one]
  intro v
  dsimp only
  rw [← mulVec_mulVec]
  have h := hR (A⁻¹ *ᵥ v)
  dsimp only at h
  have g' : (s.g:ℚ) = if e then (d:ℚ)^3 else -(d:ℚ)^3 := by rw [hg]; cases e <;> simp
  have h' : (s.h:ℚ) = if e then -(d:ℚ)^7 else (d:ℚ)^7 := by rw [hh]; cases e <;> simp
  rw [h,hf,Int.cast_zero,full_zero,g',h',adapt_eval]
  have he : adapt e d *ᵥ (A⁻¹ *ᵥ v) = v := by
    change A *ᵥ _ = _
    rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha),one_mulVec]
  rw [he]

end FctCubeSeven.HK.Scaled

namespace FctCubeSeven.HK

theorem Candidate.excludes_scaled {a b c : ℤ} (s : Candidate a b c)
    (hf : s.f = 0) (d : ℤ) (hd : d=2 ∨ d=3)
    (he : (s.g=d^3 ∧ s.h= -d^7) ∨ (s.g= -d^3 ∧ s.h=d^7)) : False := by
  rcases he with ⟨hg,hh⟩|⟨hg,hh⟩
  · exact Scaled.excludes s hf d hd true hg hh
  · exact Scaled.excludes s hf d hd false hg hh

end FctCubeSeven.HK

/-!
Local mirror tests in the original Halberstadt and Kraus coordinates
of Poonen, Schaefer and Stoll. Dividing the Hessian by six retains
integer coefficients, including above the primes two and three.
-/
namespace FctCubeSeven.HK.Original
open Matrix Octic Octic.Pull
open Octic.Flex (jacobian grad4 grad6)

variable {R : Type} [CommRing R]

/- The unreduced Halberstadt and Kraus quartic, the negative Hessian
determinant with the common factor six removed, and the first entries
of the two divided gradients. -/
def P (a b x y z : R) := HK.form (3*a) (2*b) x y z

def S (a b x y z : R) :=
  -729*a^6*z^6 + 1215*a^5*x^2*z^4 - 486*a^5*y*z^5 + 1944*a^4*b*x*z^5 + 405*a^4*x^4*z^2 +
  1620*a^4*x^2*y*z^3 - 729*a^3*b^2*z^6 + 2160*a^3*b*x*y*z^4 + 54*a^3*x^6 +
  540*a^3*x^2*y^2*z^2 + 495*a^2*b^2*x^2*z^4 - 198*a^2*b^2*y*z^5 + 54*a^2*b*x^5*z -
  720*a^2*b*x^3*y*z^2 + 720*a^2*b*x*y^2*z^3 - 45*a^2*x^4*y^2 + 180*a^2*x^2*y^3*z +
  1464*a*b^3*x*z^5 + 645*a*b^2*x^4*z^2 + 420*a*b^2*x^2*y*z^3 + 240*a*b^2*y^2*z^4 +
  24*a*b*x^5*y - 300*a*b*x^3*y^2*z + 240*a*b*x*y^3*z^2 + 15*a*x^2*y^4 + 6*a*y^5*z -
  128*b^4*z^6 + 560*b^3*x^3*z^3 + 1200*b^3*x*y*z^4 + 49*b^2*x^6 + 210*b^2*x^4*y*z -
  180*b^2*x^2*y^2*z^2 + 80*b^2*y^3*z^3 - 40*b*x^3*y^3 + 30*b*x*y^4*z + y^6

def E (a b x y z : R) :=
  405*a^5*x*z^4 + 324*a^4*b*z^5 + 270*a^4*x^3*z^2 + 540*a^4*x*y*z^3 + 360*a^3*b*y*z^4 +
  54*a^3*x^5 + 180*a^3*x*y^2*z^2 + 165*a^2*b^2*x*z^4 + 45*a^2*b*x^4*z - 360*a^2*b*x^2*y*z^2 +
  120*a^2*b*y^2*z^3 - 30*a^2*x^3*y^2 + 60*a^2*x*y^3*z + 244*a*b^3*z^5 + 430*a*b^2*x^3*z^2 +
  140*a*b^2*x*y*z^3 + 20*a*b*x^4*y - 150*a*b*x^2*y^2*z + 40*a*b*y^3*z^2 + 5*a*x*y^4 +
  280*b^3*x^2*z^3 + 200*b^3*y*z^4 + 49*b^2*x^5 + 140*b^2*x^3*y*z - 60*b^2*x*y^2*z^2 -
  20*b*x^2*y^3 + 5*b*y^4*z

def W (a b x y z : R) :=
  -27*a^2*x*z^2 - 15*a*b*z^3 + 6*a*x^3 + 21*b*x^2*z - 6*b*y*z^2 + 3*x*y^2

private def hess (a b : ℝ) (v : V ℝ) : M ℝ :=
  let x := v 0
  let y := v 1
  let z := v 2
  sym (6*(6*a*x^2+14*b*x*z+y^2-9*a^2*z^2))
    (6*(x^2+2*y*z+3*a*z^2))
    (6*(-9*a^2*x^2-4*b*x*y-30*a*b*x*z+3*a*y^2+18*a^2*y*z-32*b^2*z^2))
    (6*(2*x*y-2*b*z^2)) (6*(7*b*x^2-18*a^2*x*z-4*b*y*z-15*a*b*z^2))
    (6*(-4*b*x*z+y^2+6*a*y*z+9*a^2*z^2))

private def quart (a b : ℝ) (v : V ℝ) := P a b (v 0) (v 1) (v 2)

private theorem polar (a b : ℝ) (u v : V ℝ) :
    Octic.Pull.form (hess a b v) u =
      quart a b (v+u)+quart a b (v-u)-2*quart a b v-2*quart a b u := by
  simp only [hess,form_sym,quart,P,HK.form,Pi.add_apply,Pi.sub_apply]
  ring

private theorem sextic (a b : ℝ) (v : V ℝ) :
    six (hess a b v) = 4*S a b (v 0) (v 1) (v 2) := by
  simp [hess,sym,six,det_fin_three,S]
  ring

private theorem entry (a b r : ℝ) (v : V ℝ) :
    ![r,0,0] ⬝ᵥ (hess a b v *ᵥ v) = 6*r*W a b (v 0) (v 1) (v 2) := by
  simp [hess,sym,mulVec,dotProduct,Fin.sum_univ_three,W]
  ring

set_option maxHeartbeats 1400000 in
private theorem mixed_entry (a b r : ℝ) (v : V ℝ) :
    mixed (hess a b v) (mix (hess a b) v ![r,0,0]) = -1296*r*E a b (v 0) (v 1) (v 2) := by
  simp [hess,mix,sub_sym,mixed_sym,E]
  ring

private theorem pullback (a b c : ℝ) (A N : M ℝ) (v : V ℝ)
    (hp : ∀ z : V ℝ, quart a b (A *ᵥ z) = -c^9*F (N *ᵥ z)) :
    mat A (hess a b (A *ᵥ v)) 1 = mat N (Octic.Pull.D (N *ᵥ v)) (-c^9) := by
  have hs : (hess a b (A *ᵥ v)).IsSymm := symm _ _ _ _ _ _
  have ht : (Octic.Pull.D (N *ᵥ v)).IsSymm := symm _ _ _ _ _ _
  apply ext_m (self_adjoint _ _ _ hs) (self_adjoint _ _ _ ht)
  intro u
  rw [form_mat,form_mat,polar,D_formula,← mulVec_add,← mulVec_sub,←mulVec_add,←mulVec_sub]
  simp only [hp]
  ring

private theorem two_polars (a b c : ℝ) (A N : M ℝ) (v w : V ℝ)
    (hp : ∀ z : V ℝ, quart a b (A *ᵥ z) = -c^9*F (N *ᵥ z)) :
    mat A (mix (hess a b) (A *ᵥ v) (A *ᵥ w)) 1 =
      mat N (mix Octic.Pull.D (N *ᵥ v) (N *ᵥ w)) (-c^9) := by
  simp only [mix,←mulVec_add,←mat_sub,pullback a b c A N _ hp]

private theorem first_der (x y : V ℝ) :
    y ⬝ᵥ (Octic.Pull.D x *ᵥ x) = 3*(jacobian 1 (x 0) (x 1) (x 2) *ᵥ y) 0 := by
  simp [Octic.Pull.D,sym,mulVec,dotProduct,Fin.sum_univ_three,jacobian,grad4]
  ring

private theorem second_der (x y : V ℝ) :
    y ⬝ᵥ G x = (jacobian 1 (x 0) (x 1) (x 2) *ᵥ y) 1 := by
  simp [G,mulVec,dotProduct,Fin.sum_univ_three,jacobian,grad6]
  ring

private theorem bilinear (A B : M ℝ) (v w : V ℝ) (r : ℝ) :
    w ⬝ᵥ (mat A B r *ᵥ v) = r*((A *ᵥ w) ⬝ᵥ (B *ᵥ (A *ᵥ v))) := by
  unfold mat
  rw [smul_mulVec,dotProduct_smul,smul_eq_mul,←mulVec_mulVec,←mulVec_mulVec,
    dotProduct_transpose_mulVec,dotProduct_comm]

private theorem prim_real (a b c : ℝ) (hc : c ≠ 0) (A N : M ℝ) (v : V ℝ)
    (ha : A.det = -c^5)
    (hp : ∀ z : V ℝ, quart a b (A *ᵥ z) = -c^9*F (N *ᵥ z))
    (g : ℝ) (hg : 4*g = -N.det^2*H (N *ᵥ v)) :
    let z := A *ᵥ v
    S a b (z 0) (z 1) (z 2) = c^17*g := by
  have he := congrArg six (pullback a b c A N v hp)
  rw [six_mat,six_mat,sextic,six_D,ha] at he
  dsimp only
  apply mul_left_cancel₀ (show 4*c^10 ≠ 0 by positivity)
  linear_combination he - c^27*hg

private theorem grad_real (a b c : ℝ) (hc : c ≠ 0) (A N : M ℝ) (v w : V ℝ)
    (ha : A.det = -c^5) (hw : A *ᵥ w = ![c^3,0,0])
    (hp : ∀ z : V ℝ, quart a b (A *ᵥ z) = -c^9*F (N *ᵥ z))
    (hd : N.det^2*((N *ᵥ w) ⬝ᵥ G (N *ᵥ v)) =
       12*(jacobian 1 ((N *ᵥ v) 0) ((N *ᵥ v) 1) ((N *ᵥ v) 2) *ᵥ (N *ᵥ w)) 0) :
    let z := A *ᵥ v
    E a b (z 0) (z 1) (z 2) = c^8*W a b (z 0) (z 1) (z 2) := by
  have he := congrArg (fun D : M ℝ => w ⬝ᵥ (D *ᵥ v)) (pullback a b c A N v hp)
  rw [bilinear,bilinear,hw,entry,first_der] at he
  have h := congrArg₂ mixed (pullback a b c A N v hp) (two_polars a b c A N v w hp)
  rw [mixed_mat,mixed_mat,ha,hw,mixed_entry,← G_formula] at h
  dsimp only
  apply mul_left_cancel₀ (show 1296*c^13 ≠ 0 by positivity)
  linear_combination -h - 216*c^18*he - 54*c^27*hd

private def small (b x y z : R) := b^2*z^3 + b*x^3 + y^3
private def correction (a b x y z : R) :=
  -9*a^2*x^2*z^2 + 6*a^2*y*z^3 - 10*a*b*x*z^3 + a*x^4 + 3*a*y^2*z^2 - 5*b^2*z^4 +
  5*b*x^3*z - 4*b*x*y*z^2 + x^2*y^2 + y^3*z
private def linear (a b x y z : R) :=
  -a*(b*x*z^2 + x^2*y + y^2*z) - b^2*z^3 + b*x^3 + b*x*y*z
private def residual (a b x y z : R) :=
  -81*a^6*z^6 + 135*a^5*x^2*z^4 - 54*a^5*y*z^5 + 216*a^4*b*x*z^5 + 45*a^4*x^4*z^2 +
  180*a^4*x^2*y*z^3 - 81*a^3*b^2*z^6 + 240*a^3*b*x*y*z^4 + 6*a^3*x^6 + 60*a^3*x^2*y^2*z^2 +
  55*a^2*b^2*x^2*z^4 - 22*a^2*b^2*y*z^5 + 6*a^2*b*x^5*z - 80*a^2*b*x^3*y*z^2 +
  80*a^2*b*x*y^2*z^3 - 5*a^2*x^4*y^2 + 20*a^2*x^2*y^3*z + 163*a*b^3*x*z^5 +
  72*a*b^2*x^4*z^2 + 47*a*b^2*x^2*y*z^3 + 27*a*b^2*y^2*z^4 + 3*a*b*x^5*y -
  33*a*b*x^3*y^2*z + 27*a*b*x*y^3*z^2 + 2*a*x^2*y^4 + a*y^5*z - 14*b^4*z^6 +
  62*b^3*x^3*z^3 + 133*b^3*x*y*z^4 + 5*b^2*x^6 + 23*b^2*x^4*y*z - 20*b^2*x^2*y^2*z^2 +
  9*b^2*y^3*z^3 - 5*b*x^3*y^3 + 3*b*x*y^4*z

private theorem ternary_P (a b x y z : ℤ) :
    P a b x y z = -z*small b x y z+3*correction a b x y z := by
  unfold P HK.form small correction
  ring

private theorem ternary_S (a b x y z : ℤ) :
    S a b x y z = small b x y z^2+3*small b x y z*linear a b x y z+9*residual a b x y z := by
  unfold S small linear residual
  ring

set_option maxHeartbeats 2400000 in
private theorem obstruction : ∀ a b x y z t : ZMod 3, a^3+b^2 ≠ 0 →
    small b x y z = 0 → correction a b x y z + (a^3+b^2) = z*t →
    t^2 + t * linear a b x y z + residual a b x y z ≠ 0 := by
  decide +kernel

private theorem no_three (a b c x y z : ℤ) (hc : ¬3∣c)
    (hd : a^3+b^2=c^7) (hp : P a b x y z = c^9 * (-3)) (hg : S a b x y z = 0) :
    False := by
  rw [ternary_P] at hp
  rw [ternary_S] at hg
  have hs : (3:ℤ) ∣ small b x y z ^2 :=
    ⟨-(small b x y z*linear a b x y z+3*residual a b x y z),by linear_combination hg⟩
  obtain ⟨t,ht⟩ := (show Prime (3:ℤ) by norm_num).dvd_of_dvd_pow hs
  have hu : correction a b x y z + c^9 = z*t := by
    apply mul_left_cancel₀ (show (3:ℤ) ≠ 0 by norm_num)
    rw [ht] at hp
    linear_combination hp
  have hv : t^2+t*linear a b x y z+residual a b x y z = 0 := by
    apply mul_left_cancel₀ (show (9:ℤ) ≠ 0 by norm_num)
    rw [ht] at hg
    linear_combination hg
  have hn : (c:ZMod 3) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hc
  have hc7 := congrArg (fun n : ℤ => (n:ZMod 3)) hd
  have ht3 := congrArg (fun n : ℤ => (n:ZMod 3)) ht
  have hu3 := congrArg (fun n : ℤ => (n:ZMod 3)) hu
  have hv3 := congrArg (fun n : ℤ => (n:ZMod 3)) hv
  simp only [small,correction,linear,residual,Int.cast_add,Int.cast_sub,Int.cast_mul,
    Int.cast_pow,Int.cast_neg,Int.cast_ofNat,Int.cast_zero] at hc7 ht3 hu3 hv3
  have he : ∀ u : ZMod 3, u^9 = u^7 := by decide
  apply obstruction a b x y z t
  · rw [hc7]
    exact (show ∀ t : ZMod 3, t ≠ 0 → t^7 ≠ 0 by decide) c hn
  · simpa [small,show (3:ZMod 3)=0 by rfl] using ht3
  · rw [hc7,← he]
    exact hu3
  · exact hv3

variable {a b c : ℤ}

private def Slope (s : Candidate a b c) : Prop :=
  ∀ w : V ℝ, s.N.det^2*((s.N *ᵥ w) ⬝ᵥ G s.w) =
    12*(jacobian 1 (s.w 0) (s.w 1) (s.w 2) *ᵥ (s.N *ᵥ w)) 0

private theorem slope (s : Candidate a b c) (B : M ℤ)
    (hB : diagonal ![(2:ℝ),24,4608]*B.map (Int.castRingHom ℝ) =
      diagonal ![(-1:ℝ),-s.N.det^2,s.N.det^6]*
        (jacobian 1 (s.w 0) (s.w 1) (s.w 2)*s.N))
    (hr : ∀ i, B 1 i = B 0 i) : Slope s := by
  intro w
  have h0 := congrArg (fun A : M ℝ => (A *ᵥ w) 0) hB
  have h1 := congrArg (fun A : M ℝ => (A *ᵥ w) 1) hB
  have h : (B.map (Int.castRingHom ℝ) *ᵥ w) 1 = (B.map (Int.castRingHom ℝ) *ᵥ w) 0 := by
    simp [mulVec,dotProduct,Fin.sum_univ_three,hr]
  simp only [← mulVec_mulVec,mulVec_diagonal,cons_val_zero,cons_val_one,h] at h0 h1
  rw [second_der]
  linear_combination h1-12*h0

private theorem bridge (s : Candidate a b c) (hc : c ≠ 0) :
    ∃ x y z : ℤ, P b (-a) x y z = c^9*s.f ∧ S b (-a) x y z = c^17*s.g ∧
      (Slope s → E b (-a) x y z = c^8*W b (-a) x y z) := by
  let A := coord (s.t:ℝ) (c:ℝ)
  let v := liftV s.v
  let w : V ℝ := ![s.t,c,0]
  let z := coord s.t c *ᵥ s.v
  have hz : A *ᵥ v = liftV z := by
    ext i
    fin_cases i <;> simp [A,v,z,liftV,coord_vec]
  have hw : A *ᵥ w = ![(c:ℝ)^3,0,0] := by
    ext i
    fin_cases i <;> simp [A,w,coord_vec] <;> ring
  have hp : ∀ r : V ℝ, quart (b:ℝ) (-a:ℝ) (A *ᵥ r) = -(c:ℝ)^9*F (s.N *ᵥ r) := by
    have ha : 3*(b:ℝ) = -3*(s.t:ℝ)^2+(c:ℝ)^7*(3*s.p) := by exact_mod_cast s.first
    have hb : 2*(-a:ℝ) = 2*(s.t:ℝ)^3+(c:ℝ)^7*(2*s.q) := by
      rw [mul_neg,← neg_mul]
      exact_mod_cast s.second
    intro r
    simp only [quart,P,A,coord_vec,cons_val_zero,cons_val_one,cons_val_two,tail_cons,head_cons]
    rw [ha,hb,form_change,s.shape]
    ring
  have hF := hp v
  have hG := prim_real _ _ _ (Int.cast_ne_zero.mpr hc) _ s.N v (coord_det _ _) hp _ s.values.2.1
  have hf : (s.f:ℝ) = -F (s.N *ᵥ v) := s.values.1
  rw [hz,neg_mul,← mul_neg,← hf] at hF
  change S _ _ ((A *ᵥ v) 0) ((A *ᵥ v) 1) ((A *ᵥ v) 2) = _ at hG
  rw [hz] at hG
  refine ⟨z 0,z 1,z 2,?_,?_,?_⟩
  · apply Int.cast_injective (α:=ℝ)
    simpa [quart,P,HK.form,liftV] using hF
  · apply Int.cast_injective (α:=ℝ)
    simpa [S,liftV] using hG
  · intro ht
    have he := grad_real _ _ _ (Int.cast_ne_zero.mpr hc) _ s.N v w (coord_det _ _) hw hp (ht w)
    dsimp only at he
    rw [hz] at he
    apply Int.cast_injective (α:=ℝ)
    simpa [E,W,liftV] using he

set_option maxHeartbeats 1600000 in
private theorem c_three : ∀ t p q x y z : ZMod 3, Local.disc t 0 p q = 1 →
    Local.values t 0 p q x y z = (0,0,0) → x=0 := by
  decide +kernel

private theorem c_three_lift (t c p q u v w : ℤ) :
    (9:ℤ) ∣ red t (3*c) (3*p) (2*q) (3*u) v w := by
  refine ⟨-59049*c^9*p^2*v^2*w^2 + 39366*c^8*p^2*u*w^3 - 17496*c^7*p^2*t*v*w^3 -
    7290*c^7*p*q*v*w^3 + 243*c^6*p*v^4 - 243*c^5*p^2*t^2*w^4 - 810*c^5*p*q*t*w^4 -
    432*c^5*q^2*w^4 + 108*c^4*p*t*v^3*w + 729*c^4*p*u^2*w^2 + 126*c^4*q*v^3*w -
    162*c^3*p*t*u*v*w^2 - 108*c^3*q*u*v*w^2 + 81*c^2*p*t^2*v^2*w^2 + 54*c^2*q*t*v^2*w^2 -
    18*c*p*t^2*u*w^3 - 12*c*q*t*u*w^3 + 9*c*u^2*v^2 + 12*p*t^3*v*w^3 + 8*q*t^2*v*w^3 -
    2*t*u*v^3 + 6*u^3*w,?_⟩
  unfold red
  ring

end FctCubeSeven.HK.Original

namespace FctCubeSeven.HK
open Original

theorem Candidate.no_neg_three {a b c : ℤ} (s : Candidate a b c) (hs : Signed a b c)
    (hf : s.f = -3) (hg : s.g = 0) (hh : s.h = 0) : False := by
  have hc : c ≠ 0 := by have := hs.2.2.1;omega
  have hd : b^3+(-a)^2=c^7 := by rw [neg_sq,add_comm]; exact hs.2.2.2.2.2.2
  have hm : ¬ (3:ℤ) ∣ c := by
    intro hm
    have he := Local.on_model s.t c s.p s.q s.N s.shape s.v s.f s.g s.h
      s.values.1 s.values.2.1 s.values.2.2
    rw [hf,hg,hh] at he
    have hx := Local.local_values (R:= ZMod 3) _ _ _ _ _ _ _ _ _ _ he
    have hδ := Local.local_disc (R:= ZMod 3) _ _ _ _ s.disc
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd c 3).mpr hm
    rw [h0] at hδ hx
    norm_num at hx
    have h3 : (s.v 0:ZMod 3) = 0 := c_three _ _ _ _ _ _ hδ hx
    obtain ⟨i,hi⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (s.v 0) 3).mp h3
    obtain ⟨j,hj⟩ := hm
    have hy : red s.t c (3*s.p) (2*s.q) (s.v 0) (s.v 1) (s.v 2) = -3 := congrArg Prod.fst he
    have hdiv : 9 ∣ (-3:ℤ) := by
      rw [← hy]
      simp only [hj,hi]
      exact c_three_lift _ _ _ _ _ _ _
    omega
  obtain ⟨x,y,z,hp,hg',_⟩ := Original.bridge s hc
  rw [hf] at hp
  rw [hg,mul_zero] at hg'
  exact no_three b (-a) c x y z hm hd hp hg'

end FctCubeSeven.HK


namespace FctCubeSeven.HK.Original
open Matrix Octic Octic.Pull
open Octic.Flex (jacobian)

variable {R : Type} [CommRing R]

private def key (a b x y z : R) := (a^3+b^2)*P a b x y z+1
private def low (a b x y z : R) := S a b x y z - 2*P a b x y z

private def survives (a b y z : R) : Prop :=
  key a b 1 y z = 0 ∧ low a b 1 y z = 0 ∧
  (E a b 1 y z = W a b 1 y z ∨ E a b 1 y z = 9*W a b 1 y z)

private theorem unit_x (a b x y z : ZMod 16) (h : key a b x y z = 0) :
    x^4=1 ∧ (x^2=1 ∨ x^2=9) := by
  let ψ := ZMod.castHom (show 4∣16 by decide) (ZMod 4)
  have h4 : ∀ a b x y z : ZMod 4, key a b x y z = 0 → x^2=1 := by decide +kernel
  have h16 : ∀ x : ZMod 16, (ψ x)^2=1 → x^4=1 ∧ (x^2=1 ∨ x^2=9) := by
    unfold ψ
    decide +kernel
  apply h16
  apply h4 (ψ a) (ψ b) _ (ψ y) (ψ z)
  simpa only [key,P,HK.form,map_add,map_mul,map_pow,map_neg,map_sub,map_ofNat,map_zero,map_one]
    using congrArg ψ h

set_option maxHeartbeats 800000 in
private theorem rescale (a b x y z d : ZMod 16) (hd : d^4=1) (hx : d*x=1)
    (hu : d^2=1 ∨ d^2=9) (hk : key a b x y z = 0) (hl : low a b x y z = 0)
    (he : E a b x y z = W a b x y z) : survives a b (d*y) (d*z) := by
  have h4 : P a b (d*x) (d*y) (d*z) = d^4 * P a b x y z := by unfold P HK.form;ring
  have h6 : S a b (d*x) (d*y) (d*z) = d^6 * S a b x y z := by unfold S;ring
  have h3 : W a b (d*x) (d*y) (d*z) = d^3 * W a b x y z := by unfold W;ring
  have h5 : E a b (d*x) (d*y) (d*z) = d^5 * E a b x y z := by unfold E;ring
  rw [hx,hd,one_mul] at h4
  rw [hx,show d^6=d^2 by rw [show 6=4+2 by decide,pow_add,hd,one_mul]] at h6
  rw [hx] at h3 h5
  unfold survives key low
  rw [h4,h6,h3,h5,he]
  refine ⟨hk,?_,?_⟩
  · rw [sub_eq_zero.mp hl,← mul_assoc]
    rcases hu with hu|hu
    · rw [hu,one_mul,sub_self]
    · rw [hu,show (9:ZMod 16)*2=2 by decide,sub_self]
  · rw [show d^5=d^2*d^3 by ring,mul_assoc]
    rcases hu with hu|hu
    · left;rw [hu,one_mul]
    · right;rw [hu]

private def test (n : ℕ) (a b y z : ℤ) : Bool :=
  key a b 1 y z % n == 0 && low a b 1 y z % n == 0 &&
    ((E a b 1 y z - W a b 1 y z) % n == 0 || (E a b 1 y z - 9 * W a b 1 y z) % n == 0)

private theorem test_true (n : ℕ) (a b y z : ℤ)
    (he : survives (a:ZMod n) b y z) : test n a b y z = true := by
  simp only [test,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,←Int.dvd_iff_emod_eq_zero,
    ←ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [key,low,S,E,W,P,HK.form,Int.cast_add,Int.cast_sub,Int.cast_mul,
    Int.cast_pow,Int.cast_neg,Int.cast_ofNat,Int.cast_one,sub_eq_zero]
  simpa only [survives,key,low,P,S,E,W,HK.form,sub_eq_zero,and_assoc] using he

set_option maxHeartbeats 8400000 in
private theorem scan8 : ∀ a b y z : Fin 8,
    test 8 a.val b.val y.val z.val = true →
    a.val % 4 = 0 ∧ b.val % 2 = 1 ∧ y.val % 4 = b.val % 4 ∧ z.val % 2 = 1 := by
  decide +kernel

set_option maxHeartbeats 8400000 in
private theorem scan16 : ∀ i : Fin 4, ∀ j : Fin 8, ∀ k : Fin 4, ∀ l : Fin 8,
    test 16 (4*i.val:ℕ) (2*j.val+1:ℕ) ((2*j.val+1) % 4+4*k.val:ℕ) (2*l.val+1:ℕ) = false := by
  decide +kernel

set_option maxHeartbeats 750000 in
private theorem down8 (a b y z : ZMod 16) (he : survives a b y z) :
    a.val % 4 = 0 ∧ b.val % 2 = 1 ∧ y.val % 4 = b.val % 4 ∧ z.val % 2 = 1 := by
  let ψ := ZMod.castHom (show 8∣16 by decide) (ZMod 8)
  have hv : survives (ψ a) (ψ b) (ψ y) (ψ z) := by
    have ⟨hk,hl,hs⟩ := he
    have hg : ψ (E a b 1 y z) = ψ (W a b 1 y z) ∨
        ψ (E a b 1 y z) = ψ (9*W a b 1 y z) :=
      hs.imp (congrArg ψ) (congrArg ψ)
    unfold survives
    simpa only [key,low,P,HK.form,S,E,W,map_add,map_mul,map_pow,map_neg,map_sub,map_ofNat,
      map_zero,map_one] using And.intro (congrArg ψ hk) (And.intro (congrArg ψ hl) hg)
  let f (x : ZMod 16) : Fin 8 := ⟨(ψ x).val,(ψ x).val_lt⟩
  have hf (x : ZMod 16) : (((f x).val:ℤ):ZMod 8) = ψ x := by simp [f]
  have ht := scan8 (f a) (f b) (f y) (f z) (test_true _ _ _ _ _ (by
    rw [hf,hf,hf,hf];exact hv))
  have hq : ∀ x : ZMod 16, (f x).val % 4 = x.val % 4 ∧ (f x).val % 2=x.val % 2 := by
    unfold f ψ
    decide +kernel
  rwa [(hq a).1,(hq b).2,(hq y).1,(hq b).1,(hq z).2] at ht

private theorem stop16 (a b y z : ZMod 16) (h : survives a b y z) : False := by
  obtain ⟨ha,hb,hy,hz⟩ := down8 a b y z h
  let i : Fin 4 := ⟨a.val/4,by have := a.val_lt;omega⟩
  let j : Fin 8 := ⟨b.val/2,by have := b.val_lt;omega⟩
  let k : Fin 4 := ⟨y.val/4,by have := y.val_lt;omega⟩
  let l : Fin 8 := ⟨z.val/2,by have := z.val_lt;omega⟩
  have hu := scan16 i j k l
  rw [show 4*i.val=a.val by dsimp only [i];omega,
    show 2*j.val+1=b.val by dsimp only [j];omega,
    show b.val % 4+4*k.val=y.val by dsimp only [k];omega,
    show 2*l.val+1=z.val by dsimp only [l];omega] at hu
  have hh := test_true 16 a.val b.val y.val z.val (by simpa using h)
  exact Bool.false_ne_true (hu.symm.trans hh)

set_option maxHeartbeats 850000 in
private theorem no_two (a b c x y z : ℤ) (hc : ¬ (2:ℤ) ∣ c) (hd : a^3+b^2=c^7)
    (hp : P a b x y z = c^9*(-1)) (hg : S a b x y z = c^17*(-2))
    (he : E a b x y z = c^8 * W a b x y z) : False := by
  let ψ := ZMod.castHom (show 2∣16 by decide) (ZMod 2)
  have hu : ∀ t : ZMod 16, ψ t ≠ 0 → t^8=1 := by unfold ψ;decide +kernel
  have h8 := hu c (by
    rw [map_intCast]
    exact mt (ZMod.intCast_zmod_eq_zero_iff_dvd c 2).mp hc)
  have hk : key (a:ZMod 16) b x y z = 0 := by
    have hq := congrArg (fun k : ℤ => (k:ZMod 16)) hp
    have hr := congrArg (fun k : ℤ => (k:ZMod 16)) hd
    simp only [P,HK.form,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_neg,
      Int.cast_one,Int.cast_ofNat] at hq hr
    unfold key P HK.form
    rw [hq,hr,show (c:ZMod 16)^7*((c:ZMod 16)^9*(-1))= -((c:ZMod 16)^8)^2 by ring,h8]
    ring
  have hl : low (a:ZMod 16) b x y z = 0 := by
    have hq := congrArg (fun k : ℤ => (k:ZMod 16)) hp
    have hr := congrArg (fun k : ℤ => (k:ZMod 16)) hg
    simp only [P,HK.form,S,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_neg,
      Int.cast_one,Int.cast_ofNat] at hq hr
    unfold low S P HK.form
    rw [hq,hr,show (c:ZMod 16)^17=(c:ZMod 16)^8*(c:ZMod 16)^9 by ring,h8]
    ring
  have hE : E (a:ZMod 16) b x y z = W (a:ZMod 16) b x y z := by
    have hq := congrArg (fun k : ℤ => (k:ZMod 16)) he
    simp only [E,W,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_neg,
      Int.cast_ofNat] at hq
    rw [h8,one_mul] at hq
    exact hq
  obtain ⟨hx,hr⟩ := unit_x _ _ _ _ _ hk
  let d := (x:ZMod 16)^3
  have hd : d^4=1 := by unfold d;rw [←pow_mul,mul_comm,pow_mul,hx,one_pow]
  have hd' : d*(x:ZMod 16) = 1 := by unfold d;rw [←pow_succ,hx]
  have h2 : d^2=1 ∨ d^2=9 := by
    rw [show d^2=(x:ZMod 16)^2 by unfold d;rw [←pow_mul,show 3*2=4+2 by decide,pow_add,hx,one_mul]]
    exact hr
  exact stop16 _ _ _ _ (rescale _ _ _ _ _ _ hd hd' h2 hk hl hE)

end FctCubeSeven.HK.Original

namespace FctCubeSeven.HK
open Original Matrix Octic.Pull
open Octic.Flex (jacobian)

theorem Candidate.no_s3 {a b c : ℤ} (s : Candidate a b c) (hs : Signed a b c)
    (hf : s.f = -1) (hg : s.g = -2) (B : M ℤ)
    (hB : diagonal ![(2:ℝ),24,4608]*B.map (Int.castRingHom ℝ) =
      diagonal ![(-1:ℝ),-s.N.det^2,s.N.det^6]*
        (jacobian 1 (s.w 0) (s.w 1) (s.w 2)*s.N))
    (hr : ∀ i, B 1 i = B 0 i) : False := by
  have hc : c ≠ 0 := by have := hs.2.2.1;omega
  have hd : b^3+(-a)^2=c^7 := by rw [neg_sq,add_comm]; exact hs.2.2.2.2.2.2
  have hm : ¬ (2:ℤ) ∣ c := by
    intro hm
    have he := Local.on_model s.t c s.p s.q s.N s.shape s.v s.f s.g s.h
      s.values.1 s.values.2.1 s.values.2.2
    rw [hf] at he
    have hx := Local.local_values (R:= ZMod 2) _ _ _ _ _ _ _ _ _ _ he
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd c 2).mpr hm
    rw [h0] at hx
    have h2 : ∀ t p q x y z : ZMod 2, red t 0 (3*p) (2*q) x y z = 0 := by decide +kernel
    have hp := congrArg Prod.fst hx
    change red _ 0 _ _ _ _ _ = ((-1:ℤ):ZMod 2) at hp
    rw [h2] at hp
    exact (by decide : (0:ZMod 2) ≠ ((-1:ℤ):ZMod 2)) hp
  obtain ⟨x,y,z,hp,hg',hk⟩ := Original.bridge s hc
  rw [hf] at hp
  rw [hg] at hg'
  exact no_two b (-a) c x y z hm hd hp hg' (hk (slope s B hB hr))

end FctCubeSeven.HK

/-!
Integral reduction to the final seven Poonen, Schaefer and Stoll
quartics, Table 2. The proof uses the short vector model and an
integral invariant sieve, not a modularity theorem.
-/
namespace FctCubeSeven.HK
open Matrix Octic Octic.Pull

private def boundary (u : ℤ × ℤ × ℤ) : Bool :=
  decide (relation u.1 u.2.1 u.2.2 = 0 →
    (u.1=0 ∧ u.2.1=0) ∨
    (u.1= -3 ∧ u.2.1=0 ∧ u.2.2=0) ∨
    (u.1= -1 ∧ u.2.1= -2 ∧ u.2.2=4) ∨
    (u.1=0 ∧ u.2.1= -64 ∧ u.2.2=16384) ∨
    (u.1=0 ∧ u.2.1= -27 ∧ u.2.2=2187) ∨
    (u.1=0 ∧ u.2.1= -8 ∧ u.2.2=128) ∨
    (u.1=0 ∧ u.2.1= -1 ∧ u.2.2=1) ∨
    (u.1=0 ∧ u.2.1=1 ∧ u.2.2= -1) ∨
    (u.1=0 ∧ u.2.1=8 ∧ u.2.2= -128) ∨
    (u.1=0 ∧ u.2.1=27 ∧ u.2.2= -2187) ∨
    (u.1=0 ∧ u.2.1=64 ∧ u.2.2= -16384) ∨
    (u.1=3 ∧ u.2.1= -10 ∧ u.2.2=772) ∨
    (u.1=3 ∧ u.2.1=10 ∧ u.2.2= -772) ∨
    (u.1=3 ∧ u.2.1=26 ∧ u.2.2= -4388) ∨
    (u.1=3 ∧ u.2.1=54 ∧ u.2.2=26244))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 200000 in
private theorem exhaustive : Squares.entries.all boundary = true := by decide +kernel

theorem Candidate.critical_model {a b c : ℤ} (s : Candidate a b c) (hs : Signed a b c)
    (ht : relation s.f s.g s.h = 0) :
    ∃ C : M ℚ, C.det ≠ 0 ∧ ∀ r : V ℚ, let u := C *ᵥ r
      red (s.t:ℚ) c (3*s.p) (2*s.q) (u 0) (u 1) (u 2) = (-1/3)*fi 5 r := by
  have hc : c ≠ 0 := by have := hs.2.2.1; omega
  have he := List.all_eq_true.mp exhaustive _ (Squares.candidate_mem s hc)
  unfold boundary at he
  have hu := (of_decide_eq_true he) ht
  dsimp only at hu
  rcases hu with h | ⟨hf,hg,hh⟩ |
    ⟨hf,hg,hh⟩ |
    ⟨hf,hg,hh⟩ |
    ⟨hf,hg,hh⟩ |
    ⟨hf,hg,hh⟩ |
    ⟨hf,hg,hh⟩ |
    ⟨hf,hg,hh⟩ |
    ⟨hf,hg,hh⟩ |
    ⟨hf,hg,hh⟩ |
    ⟨hf,hg,hh⟩ |
    ⟨hf,hg,hh⟩ |
    ⟨hf,hg,hh⟩ |
    ⟨hf,hg,hh⟩ |
    ⟨hf,hg,hh⟩
  · exact (s.no_flex hs h).elim
  · exact (s.no_neg_three hs hf hg hh).elim
  · obtain ⟨B,hB⟩ := s.gradient
    exact (s.no_s3 hs hf hg B hB (s.s3_rows hs B hB hf hg hh)).elim
  · exact s.identify6 hf false 2 (by decide) (by rw [hg]; norm_num) (by rw [hh]; norm_num)
  · exact (s.excludes_scaled hf 3 (by decide) (by rw [hg,hh]; decide)).elim
  · exact (s.excludes_scaled hf 2 (by decide) (by rw [hg,hh]; decide)).elim
  · exact s.identify6 hf false 1 (by decide) (by rw [hg]; norm_num) (by rw [hh]; norm_num)
  · exact s.identify6 hf true 1 (by decide) (by rw [hg]; norm_num) (by rw [hh]; norm_num)
  · exact (s.excludes_scaled hf 2 (by decide) (by rw [hg,hh]; decide)).elim
  · exact (s.excludes_scaled hf 3 (by decide) (by rw [hg,hh]; decide)).elim
  · exact s.identify6 hf true 2 (by decide) (by rw [hg]; norm_num) (by rw [hh]; norm_num)
  · exact (s.excludes_ten hf (.inl ⟨hg,hh⟩)).elim
  · exact (s.excludes_ten hf (.inr ⟨hg,hh⟩)).elim
  · exact (s.excludes_twenty_six hf hg hh).elim
  · exact s.identify6_d4 hs hf hg hh

end FctCubeSeven.HK

/-!
A compositional consequence of the lattice sieve for Poonen,
Schaefer and Stoll, Table 2. Separate the regular index catalogue
from the arithmetic of the remaining global curves.
-/
namespace FctCubeSeven.HK
open Matrix Octic Octic.Pull

def Catalogue : Prop :=
  ∀ {a b c : ℤ}, ∀ s : Candidate a b c, Signed a b c → relation s.f s.g s.h ≠ 0 →
    ∃ i : Fin 19, (s.f,s.g,s.h) = ((mark i).f,(mark i).g,(mark i).h)

theorem regular_of_catalogue (hc : Catalogue) {a b c : ℤ}
    (s : Candidate a b c) (hs : Signed a b c) (hn : relation s.f s.g s.h ≠ 0) :
    ∃ i : Fin 10, 3 ≤ i.val ∧ ∃ v : V ℚ, v ≠ 0 ∧ fi i v = 0 ∧
      TwistJ i (v 0) (v 1) (v 2) = invj b c := by
  obtain ⟨i,hi⟩ := hc s hs hn
  have hf : s.f = (mark i).f := congrArg Prod.fst hi
  have hg : s.g = (mark i).g := congrArg (fun u : ℤ × ℤ × ℤ => u.2.1) hi
  have hh : s.h = (mark i).h := congrArg (fun u : ℤ × ℤ × ℤ => u.2.2) hi
  obtain ⟨C,hC,hm,he⟩ := s.identify hn i hf hg hh
  have hb : ∀ j : Fin 19, 3 ≤ (mark j).idx.val := by decide +kernel
  exact ⟨(mark i).idx,hb i,s.model_point hs (mark i).idx C (mark i).d hC (by exact_mod_cast hm) he⟩

theorem seven_of_catalogue (hc : Catalogue) {a b c : ℤ} (hs : Signed a b c) :
    ∃ i : Fin 10, 3 ≤ i.val ∧ ∃ x y z : ℤ, PrimitiveRep x y z ∧
      Quartic i x y z = 0 ∧ TwistJ i x y z = invj b c := by
  obtain ⟨s⟩ := candidates hs
  have hp : ∃ i : Fin 10, 3 ≤ i.val ∧ ∃ v : V ℚ, v ≠ 0 ∧ fi i v = 0 ∧
      TwistJ i (v 0) (v 1) (v 2) = invj b c := by
    by_cases ht : relation s.f s.g s.h = 0
    · obtain ⟨C,hC,he⟩ := s.critical_model hs ht
      exact ⟨5,by decide,s.model_point hs 5 C (-1/3) hC (by norm_num) he⟩
    · exact regular_of_catalogue hc s hs ht
  obtain ⟨i,hi,v,hv,hf,hj⟩ := hp
  have hn : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
    by_contra! h
    apply hv
    ext k
    fin_cases k
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  obtain ⟨x,y,z,_,_,_,_,_,hp,hq,ht⟩ := integral_twist hn (show Quartic i _ _ _ = 0 from hf)
  exact ⟨i,hi,x,y,z,hp,hq,ht.symm.trans hj⟩


def OnCurve (i : Fin 10) : Prop :=
  ∀ (a b c : ℤ), PrimitiveRep a b c → Quartic i a b c = 0 → IsListed (TwistJ i a b c)

theorem on_curve_of_complete {i : Fin 10}
    (h : ∀ {x y z : ℚ}, x≠0 ∨ y≠0 ∨ z≠0 → Quartic i x y z=0 → KnownPoint i x y z) :
    OnCurve i := by
  intro a b c hp he
  have hn : (a:ℚ) ≠ 0 ∨ (b:ℚ) ≠ 0 ∨ (c:ℚ) ≠ 0 := by
    by_contra! h0
    have h1 := hp 2 (by decide)
    norm_cast at h0
    simp [h0.1,h0.2.1,h0.2.2] at h1
  exact listed_of_known (h hn he)

theorem of_catalogue_and_curves (hc : Catalogue) (h4 : OnCurve 3) (h5 : OnCurve 4)
    (h6 : OnCurve 5) (h7 : OnCurve 6) (h8 : OnCurve 7) (h9 : OnCurve 8) (h10 : OnCurve 9) :
    Goal := by
  apply of_listed
  intro a b c hs
  obtain ⟨i,hi,x,y,z,hp,hq,hj⟩ := seven_of_catalogue hc hs
  change IsListed (invj b c)
  rw [←hj]
  have H : OnCurve i := by
    fin_cases i <;> first | exact h4 | exact h5 | exact h6 | exact h7 | exact h8 | exact h9 | exact h10 | simp at hi
  exact H x y z hp hq

end FctCubeSeven.HK

namespace FctCubeSeven.HK.PrimeFilter

private def trace132 : List ReplayStep := [
  ⟨⟨14,29,2,![0,0,1],.cube 0 2 5 1⟩,![0,0,157840048128,0,0,13153337344,0,0,5279854836580352,0,-565698732490752,0,0,0,-675821419082285056],none⟩,
  ⟨⟨13,28,2,![0,0,1],.cube 0 2 5 1⟩,![0,0,39460012032,0,0,6576668672,0,0,329990927286272,0,-70712341561344,0,0,0,-42238838692642816],none⟩,
  ⟨⟨12,27,2,![0,0,1],.cube 0 2 5 1⟩,![0,0,9865003008,0,0,3288334336,0,0,20624432955392,0,-8839042695168,0,0,0,-2639927418290176],none⟩,
  ⟨⟨11,26,2,![0,0,1],.cube 0 2 5 1⟩,![0,0,2466250752,0,0,1644167168,0,0,1289027059712,0,-1104880336896,0,0,0,-164995463643136],none⟩,
  ⟨⟨10,24,2,![0,0,1],.grid 2⟩,![0,0,616562688,0,0,822083584,0,0,80564191232,0,-138110042112,0,0,0,-10312216477696],none⟩,
  ⟨⟨9,22,2,![0,0,1],.grid 3⟩,![0,0,154140672,0,0,411041792,0,0,5035261952,0,-17263755264,0,0,0,-644513529856],none⟩,
  ⟨⟨8,20,1,![0,1,0],.grid 2⟩,![0,0,38535168,0,0,25690112,0,0,2517630976,0,-2157969408,0,0,0,-40282095616],none⟩,
  ⟨⟨7,18,2,![0,0,1],.grid 2⟩,![0,0,9633792,0,0,12845056,0,0,157351936,0,-269746176,0,0,0,-2517630976],none⟩,
  ⟨⟨6,16,1,![0,1,0],.cube 0 1 8 1⟩,![0,0,2408448,0,0,802816,0,0,78675968,0,-33718272,0,0,0,-157351936],none⟩,
  ⟨⟨5,14,2,![0,0,1],.cube 0 2 5 1⟩,![0,0,602112,0,0,401408,0,0,4917248,0,-4214784,0,0,0,-9834496],none⟩,
  ⟨⟨4,11,1,![0,1,0],.cube 0 1 8 1⟩,![0,0,150528,0,0,25088,0,0,2458624,0,-526848,0,0,0,-614656],none⟩,
  ⟨⟨3,8,0,![1,0,0],.fourth 1⟩,![0,0,9408,0,0,3136,0,0,307328,0,-131712,0,0,0,-614656],none⟩,
  ⟨⟨2,6,2,![0,0,1],.cube 0 2 5 1⟩,![0,0,2352,0,0,1568,0,0,19208,0,-16464,0,0,0,-38416],none⟩,
  ⟨⟨1,3,1,![0,1,0],.cube 0 1 8 1⟩,0,none⟩]

private def row132 : Reject :=
  ⟨(0,16,0),16384,2,trace132.map ReplayStep.cut,.additive ![1,0,0]⟩

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 300000 in
private theorem row132_checked : row132.check = true :=
  Reject.check_via row132 (by decide +kernel)
    (linearReplay_sound row132.p (by decide +kernel) row132.fault trace132
      (original row132.triple.1 row132.triple.2.1 row132.triple.2.2)
      (7*row132.root) (by decide +kernel))

private def partDDeep : List Reject :=
  [row132]

private theorem checkedDeep : partDDeep.all Reject.check = true := by
  simp only [partDDeep,List.all_cons,List.all_nil,
    row132_checked,Bool.true_and]

def partD : List Reject :=
  partDDeep

theorem checked_partD : partD.all Reject.check = true := by
  simpa only [partD] using checkedDeep

end FctCubeSeven.HK.PrimeFilter

namespace FctCubeSeven.HK.PrimeFilter

def rejectTable : List Reject := partA ++ partB ++ partC ++ partD

theorem checked_rejectTable : rejectTable.all Reject.check = true := by
  simp only [rejectTable,List.all_append,checked_partA,checked_partB,
    checked_partC,checked_partD,Bool.true_and]

end FctCubeSeven.HK.PrimeFilter

/-!
A noncritical integral short vector forces one of the entries in
the rational-model table. This classifies the model, not all of its
rational points.
-/
namespace FctCubeSeven.HK.PrimeFilter
open Octic Octic.Pull

def markKey (i : Fin 19) : ℤ × ℤ × ℤ := ((mark i).f,(mark i).g,(mark i).h)

def covers (u : ℤ × ℤ × ℤ) : Bool :=
  decide (u.1=0 ∧ u.2.1=0) || decide (relation u.1 u.2.1 u.2.2=0) ||
  (List.finRange 19).any (fun i => decide (u=markKey i)) ||
  rejectTable.any (fun r => decide (u=r.triple))

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem all_covered : Squares.entries.all covers = true := by decide +kernel

end FctCubeSeven.HK.PrimeFilter

namespace FctCubeSeven.HK
open PrimeFilter Octic Octic.Pull

theorem Candidate.regular_mark {a b c : ℤ}
    (s : Candidate a b c) (hs : Signed a b c) (hn : relation s.f s.g s.h ≠ 0) :
    ∃ i : Fin 19, (s.f,s.g,s.h) = markKey i := by
  have hc : c ≠ 0 := by
    intro hh
    have he := hs.2.2.1
    simp [hh] at he
  have h := List.all_eq_true.mp all_covered _ (Squares.candidate_mem s hc)
  have h0 : decide (s.f=0 ∧ s.g=0) = false := decide_eq_false (s.no_flex hs)
  have h1 : decide (relation s.f s.g s.h=0) = false := decide_eq_false hn
  simp only [covers,h0,h1,Bool.false_or] at h
  rcases Bool.or_eq_true_iff.mp h with hm|hr
  · obtain ⟨i,_,hi⟩ := List.any_eq_true.mp hm
    exact ⟨i,of_decide_eq_true hi⟩
  · obtain ⟨r,hr',he⟩ := List.any_eq_true.mp hr
    exact (r.sound (List.all_eq_true.mp checked_rejectTable _ hr') s (of_decide_eq_true he)).elim


theorem catalogue : Catalogue := by
  intro a b c s hs hn
  exact s.regular_mark hs hn

theorem signed_seven {a b c : ℤ} (hs : Signed a b c) :
    ∃ i : Fin 10, 3 ≤ i.val ∧ ∃ x y z : ℤ, PrimitiveRep x y z ∧
      Quartic i x y z = 0 ∧ TwistJ i x y z = invj b c :=
  seven_of_catalogue catalogue hs

theorem of_five (h5 : OnCurve 4) (h7 : OnCurve 6) (h8 : OnCurve 7)
    (h9 : OnCurve 8) (h10 : OnCurve 9) : Goal :=
  of_catalogue_and_curves catalogue (on_curve_of_complete C4.complete) h5
    (on_curve_of_complete C6.complete) h7 h8 h9 h10

/-- On the fifth twist, only the two required bad-prime characters
have to be excluded. No enumeration of every rational point is needed. -/
def NoAllowedFive : Prop := ∀ x y z : ℤ, PrimitiveRep x y z →
    Quartic 4 x y z = 0 → C5.Bad.chi x y z = 0 → C5.Bad.psi x y z = 1 → False

theorem of_allowed_five (h5 : NoAllowedFive) (h7 : OnCurve 6) (h8 : OnCurve 7)
    (h9 : OnCurve 8) (h10 : OnCurve 9) : Goal := by
  apply of_listed
  intro a b c hs
  obtain ⟨i,hi,x,y,z,hp,hq,hj⟩ := signed_seven hs
  change IsListed (invj b c)
  rw [←hj]
  by_cases he : i = 4
  · subst i
    obtain ⟨h₂,h₃⟩ := C5.Bad.required hs hq hj (hp 2 (by decide)) (hp 3 (by decide))
    exact (h5 x y z hp hq h₂ h₃).elim
  have h4 := on_curve_of_complete C4.complete
  have h6 := on_curve_of_complete C6.complete
  have HH : OnCurve i := by
    fin_cases i <;> first | exact h4 | exact h6 | exact h7 | exact h8 | exact h9 | exact h10 | exact (he rfl).elim | simp at hi
  exact HH x y z hp hq

end FctCubeSeven.HK
