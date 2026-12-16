import Conjectures.Goldbach.FctCube7.Pack0024
import Conjectures.Goldbach.FctCube7.ReductionHeight

section

/-!
Checked polynomial reconstruction of the Klein frame at an
arbitrary point. Coefficients were found by integer interpolation
and are verified by exact signed digit extraction.
See Poonen, Schaefer and Stoll, section 7 for the covariants.
-/
namespace FctCubeSeven.HK.Kron
open Matrix Octic Octic.Pull
open Octic.Flex (jacobian grad4 grad6 grad14)

variable {k : Type} [CommRing k]

def r400 (s f g h : k) :=
    -2919616*g^5*h^3*s^2+
    4248502272*g^12*s^3-
    548800*f*g^2*h^4*s^2-
    2418232320*f*g^9*h*s^3-
    1018610432*f^2*g^6*h^2*s^3-
    21767872*f^3*g^3*h^3*s^3-
    422360895488*f^3*g^10*s^4-
    192080*f^4*h^4*s^3-
    17850652672*f^4*g^7*h*s^4-
    154278144*f^5*g^4*h^2*s^4-
    3424512*f^6*g*h^3*s^4+
    171483037696*f^6*g^8*s^5+
    3101024256*f^7*g^5*h*s^5+
    29202432*f^8*g^2*h^2*s^5-
    350109696*f^9*g^6*s^6+
    897662976*f^10*g^3*h*s^6+
    9834496*f^11*h^2*s^6-
    6526926848*f^12*g^4*s^7-
    157351936*f^13*g*h*s^7+
    629407744*f^15*g^2*s^8

set_option maxHeartbeats 1600000 in
private theorem lift400 (d n f g h : k) :
    r400 (d^3*n^4) (d*f) (d^3*n^2*g) (d^8*n^6*h) =
      d*n^4 * inv400 f g h * (d^11*n^8)^4 := by
  unfold r400 inv400
  ring

def r310 (s f g h : k) :=
    38416*h^5*s-
    44255232*g^7*h^2*s^2+
    65548672*f*g^4*h^3*s^2-
    23139164160*f*g^11*s^3+
    3347680*f^2*g*h^4*s^2+
    27883806720*f^2*g^8*h*s^3+
    4666529280*f^3*g^5*h^2*s^3+
    81274368*f^4*g^2*h^3*s^3+
    1544444116992*f^4*g^9*s^4+
    64145866752*f^5*g^6*h*s^4-
    187133952*f^6*g^3*h^2*s^4-
    1404928*f^7*h^3*s^4-
    882452496384*f^7*g^7*s^5-
    26407305216*f^8*g^4*h*s^5-
    145711104*f^9*g*h^2*s^5+
    164352098304*f^10*g^5*s^6+
    2496528384*f^11*g^2*h*s^6-
    9960947712*f^13*g^3*s^7

set_option maxHeartbeats 1600000 in
private theorem lift310 (d n f g h : k) :
    r310 (d^3*n^4) (d*f) (d^3*n^2*g) (d^8*n^6*h) =
      d*n^4 * inv310 f g h * (d^11*n^8)^3*(d^9*n^6) := by
  unfold r310 inv310
  ring

def r301 (s f g h : k) :=
    -13720*g*h^4*s+
    14224896*g^8*h*s^2-
    19060608*f*g^5*h^2*s^2-
    472192*f^2*g^2*h^3*s^2-
    6396235776*f^2*g^9*s^3-
    318726144*f^3*g^6*h*s^3-
    660480*f^4*g^3*h^2*s^3+
    175616*f^5*h^3*s^3-
    159916032*f^5*g^7*s^4+
    82280448*f^6*g^4*h*s^4+
    301056*f^7*g*h^2*s^4+
    552960000*f^8*g^5*s^5-
    6193152*f^9*g^2*h*s^5-
    55443456*f^11*g^3*s^6

set_option maxHeartbeats 1600000 in
private theorem lift301 (d n f g h : k) :
    r301 (d^3*n^4) (d*f) (d^3*n^2*g) (d^8*n^6*h) =
      d*n^4 * inv301 f g h * (d^11*n^8)^3*(d^4*n^2) := by
  unfold r301 inv301
  ring

def r220 (s f g h : k) :=
    -345744*g^2*h^4*s+
    199148544*g^9*h*s^2-
    388023552*f*g^6*h^2*s^2-
    51198336*f^2*g^3*h^3*s^2+
    5353979904*f^2*g^10*s^3-
    954912*f^3*h^4*s^2-
    40035028992*f^3*g^7*h*s^3-
    2806239744*f^4*g^4*h^2*s^3-
    48550656*f^5*g*h^3*s^3-
    921492160512*f^5*g^8*s^4-
    30027018240*f^6*g^5*h*s^4+
    104687616*f^7*g^2*h^2*s^4+
    479321653248*f^8*g^6*s^5+
    12927909888*f^9*g^3*h*s^5+
    71049216*f^10*h^2*s^5-
    78531526656*f^11*g^4*s^6-
    1063845888*f^12*g*h*s^6+
    3938451456*f^14*g^2*s^7

set_option maxHeartbeats 1600000 in
private theorem lift220 (d n f g h : k) :
    r220 (d^3*n^4) (d*f) (d^3*n^2*g) (d^8*n^6*h) =
      d*n^4 * inv220 f g h * (d^11*n^8)^2*(d^9*n^6)^2 := by
  unfold r220 inv220
  ring

def r211 (s f g h : k) :=
    263424*g^3*h^3*s-
    113799168*g^10*s^2-
    24696*f*h^4*s+
    323108352*f*g^7*h*s^2+
    1921920*f^2*g^4*h^2*s^2-
    1071168*f^3*g*h^3*s^2+
    16889929728*f^3*g^8*s^3-
    102435840*f^4*g^5*h*s^3+
    858624*f^5*g^2*h^2*s^3-
    6132400128*f^6*g^6*s^4-
    46116864*f^7*g^3*h*s^4-
    903168*f^8*h^2*s^4+
    863502336*f^9*g^4*s^5+
    15482880*f^10*g*h*s^5-
    59768832*f^12*g^2*s^6

set_option maxHeartbeats 1600000 in
private theorem lift211 (d n f g h : k) :
    r211 (d^3*n^4) (d*f) (d^3*n^2*g) (d^8*n^6*h) =
      d*n^4 * inv211 f g h * (d^11*n^8)^2*(d^9*n^6)*(d^4*n^2) := by
  unfold r211 inv211
  ring

def r202 (s f g h : k) :=
    -42336*g^4*h^2*s+
    11676*f*g*h^3*s-
    61979904*f*g^8*s^2+
    9506880*f^2*g^5*h*s^2+
    458400*f^3*g^2*h^2*s^2+
    186158592*f^4*g^6*s^3-
    923904*f^5*g^3*h*s^3-
    75264*f^6*h^2*s^3-
    59516928*f^7*g^4*s^4-
    64512*f^8*g*h*s^4+
    4939776*f^10*g^2*s^5

set_option maxHeartbeats 1600000 in
private theorem lift202 (d n f g h : k) :
    r202 (d^3*n^4) (d*f) (d^3*n^2*g) (d^8*n^6*h) =
      d*n^4 * inv202 f g h * (d^11*n^8)^2*(d^4*n^2)^2 := by
  unfold r202 inv202
  ring

def r130 (s f g h : k) :=
    1536640*g^4*h^3*s+
    531062784*g^11*s^2+
    186592*f*g*h^4*s-
    75866112*f*g^8*h*s^2+
    234096128*f^2*g^5*h^2*s^2+
    17687040*f^3*g^2*h^3*s^2-
    18220711936*f^3*g^9*s^3+
    11632803840*f^4*g^6*h*s^3+
    479997952*f^5*g^3*h^2*s^3+
    6064128*f^6*h^3*s^3+
    324455333888*f^6*g^7*s^4+
    7620919296*f^7*g^4*h*s^4-
    6004736*f^8*g*h^2*s^4-
    137111142400*f^9*g^5*s^5-
    2169765888*f^10*g^2*h*s^5+
    15925248000*f^12*g^3*s^6+
    33030144*f^13*h*s^6-
    272629760*f^15*g*s^7

set_option maxHeartbeats 1600000 in
private theorem lift130 (d n f g h : k) :
    r130 (d^3*n^4) (d*f) (d^3*n^2*g) (d^8*n^6*h) =
      d*n^4 * inv130 f g h * (d^11*n^8)*(d^9*n^6)^3 := by
  unfold r130 inv130
  ring

def r121 (s f g h : k) :=
    -2370816*g^5*h^2*s-
    169344*f*g^2*h^3*s-
    195084288*f*g^9*s^2-
    242049024*f^2*g^6*h*s^2-
    6601728*f^3*g^3*h^2*s^2+
    416640*f^4*h^3*s^2-
    1867063296*f^4*g^7*s^3+
    547399680*f^5*g^4*h*s^3+
    9520128*f^6*g*h^2*s^3+
    1335410688*f^7*g^5*s^4-
    78323712*f^8*g^2*h*s^4-
    510984192*f^10*g^3*s^5-
    7569408*f^11*h*s^5+
    63700992*f^13*g*s^6

set_option maxHeartbeats 1600000 in
private theorem lift121 (d n f g h : k) :
    r121 (d^3*n^4) (d*f) (d^3*n^2*g) (d^8*n^6*h) =
      d*n^4 * inv121 f g h * (d^11*n^8)*(d^9*n^6)^2*(d^4*n^2) := by
  unfold r121 inv121
  ring

def r112 (s f g h : k) :=
    1016064*g^6*h*s+
    64512*f*g^3*h^2*s+
    6720*f^2*h^3*s+
    79736832*f^2*g^7*s^2+
    7855104*f^3*g^4*h*s^2+
    102912*f^4*g*h^2*s^2-
    147357696*f^5*g^5*s^3-
    4251648*f^6*g^2*h*s^3+
    42369024*f^8*g^3*s^4+
    344064*f^9*h*s^4-
    3145728*f^11*g*s^5

set_option maxHeartbeats 1600000 in
private theorem lift112 (d n f g h : k) :
    r112 (d^3*n^4) (d*f) (d^3*n^2*g) (d^8*n^6*h) =
      d*n^4 * inv112 f g h * (d^11*n^8)*(d^9*n^6)*(d^4*n^2)^2 := by
  unfold r112 inv112
  ring

def r103 (s f g h : k) :=
    14*h^3-
    169344*g^7*s+
    12960*f*g^4*h*s-
    1712*f^2*g*h^2*s-
    1850624*f^3*g^5*s^2-
    65664*f^4*g^2*h*s^2+
    736256*f^6*g^3*s^3+
    10752*f^7*h*s^3-
    69632*f^9*g*s^4

set_option maxHeartbeats 1600000 in
private theorem lift103 (d n f g h : k) :
    r103 (d^3*n^4) (d*f) (d^3*n^2*g) (d^8*n^6*h) =
      d*n^4 * inv103 f g h * (d^11*n^8)*(d^4*n^2)^3 := by
  unfold r103 inv103
  ring

def r040 (s f g h : k) :=
    -5531904*g^6*h^2*s+
    1997632*f*g^3*h^3*s-
    265531392*f*g^10*s^2+
    93296*f^2*h^4*s-
    141195264*f^2*g^7*h*s^2+
    242789120*f^3*g^4*h^2*s^2+
    7977984*f^4*g*h^3*s^2+
    9634594816*f^4*g^8*s^3+
    5729898496*f^5*g^5*h*s^3+
    53473280*f^6*g^2*h^2*s^3-
    71854899200*f^7*g^6*s^4-
    4632690688*f^8*g^3*h*s^4-
    45113344*f^9*h^2*s^4+
    27406499840*f^10*g^4*s^5+
    703856640*f^11*g*h*s^5-
    2685403136*f^13*g^2*s^6-
    1048576*f^16*s^7

set_option maxHeartbeats 1600000 in
private theorem lift040 (d n f g h : k) :
    r040 (d^3*n^4) (d*f) (d^3*n^2*g) (d^8*n^6*h) =
      d*n^4 * inv040 f g h * (d^9*n^6)^4 := by
  unfold r040 inv040
  ring

def r031 (s f g h : k) :=
    2744*h^4+
    4741632*g^7*h*s-
    921984*f*g^4*h^2*s+
    178752*f^2*g*h^3*s+
    180633600*f^2*g^8*s^2-
    151180288*f^3*g^5*h*s^2-
    2942464*f^4*g^2*h^2*s^2-
    4366745600*f^5*g^6*s^3-
    164556800*f^6*g^3*h*s^3-
    2473984*f^7*h^2*s^3+
    1882619904*f^8*g^4*s^4+
    42713088*f^9*g*h*s^4-
    206962688*f^11*g^2*s^5+
    524288*f^14*s^6

set_option maxHeartbeats 1600000 in
private theorem lift031 (d n f g h : k) :
    r031 (d^3*n^4) (d*f) (d^3*n^2*g) (d^8*n^6*h) =
      d*n^4 * inv031 f g h * (d^9*n^6)^3*(d^4*n^2) := by
  unfold r031 inv031
  ring

def r022 (s f g h : k) :=
    -2940*g*h^3-
    1016064*g^8*s-
    254016*f*g^5*h*s-
    245280*f^2*g^2*h^2*s+
    9687552*f^3*g^6*s^2-
    2939136*f^4*g^3*h*s^2-
    54912*f^5*h^2*s^2+
    2555904*f^6*g^4*s^3+
    936960*f^7*g*h*s^3-
    589824*f^9*g^2*s^4-
    98304*f^12*s^5

set_option maxHeartbeats 1600000 in
private theorem lift022 (d n f g h : k) :
    r022 (d^3*n^4) (d*f) (d^3*n^2*g) (d^8*n^6*h) =
      d*n^4 * inv022 f g h * (d^9*n^6)^2*(d^4*n^2)^2 := by
  unfold r022 inv022
  ring

def r013 (s f g h : k) :=
    1008*g^2*h^2+
    145152*f*g^6*s+
    78720*f^2*g^3*h*s-
    800*f^3*h^2*s+
    113152*f^4*g^4*s^2-
    8192*f^5*g*h*s^2-
    79872*f^7*g^2*s^3+
    8192*f^10*s^4

set_option maxHeartbeats 1600000 in
private theorem lift013 (d n f g h : k) :
    r013 (d^3*n^4) (d*f) (d^3*n^2*g) (d^8*n^6*h) =
      d*n^4 * inv013 f g h * (d^9*n^6)*(d^4*n^2)^3 := by
  unfold r013 inv013
  ring

def r004 (s f g h : k) :=
    -108*g^3*h-
    3*f*h^2-
    11376*f^2*g^4*s+
    32*f^3*g*h*s+
    3392*f^5*g^2*s^2-
    256*f^8*s^3

set_option maxHeartbeats 1600000 in
private theorem lift004 (d n f g h : k) :
    r004 (d^3*n^4) (d*f) (d^3*n^2*g) (d^8*n^6*h) =
      d*n^4 * inv004 f g h * (d^4*n^2)^4 := by
  unfold r004 inv004
  ring

def reconstructed (s f g h x y z : k) :=
    r400 s f g h * x^4+
    r310 s f g h * x^3*y+
    r301 s f g h * x^3*z+
    r220 s f g h * x^2*y^2+
    r211 s f g h * x^2*y*z+
    r202 s f g h * x^2*z^2+
    r130 s f g h * x*y^3+
    r121 s f g h * x*y^2*z+
    r112 s f g h * x*y*z^2+
    r103 s f g h * x*z^3+
    r040 s f g h * y^4+
    r031 s f g h * y^3*z+
    r022 s f g h * y^2*z^2+
    r013 s f g h * y*z^3+
    r004 s f g h * z^4

set_option maxHeartbeats 1600000 in
theorem weighted (d n f g h x y z : k) :
    reconstructed (d^3*n^4) (d*f) (d^3*n^2*g) (d^8*n^6*h) x y z =
      d*n^4 * standard f g h (d^11*n^8*x) (d^9*n^6*y) (d^4*n^2*z) := by
  rw [reconstructed,lift400,lift310,lift301,lift220,lift211,lift202,lift130,
    lift121,lift112,lift103,lift040,lift031,lift022,lift013,lift004]
  unfold standard
  ring

set_option maxHeartbeats 3000000 in
theorem map_reconstructed {K : Type} [CommRing K] (φ : k →+* K)
    (s f g h x y z : k) :
    φ (reconstructed s f g h x y z) =
      reconstructed (φ s) (φ f) (φ g) (φ h) (φ x) (φ y) (φ z) := by
  simp only [reconstructed,r400,r310,r301,r220,r211,r202,r130,
    r121,r112,r103,r040,r031,r022,r013,r004,
    map_add,map_sub,map_mul,map_pow,map_neg,map_ofNat]

theorem real_scale (v q : V ℝ) (n f g h : ℝ) (hd : n^4 = 432)
    (hf : f = - F v) (hg : g = -n^2*H v) (hh : h = n^6*J v) :
    reconstructed (-432) f g h (q 0) (q 1) (q 2) =
      -432 * F ((jacobian 1 (v 0) (v 1) (v 2)).adjugate *ᵥ
        ![-n^8*q 0,-n^6*q 1,n^2*q 2]) := by
  rw [hf,hg,hh,frame_expansion]
  have he := weighted (-1) n (F v) (H v) (J v) (q 0) (q 1) (q 2)
  rw [hd] at he
  simp only [show (-1:ℝ)^3 = -1 by norm_num, show (-1:ℝ)^4 = 1 by norm_num,
    show (-1:ℝ)^8 = 1 by norm_num, show (-1:ℝ)^9 = -1 by norm_num,
    show (-1:ℝ)^11 = -1 by norm_num, neg_mul, one_mul] at he ⊢
  exact he

end FctCubeSeven.HK.Kron

namespace FctCubeSeven.HK
open Matrix Octic.Pull Kron

variable {a b c : ℤ}

theorem Candidate.real_classify (s : Candidate a b c) (hn : relation s.f s.g s.h ≠ 0) :
    ∃ C : M ℚ, C.det ≠ 0 ∧ ∀ r : V ℝ, let u := base C *ᵥ r
      red (s.t:ℝ) c (3*s.p) (2*s.q) (u 0) (u 1) (u 2) =
        reconstructed (-432) (s.f:ℝ) (4*s.g) (2304*s.h) (r 0) (r 1) (r 2) := by
  obtain ⟨C,hC,he⟩ := s.recover hn
  refine ⟨C,hC,fun r => ?_⟩
  exact (he r).trans (real_scale s.w r _ _ _ _ s.determinant
    s.values.1 s.values.2.1 s.values.2.2).symm

private theorem cast_red (t c p q : ℚ) (u : V ℚ) :
    ((red t c p q (u 0) (u 1) (u 2) : ℚ) : ℝ) =
      red (t:ℝ) c p q (incl u 0) (incl u 1) (incl u 2) := by
  simp [red,incl]

private theorem cast_rec (s f g h : ℚ) (q : V ℚ) :
    ((reconstructed s f g h (q 0) (q 1) (q 2) : ℚ) : ℝ) =
      reconstructed (s:ℝ) f g h (incl q 0) (incl q 1) (incl q 2) :=
  map_reconstructed (algebraMap ℚ ℝ) s f g h (q 0) (q 1) (q 2)

theorem Candidate.classify (s : Candidate a b c) (hn : relation s.f s.g s.h ≠ 0) :
    ∃ C : M ℚ, C.det ≠ 0 ∧ ∀ r : V ℚ, let u := C *ᵥ r
      red (s.t:ℚ) c (3*s.p) (2*s.q) (u 0) (u 1) (u 2) =
        reconstructed (-432) (s.f:ℚ) (4*s.g) (2304*s.h) (r 0) (r 1) (r 2) := by
  obtain ⟨C,hC,he⟩ := s.real_classify hn
  refine ⟨C,hC,fun r => ?_⟩
  dsimp only
  have hv : (incl (C *ᵥ r) : V ℝ) = base C *ᵥ incl r :=
    funext ((algebraMap ℚ ℝ).map_mulVec C r)
  apply Rat.cast_injective (α := ℝ)
  rw [cast_red,cast_rec,hv]
  push_cast
  exact he (incl r)

end FctCubeSeven.HK

namespace FctCubeSeven.HK
open Matrix Octic Octic.Pull Kron
open Octic.Flex (jacobian)

variable {a b c : ℤ}

def encoded (f g h : ℤ) (r : V ℤ) : ℤ :=
  reconstructed (-432) f (4*g) (2304*h) (2*r 0) (24*r 1) (4608*r 2)

noncomputable def changeBasis : M ℝ := diagonal ![(2:ℝ),24,4608]

theorem det_changeBasis : changeBasis.det = 221184 := by
  norm_num [changeBasis,det_diagonal,Fin.prod_univ_three]

private theorem changeBasis_vec (t : V ℝ) : changeBasis *ᵥ t = ![2*t 0,24*t 1,4608*t 2] := by
  ext i
  fin_cases i <;> simp [changeBasis,mulVec_diagonal]

private theorem changeBasis_adj (B : M ℝ) (r : V ℝ) :
    (changeBasis * B).adjugate *ᵥ (changeBasis *ᵥ r) = (221184:ℝ) • (B.adjugate *ᵥ r) := by
  rw [adjugate_mul_distrib,mulVec_mulVec,Matrix.mul_assoc,adjugate_mul,det_changeBasis,
    mul_smul_comm,Matrix.mul_one,smul_mulVec]

private theorem F_scale (t : ℝ) (v : V ℝ) : F (t • v) = t^4 * F v := by
  simp only [F,klein,Pi.smul_apply,smul_eq_mul]
  ring

set_option maxHeartbeats 1000000 in
private theorem Candidate.scale_adj (s : Candidate a b c) (B : M ℝ)
    (hB : changeBasis * B = diagonal ![(-1:ℝ),-s.N.det^2,s.N.det^6] *
      (jacobian 1 (s.w 0) (s.w 1) (s.w 2)*s.N)) (r : V ℝ) :
    let u := B.adjugate *ᵥ r
    (221184:ℝ)^4 * red (s.t:ℝ) c (3*s.p) (2*s.q) (u 0) (u 1) (u 2) =
      reconstructed (-432) (s.f:ℝ) (4*s.g) (2304*s.h) (2*r 0) (24*r 1) (4608*r 2) := by
  dsimp only
  have he := recover_fiber s.N (-1) (-s.N.det^2) (s.N.det^6) s.w (changeBasis *ᵥ r)
  rw [← hB,changeBasis_adj,mulVec_smul,F_scale,s.determinant,
    show -s.N.det^2*s.N.det^6 = -s.N.det^8 by ring] at he
  have hf := real_scale s.w (changeBasis *ᵥ r) _ _ _ _ s.determinant
    s.values.1 s.values.2.1 s.values.2.2
  rw [changeBasis_vec] at hf he
  rw [s.shape]
  simp only [neg_mul,mul_neg,one_mul,neg_neg] at he hf
  rw [mul_neg]
  exact he.trans hf.symm

private theorem Candidate.scale_det (s : Candidate a b c) (B : M ℝ)
    (hB : changeBasis * B = diagonal ![(-1:ℝ),-s.N.det^2,s.N.det^6] *
      (jacobian 1 (s.w 0) (s.w 1) (s.w 2)*s.N)) :
    B.det^2 = 49*(relation s.f s.g s.h:ℝ) := by
  have he := congrArg Matrix.det hB
  rw [det_mul,det_changeBasis,det_mul,det_mul,det_diagonal,Fin.prod_univ_three] at he
  simp at he
  have hv : B.det =
      7*(s.N.det^9*(jacobian 1 (s.w 0) (s.w 1) (s.w 2)).det / (14*110592)) := by
    linear_combination (1/221184)*he
  rw [hv,mul_pow,s.det_relation]
  norm_num

private theorem cast_encoded (f g h : ℤ) (r : V ℤ) :
    (encoded f g h r : ℝ) =
      reconstructed (-432) (f:ℝ) (4*g) (2304*h) (2*r 0) (24*r 1) (4608*r 2) := by
  change Int.castRingHom ℝ (reconstructed (-432) f (4*g) (2304*h) (2*r 0) (24*r 1) (4608*r 2)) = _
  rw [map_reconstructed]
  simp

private theorem cast_redZ (t c p q : ℤ) (u : V ℤ) :
    ((red t c (3*p) (2*q) (u 0) (u 1) (u 2) : ℤ) : ℝ) =
      red (t:ℝ) c (3*p) (2*q) (u 0) (u 1) (u 2) := by
  simp [red]

theorem Candidate.lattice_recovery (s : Candidate a b c) (B : M ℤ)
    (hB : diagonal ![(2:ℝ),24,4608] * B.map (Int.castRingHom ℝ) =
      diagonal ![(-1:ℝ),-s.N.det^2,s.N.det^6] * (jacobian 1 (s.w 0) (s.w 1) (s.w 2)*s.N)) :
    B.det^2 = 49*relation s.f s.g s.h ∧ ∀ r : V ℤ, let u := B.adjugate *ᵥ r
      221184^4*red s.t c (3*s.p) (2*s.q) (u 0) (u 1) (u 2) = encoded s.f s.g s.h r := by
  let φ := Int.castRingHom ℝ
  have hd : ((B.det:ℤ):ℝ)^2 = 49*(relation s.f s.g s.h:ℝ) := by
    change (φ B.det)^2 = _
    rw [RingHom.map_det]
    exact s.scale_det _ hB
  refine ⟨by exact_mod_cast hd,fun r => ?_⟩
  have hv : (fun i => ((B.adjugate *ᵥ r) i : ℝ)) =
      (B.map φ).adjugate *ᵥ (fun i => (r i:ℝ)) := by
    have he : B.adjugate.map φ = (B.map φ).adjugate := φ.map_adjugate B
    rw [← he]
    exact funext (φ.map_mulVec B.adjugate r)
  dsimp only
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_mul,Int.cast_pow,Int.cast_ofNat,cast_redZ,cast_encoded]
  have h := s.scale_adj (B.map φ) hB (fun i => (r i : ℝ))
  rw [← hv] at h
  exact h

end FctCubeSeven.HK


namespace FctCubeSeven.HK
open Matrix Octic.Pull Kron

/-!
Identification with the reference quartics in Poonen, Schaefer
and Stoll, Table 2. The integer matrices are divided by their
content and the omitted fourth powers are absorbed into the
multiplier. Testing the fifteen quartic basis directions suffices
by the two interpolation identities below.
-/

structure Mark where
  idx : Fin 10
  f : ℤ
  g : ℤ
  h : ℤ
  d : ℤ
  A : M ℤ

def mark (i : Fin 19) : Mark :=
  ![⟨3,-2,-11,-1067,5308416,
     !![-107940096,3401280,-1;
       -259294464,-5686080,71;
       6031872,-1370880,42]⟩,
   ⟨3,0,1,0,5308416,
     !![0,0,-1;
       0,-1344,0;
       -32256,0,0]⟩,
   ⟨3,0,9,3240,34828517376,
     !![35707392,-1451520,3;
       -121056768,-1124928,-4;
       63576576,326592,-7]⟩,
   ⟨3,0,49,0,73475310438383616,
     !![0,65856,0;
       0,0,1;
       11063808,0,0]⟩,
   ⟨3,0,64,0,22799473113563136,
     !![0,0,-1;
       0,-344064,0;
       -33030144,0,0]⟩,
   ⟨4,0,24,-1472,19327352832,
     !![-774144,-741888,-9;
       12386304,96768,-2;
       57286656,741888,9]⟩,
   ⟨6,-3,72,32400,557256278016,
     !![89081856,-445824,-5;
       -485720064,8118144,-19;
       999309312,891648,10]⟩,
   ⟨6,0,8,64,21743271936,
     !![1548288,0,0;
       1032192,-21504,-1;
       516096,21504,-2]⟩,
   ⟨6,0,65,-1414,5308416,
     !![4049708544,-5701248,-195;
       9199749888,3800832,130;
       2383750656,-46030656,-9]⟩,
   ⟨7,0,1,2,2654208,
     !![64512,-2688,1;
       32256,2688,-1;
       -32256,1344,1]⟩,
   ⟨7,0,64,32768,11399736556781568,
     !![66060288,-688128,1;
       33030144,688128,-1;
       -33030144,344064,1]⟩,
   ⟨8,0,9,-162,17414258688,
     !![1741824,72576,3;
       870912,0,0;
       870912,36288,1]⟩,
   ⟨8,1,4,40,42467328,
     !![-2174976,-110976,-1;
       -2727936,194304,-6;
       3244032,-27648,-8]⟩,
   ⟨8,2,1,-16,2654208,
     !![7764480,-213312,-20;
       -1552896,603648,4;
       8676864,364224,21]⟩,
   ⟨9,-4,-16,-11836,33036353667072,
     !![123079680,1769088,-5;
       3400704,914688,-3;
       -17611776,733824,0]⟩,
   ⟨9,-2,-4,193,10616832,
     !![25972992,-1126848,16;
       6179328,-174912,3;
       17733888,-699648,12]⟩,
   ⟨9,0,2,17,10616832,
     !![-112896,13440,3;
       838656,22848,-2;
       -306432,22848,-2]⟩,
   ⟨9,0,72,23652,1114512556032,
     !![827366400,5443200,-1;
       -458099712,145152,11;
       155022336,-5298048,12]⟩,
   ⟨4,-1,18,796,19327352832,
     !![34311168,139392,3;
       38513664,-169344,7;
       1299456,-139392,-3]⟩] i

private def markAt (p : Mark) (j : Fin 15) : Prop :=
  let r := dirs j
  let u := p.A *ᵥ r
  reconstructed (-432) p.f (4*p.g) (2304*p.h) (r 0) (r 1) (r 2) =
    p.d * model p.idx.castSucc (u 0) (u 1) (u 2)

set_option maxHeartbeats 4500000 in
private theorem marks_checked : ∀ i : Fin 19, (mark i).A.det ≠ 0 ∧
    (mark i).d ≠ 0 ∧ ∀ j : Fin 15, markAt (mark i) j := by
  simp only [markAt,det_fin_three]
  decide +kernel

private def node (i : Fin 15) : V ℚ := fun j => dirs i j

private def dual15 (x y z : ℚ) : Fin 15 → ℚ :=
  ![12*x*(x-y-2*z)*(2*x^2+x*y-y^2-2*z^2),
    12*y*(4*x^3-2*x^2*y-2*x^2*z-4*x*y^2+2*x*y*z+2*x*z^2+2*y^3-y^2*z-2*y*z^2+z^3),
    12*z*(x^3-2*x^2*y-2*x^2*z+2*x*y^2+2*x*y*z-x*z^2+4*y^3-2*y^2*z-4*y*z^2+2*z^3),
    12*x*y*(2*x^2+x*y+x*z-y^2-y*z-2*z^2), -4*x*y*(x-y)*(2*x-y-3*z),
    -4*x*y*(x-y)*(x+y), -12*y*z*(y+z)*(x-2*y+z),
    4*y*z*(6*x^2-3*x*y-3*x*z-2*y^2+3*y*z-z^2),
    -4*y*z*(y-z)*(y+z), -12*x*z*(x^2-x*y-x*z+2*y^2+y*z-2*z^2),
    -4*x*z*(x-z)*(x-3*y-2*z), 4*x*z*(x-z)*(x+z), 12*x*y*z*(y+z),
    -12*x*y*z*(x-y), -12*x*y*z*(x-z)]

set_option maxHeartbeats 3000000 in
private theorem dual_power (v r : V ℚ) :
    ∑ j, (node j ⬝ᵥ v)^4 * dual15 (r 0) (r 1) (r 2) j =
      24 * (r ⬝ᵥ v)^4 := by
  simp [node,dirs,dotProduct,Fin.sum_univ_succ,dual15]
  ring

private theorem dual_quart (p : Powers ℚ) (A : M ℚ) (r : V ℚ) :
    ∑ j, quart p (A *ᵥ node j) * dual15 (r 0) (r 1) (r 2) j =
      24 * quart p (A *ᵥ r) := by
  simp only [quart,Finset.sum_mul]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := dual_power (Aᵀ *ᵥ p.row i) r
  simp only [dotProduct_transpose_mulVec] at h
  simp only [mul_assoc,← Finset.mul_sum,h]
  ring

private theorem dual_model (i : Fin 11) (A : M ℚ) (r : V ℚ) :
    ∑ j, model i ((A *ᵥ node j) 0) ((A *ᵥ node j) 1) ((A *ᵥ node j) 2) *
      dual15 (r 0) (r 1) (r 2) j =
      24 * model i ((A *ᵥ r) 0) ((A *ᵥ r) 1) ((A *ᵥ r) 2) := by
  have h := dual_quart (embed (table i)) A r
  simp only [quart_table,mul_assoc,← Finset.mul_sum] at h
  exact mul_left_cancel₀ (by norm_num : (24:ℚ) ≠ 0) h

set_option maxHeartbeats 3000000 in
private theorem dual_rec (f g h : ℚ) (r : V ℚ) :
    ∑ j, reconstructed (-432) f g h (node j 0) (node j 1) (node j 2) *
      dual15 (r 0) (r 1) (r 2) j =
      24 * reconstructed (-432) f g h (r 0) (r 1) (r 2) := by
  simp [node,dirs,Fin.sum_univ_succ,dual15,reconstructed]
  ring

private theorem model_cast (i : Fin 11) (x y z : ℤ) :
    ((model i x y z:ℤ) : ℚ) = model i (x:ℚ) y z := by
  fin_cases i <;> simp [model]

def Mark.Q (p : Mark) : M ℚ := p.A.map (Int.castRingHom ℚ)

private theorem mark_cast (p : Mark) (j : Fin 15) (he : markAt p j) :
    reconstructed (-432) (p.f:ℚ) (4*p.g) (2304*p.h) (node j 0) (node j 1) (node j 2) =
      p.d * model p.idx.castSucc ((p.Q *ᵥ node j) 0)
        ((p.Q *ᵥ node j) 1) ((p.Q *ᵥ node j) 2) := by
  have h := congrArg (Int.castRingHom ℚ) he
  have hu : (fun i => ((p.A *ᵥ dirs j) i : ℚ)) = p.Q *ᵥ node j :=
    funext ((Int.castRingHom ℚ).map_mulVec p.A (dirs j))
  rw [← hu]
  rw [map_reconstructed,map_mul] at h
  simp [model_cast] at h
  exact h

theorem marked_identity (i : Fin 19) (r : V ℚ) :
    let p := mark i
    reconstructed (-432) (p.f:ℚ) (4*p.g) (2304*p.h) (r 0) (r 1) (r 2) =
      p.d * model p.idx.castSucc ((p.Q *ᵥ r) 0) ((p.Q *ᵥ r) 1) ((p.Q *ᵥ r) 2) := by
  dsimp only
  apply mul_left_cancel₀ (by norm_num : (24:ℚ) ≠ 0)
  rw [← dual_rec,mul_left_comm (24:ℚ) _,← dual_model,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mark_cast _ j ((marks_checked i).2.2 j),mul_assoc]

theorem mark_det (i : Fin 19) : (mark i).Q.det ≠ 0 := by
  change ((Int.castRingHom ℚ).mapMatrix (mark i).A).det ≠ 0
  rw [← RingHom.map_det]
  exact Int.cast_ne_zero.mpr (marks_checked i).1

theorem Candidate.identify {a b c : ℤ} (s : Candidate a b c) (hn : relation s.f s.g s.h ≠ 0)
    (i : Fin 19) (hf : s.f = (mark i).f) (hg : s.g = (mark i).g) (hh : s.h = (mark i).h) :
    ∃ C : M ℚ, C.det ≠ 0 ∧ (mark i).d ≠ 0 ∧ ∀ r : V ℚ, let u := C *ᵥ r
      red (s.t:ℚ) c (3*s.p) (2*s.q) (u 0) (u 1) (u 2) =
        ((mark i).d:ℚ)*fi (mark i).idx r := by
  obtain ⟨C,hC,hR⟩ := s.classify hn
  have hQ := mark_det i
  have hd : (C * (mark i).Q⁻¹).det ≠ 0 := by
    rw [det_mul,det_nonsing_inv,Ring.inverse_eq_inv]
    exact mul_ne_zero hC (inv_ne_zero hQ)
  refine ⟨C * (mark i).Q⁻¹,hd,(marks_checked i).2.1,fun r => ?_⟩
  dsimp only
  rw [← mulVec_mulVec]
  have h := hR ((mark i).Q⁻¹ *ᵥ r)
  dsimp only at h
  rw [h,hf,hg,hh,marked_identity]
  rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hQ),one_mulVec]
  have he := model_twist (K := ℚ) (mark i).idx r
  simpa using congrArg (fun x : ℚ => ((mark i).d:ℚ)*x) he

end FctCubeSeven.HK

/-!
A second frame at a mirror of the Klein invariant quotient.
The columns are the Hessian adjugate applied to the sextic gradient,
the marked vector and the cross product of the two first gradients.
This gives rational maps even where the Jacobian vanishes.
Source for the Klein forms: Poonen, Schaefer and Stoll, section 7.
-/
namespace FctCubeSeven.HK.Mirror
open Matrix Octic Octic.Pull Kron
open Octic.Flex (jacobian grad4 grad6 grad14)

section
variable {k : Type} [CommRing k]

def heavy (x y z : k) :=
  9*x^7*y^2 + 342*x^5*y*z^3 - 225*x^4*y^4*z - 18*x^3*z^6 -
    225*x^2*y^3*z^4 + 171*x*y^6*z^2 - 9*y^9 - 81*y^2*z^7

private theorem cHeavy {x y z u v w : k} {r s t : ℤ}
    (hu : Cert x y z 1 1 u r) (hv : Cert x y z 1 1 v s) (hw : Cert x y z 1 1 w t) :
    Cert x y z 9 1080 (heavy u v w) (heavy r s t) := by
  unfold heavy
  simpa only [Nat.cast_ofNat] using!
    ((((((((((number x y z 9).mul (hu.pow 7)).mul (hv.pow 2)).add
      ((((number x y z 342).mul (hu.pow 5)).mul hv).mul (hw.pow 3))).sub
      ((((number x y z 225).mul (hu.pow 4)).mul (hv.pow 4)).mul hw)).sub
      (((number x y z 18).mul (hu.pow 3)).mul (hw.pow 6))).sub
      ((((number x y z 225).mul (hu.pow 2)).mul (hv.pow 3)).mul (hw.pow 4))).add
      ((((number x y z 171).mul hu).mul (hv.pow 6)).mul (hw.pow 2))).sub
      ((number x y z 9).mul (hv.pow 9))).sub
      (((number x y z 81).mul (hv.pow 2)).mul (hw.pow 7)))
def plane (x y z : k) : M k :=
  !![heavy x y z,x,a02 x y z;
     heavy y z x,y,a12 x y z;
     heavy z x y,z,a22 x y z]
def branch (x y z : k) :=
  rgrad14 x y z*a02 x y z + rgrad14 y z x*a12 x y z + rgrad14 z x y*a22 x y z

private theorem cBranch (x y z : k) :
    Cert x y z 21 4322304 (branch x y z) (branch 1 radix (radix^73)) := by
  exact ((((crgrad14 (first x y z) (second x y z) (third x y z)).mul (ca02 x y z)).add
      ((crgrad14 (second x y z) (third x y z) (first x y z)).mul (ca12 x y z))).add
      ((crgrad14 (third x y z) (first x y z) (second x y z)).mul (ca22 x y z)))

private theorem p103 (x y z : k) :
    Cert x y z 33 190253629440 (7 * piece103 (plane x y z)) (7 * piece103 (plane 1 radix (radix^73))) := by
  unfold piece103
  simpa only [Nat.cast_ofNat] using!
    ((number x y z 7).mul ((((((((((number x y z 3).mul (cHeavy (first x y z) (second x y z) (third x y z))).mul (ca02 x y z)).mul (ca02 x y z)).mul (ca12 x y z)).add
      (((((number x y z 3).mul (cHeavy (second x y z) (third x y z) (first x y z))).mul (ca12 x y z)).mul (ca12 x y z)).mul (ca22 x y z))).add
      (((((number x y z 3).mul (ca02 x y z)).mul (cHeavy (third x y z) (first x y z) (second x y z))).mul (ca22 x y z)).mul (ca22 x y z))).add
      ((((ca02 x y z).mul (ca02 x y z)).mul (ca02 x y z)).mul (cHeavy (second x y z) (third x y z) (first x y z)))).add
      ((((ca12 x y z).mul (ca12 x y z)).mul (ca12 x y z)).mul (cHeavy (third x y z) (first x y z) (second x y z)))).add
      ((((cHeavy (first x y z) (second x y z) (third x y z)).mul (ca22 x y z)).mul (ca22 x y z)).mul (ca22 x y z))))
def b103 (x y z : k) :=
    (branch x y z)*(-
    378*(rphi6 x y z)^2+
    72*(rklein x y z)^3)
private theorem e103 (x y z : k) :
    Cert x y z 33 112967737344 (b103 x y z) (b103 1 radix (radix^73)) := by
  unfold b103
  simpa only [Nat.cast_ofNat] using!
    ((cBranch x y z).mul (((number x y z 378).neg.mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 2)).add
      ((number x y z 72).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 3))))

theorem v103 (x y z : k) : 7 * piece103 (plane x y z) = b103 x y z := by
  apply agree (p103 x y z) (e103 x y z)
  · decide
  · decide +kernel
  · decide +kernel

private theorem p112 (x y z : k) :
    Cert x y z 26 637009920 (piece112 (plane x y z)) (piece112 (plane 1 radix (radix^73))) := by
  unfold piece112
  simpa only [Nat.cast_ofNat] using!
    (((((((((((((number x y z 6).mul (cHeavy (first x y z) (second x y z) (third x y z))).mul (first x y z)).mul (ca02 x y z)).mul (ca12 x y z)).add
      (((((number x y z 6).mul (cHeavy (second x y z) (third x y z) (first x y z))).mul (second x y z)).mul (ca12 x y z)).mul (ca22 x y z))).add
      (((((number x y z 6).mul (ca02 x y z)).mul (cHeavy (third x y z) (first x y z) (second x y z))).mul (third x y z)).mul (ca22 x y z))).add
      (((((number x y z 3).mul (cHeavy (first x y z) (second x y z) (third x y z))).mul (ca02 x y z)).mul (ca02 x y z)).mul (second x y z))).add
      (((((number x y z 3).mul (cHeavy (second x y z) (third x y z) (first x y z))).mul (ca12 x y z)).mul (ca12 x y z)).mul (third x y z))).add
      (((((number x y z 3).mul (first x y z)).mul (cHeavy (third x y z) (first x y z) (second x y z))).mul (ca22 x y z)).mul (ca22 x y z))).add
      (((((number x y z 3).mul (first x y z)).mul (ca02 x y z)).mul (ca02 x y z)).mul (cHeavy (second x y z) (third x y z) (first x y z)))).add
      (((((number x y z 3).mul (second x y z)).mul (ca12 x y z)).mul (ca12 x y z)).mul (cHeavy (third x y z) (first x y z) (second x y z)))).add
      (((((number x y z 3).mul (cHeavy (first x y z) (second x y z) (third x y z))).mul (third x y z)).mul (ca22 x y z)).mul (ca22 x y z)))
def b112 (x y z : k) :=
    -648*(rphi6 x y z)^2*(rphi14 x y z)-
    37152*(rklein x y z)^2*(rphi6 x y z)^3-
    432*(rklein x y z)^3*(rphi14 x y z)+
    6912*(rklein x y z)^5*(rphi6 x y z)
private theorem e112 (x y z : k) :
    Cert x y z 26 312797376 (b112 x y z) (b112 1 radix (radix^73)) := by
  unfold b112
  simpa only [Nat.cast_ofNat] using!
    ((((((number x y z 648).neg.mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 2)).mul (crphi14 (first x y z) (second x y z) (third x y z))).sub
      (((number x y z 37152).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 2)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 3))).sub
      (((number x y z 432).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 3)).mul (crphi14 (first x y z) (second x y z) (third x y z)))).add
      (((number x y z 6912).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 5)).mul (crphi6 (first x y z) (second x y z) (third x y z))))

theorem v112 (x y z : k) : piece112 (plane x y z) = b112 x y z := by
  apply agree (p112 x y z) (e112 x y z)
  · decide
  · decide +kernel
  · decide +kernel

private theorem p121 (x y z : k) :
    Cert x y z 19 4976640 (piece121 (plane x y z)) (piece121 (plane 1 radix (radix^73))) := by
  unfold piece121
  simpa only [Nat.cast_ofNat] using!
    (((((((((((((number x y z 3).mul (cHeavy (first x y z) (second x y z) (third x y z))).mul (first x y z)).mul (first x y z)).mul (ca12 x y z)).add
      (((((number x y z 3).mul (cHeavy (second x y z) (third x y z) (first x y z))).mul (second x y z)).mul (second x y z)).mul (ca22 x y z))).add
      (((((number x y z 3).mul (ca02 x y z)).mul (cHeavy (third x y z) (first x y z) (second x y z))).mul (third x y z)).mul (third x y z))).add
      (((((number x y z 6).mul (cHeavy (first x y z) (second x y z) (third x y z))).mul (first x y z)).mul (ca02 x y z)).mul (second x y z))).add
      (((((number x y z 6).mul (cHeavy (second x y z) (third x y z) (first x y z))).mul (second x y z)).mul (ca12 x y z)).mul (third x y z))).add
      (((((number x y z 6).mul (first x y z)).mul (cHeavy (third x y z) (first x y z) (second x y z))).mul (third x y z)).mul (ca22 x y z))).add
      (((((number x y z 3).mul (first x y z)).mul (first x y z)).mul (ca02 x y z)).mul (cHeavy (second x y z) (third x y z) (first x y z)))).add
      (((((number x y z 3).mul (second x y z)).mul (second x y z)).mul (ca12 x y z)).mul (cHeavy (third x y z) (first x y z) (second x y z)))).add
      (((((number x y z 3).mul (cHeavy (first x y z) (second x y z) (third x y z))).mul (third x y z)).mul (third x y z)).mul (ca22 x y z)))

theorem v121 (x y z : k) : piece121 (plane x y z) = 0 := by
  apply (p121 x y z).vanish
  · decide
  · decide +kernel
  · decide +kernel

private theorem p130 (x y z : k) :
    Cert x y z 12 12960 (piece130 (plane x y z)) (piece130 (plane 1 radix (radix^73))) := by
  unfold piece130
  simpa only [Nat.cast_ofNat] using!
    ((((((((((number x y z 3).mul (cHeavy (first x y z) (second x y z) (third x y z))).mul (first x y z)).mul (first x y z)).mul (second x y z)).add
      (((((number x y z 3).mul (cHeavy (second x y z) (third x y z) (first x y z))).mul (second x y z)).mul (second x y z)).mul (third x y z))).add
      (((((number x y z 3).mul (first x y z)).mul (cHeavy (third x y z) (first x y z) (second x y z))).mul (third x y z)).mul (third x y z))).add
      ((((first x y z).mul (first x y z)).mul (first x y z)).mul (cHeavy (second x y z) (third x y z) (first x y z)))).add
      ((((second x y z).mul (second x y z)).mul (second x y z)).mul (cHeavy (third x y z) (first x y z) (second x y z)))).add
      ((((cHeavy (first x y z) (second x y z) (third x y z)).mul (third x y z)).mul (third x y z)).mul (third x y z)))
def b130 (x y z : k) :=
    -108*(rphi6 x y z)^2
private theorem e130 (x y z : k) :
    Cert x y z 12 6912 (b130 x y z) (b130 1 radix (radix^73)) := by
  unfold b130
  simpa only [Nat.cast_ofNat] using!
    ((number x y z 108).neg.mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 2))

theorem v130 (x y z : k) : piece130 (plane x y z) = b130 x y z := by
  apply agree (p130 x y z) (e130 x y z)
  · decide
  · decide +kernel
  · decide +kernel

private theorem p202 (x y z : k) :
    Cert x y z 34 343985356800 (piece202 (plane x y z)) (piece202 (plane 1 radix (radix^73))) := by
  unfold piece202
  simpa only [Nat.cast_ofNat] using!
    ((((((((((number x y z 3).mul (cHeavy (first x y z) (second x y z) (third x y z))).mul (cHeavy (first x y z) (second x y z) (third x y z))).mul (ca02 x y z)).mul (ca12 x y z)).add
      (((((number x y z 3).mul (cHeavy (second x y z) (third x y z) (first x y z))).mul (cHeavy (second x y z) (third x y z) (first x y z))).mul (ca12 x y z)).mul (ca22 x y z))).add
      (((((number x y z 3).mul (ca02 x y z)).mul (cHeavy (third x y z) (first x y z) (second x y z))).mul (cHeavy (third x y z) (first x y z) (second x y z))).mul (ca22 x y z))).add
      (((((number x y z 3).mul (cHeavy (first x y z) (second x y z) (third x y z))).mul (ca02 x y z)).mul (ca02 x y z)).mul (cHeavy (second x y z) (third x y z) (first x y z)))).add
      (((((number x y z 3).mul (cHeavy (second x y z) (third x y z) (first x y z))).mul (ca12 x y z)).mul (ca12 x y z)).mul (cHeavy (third x y z) (first x y z) (second x y z)))).add
      (((((number x y z 3).mul (cHeavy (first x y z) (second x y z) (third x y z))).mul (cHeavy (third x y z) (first x y z) (second x y z))).mul (ca22 x y z)).mul (ca22 x y z)))
def b202 (x y z : k) :=
    -1215*(rphi6 x y z)*(rphi14 x y z)^2-
    851472*(rklein x y z)*(rphi6 x y z)^5-
    31104*(rklein x y z)^2*(rphi6 x y z)^2*(rphi14 x y z)+
    497664*(rklein x y z)^4*(rphi6 x y z)^3+
    7776*(rklein x y z)^5*(rphi14 x y z)-
    62208*(rklein x y z)^7*(rphi6 x y z)
private theorem e202 (x y z : k) :
    Cert x y z 34 209749886208 (b202 x y z) (b202 1 radix (radix^73)) := by
  unfold b202
  simpa only [Nat.cast_ofNat] using!
    ((((((((number x y z 1215).neg.mul (crphi6 (first x y z) (second x y z) (third x y z))).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 2)).sub
      (((number x y z 851472).mul (crklein (first x y z) (second x y z) (third x y z))).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 5))).sub
      ((((number x y z 31104).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 2)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 2)).mul (crphi14 (first x y z) (second x y z) (third x y z)))).add
      (((number x y z 497664).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 4)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 3))).add
      (((number x y z 7776).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 5)).mul (crphi14 (first x y z) (second x y z) (third x y z)))).sub
      (((number x y z 62208).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 7)).mul (crphi6 (first x y z) (second x y z) (third x y z))))

theorem v202 (x y z : k) : piece202 (plane x y z) = b202 x y z := by
  apply agree (p202 x y z) (e202 x y z)
  · decide
  · decide +kernel
  · decide +kernel

private theorem p211 (x y z : k) :
    Cert x y z 27 37623398400 (7 * piece211 (plane x y z)) (7 * piece211 (plane 1 radix (radix^73))) := by
  unfold piece211
  simpa only [Nat.cast_ofNat] using!
    ((number x y z 7).mul (((((((((((((number x y z 3).mul (cHeavy (first x y z) (second x y z) (third x y z))).mul (cHeavy (first x y z) (second x y z) (third x y z))).mul (first x y z)).mul (ca12 x y z)).add
      (((((number x y z 3).mul (cHeavy (second x y z) (third x y z) (first x y z))).mul (cHeavy (second x y z) (third x y z) (first x y z))).mul (second x y z)).mul (ca22 x y z))).add
      (((((number x y z 3).mul (ca02 x y z)).mul (cHeavy (third x y z) (first x y z) (second x y z))).mul (cHeavy (third x y z) (first x y z) (second x y z))).mul (third x y z))).add
      (((((number x y z 3).mul (cHeavy (first x y z) (second x y z) (third x y z))).mul (cHeavy (first x y z) (second x y z) (third x y z))).mul (ca02 x y z)).mul (second x y z))).add
      (((((number x y z 3).mul (cHeavy (second x y z) (third x y z) (first x y z))).mul (cHeavy (second x y z) (third x y z) (first x y z))).mul (ca12 x y z)).mul (third x y z))).add
      (((((number x y z 3).mul (first x y z)).mul (cHeavy (third x y z) (first x y z) (second x y z))).mul (cHeavy (third x y z) (first x y z) (second x y z))).mul (ca22 x y z))).add
      (((((number x y z 6).mul (cHeavy (first x y z) (second x y z) (third x y z))).mul (first x y z)).mul (ca02 x y z)).mul (cHeavy (second x y z) (third x y z) (first x y z)))).add
      (((((number x y z 6).mul (cHeavy (second x y z) (third x y z) (first x y z))).mul (second x y z)).mul (ca12 x y z)).mul (cHeavy (third x y z) (first x y z) (second x y z)))).add
      (((((number x y z 6).mul (cHeavy (first x y z) (second x y z) (third x y z))).mul (cHeavy (third x y z) (first x y z) (second x y z))).mul (third x y z)).mul (ca22 x y z))))
def b211 (x y z : k) :=
    (branch x y z)*(-
    486*(rphi6 x y z))
private theorem e211 (x y z : k) :
    Cert x y z 27 16805117952 (b211 x y z) (b211 1 radix (radix^73)) := by
  unfold b211
  simpa only [Nat.cast_ofNat] using!
    ((cBranch x y z).mul ((number x y z 486).neg.mul (crphi6 (first x y z) (second x y z) (third x y z))))

theorem v211 (x y z : k) : 7 * piece211 (plane x y z) = b211 x y z := by
  apply agree (p211 x y z) (e211 x y z)
  · decide
  · decide +kernel
  · decide +kernel

private theorem p220 (x y z : k) :
    Cert x y z 20 20995200 (piece220 (plane x y z)) (piece220 (plane 1 radix (radix^73))) := by
  unfold piece220
  simpa only [Nat.cast_ofNat] using!
    ((((((((((number x y z 3).mul (cHeavy (first x y z) (second x y z) (third x y z))).mul (cHeavy (first x y z) (second x y z) (third x y z))).mul (first x y z)).mul (second x y z)).add
      (((((number x y z 3).mul (cHeavy (second x y z) (third x y z) (first x y z))).mul (cHeavy (second x y z) (third x y z) (first x y z))).mul (second x y z)).mul (third x y z))).add
      (((((number x y z 3).mul (first x y z)).mul (cHeavy (third x y z) (first x y z) (second x y z))).mul (cHeavy (third x y z) (first x y z) (second x y z))).mul (third x y z))).add
      (((((number x y z 3).mul (cHeavy (first x y z) (second x y z) (third x y z))).mul (first x y z)).mul (first x y z)).mul (cHeavy (second x y z) (third x y z) (first x y z)))).add
      (((((number x y z 3).mul (cHeavy (second x y z) (third x y z) (first x y z))).mul (second x y z)).mul (second x y z)).mul (cHeavy (third x y z) (first x y z) (second x y z)))).add
      (((((number x y z 3).mul (cHeavy (first x y z) (second x y z) (third x y z))).mul (cHeavy (third x y z) (first x y z) (second x y z))).mul (third x y z)).mul (third x y z)))
def b220 (x y z : k) :=
    243*(rphi6 x y z)*(rphi14 x y z)
private theorem e220 (x y z : k) :
    Cert x y z 20 4688928 (b220 x y z) (b220 1 radix (radix^73)) := by
  unfold b220
  simpa only [Nat.cast_ofNat] using!
    (((number x y z 243).mul (crphi6 (first x y z) (second x y z) (third x y z))).mul (crphi14 (first x y z) (second x y z) (third x y z)))

theorem v220 (x y z : k) : piece220 (plane x y z) = b220 x y z := by
  apply agree (p220 x y z) (e220 x y z)
  · decide
  · decide +kernel
  · decide +kernel

private theorem p301 (x y z : k) :
    Cert x y z 35 27088846848000 (14 * piece301 (plane x y z)) (14 * piece301 (plane 1 radix (radix^73))) := by
  unfold piece301
  simpa only [Nat.cast_ofNat] using!
    ((number x y z 14).mul (((((((((cHeavy (first x y z) (second x y z) (third x y z)).mul (cHeavy (first x y z) (second x y z) (third x y z))).mul (cHeavy (first x y z) (second x y z) (third x y z))).mul (ca12 x y z)).add
      ((((cHeavy (second x y z) (third x y z) (first x y z)).mul (cHeavy (second x y z) (third x y z) (first x y z))).mul (cHeavy (second x y z) (third x y z) (first x y z))).mul (ca22 x y z))).add
      ((((ca02 x y z).mul (cHeavy (third x y z) (first x y z) (second x y z))).mul (cHeavy (third x y z) (first x y z) (second x y z))).mul (cHeavy (third x y z) (first x y z) (second x y z)))).add
      (((((number x y z 3).mul (cHeavy (first x y z) (second x y z) (third x y z))).mul (cHeavy (first x y z) (second x y z) (third x y z))).mul (ca02 x y z)).mul (cHeavy (second x y z) (third x y z) (first x y z)))).add
      (((((number x y z 3).mul (cHeavy (second x y z) (third x y z) (first x y z))).mul (cHeavy (second x y z) (third x y z) (first x y z))).mul (ca12 x y z)).mul (cHeavy (third x y z) (first x y z) (second x y z)))).add
      (((((number x y z 3).mul (cHeavy (first x y z) (second x y z) (third x y z))).mul (cHeavy (third x y z) (first x y z) (second x y z))).mul (cHeavy (third x y z) (first x y z) (second x y z))).mul (ca22 x y z))))
def b301 (x y z : k) :=
    (branch x y z)*(-
    729*(rphi14 x y z)+
    5832*(rklein x y z)^2*(rphi6 x y z))
private theorem e301 (x y z : k) :
    Cert x y z 35 9415067332608 (b301 x y z) (b301 1 radix (radix^73)) := by
  unfold b301
  simpa only [Nat.cast_ofNat] using!
    ((cBranch x y z).mul (((number x y z 729).neg.mul (crphi14 (first x y z) (second x y z) (third x y z))).add
      (((number x y z 5832).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 2)).mul (crphi6 (first x y z) (second x y z) (third x y z)))))

theorem v301 (x y z : k) : 14 * piece301 (plane x y z) = b301 x y z := by
  apply agree (p301 x y z) (e301 x y z)
  · decide
  · decide +kernel
  · decide +kernel

private theorem p310 (x y z : k) :
    Cert x y z 28 15116544000 (piece310 (plane x y z)) (piece310 (plane 1 radix (radix^73))) := by
  unfold piece310
  simpa only [Nat.cast_ofNat] using!
    (((((((((cHeavy (first x y z) (second x y z) (third x y z)).mul (cHeavy (first x y z) (second x y z) (third x y z))).mul (cHeavy (first x y z) (second x y z) (third x y z))).mul (second x y z)).add
      ((((cHeavy (second x y z) (third x y z) (first x y z)).mul (cHeavy (second x y z) (third x y z) (first x y z))).mul (cHeavy (second x y z) (third x y z) (first x y z))).mul (third x y z))).add
      ((((first x y z).mul (cHeavy (third x y z) (first x y z) (second x y z))).mul (cHeavy (third x y z) (first x y z) (second x y z))).mul (cHeavy (third x y z) (first x y z) (second x y z)))).add
      (((((number x y z 3).mul (cHeavy (first x y z) (second x y z) (third x y z))).mul (cHeavy (first x y z) (second x y z) (third x y z))).mul (first x y z)).mul (cHeavy (second x y z) (third x y z) (first x y z)))).add
      (((((number x y z 3).mul (cHeavy (second x y z) (third x y z) (first x y z))).mul (cHeavy (second x y z) (third x y z) (first x y z))).mul (second x y z)).mul (cHeavy (third x y z) (first x y z) (second x y z)))).add
      (((((number x y z 3).mul (cHeavy (first x y z) (second x y z) (third x y z))).mul (cHeavy (third x y z) (first x y z) (second x y z))).mul (cHeavy (third x y z) (first x y z) (second x y z))).mul (third x y z)))
def b310 (x y z : k) :=
    -729*(rphi14 x y z)^2-
    501552*(rklein x y z)*(rphi6 x y z)^4-
    5832*(rklein x y z)^2*(rphi6 x y z)*(rphi14 x y z)+
    93312*(rklein x y z)^4*(rphi6 x y z)^2
private theorem e310 (x y z : k) :
    Cert x y z 28 11900744208 (b310 x y z) (b310 1 radix (radix^73)) := by
  unfold b310
  simpa only [Nat.cast_ofNat] using!
    (((((number x y z 729).neg.mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 2)).sub
      (((number x y z 501552).mul (crklein (first x y z) (second x y z) (third x y z))).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 4))).sub
      ((((number x y z 5832).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 2)).mul (crphi6 (first x y z) (second x y z) (third x y z))).mul (crphi14 (first x y z) (second x y z) (third x y z)))).add
      (((number x y z 93312).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 4)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 2)))

theorem v310 (x y z : k) : piece310 (plane x y z) = b310 x y z := by
  apply agree (p310 x y z) (e310 x y z)
  · decide
  · decide +kernel
  · decide +kernel

private theorem p400 (x y z : k) :
    Cert x y z 36 4081466880000 (piece400 (plane x y z)) (piece400 (plane 1 radix (radix^73))) := by
  exact ((((((cHeavy (first x y z) (second x y z) (third x y z)).mul (cHeavy (first x y z) (second x y z) (third x y z))).mul (cHeavy (first x y z) (second x y z) (third x y z))).mul (cHeavy (second x y z) (third x y z) (first x y z))).add
      ((((cHeavy (second x y z) (third x y z) (first x y z)).mul (cHeavy (second x y z) (third x y z) (first x y z))).mul (cHeavy (second x y z) (third x y z) (first x y z))).mul (cHeavy (third x y z) (first x y z) (second x y z)))).add
      ((((cHeavy (first x y z) (second x y z) (third x y z)).mul (cHeavy (third x y z) (first x y z) (second x y z))).mul (cHeavy (third x y z) (first x y z) (second x y z))).mul (cHeavy (third x y z) (first x y z) (second x y z))))
def b400 (x y z : k) :=
    5038848*(rphi6 x y z)^6-
    236196*(rklein x y z)*(rphi6 x y z)^3*(rphi14 x y z)-
    6561*(rklein x y z)^2*(rphi14 x y z)^2+
    1154736*(rklein x y z)^3*(rphi6 x y z)^4+
    104976*(rklein x y z)^4*(rphi6 x y z)*(rphi14 x y z)-
    419904*(rklein x y z)^6*(rphi6 x y z)^2
private theorem e400 (x y z : k) :
    Cert x y z 36 2850872807952 (b400 x y z) (b400 1 radix (radix^73)) := by
  unfold b400
  simpa only [Nat.cast_ofNat] using!
    (((((((number x y z 5038848).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 6)).sub
      ((((number x y z 236196).mul (crklein (first x y z) (second x y z) (third x y z))).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 3)).mul (crphi14 (first x y z) (second x y z) (third x y z)))).sub
      (((number x y z 6561).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 2)).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 2))).add
      (((number x y z 1154736).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 3)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 4))).add
      ((((number x y z 104976).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 4)).mul (crphi6 (first x y z) (second x y z) (third x y z))).mul (crphi14 (first x y z) (second x y z) (third x y z)))).sub
      (((number x y z 419904).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 6)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 2)))

theorem v400 (x y z : k) : piece400 (plane x y z) = b400 x y z := by
  apply agree (p400 x y z) (e400 x y z)
  · decide
  · decide +kernel
  · decide +kernel

private theorem p040 (x y z : k) :
    Cert x y z 4 3 (piece040 (plane x y z)) (piece040 (plane 1 radix (radix^73))) := by
  exact ((((((first x y z).mul (first x y z)).mul (first x y z)).mul (second x y z)).add
      ((((second x y z).mul (second x y z)).mul (second x y z)).mul (third x y z))).add
      ((((first x y z).mul (third x y z)).mul (third x y z)).mul (third x y z)))
def b040 (x y z : k) :=
    (rklein x y z)
private theorem e040 (x y z : k) :
    Cert x y z 4 3 (b040 x y z) (b040 1 radix (radix^73)) := by
  exact (crklein (first x y z) (second x y z) (third x y z))

theorem v040 (x y z : k) : piece040 (plane x y z) = b040 x y z := by
  apply agree (p040 x y z) (e040 x y z)
  · decide
  · decide +kernel
  · decide +kernel

private theorem p031 (x y z : k) :
    Cert x y z 11 1536 (piece031 (plane x y z)) (piece031 (plane 1 radix (radix^73))) := by
  unfold piece031
  simpa only [Nat.cast_ofNat] using!
    (((((((((first x y z).mul (first x y z)).mul (first x y z)).mul (ca12 x y z)).add
      ((((second x y z).mul (second x y z)).mul (second x y z)).mul (ca22 x y z))).add
      ((((ca02 x y z).mul (third x y z)).mul (third x y z)).mul (third x y z))).add
      (((((number x y z 3).mul (first x y z)).mul (first x y z)).mul (ca02 x y z)).mul (second x y z))).add
      (((((number x y z 3).mul (second x y z)).mul (second x y z)).mul (ca12 x y z)).mul (third x y z))).add
      (((((number x y z 3).mul (first x y z)).mul (third x y z)).mul (third x y z)).mul (ca22 x y z)))

theorem v031 (x y z : k) : piece031 (plane x y z) = 0 := by
  apply (p031 x y z).vanish
  · decide
  · decide +kernel
  · decide +kernel

private theorem p022 (x y z : k) :
    Cert x y z 18 294912 (piece022 (plane x y z)) (piece022 (plane 1 radix (radix^73))) := by
  unfold piece022
  simpa only [Nat.cast_ofNat] using!
    ((((((((((number x y z 3).mul (first x y z)).mul (first x y z)).mul (ca02 x y z)).mul (ca12 x y z)).add
      (((((number x y z 3).mul (second x y z)).mul (second x y z)).mul (ca12 x y z)).mul (ca22 x y z))).add
      (((((number x y z 3).mul (ca02 x y z)).mul (third x y z)).mul (third x y z)).mul (ca22 x y z))).add
      (((((number x y z 3).mul (first x y z)).mul (ca02 x y z)).mul (ca02 x y z)).mul (second x y z))).add
      (((((number x y z 3).mul (second x y z)).mul (ca12 x y z)).mul (ca12 x y z)).mul (third x y z))).add
      (((((number x y z 3).mul (first x y z)).mul (third x y z)).mul (ca22 x y z)).mul (ca22 x y z)))
def b022 (x y z : k) :=
    108*(rphi6 x y z)^3-
    6*(rklein x y z)*(rphi14 x y z)
private theorem e022 (x y z : k) :
    Cert x y z 18 98712 (b022 x y z) (b022 1 radix (radix^73)) := by
  unfold b022
  simpa only [Nat.cast_ofNat] using!
    (((number x y z 108).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 3)).sub
      (((number x y z 6).mul (crklein (first x y z) (second x y z) (third x y z))).mul (crphi14 (first x y z) (second x y z) (third x y z))))

theorem v022 (x y z : k) : piece022 (plane x y z) = b022 x y z := by
  apply agree (p022 x y z) (e022 x y z)
  · decide
  · decide +kernel
  · decide +kernel

private theorem p013 (x y z : k) :
    Cert x y z 25 176160768 (7 * piece013 (plane x y z)) (7 * piece013 (plane 1 radix (radix^73))) := by
  unfold piece013
  simpa only [Nat.cast_ofNat] using!
    ((number x y z 7).mul ((((((((((number x y z 3).mul (first x y z)).mul (ca02 x y z)).mul (ca02 x y z)).mul (ca12 x y z)).add
      (((((number x y z 3).mul (second x y z)).mul (ca12 x y z)).mul (ca12 x y z)).mul (ca22 x y z))).add
      (((((number x y z 3).mul (ca02 x y z)).mul (third x y z)).mul (ca22 x y z)).mul (ca22 x y z))).add
      ((((ca02 x y z).mul (ca02 x y z)).mul (ca02 x y z)).mul (second x y z))).add
      ((((ca12 x y z).mul (ca12 x y z)).mul (ca12 x y z)).mul (third x y z))).add
      ((((first x y z).mul (ca22 x y z)).mul (ca22 x y z)).mul (ca22 x y z))))
def b013 (x y z : k) :=
    (branch x y z)*(-
    4*(rklein x y z))
private theorem e013 (x y z : k) :
    Cert x y z 25 51867648 (b013 x y z) (b013 1 radix (radix^73)) := by
  unfold b013
  simpa only [Nat.cast_ofNat] using!
    ((cBranch x y z).mul ((number x y z 4).neg.mul (crklein (first x y z) (second x y z) (third x y z))))

theorem v013 (x y z : k) : 7 * piece013 (plane x y z) = b013 x y z := by
  apply agree (p013 x y z) (e013 x y z)
  · decide
  · decide +kernel
  · decide +kernel

private theorem p004 (x y z : k) :
    Cert x y z 32 805306368 (piece004 (plane x y z)) (piece004 (plane 1 radix (radix^73))) := by
  exact ((((((ca02 x y z).mul (ca02 x y z)).mul (ca02 x y z)).mul (ca12 x y z)).add
      ((((ca12 x y z).mul (ca12 x y z)).mul (ca12 x y z)).mul (ca22 x y z))).add
      ((((ca02 x y z).mul (ca22 x y z)).mul (ca22 x y z)).mul (ca22 x y z)))
def b004 (x y z : k) :=
    -108*(rphi6 x y z)^3*(rphi14 x y z)-
    3*(rklein x y z)*(rphi14 x y z)^2-
    11376*(rklein x y z)^2*(rphi6 x y z)^4+
    32*(rklein x y z)^3*(rphi6 x y z)*(rphi14 x y z)+
    3392*(rklein x y z)^5*(rphi6 x y z)^2-
    256*(rklein x y z)^8
private theorem e004 (x y z : k) :
    Cert x y z 32 676202256 (b004 x y z) (b004 1 radix (radix^73)) := by
  unfold b004
  simpa only [Nat.cast_ofNat] using!
    ((((((((number x y z 108).neg.mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 3)).mul (crphi14 (first x y z) (second x y z) (third x y z))).sub
      (((number x y z 3).mul (crklein (first x y z) (second x y z) (third x y z))).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 2))).sub
      (((number x y z 11376).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 2)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 4))).add
      ((((number x y z 32).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 3)).mul (crphi6 (first x y z) (second x y z) (third x y z))).mul (crphi14 (first x y z) (second x y z) (third x y z)))).add
      (((number x y z 3392).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 5)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 2))).sub
      ((number x y z 256).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 8)))

theorem v004 (x y z : k) : piece004 (plane x y z) = b004 x y z := by
  apply agree (p004 x y z) (e004 x y z)
  · decide
  · decide +kernel
  · decide +kernel

def full (d f g h x y z : k) :=
    -648*g^2*h*x*y*z^2+
    37152*f^2*g^3*d*x*y*z^2+
    432*f^3*h*d*x*y*z^2+
    6912*f^5*g*d^2*x*y*z^2-
    108*g^2*x*y^3-
    1215*g*h^2*x^2*z^2+
    851472*f*g^5*d*x^2*z^2+
    31104*f^2*g^2*h*d*x^2*z^2+
    497664*f^4*g^3*d^2*x^2*z^2+
    7776*f^5*h*d^2*x^2*z^2+
    62208*f^7*g*d^3*x^2*z^2+
    243*g*h*x^2*y^2-
    729*h^2*x^3*y+
    501552*f*g^4*d*x^3*y+
    5832*f^2*g*h*d*x^3*y+
    93312*f^4*g^2*d^2*x^3*y-
    5038848*g^6*d*x^4+
    236196*f*g^3*h*d*x^4+
    6561*f^2*h^2*d*x^4+
    1154736*f^3*g^4*d^2*x^4+
    104976*f^4*g*h*d^2*x^4+
    419904*f^6*g^2*d^3*x^4+
    1*f*y^4+
    108*g^3*y^2*z^2-
    6*f*h*y^2*z^2-
    108*g^3*h*z^4-
    3*f*h^2*z^4+
    11376*f^2*g^4*d*z^4-
    32*f^3*g*h*d*z^4+
    3392*f^5*g^2*d^2*z^4+
    256*f^8*d^3*z^4

def plain (f g h x y z : k) :=
    -648*g^2*h*x*y*z^2-
    37152*f^2*g^3*x*y*z^2-
    432*f^3*h*x*y*z^2+
    6912*f^5*g*x*y*z^2-
    108*g^2*x*y^3-
    1215*g*h^2*x^2*z^2-
    851472*f*g^5*x^2*z^2-
    31104*f^2*g^2*h*x^2*z^2+
    497664*f^4*g^3*x^2*z^2+
    7776*f^5*h*x^2*z^2-
    62208*f^7*g*x^2*z^2+
    243*g*h*x^2*y^2-
    729*h^2*x^3*y-
    501552*f*g^4*x^3*y-
    5832*f^2*g*h*x^3*y+
    93312*f^4*g^2*x^3*y+
    5038848*g^6*x^4-
    236196*f*g^3*h*x^4-
    6561*f^2*h^2*x^4+
    1154736*f^3*g^4*x^4+
    104976*f^4*g*h*x^4-
    419904*f^6*g^2*x^4+
    1*f*y^4+
    108*g^3*y^2*z^2-
    6*f*h*y^2*z^2-
    108*g^3*h*z^4-
    3*f*h^2*z^4-
    11376*f^2*g^4*z^4+
    32*f^3*g*h*z^4+
    3392*f^5*g^2*z^4-
    256*f^8*z^4

set_option maxHeartbeats 900000 in
theorem scale_full (d f g h x y z : k) :
    full (d^4) (-f) (-d^2*g) (d^6*h) x y z =
      -plain f g h (-d^4*x) y (d^3*z) := by
  unfold full plain
  ring

def reduced (g h x y z : k) :=
    -648*g^2*h*x*y*z^2-
    108*g^2*x*y^3-
    1215*g*h^2*x^2*z^2+
    243*g*h*x^2*y^2-
    729*h^2*x^3*y+
    5038848*g^6*x^4+
    108*g^3*y^2*z^2-
    108*g^3*h*z^4
def lifted (d g h x y z : k) :=
    -648*g^2*h*x*y*z^2-
    108*g^2*x*y^3-
    1215*g*h^2*x^2*z^2+
    243*g*h*x^2*y^2-
    729*h^2*x^3*y-
    5038848*g^6*d*x^4+
    108*g^3*y^2*z^2-
    108*g^3*h*z^4

theorem full_zero (d g h x y z : k) : full d 0 g h x y z = lifted d g h x y z := by
  simp [full,lifted]

theorem scale (d g h x y z : k) :
    lifted (d^4) (-d^2*g) (d^6*h) x y z =
      -reduced g h (-d^4*x) y (d^3*z) := by
  unfold lifted reduced
  ring

end
variable {k : Type} [Field k]

set_option maxHeartbeats 1600000 in
theorem plane_det (x y z : k) :
    (plane x y z).det = -648*phi6 x y z^3 + 36*klein x y z*phi14 x y z := by
  rw [det_fin_three]
  simp [plane,heavy,a02,a12,a22,rgrad4,rgrad6,klein,phi6,phi14]
  ring

set_option maxHeartbeats 1200000 in
theorem branch_eq (x y z : k) : branch x y z = (jacobian 1 x y z).det := by
  rw [det_fin_three]
  simp [branch,jacobian,a02,a12,a22,rgrad4,rgrad6,rgrad14,grad4,grad6,grad14]
  ring

set_option maxHeartbeats 1400000 in
theorem mirror (x y z : ℝ) (q : V ℝ)
    (ht : (jacobian 1 x y z).det = 0) :
    F (plane x y z *ᵥ q) = plain (klein x y z) (phi6 x y z) (phi14 x y z) (q 0) (q 1) (q 2) := by
  have hb : branch x y z = 0 := (branch_eq x y z).trans ht
  have hk : rklein x y z = klein x y z := rfl
  have hg : rphi6 x y z = phi6 x y z := rfl
  have hj : rphi14 x y z = phi14 x y z := rfl
  have w103 : piece103 (plane x y z) = 0 := by
    have h := v103 x y z
    rw [b103,hb,zero_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  have w211 : piece211 (plane x y z) = 0 := by
    have h := v211 x y z
    rw [b211,hb,zero_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  have w301 : piece301 (plane x y z) = 0 := by
    have h := v301 x y z
    rw [b301,hb,zero_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  have w013 : piece013 (plane x y z) = 0 := by
    have h := v013 x y z
    rw [b013,hb,zero_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  rw [expansion,w103,v112,v121,v130,v202,
    w211,v220,w301,v310,v400,v040,v031,v022,w013,v004]
  simp [b112,b130,b202,b220,b310,b400,b040,b022,b004,hk,hg,hj,plain]
  ring
end FctCubeSeven.HK.Mirror

namespace FctCubeSeven.HK.Mirror
open Matrix Octic Octic.Pull Kron
open Octic.Flex (jacobian grad4 grad6 grad14)

variable {k : Type} [CommRing k]

def xp (f g h : k) :=
  -5*g*h^3-84672*g^8+18288*f*g^5*h-1520*f^2*g^2*h^2+
    525824*f^3*g^6-57280*f^4*g^3*h-224*f^5*h^2-374272*f^6*g^4+
    10496*f^7*g*h+96256*f^9*g^2-8192*f^12

def x4 (d f g h : k) :=
  108*g^3*h+3*f*h^2-11376*f^2*g^4*d+32*f^3*g*h*d-3392*f^5*g^2*d^2-256*f^8*d^3

def x6 (d f g h : k) :=
  5*g*h^3-84672*g^8*d+18288*f*g^5*h*d-1520*f^2*g^2*h^2*d-
    525824*f^3*g^6*d^2+57280*f^4*g^3*h*d^2+224*f^5*h^2*d^2-
    374272*f^6*g^4*d^3+10496*f^7*g*h*d^3-96256*f^9*g^2*d^4-8192*f^12*d^5

theorem x4_scale (d f g h : k) :
    x4 (d^4) (-f) (-d^2*g) (d^6*h) = d^12 * inv004 f g h := by
  unfold x4 inv004
  ring

theorem x6_scale (d f g h : k) :
    x6 (d^4) (-f) (-d^2*g) (d^6*h) = d^20 * xp f g h := by
  unfold x6 xp
  ring

private theorem cX6 (x y z : k) :
    Cert x y z 48 35184372088832
      (rphi6 (a02 x y z) (a12 x y z) (a22 x y z))
      (rphi6 (a02 1 radix (radix^73)) (a12 1 radix (radix^73)) (a22 1 radix (radix^73))) := by
  have u := ca02 x y z
  have v := ca12 x y z
  have w := ca22 x y z
  unfold rphi6
  simpa only [Nat.cast_ofNat] using! ((((u.pow 5).mul w).add ((v.pow 5).mul u)).add
      ((w.pow 5).mul v)).sub ((((number x y z 5).mul (u.pow 2)).mul (v.pow 2)).mul (w.pow 2))

private theorem cXP (x y z : k) :
    Cert x y z 48 22865914828800
      (xp (rklein x y z) (rphi6 x y z) (rphi14 x y z))
      (xp (rklein 1 radix (radix^73)) (rphi6 1 radix (radix^73)) (rphi14 1 radix (radix^73))) := by
  have u := crklein (first x y z) (second x y z) (third x y z)
  have v := crphi6 (first x y z) (second x y z) (third x y z)
  have w := crphi14 (first x y z) (second x y z) (third x y z)
  unfold xp
  simpa only [Nat.cast_ofNat] using!
    (((((((((((((number x y z 5).neg.mul v).mul (w.pow 3)).sub
      ((number x y z 84672).mul (v.pow 8))).add
      ((((number x y z 18288).mul u).mul (v.pow 5)).mul w)).sub
      ((((number x y z 1520).mul (u.pow 2)).mul (v.pow 2)).mul (w.pow 2))).add
      (((number x y z 525824).mul (u.pow 3)).mul (v.pow 6))).sub
      ((((number x y z 57280).mul (u.pow 4)).mul (v.pow 3)).mul w)).sub
      (((number x y z 224).mul (u.pow 5)).mul (w.pow 2))).sub
      (((number x y z 374272).mul (u.pow 6)).mul (v.pow 4))).add
      ((((number x y z 10496).mul (u.pow 7)).mul v).mul w)).add
      (((number x y z 96256).mul (u.pow 9)).mul (v.pow 2))).sub
      ((number x y z 8192).mul (u.pow 12)))

theorem x6_checked (x y z : k) :
    rphi6 (a02 x y z) (a12 x y z) (a22 x y z) =
      xp (rklein x y z) (rphi6 x y z) (rphi14 x y z) := by
  apply agree (cX6 x y z) (cXP x y z)
  · decide
  · decide +kernel
  · decide +kernel

noncomputable def cross (v : V ℝ) : V ℝ :=
  ![a02 (v 0) (v 1) (v 2),a12 (v 0) (v 1) (v 2),a22 (v 0) (v 1) (v 2)]

noncomputable def deriv (v : V ℝ) : V ℝ :=
  ![grad4 (v 0) (v 1) (v 2),grad4 (v 1) (v 2) (v 0),grad4 (v 2) (v 0) (v 1)]

theorem cross_eq (v : V ℝ) : cross v = exterior (deriv v) (G v) := by
  ext i
  fin_cases i <;> simp [cross,exterior,deriv,G,a02,a12,a22,rgrad4,rgrad6,grad4]
  ring

theorem cross_F (v : V ℝ) : F (cross v) = inv004 (F v) (H v) (J v) := by
  have h := verified004 (v 0) (v 1) (v 2)
  change rklein (a02 (v 0) (v 1) (v 2)) (a12 (v 0) (v 1) (v 2)) (a22 (v 0) (v 1) (v 2)) = _
  rw [← show rklein (v 0) (v 1) (v 2) = F v from rfl,
    ← show rphi6 (v 0) (v 1) (v 2) = H v from rfl,
    ← show rphi14 (v 0) (v 1) (v 2) = J v from rfl,←h]
  simp [Kron.adjoint,piece004,rklein]
  ring

theorem cross_H (v : V ℝ) : H (cross v) = xp (F v) (H v) (J v) :=
  x6_checked (v 0) (v 1) (v 2)

theorem scale_cross (u v : V ℝ) (a b : ℝ) :
    exterior (a • u) (b • v) = (a*b) • exterior u v := by
  ext i
  fin_cases i <;> simp [exterior] <;> ring

theorem transform_cross (N : M ℝ) (u v : V ℝ) :
    N *ᵥ exterior (Nᵀ *ᵥ u) (Nᵀ *ᵥ v) = N.det • exterior u v := by
  ext i
  have he := det_volume N u v (Pi.single i 1)
  rw [expand,expand,dotProduct_comm (Nᵀ *ᵥ _),dotProduct_transpose_mulVec,
    single_dotProduct,one_mul,single_dotProduct,one_mul,mul_comm] at he
  exact he

variable {a b c : ℤ}

def CompatibleRows (s : Candidate a b c) (B : M ℤ) : Prop :=
  diagonal ![(2:ℝ),24,4608]*B.map (Int.castRingHom ℝ) =
    diagonal ![(-1:ℝ),-s.N.det^2,s.N.det^6] * (jacobian 1 (s.w 0) (s.w 1) (s.w 2)*s.N)

theorem top_rows (s : Candidate a b c) (B : M ℤ) (hB : CompatibleRows s B) :
    (2:ℝ) • liftV (B 0) = (-1:ℝ) • (s.Nᵀ *ᵥ deriv s.w) ∧
    (24:ℝ) • liftV (B 1) = (-s.N.det^2) • (s.Nᵀ *ᵥ G s.w) := by
  let T := jacobian 1 (s.w 0) (s.w 1) (s.w 2)
  have ht (i : Fin 3) :
      ![(2:ℝ),24,4608] i • liftV (B i) =
        ![(-1:ℝ),-s.N.det^2,s.N.det^6] i • (s.Nᵀ *ᵥ T i) := by
    ext j
    have he := congrArg (fun A : M ℝ => A i j) hB
    rw [diagonal_mul,diagonal_mul] at he
    rw [mulVec_transpose]
    exact he
  have he : T 0 = deriv s.w := by simp [T,jacobian,deriv]; rfl
  have hg : T 1 = G s.w := by simp [T,jacobian,G,grad6]; rfl
  exact ⟨he ▸ ht 0,hg ▸ ht 1⟩

def alt (B : M ℤ) : V ℤ := (48:ℤ) • exterior (B 0) (B 1)

theorem cross_mark (s : Candidate a b c) (B : M ℤ) (hB : CompatibleRows s B) :
    s.N *ᵥ liftV (alt B) = s.N.det^3 • cross s.w := by
  have he : liftV (alt B) = exterior ((2:ℝ) • liftV (B 0)) ((24:ℝ) • liftV (B 1)) := by
    ext i
    fin_cases i <;> simp [liftV,alt,exterior] <;> ring
  rw [he,(top_rows s B hB).1,(top_rows s B hB).2,scale_cross,mulVec_smul,
    transform_cross,smul_smul,cross_eq,show (-1:ℝ) * -s.N.det^2 * s.N.det = s.N.det^3 by ring]

theorem euler (s : Candidate a b c) (B : M ℤ) (hB : CompatibleRows s B) :
    s.v ⬝ᵥ B 0 = 2*s.f ∧ s.v ⬝ᵥ B 1 = s.g := by
  have h₀ := congrArg (fun w => liftV s.v ⬝ᵥ w) (top_rows s B hB).1
  have h₁ := congrArg (fun w => liftV s.v ⬝ᵥ w) (top_rows s B hB).2
  have ef : deriv s.w ⬝ᵥ s.w = 4*F s.w := by
    simp [deriv,grad4,F,klein,dotProduct,Fin.sum_univ_three]
    ring
  have eg : G s.w ⬝ᵥ s.w = 6*H s.w := by
    simp [G,H,phi6,dotProduct,Fin.sum_univ_three]
    ring
  have ef' : (s.f:ℝ) = - F s.w := s.values.1
  have eg' : 4*(s.g:ℝ) = -s.N.det^2 * H s.w := s.values.2.1
  have hc (x : V ℤ) : ((s.v ⬝ᵥ x : ℤ):ℝ) = liftV s.v ⬝ᵥ liftV x :=
    (Int.castRingHom ℝ).map_dotProduct s.v x
  rw [dotProduct_smul,dotProduct_smul,dotProduct_transpose_mulVec,
    show s.N *ᵥ liftV s.v = s.w from rfl,ef,smul_eq_mul,smul_eq_mul] at h₀
  rw [dotProduct_smul,dotProduct_smul,dotProduct_transpose_mulVec,
    show s.N *ᵥ liftV s.v = s.w from rfl,eg,smul_eq_mul,smul_eq_mul] at h₁
  constructor
  · apply Int.cast_injective (α := ℝ)
    rw [hc, Int.cast_mul, Int.cast_ofNat]
    linear_combination h₀ / 2 - 2*ef'
  · apply Int.cast_injective (α := ℝ)
    rw [hc]
    linear_combination h₁ / 24 - eg' / 4

theorem cross_singular (s : Candidate a b c)
    (hs : (s.f = -1 ∧ s.g = -2 ∧ s.h = 4) ∨ (s.f = 3 ∧ s.g = 54 ∧ s.h = 26244)) :
    F (cross s.w) = 0 ∧ H (cross s.w) = 0 := by
  have hn : s.N.det ≠ 0 := by intro h; have he := s.determinant; rw [h] at he; norm_num at he
  have ef : (s.f:ℝ) = -F s.w := s.values.1
  have eg : 4*(s.g:ℝ) = -s.N.det^2*H s.w := s.values.2.1
  have eh : 2304*(s.h:ℝ) = s.N.det^6*J s.w := s.values.2.2
  have h₀ := (x4_scale s.N.det (F s.w) (H s.w) (J s.w)).symm
  have h₁ := (x6_scale s.N.det (F s.w) (H s.w) (J s.w)).symm
  rw [← cross_F,s.determinant,←ef,←eg,←eh] at h₀
  rw [← cross_H,s.determinant,←ef,←eg,←eh] at h₁
  rcases hs with ⟨hf,hg,hh⟩ | ⟨hf,hg,hh⟩ <;>
    norm_num [hf,hg,hh,x4,x6,hn] at h₀ h₁ <;>
    exact ⟨h₀,h₁⟩

theorem collapse (s : Candidate a b c) (hs : Signed a b c) (B : M ℤ) (hB : CompatibleRows s B)
    (hc : (s.f = -1 ∧ s.g = -2 ∧ s.h = 4) ∨ (s.f = 3 ∧ s.g = 54 ∧ s.h = 26244)) :
    ∀ i, 2*s.f*B 1 i = s.g*B 0 i := by
  obtain ⟨hf,hg⟩ := cross_singular s hc
  have hz : alt B = 0 := by
    apply s.no_flex_any hs
    · rw [cross_mark s B hB]
      have he : F (s.N.det^3 • cross s.w) = (s.N.det^3)^4 * F (cross s.w) :=
        Octic.Flex.scale4 _ _ _ _
      rw [he,hf,mul_zero]
    · rw [cross_mark s B hB]
      have he : H (s.N.det^3 • cross s.w) = (s.N.det^3)^6 * H (cross s.w) :=
        Octic.Flex.scale6 _ _ _ _
      rw [he,hg,mul_zero]
  have hv : exterior s.v (alt B) =
      (48:ℤ) • ((s.v ⬝ᵥ B 1) • B 0 - (s.v ⬝ᵥ B 0) • B 1) := by
    ext i
    fin_cases i <;> simp [alt,exterior,dotProduct,Fin.sum_univ_three] <;> ring
  rw [(euler s B hB).1,(euler s B hB).2,hz] at hv
  intro i
  have hk := congrFun hv i
  have he : exterior s.v 0 = 0 := by ext j; fin_cases j <;> simp [exterior]
  rw [he] at hk
  change (0:ℤ) = 48*(s.g*B 0 i-2*s.f*B 1 i) at hk
  linarith

end FctCubeSeven.HK.Mirror

namespace FctCubeSeven.HK
open Octic.Pull
variable {a b c : ℤ}

theorem Candidate.s3_rows (s : Candidate a b c) (hs : Signed a b c) (B : M ℤ)
    (hB : Mirror.CompatibleRows s B) (hf : s.f = -1) (hg : s.g = -2) (hh : s.h = 4) :
    ∀ i, B 1 i = B 0 i := by
  intro i
  have h := Mirror.collapse s hs B hB (Or.inl ⟨hf,hg,hh⟩) i
  rw [hf,hg] at h
  omega

theorem Candidate.d4_rows (s : Candidate a b c) (hs : Signed a b c) (B : M ℤ)
    (hB : Mirror.CompatibleRows s B) (hf : s.f = 3) (hg : s.g = 54) (hh : s.h = 26244) :
    ∀ i, B 1 i = 9*B 0 i := by
  intro i
  have h := Mirror.collapse s hs B hB (Or.inr ⟨hf,hg,hh⟩) i
  rw [hf,hg] at h
  omega

end FctCubeSeven.HK


namespace FctCubeSeven.HK.Mirror
open Matrix Octic Octic.Pull Kron
open Octic.Flex (jacobian)

variable {a b c : ℤ}

private theorem heavy_eq (v : V ℝ) :
    (D v).adjugate *ᵥ G v =
      ![heavy (v 0) (v 1) (v 2),heavy (v 1) (v 2) (v 0),heavy (v 2) (v 0) (v 1)] := by
  rw [adjugate_fin_three]
  ext i
  fin_cases i <;> simp [Octic.Pull.D,G,sym,mulVec,dotProduct,Fin.sum_univ_three,heavy] <;> ring

private theorem seed_integral (c q : ℤ) (v : Six ℤ) :
    ∃ A : M ℤ, A.map (Int.castRingHom ℝ) = seed c q v := by
  refine ⟨sym v.a (c*v.e+3*v.l) (c^2*q*v.d+3*v.m) v.d v.e (c^3*q*v.a+3*v.n),?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem heavy_mark (s : Candidate a b c) (B : M ℤ) (hB : CompatibleRows s B) :
    ∃ u : V ℤ, s.N *ᵥ liftV u = (-s.N.det^4) • ((D s.w).adjugate *ᵥ G s.w) := by
  obtain ⟨A,hA⟩ := seed_integral c s.q (rawv s.t c s.p s.q s.v)
  let φ := Int.castRingHom ℝ
  let E : M ℤ := (6:ℤ) • A
  have he : E.map φ = mat s.N (D s.w) (-1) := by
    have hh : E.map φ = (6:ℝ) • A.map φ := by
      ext i j
      change ((6 * A i j : ℤ) : ℝ) = 6 * (A i j : ℝ)
      norm_cast
    rw [hh,hA]
    exact scaled_eq s.t c s.p s.q s.N s.shape s.v
  have h₁ : liftV ((24:ℤ) • B 1) = (-s.N.det^2) • (s.Nᵀ *ᵥ G s.w) := by
    rw [← (top_rows s B hB).2]
    ext i
    simp [liftV]
  refine ⟨E.adjugate *ᵥ ((24:ℤ) • B 1),?_⟩
  have h₂ : liftV (E.adjugate *ᵥ ((24:ℤ) • B 1)) =
      (E.map φ).adjugate *ᵥ liftV ((24:ℤ) • B 1) := by
    have ht : E.adjugate.map φ = (E.map φ).adjugate := φ.map_adjugate E
    rw [← ht]
    exact funext (φ.map_mulVec _ _)
  rw [h₂,h₁,he,mulVec_smul,mulVec_smul,mulVec_mulVec,mulVec_mulVec,
    Octic.Pull.adj,smul_mulVec,smul_smul]
  rw [show -s.N.det^2*((-1:ℝ)^2*s.N.det^2) = -s.N.det^4 by ring]

theorem mirror_basis (s : Candidate a b c) :
    ∃ P : M ℚ, P.col 1 = (fun i => (s.v i:ℚ)) ∧ s.N * base P = plane (s.w 0) (s.w 1) (s.w 2) *
      diagonal ![-s.N.det^4,1,s.N.det^3] := by
  obtain ⟨B,hB⟩ := s.gradient
  obtain ⟨u,hu⟩ := heavy_mark s B hB
  have hx := cross_mark s B hB
  rw [heavy_eq] at hu
  let A : M ℤ := (Matrix.of ![u,s.v,alt B])ᵀ
  let P : M ℚ := A.map (Int.castRingHom ℚ)
  have hp : (base P : M ℝ) = A.map (Int.castRingHom ℝ) := by
    ext i j
    simp [base,P]
  refine ⟨P,by ext i; rfl,?_⟩
  rw [hp]
  ext i j
  rw [mul_diagonal,mul_comm]
  fin_cases j
  · have hu' := congrFun hu i
    fin_cases i <;> exact hu'
  · rw [show ![-s.N.det^4,1,s.N.det^3] ((fun i => i) (⟨1,by decide⟩ : Fin 3)) = (1:ℝ) by rfl, one_mul]
    fin_cases i <;> rfl
  · have hx' := congrFun hx i
    fin_cases i <;> exact hx'

private theorem mirror_real (s : Candidate a b c) (ht : relation s.f s.g s.h = 0)
    (hc : 648*(4*s.g)^3-36*s.f*(2304*s.h) ≠ 0) :
    ∃ P : M ℚ, P.det ≠ 0 ∧
      P.det = -(648*(4*(s.g:ℚ))^3-36*(s.f:ℚ)*(2304*(s.h:ℚ))) ∧ P.col 1 = (fun i => (s.v i:ℚ)) ∧
      ∀ r : V ℝ, let u := base P *ᵥ r
      red (s.t:ℝ) c (3*s.p) (2*s.q) (u 0) (u 1) (u 2) =
        full (432:ℝ) s.f (4*(s.g:ℝ)) (2304*(s.h:ℝ)) (r 0) (r 1) (r 2) := by
  obtain ⟨P,hcol,hP⟩ := mirror_basis s
  have hn : s.N.det ≠ 0 := by intro h; have he := s.determinant; rw [h] at he; norm_num at he
  have h₁ : (s.f:ℝ) = -klein (s.w 0) (s.w 1) (s.w 2) := s.values.1
  have h₂ : 4*(s.g:ℝ) = -s.N.det^2*phi6 (s.w 0) (s.w 1) (s.w 2) := s.values.2.1
  have h₃ : 2304*(s.h:ℝ) = s.N.det^6*phi14 (s.w 0) (s.w 1) (s.w 2) := s.values.2.2
  have hu : (plane (s.w 0) (s.w 1) (s.w 2)).det ≠ 0 := by
    have he : 648*(4*(s.g:ℝ))^3-36*(s.f:ℝ)*(2304*(s.h:ℝ)) =
        s.N.det^6 * (plane (s.w 0) (s.w 1) (s.w 2)).det := by
      rw [h₁,h₂,h₃,plane_det]
      ring
    have hh : 648*(4*(s.g:ℝ))^3-36*(s.f:ℝ)*(2304*(s.h:ℝ)) ≠ 0 := by exact_mod_cast hc
    rw [he] at hh
    exact right_ne_zero_of_mul hh
  have hv : (jacobian 1 (s.w 0) (s.w 1) (s.w 2)).det = 0 := by
    have h := s.det_relation
    rw [ht] at h
    simpa [hn] using h.symm
  have hd : P.det ≠ 0 := by
    intro hz
    have hl : (base P : M ℝ).det = 0 := by
      change ((algebraMap ℚ ℝ).mapMatrix P).det = 0
      rw [← RingHom.map_det,hz,map_zero]
    have h := congrArg Matrix.det hP
    rw [det_mul,hl,mul_zero,det_mul,det_diagonal,Fin.prod_univ_three] at h
    simp [hu,hn] at h
  have deq : P.det = -(648*(4*(s.g:ℚ))^3-36*(s.f:ℚ)*(2304*(s.h:ℚ))) := by
    have dl : (P.det:ℝ) = (base P : M ℝ).det := (algebraMap ℚ ℝ).map_det P
    have h := congrArg Matrix.det hP
    rw [det_mul,← dl,det_mul,det_diagonal,Fin.prod_univ_three] at h
    apply Rat.cast_injective (α := ℝ)
    simp only [Rat.cast_neg, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_intCast]
    apply mul_left_cancel₀ hn
    rw [h,h₁,h₂,h₃,plane_det]
    simp
    ring
  refine ⟨P,hd,deq,hcol,fun r => ?_⟩
  dsimp only
  rw [s.shape,mulVec_mulVec,hP,← mulVec_mulVec,mirror _ _ _ _ hv,h₁,h₂,h₃]
  have he := scale_full s.N.det (klein (s.w 0) (s.w 1) (s.w 2))
    (phi6 (s.w 0) (s.w 1) (s.w 2))
    (phi14 (s.w 0) (s.w 1) (s.w 2)) (r 0) (r 1) (r 2)
  rw [s.determinant] at he
  simpa [mulVec_diagonal,s.determinant] using he.symm

theorem mirror_rat (s : Candidate a b c) (ht : relation s.f s.g s.h = 0)
    (hc : 648*(4*s.g)^3-36*s.f*(2304*s.h) ≠ 0) :
    ∃ P : M ℚ, P.det ≠ 0 ∧
      P.det = -(648*(4*(s.g:ℚ))^3-36*(s.f:ℚ)*(2304*(s.h:ℚ))) ∧ P.col 1 = (fun i => (s.v i:ℚ)) ∧
      ∀ r : V ℚ, let u := P *ᵥ r
      red (s.t:ℚ) c (3*s.p) (2*s.q) (u 0) (u 1) (u 2) =
        full (432:ℚ) s.f (4*(s.g:ℚ)) (2304*(s.h:ℚ)) (r 0) (r 1) (r 2) := by
  obtain ⟨P,hP,deq,hcol,he⟩ := mirror_real s ht hc
  refine ⟨P,hP,deq,hcol,fun r => ?_⟩
  dsimp only
  have hv : (incl (P *ᵥ r) : V ℝ) = base P *ᵥ incl r :=
    funext ((algebraMap ℚ ℝ).map_mulVec P r)
  have h := he (incl r)
  rw [← hv] at h
  apply Rat.cast_injective (α := ℝ)
  simpa [incl,red,full] using h

def adapter6 (e : Bool) (m : ℚ) : M ℚ :=
  if e then !![1728*m^9,m,0;864*m^9,-m,0;0,0,-48*m^8]
  else !![2592*m^9,0,0;-864*m^9,m,0;0,0,-48*m^8]

theorem adapter6_det (e : Bool) (m : ℚ) (hm : m ≠ 0) : (adapter6 e m).det ≠ 0 := by
  have h : (adapter6 e m).det = (if e then (124416:ℚ) else -124416)*m^18 := by
    cases e <;> simp [adapter6,det_fin_three] <;> ring
  rw [h]
  exact mul_ne_zero (by cases e <;> norm_num) (pow_ne_zero _ hm)

theorem adapter6_eval (e : Bool) (m : ℚ) (r : V ℚ) :
    lifted 432 (4*(if e then m^6 else -m^6)) (2304*(if e then -m^14 else m^14))
      (r 0) (r 1) (r 2) = (-1/3) * fi 5 (adapter6 e m *ᵥ r) := by
  cases e <;> simp [adapter6,mulVec,dotProduct,Fin.sum_univ_three,fi,Quartic,lifted] <;> ring

end FctCubeSeven.HK.Mirror

namespace FctCubeSeven.HK
open Matrix Octic.Pull Mirror

theorem Candidate.mirror_general {a b c : ℤ} (s : Candidate a b c)
    (ht : relation s.f s.g s.h = 0) (hc : 648*(4*s.g)^3-36*s.f*(2304*s.h) ≠ 0) :
    ∃ P : M ℚ, P.det ≠ 0 ∧ ∀ r : V ℚ, let u := P *ᵥ r
      red (s.t:ℚ) c (3*s.p) (2*s.q) (u 0) (u 1) (u 2) =
        Mirror.full (432:ℚ) s.f (4*(s.g:ℚ)) (2304*(s.h:ℚ)) (r 0) (r 1) (r 2) := by
  obtain ⟨P,hP,_,_,he⟩ := mirror_rat s ht hc
  exact ⟨P,hP,he⟩

theorem Candidate.mirror_marked {a b c : ℤ} (s : Candidate a b c)
    (ht : relation s.f s.g s.h = 0) (hc : 648*(4*s.g)^3-36*s.f*(2304*s.h) ≠ 0) :
    ∃ P : M ℚ,
      P.det = -(648*(4*(s.g:ℚ))^3-36*(s.f:ℚ)*(2304*(s.h:ℚ))) ∧ P.col 1 = (fun i => (s.v i:ℚ)) ∧
      ∀ r : V ℚ, let u := P *ᵥ r
      red (s.t:ℚ) c (3*s.p) (2*s.q) (u 0) (u 1) (u 2) =
        Mirror.full (432:ℚ) s.f (4*(s.g:ℚ)) (2304*(s.h:ℚ)) (r 0) (r 1) (r 2) := by
  obtain ⟨P,_,hd,hcol,he⟩ := mirror_rat s ht hc
  exact ⟨P,hd,hcol,he⟩

theorem Candidate.identify6 {a b c : ℤ} (s : Candidate a b c)
    (hf : s.f = 0) (e : Bool) (m : ℚ) (hm : m ≠ 0)
    (hg : (s.g:ℚ) = if e then m^6 else -m^6)
    (hh : (s.h:ℚ) = if e then -m^14 else m^14) :
    ∃ C : M ℚ, C.det ≠ 0 ∧ ∀ r : V ℚ, let u := C *ᵥ r
      red (s.t:ℚ) c (3*s.p) (2*s.q) (u 0) (u 1) (u 2) =
        (-1/3)*fi 5 r := by
  have hgn : s.g ≠ 0 := by
    intro he
    rw [he] at hg
    cases e <;> simp [hm] at hg
    exact pow_ne_zero 6 hm hg.symm
  have ht : relation s.f s.g s.h = 0 := by
    apply Int.cast_injective (α := ℚ)
    simp [relation,hf,hg,hh]
    cases e <;> simp <;> ring
  have hc : 648*(4*s.g)^3-36*s.f*(2304*s.h) ≠ 0 := by simp [hf,hgn]
  obtain ⟨P,hP,_,_,hR⟩ := mirror_rat s ht hc
  have hA := adapter6_det e m hm
  have hd : (P * (adapter6 e m)⁻¹).det ≠ 0 := by
    rw [det_mul,det_nonsing_inv,Ring.inverse_eq_inv]
    exact mul_ne_zero hP (inv_ne_zero hA)
  refine ⟨P * (adapter6 e m)⁻¹,hd,fun r => ?_⟩
  dsimp only
  rw [← mulVec_mulVec]
  have h := hR ((adapter6 e m)⁻¹ *ᵥ r)
  dsimp only at h
  rw [h,hf,Int.cast_zero,full_zero,hg,hh,adapter6_eval,mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA),
    one_mulVec]

end FctCubeSeven.HK


namespace FctCubeSeven.HK
open Matrix Octic Octic.Pull Mirror

theorem Candidate.d4_vector {a b c : ℤ} (s : Candidate a b c) (hs : Signed a b c)
    (hf : s.f = 3) (hg : s.g = 54) (hh : s.h = 26244) (r : ℝ) (hr : r^4 = 3) :
    F (r⁻¹ • s.w) = -1 ∧ H (r⁻¹ • s.w) = -2 ∧
      G (r⁻¹ • s.w) = (3:ℝ) • Mirror.deriv (r⁻¹ • s.w) := by
  have hd := s.determinant
  have hn : s.N.det ≠ 0 := by intro h; rw [h] at hd; norm_num at hd
  have hr0 : r ≠ 0 := by intro h; rw [h] at hr; norm_num at hr
  have hr2 : s.N.det^2 = 12*r^2 := by
    have he : (s.N.det^2)^2 = (12*r^2)^2 := by linear_combination hd - 144*hr
    nlinarith only [sq_nonneg s.N.det,sq_nonneg r,he]
  have ef : (s.f:ℝ) = - F s.w := s.values.1
  have eg : 4*(s.g:ℝ) = -s.N.det^2*H s.w := s.values.2.1
  have sf : F (r⁻¹ • s.w) = (r⁻¹)^4 * F s.w := Flex.scale4 _ _ _ _
  have sh : H (r⁻¹ • s.w) = (r⁻¹)^6 * H s.w := Flex.scale6 _ _ _ _
  rw [hf] at ef
  rw [hg,hr2] at eg
  push_cast at ef eg
  refine ⟨?_,?_,?_⟩
  · rw [sf,inv_pow,hr]
    linear_combination ef / 3
  · rw [sh,inv_pow]
    have he : H s.w = -2*r^6 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hr0)
      linear_combination eg / 12 + 2*(r^4+3)*hr
    rw [he]
    field_simp
  obtain ⟨B,hB⟩ := s.gradient
  have eq := s.d4_rows hs B hB hf hg hh
  have he : (24:ℝ) • liftV (B 1) = (108:ℝ) • ((2:ℝ) • liftV (B 0)) := by
    ext i
    simp [liftV,eq]
    ring
  rw [(top_rows s B hB).1,(top_rows s B hB).2,smul_smul] at he
  have hz : -s.N.det^2 * (3*r^2) = 108*(-1:ℝ) := by
    rw [hr2]
    linear_combination -36*hr
  rw [← hz,← smul_smul,← mulVec_smul _ (3*r^2)] at he
  have ht := smul_right_injective (V ℝ) (neg_ne_zero.mpr (pow_ne_zero 2 hn)) he
  have hi := congrArg (fun v => (s.Nᵀ)⁻¹ *ᵥ v) ht
  have hu : IsUnit s.Nᵀ.det := isUnit_iff_ne_zero.mpr (by rw [det_transpose]; exact hn)
  rw [mulVec_mulVec,mulVec_mulVec,nonsing_inv_mul _ hu,one_mulVec,one_mulVec] at hi
  have hsG : G (r⁻¹ • s.w) = (r⁻¹)^5 • G s.w := by
    ext i
    fin_cases i <;> simp [G] <;> ring
  have hsD : Mirror.deriv (r⁻¹ • s.w) = (r⁻¹)^3 • Mirror.deriv s.w := by
    ext i
    fin_cases i <;> simp [Mirror.deriv,Flex.grad4] <;> ring
  rw [hsG,hsD,hi,smul_smul,smul_smul]
  congr 1
  field_simp

end FctCubeSeven.HK

end

section

/-!
Exact modular sieves for the Halberstadt and Kraus lattice invariants.
The index of a bit is the three base n digits f, g, h in that order.
Every table is certified on representatives of the two scaling actions
and of the integral shift. No assumption about the number of surviving
integral triples is used.
-/

namespace FctCubeSeven.HK.Local

variable {n : ℕ} [NeZero n]

abbrev Param (n : ℕ) := ZMod n × ZMod n × ZMod n × ZMod n

def bit (m : ℕ) (x : ZMod n × ZMod n × ZMod n) : Bool :=
  m / 2 ^ ((x.1.val*n+x.2.1.val)*n+x.2.2.val) % 2 == 1

private def trial (m : ℕ) (p : Param n) (u v w : ZMod n) : Bool :=
  let x := values (p.1.val:ℤ) p.2.1.val p.2.2.1.val p.2.2.2.val u.val v.val w.val
  m / 2 ^ (((x.1 % n).toNat*n+(x.2.1 % n).toNat)*n+(x.2.2 % n).toNat) % 2 == 1

private theorem trial_eq (m : ℕ) (t c p q u v w : ZMod n) :
    trial m (t,c,p,q) u v w = bit m (values t c p q u v w) := by
  dsimp only [trial]
  generalize he : values (t.val:ℤ) c.val p.val q.val u.val v.val w.val = x
  obtain ⟨f,g,h⟩ := x
  have hv := local_values (R:=ZMod n) _ _ _ _ _ _ _ _ _ _ he
  simp only [Int.cast_natCast,ZMod.natCast_zmod_val] at hv
  rw [hv]
  unfold bit
  simp only [← ZMod.val_intCast,Int.toNat_natCast]

def checked (k : ZMod n) (m : ℕ) (p : Param n) : Bool :=
  decide (∀ u v : ZMod n, trial m p 1 u v = true ∧
    (k*u = 0 → trial m p u 1 v = true ∧ (k*v = 0 → trial m p u v 1 = true)))

private theorem chart (k : ZMod n) (m : ℕ) (t c p q u v w : ZMod n)
    (h : checked k m (t,c,p,q) = true)
    (he : u = 1 ∨ k*u=0 ∧ (v=1 ∨ k*v=0 ∧ w=1)) :
    bit m (values t c p q u v w) = true := by
  unfold checked at h
  have hc := of_decide_eq_true h
  rw [← trial_eq]
  rcases he with rfl|⟨hu,rfl|⟨hv,rfl⟩⟩
  · exact (hc v w).1
  · exact ((hc u w).2 hu).1
  · exact ((hc u v).2 hu).2 hv

omit [NeZero n] in
private theorem prim_scale (k u v w r : ZMod n) (hu : prim k u v w) (hr : r^12=1) :
    prim k (r^8*u) (r^7*v) (r^12*w) := by
  unfold prim at *
  by_contra! ha
  obtain ⟨hu',hv',hw'⟩ := ha
  have hx : k*u=0 := by
    calc
      k*u = r^4*(k*(r^8*u)) := by
        rw [show r^4*(k*(r^8*u))=r^12*(k*u) by ring,hr,one_mul]
      _ = 0 := by rw [hu',mul_zero]
  have hy : k*v=0 := by
    calc
      k*v = r^5*(k*(r^7*v)) := by
        rw [show r^5*(k*(r^7*v))=r^12*(k*v) by ring,hr,one_mul]
      _ = 0 := by rw [hv',mul_zero]
  rw [hr,one_mul] at hw'
  exact hu.elim (· hx) (fun h => h.elim (· hy) (· hw'))

def off (k t c p q : ZMod n) :=
  if k*c = 0 then if n=8 then 3*q else ((↑((n-1)/2)):ZMod n)*p*t^11 else -(t*c^5)

omit [NeZero n] in
theorem restrict (k : ZMod n) (ps : List (Param n))
    (hpar : ∀ t c p q : ZMod n, disc t c p q=1 →
      let d := off k t c p q
      ∃ r : ZMod n, r^12=1 ∧
      (r^7*(t+c^7*d),r^6*c,r^8*first t c d p,r^3*second t c d q) ∈ ps) :
    ∀ t c p q : ZMod n, disc t c p q=1 → ∃ d r : ZMod n, r^12=1 ∧
      (r^7*(t+c^7*d),r^6*c,r^8*first t c d p,r^3*second t c d q) ∈ ps :=
  fun t c p q h => ⟨off k t c p q,hpar t c p q h⟩

theorem sieve {a b c : ℤ} (s : Candidate a b c) (hc : c ≠ 0)
    (k : ZMod n) (m : ℕ) (ps : List (Param n)) (hk : k ≠ 0)
    (hpar : ∀ t c p q : ZMod n, disc t c p q=1 → ∃ d r : ZMod n, r^12=1 ∧
      (r^7*(t+c^7*d),r^6*c,r^8*first t c d p,r^3*second t c d q) ∈ ps)
    (hvec : ∀ u v w : ZMod n, (k*u ≠ 0 ∨ k*v ≠ 0 ∨ k*w ≠ 0) →
      ∃ d : ZMod n, d^12=1 ∧
        (d*u=1 ∨ k*(d*u)=0 ∧ (d*v=1 ∨ k*(d*v)=0 ∧ d*w=1)))
    (hpass : ∀ r : ZMod n, r^12=1 → ∀ f g h : ZMod n,
      bit m (action r (f,g,h)) = true → bit m (f,g,h) = true)
    (htab : ps.all (checked k m) = true) :
    bit m ((s.f:ZMod n),(s.g:ZMod n),(s.h:ZMod n)) = true := by
  have hd := local_disc (R:=ZMod n) s.t c s.p s.q s.disc
  obtain ⟨d,r,hr,hp⟩ := hpar _ _ _ _ hd
  obtain ⟨u,v,w,hu,h⟩ := shifted s hc k hk d
  obtain ⟨l,hl,hw⟩ := hvec _ _ _ (prim_scale k u v w r hu hr)
  let P := first (s.t:ZMod n) c d s.p
  let Q := second (s.t:ZMod n) c d s.q
  have hh : (l*r^9)^12=1 := by rw [mul_pow,hl,← pow_mul,mul_comm 9 12,pow_mul,hr,one_pow,one_mul]
  have h1 : r^28*(r^8*P)=P := by
    rw [← mul_assoc,← pow_add,show 28+8=12*3 by decide,pow_mul,hr,one_pow,one_mul]
  have h2 : r^21*(r^3*Q)=Q := by
    rw [← mul_assoc,← pow_add,show 21+3=12*2 by decide,pow_mul,hr,one_pow,one_mul]
  have he := chart _ _ _ _ _ _ _ _ _ (List.all_eq_true.mp htab _ hp) hw
  rw [weigh_values,h1,h2,h] at he
  exact hpass _ hh _ _ _ he

def localMask5 : ℕ :=
  8790236444179598588445972617276308146

private def ps5 : List (Param 5) :=
  [(0,1,0,1),(0,1,1,0),(0,1,3,2),(0,2,1,2),(0,2,3,1),
   (0,2,4,0),(1,0,0,3)]

set_option maxHeartbeats 8700000 in
theorem local5 {a b c : ℤ} (s : Candidate a b c) (hc : c ≠ 0) :
    localMask5 / 2 ^ (((s.f:ZMod 5).val*5+(s.g:ZMod 5).val)*5+(s.h:ZMod 5).val) % 2 = 1 := by
  apply eq_of_beq
  apply sieve s hc (1:ZMod 5) localMask5 ps5 (by decide)
  · apply restrict (1:ZMod 5)
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def localMask7 : ℕ :=
  8283593896981501487949141185768892826311187873644366201613521015418340838593941128800276848927605161879

private def ps7 : List (Param 7) :=
  [(0,1,0,1),(0,1,1,0),(0,1,3,3),(0,2,0,2),(0,2,1,3),
   (0,3,1,3),(0,3,3,1),(0,4,0,3),(0,5,3,1),(0,6,1,0),
   (1,0,0,4)]

set_option maxHeartbeats 8700000 in
theorem local7 {a b c : ℤ} (s : Candidate a b c) (hc : c ≠ 0) :
    localMask7 / 2 ^ (((s.f:ZMod 7).val*7+(s.g:ZMod 7).val)*7+(s.h:ZMod 7).val) % 2 = 1 := by
  apply eq_of_beq
  apply sieve s hc (1:ZMod 7) localMask7 ps7 (by decide)
  · apply restrict (1:ZMod 7)
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end FctCubeSeven.HK.Local

end
