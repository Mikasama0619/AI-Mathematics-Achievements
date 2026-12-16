import Conjectures.Goldbach.FctCube7.Pack0003
import Conjectures.Goldbach.FctCube7.Pack0023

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

def rklein (x y z : k) :=
  x^3*y + y^3*z + z^3*x
theorem crklein {x y z u v w : k} {r s t : ℤ}
    (hu : Cert x y z 1 1 u r) (hv : Cert x y z 1 1 v s) (hw : Cert x y z 1 1 w t) :
    Cert x y z 4 3 (rklein u v w) (rklein r s t) := by
  unfold rklein
  exact ((((hu.pow 3).mul hv).add ((hv.pow 3).mul hw)).add ((hw.pow 3).mul hu))

def rphi6 (x y z : k) :=
  x^5*z + y^5*x + z^5*y - 5*x^2*y^2*z^2
theorem crphi6 {x y z u v w : k} {r s t : ℤ}
    (hu : Cert x y z 1 1 u r) (hv : Cert x y z 1 1 v s) (hw : Cert x y z 1 1 w t) :
    Cert x y z 6 8 (rphi6 u v w) (rphi6 r s t) := by
  unfold rphi6
  simpa only [Nat.cast_ofNat] using!
    (((((hu.pow 5).mul hw).add
      ((hv.pow 5).mul hu)).add
      ((hw.pow 5).mul hv)).sub
      ((((number x y z 5).mul (hu.pow 2)).mul (hv.pow 2)).mul (hw.pow 2)))

def rphi14 (x y z : k) :=
  x^14 - 34*x^11*y^2*z - 250*x^9*y*z^4 + 375*x^8*y^4*z^2 +
  18*x^7*y^7 + 18*x^7*z^7 - 126*x^6*y^3*z^5 - 126*x^5*y^6*z^3 -
  250*x^4*y^9*z + 375*x^4*y^2*z^8 - 126*x^3*y^5*z^6 +
  375*x^2*y^8*z^4 - 34*x^2*y*z^11 - 34*x*y^11*z^2 -
  250*x*y^4*z^9 + y^14 + 18*y^7*z^7 + z^14
theorem crphi14 {x y z u v w : k} {r s t : ℤ}
    (hu : Cert x y z 1 1 u r) (hv : Cert x y z 1 1 v s) (hw : Cert x y z 1 1 w t) :
    Cert x y z 14 2412 (rphi14 u v w) (rphi14 r s t) := by
  unfold rphi14
  simpa only [Nat.cast_ofNat] using!
    ((((((((((((((((((hu.pow 14).sub
      ((((number x y z 34).mul (hu.pow 11)).mul (hv.pow 2)).mul hw)).sub
      ((((number x y z 250).mul (hu.pow 9)).mul hv).mul (hw.pow 4))).add
      ((((number x y z 375).mul (hu.pow 8)).mul (hv.pow 4)).mul (hw.pow 2))).add
      (((number x y z 18).mul (hu.pow 7)).mul (hv.pow 7))).add
      (((number x y z 18).mul (hu.pow 7)).mul (hw.pow 7))).sub
      ((((number x y z 126).mul (hu.pow 6)).mul (hv.pow 3)).mul (hw.pow 5))).sub
      ((((number x y z 126).mul (hu.pow 5)).mul (hv.pow 6)).mul (hw.pow 3))).sub
      ((((number x y z 250).mul (hu.pow 4)).mul (hv.pow 9)).mul hw)).add
      ((((number x y z 375).mul (hu.pow 4)).mul (hv.pow 2)).mul (hw.pow 8))).sub
      ((((number x y z 126).mul (hu.pow 3)).mul (hv.pow 5)).mul (hw.pow 6))).add
      ((((number x y z 375).mul (hu.pow 2)).mul (hv.pow 8)).mul (hw.pow 4))).sub
      ((((number x y z 34).mul (hu.pow 2)).mul hv).mul (hw.pow 11))).sub
      ((((number x y z 34).mul hu).mul (hv.pow 11)).mul (hw.pow 2))).sub
      ((((number x y z 250).mul hu).mul (hv.pow 4)).mul (hw.pow 9))).add
      (hv.pow 14)).add
      (((number x y z 18).mul (hv.pow 7)).mul (hw.pow 7))).add
      (hw.pow 14))

def rgrad4 (x y z : k) :=
  3*x^2*y+z^3
theorem crgrad4 {x y z u v w : k} {r s t : ℤ}
    (hu : Cert x y z 1 1 u r) (hv : Cert x y z 1 1 v s) (hw : Cert x y z 1 1 w t) :
    Cert x y z 3 4 (rgrad4 u v w) (rgrad4 r s t) := by
  unfold rgrad4
  simpa only [Nat.cast_ofNat] using!
    ((((number x y z 3).mul (hu.pow 2)).mul hv).add
      (hw.pow 3))

def rgrad6 (x y z : k) :=
  5*x^4*z+y^5-10*x*y^2*z^2
theorem crgrad6 {x y z u v w : k} {r s t : ℤ}
    (hu : Cert x y z 1 1 u r) (hv : Cert x y z 1 1 v s) (hw : Cert x y z 1 1 w t) :
    Cert x y z 5 16 (rgrad6 u v w) (rgrad6 r s t) := by
  unfold rgrad6
  simpa only [Nat.cast_ofNat] using!
    (((((number x y z 5).mul (hu.pow 4)).mul hw).add
      (hv.pow 5)).sub
      ((((number x y z 10).mul hu).mul (hv.pow 2)).mul (hw.pow 2)))

def rgrad14 (x y z : k) :=
  14*x^13-374*x^10*y^2*z-2250*x^8*y*z^4+3000*x^7*y^4*z^2+126*x^6*y^7+126*x^6*z^7-
  756*x^5*y^3*z^5-630*x^4*y^6*z^3-1000*x^3*y^9*z+1500*x^3*y^2*z^8-378*x^2*y^5*z^6+
  750*x*y^8*z^4-68*x*y*z^11-34*y^11*z^2-250*y^4*z^9
theorem crgrad14 {x y z u v w : k} {r s t : ℤ}
    (hu : Cert x y z 1 1 u r) (hv : Cert x y z 1 1 v s) (hw : Cert x y z 1 1 w t) :
    Cert x y z 13 11256 (rgrad14 u v w) (rgrad14 r s t) := by
  unfold rgrad14
  simpa only [Nat.cast_ofNat] using!
    ((((((((((((((((number x y z 14).mul (hu.pow 13)).sub
      ((((number x y z 374).mul (hu.pow 10)).mul (hv.pow 2)).mul hw)).sub
      ((((number x y z 2250).mul (hu.pow 8)).mul hv).mul (hw.pow 4))).add
      ((((number x y z 3000).mul (hu.pow 7)).mul (hv.pow 4)).mul (hw.pow 2))).add
      (((number x y z 126).mul (hu.pow 6)).mul (hv.pow 7))).add
      (((number x y z 126).mul (hu.pow 6)).mul (hw.pow 7))).sub
      ((((number x y z 756).mul (hu.pow 5)).mul (hv.pow 3)).mul (hw.pow 5))).sub
      ((((number x y z 630).mul (hu.pow 4)).mul (hv.pow 6)).mul (hw.pow 3))).sub
      ((((number x y z 1000).mul (hu.pow 3)).mul (hv.pow 9)).mul hw)).add
      ((((number x y z 1500).mul (hu.pow 3)).mul (hv.pow 2)).mul (hw.pow 8))).sub
      ((((number x y z 378).mul (hu.pow 2)).mul (hv.pow 5)).mul (hw.pow 6))).add
      ((((number x y z 750).mul hu).mul (hv.pow 8)).mul (hw.pow 4))).sub
      ((((number x y z 68).mul hu).mul hv).mul (hw.pow 11))).sub
      (((number x y z 34).mul (hv.pow 11)).mul (hw.pow 2))).sub
      (((number x y z 250).mul (hv.pow 4)).mul (hw.pow 9)))

variable (x y z : k)

def a00 := rgrad6 y z x*rgrad14 z x y-rgrad6 z x y*rgrad14 y z x
theorem ca00  :
    Cert x y z 18 360192 (a00 x y z) (a00 1 radix (radix^73)) := by
  exact (((crgrad6 (second x y z) (third x y z) (first x y z)).mul (crgrad14 (third x y z) (first x y z) (second x y z))).sub
      ((crgrad6 (third x y z) (first x y z) (second x y z)).mul (crgrad14 (second x y z) (third x y z) (first x y z))))

def a01 := -(rgrad4 y z x*rgrad14 z x y)+rgrad4 z x y*rgrad14 y z x
theorem ca01  :
    Cert x y z 16 90048 (a01 x y z) (a01 1 radix (radix^73)) := by
  exact (((crgrad4 (second x y z) (third x y z) (first x y z)).mul (crgrad14 (third x y z) (first x y z) (second x y z))).neg.add
      ((crgrad4 (third x y z) (first x y z) (second x y z)).mul (crgrad14 (second x y z) (third x y z) (first x y z))))

def a02 := rgrad4 y z x*rgrad6 z x y-rgrad4 z x y*rgrad6 y z x
theorem ca02  :
    Cert x y z 8 128 (a02 x y z) (a02 1 radix (radix^73)) := by
  exact (((crgrad4 (second x y z) (third x y z) (first x y z)).mul (crgrad6 (third x y z) (first x y z) (second x y z))).sub
      ((crgrad4 (third x y z) (first x y z) (second x y z)).mul (crgrad6 (second x y z) (third x y z) (first x y z))))

def a10 := -(rgrad6 x y z*rgrad14 z x y)+rgrad6 z x y*rgrad14 x y z
theorem ca10  :
    Cert x y z 18 360192 (a10 x y z) (a10 1 radix (radix^73)) := by
  exact (((crgrad6 (first x y z) (second x y z) (third x y z)).mul (crgrad14 (third x y z) (first x y z) (second x y z))).neg.add
      ((crgrad6 (third x y z) (first x y z) (second x y z)).mul (crgrad14 (first x y z) (second x y z) (third x y z))))

def a11 := rgrad4 x y z*rgrad14 z x y-rgrad4 z x y*rgrad14 x y z
theorem ca11  :
    Cert x y z 16 90048 (a11 x y z) (a11 1 radix (radix^73)) := by
  exact (((crgrad4 (first x y z) (second x y z) (third x y z)).mul (crgrad14 (third x y z) (first x y z) (second x y z))).sub
      ((crgrad4 (third x y z) (first x y z) (second x y z)).mul (crgrad14 (first x y z) (second x y z) (third x y z))))

def a12 := -(rgrad4 x y z*rgrad6 z x y)+rgrad4 z x y*rgrad6 x y z
theorem ca12  :
    Cert x y z 8 128 (a12 x y z) (a12 1 radix (radix^73)) := by
  exact (((crgrad4 (first x y z) (second x y z) (third x y z)).mul (crgrad6 (third x y z) (first x y z) (second x y z))).neg.add
      ((crgrad4 (third x y z) (first x y z) (second x y z)).mul (crgrad6 (first x y z) (second x y z) (third x y z))))

def a20 := rgrad6 x y z*rgrad14 y z x-rgrad6 y z x*rgrad14 x y z
theorem ca20  :
    Cert x y z 18 360192 (a20 x y z) (a20 1 radix (radix^73)) := by
  exact (((crgrad6 (first x y z) (second x y z) (third x y z)).mul (crgrad14 (second x y z) (third x y z) (first x y z))).sub
      ((crgrad6 (second x y z) (third x y z) (first x y z)).mul (crgrad14 (first x y z) (second x y z) (third x y z))))

def a21 := -(rgrad4 x y z*rgrad14 y z x)+rgrad4 y z x*rgrad14 x y z
theorem ca21  :
    Cert x y z 16 90048 (a21 x y z) (a21 1 radix (radix^73)) := by
  exact (((crgrad4 (first x y z) (second x y z) (third x y z)).mul (crgrad14 (second x y z) (third x y z) (first x y z))).neg.add
      ((crgrad4 (second x y z) (third x y z) (first x y z)).mul (crgrad14 (first x y z) (second x y z) (third x y z))))

def a22 := rgrad4 x y z*rgrad6 y z x-rgrad4 y z x*rgrad6 x y z
theorem ca22  :
    Cert x y z 8 128 (a22 x y z) (a22 1 radix (radix^73)) := by
  exact (((crgrad4 (first x y z) (second x y z) (third x y z)).mul (crgrad6 (second x y z) (third x y z) (first x y z))).sub
      ((crgrad4 (second x y z) (third x y z) (first x y z)).mul (crgrad6 (first x y z) (second x y z) (third x y z))))

def adjoint : M k :=
  !![a00 x y z, a01 x y z, a02 x y z;
     a10 x y z, a11 x y z, a12 x y z;
     a20 x y z, a21 x y z, a22 x y z]

theorem adjoint_eq {K : Type} [Field K] (u v w : K) :
    adjoint u v w = (jacobian 1 u v w).adjugate := by
  rw [adjugate_fin_three]
  simp only [jacobian,one_pow,one_mul]
  rfl

end FctCubeSeven.HK.Kron

end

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

def piece400 (A : M k) :=
    A 0 0*A 0 0*A 0 0*A 1 0+
    A 1 0*A 1 0*A 1 0*A 2 0+
    A 0 0*A 2 0*A 2 0*A 2 0
private theorem c400 (x y z : k) :
    Cert x y z 72 50496061450919753023488 (piece400 (adjoint x y z)) (piece400 (adjoint 1 radix (radix^73))) := by
  exact ((((((ca00 x y z).mul (ca00 x y z)).mul (ca00 x y z)).mul (ca10 x y z)).add
      ((((ca10 x y z).mul (ca10 x y z)).mul (ca10 x y z)).mul (ca20 x y z))).add
      ((((ca00 x y z).mul (ca20 x y z)).mul (ca20 x y z)).mul (ca20 x y z)))
def inv400 (f g h : k) :=
    -2919616*g^5*h^3+
    4248502272*g^12-
    548800*f*g^2*h^4-
    2418232320*f*g^9*h-
    1018610432*f^2*g^6*h^2-
    21767872*f^3*g^3*h^3-
    422360895488*f^3*g^10-
    192080*f^4*h^4-
    17850652672*f^4*g^7*h-
    154278144*f^5*g^4*h^2-
    3424512*f^6*g*h^3+
    171483037696*f^6*g^8+
    3101024256*f^7*g^5*h+
    29202432*f^8*g^2*h^2-
    350109696*f^9*g^6+
    897662976*f^10*g^3*h+
    9834496*f^11*h^2-
    6526926848*f^12*g^4-
    157351936*f^13*g*h+
    629407744*f^15*g^2
private theorem r400 (x y z : k) :
    Cert x y z 72 49813674729909210796032 (inv400 (rklein x y z) (rphi6 x y z) (rphi14 x y z))
      (inv400 (rklein 1 radix (radix^73)) (rphi6 1 radix (radix^73)) (rphi14 1 radix (radix^73))) := by
  unfold inv400
  simpa only [Nat.cast_ofNat] using!
    ((((((((((((((((((((((number x y z 2919616).neg.mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 5)).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 3)).add
      ((number x y z 4248502272).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 12))).sub
      ((((number x y z 548800).mul (crklein (first x y z) (second x y z) (third x y z))).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 2)).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 4))).sub
      ((((number x y z 2418232320).mul (crklein (first x y z) (second x y z) (third x y z))).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 9)).mul (crphi14 (first x y z) (second x y z) (third x y z)))).sub
      ((((number x y z 1018610432).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 2)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 6)).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 2))).sub
      ((((number x y z 21767872).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 3)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 3)).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 3))).sub
      (((number x y z 422360895488).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 3)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 10))).sub
      (((number x y z 192080).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 4)).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 4))).sub
      ((((number x y z 17850652672).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 4)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 7)).mul (crphi14 (first x y z) (second x y z) (third x y z)))).sub
      ((((number x y z 154278144).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 5)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 4)).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 2))).sub
      ((((number x y z 3424512).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 6)).mul (crphi6 (first x y z) (second x y z) (third x y z))).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 3))).add
      (((number x y z 171483037696).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 6)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 8))).add
      ((((number x y z 3101024256).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 7)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 5)).mul (crphi14 (first x y z) (second x y z) (third x y z)))).add
      ((((number x y z 29202432).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 8)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 2)).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 2))).sub
      (((number x y z 350109696).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 9)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 6))).add
      ((((number x y z 897662976).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 10)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 3)).mul (crphi14 (first x y z) (second x y z) (third x y z)))).add
      (((number x y z 9834496).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 11)).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 2))).sub
      (((number x y z 6526926848).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 12)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 4))).sub
      ((((number x y z 157351936).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 13)).mul (crphi6 (first x y z) (second x y z) (third x y z))).mul (crphi14 (first x y z) (second x y z) (third x y z)))).add
      (((number x y z 629407744).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 15)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 2)))

set_option maxHeartbeats 4000000 in
theorem verified400 (x y z : k) :
    piece400 (adjoint x y z) = inv400 (rklein x y z) (rphi6 x y z) (rphi14 x y z) := by
  apply agree (c400 x y z) (r400 x y z)
  · decide
  · decide +kernel
  · decide +kernel

def piece310 (A : M k) :=
    A 0 0*A 0 0*A 0 0*A 1 1+
    A 1 0*A 1 0*A 1 0*A 2 1+
    A 0 1*A 2 0*A 2 0*A 2 0+
    3*A 0 0*A 0 0*A 0 1*A 1 0+
    3*A 1 0*A 1 0*A 1 1*A 2 0+
    3*A 0 0*A 2 0*A 2 0*A 2 1
private theorem c310 (x y z : k) :
    Cert x y z 70 50496061450919753023488 (piece310 (adjoint x y z)) (piece310 (adjoint 1 radix (radix^73))) := by
  unfold piece310
  simpa only [Nat.cast_ofNat] using!
    (((((((((ca00 x y z).mul (ca00 x y z)).mul (ca00 x y z)).mul (ca11 x y z)).add
      ((((ca10 x y z).mul (ca10 x y z)).mul (ca10 x y z)).mul (ca21 x y z))).add
      ((((ca01 x y z).mul (ca20 x y z)).mul (ca20 x y z)).mul (ca20 x y z))).add
      (((((number x y z 3).mul (ca00 x y z)).mul (ca00 x y z)).mul (ca01 x y z)).mul (ca10 x y z))).add
      (((((number x y z 3).mul (ca10 x y z)).mul (ca10 x y z)).mul (ca11 x y z)).mul (ca20 x y z))).add
      (((((number x y z 3).mul (ca00 x y z)).mul (ca20 x y z)).mul (ca20 x y z)).mul (ca21 x y z)))
def inv310 (f g h : k) :=
    38416*h^5-
    44255232*g^7*h^2+
    65548672*f*g^4*h^3-
    23139164160*f*g^11+
    3347680*f^2*g*h^4+
    27883806720*f^2*g^8*h+
    4666529280*f^3*g^5*h^2+
    81274368*f^4*g^2*h^3+
    1544444116992*f^4*g^9+
    64145866752*f^5*g^6*h-
    187133952*f^6*g^3*h^2-
    1404928*f^7*h^3-
    882452496384*f^7*g^7-
    26407305216*f^8*g^4*h-
    145711104*f^9*g*h^2+
    164352098304*f^10*g^5+
    2496528384*f^11*g^2*h-
    9960947712*f^13*g^3
private theorem r310 (x y z : k) :
    Cert x y z 70 97202765705565893935104 (inv310 (rklein x y z) (rphi6 x y z) (rphi14 x y z))
      (inv310 (rklein 1 radix (radix^73)) (rphi6 1 radix (radix^73)) (rphi14 1 radix (radix^73))) := by
  unfold inv310
  simpa only [Nat.cast_ofNat] using!
    (((((((((((((((((((number x y z 38416).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 5)).sub
      (((number x y z 44255232).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 7)).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 2))).add
      ((((number x y z 65548672).mul (crklein (first x y z) (second x y z) (third x y z))).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 4)).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 3))).sub
      (((number x y z 23139164160).mul (crklein (first x y z) (second x y z) (third x y z))).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 11))).add
      ((((number x y z 3347680).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 2)).mul (crphi6 (first x y z) (second x y z) (third x y z))).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 4))).add
      ((((number x y z 27883806720).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 2)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 8)).mul (crphi14 (first x y z) (second x y z) (third x y z)))).add
      ((((number x y z 4666529280).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 3)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 5)).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 2))).add
      ((((number x y z 81274368).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 4)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 2)).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 3))).add
      (((number x y z 1544444116992).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 4)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 9))).add
      ((((number x y z 64145866752).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 5)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 6)).mul (crphi14 (first x y z) (second x y z) (third x y z)))).sub
      ((((number x y z 187133952).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 6)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 3)).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 2))).sub
      (((number x y z 1404928).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 7)).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 3))).sub
      (((number x y z 882452496384).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 7)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 7))).sub
      ((((number x y z 26407305216).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 8)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 4)).mul (crphi14 (first x y z) (second x y z) (third x y z)))).sub
      ((((number x y z 145711104).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 9)).mul (crphi6 (first x y z) (second x y z) (third x y z))).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 2))).add
      (((number x y z 164352098304).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 10)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 5))).add
      ((((number x y z 2496528384).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 11)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 2)).mul (crphi14 (first x y z) (second x y z) (third x y z)))).sub
      (((number x y z 9960947712).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 13)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 3)))

set_option maxHeartbeats 4000000 in
theorem verified310 (x y z : k) :
    piece310 (adjoint x y z) = inv310 (rklein x y z) (rphi6 x y z) (rphi14 x y z) := by
  apply agree (c310 x y z) (r310 x y z)
  · decide
  · decide +kernel
  · decide +kernel

def piece301 (A : M k) :=
    A 0 0*A 0 0*A 0 0*A 1 2+
    A 1 0*A 1 0*A 1 0*A 2 2+
    A 0 2*A 2 0*A 2 0*A 2 0+
    3*A 0 0*A 0 0*A 0 2*A 1 0+
    3*A 1 0*A 1 0*A 1 2*A 2 0+
    3*A 0 0*A 2 0*A 2 0*A 2 2
private theorem c301 (x y z : k) :
    Cert x y z 62 71778338949423955968 (piece301 (adjoint x y z)) (piece301 (adjoint 1 radix (radix^73))) := by
  unfold piece301
  simpa only [Nat.cast_ofNat] using!
    (((((((((ca00 x y z).mul (ca00 x y z)).mul (ca00 x y z)).mul (ca12 x y z)).add
      ((((ca10 x y z).mul (ca10 x y z)).mul (ca10 x y z)).mul (ca22 x y z))).add
      ((((ca02 x y z).mul (ca20 x y z)).mul (ca20 x y z)).mul (ca20 x y z))).add
      (((((number x y z 3).mul (ca00 x y z)).mul (ca00 x y z)).mul (ca02 x y z)).mul (ca10 x y z))).add
      (((((number x y z 3).mul (ca10 x y z)).mul (ca10 x y z)).mul (ca12 x y z)).mul (ca20 x y z))).add
      (((((number x y z 3).mul (ca00 x y z)).mul (ca20 x y z)).mul (ca20 x y z)).mul (ca22 x y z)))
def inv301 (f g h : k) :=
    -13720*g*h^4+
    14224896*g^8*h-
    19060608*f*g^5*h^2-
    472192*f^2*g^2*h^3-
    6396235776*f^2*g^9-
    318726144*f^3*g^6*h-
    660480*f^4*g^3*h^2+
    175616*f^5*h^3-
    159916032*f^5*g^7+
    82280448*f^6*g^4*h+
    301056*f^7*g*h^2+
    552960000*f^8*g^5-
    6193152*f^9*g^2*h-
    55443456*f^11*g^3
private theorem r301 (x y z : k) :
    Cert x y z 62 33781353535591170048 (inv301 (rklein x y z) (rphi6 x y z) (rphi14 x y z))
      (inv301 (rklein 1 radix (radix^73)) (rphi6 1 radix (radix^73)) (rphi14 1 radix (radix^73))) := by
  unfold inv301
  simpa only [Nat.cast_ofNat] using!
    ((((((((((((((((number x y z 13720).neg.mul (crphi6 (first x y z) (second x y z) (third x y z))).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 4)).add
      (((number x y z 14224896).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 8)).mul (crphi14 (first x y z) (second x y z) (third x y z)))).sub
      ((((number x y z 19060608).mul (crklein (first x y z) (second x y z) (third x y z))).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 5)).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 2))).sub
      ((((number x y z 472192).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 2)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 2)).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 3))).sub
      (((number x y z 6396235776).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 2)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 9))).sub
      ((((number x y z 318726144).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 3)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 6)).mul (crphi14 (first x y z) (second x y z) (third x y z)))).sub
      ((((number x y z 660480).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 4)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 3)).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 2))).add
      (((number x y z 175616).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 5)).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 3))).sub
      (((number x y z 159916032).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 5)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 7))).add
      ((((number x y z 82280448).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 6)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 4)).mul (crphi14 (first x y z) (second x y z) (third x y z)))).add
      ((((number x y z 301056).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 7)).mul (crphi6 (first x y z) (second x y z) (third x y z))).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 2))).add
      (((number x y z 552960000).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 8)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 5))).sub
      ((((number x y z 6193152).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 9)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 2)).mul (crphi14 (first x y z) (second x y z) (third x y z)))).sub
      (((number x y z 55443456).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 11)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 3)))

set_option maxHeartbeats 4000000 in
theorem verified301 (x y z : k) :
    piece301 (adjoint x y z) = inv301 (rklein x y z) (rphi6 x y z) (rphi14 x y z) := by
  apply agree (c301 x y z) (r301 x y z)
  · decide
  · decide +kernel
  · decide +kernel

def piece220 (A : M k) :=
    3*A 0 0*A 0 0*A 0 1*A 1 1+
    3*A 1 0*A 1 0*A 1 1*A 2 1+
    3*A 0 1*A 2 0*A 2 0*A 2 1+
    3*A 0 0*A 0 1*A 0 1*A 1 0+
    3*A 1 0*A 1 1*A 1 1*A 2 0+
    3*A 0 0*A 2 0*A 2 1*A 2 1
private theorem c220 (x y z : k) :
    Cert x y z 68 18936023044094907383808 (piece220 (adjoint x y z)) (piece220 (adjoint 1 radix (radix^73))) := by
  unfold piece220
  simpa only [Nat.cast_ofNat] using!
    ((((((((((number x y z 3).mul (ca00 x y z)).mul (ca00 x y z)).mul (ca01 x y z)).mul (ca11 x y z)).add
      (((((number x y z 3).mul (ca10 x y z)).mul (ca10 x y z)).mul (ca11 x y z)).mul (ca21 x y z))).add
      (((((number x y z 3).mul (ca01 x y z)).mul (ca20 x y z)).mul (ca20 x y z)).mul (ca21 x y z))).add
      (((((number x y z 3).mul (ca00 x y z)).mul (ca01 x y z)).mul (ca01 x y z)).mul (ca10 x y z))).add
      (((((number x y z 3).mul (ca10 x y z)).mul (ca11 x y z)).mul (ca11 x y z)).mul (ca20 x y z))).add
      (((((number x y z 3).mul (ca00 x y z)).mul (ca20 x y z)).mul (ca21 x y z)).mul (ca21 x y z)))
def inv220 (f g h : k) :=
    -345744*g^2*h^4+
    199148544*g^9*h-
    388023552*f*g^6*h^2-
    51198336*f^2*g^3*h^3+
    5353979904*f^2*g^10-
    954912*f^3*h^4-
    40035028992*f^3*g^7*h-
    2806239744*f^4*g^4*h^2-
    48550656*f^5*g*h^3-
    921492160512*f^5*g^8-
    30027018240*f^6*g^5*h+
    104687616*f^7*g^2*h^2+
    479321653248*f^8*g^6+
    12927909888*f^9*g^3*h+
    71049216*f^10*h^2-
    78531526656*f^11*g^4-
    1063845888*f^12*g*h+
    3938451456*f^14*g^2
private theorem r220 (x y z : k) :
    Cert x y z 68 25836684322461161840640 (inv220 (rklein x y z) (rphi6 x y z) (rphi14 x y z))
      (inv220 (rklein 1 radix (radix^73)) (rphi6 1 radix (radix^73)) (rphi14 1 radix (radix^73))) := by
  unfold inv220
  simpa only [Nat.cast_ofNat] using!
    ((((((((((((((((((((number x y z 345744).neg.mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 2)).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 4)).add
      (((number x y z 199148544).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 9)).mul (crphi14 (first x y z) (second x y z) (third x y z)))).sub
      ((((number x y z 388023552).mul (crklein (first x y z) (second x y z) (third x y z))).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 6)).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 2))).sub
      ((((number x y z 51198336).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 2)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 3)).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 3))).add
      (((number x y z 5353979904).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 2)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 10))).sub
      (((number x y z 954912).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 3)).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 4))).sub
      ((((number x y z 40035028992).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 3)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 7)).mul (crphi14 (first x y z) (second x y z) (third x y z)))).sub
      ((((number x y z 2806239744).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 4)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 4)).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 2))).sub
      ((((number x y z 48550656).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 5)).mul (crphi6 (first x y z) (second x y z) (third x y z))).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 3))).sub
      (((number x y z 921492160512).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 5)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 8))).sub
      ((((number x y z 30027018240).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 6)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 5)).mul (crphi14 (first x y z) (second x y z) (third x y z)))).add
      ((((number x y z 104687616).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 7)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 2)).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 2))).add
      (((number x y z 479321653248).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 8)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 6))).add
      ((((number x y z 12927909888).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 9)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 3)).mul (crphi14 (first x y z) (second x y z) (third x y z)))).add
      (((number x y z 71049216).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 10)).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 2))).sub
      (((number x y z 78531526656).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 11)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 4))).sub
      ((((number x y z 1063845888).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 12)).mul (crphi6 (first x y z) (second x y z) (third x y z))).mul (crphi14 (first x y z) (second x y z) (third x y z)))).add
      (((number x y z 3938451456).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 14)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 2)))

set_option maxHeartbeats 4000000 in
theorem verified220 (x y z : k) :
    piece220 (adjoint x y z) = inv220 (rklein x y z) (rphi6 x y z) (rphi14 x y z) := by
  apply agree (c220 x y z) (r220 x y z)
  · decide
  · decide +kernel
  · decide +kernel

def piece211 (A : M k) :=
    3*A 0 0*A 0 0*A 0 1*A 1 2+
    3*A 1 0*A 1 0*A 1 1*A 2 2+
    3*A 0 2*A 2 0*A 2 0*A 2 1+
    3*A 0 0*A 0 0*A 0 2*A 1 1+
    3*A 1 0*A 1 0*A 1 2*A 2 1+
    3*A 0 1*A 2 0*A 2 0*A 2 2+
    6*A 0 0*A 0 1*A 0 2*A 1 0+
    6*A 1 0*A 1 1*A 1 2*A 2 0+
    6*A 0 0*A 2 0*A 2 1*A 2 2
private theorem c211 (x y z : k) :
    Cert x y z 60 53833754212067966976 (piece211 (adjoint x y z)) (piece211 (adjoint 1 radix (radix^73))) := by
  unfold piece211
  simpa only [Nat.cast_ofNat] using!
    (((((((((((((number x y z 3).mul (ca00 x y z)).mul (ca00 x y z)).mul (ca01 x y z)).mul (ca12 x y z)).add
      (((((number x y z 3).mul (ca10 x y z)).mul (ca10 x y z)).mul (ca11 x y z)).mul (ca22 x y z))).add
      (((((number x y z 3).mul (ca02 x y z)).mul (ca20 x y z)).mul (ca20 x y z)).mul (ca21 x y z))).add
      (((((number x y z 3).mul (ca00 x y z)).mul (ca00 x y z)).mul (ca02 x y z)).mul (ca11 x y z))).add
      (((((number x y z 3).mul (ca10 x y z)).mul (ca10 x y z)).mul (ca12 x y z)).mul (ca21 x y z))).add
      (((((number x y z 3).mul (ca01 x y z)).mul (ca20 x y z)).mul (ca20 x y z)).mul (ca22 x y z))).add
      (((((number x y z 6).mul (ca00 x y z)).mul (ca01 x y z)).mul (ca02 x y z)).mul (ca10 x y z))).add
      (((((number x y z 6).mul (ca10 x y z)).mul (ca11 x y z)).mul (ca12 x y z)).mul (ca20 x y z))).add
      (((((number x y z 6).mul (ca00 x y z)).mul (ca20 x y z)).mul (ca21 x y z)).mul (ca22 x y z)))
def inv211 (f g h : k) :=
    263424*g^3*h^3-
    113799168*g^10-
    24696*f*h^4+
    323108352*f*g^7*h+
    1921920*f^2*g^4*h^2-
    1071168*f^3*g*h^3+
    16889929728*f^3*g^8-
    102435840*f^4*g^5*h+
    858624*f^5*g^2*h^2-
    6132400128*f^6*g^6-
    46116864*f^7*g^3*h-
    903168*f^8*h^2+
    863502336*f^9*g^4+
    15482880*f^10*g*h-
    59768832*f^12*g^2
private theorem r211 (x y z : k) :
    Cert x y z 60 22889032902071543808 (inv211 (rklein x y z) (rphi6 x y z) (rphi14 x y z))
      (inv211 (rklein 1 radix (radix^73)) (rphi6 1 radix (radix^73)) (rphi14 1 radix (radix^73))) := by
  unfold inv211
  simpa only [Nat.cast_ofNat] using!
    (((((((((((((((((number x y z 263424).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 3)).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 3)).sub
      ((number x y z 113799168).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 10))).sub
      (((number x y z 24696).mul (crklein (first x y z) (second x y z) (third x y z))).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 4))).add
      ((((number x y z 323108352).mul (crklein (first x y z) (second x y z) (third x y z))).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 7)).mul (crphi14 (first x y z) (second x y z) (third x y z)))).add
      ((((number x y z 1921920).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 2)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 4)).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 2))).sub
      ((((number x y z 1071168).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 3)).mul (crphi6 (first x y z) (second x y z) (third x y z))).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 3))).add
      (((number x y z 16889929728).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 3)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 8))).sub
      ((((number x y z 102435840).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 4)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 5)).mul (crphi14 (first x y z) (second x y z) (third x y z)))).add
      ((((number x y z 858624).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 5)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 2)).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 2))).sub
      (((number x y z 6132400128).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 6)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 6))).sub
      ((((number x y z 46116864).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 7)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 3)).mul (crphi14 (first x y z) (second x y z) (third x y z)))).sub
      (((number x y z 903168).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 8)).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 2))).add
      (((number x y z 863502336).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 9)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 4))).add
      ((((number x y z 15482880).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 10)).mul (crphi6 (first x y z) (second x y z) (third x y z))).mul (crphi14 (first x y z) (second x y z) (third x y z)))).sub
      (((number x y z 59768832).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 12)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 2)))

set_option maxHeartbeats 4000000 in
theorem verified211 (x y z : k) :
    piece211 (adjoint x y z) = inv211 (rklein x y z) (rphi6 x y z) (rphi14 x y z) := by
  apply agree (c211 x y z) (r211 x y z)
  · decide
  · decide +kernel
  · decide +kernel

def piece202 (A : M k) :=
    3*A 0 0*A 0 0*A 0 2*A 1 2+
    3*A 1 0*A 1 0*A 1 2*A 2 2+
    3*A 0 2*A 2 0*A 2 0*A 2 2+
    3*A 0 0*A 0 2*A 0 2*A 1 0+
    3*A 1 0*A 1 2*A 1 2*A 2 0+
    3*A 0 0*A 2 0*A 2 2*A 2 2
private theorem c202 (x y z : k) :
    Cert x y z 52 38261374706515968 (piece202 (adjoint x y z)) (piece202 (adjoint 1 radix (radix^73))) := by
  unfold piece202
  simpa only [Nat.cast_ofNat] using!
    ((((((((((number x y z 3).mul (ca00 x y z)).mul (ca00 x y z)).mul (ca02 x y z)).mul (ca12 x y z)).add
      (((((number x y z 3).mul (ca10 x y z)).mul (ca10 x y z)).mul (ca12 x y z)).mul (ca22 x y z))).add
      (((((number x y z 3).mul (ca02 x y z)).mul (ca20 x y z)).mul (ca20 x y z)).mul (ca22 x y z))).add
      (((((number x y z 3).mul (ca00 x y z)).mul (ca02 x y z)).mul (ca02 x y z)).mul (ca10 x y z))).add
      (((((number x y z 3).mul (ca10 x y z)).mul (ca12 x y z)).mul (ca12 x y z)).mul (ca20 x y z))).add
      (((((number x y z 3).mul (ca00 x y z)).mul (ca20 x y z)).mul (ca22 x y z)).mul (ca22 x y z)))
def inv202 (f g h : k) :=
    -42336*g^4*h^2+
    11676*f*g*h^3-
    61979904*f*g^8+
    9506880*f^2*g^5*h+
    458400*f^3*g^2*h^2+
    186158592*f^4*g^6-
    923904*f^5*g^3*h-
    75264*f^6*h^2-
    59516928*f^7*g^4-
    64512*f^8*g*h+
    4939776*f^10*g^2
private theorem r202 (x y z : k) :
    Cert x y z 52 24540715952658432 (inv202 (rklein x y z) (rphi6 x y z) (rphi14 x y z))
      (inv202 (rklein 1 radix (radix^73)) (rphi6 1 radix (radix^73)) (rphi14 1 radix (radix^73))) := by
  unfold inv202
  simpa only [Nat.cast_ofNat] using!
    (((((((((((((number x y z 42336).neg.mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 4)).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 2)).add
      ((((number x y z 11676).mul (crklein (first x y z) (second x y z) (third x y z))).mul (crphi6 (first x y z) (second x y z) (third x y z))).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 3))).sub
      (((number x y z 61979904).mul (crklein (first x y z) (second x y z) (third x y z))).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 8))).add
      ((((number x y z 9506880).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 2)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 5)).mul (crphi14 (first x y z) (second x y z) (third x y z)))).add
      ((((number x y z 458400).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 3)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 2)).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 2))).add
      (((number x y z 186158592).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 4)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 6))).sub
      ((((number x y z 923904).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 5)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 3)).mul (crphi14 (first x y z) (second x y z) (third x y z)))).sub
      (((number x y z 75264).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 6)).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 2))).sub
      (((number x y z 59516928).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 7)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 4))).sub
      ((((number x y z 64512).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 8)).mul (crphi6 (first x y z) (second x y z) (third x y z))).mul (crphi14 (first x y z) (second x y z) (third x y z)))).add
      (((number x y z 4939776).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 10)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 2)))

set_option maxHeartbeats 4000000 in
theorem verified202 (x y z : k) :
    piece202 (adjoint x y z) = inv202 (rklein x y z) (rphi6 x y z) (rphi14 x y z) := by
  apply agree (c202 x y z) (r202 x y z)
  · decide
  · decide +kernel
  · decide +kernel

def piece130 (A : M k) :=
    3*A 0 0*A 0 1*A 0 1*A 1 1+
    3*A 1 0*A 1 1*A 1 1*A 2 1+
    3*A 0 1*A 2 0*A 2 1*A 2 1+
    A 0 1*A 0 1*A 0 1*A 1 0+
    A 1 1*A 1 1*A 1 1*A 2 0+
    A 0 0*A 2 1*A 2 1*A 2 1
private theorem c130 (x y z : k) :
    Cert x y z 66 3156003840682484563968 (piece130 (adjoint x y z)) (piece130 (adjoint 1 radix (radix^73))) := by
  unfold piece130
  simpa only [Nat.cast_ofNat] using!
    ((((((((((number x y z 3).mul (ca00 x y z)).mul (ca01 x y z)).mul (ca01 x y z)).mul (ca11 x y z)).add
      (((((number x y z 3).mul (ca10 x y z)).mul (ca11 x y z)).mul (ca11 x y z)).mul (ca21 x y z))).add
      (((((number x y z 3).mul (ca01 x y z)).mul (ca20 x y z)).mul (ca21 x y z)).mul (ca21 x y z))).add
      ((((ca01 x y z).mul (ca01 x y z)).mul (ca01 x y z)).mul (ca10 x y z))).add
      ((((ca11 x y z).mul (ca11 x y z)).mul (ca11 x y z)).mul (ca20 x y z))).add
      ((((ca00 x y z).mul (ca21 x y z)).mul (ca21 x y z)).mul (ca21 x y z)))
def inv130 (f g h : k) :=
    1536640*g^4*h^3+
    531062784*g^11+
    186592*f*g*h^4-
    75866112*f*g^8*h+
    234096128*f^2*g^5*h^2+
    17687040*f^3*g^2*h^3-
    18220711936*f^3*g^9+
    11632803840*f^4*g^6*h+
    479997952*f^5*g^3*h^2+
    6064128*f^6*h^3+
    324455333888*f^6*g^7+
    7620919296*f^7*g^4*h-
    6004736*f^8*g*h^2-
    137111142400*f^9*g^5-
    2169765888*f^10*g^2*h+
    15925248000*f^12*g^3+
    33030144*f^13*h-
    272629760*f^15*g
private theorem r130 (x y z : k) :
    Cert x y z 66 2930691918021102600192 (inv130 (rklein x y z) (rphi6 x y z) (rphi14 x y z))
      (inv130 (rklein 1 radix (radix^73)) (rphi6 1 radix (radix^73)) (rphi14 1 radix (radix^73))) := by
  unfold inv130
  simpa only [Nat.cast_ofNat] using!
    ((((((((((((((((((((number x y z 1536640).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 4)).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 3)).add
      ((number x y z 531062784).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 11))).add
      ((((number x y z 186592).mul (crklein (first x y z) (second x y z) (third x y z))).mul (crphi6 (first x y z) (second x y z) (third x y z))).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 4))).sub
      ((((number x y z 75866112).mul (crklein (first x y z) (second x y z) (third x y z))).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 8)).mul (crphi14 (first x y z) (second x y z) (third x y z)))).add
      ((((number x y z 234096128).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 2)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 5)).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 2))).add
      ((((number x y z 17687040).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 3)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 2)).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 3))).sub
      (((number x y z 18220711936).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 3)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 9))).add
      ((((number x y z 11632803840).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 4)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 6)).mul (crphi14 (first x y z) (second x y z) (third x y z)))).add
      ((((number x y z 479997952).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 5)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 3)).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 2))).add
      (((number x y z 6064128).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 6)).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 3))).add
      (((number x y z 324455333888).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 6)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 7))).add
      ((((number x y z 7620919296).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 7)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 4)).mul (crphi14 (first x y z) (second x y z) (third x y z)))).sub
      ((((number x y z 6004736).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 8)).mul (crphi6 (first x y z) (second x y z) (third x y z))).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 2))).sub
      (((number x y z 137111142400).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 9)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 5))).sub
      ((((number x y z 2169765888).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 10)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 2)).mul (crphi14 (first x y z) (second x y z) (third x y z)))).add
      (((number x y z 15925248000).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 12)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 3))).add
      (((number x y z 33030144).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 13)).mul (crphi14 (first x y z) (second x y z) (third x y z)))).sub
      (((number x y z 272629760).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 15)).mul (crphi6 (first x y z) (second x y z) (third x y z))))

set_option maxHeartbeats 4000000 in
theorem verified130 (x y z : k) :
    piece130 (adjoint x y z) = inv130 (rklein x y z) (rphi6 x y z) (rphi14 x y z) := by
  apply agree (c130 x y z) (r130 x y z)
  · decide
  · decide +kernel
  · decide +kernel

def piece121 (A : M k) :=
    3*A 0 0*A 0 1*A 0 1*A 1 2+
    3*A 1 0*A 1 1*A 1 1*A 2 2+
    3*A 0 2*A 2 0*A 2 1*A 2 1+
    6*A 0 0*A 0 1*A 0 2*A 1 1+
    6*A 1 0*A 1 1*A 1 2*A 2 1+
    6*A 0 1*A 2 0*A 2 1*A 2 2+
    3*A 0 1*A 0 1*A 0 2*A 1 0+
    3*A 1 1*A 1 1*A 1 2*A 2 0+
    3*A 0 0*A 2 1*A 2 1*A 2 2
private theorem c121 (x y z : k) :
    Cert x y z 58 13458438553016991744 (piece121 (adjoint x y z)) (piece121 (adjoint 1 radix (radix^73))) := by
  unfold piece121
  simpa only [Nat.cast_ofNat] using!
    (((((((((((((number x y z 3).mul (ca00 x y z)).mul (ca01 x y z)).mul (ca01 x y z)).mul (ca12 x y z)).add
      (((((number x y z 3).mul (ca10 x y z)).mul (ca11 x y z)).mul (ca11 x y z)).mul (ca22 x y z))).add
      (((((number x y z 3).mul (ca02 x y z)).mul (ca20 x y z)).mul (ca21 x y z)).mul (ca21 x y z))).add
      (((((number x y z 6).mul (ca00 x y z)).mul (ca01 x y z)).mul (ca02 x y z)).mul (ca11 x y z))).add
      (((((number x y z 6).mul (ca10 x y z)).mul (ca11 x y z)).mul (ca12 x y z)).mul (ca21 x y z))).add
      (((((number x y z 6).mul (ca01 x y z)).mul (ca20 x y z)).mul (ca21 x y z)).mul (ca22 x y z))).add
      (((((number x y z 3).mul (ca01 x y z)).mul (ca01 x y z)).mul (ca02 x y z)).mul (ca10 x y z))).add
      (((((number x y z 3).mul (ca11 x y z)).mul (ca11 x y z)).mul (ca12 x y z)).mul (ca20 x y z))).add
      (((((number x y z 3).mul (ca00 x y z)).mul (ca21 x y z)).mul (ca21 x y z)).mul (ca22 x y z)))
def inv121 (f g h : k) :=
    -2370816*g^5*h^2-
    169344*f*g^2*h^3-
    195084288*f*g^9-
    242049024*f^2*g^6*h-
    6601728*f^3*g^3*h^2+
    416640*f^4*h^3-
    1867063296*f^4*g^7+
    547399680*f^5*g^4*h+
    9520128*f^6*g*h^2+
    1335410688*f^7*g^5-
    78323712*f^8*g^2*h-
    510984192*f^10*g^3-
    7569408*f^11*h+
    63700992*f^13*g
private theorem r121 (x y z : k) :
    Cert x y z 58 5517525192934072320 (inv121 (rklein x y z) (rphi6 x y z) (rphi14 x y z))
      (inv121 (rklein 1 radix (radix^73)) (rphi6 1 radix (radix^73)) (rphi14 1 radix (radix^73))) := by
  unfold inv121
  simpa only [Nat.cast_ofNat] using!
    ((((((((((((((((number x y z 2370816).neg.mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 5)).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 2)).sub
      ((((number x y z 169344).mul (crklein (first x y z) (second x y z) (third x y z))).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 2)).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 3))).sub
      (((number x y z 195084288).mul (crklein (first x y z) (second x y z) (third x y z))).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 9))).sub
      ((((number x y z 242049024).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 2)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 6)).mul (crphi14 (first x y z) (second x y z) (third x y z)))).sub
      ((((number x y z 6601728).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 3)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 3)).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 2))).add
      (((number x y z 416640).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 4)).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 3))).sub
      (((number x y z 1867063296).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 4)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 7))).add
      ((((number x y z 547399680).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 5)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 4)).mul (crphi14 (first x y z) (second x y z) (third x y z)))).add
      ((((number x y z 9520128).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 6)).mul (crphi6 (first x y z) (second x y z) (third x y z))).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 2))).add
      (((number x y z 1335410688).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 7)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 5))).sub
      ((((number x y z 78323712).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 8)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 2)).mul (crphi14 (first x y z) (second x y z) (third x y z)))).sub
      (((number x y z 510984192).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 10)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 3))).sub
      (((number x y z 7569408).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 11)).mul (crphi14 (first x y z) (second x y z) (third x y z)))).add
      (((number x y z 63700992).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 13)).mul (crphi6 (first x y z) (second x y z) (third x y z))))

set_option maxHeartbeats 4000000 in
theorem verified121 (x y z : k) :
    piece121 (adjoint x y z) = inv121 (rklein x y z) (rphi6 x y z) (rphi14 x y z) := by
  apply agree (c121 x y z) (r121 x y z)
  · decide
  · decide +kernel
  · decide +kernel

def piece112 (A : M k) :=
    6*A 0 0*A 0 1*A 0 2*A 1 2+
    6*A 1 0*A 1 1*A 1 2*A 2 2+
    6*A 0 2*A 2 0*A 2 1*A 2 2+
    3*A 0 0*A 0 2*A 0 2*A 1 1+
    3*A 1 0*A 1 2*A 1 2*A 2 1+
    3*A 0 1*A 2 0*A 2 2*A 2 2+
    3*A 0 1*A 0 2*A 0 2*A 1 0+
    3*A 1 1*A 1 2*A 1 2*A 2 0+
    3*A 0 0*A 2 1*A 2 2*A 2 2
private theorem c112 (x y z : k) :
    Cert x y z 50 19130687353257984 (piece112 (adjoint x y z)) (piece112 (adjoint 1 radix (radix^73))) := by
  unfold piece112
  simpa only [Nat.cast_ofNat] using!
    (((((((((((((number x y z 6).mul (ca00 x y z)).mul (ca01 x y z)).mul (ca02 x y z)).mul (ca12 x y z)).add
      (((((number x y z 6).mul (ca10 x y z)).mul (ca11 x y z)).mul (ca12 x y z)).mul (ca22 x y z))).add
      (((((number x y z 6).mul (ca02 x y z)).mul (ca20 x y z)).mul (ca21 x y z)).mul (ca22 x y z))).add
      (((((number x y z 3).mul (ca00 x y z)).mul (ca02 x y z)).mul (ca02 x y z)).mul (ca11 x y z))).add
      (((((number x y z 3).mul (ca10 x y z)).mul (ca12 x y z)).mul (ca12 x y z)).mul (ca21 x y z))).add
      (((((number x y z 3).mul (ca01 x y z)).mul (ca20 x y z)).mul (ca22 x y z)).mul (ca22 x y z))).add
      (((((number x y z 3).mul (ca01 x y z)).mul (ca02 x y z)).mul (ca02 x y z)).mul (ca10 x y z))).add
      (((((number x y z 3).mul (ca11 x y z)).mul (ca12 x y z)).mul (ca12 x y z)).mul (ca20 x y z))).add
      (((((number x y z 3).mul (ca00 x y z)).mul (ca21 x y z)).mul (ca22 x y z)).mul (ca22 x y z)))
def inv112 (f g h : k) :=
    1016064*g^6*h+
    64512*f*g^3*h^2+
    6720*f^2*h^3+
    79736832*f^2*g^7+
    7855104*f^3*g^4*h+
    102912*f^4*g*h^2-
    147357696*f^5*g^5-
    4251648*f^6*g^2*h+
    42369024*f^8*g^3+
    344064*f^9*h-
    3145728*f^11*g
private theorem r112 (x y z : k) :
    Cert x y z 50 7870823322955776 (inv112 (rklein x y z) (rphi6 x y z) (rphi14 x y z))
      (inv112 (rklein 1 radix (radix^73)) (rphi6 1 radix (radix^73)) (rphi14 1 radix (radix^73))) := by
  unfold inv112
  simpa only [Nat.cast_ofNat] using!
    (((((((((((((number x y z 1016064).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 6)).mul (crphi14 (first x y z) (second x y z) (third x y z))).add
      ((((number x y z 64512).mul (crklein (first x y z) (second x y z) (third x y z))).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 3)).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 2))).add
      (((number x y z 6720).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 2)).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 3))).add
      (((number x y z 79736832).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 2)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 7))).add
      ((((number x y z 7855104).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 3)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 4)).mul (crphi14 (first x y z) (second x y z) (third x y z)))).add
      ((((number x y z 102912).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 4)).mul (crphi6 (first x y z) (second x y z) (third x y z))).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 2))).sub
      (((number x y z 147357696).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 5)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 5))).sub
      ((((number x y z 4251648).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 6)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 2)).mul (crphi14 (first x y z) (second x y z) (third x y z)))).add
      (((number x y z 42369024).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 8)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 3))).add
      (((number x y z 344064).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 9)).mul (crphi14 (first x y z) (second x y z) (third x y z)))).sub
      (((number x y z 3145728).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 11)).mul (crphi6 (first x y z) (second x y z) (third x y z))))

set_option maxHeartbeats 4000000 in
theorem verified112 (x y z : k) :
    piece112 (adjoint x y z) = inv112 (rklein x y z) (rphi6 x y z) (rphi14 x y z) := by
  apply agree (c112 x y z) (r112 x y z)
  · decide
  · decide +kernel
  · decide +kernel

def piece103 (A : M k) :=
    3*A 0 0*A 0 2*A 0 2*A 1 2+
    3*A 1 0*A 1 2*A 1 2*A 2 2+
    3*A 0 2*A 2 0*A 2 2*A 2 2+
    A 0 2*A 0 2*A 0 2*A 1 0+
    A 1 2*A 1 2*A 1 2*A 2 0+
    A 0 0*A 2 2*A 2 2*A 2 2
private theorem c103 (x y z : k) :
    Cert x y z 42 9064528478208 (piece103 (adjoint x y z)) (piece103 (adjoint 1 radix (radix^73))) := by
  unfold piece103
  simpa only [Nat.cast_ofNat] using!
    ((((((((((number x y z 3).mul (ca00 x y z)).mul (ca02 x y z)).mul (ca02 x y z)).mul (ca12 x y z)).add
      (((((number x y z 3).mul (ca10 x y z)).mul (ca12 x y z)).mul (ca12 x y z)).mul (ca22 x y z))).add
      (((((number x y z 3).mul (ca02 x y z)).mul (ca20 x y z)).mul (ca22 x y z)).mul (ca22 x y z))).add
      ((((ca02 x y z).mul (ca02 x y z)).mul (ca02 x y z)).mul (ca10 x y z))).add
      ((((ca12 x y z).mul (ca12 x y z)).mul (ca12 x y z)).mul (ca20 x y z))).add
      ((((ca00 x y z).mul (ca22 x y z)).mul (ca22 x y z)).mul (ca22 x y z)))
def inv103 (f g h : k) :=
    14*h^3-
    169344*g^7+
    12960*f*g^4*h-
    1712*f^2*g*h^2-
    1850624*f^3*g^5-
    65664*f^4*g^2*h+
    736256*f^6*g^3+
    10752*f^7*h-
    69632*f^9*g
private theorem r103 (x y z : k) :
    Cert x y z 42 4453680675456 (inv103 (rklein x y z) (rphi6 x y z) (rphi14 x y z))
      (inv103 (rklein 1 radix (radix^73)) (rphi6 1 radix (radix^73)) (rphi14 1 radix (radix^73))) := by
  unfold inv103
  simpa only [Nat.cast_ofNat] using!
    ((((((((((number x y z 14).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 3)).sub
      ((number x y z 169344).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 7))).add
      ((((number x y z 12960).mul (crklein (first x y z) (second x y z) (third x y z))).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 4)).mul (crphi14 (first x y z) (second x y z) (third x y z)))).sub
      ((((number x y z 1712).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 2)).mul (crphi6 (first x y z) (second x y z) (third x y z))).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 2))).sub
      (((number x y z 1850624).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 3)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 5))).sub
      ((((number x y z 65664).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 4)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 2)).mul (crphi14 (first x y z) (second x y z) (third x y z)))).add
      (((number x y z 736256).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 6)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 3))).add
      (((number x y z 10752).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 7)).mul (crphi14 (first x y z) (second x y z) (third x y z)))).sub
      (((number x y z 69632).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 9)).mul (crphi6 (first x y z) (second x y z) (third x y z))))

set_option maxHeartbeats 4000000 in
theorem verified103 (x y z : k) :
    piece103 (adjoint x y z) = inv103 (rklein x y z) (rphi6 x y z) (rphi14 x y z) := by
  apply agree (c103 x y z) (r103 x y z)
  · decide
  · decide +kernel
  · decide +kernel

def piece040 (A : M k) :=
    A 0 1*A 0 1*A 0 1*A 1 1+
    A 1 1*A 1 1*A 1 1*A 2 1+
    A 0 1*A 2 1*A 2 1*A 2 1
private theorem c040 (x y z : k) :
    Cert x y z 64 197250240042655285248 (piece040 (adjoint x y z)) (piece040 (adjoint 1 radix (radix^73))) := by
  exact ((((((ca01 x y z).mul (ca01 x y z)).mul (ca01 x y z)).mul (ca11 x y z)).add
      ((((ca11 x y z).mul (ca11 x y z)).mul (ca11 x y z)).mul (ca21 x y z))).add
      ((((ca01 x y z).mul (ca21 x y z)).mul (ca21 x y z)).mul (ca21 x y z)))
def inv040 (f g h : k) :=
    -5531904*g^6*h^2+
    1997632*f*g^3*h^3-
    265531392*f*g^10+
    93296*f^2*h^4-
    141195264*f^2*g^7*h+
    242789120*f^3*g^4*h^2+
    7977984*f^4*g*h^3+
    9634594816*f^4*g^8+
    5729898496*f^5*g^5*h+
    53473280*f^6*g^2*h^2-
    71854899200*f^7*g^6-
    4632690688*f^8*g^3*h-
    45113344*f^9*h^2+
    27406499840*f^10*g^4+
    703856640*f^11*g*h-
    2685403136*f^13*g^2-
    1048576*f^16
private theorem r040 (x y z : k) :
    Cert x y z 64 546809896070069022720 (inv040 (rklein x y z) (rphi6 x y z) (rphi14 x y z))
      (inv040 (rklein 1 radix (radix^73)) (rphi6 1 radix (radix^73)) (rphi14 1 radix (radix^73))) := by
  unfold inv040
  simpa only [Nat.cast_ofNat] using!
    (((((((((((((((((((number x y z 5531904).neg.mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 6)).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 2)).add
      ((((number x y z 1997632).mul (crklein (first x y z) (second x y z) (third x y z))).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 3)).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 3))).sub
      (((number x y z 265531392).mul (crklein (first x y z) (second x y z) (third x y z))).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 10))).add
      (((number x y z 93296).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 2)).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 4))).sub
      ((((number x y z 141195264).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 2)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 7)).mul (crphi14 (first x y z) (second x y z) (third x y z)))).add
      ((((number x y z 242789120).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 3)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 4)).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 2))).add
      ((((number x y z 7977984).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 4)).mul (crphi6 (first x y z) (second x y z) (third x y z))).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 3))).add
      (((number x y z 9634594816).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 4)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 8))).add
      ((((number x y z 5729898496).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 5)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 5)).mul (crphi14 (first x y z) (second x y z) (third x y z)))).add
      ((((number x y z 53473280).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 6)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 2)).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 2))).sub
      (((number x y z 71854899200).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 7)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 6))).sub
      ((((number x y z 4632690688).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 8)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 3)).mul (crphi14 (first x y z) (second x y z) (third x y z)))).sub
      (((number x y z 45113344).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 9)).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 2))).add
      (((number x y z 27406499840).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 10)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 4))).add
      ((((number x y z 703856640).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 11)).mul (crphi6 (first x y z) (second x y z) (third x y z))).mul (crphi14 (first x y z) (second x y z) (third x y z)))).sub
      (((number x y z 2685403136).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 13)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 2))).sub
      ((number x y z 1048576).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 16)))

set_option maxHeartbeats 4000000 in
theorem verified040 (x y z : k) :
    piece040 (adjoint x y z) = inv040 (rklein x y z) (rphi6 x y z) (rphi14 x y z) := by
  apply agree (c040 x y z) (r040 x y z)
  · decide
  · decide +kernel
  · decide +kernel

def piece031 (A : M k) :=
    A 0 1*A 0 1*A 0 1*A 1 2+
    A 1 1*A 1 1*A 1 1*A 2 2+
    A 0 2*A 2 1*A 2 1*A 2 1+
    3*A 0 1*A 0 1*A 0 2*A 1 1+
    3*A 1 1*A 1 1*A 1 2*A 2 1+
    3*A 0 1*A 2 1*A 2 1*A 2 2
private theorem c031 (x y z : k) :
    Cert x y z 56 1121536546084749312 (piece031 (adjoint x y z)) (piece031 (adjoint 1 radix (radix^73))) := by
  unfold piece031
  simpa only [Nat.cast_ofNat] using!
    (((((((((ca01 x y z).mul (ca01 x y z)).mul (ca01 x y z)).mul (ca12 x y z)).add
      ((((ca11 x y z).mul (ca11 x y z)).mul (ca11 x y z)).mul (ca22 x y z))).add
      ((((ca02 x y z).mul (ca21 x y z)).mul (ca21 x y z)).mul (ca21 x y z))).add
      (((((number x y z 3).mul (ca01 x y z)).mul (ca01 x y z)).mul (ca02 x y z)).mul (ca11 x y z))).add
      (((((number x y z 3).mul (ca11 x y z)).mul (ca11 x y z)).mul (ca12 x y z)).mul (ca21 x y z))).add
      (((((number x y z 3).mul (ca01 x y z)).mul (ca21 x y z)).mul (ca21 x y z)).mul (ca22 x y z)))
def inv031 (f g h : k) :=
    2744*h^4+
    4741632*g^7*h-
    921984*f*g^4*h^2+
    178752*f^2*g*h^3+
    180633600*f^2*g^8-
    151180288*f^3*g^5*h-
    2942464*f^4*g^2*h^2-
    4366745600*f^5*g^6-
    164556800*f^6*g^3*h-
    2473984*f^7*h^2+
    1882619904*f^8*g^4+
    42713088*f^9*g*h-
    206962688*f^11*g^2+
    524288*f^14
private theorem r031 (x y z : k) :
    Cert x y z 56 1328956544325040128 (inv031 (rklein x y z) (rphi6 x y z) (rphi14 x y z))
      (inv031 (rklein 1 radix (radix^73)) (rphi6 1 radix (radix^73)) (rphi14 1 radix (radix^73))) := by
  unfold inv031
  simpa only [Nat.cast_ofNat] using!
    (((((((((((((((number x y z 2744).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 4)).add
      (((number x y z 4741632).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 7)).mul (crphi14 (first x y z) (second x y z) (third x y z)))).sub
      ((((number x y z 921984).mul (crklein (first x y z) (second x y z) (third x y z))).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 4)).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 2))).add
      ((((number x y z 178752).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 2)).mul (crphi6 (first x y z) (second x y z) (third x y z))).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 3))).add
      (((number x y z 180633600).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 2)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 8))).sub
      ((((number x y z 151180288).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 3)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 5)).mul (crphi14 (first x y z) (second x y z) (third x y z)))).sub
      ((((number x y z 2942464).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 4)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 2)).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 2))).sub
      (((number x y z 4366745600).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 5)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 6))).sub
      ((((number x y z 164556800).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 6)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 3)).mul (crphi14 (first x y z) (second x y z) (third x y z)))).sub
      (((number x y z 2473984).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 7)).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 2))).add
      (((number x y z 1882619904).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 8)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 4))).add
      ((((number x y z 42713088).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 9)).mul (crphi6 (first x y z) (second x y z) (third x y z))).mul (crphi14 (first x y z) (second x y z) (third x y z)))).sub
      (((number x y z 206962688).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 11)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 2))).add
      ((number x y z 524288).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 14)))

set_option maxHeartbeats 4000000 in
theorem verified031 (x y z : k) :
    piece031 (adjoint x y z) = inv031 (rklein x y z) (rphi6 x y z) (rphi14 x y z) := by
  apply agree (c031 x y z) (r031 x y z)
  · decide
  · decide +kernel
  · decide +kernel

def piece022 (A : M k) :=
    3*A 0 1*A 0 1*A 0 2*A 1 2+
    3*A 1 1*A 1 1*A 1 2*A 2 2+
    3*A 0 2*A 2 1*A 2 1*A 2 2+
    3*A 0 1*A 0 2*A 0 2*A 1 1+
    3*A 1 1*A 1 2*A 1 2*A 2 1+
    3*A 0 1*A 2 1*A 2 2*A 2 2
private theorem c022 (x y z : k) :
    Cert x y z 48 2391335919157248 (piece022 (adjoint x y z)) (piece022 (adjoint 1 radix (radix^73))) := by
  unfold piece022
  simpa only [Nat.cast_ofNat] using!
    ((((((((((number x y z 3).mul (ca01 x y z)).mul (ca01 x y z)).mul (ca02 x y z)).mul (ca12 x y z)).add
      (((((number x y z 3).mul (ca11 x y z)).mul (ca11 x y z)).mul (ca12 x y z)).mul (ca22 x y z))).add
      (((((number x y z 3).mul (ca02 x y z)).mul (ca21 x y z)).mul (ca21 x y z)).mul (ca22 x y z))).add
      (((((number x y z 3).mul (ca01 x y z)).mul (ca02 x y z)).mul (ca02 x y z)).mul (ca11 x y z))).add
      (((((number x y z 3).mul (ca11 x y z)).mul (ca12 x y z)).mul (ca12 x y z)).mul (ca21 x y z))).add
      (((((number x y z 3).mul (ca01 x y z)).mul (ca21 x y z)).mul (ca22 x y z)).mul (ca22 x y z)))
def inv022 (f g h : k) :=
    -2940*g*h^3-
    1016064*g^8-
    254016*f*g^5*h-
    245280*f^2*g^2*h^2+
    9687552*f^3*g^6-
    2939136*f^4*g^3*h-
    54912*f^5*h^2+
    2555904*f^6*g^4+
    936960*f^7*g*h-
    589824*f^9*g^2-
    98304*f^12
private theorem r022 (x y z : k) :
    Cert x y z 48 1717424069566464 (inv022 (rklein x y z) (rphi6 x y z) (rphi14 x y z))
      (inv022 (rklein 1 radix (radix^73)) (rphi6 1 radix (radix^73)) (rphi14 1 radix (radix^73))) := by
  unfold inv022
  simpa only [Nat.cast_ofNat] using!
    (((((((((((((number x y z 2940).neg.mul (crphi6 (first x y z) (second x y z) (third x y z))).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 3)).sub
      ((number x y z 1016064).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 8))).sub
      ((((number x y z 254016).mul (crklein (first x y z) (second x y z) (third x y z))).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 5)).mul (crphi14 (first x y z) (second x y z) (third x y z)))).sub
      ((((number x y z 245280).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 2)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 2)).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 2))).add
      (((number x y z 9687552).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 3)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 6))).sub
      ((((number x y z 2939136).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 4)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 3)).mul (crphi14 (first x y z) (second x y z) (third x y z)))).sub
      (((number x y z 54912).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 5)).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 2))).add
      (((number x y z 2555904).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 6)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 4))).add
      ((((number x y z 936960).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 7)).mul (crphi6 (first x y z) (second x y z) (third x y z))).mul (crphi14 (first x y z) (second x y z) (third x y z)))).sub
      (((number x y z 589824).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 9)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 2))).sub
      ((number x y z 98304).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 12)))

set_option maxHeartbeats 4000000 in
theorem verified022 (x y z : k) :
    piece022 (adjoint x y z) = inv022 (rklein x y z) (rphi6 x y z) (rphi14 x y z) := by
  apply agree (c022 x y z) (r022 x y z)
  · decide
  · decide +kernel
  · decide +kernel

def piece013 (A : M k) :=
    3*A 0 1*A 0 2*A 0 2*A 1 2+
    3*A 1 1*A 1 2*A 1 2*A 2 2+
    3*A 0 2*A 2 1*A 2 2*A 2 2+
    A 0 2*A 0 2*A 0 2*A 1 1+
    A 1 2*A 1 2*A 1 2*A 2 1+
    A 0 1*A 2 2*A 2 2*A 2 2
private theorem c013 (x y z : k) :
    Cert x y z 40 2266132119552 (piece013 (adjoint x y z)) (piece013 (adjoint 1 radix (radix^73))) := by
  unfold piece013
  simpa only [Nat.cast_ofNat] using!
    ((((((((((number x y z 3).mul (ca01 x y z)).mul (ca02 x y z)).mul (ca02 x y z)).mul (ca12 x y z)).add
      (((((number x y z 3).mul (ca11 x y z)).mul (ca12 x y z)).mul (ca12 x y z)).mul (ca22 x y z))).add
      (((((number x y z 3).mul (ca02 x y z)).mul (ca21 x y z)).mul (ca22 x y z)).mul (ca22 x y z))).add
      ((((ca02 x y z).mul (ca02 x y z)).mul (ca02 x y z)).mul (ca11 x y z))).add
      ((((ca12 x y z).mul (ca12 x y z)).mul (ca12 x y z)).mul (ca21 x y z))).add
      ((((ca01 x y z).mul (ca22 x y z)).mul (ca22 x y z)).mul (ca22 x y z)))
def inv013 (f g h : k) :=
    1008*g^2*h^2+
    145152*f*g^6+
    78720*f^2*g^3*h-
    800*f^3*h^2+
    113152*f^4*g^4-
    8192*f^5*g*h-
    79872*f^7*g^2+
    8192*f^10
private theorem r013 (x y z : k) :
    Cert x y z 40 1577678943744 (inv013 (rklein x y z) (rphi6 x y z) (rphi14 x y z))
      (inv013 (rklein 1 radix (radix^73)) (rphi6 1 radix (radix^73)) (rphi14 1 radix (radix^73))) := by
  unfold inv013
  simpa only [Nat.cast_ofNat] using!
    ((((((((((number x y z 1008).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 2)).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 2)).add
      (((number x y z 145152).mul (crklein (first x y z) (second x y z) (third x y z))).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 6))).add
      ((((number x y z 78720).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 2)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 3)).mul (crphi14 (first x y z) (second x y z) (third x y z)))).sub
      (((number x y z 800).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 3)).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 2))).add
      (((number x y z 113152).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 4)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 4))).sub
      ((((number x y z 8192).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 5)).mul (crphi6 (first x y z) (second x y z) (third x y z))).mul (crphi14 (first x y z) (second x y z) (third x y z)))).sub
      (((number x y z 79872).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 7)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 2))).add
      ((number x y z 8192).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 10)))

set_option maxHeartbeats 4000000 in
theorem verified013 (x y z : k) :
    piece013 (adjoint x y z) = inv013 (rklein x y z) (rphi6 x y z) (rphi14 x y z) := by
  apply agree (c013 x y z) (r013 x y z)
  · decide
  · decide +kernel
  · decide +kernel

def piece004 (A : M k) :=
    A 0 2*A 0 2*A 0 2*A 1 2+
    A 1 2*A 1 2*A 1 2*A 2 2+
    A 0 2*A 2 2*A 2 2*A 2 2
private theorem c004 (x y z : k) :
    Cert x y z 32 805306368 (piece004 (adjoint x y z)) (piece004 (adjoint 1 radix (radix^73))) := by
  exact ((((((ca02 x y z).mul (ca02 x y z)).mul (ca02 x y z)).mul (ca12 x y z)).add
      ((((ca12 x y z).mul (ca12 x y z)).mul (ca12 x y z)).mul (ca22 x y z))).add
      ((((ca02 x y z).mul (ca22 x y z)).mul (ca22 x y z)).mul (ca22 x y z)))
def inv004 (f g h : k) :=
    -108*g^3*h-
    3*f*h^2-
    11376*f^2*g^4+
    32*f^3*g*h+
    3392*f^5*g^2-
    256*f^8
private theorem r004 (x y z : k) :
    Cert x y z 32 676202256 (inv004 (rklein x y z) (rphi6 x y z) (rphi14 x y z))
      (inv004 (rklein 1 radix (radix^73)) (rphi6 1 radix (radix^73)) (rphi14 1 radix (radix^73))) := by
  unfold inv004
  simpa only [Nat.cast_ofNat] using!
    ((((((((number x y z 108).neg.mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 3)).mul (crphi14 (first x y z) (second x y z) (third x y z))).sub
      (((number x y z 3).mul (crklein (first x y z) (second x y z) (third x y z))).mul ((crphi14 (first x y z) (second x y z) (third x y z)).pow 2))).sub
      (((number x y z 11376).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 2)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 4))).add
      ((((number x y z 32).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 3)).mul (crphi6 (first x y z) (second x y z) (third x y z))).mul (crphi14 (first x y z) (second x y z) (third x y z)))).add
      (((number x y z 3392).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 5)).mul ((crphi6 (first x y z) (second x y z) (third x y z)).pow 2))).sub
      ((number x y z 256).mul ((crklein (first x y z) (second x y z) (third x y z)).pow 8)))

set_option maxHeartbeats 4000000 in
theorem verified004 (x y z : k) :
    piece004 (adjoint x y z) = inv004 (rklein x y z) (rphi6 x y z) (rphi14 x y z) := by
  apply agree (c004 x y z) (r004 x y z)
  · decide
  · decide +kernel
  · decide +kernel

def standard (f g h x y z : k) :=
    inv400 f g h * x^4+
    inv310 f g h * x^3*y+
    inv301 f g h * x^3*z+
    inv220 f g h * x^2*y^2+
    inv211 f g h * x^2*y*z+
    inv202 f g h * x^2*z^2+
    inv130 f g h * x*y^3+
    inv121 f g h * x*y^2*z+
    inv112 f g h * x*y*z^2+
    inv103 f g h * x*z^3+
    inv040 f g h * y^4+
    inv031 f g h * y^3*z+
    inv022 f g h * y^2*z^2+
    inv013 f g h * y*z^3+
    inv004 f g h * z^4

section
variable {K : Type} [Field K]
set_option maxHeartbeats 2000000 in
theorem expansion (A : M K) (q : V K) :
    F (A *ᵥ q) =
      piece400 A * q 0^4+
      piece310 A * q 0^3*q 1+
      piece301 A * q 0^3*q 2+
      piece220 A * q 0^2*q 1^2+
      piece211 A * q 0^2*q 1*q 2+
      piece202 A * q 0^2*q 2^2+
      piece130 A * q 0*q 1^3+
      piece121 A * q 0*q 1^2*q 2+
      piece112 A * q 0*q 1*q 2^2+
      piece103 A * q 0*q 2^3+
      piece040 A * q 1^4+
      piece031 A * q 1^3*q 2+
      piece022 A * q 1^2*q 2^2+
      piece013 A * q 1*q 2^3+
      piece004 A * q 2^4 := by
  simp [piece400,piece310,piece301,piece220,piece211,piece202,piece130,
    piece121,piece112,piece103,piece040,piece031,piece022,piece013,piece004,
    F,klein,mulVec,dotProduct,Fin.sum_univ_three]
  ring

theorem frame_expansion (v q : V K) :
    F ((jacobian 1 (v 0) (v 1) (v 2)).adjugate *ᵥ q) =
      standard (F v) (H v) (J v) (q 0) (q 1) (q 2) := by
  rw [← adjoint_eq,expansion,verified400,verified310,verified301,verified220,
    verified211,verified202,verified130,verified121,verified112,verified103,
    verified040,verified031,verified022,verified013,verified004]
  rfl

end

end FctCubeSeven.HK.Kron

end
