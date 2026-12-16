import Conjectures.Goldbach.FctCube7.HKKron
import Conjectures.Goldbach.FctCube7.HKFrame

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
