import Conjectures.Goldbach.FctCube7.C8DyadicOrder

/-! A new monogenic dyadic order for C8.
The transformed root recovers the original octic root with odd denominator
1179, and the reciprocal identity has denominator 24. -/
namespace FctCubeSeven.C8.Dyadic
open C5.Octic C5.Octic.Row
noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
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


def rootNum : Row := ⟨432,756,-2940,-2409,-504,-1708,634,-64⟩
def rootDen : ℤ := 1179
def invRoot : Row := ⟨198,549,-1441,1092,-336,-1,-3,-6⟩
def scaled (u : Row) : Row := homogeneous rootNum rootDen u

def originalRoot : LocalField := value uniformRoot rootNum/(rootDen:LocalField)

theorem uniformRoot_eq : uniformRoot^8=value uniformRoot octic := by
  have h := congrArg (algebraMap LocalOrder LocalField) gen_eq
  rw [map_pow,value_map] at h
  exact h

theorem den_ne {A : Type} [Field A] [CharZero A] : (rootDen:A) ≠ 0 := by
  norm_num [rootDen]

theorem scaled_value (r : Row) :
    value uniformRoot (scaled r)=(rootDen:LocalField)^7 * value originalRoot r :=
  value_homogeneous uniformRoot_eq rootNum rootDen den_ne r

theorem original_eq : originalRoot^8=value originalRoot (Smooth.original 1) := by
  have he : rowPower rootNum 8=scaleRow rootDen (scaled (Smooth.original 1)) := by
    apply matched
    decide +kernel
  have h := congrArg (value uniformRoot) he
  rw [value_powerRow uniformRoot_eq,value_scaleRow,scaled_value] at h
  apply mul_left_cancel₀ (pow_ne_zero 8 (den_ne (A:=LocalField)))
  calc
    _ = ((rootDen:LocalField)*originalRoot)^8 := (mul_pow _ _ _).symm
    _ = (value uniformRoot rootNum)^8 := by rw [originalRoot,mul_div_cancel₀ _ den_ne]
    _ = _ := by rw [h];ring

theorem inverse_eq :
    value originalRoot invRoot=(24:LocalField)*uniformRoot := by
  have he : scaled invRoot=scaleRow (rootDen^7*24) point := by
    apply matched
    decide +kernel
  have h := congrArg (value uniformRoot) he
  rw [scaled_value,value_scaleRow,value_point,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] at h
  apply mul_left_cancel₀ (pow_ne_zero 7 (den_ne (A:=LocalField)))
  rw [h,mul_assoc]

end
end FctCubeSeven.C8.Dyadic
