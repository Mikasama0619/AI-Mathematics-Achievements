import Conjectures.Goldbach.Anon16Fermat5p17.Sel011

/- Source: adapted from Conjectures.Goldbach.Anon16Fermat5p13.NRaw and Stoll section 8. -/

namespace Fermat517.NormCert

def Bpack : Int := 2 ^ 280

def Spack : Int := 2 ^ 128

def centered (r b : Int) : Int := (r + b / 2) % b - b / 2

def weight : List Int → Nat
  | [] => 0
  | a::u => a.natAbs + weight u

def fastTrace (a : List Int) (k : Nat) : Int :=
  if k ≤ 17 ∧ a.length ≤ 17 ∧ weight a ≤ 64 then
    17 * centered (centered (atInt a Spack ^ k) (Spack ^ 17 - 2)) Spack
  else if k ≤ 17 ∧ a.length ≤ 17 ∧ weight a ≤ 32768 then
    17 * centered (centered (atInt a Bpack ^ k) (Bpack ^ 17 - 2)) Bpack
  else directTrace a k

def newtonListFast (a : List Int) : List Int :=
  let t1 := fastTrace a 1
  let t2 := fastTrace a 2
  let t3 := fastTrace a 3
  let t4 := fastTrace a 4
  let t5 := fastTrace a 5
  let t6 := fastTrace a 6
  let t7 := fastTrace a 7
  let t8 := fastTrace a 8
  let t9 := fastTrace a 9
  let t10 := fastTrace a 10
  let t11 := fastTrace a 11
  let t12 := fastTrace a 12
  let t13 := fastTrace a 13
  let t14 := fastTrace a 14
  let t15 := fastTrace a 15
  let t16 := fastTrace a 16
  let t17 := fastTrace a 17
  let e1 := (t1) / 1
  let e2 := (t1*e1 - t2) / 2
  let e3 := (t1*e2 - t2*e1 + t3) / 3
  let e4 := (t1*e3 - t2*e2 + t3*e1 - t4) / 4
  let e5 := (t1*e4 - t2*e3 + t3*e2 - t4*e1 + t5) / 5
  let e6 := (t1*e5 - t2*e4 + t3*e3 - t4*e2 + t5*e1 - t6) / 6
  let e7 := (t1*e6 - t2*e5 + t3*e4 - t4*e3 + t5*e2 - t6*e1 + t7) / 7
  let e8 := (t1*e7 - t2*e6 + t3*e5 - t4*e4 + t5*e3 - t6*e2 + t7*e1 - t8) / 8
  let e9 := (t1*e8 - t2*e7 + t3*e6 - t4*e5 + t5*e4 - t6*e3 + t7*e2 - t8*e1 + t9) / 9
  let e10 := (t1*e9 - t2*e8 + t3*e7 - t4*e6 + t5*e5 - t6*e4 + t7*e3 - t8*e2 + t9*e1 - t10) / 10
  let e11 := (t1*e10 - t2*e9 + t3*e8 - t4*e7 + t5*e6 - t6*e5 + t7*e4 - t8*e3 + t9*e2 - t10*e1 + t11) / 11
  let e12 := (t1*e11 - t2*e10 + t3*e9 - t4*e8 + t5*e7 - t6*e6 + t7*e5 - t8*e4 + t9*e3 - t10*e2 + t11*e1 - t12) / 12
  let e13 := (t1*e12 - t2*e11 + t3*e10 - t4*e9 + t5*e8 - t6*e7 + t7*e6 - t8*e5 + t9*e4 - t10*e3 + t11*e2 - t12*e1 + t13) / 13
  let e14 := (t1*e13 - t2*e12 + t3*e11 - t4*e10 + t5*e9 - t6*e8 + t7*e7 - t8*e6 + t9*e5 - t10*e4 + t11*e3 - t12*e2 + t13*e1 - t14) / 14
  let e15 := (t1*e14 - t2*e13 + t3*e12 - t4*e11 + t5*e10 - t6*e9 + t7*e8 - t8*e7 + t9*e6 - t10*e5 + t11*e4 - t12*e3 + t13*e2 - t14*e1 + t15) / 15
  let e16 := (t1*e15 - t2*e14 + t3*e13 - t4*e12 + t5*e11 - t6*e10 + t7*e9 - t8*e8 + t9*e7 - t10*e6 + t11*e5 - t12*e4 + t13*e3 - t14*e2 + t15*e1 - t16) / 16
  let e17 := (t1*e16 - t2*e15 + t3*e14 - t4*e13 + t5*e12 - t6*e11 + t7*e10 - t8*e9 + t9*e8 - t10*e7 + t11*e6 - t12*e5 + t13*e4 - t14*e3 + t15*e2 - t16*e1 + t17) / 17
  [1,-e1,e2,-e3,e4,-e5,e6,-e7,e8,-e9,e10,-e11,e12,-e13,e14,-e15,e16,-e17]

def coeffFast (a : List Int) (i : Nat) : Int := (newtonListFast a)[i]?.getD 0

def newtonOkFast (a : List Int) (j : Nat) : Bool :=
  let k := j+1
  (k:Int) * coeffFast a k +
    ((List.range k).map fun i => coeffFast a i * fastTrace a (k-i)).sum == 0

def validNormFast (u : Nat × List Int) : Bool :=
  u.2.length == 17 && 0 < u.1 && (coeffFast u.2 17).natAbs == u.1 &&
  (List.range 17).all (newtonOkFast u.2)

def rowsFast (lo hi : Nat) : List (Nat × List Nat × List (Nat × List Int)) → Bool
  | [] => lo == hi
  | (p,ds,us)::rs =>
    p == lo && compositeRun (p+1) ds && us.length ≤ 17 && us.all validNormFast &&
    checkPowers p p us 20 && rowsFast (p+1+ds.length) hi rs

end Fermat517.NormCert

namespace Fermat517.NormCert

def rawCheck (u : Nat × List Int) : Bool :=
  let a := u.2
  (u.2.length == 17) && (0 < u.1) &&
  (show Bool from
    let t1 := fastTrace a 1
    let t2 := fastTrace a 2
    let t3 := fastTrace a 3
    let t4 := fastTrace a 4
    let t5 := fastTrace a 5
    let t6 := fastTrace a 6
    let t7 := fastTrace a 7
    let t8 := fastTrace a 8
    let t9 := fastTrace a 9
    let t10 := fastTrace a 10
    let t11 := fastTrace a 11
    let t12 := fastTrace a 12
    let t13 := fastTrace a 13
    let t14 := fastTrace a 14
    let t15 := fastTrace a 15
    let t16 := fastTrace a 16
    let t17 := fastTrace a 17
    let e1 := (t1) / 1
    let e2 := (t1*e1 - t2) / 2
    let e3 := (t1*e2 - t2*e1 + t3) / 3
    let e4 := (t1*e3 - t2*e2 + t3*e1 - t4) / 4
    let e5 := (t1*e4 - t2*e3 + t3*e2 - t4*e1 + t5) / 5
    let e6 := (t1*e5 - t2*e4 + t3*e3 - t4*e2 + t5*e1 - t6) / 6
    let e7 := (t1*e6 - t2*e5 + t3*e4 - t4*e3 + t5*e2 - t6*e1 + t7) / 7
    let e8 := (t1*e7 - t2*e6 + t3*e5 - t4*e4 + t5*e3 - t6*e2 + t7*e1 - t8) / 8
    let e9 := (t1*e8 - t2*e7 + t3*e6 - t4*e5 + t5*e4 - t6*e3 + t7*e2 - t8*e1 + t9) / 9
    let e10 := (t1*e9 - t2*e8 + t3*e7 - t4*e6 + t5*e5 - t6*e4 + t7*e3 - t8*e2 + t9*e1 - t10) / 10
    let e11 := (t1*e10 - t2*e9 + t3*e8 - t4*e7 + t5*e6 - t6*e5 + t7*e4 - t8*e3 + t9*e2 - t10*e1 + t11) / 11
    let e12 := (t1*e11 - t2*e10 + t3*e9 - t4*e8 + t5*e7 - t6*e6 + t7*e5 - t8*e4 + t9*e3 - t10*e2 + t11*e1 - t12) / 12
    let e13 := (t1*e12 - t2*e11 + t3*e10 - t4*e9 + t5*e8 - t6*e7 + t7*e6 - t8*e5 + t9*e4 - t10*e3 + t11*e2 - t12*e1 + t13) / 13
    let e14 := (t1*e13 - t2*e12 + t3*e11 - t4*e10 + t5*e9 - t6*e8 + t7*e7 - t8*e6 + t9*e5 - t10*e4 + t11*e3 - t12*e2 + t13*e1 - t14) / 14
    let e15 := (t1*e14 - t2*e13 + t3*e12 - t4*e11 + t5*e10 - t6*e9 + t7*e8 - t8*e7 + t9*e6 - t10*e5 + t11*e4 - t12*e3 + t13*e2 - t14*e1 + t15) / 15
    let e16 := (t1*e15 - t2*e14 + t3*e13 - t4*e12 + t5*e11 - t6*e10 + t7*e9 - t8*e8 + t9*e7 - t10*e6 + t11*e5 - t12*e4 + t13*e3 - t14*e2 + t15*e1 - t16) / 16
    let e17 := (t1*e16 - t2*e15 + t3*e14 - t4*e13 + t5*e12 - t6*e11 + t7*e10 - t8*e9 + t9*e8 - t10*e7 + t11*e6 - t12*e5 + t13*e4 - t14*e3 + t15*e2 - t16*e1 + t17) / 17
    ((-e17).natAbs == u.1) &&
    (1 * (-e1) + (1 * t1 + 0) == 0) &&
    (2 * e2 + (1 * t2 + ((-e1) * t1 + 0)) == 0) &&
    (3 * (-e3) + (1 * t3 + ((-e1) * t2 + (e2 * t1 + 0))) == 0) &&
    (4 * e4 + (1 * t4 + ((-e1) * t3 + (e2 * t2 + ((-e3) * t1 + 0)))) == 0) &&
    (5 * (-e5) + (1 * t5 + ((-e1) * t4 + (e2 * t3 + ((-e3) * t2 + (e4 * t1 + 0))))) == 0) &&
    (6 * e6 + (1 * t6 + ((-e1) * t5 + (e2 * t4 + ((-e3) * t3 + (e4 * t2 + ((-e5) * t1 + 0)))))) == 0) &&
    (7 * (-e7) + (1 * t7 + ((-e1) * t6 + (e2 * t5 + ((-e3) * t4 + (e4 * t3 + ((-e5) * t2 + (e6 * t1 + 0))))))) == 0) &&
    (8 * e8 + (1 * t8 + ((-e1) * t7 + (e2 * t6 + ((-e3) * t5 + (e4 * t4 + ((-e5) * t3 + (e6 * t2 + ((-e7) * t1 + 0)))))))) == 0) &&
    (9 * (-e9) + (1 * t9 + ((-e1) * t8 + (e2 * t7 + ((-e3) * t6 + (e4 * t5 + ((-e5) * t4 + (e6 * t3 + ((-e7) * t2 + (e8 * t1 + 0))))))))) == 0) &&
    (10 * e10 + (1 * t10 + ((-e1) * t9 + (e2 * t8 + ((-e3) * t7 + (e4 * t6 + ((-e5) * t5 + (e6 * t4 + ((-e7) * t3 + (e8 * t2 + ((-e9) * t1 + 0)))))))))) == 0) &&
    (11 * (-e11) + (1 * t11 + ((-e1) * t10 + (e2 * t9 + ((-e3) * t8 + (e4 * t7 + ((-e5) * t6 + (e6 * t5 + ((-e7) * t4 + (e8 * t3 + ((-e9) * t2 + (e10 * t1 + 0))))))))))) == 0) &&
    (12 * e12 + (1 * t12 + ((-e1) * t11 + (e2 * t10 + ((-e3) * t9 + (e4 * t8 + ((-e5) * t7 + (e6 * t6 + ((-e7) * t5 + (e8 * t4 + ((-e9) * t3 + (e10 * t2 + ((-e11) * t1 + 0)))))))))))) == 0) &&
    (13 * (-e13) + (1 * t13 + ((-e1) * t12 + (e2 * t11 + ((-e3) * t10 + (e4 * t9 + ((-e5) * t8 + (e6 * t7 + ((-e7) * t6 + (e8 * t5 + ((-e9) * t4 + (e10 * t3 + ((-e11) * t2 + (e12 * t1 + 0))))))))))))) == 0) &&
    (14 * e14 + (1 * t14 + ((-e1) * t13 + (e2 * t12 + ((-e3) * t11 + (e4 * t10 + ((-e5) * t9 + (e6 * t8 + ((-e7) * t7 + (e8 * t6 + ((-e9) * t5 + (e10 * t4 + ((-e11) * t3 + (e12 * t2 + ((-e13) * t1 + 0)))))))))))))) == 0) &&
    (15 * (-e15) + (1 * t15 + ((-e1) * t14 + (e2 * t13 + ((-e3) * t12 + (e4 * t11 + ((-e5) * t10 + (e6 * t9 + ((-e7) * t8 + (e8 * t7 + ((-e9) * t6 + (e10 * t5 + ((-e11) * t4 + (e12 * t3 + ((-e13) * t2 + (e14 * t1 + 0))))))))))))))) == 0) &&
    (16 * e16 + (1 * t16 + ((-e1) * t15 + (e2 * t14 + ((-e3) * t13 + (e4 * t12 + ((-e5) * t11 + (e6 * t10 + ((-e7) * t9 + (e8 * t8 + ((-e9) * t7 + (e10 * t6 + ((-e11) * t5 + (e12 * t4 + ((-e13) * t3 + (e14 * t2 + ((-e15) * t1 + 0)))))))))))))))) == 0) &&
    (17 * (-e17) + (1 * t17 + ((-e1) * t16 + (e2 * t15 + ((-e3) * t14 + (e4 * t13 + ((-e5) * t12 + (e6 * t11 + ((-e7) * t10 + (e8 * t9 + ((-e9) * t8 + (e10 * t7 + ((-e11) * t6 + (e12 * t5 + ((-e13) * t4 + (e14 * t3 + ((-e15) * t2 + (e16 * t1 + 0))))))))))))))))) == 0))

def rowsRaw (lo hi : Nat) : List (Nat × List Nat × List (Nat × List Int)) → Bool
  | [] => lo == hi
  | (p,ds,us)::rs =>
    p == lo && compositeRun (p+1) ds && us.length ≤ 17 && us.all rawCheck &&
    checkPowers p p us 20 && rowsRaw (p+1+ds.length) hi rs

end Fermat517.NormCert
