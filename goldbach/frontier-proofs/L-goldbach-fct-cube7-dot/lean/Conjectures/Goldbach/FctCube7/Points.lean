import Conjectures.Goldbach.FctCube7.Ratios

/-!
Covariant calculation for Poonen, Schaefer and Stoll, Twists of X(7)
and primitive solutions to x² + y³ = z⁷, §§7–8, Tables 2 and 3.
Curve index i is zero-based. The Hessian and gradient forms are given
by their expanded coefficients in descending lexicographic order.
Psi6 is minus the Hessian determinant divided by 54. Psi14 is the
bordered determinant with the gradient of Psi6 divided by 9.
At a cusp the rational expression evaluates to zero in this field.
No assertion of rational point completeness is made here.
-/
namespace FctCubeSeven

def Quartic (i : Fin 10) (x y z : ℚ) : ℚ :=
  match i.val with
  | 0 => 6*x^3*y + x*z^3 + y^3*z
  | 1 => 3*x^3*y + 2*x*z^3 + y^3*z
  | 2 => 3*x^3*y + x*z^3 + 2*y^3*z
  | 3 => 7*x^3*z + 3*x^2*y^2 - 3*x*y*z^2 + y^3*z - z^4
  | 4 => -2*x^3*y - 2*x^3*z + 6*x^2*y*z + 3*x*y^3 - 9*x*y^2*z + 3*x*y*z^2 - x*z^3 + 3*y^3*z - y*z^3
  | 5 => x^4 + 2*x^3*y + 3*x^2*y^2 + 2*x*y^3 + 18*x*y*z^2 + 9*y^2*z^2 - 9*z^4
  | 6 => -3*x^4 - 6*x^3*z + 6*x^2*y^2 - 6*x^2*y*z + 15*x^2*z^2 - 4*x*y^3 - 6*x*y*z^2 - 4*x*z^3 + 6*y^2*z^2 - 6*y*z^3
  | 7 => 2*x^4 - x^3*y - 12*x^2*y^2 + 3*x^2*z^2 - 5*x*y^3 - 6*x*y^2*z + 2*x*z^3 - 2*y^4 + 6*y^3*z + 3*y^2*z^2 + 2*y*z^3
  | 8 => 2*x^4 + 4*x^3*y - 4*x^3*z - 3*x^2*y^2 - 6*x^2*y*z + 6*x^2*z^2 - x*y^3 - 6*x*y*z^2 - 2*y^4 + 2*y^3*z - 3*y^2*z^2 + 6*y*z^3
  | _ => x^3*y - x^3*z + 3*x^2*z^2 + 3*x*y^2*z + 3*x*y*z^2 + 3*x*z^3 - y^4 + y^3*z + 3*y^2*z^2 - 12*y*z^3 + 3*z^4

def qForm (x y z a0 a1 a2 a3 a4 a5 : ℚ) : ℚ :=
    a0*x^2 + a1*x*y + a2*x*z + a3*y^2 +
    a4*y*z + a5*z^2

theorem qForm_scale (r x y z a0 a1 a2 a3 a4 a5 : ℚ) :
    qForm (r*x) (r*y) (r*z) a0 a1 a2 a3 a4 a5 =
    r^2 * qForm x y z a0 a1 a2 a3 a4 a5 := by
  unfold qForm
  ring

def vForm (x y z a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 : ℚ) : ℚ :=
    a0*x^5 + a1*x^4*y + a2*x^4*z + a3*x^3*y^2 +
    a4*x^3*y*z + a5*x^3*z^2 + a6*x^2*y^3 + a7*x^2*y^2*z +
    a8*x^2*y*z^2 + a9*x^2*z^3 + a10*x*y^4 + a11*x*y^3*z +
    a12*x*y^2*z^2 + a13*x*y*z^3 + a14*x*z^4 + a15*y^5 +
    a16*y^4*z + a17*y^3*z^2 + a18*y^2*z^3 + a19*y*z^4 +
    a20*z^5

theorem vForm_scale (r x y z a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 : ℚ) :
    vForm (r*x) (r*y) (r*z) a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 =
    r^5 * vForm x y z a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 := by
  unfold vForm
  ring

structure Jet where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ
  e : ℚ
  f : ℚ
  u : ℚ
  v : ℚ
  w : ℚ

def Jet.scale (m : Jet) (r : ℚ) : Jet :=
  ⟨r^2*m.a, r^2*m.b, r^2*m.c, r^2*m.d, r^2*m.e, r^2*m.f,
    r^5*m.u, r^5*m.v, r^5*m.w⟩

def Jet.psi6 (m : Jet) : ℚ :=
  (m.a*m.f^2 + m.b*m.e^2 + m.c*m.d^2 - m.a*m.b*m.c - 2*m.d*m.e*m.f) / 54

def Jet.psi14 (m : Jet) : ℚ :=
  (m.u^2*(m.f^2-m.b*m.c) + m.v^2*(m.e^2-m.a*m.c) + m.w^2*(m.d^2-m.a*m.b) +
   2*(m.u*m.v*(m.c*m.d-m.e*m.f) + m.u*m.w*(m.b*m.e-m.d*m.f) +
      m.v*m.w*(m.a*m.f-m.d*m.e))) / 9

theorem Jet.scale_psi6 (m : Jet) (r : ℚ) : (m.scale r).psi6 = r^6*m.psi6 := by
  simp only [Jet.psi6, Jet.scale]
  ring

theorem Jet.scale_psi14 (m : Jet) (r : ℚ) : (m.scale r).psi14 = r^14*m.psi14 := by
  simp only [Jet.psi14, Jet.scale]
  ring

def twistJet (i : Fin 10) (x y z : ℚ) : Jet :=
  match i.val with
  | 0 =>
    ⟨qForm x y z 0 36 0 0 0 0,
     qForm x y z 0 0 0 0 6 0,
     qForm x y z 0 0 6 0 0 0,
     qForm x y z 18 0 0 0 0 0,
     qForm x y z 0 0 0 0 0 3,
     qForm x y z 0 0 0 3 0 0,
     vForm x y z 0 0 180 0 0 0 0 0 0 0 0 0 (-60) 0 0 6 0 0 0 0 0,
     vForm x y z 0 0 0 0 0 0 0 0 (-60) 0 30 0 0 0 0 0 0 0 0 0 1,
     vForm x y z 36 0 0 0 0 0 0 (-60) 0 0 0 0 0 0 0 0 0 0 0 5 0⟩
  | 1 =>
    ⟨qForm x y z 0 18 0 0 0 0,
     qForm x y z 0 0 0 0 6 0,
     qForm x y z 0 0 12 0 0 0,
     qForm x y z 9 0 0 0 0 0,
     qForm x y z 0 0 0 0 0 6,
     qForm x y z 0 0 0 3 0 0,
     vForm x y z 0 0 90 0 0 0 0 0 0 0 0 0 (-60) 0 0 3 0 0 0 0 0,
     vForm x y z 0 0 0 0 0 0 0 0 (-60) 0 15 0 0 0 0 0 0 0 0 0 4,
     vForm x y z 18 0 0 0 0 0 0 (-60) 0 0 0 0 0 0 0 0 0 0 0 20 0⟩
  | 2 =>
    ⟨qForm x y z 0 18 0 0 0 0,
     qForm x y z 0 0 0 0 12 0,
     qForm x y z 0 0 6 0 0 0,
     qForm x y z 9 0 0 0 0 0,
     qForm x y z 0 0 0 0 0 3,
     qForm x y z 0 0 0 6 0 0,
     vForm x y z 0 0 45 0 0 0 0 0 0 0 0 0 (-60) 0 0 12 0 0 0 0 0,
     vForm x y z 0 0 0 0 0 0 0 0 (-60) 0 60 0 0 0 0 0 0 0 0 0 2,
     vForm x y z 9 0 0 0 0 0 0 (-60) 0 0 0 0 0 0 0 0 0 0 0 10 0⟩
  | 3 =>
    ⟨qForm x y z 0 0 42 6 0 0,
     qForm x y z 6 0 0 0 6 0,
     qForm x y z 0 (-6) 0 0 0 (-12),
     qForm x y z 0 12 0 0 0 (-3),
     qForm x y z 21 0 0 0 (-6) 0,
     qForm x y z 0 0 (-6) 3 0 0,
     vForm x y z 294 0 0 0 420 0 (-120) 0 0 210 0 0 (-90) 0 0 0 15 0 0 75 0,
     vForm x y z 0 0 105 (-120) 0 0 0 0 (-90) 0 0 60 0 0 75 6 0 0 30 0 0,
     vForm x y z 0 105 0 0 0 210 0 (-90) 0 0 15 0 0 300 0 0 0 30 0 0 (-12)⟩
  | 4 =>
    ⟨qForm x y z 0 (-12) (-12) 0 12 0,
     qForm x y z 0 18 (-18) 0 18 0,
     qForm x y z 0 6 (-6) 0 (-6) 0,
     qForm x y z (-6) 0 12 9 (-18) 3,
     qForm x y z (-6) 12 0 (-9) 6 (-3),
     qForm x y z 6 (-18) 6 9 0 (-3),
     vForm x y z (-48) 240 (-80) (-240) 0 80 0 0 0 0 180 0 (-120) 0 20 (-72) 0 0 0 0 (-8),
     vForm x y z 48 (-120) 0 0 0 0 360 0 (-120) 0 (-360) 0 0 0 0 162 (-180) 180 0 (-30) 12,
     vForm x y z (-16) 0 40 0 0 0 0 (-120) 0 40 0 0 0 0 (-40) (-36) 90 0 (-60) 60 (-6)⟩
  | 5 =>
    ⟨qForm x y z 12 12 0 6 0 0,
     qForm x y z 6 12 0 0 0 18,
     qForm x y z 0 36 0 18 0 (-108),
     qForm x y z 6 12 0 6 0 18,
     qForm x y z 0 0 0 0 36 0,
     qForm x y z 0 0 36 0 36 0,
     vForm x y z 0 (-120) 0 (-240) 0 1440 0 0 2160 0 120 0 720 0 0 48 0 0 0 (-1080) 0,
     vForm x y z (-24) (-120) 0 0 0 720 240 0 720 0 240 0 0 0 (-1080) 72 0 (-720) 0 (-1080) 0,
     vForm x y z 0 0 720 0 1440 0 0 720 0 0 0 0 0 (-4320) 0 0 (-360) 0 (-2160) 0 (-3888)⟩
  | 6 =>
    ⟨qForm x y z (-36) 0 (-36) 12 (-12) 30,
     qForm x y z 12 (-24) 0 0 0 12,
     qForm x y z 30 (-12) (-24) 12 (-36) 0,
     qForm x y z 0 24 (-12) (-12) 0 (-6),
     qForm x y z (-18) (-12) 60 0 (-12) (-12),
     qForm x y z (-6) 0 (-12) 0 24 (-18),
     vForm x y z 1728 (-3600) (-2520) 1440 1440 2160 (-1440) 4320 (-2160) (-3600) 480 (-960) (-1440) 4800 (-600) (-96) 0 960 (-960) (-360) (-264),
     vForm x y z (-720) 720 360 (-1440) 2880 (-720) 960 (-1440) (-1440) 2400 (-480) 0 2880 (-1920) (-360) 192 (-480) 0 (-960) 960 (-288),
     vForm x y z (-504) 360 1080 1440 (-1440) (-3600) (-480) (-1440) 7200 (-1200) 0 1920 (-2880) (-1440) (-1320) (-96) 0 (-960) 1920 (-1440) 1560⟩
  | 7 =>
    ⟨qForm x y z 24 (-6) 0 (-24) 0 6,
     qForm x y z (-24) (-30) (-12) (-24) 36 6,
     qForm x y z 6 0 12 6 12 0,
     qForm x y z (-3) (-48) 0 (-15) (-12) 0,
     qForm x y z 0 0 12 (-6) 0 6,
     qForm x y z 0 (-12) 0 18 12 6,
     vForm x y z 390 480 810 1500 840 0 (-120) 1620 (-720) (-240) 870 2520 720 480 0 48 330 720 240 120 0,
     vForm x y z 96 750 210 (-120) 1080 (-240) 1740 3780 720 240 240 1320 2160 480 120 (-1554) (-990) 960 240 0 48,
     vForm x y z 162 210 0 540 (-480) (-240) 1260 720 720 0 330 1440 720 480 0 (-198) 480 240 0 240 48⟩
  | 8 =>
    ⟨qForm x y z 24 24 (-24) (-6) (-12) 12,
     qForm x y z (-6) (-6) 0 (-24) 12 (-6),
     qForm x y z 12 (-12) 0 (-6) 36 0,
     qForm x y z 12 (-12) (-12) (-3) 0 (-6),
     qForm x y z (-12) (-12) 24 0 (-12) 0,
     qForm x y z (-6) 0 (-12) 6 (-12) 18,
     vForm x y z 192 (-480) 240 240 1440 480 (-600) 720 (-720) (-1440) (-660) 1680 (-720) 0 720 (-30) 360 (-240) 0 360 (-144),
     vForm x y z (-96) 120 360 (-600) 480 (-240) (-1320) 2520 (-720) 0 (-150) 1440 (-720) 0 360 66 (-330) (-960) 720 0 (-144),
     vForm x y z 48 360 240 240 (-480) (-1440) 840 (-720) 0 1440 360 (-480) 0 1440 (-720) (-66) (-480) 720 0 (-720) 432⟩
  | _ =>
    ⟨qForm x y z 0 6 (-6) 0 0 6,
     qForm x y z 0 0 6 (-12) 6 6,
     qForm x y z 6 6 18 6 (-72) 36,
     qForm x y z 3 0 0 0 6 3,
     qForm x y z (-3) 0 12 3 6 9,
     qForm x y z 0 6 6 3 12 (-36),
     vForm x y z 6 15 30 0 (-60) (-60) 30 0 (-90) 180 30 60 (-180) (-180) 270 9 (-120) 150 (-180) 315 (-126),
     vForm x y z 3 0 (-15) 30 0 (-30) 60 90 (-180) (-90) 45 (-480) 450 (-360) 315 (-12) (-45) (-60) (-450) 180 45,
     vForm x y z 6 (-15) (-30) 0 (-60) 180 30 (-180) (-270) 540 (-120) 300 (-540) 1260 (-630) (-9) (-30) (-450) 360 225 1026⟩

def psi0 (i : Fin 10) : ℚ :=
  match i.val with
  | 0 => 6
  | 1 => 6
  | 2 => 6
  | 3 => -27
  | 4 => -24
  | 5 => 144
  | 6 => -432
  | 7 => -216
  | 8 => -216
  | _ => -54

def TwistJ (i : Fin 10) (x y z : ℚ) : ℚ :=
  let m := twistJet i x y z
  m.psi14^3 / (psi0 i * m.psi6^7)

theorem twistJet_scale (i : Fin 10) (r x y z : ℚ) :
    twistJet i (r*x) (r*y) (r*z) = (twistJet i x y z).scale r := by
  unfold twistJet
  split <;> simp only [qForm_scale, vForm_scale, Jet.scale]

theorem TwistJ_scale (i : Fin 10) {r : ℚ} (hr : r ≠ 0) (x y z : ℚ) :
    TwistJ i (r*x) (r*y) (r*z) = TwistJ i x y z := by
  simp only [TwistJ, twistJet_scale, Jet.scale_psi6, Jet.scale_psi14]
  generalize (twistJet i x y z).psi14 = a
  generalize (twistJet i x y z).psi6 = b
  rw [show (r^14*a)^3 = r^42*a^3 by ring,
      show psi0 i * (r^6*b)^7 = r^42*(psi0 i * b^7) by ring,
      mul_div_mul_left _ _ (pow_ne_zero 42 hr)]

def PointTable : List (Fin 10 × ℚ × ℚ × ℚ × (ℤ × ℕ)) :=
  [(0, 1, 0, 0, (0, 1)),
   (0, 0, 1, 0, (0, 1)),
   (0, 0, 0, 1, (0, 1)),
   (0, 1, -1, 2, (-23769846831649063249, 5636430719914752)),
   (1, 1, 0, 0, (0, 1)),
   (1, 0, 1, 0, (0, 1)),
   (1, 0, 0, 1, (0, 1)),
   (1, 1, 1, -1, (-2401, 10368)),
   (1, 1, -2, -1, (-39934705050538129, 4878362724257325312)),
   (2, 1, 0, 0, (0, 1)),
   (2, 0, 1, 0, (0, 1)),
   (2, 0, 0, 1, (0, 1)),
   (2, 1, 1, -1, (-30526075007211889, 178846717571712)),
   (3, 1, 0, 0, (0, 1)),
   (3, 0, 1, 0, (0, 1)),
   (3, 0, 1, 1, (-64000, 9)),
   (4, 1, 0, 0, (2197, 81)),
   (4, 0, 1, 0, (12167, 17496)),
   (4, 0, 0, 1, (912673, 648)),
   (4, 1, 1, 1, (343, 243)),
   (5, 0, 1, 0, (1, 1)),
   (5, 1, -1, 0, (1, 1)),
   (5, 0, 1, 1, (794537372728, 235260548044817)),
   (5, 0, 1, -1, (794537372728, 235260548044817)),
   (6, 0, 1, 0, (-1, 8)),
   (6, 0, 0, 1, (2827145944, 4902227890625)),
   (6, 0, 1, 1, (-443688652450511, 410338673)),
   (7, 0, 0, 1, (-8, 1)),
   (7, 2, -1, 0, (47115753283486929654647, 61177882701934324623816)),
   (8, 0, 0, 1, (8, 9)),
   (8, 1, 1, 0, (2136119224668486943257, 126521958545506730696)),
   (9, 1, 0, 0, (-4913, 128)),
   (9, 1, 1, 0, (-389017, 294912))]

set_option maxHeartbeats 6000000 in
theorem point_certificate :
    ∀ t ∈ PointTable, Quartic t.1 t.2.1 t.2.2.1 t.2.2.2.1 = 0 ∧
    t.2.2.2.2 ∈ Ratios ∧
    TwistJ t.1 t.2.1 t.2.2.1 t.2.2.2.1 = (1728 : ℚ) * t.2.2.2.2.1 / t.2.2.2.2.2 := by
  decide +kernel

def KnownPoint (i : Fin 10) (x y z : ℚ) : Prop :=
  ∃ a b c : ℚ, ∃ t : ℤ × ℕ, (i, a, b, c, t) ∈ PointTable ∧
    ∃ r : ℚ, r ≠ 0 ∧ x = r*a ∧ y = r*b ∧ z = r*c

theorem listed_of_known {i : Fin 10} {x y z : ℚ} (h : KnownPoint i x y z) :
    IsListed (TwistJ i x y z) := by
  obtain ⟨a,b,c,t,ht,r,hr,rfl,rfl,rfl⟩ := h
  obtain ⟨_,hm,hj⟩ := point_certificate (i,a,b,c,t) ht
  exact ⟨t,hm,(TwistJ_scale i hr a b c).trans hj⟩

end FctCubeSeven
