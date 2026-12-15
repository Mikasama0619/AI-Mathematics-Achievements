import Mathlib.Tactic
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.GroupWithZero.Associated
import Mathlib.Algebra.Ring.GeomSum

/- Adapted from Goldbach Anon16Fermat5p13 BGolden at f3ac09af5d4b. -/
/- Adapted for exponent 17 from Anon16Fermat5p11, Parts 019 and 038. -/
namespace F517Golden

abbrev R := QuadraticAlgebra ℤ 1 1

theorem norm_zero {x : R} (h : x.norm = 0) : x = 0 := by
  rw [QuadraticAlgebra.norm_def] at h
  by_cases hi : x.im = 0
  · rw [hi] at h
    have hr : x.re = 0 := by nlinarith
    exact QuadraticAlgebra.ext hr hi
  have hir : (x.im : ℚ) ≠ 0 := by exact_mod_cast hi
  have hr : (x.re : ℚ)*x.re + 1*x.re*x.im - 1*x.im*x.im = 0 := by exact_mod_cast h
  exfalso
  apply (show ¬ IsSquare (5:ℚ) by norm_num)
  refine ⟨(2*(x.re:ℚ)+x.im)/x.im, ?_⟩
  field_simp
  linear_combination -4 * hr

instance domain : IsDomain R := by
  have : NoZeroDivisors R := by
    constructor
    intro a b h
    have hab : a.norm*b.norm = 0 := by rw [← map_mul, h, QuadraticAlgebra.norm_zero]
    exact (mul_eq_zero.mp hab).imp norm_zero norm_zero
  exact NoZeroDivisors.to_isDomain R

private theorem rounded (a n : ℤ) (hn : n ≠ 0) :
    ∃ q : ℤ, -(n.natAbs : ℤ) ≤ 2*(a-n*q) ∧ 2*(a-n*q) ≤ n.natAbs := by
  have hp := Int.natAbs_pos.mpr hn
  have hl := Int.le_bmod (x:=a) hp
  have hu := Int.bmod_le (x:=a) hp
  have hr := Int.bmod_add_bdiv a n.natAbs
  have hh : -(n.natAbs : ℤ) ≤ 2*(a-(n.natAbs:ℤ)*a.bdiv n.natAbs) ∧
      2*(a-(n.natAbs:ℤ)*a.bdiv n.natAbs) ≤ n.natAbs := by omega
  rcases (Int.natAbs_eq_iff.mp (rfl : n.natAbs = n.natAbs)) with e|e
  · refine ⟨a.bdiv n.natAbs, ?_⟩
    rwa [← show n*(a.bdiv n.natAbs) = n.natAbs*(a.bdiv n.natAbs) by nth_rw 1 [e]] at hh
  · refine ⟨-a.bdiv n.natAbs, ?_⟩
    rw [show n*(-a.bdiv n.natAbs) = n.natAbs*(a.bdiv n.natAbs) by
      rw [mul_neg, ← neg_mul, neg_eq_iff_eq_neg.mpr e]]
    exact hh

private theorem bound {x y m : ℤ} (hm : 0 < m)
    (hx : -m ≤ 2*x ∧ 2*x ≤ m) (hy : -m ≤ 2*y ∧ 2*y ≤ m) :
    |x*x+1*x*y-1*y*y| < m*m := by
  have h1 : 4*x^2 ≤ m^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hx.1)]
  have h2 : 4*y^2 ≤ m^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hy.2) (sub_nonneg.mpr hy.1)]
  have h3 := mul_pos hm hm
  rw [abs_lt]
  constructor
  · nlinarith only [h2,h3,sq_nonneg (x+y),sq_nonneg x]
  · nlinarith only [h1,h3,sq_nonneg (x-y),sq_nonneg y]

theorem euclidean (x d : R) (hd : d ≠ 0) :
    ∃ q : R, (x-d*q).norm.natAbs < d.norm.natAbs := by
  have hn : d.norm ≠ 0 := fun h => hd (norm_zero h)
  have hp : 0 < (d.norm.natAbs : ℤ) := by exact_mod_cast Int.natAbs_pos.mpr hn
  obtain ⟨a,ha⟩ := rounded (x*star d).re d.norm hn
  obtain ⟨b,hb⟩ := rounded (x*star d).im d.norm hn
  let q : R := ⟨a,b⟩
  have eq : (x-d*q)*star d = x*star d - algebraMap ℤ R d.norm*q := by
    rw [QuadraticAlgebra.algebraMap_norm_eq_mul_star]
    ring
  have h : |((x-d*q)*star d).norm| < (d.norm.natAbs:ℤ) * d.norm.natAbs := by
    rw [eq, QuadraticAlgebra.norm_def]
    apply bound hp
    · simpa [q] using ha
    · simpa [q] using hb
  rw [map_mul, QuadraticAlgebra.norm_star, Int.abs_eq_natAbs, Int.natAbs_mul] at h
  refine ⟨q, Nat.lt_of_mul_lt_mul_right (a:=d.norm.natAbs) ?_⟩
  exact_mod_cast h

theorem bezout (x y : R) :
    ∃ d : R, d ∣ x ∧ d ∣ y ∧ ∃ m n : R, d = m*x+n*y := by
  classical
  by_cases hxy : x = 0 ∧ y = 0
  · exact ⟨0, by rw [hxy.1], by rw [hxy.2], 0, 0, by simp⟩
  let P : ℕ → Prop := fun k => ∃ d : R, d ≠ 0 ∧ d.norm.natAbs = k ∧
    ∃ m n : R, d = m*x+n*y
  have hp : ∃ k, P k := by
    by_cases hx : x = 0
    · exact ⟨_,y,fun h => hxy ⟨hx,h⟩,rfl,0,1,by simp⟩
    · exact ⟨_,x,hx,rfl,1,0,by simp⟩
  obtain ⟨d,hd,hdn,m,n,he⟩ := Nat.find_spec hp
  have all (a b : R) : d ∣ a*x+b*y := by
    obtain ⟨q,hq⟩ := euclidean (a*x+b*y) d hd
    have hz : a*x+b*y-d*q = 0 := by
      by_contra hn
      apply not_le_of_gt hq
      rw [hdn]
      apply Nat.find_min' hp
      exact ⟨_,hn,rfl,a-m*q,b-n*q,by rw [he]; ring⟩
    exact ⟨q,sub_eq_zero.mp hz⟩
  exact ⟨d, by simpa using all 1 0, by simpa using all 0 1, m,n,he⟩

end F517Golden

namespace F517Golden
open QuadraticAlgebra

private abbrev G := QuadraticAlgebra ℤ 1 1
private abbrev p : G := QuadraticAlgebra.omega

private def Good (x : G) : Prop := ∃ (a : Fin 17) (z : G), x * p^a.val = z^17

private theorem pinv : p * (p-1) = 1 := by
  ext <;> simp [p]

private theorem down {x : G} (h : Good (x*p)) : Good x := by
  obtain ⟨a,z,he⟩ := h
  by_cases hlt : a.val < 16
  · refine ⟨⟨a.val+1,by omega⟩,z,?_⟩
    change x*p^(a.val+1) = z^17
    rw [pow_succ', ← mul_assoc, he]
  · have ha : a.val = 16 := by omega
    rw [ha,mul_assoc,←pow_succ'] at he
    refine ⟨0,z*(p-1),?_⟩
    change x*p^0 = (z*(p-1))^17
    rw [mul_pow, ← he, mul_assoc, ← mul_pow, pinv, one_pow, pow_zero]

private theorem up {x : G} (h : Good (x*(p-1))) : Good x := by
  obtain ⟨a,z,he⟩ := h
  by_cases ha : a.val = 0
  · rw [ha,pow_zero,mul_one] at he
    refine ⟨16,z*p,?_⟩
    change x*p^16 = (z*p)^17
    rw [mul_pow, ← he, pow_succ' p 16, ← mul_assoc, mul_assoc x (p-1) p,
        mul_comm (p-1) p, pinv, mul_one]
  · refine ⟨⟨a.val-1,by omega⟩,z,?_⟩
    change x*p^(a.val-1) = z^17
    rw [← he, show p^a.val = p*p^(a.val-1) by rw [←pow_succ', Nat.sub_add_cancel (by omega)]]
    rw [←mul_assoc, mul_assoc x (p-1) p, mul_comm (p-1) p, pinv, mul_one]

private theorem smaller {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : a*a+a*b-b*b=1 ∨ a*a+a*b-b*b= -1) :
    (a+b).natAbs < a.natAbs ∨ (b-a).natAbs < b.natAbs := by
  by_contra! hn
  have hlo : -1 ≤ a*a+a*b-b*b := by omega
  have hhi : a*a+a*b-b*b ≤ 1 := by omega
  rcases lt_or_gt_of_ne ha with ha|ha <;> rcases lt_or_gt_of_ne hb with hb|hb
  · have h : a ≤ 2*b := by omega
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (show a-b ≤ 0 by omega) (show a+b ≤ 0 by omega),
      mul_nonneg_of_nonpos_of_nonpos (show a+2 ≤ 0 by omega) (show b ≤ 0 by omega)]
  · have h : 2*(-a) ≤ b := by omega
    nlinarith [mul_nonneg (show 0 ≤ b+a by omega) (show 0 ≤ b-a by omega),
      mul_nonpos_of_nonpos_of_nonneg (show a ≤ 0 by omega) (show 0 ≤ b-2 by omega)]
  · have h : b ≤ -2*a := by omega
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (show b+a ≤ 0 by omega) (show b-a ≤ 0 by omega),
      mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ a by omega) (show b+2 ≤ 0 by omega)]
  · have h : 2*b ≤ a := by omega
    nlinarith [mul_nonneg (show 0 ≤ a-b by omega) (show 0 ≤ a+b by omega),
      mul_nonneg (show 0 ≤ a-2 by omega) (show 0 ≤ b by omega)]

private theorem good_unit (x : G) (hx : IsUnit x) : Good x := by
  have hp : IsUnit p := isUnit_iff_exists_inv.mpr ⟨_,pinv⟩
  have hi : IsUnit (p-1) := isUnit_iff_exists_inv.mpr ⟨p, mul_comm p _ ▸ pinv⟩
  induction x using WellFounded.induction
    (measure (fun y : G => y.re.natAbs + y.im.natAbs)).wf with
  | h x ih =>
    obtain ⟨a,b⟩ := x
    have h : a*a+a*b-b*b=1 ∨ a*a+a*b-b*b= -1 := by
      simpa only [norm_def, one_mul] using
        Int.isUnit_iff.mp (isUnit_iff_norm_isUnit.mp hx)
    by_cases hb : b = 0
    · subst b
      simp only [mul_zero, add_zero, sub_zero] at h
      have ha : IsUnit a := isUnit_of_mul_isUnit_left (Int.isUnit_iff.mpr h)
      rcases Int.isUnit_iff.mp ha with e|e
      · subst a
        exact ⟨0, 1, by change (1:G)*p^0 = (1:G)^17; simp⟩
      · subst a
        exact ⟨0, -1, by change (-1:G)*p^0 = (-1:G)^17; ring⟩
    by_cases ha : a = 0
    · subst a
      simp only [zero_mul, zero_add, zero_sub] at h
      have hu : IsUnit b := isUnit_of_mul_isUnit_left
        (Int.isUnit_iff.mpr (show b*b=1 ∨ b*b= -1 by omega))
      rcases Int.isUnit_iff.mp hu with e|e
      · subst b
        exact ⟨16, p, by change p*p^16 = p^17; ring⟩
      · subst b
        exact ⟨16, -p, by change (-p)*p^16 = (-p)^17; ring⟩
    rcases smaller ha hb h with hs|hs
    · apply down
      apply ih _ _ (hx.mul hp)
      change ((⟨a,b⟩:G)*p).re.natAbs + ((⟨a,b⟩:G)*p).im.natAbs < a.natAbs+b.natAbs
      simp [p]
      omega
    · apply up
      apply ih _ _ (hx.mul hi)
      change ((⟨a,b⟩:G)*(p-1)).re.natAbs +
        ((⟨a,b⟩:G)*(p-1)).im.natAbs < a.natAbs+b.natAbs
      simp [p]
      omega

theorem seventeenth_unit (x : QuadraticAlgebra ℤ 1 1) (hx : IsUnit x) :
    ∃ (a : Fin 17) (z : QuadraticAlgebra ℤ 1 1), x * QuadraticAlgebra.omega^a.val = z^17 :=
  good_unit x hx

theorem extract_bezout {R : Type*} [CommRing R] [IsDomain R] {x y b : R}
    (hc : IsCoprime x y) (he : x*y=b^17)
    (hb : ∃ d : R, d ∣ x ∧ d ∣ b ∧ ∃ m n : R, d = m*x+n*b) :
    ∃ d : R, ∃ u : R, IsUnit u ∧ d^17*u = x := by
  obtain ⟨d,hx,hb,m,n,hd⟩ := hb
  have h1 : d^17 ∣ x := by
    have hp : IsCoprime (d^17) y :=
      (hc.of_isCoprime_of_dvd_left hx).pow_left
    apply hp.dvd_of_dvd_mul_right
    rw [he]
    exact pow_dvd_pow_of_dvd hb 17
  have h2 : x ∣ d^17 := by
    have hm : x ∣ d - n*b := by rw [hd,add_sub_cancel_right]; exact dvd_mul_left _ _
    have hn : x ∣ (n*b)^17 := by rw [mul_pow, ← he]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    exact (dvd_sub_left hn).mp (hm.trans (sub_dvd_pow_sub_pow d (n*b) 17))
  obtain ⟨u,hu⟩ := associated_of_dvd_dvd h1 h2
  exact ⟨d,u,u.isUnit,hu⟩

theorem twist
    (x : QuadraticAlgebra ℤ 1 1) (hc : IsCoprime x (star x))
    (b : ℤ) (hb : x.norm = b^17) :
    ∃ (a : Fin 17) (β : QuadraticAlgebra ℤ 1 1), x * QuadraticAlgebra.omega^a.val = β^17 := by
  have he : x * star x = (algebraMap ℤ (QuadraticAlgebra ℤ 1 1) b)^17 := by
    rw [← algebraMap_norm_eq_mul_star, hb, map_pow]
  obtain ⟨d,u,hu,hdu⟩ := extract_bezout hc he (bezout _ _)
  obtain ⟨a,z,hz⟩ := seventeenth_unit u hu
  exact ⟨a,d*z,by rw [←hdu,mul_assoc,hz,mul_pow]⟩

end F517Golden
