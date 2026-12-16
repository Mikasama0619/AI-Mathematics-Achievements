import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Find
import Conjectures.Goldbach.FctCube7.Points

/- Primitive representatives of the projective quartics in
   Poonen, Schaefer and Stoll, Tables 2 and 3. Minimality after
   clearing denominators gives a single valid representative for
   all the local conditions, not a separate choice at each place. -/
namespace FctCubeSeven

def PrimitiveRep (x y z : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → (x : ZMod p) ≠ 0 ∨ (y : ZMod p) ≠ 0 ∨ (z : ZMod p) ≠ 0

private theorem clear_rat (x y z : ℚ) :
    ∃ a b c : ℤ, ∃ d : ℚ, d ≠ 0 ∧ x = d*a ∧ y = d*b ∧ z = d*c := by
  let D := (x.den:ℚ)*y.den*z.den
  have hd : D ≠ 0 := by
    dsimp only [D]
    exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr x.den_ne_zero)
      (Nat.cast_ne_zero.mpr y.den_ne_zero)) (Nat.cast_ne_zero.mpr z.den_ne_zero)
  refine ⟨x.num*y.den*z.den,y.num*x.den*z.den,z.num*x.den*y.den,D⁻¹,inv_ne_zero hd,?_⟩
  rw [eq_inv_mul_iff_mul_eq₀ hd,eq_inv_mul_iff_mul_eq₀ hd,eq_inv_mul_iff_mul_eq₀ hd]
  dsimp only [D]
  push_cast
  rw [← Rat.mul_den_eq_num, ← Rat.mul_den_eq_num, ← Rat.mul_den_eq_num]
  constructor
  · ring
  constructor <;> ring

theorem primitive_rep {x y z : ℚ} (hn : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    ∃ a b c : ℤ, ∃ d : ℚ, d ≠ 0 ∧ x = d*a ∧ y = d*b ∧ z = d*c ∧ PrimitiveRep a b c := by
  classical
  let P (n : ℕ) := ∃ a b c : ℤ, ∃ d : ℚ, d ≠ 0 ∧ x = d*a ∧ y = d*b ∧
    z = d*c ∧ n = a.natAbs+b.natAbs+c.natAbs
  have ex : ∃ n, P n := by
    obtain ⟨a,b,c,d,hd,hx,hy,hz⟩ := clear_rat x y z
    exact ⟨_,a,b,c,d,hd,hx,hy,hz,rfl⟩
  obtain ⟨a,b,c,d,hd,hx,hy,hz,hm⟩ := Nat.find_spec ex
  refine ⟨a,b,c,d,hd,hx,hy,hz,?_⟩
  intro p hp
  by_contra! bad
  obtain ⟨u,hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp bad.1
  obtain ⟨v,hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp bad.2.1
  obtain ⟨w,hw⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp bad.2.2
  have hl : Nat.find ex ≤ u.natAbs+v.natAbs+w.natAbs := by
    apply Nat.find_min' ex
    refine ⟨u,v,w,d*p,mul_ne_zero hd (Nat.cast_ne_zero.mpr hp.ne_zero),?_,?_,?_,rfl⟩
    · rw [hx,hu,Int.cast_mul,Int.cast_natCast,mul_assoc]
    · rw [hy,hv,Int.cast_mul,Int.cast_natCast,mul_assoc]
    · rw [hz,hw,Int.cast_mul,Int.cast_natCast,mul_assoc]
  have ho : 0 < u.natAbs+v.natAbs+w.natAbs := by
    by_contra! hh
    have hu0 : u = 0 := by omega
    have hv0 : v = 0 := by omega
    have hw0 : w = 0 := by omega
    simp [hx,hy,hz,hu,hv,hw,hu0,hv0,hw0] at hn
  rw [hm,hu,hv,hw,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,
    ← Nat.mul_add, ← Nat.mul_add] at hl
  exact (not_lt_of_ge hl) (by simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt ho)

theorem quartic_scale (i : Fin 10) (r x y z : ℚ) :
    Quartic i (r*x) (r*y) (r*z) = r^4*Quartic i x y z := by
  unfold Quartic
  split <;> ring

theorem integral_twist {i : Fin 10} {x y z : ℚ} (hn : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0)
    (hf : Quartic i x y z = 0) :
    ∃ a b c : ℤ, ∃ d : ℚ, d ≠ 0 ∧ x = d*a ∧ y = d*b ∧ z = d*c ∧
      PrimitiveRep a b c ∧ Quartic i a b c = 0 ∧ TwistJ i x y z = TwistJ i a b c := by
  obtain ⟨a,b,c,d,hd,hx,hy,hz,hp⟩ := primitive_rep hn
  refine ⟨a,b,c,d,hd,hx,hy,hz,hp,?_,?_⟩
  · rw [hx,hy,hz,quartic_scale] at hf
    exact (mul_eq_zero.mp hf).resolve_left (pow_ne_zero _ hd)
  rw [hx,hy,hz,TwistJ_scale _ hd]

end FctCubeSeven
