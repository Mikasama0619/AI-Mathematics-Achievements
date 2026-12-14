import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.CubicTwist
import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.TauZero

/- Section 20. The two cubic trace functions can have different
conductors. Separate their common factor from the two one-sided
factors before estimating. The cubic powers of the CRT rotations
determine the actual diagonal condition at the common factor. -/
namespace MaynardReduction.FactorRow
open Finset Real Dwork.Tau Dwork.Tau.CRT
open scoped ComplexConjugate
noncomputable section

variable {m u v : ℕ} [NeZero m] [NeZero u] [NeZero v]

def cubicMixed (k : ZMod (m*(u*v))) (z : ZMod (m*u)) (w : ZMod (m*v)) : ℂ :=
  ((m*u:ℕ):ℂ)⁻¹ * ((m*v:ℕ):ℂ)⁻¹ * ∑ j : (ZMod (m*(u*v)))ˣ,
    Dwork.Tau.phase (k*j.val) * K3 (z*(j.val.val:ZMod (m*u))) * conj (K3 (w*(j.val.val:ZMod (m*v))))

theorem cubic_rot {h : m.Coprime u} {a : ZMod m} {b : ZMod u}
    (hr : Rotation h a b) : a*(u:ZMod m) = 1 := by
  have he := hr (u:ZMod (m*u))
  rw [map_natCast,map_natCast,ZMod.natCast_self,mul_zero,Dwork.Tau.phase_zero,mul_one] at he
  have hf := phase_reduce (1:ZMod (m*u))
  rw [mul_one,map_one] at hf
  exact ZMod.injective_stdAddChar (he.symm.trans hf)

theorem cubic_delta {h : m.Coprime u} {h' : m.Coprime v}
    {a c : ZMod m} {b : ZMod u} {d : ZMod v}
    (hr : Rotation h a b) (hs : Rotation h' c d) (ha : IsUnit a) (hc : IsUnit c)
    (x y : ZMod m) :
    (a^3*x-c^3*y).val.gcd m =
      (x*(v:ZMod m)^3-y*(u:ZMod m)^3).val.gcd m := by
  rw [← gcd_unit ((ha.pow 3).mul (hc.pow 3)) (x*(v:ZMod m)^3-y*(u:ZMod m)^3)]
  have hx : a^3*c^3*(x*(v:ZMod m)^3-y*(u:ZMod m)^3) =
      a^3*x*(c*(v:ZMod m))^3-c^3*y*(a*(u:ZMod m))^3 := by ring
  rw [hx,cubic_rot hr,cubic_rot hs,one_pow,mul_one,mul_one]

theorem cubic_twist_conj (k t : ZMod m) :
    conj (cubicTwist (-k) t) =
      ∑ j : (ZMod m)ˣ, Dwork.Tau.phase (k*j.val) * conj (K3 (t*j.val)) := by
  have hi (x : ZMod m) : conj (Dwork.Tau.phase (-x)) = Dwork.Tau.phase x := by
    unfold Dwork.Tau.phase
    rw [AddChar.map_neg_eq_conj,starRingEnd_self_apply]
  simp only [cubicTwist,map_sum,map_mul,neg_mul,hi]

theorem cubic_lift (h : m.Coprime u) {a : ZMod m} {b : ZMod u}
    (hr : Rotation h a b) (ha : IsUnit a) (hb : IsUnit b) (z : ZMod (m*u)) (j : ℕ) :
    K3 (z*(j:ZMod (m*u))) =
      K3 (a^3*L h z*(j:ZMod m)) * K3 (b^3*R h z*(j:ZMod u)) := by
  rw [K3_crt hr ha hb,map_mul,map_mul,map_natCast,map_natCast,mul_assoc,mul_assoc]

theorem cubic_cast_left (h : m.Coprime u) (j : (ZMod (m*u))ˣ) :
    (j.val.val:ZMod m) = (units h j).1.val := by
  rw [← L_unit h j,← map_natCast (L h),ZMod.natCast_zmod_val]

theorem cubic_cast_right (h : m.Coprime u) (j : (ZMod (m*u))ˣ) :
    (j.val.val:ZMod u) = (units h j).2.val := by
  rw [← R_unit h j,← map_natCast (R h),ZMod.natCast_zmod_val]

set_option maxHeartbeats 700000 in
theorem cubic_mixed_crt (hu : m.Coprime u) (hv : m.Coprime v) (huv : u.Coprime v)
    (k : ZMod (m*(u*v))) (z : ZMod (m*u)) (w : ZMod (m*v))
    (hz : IsUnit z) (hw : IsUnit w) :
    ∃ t x y : ZMod m, ∃ i p : ZMod u, ∃ j q : ZMod v,
      IsUnit x ∧ IsUnit y ∧ IsUnit p ∧ IsUnit q ∧
      (x-y).val.gcd m = (L hu z*(v:ZMod m)^3-L hv w*(u:ZMod m)^3).val.gcd m ∧
      (k = 0 → t = 0) ∧
      cubicMixed k z w =
        ((m:ℂ)⁻¹^2 * S t x y) * (((u:ℂ)⁻¹ * cubicTwist i p) *
          conj ((v:ℂ)⁻¹ * cubicTwist j q)) := by
  let h := hu.mul_right hv
  obtain ⟨a,b,ha,hb,hr⟩ := rotation hu
  obtain ⟨c,d,hc,hd,hs⟩ := rotation hv
  obtain ⟨e,f,_,_,hh⟩ := rotation h
  obtain ⟨g,l,_,_,hl⟩ := rotation huv
  let t := e * L h k
  let i := g * L huv (f * R h k)
  let j := l * R huv (f * R h k)
  let x := a^3 * L hu z
  let y := c^3 * L hv w
  let p := b^3 * R hu z
  let q := d^3 * R hv w
  refine ⟨t,x,y,i,p,-j,q,(ha.pow 3).mul (hz.map _),(hc.pow 3).mul (hw.map _),
    (hb.pow 3).mul (hz.map _),(hd.pow 3).mul (hw.map _),cubic_delta hr hs ha hc _ _,?_,?_⟩
  · intro he
    simp only [t,he,map_zero,mul_zero]
  have hexp : (∑ r : (ZMod (m*(u*v)))ˣ,
      Dwork.Tau.phase (k*r.val) * K3 (z*(r.val.val:ZMod (m*u))) * conj (K3 (w*(r.val.val:ZMod (m*v))))) =
      S t x y * (cubicTwist i p * conj (cubicTwist (-j) q)) := by
    rw [cubic_twist_conj]
    unfold S cubicTwist
    rw [← sum_units huv,← sum_units h]
    refine sum_congr rfl fun r _ => ?_
    have hru : (r.val.val:ZMod u) = (units huv (units h r).2).1.val := by
      rw [← L_unit huv,← cubic_cast_right h r,map_natCast]
    have hrv : (r.val.val:ZMod v) = (units huv (units h r).2).2.val := by
      rw [← R_unit huv,← cubic_cast_right h r,map_natCast]
    have hph : Dwork.Tau.phase (k*r.val) =
        Dwork.Tau.phase (t*(units h r).1.val) *
          (Dwork.Tau.phase (i*(units huv (units h r).2).1.val) *
           Dwork.Tau.phase (j*(units huv (units h r).2).2.val)) := by
      rw [hh,map_mul,map_mul,L_unit,R_unit,← mul_assoc e,← mul_assoc f,hl]
      simp only [map_mul,L_unit,R_unit,t,i,j,mul_assoc]
    rw [hph,cubic_lift hu hr ha hb,cubic_lift hv hs hc hd,
      cubic_cast_left h r,hru,hrv,map_mul]
    dsimp only [x,y,p,q]
    ring
  rw [cubicMixed,hexp,map_mul,map_inv₀,map_natCast,Nat.cast_mul,Nat.cast_mul,
    mul_inv_rev,mul_inv_rev]
  ring

theorem cubic_mixed_reduce (hu : m.Coprime u) (hv : m.Coprime v) (huv : u.Coprime v)
    (k : ZMod (m*(u*v))) (z : ZMod (m*u)) (w : ZMod (m*v))
    (hz : IsUnit z) (hw : IsUnit w) :
    ∃ t x y : ZMod m, IsUnit x ∧ IsUnit y ∧
      (x-y).val.gcd m = (L hu z*(v:ZMod m)^3-L hv w*(u:ZMod m)^3).val.gcd m ∧
      (k = 0 → t = 0) ∧
      ‖cubicMixed k z w‖ ≤ ‖(m:ℂ)⁻¹^2 * S t x y‖ *
        (((u*v).divisors.card:ℝ)^2 * √((u*v:ℕ):ℝ)) := by
  obtain ⟨t,x,y,i,p,j,q,hx,hy,hp,hq,hg,ht,he⟩ := cubic_mixed_crt hu hv huv k z w hz hw
  refine ⟨t,x,y,hx,hy,hg,ht,?_⟩
  rw [he,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [norm_mul,Complex.norm_conj]
  refine (mul_le_mul (cubic_twist_bound i p hp) (cubic_twist_bound j q hq)
    (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [huv.card_divisors_mul,Nat.cast_mul,Nat.cast_mul,sqrt_mul (Nat.cast_nonneg _)]
  ring

theorem cubic_common_zero :
    ∀ (m : ℕ) [NeZero m], ∀ x y : ZMod m, IsUnit x → IsUnit y →
      ‖S 0 x y‖ ≤ (m.divisors.card:ℝ)*(m:ℝ)^2*((x-y).val.gcd m:ℝ) := by
  intro m
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero =>
    intro hn
    exact (hn.out rfl).elim
  | one =>
    intro _ x y _ _
    have hs (z : ZMod 1) : Dwork.Tau.phase z = 1 :=
      (congrArg Dwork.Tau.phase (Subsingleton.elim z 0)).trans Dwork.Tau.phase_zero
    simp [S,K3,K,hs]
  | prime_pow p f hp hf =>
    intro _ x y hx hy
    have : Fact p.Prime := ⟨hp⟩
    have hpf : 1 < p^f := one_lt_pow₀ hp.one_lt hf.ne'
    have htwo : 2 ≤ (p^f).divisors.card :=
      one_lt_card.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩,p^f,
        Nat.mem_divisors.mpr ⟨dvd_rfl,by omega⟩,hpf.ne⟩
    apply (S_zero_bound p f hf x y hx hy).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by exact_mod_cast htwo : (2:ℝ) ≤ (p^f).divisors.card) (sq_nonneg _)) (by positivity)
  | coprime m n hm hn h ih jh =>
    intro _ x y hx hy
    have : NeZero m := ⟨by omega⟩
    have : NeZero n := ⟨by omega⟩
    obtain ⟨a,b,ha,hb,hr⟩ := rotation h
    rw [S_crt hr ha hb,map_zero,map_zero,mul_zero,mul_zero,norm_mul]
    have hleft := ih (a^3*L h x) (a^3*L h y)
      ((ha.pow 3).mul (hx.map _)) ((ha.pow 3).mul (hy.map _))
    have hright := jh (b^3*R h x) (b^3*R h y)
      ((hb.pow 3).mul (hx.map _)) ((hb.pow 3).mul (hy.map _))
    refine (mul_le_mul hleft hright (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [← mul_sub,← mul_sub,gcd_unit (ha.pow 3),gcd_unit (hb.pow 3),← map_sub,← map_sub,
      gcd_split h (x-y),h.card_divisors_mul]
    push_cast
    ring

theorem cubic_mixed_zero (hu : m.Coprime u) (hv : m.Coprime v) (huv : u.Coprime v)
    (z : ZMod (m*u)) (w : ZMod (m*v)) (hz : IsUnit z) (hw : IsUnit w) :
    ‖cubicMixed (0:ZMod (m*(u*v))) z w‖ ≤
      (m.divisors.card:ℝ)*((L hu z*(v:ZMod m)^3-L hv w*(u:ZMod m)^3).val.gcd m:ℝ) *
        (((u*v).divisors.card:ℝ)^2 * √((u*v:ℕ):ℝ)) := by
  obtain ⟨t,x,y,hx,hy,hg,ht,he⟩ := cubic_mixed_reduce hu hv huv 0 z w hz hw
  apply he.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [ht rfl,← hg,norm_mul,norm_pow,norm_inv,Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left (cubic_common_zero m x y hx hy)
    (sq_nonneg _)).trans_eq
  have hm : (0:ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  field_simp

end
end MaynardReduction.FactorRow
