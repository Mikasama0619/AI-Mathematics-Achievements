import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.ZhangCoupled
import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.TauCRT

/- Section 20. Reindex a hyper-Kloosterman sum by the product of the
two unit coordinates. Its one-sided complete twist is a convolution
of an ordinary Kloosterman sum with a Ramanujan sum, for any modulus. -/
namespace MaynardReduction.FactorRow
open Finset Real ArithmeticFunction Dwork.Tau
open scoped ComplexConjugate
noncomputable section

variable {m n : ℕ} [NeZero m] [NeZero n]

theorem cubic_units (u v : ZMod m) :
    (∑ x : (ZMod m)ˣ, Dwork.Tau.phase (u*x.val + v*(x⁻¹).val)) = completeSum u v := by
  classical
  unfold completeSum
  rw [← sum_filter]
  apply sum_bij (fun x _ => x.val)
  · exact fun x _ => mem_filter.mpr ⟨mem_univ _,x.isUnit⟩
  · exact fun _ _ _ _ h => Units.ext h
  · intro x hx
    exact ⟨(mem_filter.mp hx).2.unit,mem_univ _,rfl⟩
  intro x _
  rw [ZMod.inv_coe_unit]
  rfl

theorem cubic_progression (d n : ℕ) [NeZero d] [NeZero n] (k : ZMod (d*n)) :
    (∑ j ∈ (range (d*n)).filter (fun j => d ∣ j), Dwork.Tau.phase (k*(j:ZMod (d*n)))) =
      if ZMod.castHom (dvd_mul_left n d) (ZMod n) k = 0 then (n:ℂ) else 0 := by
  rw [← phase_orthog]
  symm
  apply sum_bij (fun j _ => d*j.val)
  · intro j _
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mul_lt_mul_of_pos_left
      j.val_lt (NeZero.pos d)),dvd_mul_right d _⟩
  · intro x _ y _ he
    exact ZMod.val_injective n (Nat.eq_of_mul_eq_mul_left (NeZero.pos d) he)
  · intro j hj
    obtain ⟨hj,⟨i,rfl⟩⟩ := mem_filter.mp hj
    have hi : i < n := lt_of_mul_lt_mul_left' (mem_range.mp hj)
    exact ⟨(i:ZMod n),mem_univ _,by rw [ZMod.val_natCast_of_lt hi]⟩
  intro j _
  rw [Nat.cast_mul,mul_left_comm,phase_reduce_left,map_mul,map_natCast,ZMod.natCast_zmod_val]

theorem cubic_progression_mass {d : ℕ} (hd : d ∈ m.divisors) :
    (∑ k : ZMod m, ‖∑ j ∈ (range m).filter (fun j => d ∣ j), Dwork.Tau.phase (k*(j:ZMod m))‖) = (m:ℝ) := by
  obtain ⟨⟨n,rfl⟩,hne⟩ := Nat.mem_divisors.mp hd
  have : NeZero d := ⟨left_ne_zero_of_mul hne⟩
  have : NeZero n := ⟨right_ne_zero_of_mul hne⟩
  have he (k : ZMod (d*n)) :
      (↑‖∑ j ∈ (range (d*n)).filter (fun j => d ∣ j), Dwork.Tau.phase (k*(j:ZMod (d*n)))‖ : ℂ) =
        ∑ j ∈ (range (d*n)).filter (fun j => d ∣ j), Dwork.Tau.phase (k*(j:ZMod (d*n))) := by
    rw [cubic_progression]
    split <;> simp
  apply Complex.ofReal_inj.mp
  rw [Complex.ofReal_sum,Complex.ofReal_natCast]
  simp_rw [he]
  rw [sum_comm]
  simp_rw [phase_orthog']
  rw [sum_eq_single 0]
  · simp
  · intro j hj hj'
    have hlt := mem_range.mp (mem_filter.mp hj).1
    have hne' : (j:ZMod (d*n)) ≠ 0 := fun h =>
      hj' (Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).mp h) hlt)
    exact ite_eq_right hne'
  · intro h
    exact (h (mem_filter.mpr ⟨mem_range.mpr (NeZero.pos _),dvd_zero _⟩)).elim

theorem cubic_ramanujan_mass (m : ℕ) [NeZero m] :
    (∑ k : ZMod m, ‖completeSum k 0‖) ≤ (m.divisors.card:ℝ)*m := by
  let F (d : ℕ) (k : ZMod m) := ∑ j ∈ (range m).filter (fun j => d ∣ j), Dwork.Tau.phase (k*(j:ZMod m))
  have hexp (k : ZMod m) :
      completeSum k 0 = ∑ d ∈ m.divisors, (moebius d:ℂ) * F d k := by
    have he := zero_character k.val (s:=(1:ZMod m)) isUnit_one
    rw [ZMod.natCast_zmod_val,ZMod.inv_one,mul_one] at he
    rw [zhang_swap,he,sum_filter]
    simp only [F,sum_filter,mul_sum]
    rw [sum_comm (s:=m.divisors)]
    apply sum_congr rfl
    intro j _
    rw [← show (if j.Coprime m then (1:ℂ) else 0) * Dwork.Tau.phase (k*(j:ZMod m)) =
      (if j.Coprime m then ZMod.stdAddChar (k*(j:ZMod m)) else 0) by split <;> simp [Dwork.Tau.phase],
      unit_expansion,sum_mul]
    exact sum_congr rfl (fun d _ => by split <;> simp)
  apply le_trans (b:=∑ k : ZMod m, ∑ d ∈ m.divisors, ‖F d k‖)
  · apply sum_le_sum
    intro k _
    rw [hexp]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro d _
    rw [norm_mul]
    apply mul_le_of_le_one_left (norm_nonneg _)
    rw [Complex.norm_intCast,← Int.cast_abs]
    exact_mod_cast (abs_moebius_le_one (n := d))
  rw [sum_comm,← nsmul_eq_mul,← sum_const]
  exact le_of_eq (sum_congr rfl fun _ hd => cubic_progression_mass hd)

theorem cubic_xy (z : ZMod m) :
    K3 z = ∑ u : (ZMod m)ˣ, completeSum 1 u.val * Dwork.Tau.phase (z*(u⁻¹).val) := by
  unfold K3 K
  simp_rw [← cubic_units]
  simp only [sum_mul,← phase_add]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro x _
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mulLeft x)]
  apply sum_congr rfl
  intro y _
  simp only [Equiv.coe_mulLeft,← Units.val_mul,one_mul]
  rw [show x*y*x⁻¹ = y by rw [mul_right_comm,mul_inv_cancel,one_mul]]

def cubicTwist (k t : ZMod m) : ℂ :=
  ∑ j : (ZMod m)ˣ, Dwork.Tau.phase (k*j.val) * K3 (t*j.val)

theorem cubic_twist_eq (k t : ZMod m) :
    cubicTwist k t = ∑ u : (ZMod m)ˣ,
      completeSum 1 u.val * completeSum (k + t*(u⁻¹).val) 0 := by
  unfold cubicTwist
  simp_rw [cubic_xy]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [← cubic_units _ 0,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_left_comm,← phase_add,zero_mul,add_zero,add_mul,mul_right_comm t]

theorem cubic_twist_bound (k t : ZMod m) (ht : IsUnit t) :
    ‖(m:ℂ)⁻¹ * cubicTwist k t‖ ≤ (m.divisors.card:ℝ)^2 * √(m:ℝ) := by
  have hwei (u : ZMod m) : ‖completeSum 1 u‖ ≤ (m.divisors.card:ℝ)*√(m:ℝ) := by
    rw [zhang_swap]
    simpa [zhangK] using zhang_weil (1:ℤ) u
  let f := fun u : (ZMod m)ˣ => k + t*(u⁻¹).val
  have hi : Function.Injective f := by
    intro u v h
    apply inv_injective
    apply Units.ext
    exact ht.mul_left_cancel (add_left_cancel h)
  have hm : (0:ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hmass : (∑ u : (ZMod m)ˣ, ‖completeSum (f u) 0‖) ≤ (m.divisors.card:ℝ)*m := by
    apply le_trans _ (cubic_ramanujan_mass m)
    rw [← sum_image (f:=fun x : ZMod m => ‖completeSum x 0‖) hi.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => norm_nonneg _)
  rw [norm_mul,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀ hm,cubic_twist_eq]
  apply (norm_sum_le _ _).trans
  apply le_trans (b:=(m.divisors.card:ℝ)*√(m:ℝ)*∑ u : (ZMod m)ˣ, ‖completeSum (f u) 0‖)
  · rw [mul_sum]
    apply sum_le_sum
    intro u _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hwei _) (norm_nonneg _)
  exact (mul_le_mul_of_nonneg_left hmass (by positivity :
    0 ≤ (m.divisors.card:ℝ)*√(m:ℝ))).trans_eq (by ring)

end
end MaynardReduction.FactorRow
