import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.FourierMass

namespace MaynardReduction
namespace FactorRow
open Finset AddChar

theorem exp_nat (d : ℤ) (m : ℕ) [NeZero m] (j : ℕ) :
    exponential j d m = exponential 1 d m ^ j := by
  simp only [char_exponential,Int.cast_one,one_mul,Int.cast_natCast,← nsmul_eq_mul,
    AddChar.map_nsmul_eq_pow]

theorem root_period {d n : ℤ} (hn : 0 < n) (hc : IsCoprime d n) (j : ℕ) :
    exponential 1 d n.natAbs ^ j = 1 ↔ n.natAbs ∣ j := by
  let _ : NeZero n.natAbs := ⟨Int.natAbs_ne_zero.mpr hn.ne'⟩
  rw [← exp_nat,char_exponential,Int.cast_natCast]
  have hu := (coe_unit d n).mpr hc
  have he : ∀ z : ZMod n.natAbs, ZMod.stdAddChar z = 1 ↔ z = 0 := by
    intro z
    rw [← map_zero_eq_one (ZMod.stdAddChar (N := n.natAbs))]
    exact ZMod.injective_stdAddChar.eq_iff
  rw [he]
  constructor
  · intro h
    have h' := congrArg (fun z : ZMod n.natAbs => z*d) h
    simp only [mul_assoc,ZMod.inv_mul_of_unit _ hu,mul_one,zero_mul] at h'
    exact (ZMod.natCast_eq_zero_iff _ _).mp h'
  intro h
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr h,zero_mul]

theorem distinct_moduli {d e n m : ℤ} (hn : 0 < n) (hm : 0 < m)
    (hd : IsCoprime d n) (he : IsCoprime e m)
    (h : exponential 1 d n.natAbs = exponential 1 e m.natAbs) : n = m := by
  have h1 := (root_period hn hd n.natAbs).mpr dvd_rfl
  have h2 := (root_period hm he m.natAbs).mpr dvd_rfl
  rw [h] at h1
  rw [← h] at h2
  have := Nat.dvd_antisymm ((root_period hn hd _).mp h2) ((root_period hm he _).mp h1)
  omega

theorem same_modulus {d e n : ℤ} (hn : 0 < n) (hd : IsCoprime d n)
    (he : IsCoprime e n) (h : exponential 1 d n.natAbs = exponential 1 e n.natAbs) :
    (d : ZMod n.natAbs) = (e : ZMod n.natAbs) := by
  let _ : NeZero n.natAbs := ⟨Int.natAbs_ne_zero.mpr hn.ne'⟩
  simp only [char_exponential,Int.cast_one,one_mul] at h
  have hi := ZMod.injective_stdAddChar h
  have hu := (coe_unit d n).mpr hd
  have hv := (coe_unit e n).mpr he
  calc
    _ = (d : ZMod n.natAbs)*((e : ZMod n.natAbs)⁻¹*e) := by
      rw [ZMod.inv_mul_of_unit _ hv,mul_one]
    _ = _ := by rw [← hi,← mul_assoc,ZMod.mul_inv_of_unit _ hu,one_mul]

noncomputable def atoms (R : ℝ) (s t : ℤ) :=
  (smoothBox R ×ˢ smoothBox R).filter fun p => IsCoprime (s*p.2) (t*p.1)

noncomputable def root (s t : ℤ) (p : ℤ × ℤ) :=
  exponential 1 (s*p.2) (t*p.1).natAbs

theorem root_injective {R : ℝ} {s t : ℤ} (hr : 0 < R) (ht : 3 ≤ t) :
    Set.InjOn (root s t) (atoms R s t : Set (ℤ × ℤ)) := by
  rintro ⟨c,d⟩ hp ⟨b,e⟩ hq heq
  obtain ⟨ha,hd⟩ := mem_filter.mp hp
  obtain ⟨hb,he⟩ := mem_filter.mp hq
  obtain ⟨hc,hd'⟩ := mem_product.mp ha
  obtain ⟨hb',he'⟩ := mem_product.mp hb
  have ht' : 0 < t := by omega
  have hn := mul_pos ht' (box_pos hr hc)
  have hm := mul_pos ht' (box_pos hr hb')
  have hc' : c = b := mul_left_cancel₀ ht'.ne' (distinct_moduli hn hm hd he heq)
  subst b
  have he1 := same_modulus hn hd he heq
  simp only [Int.cast_mul] at he1
  have hu := (coe_unit s (t*c)).mpr ((show IsCoprime (s*d) (t*c) from hd).of_mul_left_left)
  have hx : 3*R/2 < ((t*c).natAbs : ℝ) := by
    rw [← Int.cast_natCast,Int.natAbs_of_nonneg hn.le,Int.cast_mul]
    have h1 : (3:ℝ) ≤ t := by exact_mod_cast ht
    have h2 : 3*R/4 ≤ (c : ℝ) := (box_mem.mp hc).1
    nlinarith [mul_le_mul h1 h2 (by positivity) (by positivity)]
  have hed : d = e := box_injective hx hd' he' (hu.mul_right_inj.mp he1)
  rw [hed]

theorem kernel_atoms {R : ℝ} {s t : ℤ} (hr : 0 < R) (ht : 0 < t) (l : ℕ) :
    smoothKernel R l (s,t) =
      ∑ p ∈ atoms R s t, (smoothG R p.1 p.2 : ℂ) * (root s t p)^l := by
  unfold smoothKernel kloosterman atoms
  rw [sum_filter,sum_product]
  apply sum_congr rfl
  intro c hc
  let _ : NeZero (t*c).natAbs := ⟨Int.natAbs_ne_zero.mpr (mul_pos ht (box_pos hr hc)).ne'⟩
  simp only [root,exp_nat]

theorem root_orthogonal {z w : ℂ} (hw : ‖w‖ = 1) (hne : z ≠ w)
    {M : ℕ} (hz : z^M = 1) (hw' : w^M = 1) :
    ∑ l ∈ range M, z^l*star (w^l) = 0 := by
  have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; norm_num)
  have h : z/w ≠ 1 := fun he => hne ((div_eq_one_iff_eq hw0).mp he)
  have ht := geom_sum_mul (z/w) M
  rw [div_pow,hz,hw',div_one,sub_self] at ht
  have hs := (mul_eq_zero.mp ht).resolve_right (sub_ne_zero.mpr h)
  simp only [div_eq_mul_inv,Complex.inv_eq_conj hw,mul_pow] at hs
  simpa only [star_pow,Complex.star_def] using hs

theorem root_mass {α : Type*} (S : Finset α) (z w : α → ℂ) {M : ℕ}
    (hunit : ∀ p ∈ S, ‖z p‖ = 1) (hinj : Set.InjOn z (S : Set α))
    (hper : ∀ p ∈ S, z p ^ M = 1) :
    ∑ l ∈ range M, ‖∑ p ∈ S, w p * z p^l‖^2 =
      (M : ℝ) * ∑ p ∈ S, ‖w p‖^2 := by
  classical
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_pow,
    ← Complex.mul_conj',← Complex.star_def,star_sum]
  simp only [sum_mul]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro p hp
  simp only [mul_sum]
  rw [sum_comm]
  have he (q : α) : ∑ l ∈ range M, w p*z p^l*star (w q*z q^l) =
      w p*star (w q)*∑ l ∈ range M, z p^l*star (z q^l) := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by rw [star_mul]; ring
  simp_rw [he]
  rw [sum_eq_single_of_mem p hp]
  · have hh (l : ℕ) : z p^l * star (z p^l) = 1 := by
      rw [Complex.star_def,Complex.mul_conj',norm_pow,hunit p hp,one_pow]
      simp
    simp only [hh,sum_const,card_range,nsmul_eq_mul,mul_one]
    ring
  intro q hq hne
  rw [root_orthogonal (hunit q hq) (fun h => hne (hinj hp hq h).symm)
    (hper p hp) (hper q hq),mul_zero]

theorem kernel_period_mass {R : ℝ} {s t : ℤ} (hr : 0 < R) (ht : 3 ≤ t) {M : ℕ}
    (hM : ∀ c ∈ smoothBox R, (t*c).natAbs ∣ M) :
    ∑ l ∈ range M, ‖smoothKernel R l (s,t)‖^2 =
      (M : ℝ) * ∑ p ∈ atoms R s t, (smoothG R p.1 p.2)^2 := by
  have ht' : 0 < t := by omega
  simp_rw [kernel_atoms hr ht']
  rw [root_mass (atoms R s t) (root s t) (fun p => (smoothG R p.1 p.2 : ℂ)) (fun _ _ => exponential_norm _ _ _) (root_injective hr ht)]
  · simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs]
  intro p hp
  obtain ⟨hc,hd⟩ := mem_filter.mp hp
  have hb := (mem_product.mp hc).1
  exact (root_period (mul_pos ht' (box_pos hr hb)) hd M).mpr (hM _ hb)

end FactorRow
end MaynardReduction
