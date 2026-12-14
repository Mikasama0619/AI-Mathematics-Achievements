import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.Geometric

namespace MaynardReduction
namespace FactorRow
open Finset Real

abbrev Node := ℤ × ℤ

def det (p q : Node) := p.1*q.2 - p.2*q.1

theorem primitive_node {R : ℝ} {s t : ℤ} {p : Node} (hp : p ∈ atoms R s t) :
    IsCoprime p.1 p.2 :=
  (mem_filter.mp hp).2.of_mul_left_right.of_mul_right_right.symm

theorem det_fibre {p q z : Node} (hp : IsCoprime p.1 p.2)
    (he : det p q = det p z) : p.1 ∣ q.1-z.1 := by
  apply hp.dvd_of_dvd_mul_left
  refine ⟨q.2-z.2,?_⟩
  unfold det at he
  linarith

theorem coordinate_eq {p q z : Node} {R : ℝ} {s t : ℤ} (hr : 0 < R)
    (hp : p ∈ atoms R s t)
    (he : det p q = det p z) (hmod : q.1 / p.1 = z.1 / p.1) : q = z := by
  have hc := box_pos hr (mem_product.mp (mem_filter.mp hp).1).1
  have hd := det_fibre (primitive_node hp) he
  have hh : Int.emod q.1 p.1 = Int.emod z.1 p.1 :=
    Int.ModEq.symm (Int.modEq_iff_dvd.mpr hd)
  have hx : q.1 = z.1 := by
    have ha := Int.emod_add_mul_ediv q.1 p.1
    have hb := Int.emod_add_mul_ediv z.1 p.1
    rw [hmod] at ha
    exact ha.symm.trans ((congrArg (fun u => u+p.1*(z.1/p.1)) hh).trans hb)
  apply Prod.ext hx
  apply mul_left_cancel₀ hc.ne'
  unfold det at he
  rw [hx] at he
  exact sub_left_injective he

theorem strip_count {p : Node} {R : ℝ} {s t : ℤ} (hr : 0 < R)
    (hp : p ∈ atoms R s t) (D : ℕ) :
    ((atoms R s t).filter fun q => |det p q| ≤ (D:ℤ)).card ≤ (2*D+1)*4 := by
  let W := Icc (-(D:ℤ)) (D:ℤ) ×ˢ Icc (0:ℤ) 3
  have hw : W.card = (2*D+1)*4 := by
    simp only [W,card_product,Int.card_Icc]
    congr 1
    omega
  rw [← hw]
  apply card_le_card_of_injOn fun q => (det p q,q.1/p.1)
  · intro q hq
    obtain ⟨hq,he⟩ := mem_filter.mp hq
    have hc := (mem_product.mp (mem_filter.mp hp).1).1
    have h₁ := (mem_product.mp (mem_filter.mp hq).1).1
    have hx := box_pos hr hc
    have hy := box_pos hr h₁
    have hu : q.1 < 4*p.1 := by
      have hh : (q.1:ℝ) < 4*p.1 := by linarith [(box_mem.mp hc).1,(box_mem.mp h₁).2]
      exact_mod_cast hh
    have hd := (Int.ediv_lt_iff_lt_mul hx).mpr hu
    exact mem_product.mpr ⟨mem_Icc.mpr (abs_le.mp he),mem_Icc.mpr
      ⟨Int.ediv_nonneg hy.le hx.le,by dsimp only; omega⟩⟩
  intro q hq z hz h
  exact coordinate_eq hr hp (Prod.mk.inj h).1 (Prod.mk.inj h).2

noncomputable def restrictedSum (A : Finset Node) (B : Node → Finset Node)
    (f : Node → ℂ) :=
  ∑ p ∈ A, ∑ q ∈ B p, f p * star (f q)

theorem restricted_le {A : Finset Node} {B : Node → Finset Node}
    {f : Node → ℂ} (hf : ∀ p, ‖f p‖ ≤ 1)
    {D : ℕ} (hb : ∀ p ∈ A, (B p).card ≤ D) :
    ‖restrictedSum A B f‖ ≤ (A.card : ℝ)*D := by
  unfold restrictedSum
  apply (norm_sum_le _ _).trans
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro p hp
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _q ∈ B p, (1 : ℝ) := by
      apply sum_le_sum
      intro q _
      rw [norm_mul,norm_star]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hf p)).trans (hf q)
    _ ≤ _ := by simpa using (Nat.cast_le.mpr (hb p hp) : ((B p).card : ℝ) ≤ D)

theorem summand_unit (R : ℝ) (l s t : ℤ) (p : Node) : ‖summand R l s t p‖ ≤ 1 := by
  obtain ⟨ha,hb⟩ := smoothG_bounds R p.1 p.2
  rw [summand,norm_mul,exponential_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg ha]
  exact hb

theorem atom_count {R : ℝ} (hr : 2 ≤ R) (s t : ℤ) :
    ((atoms R s t).card : ℝ) ≤ (2*R)^2 := by
  apply le_trans (Nat.cast_le.mpr (card_filter_le _ _))
  rw [card_product,Nat.cast_mul,← sq]
  exact pow_le_pow_left₀ (by positivity) (box_card hr) _

noncomputable def strip (A : Finset Node) (D : ℕ) (p : Node) :=
  A.filter fun q => |det p q| ≤ (D:ℤ)

noncomputable def outside (A : Finset Node) (D : ℕ) (p : Node) :=
  A.filter fun q => (D:ℤ) < |det p q|

theorem strip_identity (A : Finset Node) (D : ℕ) (f : Node → ℂ) :
    ‖∑ p ∈ A, f p‖^2 = (restrictedSum A (strip A D) f).re +
      (restrictedSum A (outside A D) f).re := by
  have he : ((‖∑ p ∈ A, f p‖^2 : ℝ) : ℂ) =
      restrictedSum A (strip A D) f + restrictedSum A (outside A D) f := by
    rw [Complex.ofReal_pow,← Complex.mul_conj',← Complex.star_def,star_sum,sum_mul,
      restrictedSum,restrictedSum,← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    rw [mul_sum]
    simp only [strip,outside,← not_le]
    exact (sum_filter_add_sum_filter_not _ _ _).symm
  simpa only [Complex.add_re,Complex.ofReal_re] using congrArg Complex.re he

end FactorRow
end MaynardReduction
