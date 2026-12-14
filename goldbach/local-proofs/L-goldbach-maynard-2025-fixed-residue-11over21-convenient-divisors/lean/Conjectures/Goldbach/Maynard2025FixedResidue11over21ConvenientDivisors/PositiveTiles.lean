import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TileSize

namespace MaynardReduction
namespace FactorRow
open Finset Real

def positiveTriple (z : Triple) : Triple := (|z.1|,z.2)

def band (k : ℕ) := Ico ((2:ℤ)^k) (2^(k+1))

def rectangle (i : Block) :=
  (band i.2.1 ×ˢ band i.2.2.1 ×ˢ band i.2.2.2).filter
    fun z => IsCoprime z.2.1 z.2.2

theorem abs_mem_band {z : ℤ} {k : ℕ} (h : belongs z k) : |z| ∈ band k := by
  rw [band,mem_Ico,← Int.natCast_natAbs]
  exact_mod_cast h

theorem positive_inj {i : Block} {z y : Triple} (hz : located z i) (hy : located y i)
    (he : positiveTriple z = positiveTriple y) : z = y := by
  have hs := hz.1.trans hy.1.symm
  simp only [decide_eq_decide] at hs
  simp only [positiveTriple,Prod.mk.injEq] at he
  have := abs_eq_abs.mp he.1
  exact Prod.ext (by omega) he.2

theorem exp_neg (l d : ℤ) (m : ℕ) : exponential (-l) d m = star (exponential l d m) := by
  simp only [exponential,Complex.star_def,← Complex.exp_conj,map_mul,Complex.conj_ofReal,
    Complex.conj_I,Int.cast_neg]
  push_cast
  ring_nf

theorem kernel_neg (C D : Finset ℤ) (G : ℤ → ℤ → ℝ) (l : ℤ) (p : ℤ × ℤ) :
    kloosterman C D (fun c d => G c d) (-l) p =
      star (kloosterman C D (fun c d => G c d) l p) := by
  simp only [kloosterman,star_sum]
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro d _
  split
  · rw [star_mul,exp_neg,Complex.star_def,Complex.conj_ofReal,mul_comm]
  · simp

theorem kernel_abs (C D : Finset ℤ) (G : ℤ → ℤ → ℝ) (l : ℤ) (p : ℤ × ℤ) :
    ‖kloosterman C D (fun c d => G c d) |l| p‖ =
      ‖kloosterman C D (fun c d => G c d) l p‖ := by
  rcases le_total 0 l with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,kernel_neg,norm_star]

noncomputable def rectMass (i : Block) (g : Kernel) :=
  ∑ z ∈ rectangle i, ‖g z.1 z.2‖^2

theorem tile_le_rectangle {L : Finset ℤ} {S : Finset FactorRow} (hl : (0 : ℤ) ∉ L)
    (hs : ∀ b ∈ S, b.Admissible) (i : Block) (C D : Finset ℤ) (G : ℤ → ℤ → ℝ) :
    tileMass L S (kloosterman C D (fun c d => G c d)) i ≤
      rectMass i (kloosterman C D (fun c d => G c d)) := by
  have ht := fun z (hz : z ∈ tile L S i) => in_tile hl (fun b hb => (hs b hb).good) hz
  have hinj : Set.InjOn positiveTriple (tile L S i : Set Triple) :=
    fun z hz y hy => positive_inj (ht z hz).1 (ht y hy).1
  have hsub : (tile L S i).image positiveTriple ⊆ rectangle i := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    obtain ⟨⟨_,h₁,h₂,h₃⟩,ha,hb⟩ := ht z hz
    obtain ⟨b,hm,he⟩ := mem_image.mp (mem_product.mp (mem_filter.mp hz).1).2
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨abs_mem_band h₁,mem_product.mpr ⟨?_,?_⟩⟩,?_⟩
    · change z.2.1 ∈ band i.2.2.1
      simpa only [abs_of_pos ha] using abs_mem_band h₂
    · change z.2.2 ∈ band i.2.2.2
      simpa only [abs_of_pos hb] using abs_mem_band h₃
    · change IsCoprime z.2.1 z.2.2
      rw [← he]
      exact (hs b hm).cop
  unfold rectMass
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _))
  rw [sum_image hinj]
  simp only [tileMass,positiveTriple,kernel_abs]
  exact le_rfl

end FactorRow
end MaynardReduction
