import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.Frequencies

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

structure Window (S : Finset FactorRow) (H : Finset ℤ) (a : ℤ) (x N Q R B : ℝ) : Prop where
  xpos : 0 < x
  nmin : 1 ≤ N
  qpos : 0 < Q
  rpos : 0 < R
  slack : 1 ≤ B
  rows : ∀ b ∈ S, b.n.natAbs ≤ 2*N ∧ b.m.natAbs ≤ 2*N ∧
    b.u.natAbs ≤ 2*N ∧ b.v.natAbs ≤ 2*N ∧ b.k.natAbs ≤ N/Q ∧ b.j.natAbs ≤ N/Q
  freq : ∀ h ∈ H, (a.natAbs : ℝ)*h.natAbs ≤ Q*R^2*N*B/x

variable {S : Finset FactorRow} {H : Finset ℤ} {a : ℤ} {x N Q R B : ℝ}

theorem Window.freq_bound (w : Window S H a x N Q R B)
    {l : ℤ} (hl : l ∈ frequencies S H a) :
    (l.natAbs : ℝ) ≤ 8*R^2*N^4*B/x := by
  obtain ⟨⟨b,h⟩,hm,rfl⟩ := mem_image.mp (mem_erase.mp hl).2
  obtain ⟨hb,hh⟩ := mem_product.mp hm
  obtain ⟨h₁,h₂⟩ := mem_product.mp hh
  obtain ⟨hn,hm,hu,hv,hk,hj⟩ := w.rows b hb
  have hB := w.slack
  have hx := w.xpos
  have hq := w.qpos
  have hN : 0 < N := lt_of_lt_of_le zero_lt_one w.nmin
  have aux (z k m v : ℤ) (hz : z ∈ H) (hk' : (k.natAbs : ℝ) ≤ N/Q)
      (hm' : (m.natAbs : ℝ) ≤ 2*N) (hv' : (v.natAbs : ℝ) ≤ 2*N) :
      ((a*z*k*m*v).natAbs : ℝ) ≤ 4*R^2*N^4*B/x := by
    simp only [Int.natAbs_mul,Nat.cast_mul]
    have h := w.freq z hz
    calc
      _ ≤ Q*R^2*N*B/x*(N/Q)*(2*N)*(2*N) := by gcongr
      _ = _ := by field_simp; ring
  have hA := aux _ _ _ _ h₁ hk hm hv
  have hB := aux _ _ _ _ h₂ hj hn hu
  have hh' : (phase a b h).natAbs ≤ (a*h.1*b.k*b.m*b.v).natAbs +
      (a*h.2*b.j*b.n*b.u).natAbs := by
    rw [phase,mul_sub,← mul_assoc,← mul_assoc,← mul_assoc]
    simp only [← mul_assoc]
    omega
  exact (Nat.cast_le.mpr hh').trans (by rw [Nat.cast_add]; exact (add_le_add hA hB).trans (le_of_eq (by ring)))

def scale (i : ℕ) : ℝ := 2^i

theorem scale_le {z : ℤ} {i : ℕ} (h : belongs z i) :
    scale i ≤ (z.natAbs : ℝ) := by
  unfold scale
  exact_mod_cast h.1

theorem Window.tile_bounds (w : Window S H a x N Q R B) (hg : ∀ b ∈ S, b.Good)
    {i : Block} (hi : i ∈ (support (frequencies S H a) S).image indexOf) :
    scale i.2.1 ≤ 8*R^2*N^4*B/x ∧ scale i.2.2.1 ≤ (2*N)^2 ∧
      scale i.2.2.2 ≤ (2*N)^2 := by
  have hN := w.nmin
  obtain ⟨z,hz,he⟩ := mem_image.mp hi
  have ht : z ∈ tile (frequencies S H a) S i := mem_filter.mpr ⟨hz,he⟩
  obtain ⟨⟨_,hl,hs,ht'⟩,_,_⟩ := in_tile (notMem_erase _ _) hg ht
  obtain ⟨hl',hp⟩ := mem_product.mp hz
  refine ⟨(scale_le hl).trans (w.freq_bound hl'),(scale_le hs).trans ?_,(scale_le ht').trans ?_⟩
  all_goals
    obtain ⟨b,hb,hb'⟩ := mem_image.mp hp
    obtain ⟨hn,hm,hu,hv,_,_⟩ := w.rows b hb
    rw [← hb']
    simp only [st,Int.natAbs_mul,Nat.cast_mul,sq]
    gcongr

theorem Window.spectral (w : Window S H a x N Q R B) (hg : ∀ b ∈ S, b.Good)
    {i : Block} (hi : i ∈ (support (frequencies S H a) S).image indexOf)
    {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hc' : c ≤ 2*R) (hd' : d ≤ 2*R) :
    spectralSize c d (scale i.2.2.1) (scale i.2.2.2) (scale i.2.1) ≤
      4096 * B * sizeBound x N R := by
  obtain ⟨hl,hs,ht⟩ := w.tile_bounds hg hi
  have hx := w.xpos
  have hn := w.nmin
  have hb := w.slack
  have hr := w.rpos
  have he : (R*√B/√x)^2 = R^2*B/x := by
    rw [div_pow,mul_pow,Real.sq_sqrt hx.le,Real.sq_sqrt (by linarith)]
  have hl' : scale i.2.1 ≤ (2*N)^4*(R*√B/√x)^2 := by
    rw [he]
    apply hl.trans
    have h : 0 ≤ R^2*N^4*B/x := by positivity
    simp only [div_eq_mul_inv] at h ⊢
    linarith only [h]
  have hp (k : ℕ) : 0 ≤ scale k := by unfold scale; positivity
  apply (spectral_size_le hc hd (hp _) (hp _) (hp _) hc' hd' hs ht hl'
    (by linarith) (by positivity)).trans
  have hb' : √B ≤ B := Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩
  rw [he]
  have h1 := mul_le_mul_of_nonneg_right (show 1024 ≤ 4096*B by linarith)
    (show 0 ≤ 2*R^2*N^8 by positivity)
  have h2 := mul_le_mul_of_nonneg_right (show 1024*B ≤ 4096*B by linarith)
    (show 0 ≤ 3*R^4*N^8/x by positivity)
  have h3 := mul_le_mul_of_nonneg_right (show 256 ≤ 4096*B by linarith)
    (show 0 ≤ R^3*N^5 by positivity)
  have h4 := mul_le_mul_of_nonneg_right (show 256*√B ≤ 4096*B by linarith)
    (show 0 ≤ R^4*N^5/√x by positivity)
  unfold sizeBound
  simp only [div_eq_mul_inv] at h1 h2 h3 h4 ⊢
  linarith only [h1,h2,h3,h4]

end FactorRow
end MaynardReduction
