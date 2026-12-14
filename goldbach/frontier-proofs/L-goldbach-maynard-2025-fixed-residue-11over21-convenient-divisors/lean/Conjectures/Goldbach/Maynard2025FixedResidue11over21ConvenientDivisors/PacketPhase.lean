import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PacketKernel

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

def phasePoints (L H : Finset ℤ) (a : ℤ) (S : Finset FactorRow) :=
  (S ×ˢ H ×ˢ H).filter fun p => phase a p.1 p.2 ∈ L

theorem phase_points_bound {L H : Finset ℤ} {a : ℤ} {S : Finset FactorRow}
    {w : Weight} (hw : Bounded S H w) {g : Kernel} {D : ℝ}
    (hd : ∀ b ∈ S, ∀ h ∈ H ×ˢ H, phase a b h ∈ L → ‖g (phase a b h) b.st‖ ≤ D) :
    ‖phaseSum S H L a w g‖ ≤ ((phasePoints L H a S).card:ℝ)*D := by
  have he : phaseSum S H L a w g =
      ∑ p ∈ phasePoints L H a S, w p.1 p.2 * g (phase a p.1 p.2) p.1.st := by
    simp only [phasePoints,phaseSum,sum_filter,sum_product]
  rw [he,← nsmul_eq_mul,← sum_const]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  rintro ⟨b,h⟩ hp
  obtain ⟨hh,hl⟩ := mem_filter.mp hp
  obtain ⟨hb,hh'⟩ := mem_product.mp hh
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hw b hb h hh')).trans (hd b hb h hh' hl)

theorem packet_phase {t : ℝ} (ht : 0 < t) (a : ℤ) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ x : ℝ in atTop, ∀ {n q r : ℝ} {H V : Finset ℤ} {T : Family} {w : Weight},
      0 ≤ q → 1/2-t ≤ q+r → FouvryRange n q r t → Reduced T V →
      LocalRanges T V (x^n) (x^q) →
      (V.card:ℝ) ≤ 4*x^q → (0:ℤ) ∉ H →
      (∀ h ∈ H, (h.natAbs:ℝ) ≤ x^q*(x^r)^2*x^n*(Real.log x)^5/x) →
      Regular T V (positives (2*x^n)) (signed (x^n/x^q)) ⌊x⌋₊ → Bounded (rows V T) H w →
      ∀ L : Finset ℤ, (0:ℤ) ∉ L →
      ‖phaseSum (rows V T) H L a w (smoothKernel (x^r))‖ ≤
        ((phasePoints L H a (rows V T)).card:ℝ)*(A*x^t*(x^r*√(x^r)*x^n)) := by
  obtain ⟨A,hA,h⟩ := packet_kernel_bound (by positivity : 0 < t/6)
  refine ⟨A,hA,?_⟩
  filter_upwards [physical_ranges ht,log_window (a := a) ht,
    eventually_ge_atTop (36:ℝ),eventually_ge_atTop (a.natAbs:ℝ)] with x hp hlog hx hax
  intro n q r H V T w hq hqr hf hr hl hv hz hcut hreg hw L hL
  have hx' : 0 < x := by linarith
  have hx₁ : 1 ≤ x := by linarith
  have hn : 0 ≤ n := by linarith [hf.short]
  have hN := one_le_rpow hx₁ hn
  have hR := one_le_rpow hx₁ (by linarith [(critical_exponents hf hq hqr).1] : 0 ≤ r)
  have hu : x^r ≤ x := (rpow_le_rpow_of_exponent_le hx₁
    (show r ≤ 1 by linarith [hf.empty])).trans (rpow_one x).le
  have hwin : Window (rows V T) H a x (x^n) (x^q) (x^r) (x^t) :=
    hl.window hx' hN (by positivity) (by positivity) (one_le_rpow hx₁ ht.le)
      (fun z hm => hlog (by positivity) (by positivity) z (hcut z hm))
  have hX : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by push_cast; linarith)
  obtain ⟨_,_,_,hh⟩ := hp hq hf hr hl hv hz hcut
  have hm : (6*x^n*√(x^r))^2 ≤ x^6 := by
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    have hn' : x^n ≤ x := by linarith [(power_height hf (by linarith : 4 ≤ x) hq hn).1]
    apply le_trans (b := (x*x)^2*x)
    · gcongr; linarith
    exact (le_of_eq (by ring : (x*x)^2*x = x^5)).trans (pow_le_pow_right₀ hx₁ (by decide))
  have he : (x^6)^(t/6) = x^t := by
    rw [← Real.rpow_natCast x 6,← Real.rpow_mul hx'.le]
    push_cast
    ring_nf
  apply phase_points_bound hw
  intro b hb y hy hmem
  have h₀ : phase a b y ≠ 0 := fun e => hL (e ▸ hmem)
  have hm' : phase a b y ∈ frequencies (rows V T) H a :=
    mem_erase.mpr ⟨h₀,mem_image.mpr ⟨(b,y),mem_product.mpr ⟨hb,hy⟩,rfl⟩⟩
  have h₁ : ((phase a b y).natAbs:ℝ) ≤ x^6 := by
    apply (Nat.cast_le.mpr (hreg.freq_height hX (Nat.le_floor hax) hh _ hm')).trans
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity) (Nat.floor_le hx'.le) _
  obtain ⟨h₂,h₃,_⟩ := hwin.rows b hb
  have h₄ : (b.st.2.natAbs:ℝ) ≤ (2*x^n)^2 := by
    simp only [st,Int.natAbs_mul,Nat.cast_mul,sq]
    gcongr
  have hg := (hreg.row_facts hb).1
  rw [← he]
  exact h b.st.1 hR hN (show 0 < b.st.2 from mul_pos hg.n hg.m) h₄ h₀ h₁ hm

end FactorRow
end MaynardReduction
