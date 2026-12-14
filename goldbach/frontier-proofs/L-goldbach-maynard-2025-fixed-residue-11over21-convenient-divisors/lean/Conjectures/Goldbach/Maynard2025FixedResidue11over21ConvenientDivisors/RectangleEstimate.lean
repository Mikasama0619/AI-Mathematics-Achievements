import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PositiveTiles

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

def RectangleEstimate (i : Block) (g : Kernel) (J : ℝ) : Prop :=
  ∀ b : Triple → ℂ, (∀ z ∈ rectangle i, ‖b z‖ ≤ 1) →
    ‖∑ z ∈ rectangle i, b z * g z.1 z.2‖^2 ≤ J * ∑ z ∈ rectangle i, ‖b z‖^2

theorem RectangleEstimate.mass_le {i : Block} {g : Kernel} {J : ℝ}
    (h : RectangleEstimate i g J) (hj : 0 ≤ J) : rectMass i g ≤ J := by
  let M := rectMass i g
  have hm : 0 ≤ M := by unfold M rectMass; positivity
  let t := 1+M
  have ht : 0 < t := by unfold t; positivity
  let b := fun z : Triple => star (g z.1 z.2) / (t : ℂ)
  have hn (z : Triple) : ‖b z‖ = ‖g z.1 z.2‖ / t := by
    simp only [b,norm_div,norm_star,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
  have hb : ∀ z ∈ rectangle i, ‖b z‖ ≤ 1 := by
    intro z hz
    rw [hn,div_le_one ht]
    have hh : ‖g z.1 z.2‖^2 ≤ M := single_le_sum
      (f := fun p : Triple => ‖g p.1 p.2‖^2) (fun _ _ => sq_nonneg _) hz
    unfold t
    nlinarith [sq_nonneg (‖g z.1 z.2‖-1)]
  have he : ∑ z ∈ rectangle i, b z * g z.1 z.2 = (M : ℂ) / t := by
    simp only [M,rectMass,b,div_mul_eq_mul_div,Complex.star_def,Complex.conj_mul',
      Complex.ofReal_sum,Complex.ofReal_pow,sum_div]
  have hs : ∑ z ∈ rectangle i, ‖b z‖^2 = M/t^2 := by
    simp only [M,rectMass,hn,div_pow,sum_div]
  have ha := h b hb
  rw [he,hs,norm_div,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_nonneg hm,abs_of_pos ht,div_pow,← mul_div_assoc] at ha
  have hh := (div_le_div_iff_of_pos_right (by positivity : 0 < t^2)).mp ha
  change M ≤ J
  nlinarith

noncomputable def tileCost (c d : ℝ) (i : Block) :=
  spectralSize c d (scale i.2.2.1) (scale i.2.2.2) (scale i.2.1)

theorem cost_nonneg {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (i : Block) :
    0 ≤ tileCost c d i := by unfold tileCost spectralSize scale; positivity

theorem eventually_room (K : ℝ) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ x : ℝ in atTop, 4096*K*x^(t/2) ≤ x^t := by
  have he := (tendsto_rpow_atTop (show 0 < t/2 by positivity)).eventually
    (eventually_ge_atTop (4096*K))
  filter_upwards [he,eventually_gt_atTop (0 : ℝ)] with x h hx
  calc
    _ ≤ x^(t/2)*x^(t/2) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = x^t := by rw [← Real.rpow_add hx,add_halves]

theorem rectangle_transfer {t K : ℝ} (ht : 0 < t) (hk : 0 ≤ K) :
    ∀ᶠ x : ℝ in atTop, ∀ {S : Finset FactorRow} {H C D : Finset ℤ}
      {G : ℤ → ℤ → ℝ} {a : ℤ} {N Q R c d : ℝ},
      Window S H a x N Q R (x^t) → (∀ b ∈ S, b.Admissible) →
      0 ≤ c → 0 ≤ d → c ≤ 2*R → d ≤ 2*R →
      let L := frequencies S H a
      let g := kloosterman C D (fun c d => G c d)
      ∀ i ∈ (support L S).image indexOf,
      RectangleEstimate i g (K*x^(t/2)*tileCost c d i) →
      tileMass L S g i ≤ (x^t)^2 * sizeBound x N R := by
  filter_upwards [eventually_room K ht] with x hroom
  intro S H C D G a N Q R c d w hg hc hd hc' hd' L g i hi h
  have hx := w.xpos
  have hr := w.rpos
  have hn := w.nmin
  have hj := cost_nonneg hc hd i
  have hsize : 0 ≤ sizeBound x N R := by unfold sizeBound; positivity
  have hspec := w.spectral (fun _ hb => (hg _ hb).good) hi hc hd hc' hd'
  apply (tile_le_rectangle (L := L) (notMem_erase _ _) hg i C D G).trans
  apply (h.mass_le (by positivity)).trans
  calc
    _ ≤ K*x^(t/2)*(4096*x^t*sizeBound x N R) :=
      mul_le_mul_of_nonneg_left hspec (by positivity)
    _ = (4096*K*x^(t/2))*(x^t*sizeBound x N R) := by ring
    _ ≤ x^t*(x^t*sizeBound x N R) :=
      mul_le_mul_of_nonneg_right hroom (by positivity)
    _ = _ := by ring

theorem log_window {a : ℤ} {t : ℝ} (ht : 0 < t) :
    ∀ᶠ x : ℝ in atTop, ∀ {N Q R : ℝ}, 0 ≤ Q → 0 ≤ N →
      ∀ h : ℤ, (h.natAbs : ℝ) ≤ Q*R^2*N*(Real.log x)^5/x →
        (a.natAbs : ℝ)*h.natAbs ≤ Q*R^2*N*x^t/x := by
  have h := (isLittleO_log_rpow_rpow_atTop (5 : ℝ) ht).bound
    (by positivity : 0 < ((a.natAbs : ℝ)+1)⁻¹)
  filter_upwards [h,eventually_gt_atTop (1 : ℝ)] with x he hx
  have hx' : 0 < x := by linarith
  have hp := Real.log_pos hx
  simp only [Real.norm_eq_abs,abs_of_pos (rpow_pos_of_pos hp _),
    abs_of_pos (rpow_pos_of_pos hx' _)] at he
  rw [show (5:ℝ) = ((5:ℕ):ℝ) by norm_num,Real.rpow_natCast] at he
  have hs := (le_inv_mul_iff₀ (by positivity : 0 < (a.natAbs : ℝ)+1)).mp he
  intro N Q R hq hn z hz
  calc
    _ ≤ (a.natAbs : ℝ)*(Q*R^2*N*(Real.log x)^5/x) :=
      mul_le_mul_of_nonneg_left hz (by positivity)
    _ = Q*R^2*N*((a.natAbs : ℝ)*(Real.log x)^5)/x := by ring
    _ ≤ _ := by
      have hle : (a.natAbs : ℝ)*(Real.log x)^5 ≤ x^t :=
        le_trans (by gcongr; linarith) hs
      gcongr

end FactorRow
end MaynardReduction
