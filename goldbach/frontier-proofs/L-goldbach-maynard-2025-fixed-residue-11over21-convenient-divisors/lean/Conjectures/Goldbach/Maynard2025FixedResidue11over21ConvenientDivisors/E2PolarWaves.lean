import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.E2PolarArithmetic
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.E2Rational

/-
Section 18. Restricted adaptation of Goldbach 10ed3398bc0117481174ea2782e043bb1e15d31a
(Meredith2328), with Erdos287 vendor arguments from
github.com/Galuisss/erdos-287-lean at 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef,
Apache-2.0, see LICENSE. The polar short double column, under local namespaces.
No project leaf theorem, no unrelated analytic dependency.
-/

-- Concentration for the doubled h-packet, extracted from VendorSwitchAdditive.
-- Reuse the first column Fourier trace instead of importing it twice.
namespace MaynardReduction.TripleSpectrum.Raised
noncomputable section

def polarTwistCost (ξ : ℂ) : ℝ := (1 + |ξ.re|)^3 * (1 + |ξ.im|)^3
theorem one_le_twist (ξ : ℂ) : 1 ≤ polarTwistCost ξ :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _)))
    (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _)))

end
end MaynardReduction.TripleSpectrum.Raised

section PartAdditivePhase

namespace MaynardReduction.TripleSpectrum.Raised.Additive

open Finset
open scoped ComplexConjugate

noncomputable section

theorem phase_orthogonal {D : ℕ} (hD : 0 < D) {m : ℤ} (hm : |(m : ℝ)| < D) :
    (∑ k ∈ range D, phase (k * (m / (D : ℝ)))) =
      if m = 0 then (D : ℂ) else 0 := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  split_ifs with he
  · subst m
    simp
  have hδ : δ (m / (D : ℝ)) ≠ 0 := by
    intro hz
    have hz' := sub_eq_zero.mp (abs_eq_zero.mp hz)
    have hr : |((round (m / (D : ℝ)) : ℤ) : ℝ)| < 1 := by
      rw [← hz', abs_div, abs_of_pos hD']
      exact (div_lt_one hD').mpr hm
    have hr' : |round (m / (D : ℝ))| < 1 := by exact_mod_cast hr
    have hr0 : round (m / (D : ℝ)) = 0 := by
      obtain ⟨h1, h2⟩ := abs_lt.mp hr'
      omega
    rw [hr0, Int.cast_zero] at hz'
    exact he (Int.cast_eq_zero.mp ((div_eq_zero_iff.mp hz').resolve_right hD'.ne'))
  simp_rw [phase_nat_mul]
  apply (mul_eq_zero.mp (show (∑ k ∈ range D, phase (m / (D : ℝ)) ^ k) *
      (phase (m / (D : ℝ)) - 1) = 0 by
    rw [geom_sum_mul, ← phase_nat_mul, mul_div_cancel₀ _ hD'.ne', phase_int, sub_self])).resolve_right
  exact sub_ne_zero.mpr (phase_ne_one hδ)

end

end MaynardReduction.TripleSpectrum.Raised.Additive

end PartAdditivePhase

section PartAdditiveDifference

namespace MaynardReduction.TripleSpectrum.Raised.Additive

open Finset
open scoped ContDiff

noncomputable section

def intBox (R : ℝ) : Finset ℤ := Icc ⌈-R⌉ ⌊R⌋

theorem mem_intBox {R : ℝ} {n : ℤ} : n ∈ intBox R ↔ |(n : ℝ)| ≤ R := by
  simp only [intBox, mem_Icc, Int.ceil_le, Int.le_floor, abs_le]

theorem card_intBox {R : ℝ} (hR : 0 ≤ R) : ((intBox R).card : ℝ) ≤ 2 * R + 1 := by
  have ha : ⌈-R⌉ ≤ 0 := Int.ceil_nonpos.mpr (by linarith)
  have hb := Int.floor_nonneg.mpr hR
  rw [intBox, Int.card_Icc, ← Int.cast_natCast (R := ℝ),
    Int.toNat_of_nonneg (show 0 ≤ ⌊R⌋ + 1 - ⌈-R⌉ by omega)]
  push_cast
  linarith [Int.floor_le R, Int.le_ceil (-R)]

def windowSum (s : Finset ℤ) (f : ℝ → ℂ) (P β : ℝ) : ℂ :=
  ∑ n ∈ s, f (n / P) * phase (n * β)

theorem iter_difference_le {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    {N : ℕ} {B : ℝ} (hB : ∀ x, ‖iteratedDeriv N f x‖ ≤ B)
    {q : ℝ} (hq : 0 ≤ q) (x : ℝ) :
    ‖(fwdDiff q)^[N] f x‖ ≤ B * q ^ N := by
  induction N generalizing f B with
  | zero => simpa only [Function.iterate_zero_apply, pow_zero, mul_one, iteratedDeriv_zero] using hB x
  | succ n ih =>
    have hshift : ContDiff ℝ ∞ (fun y => f (y + q)) :=
      hf.comp (contDiff_id.add contDiff_const)
    have hd : ContDiff ℝ ∞ (fwdDiff q f) := hshift.sub hf
    have hC (y : ℝ) : ‖iteratedDeriv n (fwdDiff q f) y‖ ≤ B * q := by
      have hh := Convex.norm_image_sub_le_of_norm_deriv_le (f := iteratedDeriv n f)
        (fun z _ => (hf.differentiable_iteratedDeriv n (by exact_mod_cast ENat.natCast_lt_top n)) z)
        (fun z _ => by rw [← iteratedDeriv_succ]; exact hB z)
        convex_univ (Set.mem_univ y) (Set.mem_univ (y + q))
      simp only [add_sub_cancel_left, Real.norm_eq_abs, abs_of_nonneg hq] at hh
      change ‖iteratedDeriv n (fun z => f (z + q) - f z) y‖ ≤ B * q
      rw [iteratedDeriv_fun_sub (n := n)
        (hshift.contDiffAt.of_le (by simp)) (hf.contDiffAt.of_le (by simp)),
        iteratedDeriv_comp_add_const]
      exact hh
    rw [Function.iterate_succ_apply]
    exact (ih hd hC).trans_eq (by rw [pow_succ]; ring)

theorem diff_support {P A : ℝ} (hP : 0 < P) {f : ℝ → ℂ}
    (hf : ∀ x : ℝ, A < |x| → f x = 0) (N : ℕ) (m : ℤ)
    (hm : m ∉ intBox (A * P + N)) :
    (fwdDiff P⁻¹)^[N] f ((m : ℝ) / P) = 0 := by
  rw [fwdDiff_iter_eq_sum_shift]
  apply sum_eq_zero
  intro j hj
  have hjN : (j : ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hj)
  have hlt := lt_of_not_ge (mt mem_intBox.mpr hm)
  have hx : A < |(m : ℝ) / P + j • P⁻¹| := by
    rw [nsmul_eq_mul, ← div_eq_mul_inv, ← add_div, abs_div, abs_of_pos hP, lt_div_iff₀ hP]
    have hb := abs_sub ((m : ℝ) + j) (j : ℝ)
    rw [add_sub_cancel_right, Nat.abs_cast] at hb
    linarith
  rw [hf _ hx, smul_zero]

theorem diff_hasSum {P β : ℝ} {f : ℝ → ℂ} {z : ℂ}
    (hf : HasSum (fun n : ℤ => f (n / P) * phase (n * β)) z) (N : ℕ) :
    HasSum (fun n : ℤ => (fwdDiff P⁻¹)^[N] f (n / P) * phase (n * β))
      ((phase (-β) - 1) ^ N * z) := by
  induction N with
  | zero => simpa
  | succ n ih =>
    have hs := ((Equiv.addRight (1 : ℤ)).hasSum_iff.mpr ih).mul_left (phase (-β))
    convert hs.sub ih using 1
    · funext m
      rw [Function.iterate_succ_apply']
      simp only [fwdDiff, Function.comp_apply, Equiv.coe_addRight, Int.cast_add, Int.cast_one]
      rw [add_div, one_div, sub_mul]
      congr 1
      rw [mul_left_comm, ← phase_add]
      ring_nf
    · rw [pow_succ]
      ring

theorem diff_sum_bound {P A B β : ℝ} {s : Finset ℤ} {f : ℝ → ℂ} {N : ℕ}
    (hP : 0 < P) (hA : 0 ≤ A) (hB : 0 ≤ B) (hf : ContDiff ℝ ∞ f)
    (hs : ∀ n : ℤ, n ∉ s → f (n / P) = 0)
    (hSupp : ∀ x : ℝ, A < |x| → f x = 0)
    (hDer : ∀ x, ‖iteratedDeriv N f x‖ ≤ B) :
    ‖phase (-β) - 1‖ ^ N * ‖windowSum s f P β‖ ≤
      (2 * (A * P + N) + 1) * (B * (P⁻¹) ^ N) := by
  let S := intBox (A * P + N)
  let F := fun n : ℤ => (fwdDiff P⁻¹)^[N] f (n / P) * phase (n * β)
  have hu : HasSum (fun n : ℤ => f (n / P) * phase (n * β)) (windowSum s f P β) :=
    hasSum_sum_of_ne_finset_zero (fun n hn => by rw [hs _ hn, zero_mul])
  have hv : HasSum F (∑ n ∈ S, F n) :=
    hasSum_sum_of_ne_finset_zero (fun n hn => by
      dsimp only [F]
      rw [diff_support hP hSupp N _ hn, zero_mul])
  have he := (diff_hasSum hu N).unique hv
  rw [← norm_pow, ← norm_mul, he]
  apply (norm_sum_le_of_le S (n := fun _ => B * P⁻¹ ^ N) ?_).trans
  · rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (card_intBox (by positivity)) (by positivity)
  · intro n _
    dsimp only [F]
    rw [norm_mul, norm_phase, mul_one]
    exact iter_difference_le hf hDer (by positivity) _

end

end MaynardReduction.TripleSpectrum.Raised.Additive

end PartAdditiveDifference

section PartAdditiveWindow

namespace MaynardReduction.TripleSpectrum.Raised.Additive

open Finset
open scoped ContDiff

noncomputable section

structure SmoothBand (N : ℕ) (A B V : ℝ) (f : ℝ → ℂ) : Prop where
  radius : 1 ≤ A
  bound : 0 ≤ B
  width : 1 ≤ V
  smooth : ContDiff ℝ ∞ f
  support : ∀ x : ℝ, A < |x| → f x = 0
  size : ∀ x, ‖f x‖ ≤ B
  derivative : ∀ x, ‖iteratedDeriv N f x‖ ≤ B * V ^ N

def WindowBound (N : ℕ) (P C V : ℝ) (F : ℝ → ℂ) : Prop :=
  ∀ β : ℝ, (1 + P * δ β / V) ^ N * ‖F β‖ ≤ C * P

def windowCost (N : ℕ) (A B : ℝ) : ℝ :=
  2 ^ (N - 1) * (2 * ((2 * N + 3) * A) * B)

theorem windowCost_nonneg {N : ℕ} {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) :
    0 ≤ windowCost N A B := by unfold windowCost; positivity

theorem SmoothBand.window_bound {N : ℕ} {A B V P : ℝ} {s : Finset ℤ}
    {f : ℝ → ℂ} (hf : SmoothBand N A B V f)
    (hP : 0 < P) (hAP : 1 ≤ A * P) (hs : ∀ n : ℤ, n ∉ s → f (n / P) = 0) :
    WindowBound N P (windowCost N A B) V (windowSum s f P) := by
  intro β
  have hA : 0 ≤ A := zero_le_one.trans hf.radius
  have hB := hf.bound
  have hd := δ_nonneg β
  have hv := zero_lt_one.trans_le hf.width
  have hN : (0 : ℝ) ≤ N := by positivity
  have hsize : ‖windowSum s f P β‖ ≤ (2 * (A * P + N) + 1) * B := by
    have h0 := diff_sum_bound (N := 0) (β := β) hP hA hB hf.smooth hs hf.support
      (fun x => by simpa only [iteratedDeriv_zero] using hf.size x)
    simp only [pow_zero, one_mul, Nat.cast_zero, add_zero, mul_one] at h0
    refine h0.trans (mul_le_mul_of_nonneg_right ?_ hB)
    linarith
  have hosc : (P * δ β / V) ^ N * ‖windowSum s f P β‖ ≤ (2 * (A * P + N) + 1) * B := by
    have hδ : δ β ≤ ‖phase (-β) - 1‖ := by
      have hx := phase_lower (-β)
      rw [δ_neg] at hx
      linarith
    have hdiff := diff_sum_bound (β := β) hP hA (by positivity : 0 ≤ B * V ^ N) hf.smooth hs hf.support hf.derivative
    calc
      _ = (P / V) ^ N * (δ β ^ N * ‖windowSum s f P β‖) := by
        rw [mul_div_right_comm, mul_pow, mul_assoc]
      _ ≤ (P / V) ^ N * (‖phase (-β) - 1‖ ^ N * ‖windowSum s f P β‖) := by gcongr
      _ ≤ (P / V) ^ N * ((2 * (A * P + N) + 1) * (B * V ^ N * (P⁻¹) ^ N)) :=
        mul_le_mul_of_nonneg_left hdiff (by positivity)
      _ = _ := by rw [inv_pow, div_pow]; field_simp
  have hrad : 2 * (A * P + N) + 1 ≤ (2 * N + 3) * A * P := by
    nlinarith [mul_le_mul_of_nonneg_left hAP hN]
  calc
    _ ≤ 2 ^ (N - 1) * (1 ^ N + (P * δ β / V) ^ N) * ‖windowSum s f P β‖ :=
      mul_le_mul_of_nonneg_right (add_pow_le zero_le_one (by positivity) N) (norm_nonneg _)
    _ = 2 ^ (N - 1) * (‖windowSum s f P β‖ + (P * δ β / V) ^ N * ‖windowSum s f P β‖) := by
      rw [mul_assoc, add_mul, one_pow, one_mul]
    _ ≤ 2 ^ (N - 1) * ((2 * (A * P + N) + 1) * B + (2 * (A * P + N) + 1) * B) :=
      mul_le_mul_of_nonneg_left (add_le_add hsize hosc) (by positivity)
    _ ≤ 2 ^ (N - 1) * (((2 * N + 3) * A * P) * B + ((2 * N + 3) * A * P) * B) := by gcongr
    _ = _ := by unfold windowCost; ring

theorem SmoothBand.box_bound {N : ℕ} {A B V P : ℝ} {f : ℝ → ℂ}
    (hf : SmoothBand N A B V f) (hP : 0 < P) (hAP : 1 ≤ A * P) :
    WindowBound N P (windowCost N A B) V (windowSum (intBox (A * P)) f P) := by
  refine hf.window_bound hP hAP ?_
  intro n hn
  apply hf.support
  rw [abs_div, abs_of_pos hP, lt_div_iff₀ hP]
  exact lt_of_not_ge (mt mem_intBox.mpr hn)

end

end MaynardReduction.TripleSpectrum.Raised.Additive

end PartAdditiveWindow

section PartAdditiveDFT

namespace MaynardReduction.TripleSpectrum.Raised.Additive

open Finset

noncomputable section

def step (u v : ℕ) (h k : ℤ) : ℤ := (u : ℤ) * h - (v : ℤ) * k

def packet (s t : Finset ℤ) (u v : ℕ) (H α β : ℝ) (φ ψ : ℝ → ℂ) (m : ℤ) : ℂ :=
  ∑ h ∈ s, ∑ k ∈ t, if step u v h k = m then
    (φ (h / H) * phase (h * α)) * (ψ (k / H) * phase (k * β)) else 0

def packetSum (s t J : Finset ℤ) (u v : ℕ) (H P α β : ℝ)
    (φ ψ W : ℝ → ℂ) (b : ℝ) : ℂ :=
  ∑ m ∈ J, packet s t u v H α β φ ψ m * (W (m / P) * phase (m * b))

def Fits (s t J : Finset ℤ) (u v D : ℕ) : Prop :=
  ∀ h ∈ s, ∀ k ∈ t, ∀ m ∈ J, |((m - step u v h k : ℤ) : ℝ)| < D

theorem packet_expansion {s t : Finset ℤ} {u v D : ℕ} (H α β : ℝ)
    (φ ψ : ℝ → ℂ) (m : ℤ) (hD : 0 < D)
    (hfit : ∀ h ∈ s, ∀ k ∈ t, |((m - step u v h k : ℤ) : ℝ)| < D) :
    (D : ℂ) * packet s t u v H α β φ ψ m =
      ∑ j ∈ range D,
        windowSum s φ H (α - u * ((j : ℝ) / D)) *
        windowSum t ψ H (β + v * ((j : ℝ) / D)) * phase (m * ((j : ℝ) / D)) := by
  unfold packet windowSum
  simp only [mul_sum, sum_mul]
  conv_rhs =>
    rw [sum_comm]
    arg 2
    ext h
    rw [sum_comm]
  rw [sum_comm (s := s)]
  apply sum_congr rfl
  intro k hk
  apply sum_congr rfl
  intro h hh
  let Z := φ (h / H) * phase (h * α) * (ψ (k / H) * phase (k * β))
  calc
    _ = Z * ∑ j ∈ range D, phase (j * ((m - step u v h k : ℤ) / (D : ℝ))) := by
      rw [phase_orthogonal hD (hfit _ hh _ hk)]
      simp only [sub_eq_zero, eq_comm (a := m)]
      by_cases he : step u v h k = m <;> simp [he, Z, mul_comm]
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      have he : h * (α - u * ((j : ℝ) / D)) + k * (β + v * ((j : ℝ) / D)) +
          m * ((j : ℝ) / D) = h * α + k * β + j * ((m - step u v h k : ℤ) / (D : ℝ)) := by
        unfold step
        push_cast
        ring
      have hp := congrArg phase he
      simp only [phase_add] at hp
      dsimp [Z]
      linear_combination -(φ (h / H) * ψ (k / H)) * hp

theorem packetSum_expansion {s t J : Finset ℤ} {u v D : ℕ} (H P α β : ℝ)
    (φ ψ W : ℝ → ℂ) (b : ℝ) (hD : 0 < D) (hfit : Fits s t J u v D) :
    (D : ℂ) * packetSum s t J u v H P α β φ ψ W b =
      ∑ j ∈ range D,
        windowSum s φ H (α - u * ((j : ℝ) / D)) *
        windowSum t ψ H (β + v * ((j : ℝ) / D)) *
        windowSum J W P (b + (j : ℝ) / D) := by
  rw [packetSum, mul_sum]
  conv_rhs =>
    arg 2
    ext j
    arg 2
    unfold windowSum
  conv_rhs =>
    arg 2
    ext j
    rw [mul_sum]
  rw [sum_comm (s := range D)]
  apply sum_congr rfl
  intro m hm
  rw [← mul_assoc, packet_expansion _ _ _ _ _ _ hD (fun h hh k hk => hfit h hh k hk _ hm), sum_mul]
  apply sum_congr rfl
  intro j _
  rw [mul_add, phase_add]
  ring

theorem packetSum_congr {s t J : Finset ℤ} {u v : ℕ} {H P α β b : ℝ}
    {φ ψ W W' : ℝ → ℂ}
    (he : ∀ m ∈ J, W (m / P) = W' (m / P)) :
    packetSum s t J u v H P α β φ ψ W b = packetSum s t J u v H P α β φ ψ W' b := by
  apply sum_congr rfl
  intro m hm
  rw [he _ hm]

end

end MaynardReduction.TripleSpectrum.Raised.Additive

end PartAdditiveDFT

section PartAdditiveGrid

namespace MaynardReduction.TripleSpectrum.Raised.Additive

open Finset

noncomputable section

def invSquare (x : ℝ) : ℝ := 1 / (1 + x) ^ 2

theorem invSquare_nonneg (x : ℝ) : 0 ≤ invSquare x := by unfold invSquare; positivity

private theorem invSquare_range (N : ℕ) {t : ℝ} (ht : 0 < t) :
    ∑ i ∈ range N, invSquare (t * i) ≤ 1 + 1 / t := by
  let F := fun i : ℕ => 1 / (1 + t * i)
  have hf : 0 ≤ F N := by dsimp only [F]; positivity
  calc
    _ ≤ ∑ i ∈ range N, (1 + 1 / t) * (F i - F (i + 1)) := by
      apply sum_le_sum
      intro i _
      dsimp only [invSquare, F]
      push_cast
      have hi : 0 ≤ (i : ℝ) := by positivity
      field_simp
      nlinarith [mul_nonneg (sq_nonneg t) hi]
    _ = (1 + 1 / t) * (1 - F N) := by
      rw [← mul_sum, sum_range_sub']
      simp [F]
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (by linarith)

private theorem invSquare_int_bound {s : Finset ℤ} {N : ℕ}
    (hs : ∀ x ∈ s, x.natAbs ≤ N) {t : ℝ} (ht : 0 < t) :
    ∑ i ∈ s, invSquare (t * |(i : ℝ)|) ≤ 2 * (1 + 1 / t) := by
  let p := fun i : ℕ => (i : ℤ)
  let m := fun i : ℕ => -(i : ℤ)
  let R := range (N + 1)
  let f := fun i : ℤ => invSquare (t * |(i : ℝ)|)
  have he : s ⊆ R.image p ∪ R.image m := by
    intro x hx
    have h := hs x hx
    have hm : x.natAbs ∈ R := mem_range.mpr (Nat.lt_succ_of_le h)
    apply mem_union.mpr
    rcases le_total 0 x with h0 | h0
    · exact Or.inl (mem_image.mpr ⟨_, hm, by simp [p, abs_of_nonneg h0]⟩)
    · exact Or.inr (mem_image.mpr ⟨_, hm, by simp [m, abs_of_nonpos h0]⟩)
  have hp : ∑ x ∈ R.image p, f x ≤ 1 + 1 / t := by
    rw [sum_image (by intro a _ b _ h; simpa [p] using h : Set.InjOn p (↑R : Set ℕ))]
    simpa [f, p, R] using invSquare_range (N + 1) ht
  have hm : ∑ x ∈ R.image m, f x ≤ 1 + 1 / t := by
    rw [sum_image (by intro a _ b _ h; simpa [m] using h : Set.InjOn m (↑R : Set ℕ))]
    simpa [f, m, R] using invSquare_range (N + 1) ht
  refine (sum_le_sum_of_subset_of_nonneg he (fun _ _ _ => invSquare_nonneg _)).trans ?_
  have hz : 0 ≤ ∑ x ∈ R.image p ∩ R.image m, f x :=
    sum_nonneg (fun _ _ => invSquare_nonneg _)
  have heq := add_le_add hp hm
  rw [← sum_union_inter] at heq
  change ∑ x ∈ R.image p ∪ R.image m, f x ≤ _
  linarith

theorem grid_sum {M : ℕ} (hM : 0 < M) {T : ℝ} (hT : 0 < T) (α : ℝ) :
    ∑ n ∈ range M, invSquare (T * δ (α + n / (M : ℝ))) ≤ 16 * (1 + M / T) := by
  let r := fun n : ℕ => (n : ℤ) + round (M * α) - (M : ℤ) * round (α + n / (M : ℝ))
  have hi : Set.InjOn r (↑(range M) : Set ℕ) := by
    intro a ha b hb he
    have he' : (a : ZMod M) = (b : ZMod M) := by
      have hz := congrArg (fun z : ℤ => (z : ZMod M)) he
      simpa [r] using hz
    have hz := congrArg ZMod.val he'
    rwa [ZMod.val_natCast_of_lt (mem_range.mp ha), ZMod.val_natCast_of_lt (mem_range.mp hb)] at hz
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hr (n : ℕ) : |(r n : ℝ)| ≤ M * δ (α + n / (M : ℝ)) + 1 / 2 := by
    have he : (r n : ℝ) = M * (α + n / (M : ℝ) - round (α + n / (M : ℝ))) -
        ((M : ℝ) * α - round (M * α)) := by
      dsimp only [r]
      push_cast
      field_simp
      ring
    rw [he]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos hM']
    exact add_le_add le_rfl (abs_sub_round _)
  have hs (x : ℤ) (hx : x ∈ (range M).image r) : x.natAbs ≤ M := by
    obtain ⟨n, _, rfl⟩ := mem_image.mp hx
    have hb : |(r n : ℝ)| ≤ M := by
      nlinarith [hr n, mul_le_mul_of_nonneg_left (δ_le_half (α + n / (M : ℝ))) hM'.le]
    rw [← Int.cast_abs] at hb
    have hh : |r n| ≤ (M : ℤ) := by exact_mod_cast hb
    exact_mod_cast (show ((r n).natAbs : ℤ) ≤ M by rwa [Int.natCast_natAbs])
  let t := T / (M + T)
  have ht : 0 < t := by dsimp only [t]; positivity
  have ht1 : t ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have htm : t * M ≤ T := by
    unfold t
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hn (n : ℕ) : invSquare (T * δ (α + n / (M : ℝ))) ≤ 4 * invSquare (t * |(r n : ℝ)|) := by
    have hd := δ_nonneg (α + n / (M : ℝ))
    have hh : 1 + t * |(r n : ℝ)| ≤ 2 * (1 + T * δ (α + n / (M : ℝ))) := by
      nlinarith [mul_le_mul_of_nonneg_left (hr n) ht.le, mul_le_mul_of_nonneg_right htm hd,
        mul_nonneg hT.le hd]
    have hp := pow_le_pow_left₀ (by positivity) hh 2
    unfold invSquare
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  calc
    _ ≤ ∑ n ∈ range M, 4 * invSquare (t * |(r n : ℝ)|) := sum_le_sum fun n _ => hn n
    _ = 4 * ∑ x ∈ (range M).image r, invSquare (t * |(x : ℝ)|) := by
      rw [← mul_sum, sum_image hi]
    _ ≤ 4 * (2 * (1 + 1 / t)) := by
      exact mul_le_mul_of_nonneg_left (invSquare_int_bound hs ht) (by norm_num)
    _ ≤ _ := by
      have he : 1 / t = 1 + M / T := by unfold t; field_simp; ring
      rw [he]
      linarith [div_pos hM' hT]

end

end MaynardReduction.TripleSpectrum.Raised.Additive

end PartAdditiveGrid

section PartAdditivePeriod

namespace MaynardReduction.TripleSpectrum.Raised.Additive

open Finset

noncomputable section

theorem period_sum {K : ℕ} (hK : 0 < K) (u : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ range (u * K), f k = ∑ r ∈ range K, ∑ z ∈ range u, f (r + K * z) := by
  let F : ℕ × ℕ → ℝ := fun p => f (p.1 + K * p.2)
  rw [← sum_product (range K) (range u) F]
  apply sum_bij' (fun k _ => (k % K, k / K)) (fun p _ => p.1 + K * p.2)
  · intro k hk
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hK),
      mem_range.mpr ((Nat.div_lt_iff_lt_mul hK).mpr (mem_range.mp hk))⟩
  · rintro ⟨r, z⟩ hp
    obtain ⟨hr, hz⟩ := mem_product.mp hp
    change r + K * z ∈ range (u * K)
    rw [mem_range]
    have hh := Nat.mul_le_mul_left K (Nat.succ_le_of_lt (mem_range.mp hz))
    have hr' : r < K := mem_range.mp hr
    dsimp only at hh
    rw [Nat.mul_succ] at hh
    rw [mul_comm u K]
    omega
  · intro k _
    exact Nat.mod_add_div _ _
  · rintro ⟨r, z⟩ hp
    have hr : r < K := mem_range.mp (mem_product.mp hp).1
    change ((r + K * z) % K, (r + K * z) / K) = (r, z)
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr, Nat.add_mul_div_left _ _ hK,
      Nat.div_eq_of_lt hr, zero_add]
  · intro k _
    change f k = f (k % K + K * (k / K))
    rw [Nat.mod_add_div]

theorem frequency_grid {u K : ℕ} (hu : 0 < u) (hK : 0 < K)
    {H P V : ℝ} (hH : 0 < H) (hP : 0 < P) (hV : 0 < V) (α b : ℝ) :
    (∑ k ∈ range (u * K),
      invSquare (H * δ (α - u * (k / ((u * K : ℕ) : ℝ)))) *
      invSquare (P * δ (b + k / ((u * K : ℕ) : ℝ)) / V)) ≤
      16 * (1 + K / H) * (16 * (1 + u / (P / V))) := by
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have hk' : (0 : ℝ) < K := by exact_mod_cast hK
  rw [period_sum hK]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (grid_sum hK hH (-α)) (by positivity))
  rw [sum_mul]
  apply sum_le_sum
  intro r _
  let X := b + r / ((u * K : ℕ) : ℝ)
  let Y := H * δ (-α + r / (K : ℝ))
  calc
    _ = invSquare Y * ∑ z ∈ range u, invSquare (P / V * δ (X + z / (u : ℝ))) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro z _
      have ha : α - u * (((r + K * z : ℕ) : ℝ) / ((u * K : ℕ) : ℝ)) =
          -(-α + r / (K : ℝ)) - (z : ℤ) := by
        push_cast
        field_simp
        ring
      have hb : b + ((r + K * z : ℕ) : ℝ) / ((u * K : ℕ) : ℝ) = X + z / (u : ℝ) := by
        dsimp only [X]
        push_cast
        field_simp
        ring
      rw [ha, hb, δ_sub_int, δ_neg, mul_div_right_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (grid_sum hu (div_pos hP hV) X) (invSquare_nonneg _)

end

end MaynardReduction.TripleSpectrum.Raised.Additive

end PartAdditivePeriod

section PartAdditiveConcentration

namespace MaynardReduction.TripleSpectrum.Raised.Additive

open Finset

noncomputable section

private theorem triple_estimate {X Y Z U V W R x y z : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hR : 0 ≤ R)
    (hX : 1 ≤ X) (hY : 1 ≤ Y) (hZ : 1 ≤ Z)
    (h : R ≤ X * Y * Z)
    (hu : X ^ 10 * x ≤ U) (hv : Y ^ 10 * y ≤ V) (hw : Z ^ 10 * z ≤ W) :
    R ^ 8 * (x * y * z) ≤ U * V * W * (1 / X ^ 2 * (1 / Z ^ 2)) := by
  have X0 : 0 < X := zero_lt_one.trans_le hX
  have Y0 : 0 < Y := zero_lt_one.trans_le hY
  have Z0 : 0 < Z := zero_lt_one.trans_le hZ
  have U0 : 0 ≤ U := (by positivity : 0 ≤ X ^ 10 * x).trans hu
  rw [one_div, one_div, ← mul_inv, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc
    _ ≤ (X * Y * Z) ^ 8 * (x * y * z) * (X ^ 2 * Z ^ 2) := by gcongr
    _ = X ^ 10 * x * (Y ^ 8 * y) * (Z ^ 10 * z) := by ring
    _ ≤ _ := by
      have hh : Y ^ 8 * y ≤ V := le_trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hY (by decide : 8 ≤ 10)) hy) hv
      exact mul_le_mul (mul_le_mul hu hh (by positivity) U0) hw (by positivity)
        (mul_nonneg U0 ((by positivity : 0 ≤ Y ^ 10 * y).trans hv))

set_option maxHeartbeats 1600000 in

theorem concentration_raw {s t J : Finset ℤ} {u v K : ℕ} {H P V α β b C₁ C₂ C₃ : ℝ}
    {φ ψ W : ℝ → ℂ} (hu : 0 < u) (hK : 0 < K) (hH : 0 < H)
    (hP : 0 < P) (hV : 0 < V)
    (hc₁ : 0 ≤ C₁) (hc₂ : 0 ≤ C₂) (hc₃ : 0 ≤ C₃)
    (hφ : WindowBound 10 H C₁ 1 (windowSum s φ H))
    (hψ : WindowBound 10 H C₂ 1 (windowSum t ψ H))
    (hW : WindowBound 10 P C₃ V (windowSum J W P)) (hfit : Fits s t J u v (u * K)) :
    ∃ (θ R : ℝ), 1 ≤ R ∧ 1 + H * δ (α - u * θ) ≤ R ∧ 1 + H * δ (β + v * θ) ≤ R ∧
      P * δ (b + θ) ≤ V * R ∧
      (u : ℝ) * K * (R ^ 8 * ‖packetSum s t J u v H P α β φ ψ W b‖) ≤
        C₁ * H * (C₂ * H) * (C₃ * P) * (16 * (1 + K / H) * (16 * (1 + u / (P / V)))) := by
  let D := u * K
  let T := fun k : ℕ => (k : ℝ) / D
  let X := fun k : ℕ => 1 + H * δ (α - u * T k)
  let Y := fun k : ℕ => 1 + H * δ (β + v * T k)
  let Z := fun k : ℕ => 1 + P * δ (b + T k) / V
  let M := fun k : ℕ => X k * Y k * Z k
  let F := fun k : ℕ => windowSum s φ H (α - u * T k) *
    windowSum t ψ H (β + v * T k) * windowSum J W P (b + T k)
  have hX (k : ℕ) : 1 ≤ X k := le_add_of_nonneg_right (mul_nonneg hH.le (δ_nonneg _))
  have hY (k : ℕ) : 1 ≤ Y k := le_add_of_nonneg_right (mul_nonneg hH.le (δ_nonneg _))
  have hZ (k : ℕ) : 1 ≤ Z k :=
    le_add_of_nonneg_right (div_nonneg (mul_nonneg hP.le (δ_nonneg _)) hV.le)
  have hD : 0 < D := Nat.mul_pos hu hK
  obtain ⟨k, _, hk⟩ := exists_min_image (range D) M (nonempty_range_iff.mpr hD.ne')
  have hR : 1 ≤ M k := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (hX _) (hY _)) (hZ _)
  have hx : X k ≤ M k :=
    (le_mul_of_one_le_right (zero_le_one.trans (hX k)) (hY k)).trans
      (le_mul_of_one_le_right (zero_le_one.trans
        (one_le_mul_of_one_le_of_one_le (hX _) (hY _))) (hZ _))
  have hy : Y k ≤ M k :=
    (le_mul_of_one_le_left (zero_le_one.trans (hY k)) (hX k)).trans
      (le_mul_of_one_le_right (zero_le_one.trans
        (one_le_mul_of_one_le_of_one_le (hX _) (hY _))) (hZ _))
  have hz : Z k ≤ M k := le_mul_of_one_le_left (zero_le_one.trans (hZ _))
    (one_le_mul_of_one_le_of_one_le (hX _) (hY _))
  refine ⟨T k, M k, hR, hx, hy, ?_, ?_⟩
  · rw [mul_comm V, ← div_le_iff₀ hV]
    exact (le_add_of_nonneg_left zero_le_one).trans hz
  let L := C₁ * H * (C₂ * H) * (C₃ * P)
  let G := fun j : ℕ => invSquare (H * δ (α - u * T j)) *
    invSquare (P * δ (b + T j) / V)
  have hpoint (j : ℕ) (hj : j ∈ range D) : M k ^ 8 * ‖F j‖ ≤ L * G j := by
    dsimp only [F]
    rw [norm_mul, norm_mul]
    exact triple_estimate (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      (zero_le_one.trans hR) (hX j) (hY j) (hZ j) (hk j hj)
      (by simpa only [X, div_one] using hφ (α - u * T j))
      (by simpa only [Y, div_one] using hψ (β + v * T j)) (hW _)
  have he : (u : ℝ) * K * ‖packetSum s t J u v H P α β φ ψ W b‖ =
      ‖∑ j ∈ range D, F j‖ := by
    have he := congrArg (fun z : ℂ => ‖z‖) (packetSum_expansion H P α β φ ψ W b hD hfit)
    change ‖(D : ℂ) * packetSum s t J u v H P α β φ ψ W b‖ = ‖∑ j ∈ range D, F j‖ at he
    rw [norm_mul, Complex.norm_natCast, show (D : ℝ) = (u : ℝ) * K by exact Nat.cast_mul _ _] at he
    exact he
  calc
    _ = M k ^ 8 * ‖∑ j ∈ range D, F j‖ := by rw [← he, mul_left_comm]
    _ ≤ M k ^ 8 * ∑ j ∈ range D, ‖F j‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ L * ∑ j ∈ range D, G j := by
      rw [mul_sum, mul_sum]
      exact sum_le_sum hpoint
    _ ≤ _ := mul_le_mul_of_nonneg_left (frequency_grid hu hK hH hP hV α b)
      (by dsimp only [L]; positivity)

end

end MaynardReduction.TripleSpectrum.Raised.Additive

end PartAdditiveConcentration

section PartAdditiveCutoff

namespace MaynardReduction.TripleSpectrum.Raised.Additive

open Erdos287.KernelIntegrals Finset
open scoped ContDiff

noncomputable section

def χ (x : ℝ) : ℝ := averagedCutoff 11 (2 * x - 3) - averagedCutoff 11 (3 * x - 3)

theorem χ_zero_left {x : ℝ} (hx : x ≤ 1) : χ x = 0 := by
  rw [χ, averagedCutoff_eq_one (by linarith), averagedCutoff_eq_one (by linarith), sub_self]

theorem χ_zero_right {x : ℝ} (hx : 2 ≤ x) : χ x = 0 := by
  rw [χ, averagedCutoff_eq_zero (by linarith), averagedCutoff_eq_zero (by linarith), sub_self]

theorem χ_nonneg (x : ℝ) : 0 ≤ χ x := by
  rcases le_or_gt x 1 with h | h
  · rw [χ_zero_left h]
  exact sub_nonneg.mpr (averagedCutoff_antitone 11 (by linarith))

theorem χ_le_one (x : ℝ) : χ x ≤ 1 := by
  exact (sub_le_self _ (averagedCutoff_bounds 11 (3 * x - 3)).1).trans
    (averagedCutoff_bounds 11 (2 * x - 3)).2

theorem χ_tsupport : tsupport χ ⊆ Set.Icc (1 : ℝ) 2 := by
  refine closure_minimal ?_ isClosed_Icc
  intro x hx
  exact ⟨le_of_not_gt (fun h => hx (χ_zero_left h.le)),
    le_of_not_gt (fun h => hx (χ_zero_right h.le))⟩

theorem χ_smooth : ContDiff ℝ ∞ χ :=
  ((averagedCutoff_contDiff 11).comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).sub
    ((averagedCutoff_contDiff 11).comp ((contDiff_const.mul contDiff_id).sub contDiff_const))

theorem χ_telescopes (w : ℝ) (N : ℕ) :
    (∑ j ∈ range N, χ (w / ((3 : ℝ) / 2) ^ j)) =
      averagedCutoff 11 (3 * (w / ((3 : ℝ) / 2) ^ N) - 3) - averagedCutoff 11 (3 * w - 3) := by
  let f : ℕ → ℝ := fun j => averagedCutoff 11 (3 * (w / ((3 : ℝ) / 2) ^ j) - 3)
  have he (j : ℕ) : χ (w / ((3 : ℝ) / 2) ^ j) = f (j + 1) - f j := by
    dsimp only [χ, f]
    rw [pow_succ, ← div_div]
    congr 2
    ring
  simp_rw [he]
  rw [sum_range_sub]
  simp [f]

theorem χ_partition {w : ℝ} (hw : 2 ≤ w) {N : ℕ} (hN : w ≤ ((3 : ℝ) / 2) ^ N) :
    ∑ j ∈ range N, χ (w / ((3 : ℝ) / 2) ^ j) = 1 := by
  have hr : w / ((3 : ℝ) / 2) ^ N ≤ 1 := (div_le_one (by positivity)).mpr hN
  rw [χ_telescopes, averagedCutoff_eq_one (by linarith),
    averagedCutoff_eq_zero (by linarith), sub_zero]

private theorem affine_cutoff_bound {b : ℝ} (hb : |b| ≤ 3)
    {j : ℕ} (hj : j ≤ 12) (x : ℝ) :
    |iteratedDeriv j (fun t => averagedCutoff 11 (b * t - 3)) x| ≤ 144 ^ j := by
  have hs : ContDiff ℝ j (fun t => averagedCutoff 11 (t - 3)) :=
    ((averagedCutoff_contDiff 11).comp (contDiff_id.sub contDiff_const)).of_le (by simp)
  rw [iteratedDeriv_comp_const_mul hs b, iteratedDeriv_comp_sub_const, abs_mul, abs_pow]
  refine (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hb j)
    (averagedCutoff_derivative_bound 11 j hj _) (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [← mul_pow]
  norm_num

theorem χ_derivative_bound (j : ℕ) (hj : j ≤ 12) (x : ℝ) :
    |iteratedDeriv j χ x| ≤ 2 * 144 ^ j := by
  have hs (b : ℝ) : ContDiff ℝ j (fun t => averagedCutoff 11 (b * t - 3)) :=
    ((averagedCutoff_contDiff 11).comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).of_le
      (by simp)
  unfold χ
  rw [iteratedDeriv_fun_sub (hs 2).contDiffAt (hs 3).contDiffAt, two_mul]
  exact (abs_sub _ _).trans (add_le_add (affine_cutoff_bound (by norm_num) hj x)
    (affine_cutoff_bound (by norm_num) hj x))

end

end MaynardReduction.TripleSpectrum.Raised.Additive

end PartAdditiveCutoff

section PartAdditiveLogWindow

namespace MaynardReduction.TripleSpectrum.Raised.Additive

open Erdos287.PairPrimeMoment Finset
open scoped ContDiff

noncomputable section

def logWindow (τ x : ℝ) : ℂ := (χ x : ℂ) * physicalLogPhase τ x

theorem logWindow_nonzero {τ x : ℝ} (h : logWindow τ x ≠ 0) :
    1 < x ∧ x < 2 := by
  constructor
  · exact lt_of_not_ge fun hx => h (by simp [logWindow, χ_zero_left hx])
  · exact lt_of_not_ge fun hx => h (by simp [logWindow, χ_zero_right hx])

theorem logWindow_smooth (τ : ℝ) : ContDiff ℝ ∞ (logWindow τ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x = 0
  · have hh : logWindow τ =ᶠ[nhds x] (fun _ => (0 : ℂ)) := by
      filter_upwards [gt_mem_nhds (show x < 1 by rw [hx]; norm_num)] with y hy
      simp [logWindow, χ_zero_left hy.le]
    exact contDiffAt_const.congr_of_eventuallyEq hh
  · exact (Complex.ofRealCLM.contDiff.comp χ_smooth).contDiffAt.mul (physicalLogPhase_contDiffAt τ hx)

theorem logWindow_size (τ x : ℝ) : ‖logWindow τ x‖ ≤ 1 := by
  rw [logWindow, norm_mul, physicalLogPhase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (χ_nonneg x)]
  exact χ_le_one _

private theorem χ_complex_deriv (n : ℕ) :
    iteratedDeriv n (fun t => (χ t : ℂ)) = fun t => ((iteratedDeriv n χ t : ℝ) : ℂ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    simpa only [iteratedDeriv_succ] using
      ((χ_smooth.differentiable_iteratedDeriv n
        (by exact_mod_cast ENat.natCast_lt_top n) t).hasDerivAt.ofReal_comp).deriv

theorem logWindow_derivative_bound (τ : ℝ) (n : ℕ) (hn : n ≤ 12) (x : ℝ) :
    ‖iteratedDeriv n (logWindow τ) x‖ ≤ 2 * 168 ^ n * (1 + |τ|) ^ n := by
  by_cases hx : x < 1
  · have hh : logWindow τ =ᶠ[nhds x] (fun _ => (0 : ℂ)) := by
      filter_upwards [gt_mem_nhds hx] with y hy
      simp [logWindow, χ_zero_left hy.le]
    rw [hh.iteratedDeriv_eq n]
    simp only [iteratedDeriv_fun_const_zero, norm_zero]
    positivity
  have hhalf : 1 / 2 ≤ x := by linarith
  have hC : ContDiff ℝ ∞ (fun y => (χ y : ℂ)) := Complex.ofRealCLM.contDiff.comp χ_smooth
  change ‖iteratedDeriv n ((fun y => (χ y : ℂ)) * physicalLogPhase τ) x‖ ≤ _
  rw [iteratedDeriv_mul (hC.contDiffAt.of_le (by simp))
    ((physicalLogPhase_contDiffAt τ (by linarith)).of_le (by simp))]
  calc
    _ ≤ ∑ i ∈ range (n + 1), ‖(n.choose i : ℂ) *
        iteratedDeriv i (fun y => (χ y : ℂ)) x *
        iteratedDeriv (n - i) (physicalLogPhase τ) x‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ range (n + 1), (n.choose i : ℝ) * (2 * 144 ^ i) *
        (24 * (1 + |τ|)) ^ (n - i) := by
      apply sum_le_sum
      intro i hi
      have hin : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
      rw [norm_mul, norm_mul, Complex.norm_natCast, χ_complex_deriv, Complex.norm_real,
        Real.norm_eq_abs]
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (χ_derivative_bound i (by omega) x) (Nat.cast_nonneg _))
        (physicalLogPhase_derivative_bound τ hhalf (n - i) (by omega)) (norm_nonneg _) (by positivity)
    _ = 2 * (144 + 24 * (1 + |τ|)) ^ n := by
      rw [add_pow, mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    _ ≤ 2 * (168 * (1 + |τ|)) ^ n := by
      gcongr
      linarith [abs_nonneg τ]
    _ = _ := by rw [mul_pow, mul_assoc]

theorem logWindow_band (τ : ℝ) {N : ℕ} (hN : N ≤ 12) :
    SmoothBand N 2 (2 * 168 ^ N) (1 + |τ|) (logWindow τ) where
  radius := by norm_num
  bound := by positivity
  width := by linarith [abs_nonneg τ]
  smooth := logWindow_smooth _
  support := by
    intro x hx
    by_contra hn
    have hz := logWindow_nonzero hn
    rw [abs_of_pos (by linarith : 0 < x)] at hx
    linarith
  size := by
    intro x
    exact (logWindow_size τ x).trans
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num)))
  derivative := logWindow_derivative_bound τ N hN

end

end MaynardReduction.TripleSpectrum.Raised.Additive

end PartAdditiveLogWindow

section PartAdditivePeaks

namespace MaynardReduction.TripleSpectrum.Raised.Additive

open Finset

noncomputable section

structure ShortWeight (s : Finset ℤ) (H α A B : ℝ) (φ : ℝ → ℂ) : Prop where
  radius : ∀ h ∈ s, |(h : ℝ)| ≤ 4 * H
  small : H * δ α ≤ A
  cap : 0 ≤ B
  transform : WindowBound 10 H B 1 (windowSum s φ H)

theorem shortWeight_of_smooth {H α A B : ℝ} {φ : ℝ → ℂ}
    (hH : 1 ≤ H) (hsmall : H * δ α ≤ A) (hf : SmoothBand 10 4 B 1 φ) :
    ShortWeight (intBox (4 * H)) H α A (windowCost 10 4 B) φ :=
  ⟨fun _ h => mem_intBox.mp h, hsmall, windowCost_nonneg (by norm_num) hf.bound,
    hf.box_bound (by linarith) (by linarith)⟩

def logBudget : ℝ := windowCost 10 2 (2 * 168 ^ 10)

theorem logBudget_nonneg : 0 ≤ logBudget := windowCost_nonneg (by norm_num) (by positivity)

theorem logWindow_bound {P : ℝ} (hP : 0 < P) (τ : ℝ) :
    WindowBound 10 P logBudget (1 + |τ|) (windowSum (positiveBox P) (logWindow τ) P) := by
  rcases le_or_gt 1 (2 * P) with h | h
  · apply (logWindow_band τ (by decide : 10 ≤ 12)).window_bound hP h
    intro n hn
    by_contra he
    have hh := logWindow_nonzero he
    exact hn (mem_positiveBox.mpr ⟨(one_lt_div hP).mp hh.1 |>.le, ((div_lt_iff₀ hP).mp hh.2).le⟩)
  · have he : positiveBox P = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro n hn
      obtain ⟨h₁,h₂⟩ := mem_positiveBox.mp hn
      have hp : 0 < n := by exact_mod_cast (hP.trans_le h₁)
      have hq : n < 1 := by exact_mod_cast (h₂.trans_lt h)
      omega
    intro β
    rw [windowSum, he, sum_empty, norm_zero, mul_zero]
    exact mul_nonneg logBudget_nonneg hP.le

def wave (s t : Finset ℤ) (u v : ℕ) (H P α β : ℝ) (φ ψ : ℝ → ℂ) (τ b : ℝ) : ℂ :=
  packetSum s t (positiveBox P) u v H P α β φ ψ (logWindow τ) b

def peakCost (B : ℝ) : ℝ := 10 ^ 16 * B ^ 2 * logBudget

theorem peakCost_nonneg (B : ℝ) : 0 ≤ peakCost B :=
  mul_nonneg (by positivity) logBudget_nonneg

structure BoxScale (u v : ℕ) (L H P : ℝ) : Prop where
  long : 1 ≤ L
  short : 1 ≤ H
  positive : 0 < P
  width : P ≤ 16 * H * L
  first : L ≤ 4 * u
  left : (u : ℝ) ≤ 4 * L
  right : (v : ℝ) ≤ 4 * L
  active : (u : ℝ) ≤ 10 ^ 12 * P

variable {u v : ℕ} {L H P α β A B : ℝ}
variable {s t : Finset ℤ} {φ ψ : ℝ → ℂ}

theorem BoxScale.fits {K : ℕ} (p : BoxScale u v L H P) (hk : 512 * H ≤ K)
    (hφ : ShortWeight s H α A B φ) (hψ : ShortWeight t H β A B ψ) :
    Fits s t (positiveBox P) u v (u * K) := by
  intro h hh k hkv m hm
  have hH := zero_lt_one.trans_le p.short
  have hL := zero_lt_one.trans_le p.long
  have hm' := mem_positiveBox.mp hm
  have hm0 := p.positive.trans_le hm'.1
  have hs : |(m : ℝ)| ≤ 2 * P := by rw [abs_of_pos hm0]; exact hm'.2
  have hu : |(u : ℝ) * h| ≤ 4 * L * (4 * H) := by
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul p.left (hφ.radius _ hh) (abs_nonneg _) (by positivity)
  have hv : |(v : ℝ) * k| ≤ 4 * L * (4 * H) := by
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul p.right (hψ.radius _ hkv) (abs_nonneg _) (by positivity)
  have huK := mul_le_mul p.first hk (by positivity : 0 ≤ 512 * H) (by positivity)
  unfold step
  push_cast
  apply lt_of_le_of_lt (abs_sub _ _)
  apply lt_of_le_of_lt (add_le_add hs ((abs_sub _ _).trans (add_le_add hu hv)))
  nlinarith [p.width, mul_pos hL hH]

private theorem peak_payment {K : ℕ} {Z V : ℝ}
    (p : BoxScale u v L H P) (hK : H ≤ K)
    (hV : 1 ≤ V) (hb : 0 ≤ B)
    (he : (u : ℝ) * K * Z ≤ B * H * (B * H) * (logBudget * P) *
      (16 * (1 + K / H) * (16 * (1 + u / (P / V))))) :
    Z ≤ peakCost B * V * (P * H / L) := by
  have hL := zero_lt_one.trans_le p.long
  have hH := zero_lt_one.trans_le p.short
  have hP := p.positive
  have hV0 := zero_lt_one.trans_le hV
  have hT := logBudget_nonneg
  have hk : (0 : ℝ) < K := hH.trans_le hK
  have hu : (0 : ℝ) < u := by linarith [p.first]
  have h1 : 1 + K / H ≤ 2 * (K / H) := by linarith [(one_le_div hH).mpr hK]
  have h2 : 1 + u / (P / V) ≤ (1 + 10 ^ 12) * V := by
    rw [div_div_eq_mul_div]
    have hz : (u : ℝ) * V / P ≤ 10 ^ 12 * V := by
      rw [div_le_iff₀ hP]
      nlinarith [mul_le_mul_of_nonneg_right p.active hV0.le]
    linarith
  apply le_of_mul_le_mul_left _ (mul_pos hu hk)
  refine he.trans ?_
  calc
    _ ≤ B * H * (B * H) * (logBudget * P) *
        (16 * (2 * (K / H)) * (16 * ((1 + 10 ^ 12) * V))) := by gcongr
    _ = 512 * (1 + 10 ^ 12) * B ^ 2 * logBudget * K * V * (P * H) := by field_simp; ring
    _ ≤ 10 ^ 16 * B ^ 2 * logBudget * K * V * (P * H) * (u / L) := by
      have hh : 512 * (1 + 10 ^ 12 : ℝ) ≤ 10 ^ 16 * (u / L) := by
        have hz : (1 : ℝ) / 4 ≤ u / L := by rw [le_div_iff₀ hL]; linarith [p.first]
        linarith
      calc
        _ ≤ 10 ^ 16 * (u / L) * B ^ 2 * logBudget * K * V * (P * H) := by gcongr
        _ = _ := by ring
    _ = _ := by unfold peakCost; ring

set_option maxHeartbeats 1200000 in

theorem wave_peak (p : BoxScale u v L H P) (hA : 1 ≤ A)
    (hφ : ShortWeight s H α A B φ) (hψ : ShortWeight t H β A B ψ) (τ b : ℝ) :
    ∃ θ R : ℝ, 1 ≤ R ∧ H * δ (u * θ) ≤ (1 + A) * R ∧ H * δ (v * θ) ≤ (1 + A) * R ∧
      P * δ (b + θ) ≤ (1 + |τ|) * R ∧
      R ^ 8 * ‖wave s t u v H P α β φ ψ τ b‖ ≤ peakCost B * (1 + |τ|) * (P * H / L) := by
  let K := ⌈512 * H⌉₊
  have hH := zero_lt_one.trans_le p.short
  have hL := zero_lt_one.trans_le p.long
  have hk : 512 * H ≤ K := Nat.le_ceil _
  have hk' : H ≤ K := by linarith
  have hk0 : 0 < K := by exact_mod_cast hH.trans_le hk'
  have hu : 0 < u := by
    have : (0 : ℝ) < u := by linarith [p.first]
    exact_mod_cast this
  obtain ⟨θ, R, hR, h1, h2, h3, h4⟩ :=
    concentration_raw (α := α) (β := β) (b := b) hu hk0 hH p.positive
      (by positivity : 0 < 1 + |τ|) hφ.cap hψ.cap logBudget_nonneg
      hφ.transform hψ.transform (logWindow_bound p.positive τ) (p.fits hk hφ hψ)
  refine ⟨θ, R, hR, ?_, ?_, h3, peak_payment p hk'
    (le_add_of_nonneg_right (abs_nonneg _)) hφ.cap h4⟩
  · have hz := δ_sub_le α (α - u * θ)
    rw [sub_sub_cancel] at hz
    nlinarith [hφ.small, mul_le_mul_of_nonneg_left hz hH.le]
  · have hz := δ_sub_le (β + v * θ) β
    rw [add_sub_cancel_left] at hz
    nlinarith [hψ.small, mul_le_mul_of_nonneg_left hz hH.le]

end

end MaynardReduction.TripleSpectrum.Raised.Additive

end PartAdditivePeaks
section PartDispDyadFreq

open Finset
open scoped Classical

namespace MaynardReduction.TripleSpectrum.Raised

noncomputable section

def freqCutoff : ContDiffBump (0 : ℝ) where
  rIn := 1
  rOut := 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def dyadPhi (x : ℝ) : ℝ := freqCutoff x - freqCutoff (2*x)

lemma freqCutoff_eq_one {x : ℝ} (h : |x| ≤ 1) : freqCutoff x = 1 := by
  apply freqCutoff.one_of_mem_closedBall
  simpa [Metric.mem_closedBall, Real.dist_eq, freqCutoff] using h

lemma freqCutoff_eq_zero {x : ℝ} (h : 2 ≤ |x|) : freqCutoff x = 0 := by
  apply freqCutoff.zero_of_le_dist
  simpa [Real.dist_eq, freqCutoff] using h

lemma abs_freqCutoff_le_one (x : ℝ) : |freqCutoff x| ≤ 1 :=
  (abs_of_nonneg freqCutoff.nonneg).trans_le freqCutoff.le_one

lemma dyadPhi_zero_small {x : ℝ} (h : |x| ≤ (1/2:ℝ)) : dyadPhi x = 0 := by
  have h₂ : |2*x| ≤ 1 := by rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ)≤2)]; linarith
  simp [dyadPhi, freqCutoff_eq_one (h.trans (by norm_num)), freqCutoff_eq_one h₂]

lemma dyadPhi_zero_large {x : ℝ} (h : 2 ≤ |x|) : dyadPhi x = 0 := by
  have h₂ : 2 ≤ |2*x| := by rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ)≤2)]; linarith
  simp [dyadPhi, freqCutoff_eq_zero h, freqCutoff_eq_zero h₂]

lemma dyadPhi_smooth : ContDiff ℝ (⊤ : ℕ∞) dyadPhi :=
  freqCutoff.contDiff.sub (freqCutoff.contDiff.comp (contDiff_const.mul contDiff_id))

lemma sum_dyadPhi (m : ℕ) {h : ℝ} (hh : 1 ≤ |h|) :
    (∑ j ∈ range (m+1), dyadPhi (h/(2:ℝ)^j)) = freqCutoff (h/(2:ℝ)^m) := by
  induction m with
  | zero =>
    have hh' : 2 ≤ |2*h| := by rw [abs_mul]; norm_num; linarith
    simp [dyadPhi, freqCutoff_eq_zero hh']
  | succ m ih =>
    rw [sum_range_succ, ih]
    unfold dyadPhi
    have hk : 2*(h/(2:ℝ)^(m+1)) = h/(2:ℝ)^m := by rw [pow_succ]; ring
    rw [hk]
    ring

def positiveFreq (H : ℕ) : Finset ℤ := Icc 1 (2*(H:ℤ))

def positiveFreqWeight (H : ℕ) (ω : ℝ) (h : ℤ) : ℂ :=
  (dyadPhi ((h:ℝ)/H):ℂ) * Additive.phase ((h:ℝ)*ω)

end
end MaynardReduction.TripleSpectrum.Raised

end PartDispDyadFreq
section PartAdditivePositive

namespace MaynardReduction.TripleSpectrum.Raised.Additive

open Finset
open scoped ComplexConjugate

noncomputable section

def positiveBand (x : ℝ) : ℂ := if 0 < x then (dyadPhi x : ℂ) else 0

theorem positiveBand_zero_left {x : ℝ} (hx : x ≤ 0) : positiveBand x = 0 := by
  simp [positiveBand, not_lt.mpr hx]

theorem positiveBand_zero_right {x : ℝ} (hx : 2 ≤ x) : positiveBand x = 0 := by
  simp [positiveBand, dyadPhi_zero_large (hx.trans (le_abs_self x))]

@[simp] theorem positiveBand_zero : positiveBand 0 = 0 := positiveBand_zero_left le_rfl

theorem positiveBand_smooth : ContDiff ℝ (⊤ : ℕ∞) positiveBand := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : 0 < x
  · have he : positiveBand =ᶠ[nhds x] (fun y => (dyadPhi y : ℂ)) := by
      filter_upwards [lt_mem_nhds hx] with y hy
      simp [positiveBand, hy]
    exact (Complex.ofRealCLM.contDiff.comp dyadPhi_smooth).contDiffAt.congr_of_eventuallyEq he
  · have he : positiveBand =ᶠ[nhds x] (fun _ => (0 : ℂ)) := by
      filter_upwards [gt_mem_nhds (show x < 1 / 2 by linarith)] with y hy
      rcases le_or_gt y 0 with h | h
      · exact positiveBand_zero_left h
      · have h' : |y| ≤ 1 / 2 := by rw [abs_of_pos h]; exact hy.le
        simp [positiveBand, dyadPhi_zero_small h']
    exact contDiffAt_const.congr_of_eventuallyEq he

theorem positiveBand_compact : HasCompactSupport positiveBand := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := 2)) ?_
  intro x hx
  exact ⟨(lt_of_not_ge (mt positiveBand_zero_left hx)).le,
    (lt_of_not_ge (mt positiveBand_zero_right hx)).le⟩

theorem positiveBand_smoothBand : ∃ B, SmoothBand 10 4 B 1 positiveBand := by
  obtain ⟨B,hB,h⟩ := positiveBand_compact.exists_bound_iteratedFDeriv positiveBand_smooth 10
  refine ⟨B, by norm_num, hB, le_rfl, positiveBand_smooth, ?_, ?_, ?_⟩
  · intro x hx
    rcases le_or_gt x 0 with h | h
    · exact positiveBand_zero_left h
    · rw [abs_of_pos h] at hx
      exact positiveBand_zero_right (by linarith)
  · intro x
    simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_zero] using h 0 (by decide) x
  · intro x
    simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, one_pow, mul_one] using h 10 le_rfl x

def positiveBudget : ℝ := windowCost 10 4 positiveBand_smoothBand.choose

theorem positiveBand_size (x : ℝ) : ‖positiveBand x‖ ≤ positiveBudget := by
  refine (positiveBand_smoothBand.choose_spec.size x).trans ?_
  unfold positiveBudget windowCost
  have hB := positiveBand_smoothBand.choose_spec.bound
  norm_num
  linarith

theorem positiveBudget_nonneg : 0 ≤ positiveBudget :=
  (norm_nonneg _).trans (positiveBand_size 0)

theorem positiveBand_short {H : ℕ} {ω A : ℝ} (hH : 1 ≤ H) (hw : (H:ℝ)*δ ω ≤ A) :
    ShortWeight (positiveFreq H) H ω A positiveBudget positiveBand := by
  have hH' : (0 : ℝ) < H := by exact_mod_cast (show 0 < H from hH)
  have hH₁ : (1 : ℝ) ≤ H := by exact_mod_cast hH
  refine ⟨?_, hw, positiveBudget_nonneg, ?_⟩
  · intro h hh
    obtain ⟨hl,hr⟩ := mem_Icc.mp hh
    have h0 : (0 : ℝ) ≤ h := by exact_mod_cast (show (0 : ℤ) ≤ h by omega)
    have hu : (h : ℝ) ≤ 2*H := by exact_mod_cast hr
    rw [abs_of_nonneg h0]
    linarith
  · apply positiveBand_smoothBand.choose_spec.window_bound hH' (by linarith)
    intro h hh
    simp only [positiveFreq, mem_Icc, not_and] at hh
    rcases le_or_gt h 0 with h0 | h0
    · exact positiveBand_zero_left (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h0) hH'.le)
    · have hr : 2*(H:ℤ) ≤ h := by omega
      exact positiveBand_zero_right ((le_div_iff₀ hH').mpr (by exact_mod_cast hr))

theorem positiveBand_shorts {H : ℕ} {ω A : ℝ} (hH : 1 ≤ H) (hw : |ω| * (H:ℝ) ≤ A) :
    ShortWeight (positiveFreq H) H ω A positiveBudget positiveBand ∧
    ShortWeight (positiveFreq H) H (-ω) A positiveBudget positiveBand := by
  have he : (H:ℝ) * δ ω ≤ A :=
    (mul_le_mul_of_nonneg_left (δ_le_abs ω) (Nat.cast_nonneg H)).trans
      ((mul_comm _ _).trans_le hw)
  exact ⟨positiveBand_short hH he, positiveBand_short hH (by rw [δ_neg]; exact he)⟩

theorem positiveFreqWeight_eq {H : ℕ} {h : ℤ} (ω : ℝ) (hh : h ∈ positiveFreq H) :
    positiveFreqWeight H ω h = positiveBand (h / (H:ℝ)) * phase (h * ω) := by
  obtain ⟨hl,hr⟩ := mem_Icc.mp hh
  have hH : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hh' : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  rw [positiveFreqWeight, positiveBand, ite_eq_left (div_pos hh' hH)]

theorem conj_positiveFreqWeight_eq {H : ℕ} {h : ℤ} (ω : ℝ) (hh : h ∈ positiveFreq H) :
    conj (positiveFreqWeight H ω h) = positiveBand (h / (H:ℝ)) * phase (h * (-ω)) := by
  rw [positiveFreqWeight_eq ω hh, map_mul, conj_phase, mul_neg]
  unfold positiveBand
  split <;> simp

end

end MaynardReduction.TripleSpectrum.Raised.Additive

end PartAdditivePositive

section PartAdditivePositivePacket

namespace MaynardReduction.TripleSpectrum.Raised.Additive

open Finset
open scoped ComplexConjugate

noncomputable section

def positivePacket (H : ℕ) (ω : ℝ) (u v : ℕ) (m : ℤ) : ℂ :=
  packet (positiveFreq H) (positiveFreq H) u v H ω (-ω) positiveBand positiveBand m

theorem positivePacket_eq (H : ℕ) (ω : ℝ) (u v : ℕ) (m : ℤ) :
    positivePacket H ω u v m =
      ∑ h ∈ positiveFreq H, ∑ k ∈ positiveFreq H,
        if (u : ℤ) * h - (v : ℤ) * k = m then
          positiveFreqWeight H ω h * conj (positiveFreqWeight H ω k)
        else 0 := by
  unfold positivePacket packet
  apply sum_congr rfl
  intro h hh
  apply sum_congr rfl
  intro k hk
  rw [positiveFreqWeight_eq ω hh, conj_positiveFreqWeight_eq ω hk]
  rfl

theorem sum_positivePacket (H : ℕ) (ω : ℝ) (u v : ℕ) (J : Finset ℤ) (F : ℤ → ℂ) :
    (∑ m ∈ J, positivePacket H ω u v m * F m) =
      ∑ h ∈ positiveFreq H, ∑ k ∈ positiveFreq H,
        if step u v h k ∈ J then
          positiveFreqWeight H ω h * conj (positiveFreqWeight H ω k) * F (step u v h k)
        else 0 := by
  simp only [positivePacket_eq, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro h hh
  rw [sum_comm]
  apply sum_congr rfl
  intro k hk
  rw [sum_ite_eq]
  rfl

theorem conj_positivePacket (H : ℕ) (ω : ℝ) (u v : ℕ) (m : ℤ) :
    conj (positivePacket H ω u v m) = positivePacket H ω v u (-m) := by
  rw [positivePacket_eq, positivePacket_eq]
  simp only [map_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k hk
  apply sum_congr rfl
  intro h hh
  have he : (v : ℤ) * k - (u : ℤ) * h = -m ↔ (u : ℤ) * h - (v : ℤ) * k = m := by omega
  by_cases ht : (u : ℤ) * h - (v : ℤ) * k = m
  · rw [ite_eq_left ht, ite_eq_left (he.mpr ht), map_mul, starRingEnd_self_apply, mul_comm]
  · rw [ite_eq_right ht, ite_eq_right (mt he.mp ht), map_zero]

theorem positivePacket_neg (H : ℕ) (ω : ℝ) (u v : ℕ) (m : ℤ) :
    positivePacket H ω u v (-m) = conj (positivePacket H ω v u m) :=
  (conj_positivePacket H ω v u m).symm

end

end MaynardReduction.TripleSpectrum.Raised.Additive

end PartAdditivePositivePacket

section PartAdditiveColumn

namespace MaynardReduction.TripleSpectrum.Raised.Additive

noncomputable section

def polarColumn (a : ℕ) (s t : Finset ℤ) (u v : ℕ) (H W α β : ℝ)
    (φ ψ : ℝ → ℂ) (n : ℕ) : ℂ :=
  if a ∣ n then (χ (n / W) : ℂ) * packet s t u v H α β φ ψ ((n / a : ℕ) : ℤ) else 0

theorem polarColumn_of_dvd {a n : ℕ} (ha : a ∣ n) (s t : Finset ℤ) (u v : ℕ)
    (H W α β : ℝ) (φ ψ : ℝ → ℂ) :
    polarColumn a s t u v H W α β φ ψ n =
      (χ (n / W) : ℂ) * packet s t u v H α β φ ψ ((n / a : ℕ) : ℤ) :=
  ite_eq_left ha

theorem polarColumn_at_mul {a : ℕ} (ha : 0 < a) (s t : Finset ℤ) (u v : ℕ)
    (H P α β : ℝ) (φ ψ : ℝ → ℂ) (n : ℕ) :
    polarColumn a s t u v H (a * P) α β φ ψ (a * n) =
      (χ (n / P) : ℂ) * packet s t u v H α β φ ψ n := by
  rw [polarColumn_of_dvd (dvd_mul_right _ _), Nat.mul_div_cancel_left _ ha, Nat.cast_mul,
    mul_div_mul_left _ _ (by exact_mod_cast ha.ne' : (a : ℝ) ≠ 0)]

theorem polarColumn_of_not_dvd {a n : ℕ} (ha : ¬a ∣ n) (s t : Finset ℤ) (u v : ℕ)
    (H W α β : ℝ) (φ ψ : ℝ → ℂ) :
    polarColumn a s t u v H W α β φ ψ n = 0 :=
  ite_eq_right ha

end

end MaynardReduction.TripleSpectrum.Raised.Additive

end PartAdditiveColumn

section PartAdditiveUnits

namespace MaynardReduction.TripleSpectrum.Raised.Additive

open Finset

noncomputable section

def location {c : ℕ} (a : ℕ) (z : (ZMod c)ˣ) : ℝ :=
  ((a : ℝ) * (z : ZMod c).val) / c

def tξ (ξ : ℂ) : ℝ := 2 * Real.pi * ((ξ.im - ξ.re) / 2)

def scale (A : ℝ) (ξ : ℂ) (r : ℝ) : ℝ :=
  (A + 5) * (1 + |ξ.re|) * (1 + |ξ.im|) * (1 + |r|)

def unitWeight {c : ℕ} (a : ℕ) (s t : Finset ℤ) (u v : ℕ)
    (H P α β : ℝ) (φ ψ : ℝ → ℂ) (ξ : ℂ) (r : ℝ) (z : (ZMod c)ˣ) : ℝ :=
  ‖wave s t u v H P α β φ ψ (tξ ξ + r / 2) (-location a z)‖ *
  ‖wave s t u v H P α β φ ψ (tξ ξ - r / 2) (location a z⁻¹)‖

def sumWeight (c a : ℕ) (s t : Finset ℤ) (u v : ℕ)
    (H P α β : ℝ) (φ ψ : ℝ → ℂ) (ξ : ℂ) (r : ℝ) : ℝ :=
  ∑ z ∈ unitRange c, unitWeight a s t u v H P α β φ ψ ξ r z

theorem unitWeight_nonneg {c : ℕ} (a : ℕ) (s t : Finset ℤ) (u v : ℕ)
    (H P α β : ℝ) (φ ψ : ℝ → ℂ) (ξ : ℂ) (r : ℝ) (z : (ZMod c)ˣ) :
    0 ≤ unitWeight a s t u v H P α β φ ψ ξ r z := mul_nonneg (norm_nonneg _) (norm_nonneg _)

theorem sumWeight_nonneg (c a : ℕ) (s t : Finset ℤ) (u v : ℕ)
    (H P α β : ℝ) (φ ψ : ℝ → ℂ) (ξ : ℂ) (r : ℝ) :
    0 ≤ sumWeight c a s t u v H P α β φ ψ ξ r :=
  sum_nonneg fun z _ => unitWeight_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _ z

theorem scale_large {A : ℝ} (hA : 1 ≤ A) (ξ : ℂ) (r : ℝ) :
    1 + A + (4 * (|ξ.re| + |ξ.im|) + |r|) ≤ scale A ξ r := by
  have hx := abs_nonneg ξ.re
  have hy := abs_nonneg ξ.im
  have hr := abs_nonneg r
  have hs : 1 + |ξ.re| + |ξ.im| + |r| ≤ (1 + |ξ.re|) * (1 + |ξ.im|) * (1 + |r|) := by
    nlinarith [mul_nonneg hx hy, mul_nonneg hx hr, mul_nonneg hy hr,
      mul_nonneg (mul_nonneg hx hy) hr]
  dsimp only [scale]
  rw [mul_assoc (A + 5), mul_assoc (A + 5)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by linarith : 0 ≤ A + 5))
  nlinarith [mul_nonneg (sub_nonneg.mpr hA) hx, mul_nonneg (sub_nonneg.mpr hA) hy,
    mul_nonneg (sub_nonneg.mpr hA) hr]

theorem scale_one {A : ℝ} (hA : 1 ≤ A) (ξ : ℂ) (r : ℝ) : 1 ≤ scale A ξ r := by
  linarith [scale_large hA ξ r, abs_nonneg ξ.re, abs_nonneg ξ.im, abs_nonneg r]

theorem scale_twists {A : ℝ} (hA : 1 ≤ A) (ξ : ℂ) (r : ℝ) :
    1 + A ≤ scale A ξ r ∧ 1 + |tξ ξ + r / 2| ≤ scale A ξ r ∧
      1 + |tξ ξ - r / 2| ≤ scale A ξ r := by
  have ht : |tξ ξ| ≤ 4 * (|ξ.re| + |ξ.im|) := by
    rw [tξ, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi), abs_div]
    norm_num
    have hh : |ξ.im - ξ.re| ≤ |ξ.re| + |ξ.im| := (abs_sub _ _).trans_eq (add_comm _ _)
    nlinarith [mul_le_mul_of_nonneg_right Real.pi_lt_four.le (abs_nonneg (ξ.im - ξ.re))]
  have h := scale_large hA ξ r
  have hh : |r / 2| ≤ |r| := by rw [abs_div]; norm_num
  exact ⟨by linarith [abs_nonneg ξ.re, abs_nonneg ξ.im, abs_nonneg r],
    by linarith [abs_add_le (tξ ξ) (r / 2)], by linarith [abs_sub (tξ ξ) (r / 2)]⟩

set_option maxHeartbeats 1200000 in
theorem unitWeight_peaks {c u v a : ℕ} {L H P α β A B : ℝ}
    {s t : Finset ℤ} {φ ψ : ℝ → ℂ} (p : BoxScale u v L H P) (hA : 1 ≤ A)
    (hφ : ShortWeight s H α A B φ) (hψ : ShortWeight t H β A B ψ)
    (ξ : ℂ) (r : ℝ) (z : (ZMod c)ˣ) :
    ∃ R : ℝ, 1 ≤ R ∧ Double.Phase u v a z H P (scale A ξ r * R) ∧
      Double.Phase u v a z⁻¹ H P (scale A ξ r * R) ∧
      unitWeight a s t u v H P α β φ ψ ξ r z * R ^ 8 ≤
        (peakCost B * scale A ξ r) ^ 2 * (P * H / L) ^ 2 := by
  obtain ⟨θ, R, hR, hu, hv, hF, hW⟩ :=
    wave_peak p hA hφ hψ (tξ ξ + r / 2) (-location a z)
  obtain ⟨θ', R', hR', hu', hv', hF', hW'⟩ :=
    wave_peak p hA hφ hψ (tξ ξ - r / 2) (location a z⁻¹)
  obtain ⟨ha, hp, hm⟩ := scale_twists hA ξ r
  have hR0 := zero_le_one.trans hR
  have hR0' := zero_le_one.trans hR'
  have hS := zero_le_one.trans (scale_one hA ξ r)
  have hb := peakCost_nonneg B
  have hpay : 0 ≤ P * H / L :=
    div_nonneg (mul_nonneg p.positive.le (zero_le_one.trans p.short)) (zero_le_one.trans p.long)
  have ht : R ≤ R * R' := le_mul_of_one_le_right hR0 hR'
  have ht' : R' ≤ R * R' := le_mul_of_one_le_left hR0' hR
  refine ⟨R * R', one_le_mul_of_one_le_of_one_le hR hR', ?_, ?_, ?_⟩
  · refine ⟨-θ, ?_, ?_, ?_⟩
    · change H * δ (u * -θ) ≤ _
      rw [mul_neg, δ_neg]
      exact hu.trans (mul_le_mul ha ht hR0 hS)
    · change H * δ (v * -θ) ≤ _
      rw [mul_neg, δ_neg]
      exact hv.trans (mul_le_mul ha ht hR0 hS)
    · change P * δ (location a z + -θ) ≤ _
      rw [show location a z + -θ = -(-location a z + θ) by ring, δ_neg]
      exact hF.trans (mul_le_mul hp ht hR0 hS)
  · exact ⟨θ', hu'.trans (mul_le_mul ha ht' hR0' hS),
      hv'.trans (mul_le_mul ha ht' hR0' hS), hF'.trans (mul_le_mul hm ht' hR0' hS)⟩
  · have h1 := hW.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hb) hpay)
    have h2 := hW'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hb) hpay)
    have h := mul_le_mul h1 h2 (by positivity) (by positivity)
    unfold unitWeight
    convert h using 1 <;> ring

end

end MaynardReduction.TripleSpectrum.Raised.Additive

end PartAdditiveUnits

section PartAdditiveLine

namespace MaynardReduction.TripleSpectrum.Raised.Additive

open Finset Erdos287.DIBilinear Erdos287.PairPrimeMoment
open Erdos287.ClassicalDI.IntervalMean
open scoped ComplexConjugate

noncomputable section

def twistedColumn (a : ℕ) (s t : Finset ℤ) (u v : ℕ)
    (H P α β : ℝ) (φ ψ : ℝ → ℂ) (ξ ρ : ℂ) (n : ℤ) : ℂ :=
  natCoefficient (fun j => polarColumn a s t u v H (a * P) α β φ ψ j * ρ *
    geometricMellinPhase ((ξ.im - ξ.re) / 2) ((j : ℝ) / (a * P))) n

theorem column_line_twist {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (ξ : ℂ) (r : ℝ) :
    geometricMellinPhase ((ξ.im - ξ.re) / 2) (x / y) * logPhase r x =
      logPhase r y * physicalLogPhase (tξ ξ + r) (x / y) := by
  unfold geometricMellinPhase logPhase unitPhase physicalLogPhase tξ
  rw [← Complex.exp_add, ← Complex.exp_add, Real.log_div hx.ne' hy.ne']
  congr 1
  push_cast
  ring

theorem mem_positiveBox_mul {a : ℕ} (ha : 0 < a) (m : ℤ) (P : ℝ) :
    a * m ∈ positiveBox (a * P) ↔ m ∈ positiveBox P := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  rw [mem_positiveBox, mem_positiveBox]
  push_cast
  rw [mul_le_mul_iff_right₀ ha', mul_left_comm (2 : ℝ), mul_le_mul_iff_right₀ ha']

theorem twistedColumn_mul {a : ℕ} (ha : 0 < a) (s t : Finset ℤ) (u v : ℕ)
    (H P α β : ℝ) (φ ψ : ℝ → ℂ) (ξ ρ : ℂ) {m : ℤ} (hm : 0 < m) :
    twistedColumn a s t u v H P α β φ ψ ξ ρ (a * m) =
      (χ (m / P) : ℂ) * packet s t u v H α β φ ψ m * ρ *
        geometricMellinPhase ((ξ.im - ξ.re) / 2) (m / P) := by
  rw [twistedColumn, natCoefficient, Int.toNat_mul (by positivity : (0 : ℤ) ≤ a) hm.le, Int.toNat_natCast, polarColumn_at_mul ha]
  rw [Nat.cast_mul, mul_div_mul_left _ _ (by exact_mod_cast ha.ne' : (a : ℝ) ≠ 0)]
  have he : (m.toNat : ℝ) = (m : ℝ) := by rw [← Int.cast_natCast, Int.toNat_of_nonneg hm.le]
  rw [he, Int.toNat_of_nonneg hm.le]

set_option maxHeartbeats 900000 in
theorem column_line_eq {a : ℕ} (ha : 0 < a) (s t : Finset ℤ) (u v : ℕ)
    (H : ℝ) {P : ℝ} (hP : 0 < P) (α β : ℝ) (φ ψ : ℝ → ℂ) (ξ ρ : ℂ) (r b : ℝ) :
    lineSum (positiveBox (a * P)) (twistedColumn a s t u v H P α β φ ψ ξ ρ) r b =
      ρ * logPhase r (a * P) * wave s t u v H P α β φ ψ (tξ ξ + r) (a * b) := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have haZ : (0 : ℤ) < a := by exact_mod_cast ha
  have hQ := mul_pos haR hP
  symm
  rw [wave, packetSum, mul_sum, lineSum]
  refine sum_of_injOn (fun m : ℤ => (a : ℤ) * m)
    (fun _ _ _ _ he => mul_left_cancel₀ haZ.ne' he) (fun m hm =>
      (mem_positiveBox_mul ha m P).mpr hm) ?_ ?_
  · intro n hn hnm
    have hno : ¬a ∣ n.toNat := by
      rintro ⟨j, hj⟩
      have hp := positiveBox_pos hQ hn
      have he : (a : ℤ) * j = n := by
        rw [← Nat.cast_mul, ← hj, Int.toNat_of_nonneg hp.le]
      exact hnm ⟨j, (mem_positiveBox_mul ha (j : ℤ) P).mp (by rwa [he]), he⟩
    rw [twistedColumn, natCoefficient, polarColumn_of_not_dvd hno]
    ring
  · intro m hm
    have hm0 := positiveBox_pos hP hm
    have hx : (0 : ℝ) < a * m := mul_pos haR (by exact_mod_cast hm0)
    have he := column_line_twist hx hQ ξ r
    rw [mul_div_mul_left _ _ haR.ne'] at he
    rw [twistedColumn_mul ha _ _ _ _ _ _ _ _ _ _ _ _ hm0, logWindow]
    push_cast
    rw [show (m : ℝ) * (a * b) = a * (m : ℝ) * b by ring]
    linear_combination -(χ (m / P) : ℂ) * packet s t u v H α β φ ψ m * ρ *
      phase (a * (m : ℝ) * b) * he

theorem norm_column_line {a : ℕ} (ha : 0 < a) (s t : Finset ℤ) (u v : ℕ)
    (H : ℝ) {P : ℝ} (hP : 0 < P) (α β : ℝ) (φ ψ : ℝ → ℂ) (ξ : ℂ) {ρ : ℂ}
    (hρ : ‖ρ‖ = 1) (r b : ℝ) :
    ‖lineSum (positiveBox (a * P)) (twistedColumn a s t u v H P α β φ ψ ξ ρ) r b‖ =
      ‖wave s t u v H P α β φ ψ (tξ ξ + r) (a * b)‖ := by
  rw [column_line_eq ha _ _ _ _ _ hP, norm_mul, norm_mul, hρ, logPhase_norm, one_mul, one_mul]

end

end MaynardReduction.TripleSpectrum.Raised.Additive

end PartAdditiveLine

section PartAdditivePartition

namespace MaynardReduction.TripleSpectrum.Raised.Additive

open Erdos287.DIMellin Erdos287.DIBilinear Finset
open scoped ComplexConjugate

noncomputable section

def bandScale (j : ℕ) : ℝ := ((3 : ℝ)/2)^j / 2

def activeScales (H : ℕ) (L : ℝ) (J : ℕ) : Finset ℕ :=
  (range J).filter fun j => bandScale j ≤ 16*(H:ℝ)*L

theorem bandScale_half (j : ℕ) : 1/2 ≤ bandScale j :=
  div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num)) (by norm_num)

theorem bandScale_pos (j : ℕ) : 0 < bandScale j := by
  unfold bandScale
  positivity

theorem mem_activeScales {H J j : ℕ} {L : ℝ} :
    j ∈ activeScales H L J ↔ j < J ∧ bandScale j ≤ 16*(H:ℝ)*L := by
  simp [activeScales]

theorem sum_activeScales {H J : ℕ} {L : ℝ} {m : ℤ}
    (hm : (m : ℝ) ≤ 8 * H * L) (hJ : 16*(H:ℝ)*L ≤ ((3:ℝ)/2)^J) :
    (∑ j ∈ activeScales H L J, (χ (m / bandScale j) : ℂ)) = if 0 < m then 1 else 0 := by
  rcases le_or_gt m 0 with h | h
  · rw [ite_eq_right (not_lt.mpr h)]
    refine sum_eq_zero fun j _ => ?_
    have hz : (m:ℝ) / bandScale j ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h) (bandScale_pos j).le
    rw [χ_zero_left (hz.trans zero_le_one), Complex.ofReal_zero]
  rw [ite_eq_left h, activeScales, sum_subset (filter_subset _ _) (f := fun j => (χ (m / bandScale j) : ℂ))]
  · have h1 : 1 ≤ (m:ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ m by omega)
    have hs := χ_partition (w := 2 * m) (by linarith) (show 2 * (m:ℝ) ≤ ((3:ℝ)/2)^J by linarith)
    have he (j : ℕ) : (m:ℝ) / bandScale j = 2 * m / ((3:ℝ)/2)^j := by
      unfold bandScale
      ring
    simp_rw [he]
    rw [← Complex.ofReal_sum, hs, Complex.ofReal_one]
  · intro j hj hjn
    have hj' : ¬bandScale j ≤ 16*(H:ℝ)*L := fun h' => hjn (mem_filter.mpr ⟨hj,h'⟩)
    have h1 : (1:ℝ) ≤ m := by exact_mod_cast (show (1 : ℤ) ≤ m by omega)
    rw [χ_zero_left ((div_le_one (bandScale_pos j)).mpr (by linarith)), Complex.ofReal_zero]

private theorem mem_packet_window_iff {P : ℝ} (hP : 0 < P) (n : ℕ) :
    n ∈ frequencyWindow P ↔ (n:ℤ) ∈ positiveBox P := by
  rw [frequencyWindow, naturalDyadicWindow, mem_filter, mem_Icc, Nat.le_floor_iff (by positivity), mem_positiveBox]
  push_cast
  refine ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨?_, h.2⟩, h.1⟩⟩
  exact Nat.succ_le_of_lt (by exact_mod_cast (hP.trans_le h.1))

theorem polar_to_packet {a : ℕ} (ha : 0 < a) (H u v : ℕ) {P : ℝ} (hP : 0 < P)
    (ω : ℝ) (F : ℤ → ℂ) :
    (∑ n ∈ frequencyWindow (a * P), polarColumn a (positiveFreq H) (positiveFreq H) u v H
      (a * P) ω (-ω) positiveBand positiveBand n * F n) =
    ∑ m ∈ positiveBox P, positivePacket H ω u v m * ((χ (m / P) : ℂ) * F ((a : ℤ)*m)) := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hQ := mul_pos haR hP
  have h0 (m) (hm : m ∈ positiveBox P) := (positiveBox_pos hP hm).le
  have he (m) (hm : m ∈ positiveBox P) : ((a * m.toNat : ℕ) : ℤ) = (a:ℤ) * m := by
    rw [Nat.cast_mul, Int.toNat_of_nonneg (h0 m hm)]
  symm
  refine sum_of_injOn (fun m : ℤ => a * m.toNat) ?_ ?_ ?_ ?_
  · intro m hm n hn h
    have hh := congrArg Nat.cast (α := ℕ) (β := ℤ) (Nat.eq_of_mul_eq_mul_left ha h)
    simpa only [Int.toNat_of_nonneg (h0 m hm), Int.toNat_of_nonneg (h0 n hn)] using hh
  · intro m hm
    change a * m.toNat ∈ frequencyWindow (a * P)
    rw [mem_packet_window_iff hQ, he _ hm, mem_positiveBox_mul ha]
    exact hm
  · intro n hn hnm
    have hno : ¬a ∣ n := by
      rintro ⟨m, rfl⟩
      rw [mem_packet_window_iff hQ, Nat.cast_mul, mem_positiveBox_mul ha] at hn
      exact hnm ⟨(m:ℤ), hn, by simp⟩
    rw [polarColumn_of_not_dvd hno, zero_mul]
  · intro m hm
    rw [polarColumn_at_mul ha, he m hm, Int.toNat_of_nonneg (h0 m hm)]
    have hr : (m.toNat:ℝ) = (m:ℝ) := by rw [← Int.cast_natCast, Int.toNat_of_nonneg (h0 m hm)]
    rw [hr, positivePacket]
    ring

private theorem polar_to_weights {a : ℕ} (ha : 0 < a) (H u v : ℕ) {P : ℝ} (hP : 0 < P)
    (ω : ℝ) (F : ℤ → ℂ) :
    (∑ n ∈ frequencyWindow (a * P), polarColumn a (positiveFreq H) (positiveFreq H) u v H
      (a * P) ω (-ω) positiveBand positiveBand n * F n) =
    ∑ h ∈ positiveFreq H, ∑ k ∈ positiveFreq H, (χ (step u v h k / P) : ℂ) *
      (positiveFreqWeight H ω h * conj (positiveFreqWeight H ω k) * F ((a:ℤ)*step u v h k)) := by
  rw [polar_to_packet ha _ _ _ hP, sum_positivePacket]
  apply sum_congr rfl
  intro h hh
  apply sum_congr rfl
  intro k hk
  split
  · ring
  · next hs =>
    have hz : χ (step u v h k / P) = 0 := by
      by_contra hn
      have h1 := lt_of_not_ge (mt χ_zero_left hn)
      have h2 := lt_of_not_ge (mt χ_zero_right hn)
      exact hs (mem_positiveBox.mpr ⟨((one_lt_div hP).mp h1).le, ((div_lt_iff₀ hP).mp h2).le⟩)
    rw [hz, Complex.ofReal_zero, zero_mul]

theorem step_le {H u : ℕ} (v : ℕ) {h k : ℤ} {L : ℝ} (hu : (u:ℝ) ≤ 4*L)
    (hh : h ∈ positiveFreq H) (hk : k ∈ positiveFreq H) :
    (step u v h k : ℝ) ≤ 8 * H * L := by
  obtain ⟨hh₀,hh₁⟩ := mem_Icc.mp hh
  have h0 : (0:ℝ) ≤ h := by exact_mod_cast (show (0:ℤ) ≤ h by omega)
  have h1 : (h:ℝ) ≤ 2*H := by exact_mod_cast hh₁
  have h2 : (0:ℝ) ≤ k := by
    have := (mem_Icc.mp hk).1
    exact_mod_cast (show (0:ℤ) ≤ k by omega)
  unfold step
  push_cast
  nlinarith [mul_le_mul hu h1 h0 ((Nat.cast_nonneg u).trans hu),
    mul_nonneg (Nat.cast_nonneg v) h2]

theorem positive_to_polar {H u v a J : ℕ} {L : ℝ} (ha : 0 < a) (hu : (u:ℝ) ≤ 4*L)
    (hJ : 16*(H:ℝ)*L ≤ ((3:ℝ)/2)^J) (ω : ℝ) (F : ℤ → ℂ) :
    (∑ h ∈ positiveFreq H, ∑ k ∈ positiveFreq H, if 0 < step u v h k then
        positiveFreqWeight H ω h * conj (positiveFreqWeight H ω k) * F ((a:ℤ)*step u v h k)
      else 0) =
    ∑ j ∈ activeScales H L J, ∑ n ∈ frequencyWindow (a * bandScale j),
      polarColumn a (positiveFreq H) (positiveFreq H) u v H
        (a * bandScale j) ω (-ω) positiveBand positiveBand n * F n := by
  simp_rw [fun j => polar_to_weights ha H u v (bandScale_pos j) ω F]
  rw [sum_comm (s := activeScales H L J)]
  apply sum_congr rfl
  intro h hh
  rw [sum_comm (s := activeScales H L J)]
  apply sum_congr rfl
  intro k hk
  rw [← sum_mul, sum_activeScales (step_le v hu hh hk) hJ]
  split <;> simp

end

end MaynardReduction.TripleSpectrum.Raised.Additive

end PartAdditivePartition

section PartAdditiveIntegrable

namespace MaynardReduction.TripleSpectrum.Raised.Additive

open Finset Filter MeasureTheory
open Erdos287.ClassicalDI Erdos287.ClassicalDI.Tests Erdos287.PairPrimeMoment

noncomputable section

theorem scale_pow_six (A : ℝ) (ξ : ℂ) (r : ℝ) :
    scale A ξ r ^ 6 = (A + 5) ^ 6 * polarTwistCost ξ ^ 2 * (1 + |r|) ^ 6 := by
  unfold scale polarTwistCost
  simp only [mul_pow]
  rw [← pow_mul (1 + |ξ.re|) 3 2, ← pow_mul (1 + |ξ.im|) 3 2, mul_assoc ((A + 5) ^ 6)]

theorem scaled_density_integral (A : ℝ) (ξ : ℂ) :
    (∫ r : ℝ, ‖densityFourierDensity r‖ * scale A ξ r ^ 6) =
      (A + 5) ^ 6 * polarTwistCost ξ ^ 2 * density6Cost := by
  rw [density6Cost, ← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun r => ?_
  dsimp only
  rw [scale_pow_six, density6]
  ring

theorem scaled_density_integrable (A : ℝ) (ξ : ℂ) :
    Integrable (fun r : ℝ => ‖densityFourierDensity r‖ * scale A ξ r ^ 6) := by
  apply (density6_integrable.const_mul ((A + 5) ^ 6 * polarTwistCost ξ ^ 2)).congr
  refine Eventually.of_forall fun r => ?_
  dsimp only
  rw [scale_pow_six, density6]
  ring

variable {c : ℕ} (a : ℕ) (s t : Finset ℤ) (u v : ℕ)
  (H P α β : ℝ) (φ ψ : ℝ → ℂ)

def waveBound : ℝ :=
  ∑ n ∈ positiveBox P, ‖packet s t u v H α β φ ψ n‖

theorem waveBound_nonneg : 0 ≤ waveBound s t u v H P α β φ ψ :=
  sum_nonneg (fun _ _ => norm_nonneg _)

theorem wave_bound (τ b : ℝ) :
    ‖wave s t u v H P α β φ ψ τ b‖ ≤ waveBound s t u v H P α β φ ψ := by
  unfold wave packetSum waveBound
  apply norm_sum_le_of_le
  intro i _
  rw [norm_mul, norm_mul, norm_phase, mul_one]
  exact mul_le_of_le_one_right (norm_nonneg _) (logWindow_size _ _)

theorem wave_continuous (b : ℝ) :
    Continuous (fun r : ℝ => wave s t u v H P α β φ ψ r b) := by
  unfold wave packetSum
  apply continuous_finsetSum
  intro n _
  dsimp only [logWindow, physicalLogPhase]
  fun_prop

theorem unitWeight_continuous (ξ : ℂ) (z : (ZMod c)ˣ) :
    Continuous (fun r : ℝ => unitWeight a s t u v H P α β φ ψ ξ r z) := by
  exact (((wave_continuous s t u v H P α β φ ψ (-location a z)).comp
    (continuous_const.add (continuous_id.div_const 2))).norm).mul
    (((wave_continuous s t u v H P α β φ ψ (location a z⁻¹)).comp
    (continuous_const.sub (continuous_id.div_const 2))).norm)

theorem unitWeight_integrable (ξ : ℂ) (z : (ZMod c)ˣ) :
    Integrable (fun r : ℝ => ‖densityFourierDensity r‖ *
      unitWeight a s t u v H P α β φ ψ ξ r z) := by
  have ht := unitWeight_continuous a s t u v H P α β φ ψ ξ z
  apply (densityFourierDensity_integrable.norm.mul_const
    (waveBound s t u v H P α β φ ψ ^ 2)).mono'
    ((densityFourierDensity_continuous.norm.mul ht).aestronglyMeasurable)
  refine Eventually.of_forall fun r => ?_
  dsimp only [Pi.mul_apply]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _)
    (unitWeight_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _ _)), pow_two]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (wave_bound _ _ _ _ _ _ _ _ _ _ _ _) (wave_bound _ _ _ _ _ _ _ _ _ _ _ _)
      (norm_nonneg _) (waveBound_nonneg _ _ _ _ _ _ _ _ _ _)) (norm_nonneg _)

theorem sumWeight_integrable (modulus multiplier : ℕ) (s t : Finset ℤ) (u v : ℕ)
    (H P α β : ℝ) (φ ψ : ℝ → ℂ) (ξ : ℂ) :
    Integrable (fun r : ℝ => ‖densityFourierDensity r‖ *
      sumWeight modulus multiplier s t u v H P α β φ ψ ξ r) := by
  simp only [sumWeight, mul_sum]
  exact integrable_finsetSum _ (fun z _ =>
    unitWeight_integrable multiplier s t u v H P α β φ ψ ξ z)

end

end MaynardReduction.TripleSpectrum.Raised.Additive

end PartAdditiveIntegrable

section PartAdditiveRectangle

namespace MaynardReduction.TripleSpectrum.Raised.Additive

open Finset Erdos287 Erdos287.ClassicalDI.IntervalMean
open scoped ComplexConjugate

noncomputable section

theorem coordinate_mul {c : ℕ} (a : ℕ) (z : (ZMod c)ˣ) :
    (a : ℝ) * coordinate z = location a z := (mul_div_assoc _ _ _).symm

theorem rectangle_bound (q : ℕ+) {a : ℕ} (ha : 0 < a)
    (s t : Finset ℤ) (u v : ℕ) (H : ℝ) {P : ℝ} (hP : 0 < P)
    (α β : ℝ) (φ ψ : ℝ → ℂ) (ξ : ℂ) {ρ : ℂ} (hρ : ‖ρ‖ = 1) (r : ℝ) :
    ‖mixedRectangle q (positiveBox (a * P))
      (twistedColumn a s t u v H P α β φ ψ ξ ρ) (r / 2)‖ ≤
      sumWeight q a s t u v H P α β φ ψ ξ r / (q : ℝ) := by
  rw [mixedRectangle_expansion, norm_mul, norm_inv, Complex.norm_natCast]
  conv_rhs => rw [div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (norm_sum_le _ _).trans ?_
  unfold sumWeight
  apply sum_le_sum
  intro z _
  rw [norm_mul, norm_star, norm_column_line ha _ _ _ _ _ hP _ _ _ _ _ hρ,
    norm_column_line ha _ _ _ _ _ hP _ _ _ _ _ hρ, mul_neg, coordinate_mul, coordinate_mul,
    ← sub_eq_add_neg]
  exact le_rfl

end

end MaynardReduction.TripleSpectrum.Raised.Additive

end PartAdditiveRectangle

section PartAdditiveFourier

namespace MaynardReduction.TripleSpectrum.Raised.Additive

open Finset Erdos287 Erdos287.ClassicalDI Erdos287.ClassicalDI.IntervalMean
open Filter MeasureTheory

noncomputable section

theorem density_div_integrable (q : ℕ) (a : ℕ)
    (s t : Finset ℤ) (u v : ℕ) (H P α β : ℝ) (φ ψ : ℝ → ℂ) (ξ : ℂ) :
    Integrable (fun r : ℝ => ‖Tests.densityFourierDensity r‖ *
      (sumWeight q a s t u v H P α β φ ψ ξ r / q)) := by
  simp_rw [← mul_div_assoc]
  exact (sumWeight_integrable q a s t u v H P α β φ ψ ξ).div_const _

theorem weightedTest_bound (q : ℕ+) {Y : ℝ} (hY : 0 < Y) {a : ℕ} (ha : 0 < a)
    (s t : Finset ℤ) (u v : ℕ) (H : ℝ) {P : ℝ} (hP : 0 < P)
    (α β : ℝ) (φ ψ : ℝ → ℂ) (ξ : ℂ) {ρ : ℂ} (hρ : ‖ρ‖ = 1) :
    ‖weightedTest q Y (positiveBox (a * P))
      (twistedColumn a s t u v H P α β φ ψ ξ ρ)‖ ≤
      ∫ r : ℝ, ‖Tests.densityFourierDensity r‖ *
        (sumWeight q a s t u v H P α β φ ψ ξ r / (q : ℝ)) := by
  rw [weightedTest_fourier q hY _ _ (fun _ hn => positiveBox_pos (by positivity) hn)]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply integral_mono_of_nonneg (Eventually.of_forall (fun _ => norm_nonneg _))
    (density_div_integrable _ _ _ _ _ _ _ _ _ _ _ _ _)
  refine Eventually.of_forall fun r => ?_
  dsimp only
  rw [norm_mul, norm_mul, unitPhase_norm, mul_one]
  exact mul_le_mul_of_nonneg_left (rectangle_bound q ha s t u v H hP α β φ ψ ξ hρ r)
    (norm_nonneg _)

end

end MaynardReduction.TripleSpectrum.Raised.Additive

end PartAdditiveFourier

section PartAdditivePhysical

namespace MaynardReduction.TripleSpectrum.Raised.Additive

open Erdos287 Erdos287.DIBilinear Erdos287.DIMellin
open Erdos287.ClassicalDI Erdos287.ClassicalDI.IntervalMean
open Finset MeasureTheory

noncomputable section

set_option maxHeartbeats 1200000 in
theorem physical_bound {a : ℕ} (ha : 0 < a) (s t : Finset ℤ) (u v : ℕ)
    (H : ℝ) {P Y : ℝ} (hP : 0 < P) (hY : 1 ≤ Y) (α β : ℝ)
    (φ ψ : ℝ → ℂ) (ξ : ℂ) {ρ : ℂ} (hρ : ‖ρ‖ = 1) (q : ℕ+)
    (hn0 : ∀ n ∈ natCarrier (DIMellin.frequencyWindow (a * P)), n ≠ 0) :
    ‖physicalBilinear (Tests.logTest Y hY) (zero_lt_one.trans_le hY) q
      (natCarrier (DIMellin.frequencyWindow (a * P)))
      (twistedColumn a s t u v H P α β φ ψ ξ ρ)
      (twistedColumn a s t u v H P α β φ ψ ξ ρ) hn0‖ ≤
    ∫ r : ℝ, ‖Tests.densityFourierDensity r‖ *
      ∑ d ∈ divisorsAt q (a * P) Y, sumWeight ((q : ℕ) * d) a s t u v H P α β φ ψ ξ r /
        (((q : ℕ) * d : ℕ) : ℝ) := by
  have hw : 0 < (a : ℝ) * P := by positivity
  have hI : natCarrier (DIMellin.frequencyWindow (a * P)) = positiveBox (a * P) :=
    MellinBudget.natCarrier_frequencyWindow hw
  revert hn0
  rw [hI]
  intro hn0
  let F := fun d : ℕ => fun r : ℝ => ‖Tests.densityFourierDensity r‖ *
    (sumWeight ((q : ℕ) * d) a s t u v H P α β φ ψ ξ r / (((q : ℕ) * d : ℕ) : ℝ))
  have hint (d : ℕ) : Integrable (F d) :=
    density_div_integrable ((q : ℕ) * d) a s t u v H P α β φ ψ ξ
  rw [physical_eq_tests hw hY]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ d ∈ active q (a * P) Y, ∫ r : ℝ, F (d : ℕ) r := by
      apply sum_le_sum
      intro d _
      exact weightedTest_bound (q * d) (zero_lt_one.trans_le hY) ha s t u v H hP α β φ ψ ξ hρ
    _ = ∑ d ∈ divisorsAt q (a * P) Y, ∫ r : ℝ, F d r := by
      rw [← active_eq, sum_image]
      intro d _ e _ h
      exact Subtype.ext h
    _ = _ := by
      simp_rw [mul_sum]
      exact (integral_finsetSum _ (fun d _ => hint d)).symm

end

end MaynardReduction.TripleSpectrum.Raised.Additive

end PartAdditivePhysical
