import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.ChargedTiles

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

variable {Y U W : ℝ} {L H K V : Finset ℤ} {S : Finset FactorRow}
    {a : ℤ} {w : Weight} {X D : ℕ}

theorem charged_height (hx : 2 ≤ X) (ha : a ≠ 0) (hw : Bounded S H w)
    (hg : ∀ b ∈ S, b.Admissible) (hr : ∀ b ∈ S, b.Ranges (positives U) K V)
    (hs : ∀ b ∈ S, Height X b) (hu : ∀ b ∈ S, b.u ∈ positives U ∧ b.v ∈ positives U)
    (hh : ∀ z ∈ H, z.natAbs ≤ X) (hy : H ⊆ signed Y) (hU : ⌊U⌋₊ ≤ X)
    (hW : 0 ≤ W) (hc : W*H.card ≤ ((positives U).card:ℝ)*K.card)
    (hsmall : H.card ≤ (positives U).card*K.card)
    (hd : 1 ≤ D) (ht : ∀ n ≤ X^4, n.divisors.card ≤ D) :
    mass L S (raiseWeight W (coeff S H a w)) ≤
      (a.natAbs+3:ℝ)*D^6*(mainCount (signed Y) (positives U) K V:ℝ) := by
  have h₀ : (0:ℤ).natAbs ≤ X := Nat.zero_le _
  have h₁ := mass_bound (L := L) hx ha (fun b hb => (hg b hb).good)
    hr hs hh hsmall hd ht (fun l _ p _ => coeff_le hw a l p)
  have h₂ := charged_bound (L := L) hW ha hw hg hy hr hu
    (fun m hm => ht _ (le_trans (by
      obtain ⟨hl,hm⟩ := mem_Icc.mp hm
      omega : m.natAbs ≤ X) (Nat.le_self_pow (by decide) _)))
    (fun r h x hx' y hy' _ => ht _ (height_bounds hx (hs r h) (hh x hx') (hh y hy')).2.2.2.1)
    (fun r h => ht _ (height_bounds hx (hs r h) h₀ h₀).1)
    (fun r h => ht _ (height_bounds hx (hs r h) h₀ h₀).2.1)
    (fun r h => ht _ (height_bounds hx (hs r h) h₀ h₀).2.2.1) hc hd
  have h₃ : mainCount H (positives U) K V ≤ mainCount (signed Y) (positives U) K V := by
    unfold mainCount
    have := card_le_card hy
    gcongr
  have h₄ := mul_le_mul
    (pow_le_pow_right₀ (by exact_mod_cast hd : (1:ℝ) ≤ D) (by decide : 5 ≤ 6))
    (Nat.cast_le.mpr h₃) (by positivity) (by positivity)
  rw [rescaled_mass hW]
  linarith only [h₁,h₂,h₄]

theorem charged_subpower {e : ℝ} (he : 0 < e) (ha : a ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : ℕ} {L H K V : Finset ℤ} {Y U W : ℝ} {S : Finset FactorRow}
      {w : Weight}, 2 ≤ X → Bounded S H w → (∀ b ∈ S, b.Admissible) →
      (∀ b ∈ S, b.Ranges (positives U) K V) → (∀ b ∈ S, Height X b) →
      (∀ b ∈ S, b.u ∈ positives U ∧ b.v ∈ positives U) →
      (∀ z ∈ H, z.natAbs ≤ X) → H ⊆ signed Y → ⌊U⌋₊ ≤ X → 0 ≤ W →
      W*H.card ≤ ((positives U).card:ℝ)*K.card → H.card ≤ (positives U).card*K.card →
      mass L S (raiseWeight W (coeff S H a w)) ≤
        C*(X:ℝ)^e*(mainCount (signed Y) (positives U) K V:ℝ) := by
  obtain ⟨B,hB,h⟩ := uniform_divisors divisor_bound (by positivity : 0 < e/2)
  refine ⟨(a.natAbs+3:ℝ)*B^2,by positivity,?_⟩
  intro X L H K V Y U W S w hx hw hg hr hs hu hh hy hU hW hc hsmall
  obtain ⟨D,hd,ht,hp⟩ := h X hx
  apply (charged_height hx ha hw hg hr hs hu hh hy hU hW hc hsmall hd ht).trans
  have hx' : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have h₁ : (D:ℝ)^6 ≤ B^2*(X:ℝ)^e := by
    apply le_trans (b := ((D:ℝ)^5)^2)
    · rw [← pow_mul]
      exact pow_le_pow_right₀ (by exact_mod_cast hd) (by decide)
    apply (pow_le_pow_left₀ (by positivity) hp 2).trans
    rw [mul_pow,← Real.rpow_mul_natCast hx'.le]
    push_cast
    rw [div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  rw [mul_assoc (a.natAbs+3:ℝ) (B^2)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (by positivity)) (by positivity)

noncomputable def fullCount (x N Q R B : ℝ) (V : Finset ℤ) :=
  mainCount (signed (Q*R^2*N*B/x)) (positives (2*N)) (signed (N/Q)) V

theorem physical_charge {t : ℝ} (ht : 0 < t) (ha : a ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ {n q r : ℝ} {H V L : Finset ℤ}
      {T : Family} {w : Weight}, 0 ≤ q → FouvryRange n q r t →
      Reduced T V → LocalRanges T V (x^n) (x^q) → (V.card:ℝ) ≤ 4*x^q → (0:ℤ) ∉ H →
      (∀ h ∈ H, (h.natAbs:ℝ) ≤ x^q*(x^r)^2*x^n*(Real.log x)^5/x) →
      Regular T V (positives (2*x^n)) (signed (x^n/x^q)) ⌊x⌋₊ → Bounded (rows V T) H w →
      let W := chargeCap x (x^n) (x^r) (x^t)
      mass L (rows V T) (raiseWeight W (coeff (rows V T) H a w)) ≤
        C*x^t*(fullCount x (x^n) (x^q) (x^r) (x^t) V:ℝ) := by
  obtain ⟨C,hC,h⟩ := charged_subpower ht ha
  refine ⟨C,hC,?_⟩
  filter_upwards [physical_ranges ht,cap_coeff ht,log_window (a := 1) ht,
    eventually_ge_atTop (4:ℝ)] with x hp hc hlog hx
  intro n q r H V L T w hq hf hr hl hv hz hcut hreg hw
  have hn : 0 ≤ n := by linarith [hf.short]
  have hx₀ : 0 < x := by linarith
  have hx₁ : 1 ≤ x := by linarith
  have hH : ∀ z ∈ H, (z.natAbs : ℝ) ≤ x^q*(x^r)^2*x^n*x^t/x := by
    intro z h₁
    simpa using hlog (by positivity) (by positivity) z (hcut z h₁)
  have hy : H ⊆ signed (x^q*(x^r)^2*x^n*x^t/x) :=
    fun z hh => signed_mem (fun he => hz (he ▸ hh)) (hH z hh)
  obtain ⟨_,_,hsmall,hh⟩ := hp hq hf hr hl hv hz hcut
  have hU := (power_height hf hx hq hn).1
  have hwin := hl.window (a := 1) hx₀ (one_le_rpow hx₁ hn) (by positivity)
    (by positivity : 0 < x^r) (one_le_rpow hx₁ ht.le)
    (fun z h₁ => hlog (by positivity) (by positivity) z (hcut z h₁))
  have hu : ∀ b ∈ rows V T, b.u ∈ positives (2*x^n) ∧ b.v ∈ positives (2*x^n) := by
    intro b hb
    obtain ⟨_,_,hu,hv,_⟩ := hwin.rows b hb
    exact ⟨pos_mem (hreg.row_facts hb).1.u hu,pos_mem (hreg.row_facts hb).1.v hv⟩
  have hX : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hW : 0 ≤ chargeCap x (x^n) (x^r) (x^t) := Real.sqrt_nonneg _
  have hcap := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hy)) hW).trans
    (hc hf hq)
  apply (h (L := L) hX hw (fun b hb => (hreg.row_facts hb).1)
    (fun b hb => (hreg.row_facts hb).2.1) (fun b hb => (hreg.row_facts hb).2.2)
    hu hh hy (Nat.floor_mono hU) hW hcap hsmall).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (Nat.floor_le hx₀.le) ht.le) hC.le) (by positivity)

end FactorRow
end MaynardReduction
