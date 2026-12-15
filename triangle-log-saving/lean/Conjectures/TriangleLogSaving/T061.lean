import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith

private theorem t061_increasing_perturbation
    (s r μ e0 e1 : ℝ) (Z Z' U U' : ℝ → ℝ)
    (hr : 0 < r) (he0 : e0 < μ * r) (he1 : e1 < μ)
    (hder : ∀ x ∈ Set.Icc (s - r) (s + r), HasDerivAt Z (Z' x) x ∧ HasDerivAt U (U' x) x)
    (hZ0 : Z s = 0)
    (hZlow : ∀ x ∈ Set.Icc (s - r) (s + r), μ ≤ Z' x)
    (hUb : ∀ x ∈ Set.Icc (s - r) (s + r), |U x| ≤ e0 ∧ |U' x| ≤ e1) :
    (∃! x : ℝ, x ∈ Set.Ioo (s - r) (s + r) ∧ Z x + U x = 0) ∧
      Z (s - r) + U (s - r) ≠ 0 ∧ Z (s + r) + U (s + r) ≠ 0 := by
  let F : ℝ → ℝ := fun x => Z x + U x
  have hlr : s - r ≤ s + r := by linarith only [hr]
  have hl : s - r ∈ Set.Icc (s - r) (s + r) := ⟨le_rfl, hlr⟩
  have hc : s ∈ Set.Icc (s - r) (s + r) :=
    ⟨by linarith only [hr], by linarith only [hr]⟩
  have huu : s + r ∈ Set.Icc (s - r) (s + r) := ⟨hlr, le_rfl⟩
  have hZcont : ContinuousOn Z (Set.Icc (s - r) (s + r)) :=
    fun x hx => (hder x hx).1.continuousAt.continuousWithinAt
  have hZdiff : DifferentiableOn ℝ Z (interior (Set.Icc (s - r) (s + r))) :=
    fun x hx => (hder x (interior_subset hx)).1.differentiableAt.differentiableWithinAt
  have hZbound (x : ℝ) (hx : x ∈ interior (Set.Icc (s - r) (s + r))) :
      μ ≤ deriv Z x := by
    rw [(hder x (interior_subset hx)).1.deriv]
    exact hZlow x (interior_subset hx)
  have hgrow := (convex_Icc (s - r) (s + r)).mul_sub_le_image_sub_of_le_deriv
    hZcont hZdiff hZbound
  have hZleft := hgrow (s - r) hl s hc hc.1
  have hZright := hgrow s hc (s + r) huu hc.2
  have hFl : F (s - r) < 0 := by
    dsimp only [F]
    have hU := (abs_le.mp (hUb (s - r) hl).1).2
    nlinarith only [hZleft, hZ0, hU, he0]
  have hFr : 0 < F (s + r) := by
    dsimp only [F]
    have hU := (abs_le.mp (hUb (s + r) huu).1).1
    nlinarith only [hZright, hZ0, hU, he0]
  have hFder (x : ℝ) (hx : x ∈ Set.Icc (s - r) (s + r)) :
      HasDerivAt F (Z' x + U' x) x := (hder x hx).1.add (hder x hx).2
  have hFcont : ContinuousOn F (Set.Icc (s - r) (s + r)) :=
    fun x hx => (hFder x hx).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn F (Set.Icc (s - r) (s + r)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (s - r) (s + r)) hFcont
    intro x hx
    have hx' := interior_subset hx
    rw [(hFder x hx').deriv]
    have hZ := hZlow x hx'
    have hU := (abs_le.mp (hUb x hx').2).1
    linarith only [hZ, hU, he1]
  obtain ⟨x, hx, hFx⟩ := intermediate_value_Ioo hlr hFcont
    (show (0 : ℝ) ∈ Set.Ioo (F (s - r)) (F (s + r)) from ⟨hFl, hFr⟩)
  refine ⟨⟨x, ⟨hx, hFx⟩, ?_⟩, ne_of_lt hFl, ne_of_gt hFr⟩
  intro y hy
  exact hmono.injOn (Set.Ioo_subset_Icc_self hy.1) (Set.Ioo_subset_Icc_self hx)
    (hy.2.trans hFx.symm)

theorem Conjectures.TriangleLogSaving.T061 :
∀ (a b g m B η ε0 ε1 : ℝ) (n : ℕ) (Z Z' U U' : ℝ → ℝ) (γ : Fin n → ℝ),
  a < b → 0 < g → 0 < m → 0 ≤ B → 0 < η → 0 ≤ ε0 → 0 ≤ ε1 →
  (∀ x ∈ Set.Icc a b, HasDerivAt Z (Z' x) x ∧ HasDerivAt U (U' x) x) →
  (∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |Z' x - Z' y| ≤ B * |x - y|) →
  (∀ x ∈ Set.Icc a b, |U x| ≤ ε0 ∧ |U' x| ≤ ε1) →
  (∀ k : Fin n, a + g / 2 ≤ γ k ∧ γ k ≤ b - g / 2 ∧ Z (γ k) = 0 ∧ m ≤ |Z' (γ k)|) →
  (∀ j k : Fin n, j < k → γ j + g ≤ γ k) →
  let r : ℝ := min (g / 3) (m / (2 * (B + 1)))
  (∀ x ∈ Set.Icc a b, (∀ k : Fin n, r < |x - γ k|) → η ≤ |Z x|) →
  ε1 < m / 2 → ε0 < m * r / 2 → ε0 < η →
  (∀ k : Fin n, ∃! x : ℝ, x ∈ Set.Ioo (γ k - r) (γ k + r) ∧ Z x + U x = 0) ∧
  (∀ x ∈ Set.Icc a b, Z x + U x = 0 → ∃ k : Fin n, x ∈ Set.Ioo (γ k - r) (γ k + r)) := by
  classical
  intro a b g m B η ε0 ε1 n Z Z' U U' γ _ hg hm hB _ _ _ hd hLip hUb hz _ r hfar he1 he0 heη
  have hden : 0 < 2 * (B + 1) := by linarith only [hB]
  have hr : 0 < r := by
    exact lt_min (by linarith only [hg]) (div_pos hm hden)
  have hrg : r ≤ g / 3 := min_le_left _ _
  have hrm : r ≤ m / (2 * (B + 1)) := min_le_right _ _
  have hlocal (k : Fin n) :
      (∃! x : ℝ, x ∈ Set.Ioo (γ k - r) (γ k + r) ∧ Z x + U x = 0) ∧
        Z (γ k - r) + U (γ k - r) ≠ 0 ∧ Z (γ k + r) + U (γ k + r) ≠ 0 := by
    let c : ℝ := γ k
    obtain ⟨hcl, hcr, hZc, hmc⟩ := hz k
    change m ≤ |Z' c| at hmc
    have hc : c ∈ Set.Icc a b :=
      ⟨by change a ≤ γ k; linarith only [hcl, hg],
       by change γ k ≤ b; linarith only [hcr, hg]⟩
    have hsub : Set.Icc (c - r) (c + r) ⊆ Set.Icc a b := by
      intro x hx
      have hxl : c - r ≤ x := hx.1
      have hxr : x ≤ c + r := hx.2
      change γ k - r ≤ x at hxl
      change x ≤ γ k + r at hxr
      exact ⟨by linarith only [hcl, hxl, hrg, hg], by linarith only [hcr, hxr, hrg, hg]⟩
    have hchange (x : ℝ) (hx : x ∈ Set.Icc (c - r) (c + r)) :
        |Z' x - Z' c| ≤ m / 2 := by
      have hxl : c - r ≤ x := hx.1
      have hxr : x ≤ c + r := hx.2
      have hdist : |x - c| ≤ r := abs_le.mpr
        ⟨by linarith only [hxl], by linarith only [hxr]⟩
      calc
        |Z' x - Z' c| ≤ B * |x - c| := hLip x (hsub hx) c hc
        _ ≤ B * r := mul_le_mul_of_nonneg_left hdist hB
        _ ≤ (B + 1) * r := mul_le_mul_of_nonneg_right (by linarith) hr.le
        _ ≤ m / 2 := by
          have ht := (le_div_iff₀ hden).mp hrm
          nlinarith only [ht]
    have he0' : ε0 < (m / 2) * r := by nlinarith only [he0]
    by_cases hs : 0 ≤ Z' c
    · have hp : m ≤ Z' c := by simpa only [abs_of_nonneg hs] using hmc
      refine t061_increasing_perturbation c r (m / 2) ε0 ε1 Z Z' U U' hr he0' he1
        (fun x hx => hd x (hsub hx)) hZc ?_ (fun x hx => hUb x (hsub hx))
      intro x hx
      have hh := (abs_le.mp (hchange x hx)).1
      linarith only [hh, hp]
    · have hp : m ≤ -Z' c := by simpa only [abs_of_nonpos (le_of_not_ge hs)] using hmc
      have hneg := t061_increasing_perturbation c r (m / 2) ε0 ε1
        (fun x => -Z x) (fun x => -Z' x) (fun x => -U x) (fun x => -U' x) hr he0' he1
        (fun x hx => ⟨(hd x (hsub hx)).1.neg, (hd x (hsub hx)).2.neg⟩)
        (by simp only [show Z c = 0 from hZc, neg_zero])
        (by
          intro x hx
          have hh := (abs_le.mp (hchange x hx)).2
          linarith only [hh, hp])
        (fun x hx => by simpa only [abs_neg] using hUb x (hsub hx))
      simpa only [← neg_add, ne_eq, neg_eq_zero] using hneg
  refine ⟨fun k => (hlocal k).1, ?_⟩
  intro x hx hzero
  by_contra hn
  have hout (k : Fin n) : r < |x - γ k| := by
    by_contra! hnear
    obtain ⟨hl, hu⟩ := abs_le.mp hnear
    have hxl : γ k - r ≤ x := by linarith only [hl]
    have hxr : x ≤ γ k + r := by linarith only [hu]
    rcases lt_or_eq_of_le hxl with hlt|heq
    · rcases lt_or_eq_of_le hxr with hlt'|heq'
      · exact hn ⟨k, hlt, hlt'⟩
      · exact (hlocal k).2.2 (by simpa only [← heq'] using hzero)
    · exact (hlocal k).2.1 (by simpa only [heq] using hzero)
  have hlarge := hfar x hx hout
  rw [show Z x = -U x by linarith only [hzero], abs_neg] at hlarge
  have hsmall := (hUb x hx).1
  linarith only [hlarge, hsmall, heη]
