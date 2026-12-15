import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Set Function MeasureTheory
open scoped ENNReal

namespace R08dCounterexample

private def interval : Set ℝ := Ico 0 1

private def ratDiff : Setoid interval where
  r x y := ∃ q : ℚ, (x : ℝ) - (y : ℝ) = (q : ℝ)
  iseqv :=
    ⟨fun x => ⟨0, by simp⟩,
     fun ⟨q, hq⟩ => ⟨-q, by rw [Rat.cast_neg]; linarith⟩,
     fun ⟨q, hq⟩ ⟨r, hr⟩ => ⟨q + r, by rw [Rat.cast_add]; linarith⟩⟩

-- One representative per rational difference class in the unit interval.
private noncomputable def V : Set ℝ := range fun c : Quotient ratDiff => (c.out : ℝ)

private theorem V_subset : V ⊆ interval := by
  rintro _ ⟨c, rfl⟩
  exact c.out.property

private theorem reps_unique {x y : ℝ} (hx : x ∈ V) (hy : y ∈ V)
    (h : ∃ q : ℚ, x - y = (q : ℝ)) : x = y := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  have hab := Quotient.sound (s := ratDiff) (a := a.out) (b := b.out) h
  rw [Quotient.out_eq, Quotient.out_eq] at hab
  exact congrArg (fun c : Quotient ratDiff => (c.out : ℝ)) hab

private def translate (c : ℝ) (A : Set ℝ) : Set ℝ := (fun x : ℝ => -c + x) ⁻¹' A

private theorem translate_volume (c : ℝ) (A : Set ℝ) :
    volume (translate c A) = volume A :=
  measure_preimage_add volume (-c) A

private theorem interval_volume : volume interval = 1 := by
  norm_num [interval, Real.volume_Ico]

private theorem V_volume_pos : 0 < volume V := by
  have hcover : interval ⊆ ⋃ q : ℚ, translate (q : ℝ) V := by
    intro x hx
    let u : interval := ⟨x, hx⟩
    let c : Quotient ratDiff := Quotient.mk ratDiff u
    obtain ⟨q, hq⟩ := Quotient.exact (s := ratDiff) (b := u) (Quotient.out_eq c)
    apply mem_iUnion.mpr
    refine ⟨-q, ?_⟩
    change -(((-q : ℚ) : ℝ)) + x ∈ V
    have h : (-(↑(-q) : ℝ) + x) = (c.out : ℝ) := by
      change (c.out : ℝ) - x = (q : ℝ) at hq
      rw [Rat.cast_neg]
      linarith
    rw [h]
    exact mem_range_self c
  by_contra! h
  have h0 : volume V = 0 := le_antisymm h bot_le
  have ha : volume (⋃ q : ℚ, translate (q : ℝ) V) = 0 :=
    measure_iUnion_null (fun q => (translate_volume (q : ℝ) V).trans h0)
  have hle := measure_mono (μ := (volume : Measure ℝ)) hcover
  rw [ha, interval_volume] at hle
  norm_num at hle

private theorem V_inner_zero {D : Set ℝ} (hD : MeasurableSet D) (hsub : D ⊆ V) :
    volume D = 0 := by
  let r : ℕ → ℚ := fun n => ((n : ℚ) + 1)⁻¹
  let T : ℕ → Set ℝ := fun n => translate (r n : ℝ) D
  have hrInj : Injective r := by
    intro i j h
    have h' : (i : ℚ) + 1 = (j : ℚ) + 1 := inv_injective h
    exact_mod_cast (add_right_cancel h')
  have hdisj : Pairwise (Disjoint on T) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    change -(r i : ℝ) + x ∈ D at hx
    change -(r j : ℝ) + x ∈ D at hy
    have hEq := reps_unique (hsub hx) (hsub hy) ⟨r j - r i, by rw [Rat.cast_sub]; ring⟩
    have hh : (r i : ℝ) = (r j : ℝ) := by linarith
    exact hij (hrInj (by exact_mod_cast hh))
  have hm (i : ℕ) : MeasurableSet (T i) :=
    hD.preimage (measurable_const.add measurable_id)
  have hbounded : (⋃ i, T i) ⊆ Icc (0 : ℝ) 2 := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    change -(r i : ℝ) + x ∈ D at hi
    have hV := V_subset (hsub hi)
    change 0 ≤ -(r i : ℝ) + x ∧ -(r i : ℝ) + x < 1 at hV
    have hi0 : (0 : ℚ) ≤ i := by positivity
    have hr0 : (0 : ℚ) ≤ r i := by dsimp [r]; positivity
    have hr1 : r i ≤ 1 := by
      dsimp [r]
      rw [inv_le_one₀ (by positivity)]
      linarith
    have hr0' : (0 : ℝ) ≤ (r i : ℝ) := by exact_mod_cast hr0
    have hr1' : (r i : ℝ) ≤ 1 := by exact_mod_cast hr1
    exact ⟨by linarith [hV.1], by linarith [hV.2]⟩
  by_contra hne
  have hh := measure_mono (μ := (volume : Measure ℝ)) hbounded
  rw [measure_iUnion hdisj hm] at hh
  simp only [T, translate_volume] at hh
  rw [ENNReal.tsum_const_eq_top_of_ne_zero hne, Real.volume_Icc] at hh
  exact (not_le_of_gt ENNReal.ofReal_lt_top) hh

private theorem complement_volume : volume (interval \ V) = 1 := by
  obtain ⟨H, hCH, hHI, hm, heq⟩ :=
    exists_measurable_superset_of_subset (volume : Measure ℝ) (sdiff_subset : interval \ V ⊆ interval)
      (measurableSet_Ico : MeasurableSet interval)
  have hin : interval \ H ⊆ V := by
    intro x hx
    by_contra hxV
    exact hx.2 (hCH ⟨hx.1, hxV⟩)
  have h0 := V_inner_zero (D := interval \ H) (measurableSet_Ico.diff hm) hin
  have ha := measure_add_sdiff (μ := (volume : Measure ℝ)) hm.nullMeasurableSet interval
  rw [union_eq_right.mpr hHI, h0, add_zero, heq, interval_volume] at ha
  exact ha

private theorem union_volume {A B : Set ℝ} (hA : A ⊆ interval) (hB : B ⊆ intervalᶜ) :
    volume (A ∪ B) = volume A + volume B := by
  have h₁ : (A ∪ B) ∩ interval = A := by
    ext x; constructor
    · rintro ⟨hx | hx, hi⟩
      · exact hx
      · exact False.elim (hB hx hi)
    · exact fun hx => ⟨Or.inl hx, hA hx⟩
  have h₂ : (A ∪ B) \ interval = B := by
    ext x; constructor
    · rintro ⟨hx | hx, hi⟩
      · exact False.elim (hi (hA hx))
      · exact hx
    · exact fun hx => ⟨Or.inr hx, hB hx⟩
  have hs : volume ((A ∪ B) ∩ interval) + volume ((A ∪ B) \ interval) = volume (A ∪ B) :=
    measure_inter_add_sdiff (A ∪ B) (measurableSet_Ico : MeasurableSet interval)
  rw [h₁, h₂] at hs
  exact hs.symm

private theorem on_right {A : Set ℝ} (hA : A ⊆ interval) :
    translate 1 A ⊆ Ico (1 : ℝ) 2 := by
  intro x hx
  have h := hA hx
  change 0 ≤ -1 + x ∧ -1 + x < 1 at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

private theorem right_compl {A : Set ℝ} (hA : A ⊆ interval) :
    translate 1 A ⊆ intervalᶜ := by
  intro x hx hi
  exact (not_lt_of_ge (on_right hA hx).1) hi.2

private theorem disjoint_large :
    ∃ (A B : Set ℝ) (v : ℝ), A ⊆ Icc (0 : ℝ) 2 ∧ B ⊆ Icc (0 : ℝ) 2 ∧
      Disjoint A B ∧ 0 < v ∧ v ≤ 1 ∧ (volume A).toReal = 1 + v ∧ (volume B).toReal = 1 + v := by
  let C := interval \ V
  let A := V ∪ translate 1 C
  let B := C ∪ translate 1 V
  have hC : C ⊆ interval := sdiff_subset
  have huv : volume V ≤ 1 := interval_volume ▸ measure_mono V_subset
  have hvne : volume V ≠ ∞ := ne_top_of_le_ne_top (by simp) huv
  have hout {S T : Set ℝ} (hS : S ⊆ interval) (hT : T ⊆ interval) :
      S ∪ translate 1 T ⊆ Icc (0 : ℝ) 2 := by
    intro x hx
    rcases hx with hx | hx
    · exact ⟨(hS hx).1, (hS hx).2.le.trans (by norm_num)⟩
    · exact ⟨(by norm_num : (0 : ℝ) ≤ 1).trans (on_right hT hx).1, (on_right hT hx).2.le⟩
  refine ⟨A, B, (volume V).toReal, hout V_subset hC, hout hC V_subset, ?_,
    ENNReal.toReal_pos (ne_of_gt V_volume_pos) hvne, ?_, ?_, ?_⟩
  · refine Set.disjoint_left.mpr fun x hx hy => ?_
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact hy.2 hx
    · exact right_compl V_subset hy (V_subset hx)
    · exact right_compl hC hx (hC hy)
    · exact hx.2 hy
  · simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ∞) huv
  · change (volume (V ∪ translate 1 C)).toReal = _
    rw [union_volume V_subset (right_compl hC), translate_volume, show volume C = 1 from complement_volume,
      ENNReal.toReal_add hvne (by simp), ENNReal.toReal_one, add_comm]
  · change (volume (C ∪ translate 1 V)).toReal = _
    rw [union_volume hC (right_compl V_subset), translate_volume, show volume C = 1 from complement_volume,
      ENNReal.toReal_add (by simp) hvne, ENNReal.toReal_one]

end R08dCounterexample

theorem Conjectures.Cuts.Refuteba3e2683fc17588e1a542736 : ¬ (∀ (ε : ℝ), 0 < ε →
  ∃ K0 : ℝ, 10 ≤ K0 ∧
    ∀ (K Llen ER : ℝ) (ES Eshift : ℝ → ℝ),
      K0 ≤ K → 0 < Llen → 0 < ER →
      (∀ τ0 : ℝ, 0 ≤ ES τ0 ∧ 0 ≤ Eshift τ0) →
      (MeasureTheory.volume {τ0 ∈ Set.Icc (0 : ℝ) Llen | ES τ0 ≤ ε * ER}).toReal
        ≥ (1 - ε / 2) * Llen →
      (MeasureTheory.volume {τ0 ∈ Set.Icc (0 : ℝ) Llen | Eshift τ0 ≤ ε * ER}).toReal
        ≥ (1 - ε / 2) * Llen →
      ε < 1 →
      ∃ τ0 ∈ Set.Icc (0 : ℝ) Llen, ES τ0 ≤ ε * ER ∧ Eshift τ0 ≤ ε * ER) := by
  classical
  intro h
  obtain ⟨A, B, v, hA, hB, hAB, hv, hv₁, hμA, hμB⟩ := R08dCounterexample.disjoint_large
  let ε : ℝ := 1 - v / 2
  have hε0 : 0 < ε := by dsimp [ε]; linarith
  have hε1 : ε < 1 := by dsimp [ε]; linarith
  obtain ⟨K₀, _, hK⟩ := h ε hε0
  let energy (S : Set ℝ) (x : ℝ) : ℝ := if x ∈ S then 0 else 1
  have henergy (S : Set ℝ) (x : ℝ) : 0 ≤ energy S x := by
    unfold energy
    split <;> norm_num
  have hgood {S : Set ℝ} (hS : S ⊆ Icc (0 : ℝ) 2) :
      {x ∈ Icc (0 : ℝ) 2 | energy S x ≤ ε * 1} = S := by
    ext x
    constructor
    · intro hx
      by_contra hn
      have hh : energy S x ≤ ε * 1 := hx.2
      simp [energy, hn] at hh
      exact (not_le_of_gt hε1) hh
    · intro hx
      exact ⟨hS hx, by simpa [energy, hx] using hε0.le⟩
  have hbound {S : Set ℝ} (hS : S ⊆ Icc (0 : ℝ) 2)
      (hμS : (volume S).toReal = 1 + v) :
      (volume {x ∈ Icc (0 : ℝ) 2 | energy S x ≤ ε * 1}).toReal ≥ (1 - ε / 2) * 2 := by
    rw [hgood hS, hμS]
    dsimp [ε]
    linarith
  obtain ⟨x, hx, heA, heB⟩ :=
    hK K₀ 2 1 (energy A) (energy B) le_rfl (by norm_num) (by norm_num)
      (fun x => ⟨henergy A x, henergy B x⟩) (hbound hA hμA) (hbound hB hμB) hε1
  have hhA : x ∈ {x ∈ Icc (0 : ℝ) 2 | energy A x ≤ ε * 1} := ⟨hx, heA⟩
  have hhB : x ∈ {x ∈ Icc (0 : ℝ) 2 | energy B x ≤ ε * 1} := ⟨hx, heB⟩
  rw [hgood hA] at hhA
  rw [hgood hB] at hhB
  exact Set.disjoint_left.mp hAB hhA hhB
