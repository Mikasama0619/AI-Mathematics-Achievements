import Mathlib.Data.Finset.Card
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

theorem Conjectures.Goldbach.SynthB47RuzsaDistanceSymmetryAndTriangle : (letI := Classical.propDecidable;
∀ (A B C : Finset ℤ),
  A.Nonempty → B.Nonempty → C.Nonempty →
  let diff (X Y : Finset ℤ) : Finset ℤ := X.biUnion (fun x => Y.image (fun y => x - y));
  let dR (X Y : Finset ℤ) : ℝ := Real.log (((diff X Y).card : ℝ) / Real.sqrt ((X.card : ℝ) * (Y.card : ℝ)));
  (((diff A C).card : ℝ) * (B.card : ℝ) ≤ ((diff A B).card : ℝ) * ((diff B C).card : ℝ)) →
  dR A B = dR B A ∧ 0 ≤ dR A B ∧ dR A C ≤ dR A B + dR B C) := by
  intro A B C hA hB hC diff dR htri
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast hB.card_pos
  have hC_pos : (0 : ℝ) < (C.card : ℝ) := by exact_mod_cast hC.card_pos
  have hdiff_ge_left : ∀ X Y : Finset ℤ, Y.Nonempty → X.card ≤ (diff X Y).card := by
    intro X Y ⟨y0, hy0⟩
    have hsub : X.image (fun x => x - y0) ⊆ diff X Y := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
      simp only [diff, Finset.mem_biUnion, Finset.mem_image]
      exact ⟨x, hx, y0, hy0, rfl⟩
    calc X.card = (X.image (fun x => x - y0)).card :=
          (Finset.card_image_of_injective X (fun u v huv => by linarith)).symm
      _ ≤ (diff X Y).card := Finset.card_le_card hsub
  have hdiff_ge_right : ∀ X Y : Finset ℤ, X.Nonempty → Y.card ≤ (diff X Y).card := by
    intro X Y ⟨x0, hx0⟩
    have hsub : Y.image (fun y => x0 - y) ⊆ diff X Y := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
      simp only [diff, Finset.mem_biUnion, Finset.mem_image]
      exact ⟨x0, hx0, y, hy, rfl⟩
    calc Y.card = (Y.image (fun y => x0 - y)).card :=
          (Finset.card_image_of_injective Y (fun u v huv => by linarith)).symm
      _ ≤ (diff X Y).card := Finset.card_le_card hsub
  have hsymm_card : (diff A B).card = (diff B A).card := by
    have himg : diff B A = (diff A B).image (fun z => -z) := by
      ext z
      simp only [diff, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨b, hb, a, ha, rfl⟩
        exact ⟨a - b, ⟨a, ha, b, hb, rfl⟩, by ring⟩
      · rintro ⟨w, ⟨a, ha, b, hb, rfl⟩, rfl⟩
        exact ⟨b, hb, a, ha, by ring⟩
    rw [himg]
    exact (Finset.card_image_of_injective _ (fun u v huv => by linarith)).symm
  have hsymm : dR A B = dR B A := by
    simp only [dR, hsymm_card, mul_comm (A.card : ℝ) (B.card : ℝ)]
  have hAB_pos : (0 : ℝ) < ((diff A B).card : ℝ) := by
    have := hdiff_ge_left A B hB
    have : (A.card : ℝ) ≤ ((diff A B).card : ℝ) := by exact_mod_cast this
    linarith
  have hBC_pos : (0 : ℝ) < ((diff B C).card : ℝ) := by
    have := hdiff_ge_left B C hC
    have : (B.card : ℝ) ≤ ((diff B C).card : ℝ) := by exact_mod_cast this
    linarith
  have hAC_pos : (0 : ℝ) < ((diff A C).card : ℝ) := by
    have := hdiff_ge_left A C hC
    have : (A.card : ℝ) ≤ ((diff A C).card : ℝ) := by exact_mod_cast this
    linarith
  have hnonneg : 0 ≤ dR A B := by
    simp only [dR]
    apply Real.log_nonneg
    have hsqrt_pos : 0 < Real.sqrt ((A.card : ℝ) * (B.card : ℝ)) := by positivity
    rw [one_le_div hsqrt_pos]
    have h1 : (A.card : ℝ) ≤ ((diff A B).card : ℝ) := by exact_mod_cast hdiff_ge_left A B hB
    have h2 : (B.card : ℝ) ≤ ((diff A B).card : ℝ) := by exact_mod_cast hdiff_ge_right A B hA
    have hsq : (A.card : ℝ) * (B.card : ℝ) ≤ ((diff A B).card : ℝ) ^ 2 := by nlinarith
    calc Real.sqrt ((A.card : ℝ) * (B.card : ℝ))
        ≤ Real.sqrt (((diff A B).card : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = ((diff A B).card : ℝ) := Real.sqrt_sq (le_of_lt hAB_pos)
  refine ⟨hsymm, hnonneg, ?_⟩
  simp only [dR]
  have hqAB_pos : 0 < ((diff A B).card : ℝ) / Real.sqrt ((A.card : ℝ) * (B.card : ℝ)) := by positivity
  have hqBC_pos : 0 < ((diff B C).card : ℝ) / Real.sqrt ((B.card : ℝ) * (C.card : ℝ)) := by positivity
  have hqAC_pos : 0 < ((diff A C).card : ℝ) / Real.sqrt ((A.card : ℝ) * (C.card : ℝ)) := by positivity
  rw [← Real.log_mul (ne_of_gt hqAB_pos) (ne_of_gt hqBC_pos)]
  apply Real.log_le_log hqAC_pos
  have hsqrt_prod :
      Real.sqrt ((A.card : ℝ) * (B.card : ℝ)) * Real.sqrt ((B.card : ℝ) * (C.card : ℝ)) =
      (B.card : ℝ) * Real.sqrt ((A.card : ℝ) * (C.card : ℝ)) := by
    rw [Real.sqrt_mul (le_of_lt hA_pos), Real.sqrt_mul (le_of_lt hB_pos),
      Real.sqrt_mul (le_of_lt hA_pos)]
    have hBB : Real.sqrt (B.card : ℝ) * Real.sqrt (B.card : ℝ) = (B.card : ℝ) :=
      Real.mul_self_sqrt (le_of_lt hB_pos)
    calc Real.sqrt (A.card : ℝ) * Real.sqrt (B.card : ℝ) * (Real.sqrt (B.card : ℝ) * Real.sqrt (C.card : ℝ))
        = (Real.sqrt (B.card : ℝ) * Real.sqrt (B.card : ℝ)) * (Real.sqrt (A.card : ℝ) * Real.sqrt (C.card : ℝ)) := by ring
      _ = (B.card : ℝ) * (Real.sqrt (A.card : ℝ) * Real.sqrt (C.card : ℝ)) := by rw [hBB]
  rw [div_mul_div_comm, hsqrt_prod]
  have hden_pos : 0 < (B.card : ℝ) * Real.sqrt ((A.card : ℝ) * (C.card : ℝ)) := by positivity
  have hsqrtAC_pos : 0 < Real.sqrt ((A.card : ℝ) * (C.card : ℝ)) := by positivity
  rw [div_le_div_iff₀ hsqrtAC_pos hden_pos]
  nlinarith
