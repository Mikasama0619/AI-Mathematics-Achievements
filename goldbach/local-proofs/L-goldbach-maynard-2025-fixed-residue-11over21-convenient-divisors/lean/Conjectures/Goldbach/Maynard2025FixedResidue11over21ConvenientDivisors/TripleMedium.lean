import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleTrunc
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleBDH
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleSingle

/-
Sections 19 and 20. Medium conductors after truncating the smooth
three-factor progression discrepancy. Adapted from TripleSmoothPrep
by Meredith2328, Goldbach 10ed3398, source tree
d7456e0cedc64d3de1690f6d357eaca6a83f329f. Apache-2.0, see LICENSE.
The interval sieve bridge specializes WeakChen17693SmallFactorTail
Dispersion Range1, Goldbach 6644c37e. Its only large-sieve input is
MultiplicativeLargeSieve. No duplicate SwitchSqrt modules are imported.
The private trilinear development supplies all divisor moments,
totient estimates, and the arithmetic progression weights.
-/

namespace MaynardReduction.TripleSmooth
open Finset Filter
open MaynardReduction.TripleDispersion MaynardReduction.TripleBDH
open scoped BigOperators Classical
noncomputable section

private lemma medium_large_sieve_Ioc (F a b : ℕ) (hab : a ≤ b) (c : ℕ → ℂ) :
    (∑ f ∈ Finset.Icc 1 F,
      ∑ χ : DirichletCharacter ℂ f,
        if χ.IsPrimitive then ‖∑ k ∈ Finset.Ioc a b, c k * χ (k : ZMod f)‖ ^ 2 else 0) ≤
      (Real.pi * ((b - a : ℕ) : ℝ) + (F : ℝ) ^ 2) * ∑ k ∈ Finset.Ioc a b, ‖c k‖ ^ 2 := by
  have hls := Conjectures.Goldbach.MultiplicativeLargeSieve (a + 1) (b - a) F c
  have hinterval : Finset.Ico (a + 1) ((a + 1) + (b - a)) = Finset.Ioc a b := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_Ioc]; omega
  rw [hinterval] at hls
  have hle : (∑ f ∈ Finset.Icc 1 F,
      ∑ χ : DirichletCharacter ℂ f,
        if χ.IsPrimitive then ‖∑ k ∈ Finset.Ioc a b, c k * χ (k : ZMod f)‖ ^ 2 else 0) ≤
      ∑ q ∈ Finset.range F,
        (((q : ℝ) + 1) / (Nat.totient (q + 1) : ℝ)) *
          ∑ χ : DirichletCharacter ℂ (q + 1),
            if χ.IsPrimitive then ‖∑ k ∈ Finset.Ioc a b, c k * χ (k : ZMod (q + 1))‖ ^ 2 else 0 := by
    have hbij : (∑ f ∈ Finset.Icc 1 F,
        ∑ χ : DirichletCharacter ℂ f,
          if χ.IsPrimitive then ‖∑ k ∈ Finset.Ioc a b, c k * χ (k : ZMod f)‖ ^ 2 else 0) =
        ∑ q ∈ Finset.range F,
          ∑ χ : DirichletCharacter ℂ (q + 1),
            if χ.IsPrimitive then ‖∑ k ∈ Finset.Ioc a b, c k * χ (k : ZMod (q + 1))‖ ^ 2 else 0 := by
      refine Finset.sum_bij (fun f _ => f - 1) ?_ ?_ ?_ ?_
      · intro f hf
        have h1 := (Finset.mem_Icc.mp hf).1
        have h2 := (Finset.mem_Icc.mp hf).2
        exact Finset.mem_range.mpr (by omega)
      · intro f₁ hf₁ f₂ hf₂ heq
        have h1 := (Finset.mem_Icc.mp hf₁).1
        have h2 := (Finset.mem_Icc.mp hf₂).1
        omega
      · intro q hq
        have hqF : q < F := Finset.mem_range.mp hq
        exact ⟨q + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro f hf
        have h1 : f - 1 + 1 = f := by have := (Finset.mem_Icc.mp hf).1; omega
        rw [h1]
    rw [hbij]
    apply Finset.sum_le_sum
    intro q _
    have hge1 : (1 : ℝ) ≤ ((q : ℝ) + 1) / (Nat.totient (q + 1) : ℝ) := by
      have hphi_pos : (0 : ℝ) < (Nat.totient (q + 1) : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr (Nat.succ_pos q)
      rw [one_le_div hphi_pos]
      exact_mod_cast Nat.totient_le (q + 1)
    have hnn : 0 ≤ ∑ χ : DirichletCharacter ℂ (q + 1),
        if χ.IsPrimitive then ‖∑ k ∈ Finset.Ioc a b, c k * χ (k : ZMod (q + 1))‖ ^ 2 else 0 :=
      Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity)
    exact le_mul_of_one_le_left hnn hge1
  exact hle.trans hls

private lemma isUnit_intCast_of_coprime {a : ℤ} {q : ℕ} (hqa : Nat.Coprime q a.natAbs) :
    IsUnit (a : ZMod q) := by
  have hu : IsUnit (a.natAbs : ZMod q) := (ZMod.isUnit_iff_coprime a.natAbs q).mpr hqa.symm
  rcases Int.natAbs_eq a with hpos | hneg
  · rw [hpos, Int.cast_natCast]; exact hu
  · rw [hneg, Int.cast_neg, Int.cast_natCast]; exact hu.neg


private lemma apWeightC_eq_char_sum {a : ℤ} {q : ℕ} (hq : 1 ≤ q) (hqa : Nat.Coprime q a.natAbs) (n : ℕ) :
    apWeightC a q n =
      (1 / (Nat.totient q : ℂ)) *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
          χ (a : ZMod q)⁻¹ * χ (n : ZMod q) := by
  have hua : IsUnit (a : ZMod q) := isUnit_intCast_of_coprime hqa
  have hphi_ne : (Nat.totient q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hq).ne'
  have hsum_all : (∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q)⁻¹ * χ (n : ZMod q)) =
      if (a : ZMod q) = (n : ZMod q) then (Nat.totient q : ℂ) else 0 := by
    have : NeZero q := ⟨by omega⟩
    exact DirichletCharacter.sum_char_inv_mul_char_eq ℂ hua (n : ZMod q)
  have hsplit : (∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q)⁻¹ * χ (n : ZMod q)) =
      (1 : DirichletCharacter ℂ q) (a : ZMod q)⁻¹ * (1 : DirichletCharacter ℂ q) (n : ZMod q) +
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
          χ (a : ZMod q)⁻¹ * χ (n : ZMod q) := by
    have h1 := Finset.add_sum_erase Finset.univ
      (fun χ : DirichletCharacter ℂ q => χ (a : ZMod q)⁻¹ * χ (n : ZMod q))
      (Finset.mem_univ (1 : DirichletCharacter ℂ q))
    rw [← h1]; congr 1; refine sum_congr ?_ fun _ _ => rfl; ext χ; simp
  have h1_val : (1 : DirichletCharacter ℂ q) (a : ZMod q)⁻¹ * (1 : DirichletCharacter ℂ q) (n : ZMod q) =
      if Nat.Coprime n q then (1 : ℂ) else 0 := by
    have huinv : IsUnit ((a : ZMod q)⁻¹) :=
      ⟨⟨(a : ZMod q)⁻¹, (a : ZMod q), ZMod.inv_mul_of_unit _ hua, ZMod.mul_inv_of_unit _ hua⟩, rfl⟩
    rw [MulChar.one_apply huinv, one_mul]
    by_cases hcn : Nat.Coprime n q
    · simp [hcn, MulChar.one_apply ((ZMod.isUnit_iff_coprime n q).mpr hcn)]
    · simp [hcn, MulChar.map_nonunit _ (fun h => hcn ((ZMod.isUnit_iff_coprime n q).mp h))]
  have hdvd_iff : ((a : ZMod q) = (n : ZMod q)) ↔ ((q : ℤ) ∣ ((n : ℤ) - a)) := by
    have hcast : (n : ZMod q) = ((n : ℤ) : ZMod q) := (Int.cast_natCast n).symm
    rw [hcast, ZMod.intCast_eq_intCast_iff_dvd_sub]
  simp only [hdvd_iff] at hsum_all
  rw [h1_val] at hsplit
  have hne1 : (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
      χ (a : ZMod q)⁻¹ * χ (n : ZMod q)) =
      (if ((q : ℤ) ∣ ((n : ℤ) - a)) then (Nat.totient q : ℂ) else 0) -
        (if Nat.Coprime n q then (1 : ℂ) else 0) := by
    linear_combination hsum_all - hsplit
  rw [hne1]
  unfold apWeightC apWeightR
  split_ifs <;> push_cast <;> field_simp [hphi_ne] <;> ring



private lemma changeLevel_eq_coprime_ite {q f : ℕ} (hq : 1 ≤ q) (hfdvd : f ∣ q)
    (ψ : DirichletCharacter ℂ f) (n : ℕ) :
    (DirichletCharacter.changeLevel hfdvd ψ) (n : ZMod q) =
      if Nat.Coprime n (q / f) then ψ (n : ZMod f) else 0 := by
  have hf_pos : 0 < f := Nat.pos_of_dvd_of_pos hfdvd (by omega)
  let : NeZero q := ⟨by omega⟩
  let : NeZero f := ⟨by omega⟩
  have hmul : f * (q / f) = q := Nat.mul_div_cancel' hfdvd
  by_cases hcn : Nat.Coprime n q
  · have hcr : Nat.Coprime n (q / f) := by rw [← hmul] at hcn; exact (Nat.coprime_mul_iff_right.mp hcn).2
    simp only [eq_true hcr, ↓reduceIte]
    simpa only [Int.cast_natCast] using
      DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hfdvd (Nat.isCoprime_iff_coprime.mpr hcn)
  · have h0 : (DirichletCharacter.changeLevel hfdvd ψ) (n : ZMod q) = 0 :=
      MulChar.map_nonunit _ fun h => hcn ((ZMod.isUnit_iff_coprime n q).mp h)
    rw [h0]
    split_ifs with hcr
    · have hnf : ¬ Nat.Coprime n f := fun hcf => hcn (hmul ▸ hcf.mul_right hcr)
      exact (MulChar.map_nonunit _ fun h => hnf ((ZMod.isUnit_iff_coprime n f).mp h)).symm
    · rfl


private lemma card_dirichletChar_eq_totient {f : ℕ} (hf : 1 ≤ f) :
    Fintype.card (DirichletCharacter ℂ f) = Nat.totient f := by
  let : NeZero f := ⟨by omega⟩
  have h1inv : ((1 : ZMod f)⁻¹ : ZMod f) = 1 := by
    have := ZMod.mul_inv_of_unit (1 : ZMod f) isUnit_one
    rwa [one_mul] at this
  have h := DirichletCharacter.sum_char_inv_mul_char_eq ℂ (isUnit_one : IsUnit (1 : ZMod f)) (1 : ZMod f)
  simp only [h1inv, map_one, mul_one, ↓reduceIte, sum_const, card_univ, nsmul_eq_mul] at h
  exact Nat.cast_injective h


private lemma sum_primitive_char_range_eq_zero {f : ℕ} (hf : 2 ≤ f) (ψ : DirichletCharacter ℂ f)
    (hprim : ψ.IsPrimitive) :
    (∑ b ∈ Finset.range f, ψ (b : ZMod f)) = 0 := by
  let : NeZero f := ⟨by omega⟩
  have hne1 : ψ ≠ 1 := by
    intro h1
    have hc1 : ψ.conductor = 1 := DirichletCharacter.eq_one_iff_conductor_eq_one.mp h1
    have hcf : ψ.conductor = f := hprim
    omega
  have hex : ∃ u : (ZMod f)ˣ, ψ (u : ZMod f) ≠ 1 := by
    by_contra hall; push Not at hall
    apply hne1; ext u
    rw [hall u, MulChar.one_apply u.isUnit]
  obtain ⟨u, hu⟩ := hex
  have hsum_zmod : (∑ x : ZMod f, ψ x) = 0 := by
    have hmul : ψ (u : ZMod f) * (∑ x : ZMod f, ψ x) = ∑ x : ZMod f, ψ x := by
      rw [mul_sum]
      have h1 : (∑ x : ZMod f, ψ (u : ZMod f) * ψ x) = ∑ x : ZMod f, ψ ((u : ZMod f) * x) :=
        sum_congr rfl fun x _ => (map_mul ψ _ _).symm
      rw [h1]
      let e : ZMod f ≃ ZMod f :=
        { toFun := fun x => (u : ZMod f) * x
          invFun := fun x => ((u⁻¹ : (ZMod f)ˣ) : ZMod f) * x
          left_inv := fun x => by
            show ((u⁻¹ : (ZMod f)ˣ) : ZMod f) * ((u : ZMod f) * x) = x
            rw [← mul_assoc, Units.inv_mul, one_mul]
          right_inv := fun x => by
            show (u : ZMod f) * (((u⁻¹ : (ZMod f)ˣ) : ZMod f) * x) = x
            rw [← mul_assoc, Units.mul_inv, one_mul] }
      exact Fintype.sum_equiv e _ _ fun _ => rfl
    have h0 : (ψ (u : ZMod f) - 1) * (∑ x : ZMod f, ψ x) = 0 := by linear_combination hmul
    exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hu)
  rw [← hsum_zmod]
  refine Finset.sum_bij (fun b _ => (b : ZMod f)) ?_ ?_ ?_ ?_
  · intro _ _; exact mem_univ _
  · intro b₁ h₁ b₂ h₂ heq
    have hmod := (ZMod.natCast_eq_natCast_iff' b₁ b₂ f).mp heq
    rwa [Nat.mod_eq_of_lt (mem_range.mp h₁), Nat.mod_eq_of_lt (mem_range.mp h₂)] at hmod
  · intro x _
    exact ⟨x.val, mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩
  · intro _ _; rfl



set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma smoothTrunc_char_decomp_le (a : ℤ) (Q K M A' B' Δ' : ℝ) (_hQ : 1 ≤ Q)
    (d N' : ℕ) (ηt βt : ℕ → ℂ) :
    (∑ q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs),
      ‖smoothTruncSum a q d N' K M A' B' Δ' ηt βt‖) ≤
    ∑ r ∈ Finset.Icc 1 ⌊2 * Q⌋₊, ((1 : ℝ) / (Nat.totient r : ℝ)) *
      ∑ f ∈ Finset.Icc 2 (⌊2 * Q⌋₊ / r), ((1 : ℝ) / (Nat.totient f : ℝ)) *
        ∑ ψ : DirichletCharacter ℂ f,
          if ψ.IsPrimitive then
            ‖(∑ k ∈ dyadicIoc K, if Nat.Coprime k r then ηt k * ψ (k : ZMod f) else 0) *
             (∑ ℓ' ∈ Finset.Icc 1 N', if Nat.Coprime ℓ' r then TripleDivisor.trapBumpC A' B' Δ' (ℓ' : ℝ) * ψ (ℓ' : ZMod f) else 0)‖ *
            ‖∑ m ∈ dyadicIoc M, if Nat.Coprime m r then βt m * ψ (m : ZMod f) else 0‖
          else 0 := by
  let G (r f : ℕ) : ℝ :=
    ∑ ψ : DirichletCharacter ℂ f,
      if ψ.IsPrimitive then
        ‖(∑ k ∈ dyadicIoc K, if Nat.Coprime k r then ηt k * ψ (k : ZMod f) else 0) *
         (∑ ℓ' ∈ Finset.Icc 1 N', if Nat.Coprime ℓ' r then TripleDivisor.trapBumpC A' B' Δ' (ℓ' : ℝ) * ψ (ℓ' : ZMod f) else 0)‖ *
        ‖∑ m ∈ dyadicIoc M, if Nat.Coprime m r then βt m * ψ (m : ZMod f) else 0‖
      else 0
  have hper_q (q : ℕ) (hq : q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs)) :
      ‖smoothTruncSum a q d N' K M A' B' Δ' ηt βt‖ ≤
        ((1 : ℝ) / (Nat.totient q : ℝ)) * ∑ f ∈ q.divisors.filter (fun f => 2 ≤ f), G (q / f) f := by
    have hqa : Nat.Coprime q a.natAbs := (mem_filter.mp hq).2
    have hq1 : 1 ≤ q := by have := (mem_Ioc.mp (mem_filter.mp hq).1).1; omega
    have hexp : smoothTruncSum a q d N' K M A' B' Δ' ηt βt =
        (1 / (Nat.totient q : ℂ)) *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
            χ (a : ZMod q)⁻¹ * χ (d : ZMod q) *
              ((∑ k ∈ dyadicIoc K, ηt k * χ (k : ZMod q)) *
               (∑ ℓ' ∈ Finset.Icc 1 N', TripleDivisor.trapBumpC A' B' Δ' (ℓ' : ℝ) * χ (ℓ' : ZMod q))) *
              (∑ m ∈ dyadicIoc M, βt m * χ (m : ZMod q)) := by
      unfold smoothTruncSum
      simp_rw [apWeightC_eq_char_sum hq1 hqa]
      have hpull :
          (∑ k ∈ dyadicIoc K, ∑ m ∈ dyadicIoc M, ∑ ℓ' ∈ Finset.Icc 1 N',
            ηt k * βt m * TripleDivisor.trapBumpC A' B' Δ' (ℓ' : ℝ) *
              ((1 / (Nat.totient q : ℂ)) *
                ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
                  χ (a : ZMod q)⁻¹ * χ ((d * k * m * ℓ' : ℕ) : ZMod q))) =
          (1 / (Nat.totient q : ℂ)) *
            ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
              ∑ k ∈ dyadicIoc K, ∑ m ∈ dyadicIoc M, ∑ ℓ' ∈ Finset.Icc 1 N',
                ηt k * βt m * TripleDivisor.trapBumpC A' B' Δ' (ℓ' : ℝ) *
                  (χ (a : ZMod q)⁻¹ * χ ((d * k * m * ℓ' : ℕ) : ZMod q)) := by
        let Sχ : Finset (DirichletCharacter ℂ q) := Finset.univ.filter (fun χ => χ ≠ 1)
        let F (k m ℓ' : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
          ηt k * βt m * TripleDivisor.trapBumpC A' B' Δ' (ℓ' : ℝ) *
            (χ (a : ZMod q)⁻¹ * χ ((d * k * m * ℓ' : ℕ) : ZMod q))
        have h1 : ∀ (k m ℓ' : ℕ),
            ηt k * βt m * TripleDivisor.trapBumpC A' B' Δ' (ℓ' : ℝ) *
              ((1 / (Nat.totient q : ℂ)) *
                ∑ χ ∈ Sχ, χ (a : ZMod q)⁻¹ * χ ((d * k * m * ℓ' : ℕ) : ZMod q)) =
            (1 / (Nat.totient q : ℂ)) * ∑ χ ∈ Sχ, F k m ℓ' χ := by
          intro k m ℓ'; rw [mul_sum, mul_sum, mul_sum]
          refine sum_congr rfl fun χ _ => by dsimp only [F]; ring
        change (∑ k ∈ dyadicIoc K, ∑ m ∈ dyadicIoc M, ∑ ℓ' ∈ Finset.Icc 1 N',
            ηt k * βt m * TripleDivisor.trapBumpC A' B' Δ' (ℓ' : ℝ) *
              ((1 / (Nat.totient q : ℂ)) *
                ∑ χ ∈ Sχ, χ (a : ZMod q)⁻¹ * χ ((d * k * m * ℓ' : ℕ) : ZMod q))) =
          (1 / (Nat.totient q : ℂ)) * ∑ χ ∈ Sχ, ∑ k ∈ dyadicIoc K, ∑ m ∈ dyadicIoc M, ∑ ℓ' ∈ Finset.Icc 1 N', F k m ℓ' χ
        simp_rw [h1, ← mul_sum]
        congr 1
        have hswap1 : (∑ k ∈ dyadicIoc K, ∑ m ∈ dyadicIoc M, ∑ ℓ' ∈ Finset.Icc 1 N', ∑ χ ∈ Sχ, F k m ℓ' χ) =
            ∑ k ∈ dyadicIoc K, ∑ m ∈ dyadicIoc M, ∑ χ ∈ Sχ, ∑ ℓ' ∈ Finset.Icc 1 N', F k m ℓ' χ :=
          sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
        have hswap2 : (∑ k ∈ dyadicIoc K, ∑ m ∈ dyadicIoc M, ∑ χ ∈ Sχ, ∑ ℓ' ∈ Finset.Icc 1 N', F k m ℓ' χ) =
            ∑ k ∈ dyadicIoc K, ∑ χ ∈ Sχ, ∑ m ∈ dyadicIoc M, ∑ ℓ' ∈ Finset.Icc 1 N', F k m ℓ' χ :=
          sum_congr rfl fun _ _ => sum_comm
        rw [hswap1, hswap2, sum_comm]
      rw [hpull]
      congr 1; refine sum_congr rfl fun χ _ => ?_
      have hfac (k m ℓ' : ℕ) :
          ηt k * βt m * TripleDivisor.trapBumpC A' B' Δ' (ℓ' : ℝ) *
            (χ (a : ZMod q)⁻¹ * χ ((d * k * m * ℓ' : ℕ) : ZMod q)) =
          (χ (a : ZMod q)⁻¹ * χ (d : ZMod q)) *
            ((ηt k * χ (k : ZMod q)) * ((βt m * χ (m : ZMod q)) *
              (TripleDivisor.trapBumpC A' B' Δ' (ℓ' : ℝ) * χ (ℓ' : ZMod q)))) := by
        simp only [Nat.cast_mul, map_mul]; ring
      simp_rw [hfac, ← mul_sum, ← sum_mul]
      ring
    rw [hexp, norm_mul]
    have hphi_norm : ‖(1 : ℂ) / (Nat.totient q : ℂ)‖ = (1 : ℝ) / (Nat.totient q : ℝ) := by
      rw [one_div, norm_inv, Complex.norm_natCast, one_div]
    rw [hphi_norm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have htri :
        ‖∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
          χ (a : ZMod q)⁻¹ * χ (d : ZMod q) *
            ((∑ k ∈ dyadicIoc K, ηt k * χ (k : ZMod q)) *
             (∑ ℓ' ∈ Finset.Icc 1 N', TripleDivisor.trapBumpC A' B' Δ' (ℓ' : ℝ) * χ (ℓ' : ZMod q))) *
            (∑ m ∈ dyadicIoc M, βt m * χ (m : ZMod q))‖ ≤
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
          ‖(∑ k ∈ dyadicIoc K, ηt k * χ (k : ZMod q)) *
           (∑ ℓ' ∈ Finset.Icc 1 N', TripleDivisor.trapBumpC A' B' Δ' (ℓ' : ℝ) * χ (ℓ' : ZMod q))‖ *
          ‖∑ m ∈ dyadicIoc M, βt m * χ (m : ZMod q)‖ := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun χ _ => ?_)
      rw [norm_mul, norm_mul, norm_mul]
      have h1 : ‖χ (a : ZMod q)⁻¹‖ ≤ 1 := χ.norm_le_one _
      have h2 : ‖χ (d : ZMod q)‖ ≤ 1 := χ.norm_le_one _
      have h12 : ‖χ (a : ZMod q)⁻¹‖ * ‖χ (d : ZMod q)‖ ≤ 1 :=
        (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) h12) (norm_nonneg _)

    have hmaps : ∀ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
        χ.conductor ∈ q.divisors.filter (fun f => 2 ≤ f) := by
      intro χ hχ
      have hne1 : χ ≠ 1 := (mem_filter.mp hχ).2
      have hdvd : χ.conductor ∣ q := χ.conductor_dvd_level
      have hpos : 0 < χ.conductor := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hne1c : χ.conductor ≠ 1 := by
        intro hc1; apply hne1
        have heq := χ.changeLevel_primitiveCharacter
        have hp1 : χ.primitiveCharacter = 1 := by
          have : Subsingleton (DirichletCharacter ℂ χ.conductor) := by rw [hc1]; infer_instance
          exact Subsingleton.elim _ _
        rw [← heq, hp1, map_one]
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, by omega⟩, by omega⟩
    refine htri.trans ?_
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine sum_le_sum fun f hf => ?_
    have hfdvd : f ∣ q := (Nat.mem_divisors.mp (mem_filter.mp hf).1).1
    let fib := (Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1)).filter (fun χ => χ.conductor = f)
    let primF := Finset.univ.filter (fun ψ : DirichletCharacter ℂ f => ψ.IsPrimitive)
    have hfib_sub : fib ⊆ primF.image (DirichletCharacter.changeLevel hfdvd) := by
      intro χ hχ
      have hcf : χ.conductor = f := (mem_filter.mp hχ).2
      let ψ : DirichletCharacter ℂ f := hcf ▸ χ.primitiveCharacter
      have hψp : ψ.IsPrimitive := by subst hcf; exact χ.primitiveCharacter_isPrimitive
      have hψeq : DirichletCharacter.changeLevel hfdvd ψ = χ := by subst hcf; exact χ.changeLevel_primitiveCharacter
      exact mem_image.mpr ⟨ψ, mem_filter.mpr ⟨mem_univ _, hψp⟩, hψeq⟩
    dsimp only [G]
    rw [← sum_filter]
    calc _ ≤ ∑ χ ∈ primF.image (DirichletCharacter.changeLevel hfdvd),
            ‖(∑ k ∈ dyadicIoc K, ηt k * χ (k : ZMod q)) *
             (∑ ℓ' ∈ Finset.Icc 1 N', TripleDivisor.trapBumpC A' B' Δ' (ℓ' : ℝ) * χ (ℓ' : ZMod q))‖ *
            ‖∑ m ∈ dyadicIoc M, βt m * χ (m : ZMod q)‖ :=
          sum_le_sum_of_subset_of_nonneg hfib_sub fun _ _ _ => by positivity
      _ = ∑ ψ ∈ primF,
            ‖(∑ k ∈ dyadicIoc K, ηt k * (DirichletCharacter.changeLevel hfdvd ψ) (k : ZMod q)) *
             (∑ ℓ' ∈ Finset.Icc 1 N', TripleDivisor.trapBumpC A' B' Δ' (ℓ' : ℝ) *
               (DirichletCharacter.changeLevel hfdvd ψ) (ℓ' : ZMod q))‖ *
            ‖∑ m ∈ dyadicIoc M, βt m * (DirichletCharacter.changeLevel hfdvd ψ) (m : ZMod q)‖ := by
          have h_inj : Function.Injective (DirichletCharacter.changeLevel (R := ℂ) hfdvd) := by
            have : NeZero q := ⟨by omega⟩
            exact DirichletCharacter.changeLevel_injective hfdvd
          exact sum_image fun _ _ _ _ h => h_inj h
      _ = ∑ ψ ∈ primF,
            ‖(∑ k ∈ dyadicIoc K, if Nat.Coprime k (q / f) then ηt k * ψ (k : ZMod f) else 0) *
             (∑ ℓ' ∈ Finset.Icc 1 N', if Nat.Coprime ℓ' (q / f) then
                TripleDivisor.trapBumpC A' B' Δ' (ℓ' : ℝ) * ψ (ℓ' : ZMod f) else 0)‖ *
            ‖∑ m ∈ dyadicIoc M, if Nat.Coprime m (q / f) then βt m * ψ (m : ZMod f) else 0‖ := by
          refine sum_congr rfl fun ψ _ => ?_
          have hrw : ∀ (g : ℕ → ℂ) (s : Finset ℕ),
              (∑ n ∈ s, g n * (DirichletCharacter.changeLevel hfdvd ψ) (n : ZMod q)) =
              ∑ n ∈ s, if Nat.Coprime n (q / f) then g n * ψ (n : ZMod f) else 0 := fun g s =>
            sum_congr rfl fun n _ => by rw [changeLevel_eq_coprime_ite hq1 hfdvd ψ n]; split_ifs <;> ring
          rw [hrw, hrw, hrw]

  have hsubQ : (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs) ⊆ Finset.Icc 1 ⌊2 * Q⌋₊ := fun q hq => by
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp (mem_filter.mp hq).1; exact mem_Icc.mpr ⟨by omega, hhi⟩
  have hG_nn (r f : ℕ) : 0 ≤ G r f := sum_nonneg fun _ _ => by split_ifs <;> positivity
  have htot_split (q f : ℕ) (hq1 : 1 ≤ q) (hf2 : 2 ≤ f) (hfdvd : f ∣ q) :
      ((1 : ℝ) / (Nat.totient q : ℝ)) ≤ ((1 : ℝ) / (Nat.totient (q / f) : ℝ)) * ((1 : ℝ) / (Nat.totient f : ℝ)) := by
    have hmul : (q / f) * f = q := Nat.div_mul_cancel hfdvd
    have hr1 : 1 ≤ q / f := Nat.pos_of_ne_zero fun hz => by rw [hz, zero_mul] at hmul; omega
    have hp1 : 0 < Nat.totient (q / f) := Nat.totient_pos.mpr hr1
    have hp2 : 0 < Nat.totient f := Nat.totient_pos.mpr (by omega)
    have hge : (Nat.totient (q / f) : ℝ) * (Nat.totient f : ℝ) ≤ (Nat.totient q : ℝ) := by
      conv_rhs => rw [← hmul]
      exact_mod_cast Nat.totient_super_multiplicative (q / f) f
    rw [one_div_mul_one_div]
    exact one_div_le_one_div_of_le (by positivity) hge
  calc (∑ q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs),
          ‖smoothTruncSum a q d N' K M A' B' Δ' ηt βt‖)
      ≤ ∑ q ∈ Finset.Icc 1 ⌊2 * Q⌋₊, ((1 : ℝ) / (Nat.totient q : ℝ)) *
          ∑ f ∈ q.divisors.filter (fun f => 2 ≤ f), G (q / f) f :=
        (sum_le_sum hper_q).trans (sum_le_sum_of_subset_of_nonneg hsubQ fun _ _ _ =>
          mul_nonneg (by positivity) (sum_nonneg fun _ _ => hG_nn _ _))
    _ ≤ ∑ q ∈ Finset.Icc 1 ⌊2 * Q⌋₊, ∑ f ∈ q.divisors.filter (fun f => 2 ≤ f),
          ((1 : ℝ) / (Nat.totient (q / f) : ℝ)) * (((1 : ℝ) / (Nat.totient f : ℝ)) * G (q / f) f) := by
        refine sum_le_sum fun q hq => ?_
        rw [mul_sum]
        refine sum_le_sum fun f hf => ?_
        have h1 := htot_split q f (mem_Icc.mp hq).1 (mem_filter.mp hf).2 (Nat.mem_divisors.mp (mem_filter.mp hf).1).1
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right h1 (hG_nn _ _)
    _ = ∑ r ∈ Finset.Icc 1 ⌊2 * Q⌋₊, ((1 : ℝ) / (Nat.totient r : ℝ)) *
          ∑ f ∈ Finset.Icc 2 (⌊2 * Q⌋₊ / r), ((1 : ℝ) / (Nat.totient f : ℝ)) * G r f := by
        simp_rw [mul_sum]
        have hlhs := (Finset.sum_sigma (Finset.Icc 1 ⌊2 * Q⌋₊) (fun q => q.divisors.filter (fun f => 2 ≤ f))
          (fun x : Σ _ : ℕ, ℕ => ((1 : ℝ) / (Nat.totient (x.1 / x.2) : ℝ)) * (((1 : ℝ) / (Nat.totient x.2 : ℝ)) * G (x.1 / x.2) x.2))).symm
        have hrhs := (Finset.sum_sigma (Finset.Icc 1 ⌊2 * Q⌋₊) (fun r => Finset.Icc 2 (⌊2 * Q⌋₊ / r))
          (fun x : Σ _ : ℕ, ℕ => ((1 : ℝ) / (Nat.totient x.1 : ℝ)) * (((1 : ℝ) / (Nat.totient x.2 : ℝ)) * G x.1 x.2))).symm
        rw [hlhs, hrhs]
        refine Finset.sum_bij (fun x _ => ⟨x.1 / x.2, x.2⟩) ?_ ?_ ?_ ?_
        · rintro ⟨q, f⟩ hx
          obtain ⟨hqI, hfF⟩ := mem_sigma.mp hx
          dsimp only at hqI hfF
          obtain ⟨hq1, hqQ⟩ := mem_Icc.mp hqI
          obtain ⟨hfd, hf2⟩ := mem_filter.mp hfF
          have hfdvd : f ∣ q := (Nat.mem_divisors.mp hfd).1
          have hmul : (q / f) * f = q := Nat.div_mul_cancel hfdvd
          have hr1 : 1 ≤ q / f := Nat.pos_of_ne_zero fun hz => by rw [hz, zero_mul] at hmul; omega
          refine mem_sigma.mpr ⟨mem_Icc.mpr ⟨hr1, (Nat.div_le_self q f).trans hqQ⟩,
            mem_Icc.mpr ⟨hf2, (Nat.le_div_iff_mul_le hr1).mpr (by rw [mul_comm, hmul]; exact hqQ)⟩⟩
        · rintro ⟨q₁, f₁⟩ h₁ ⟨q₂, f₂⟩ h₂ heq
          have hf : f₁ = f₂ := by simpa using congrArg Sigma.snd heq
          subst hf
          have hdiv : q₁ / f₁ = q₂ / f₁ := by simpa using congrArg Sigma.fst heq
          have hd1 : f₁ ∣ q₁ := (Nat.mem_divisors.mp (mem_filter.mp (by simpa using (mem_sigma.mp h₁).2)).1).1
          have hd2 : f₁ ∣ q₂ := (Nat.mem_divisors.mp (mem_filter.mp (by simpa using (mem_sigma.mp h₂).2)).1).1
          have hq : q₁ = q₂ := by
            rw [← Nat.div_mul_cancel hd1, ← Nat.div_mul_cancel hd2, hdiv]
          subst hq; rfl
        · rintro ⟨r, f⟩ hy
          obtain ⟨hrI, hfI⟩ := mem_sigma.mp hy
          dsimp only at hrI hfI
          obtain ⟨hr1, hrQ⟩ := mem_Icc.mp hrI
          obtain ⟨hf2, hfdiv⟩ := mem_Icc.mp hfI
          have hrfQ : r * f ≤ ⌊2 * Q⌋₊ := (Nat.le_div_iff_mul_le (by omega)).mp hfdiv |> fun h => by rwa [mul_comm] at h
          have hrf1 : 1 ≤ r * f := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
          refine ⟨⟨r * f, f⟩, mem_sigma.mpr ⟨mem_Icc.mpr ⟨hrf1, hrfQ⟩,
            mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_left f r, Nat.ne_of_gt hrf1⟩, hf2⟩⟩, ?_⟩
          simp [Nat.mul_div_cancel r (by omega : 0 < f)]
        · rintro ⟨_, _⟩ _; rfl




set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma small_conductor_L_sum_le {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hzero : ∀ (q r N : ℕ), 1 ≤ q → r < q →
      ∀ (A B Δ : ℝ), 0 < Δ → 4 * Δ ≤ A → A ≤ B → B + 5 * Δ ≤ (N : ℝ) →
        ‖(∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % q = r), TripleDivisor.trapBumpC A B Δ (n : ℝ)) -
          (((B - A + 4 * Δ) / (q : ℝ) : ℝ) : ℂ)‖ ≤ C₀ * ((B - A + 4 * Δ) / Δ))
    {r f N' : ℕ} (hr : 1 ≤ r) (hf : 2 ≤ f) (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive)
    {A' B' Δ' W_bd : ℝ} (hΔ' : 0 < Δ') (hA4' : 4 * Δ' ≤ A') (hAB' : A' ≤ B') (hBN6' : B' + 6 * Δ' ≤ (N' : ℝ))
    (hW1 : (B' - A' + 4 * Δ') / Δ' ≤ W_bd) (hW2 : (N' : ℝ) / Δ' ≤ W_bd) :
    ‖∑ ℓ' ∈ Finset.Icc 1 N', if Nat.Coprime ℓ' r then TripleDivisor.trapBumpC A' B' Δ' (ℓ' : ℝ) * ψ (ℓ' : ZMod f) else 0‖ ≤
      (r.divisors.card : ℝ) * (C₀ * (f : ℝ) + 1) * W_bd := by
  let : NeZero f := ⟨by omega⟩

  have hmob :
      (∑ ℓ' ∈ Finset.Icc 1 N', if Nat.Coprime ℓ' r then TripleDivisor.trapBumpC A' B' Δ' (ℓ' : ℝ) * ψ (ℓ' : ZMod f) else 0) =
      ∑ e ∈ r.divisors, (ArithmeticFunction.moebius e : ℂ) * ψ (e : ZMod f) *
        ∑ u ∈ Finset.Icc 1 (N' / e),
          TripleDivisor.trapBumpC (A' / (e : ℝ)) (B' / (e : ℝ)) (Δ' / (e : ℝ)) (u : ℝ) * ψ (u : ZMod f) := by
    have hcop_ind (n : ℕ) : (if Nat.Coprime n r then (1 : ℂ) else 0) =
        ∑ e ∈ r.divisors, if e ∣ n then (ArithmeticFunction.moebius e : ℂ) else 0 := by
      have hgcd_pos : 0 < Nat.gcd n r := Nat.gcd_pos_of_pos_right n (by omega)
      have hfilt : r.divisors.filter (fun e => e ∣ n) = (Nat.gcd n r).divisors := by
        ext e; simp only [mem_filter, Nat.mem_divisors]
        exact ⟨fun ⟨⟨her, _⟩, hen⟩ => ⟨Nat.dvd_gcd hen her, hgcd_pos.ne'⟩,
          fun ⟨heg, _⟩ => ⟨⟨heg.trans (Nat.gcd_dvd_right n r), by omega⟩, heg.trans (Nat.gcd_dvd_left n r)⟩⟩
      rw [← sum_filter, hfilt]
      have h1 := congrArg (fun g : ArithmeticFunction ℤ => g (Nat.gcd n r)) ArithmeticFunction.moebius_mul_coe_zeta
      rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (f := fun x y =>
        ArithmeticFunction.moebius x * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) y)] at h1
      have hl : (∑ e ∈ (Nat.gcd n r).divisors,
          ArithmeticFunction.moebius e * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) (Nat.gcd n r / e)) =
          ∑ e ∈ (Nat.gcd n r).divisors, ArithmeticFunction.moebius e := by
        refine sum_congr rfl fun e he => ?_
        have hdvd := (Nat.mem_divisors.mp he).1
        have hq0 : Nat.gcd n r / e ≠ 0 := fun hz => by
          have hm := Nat.mul_div_cancel' hdvd; rw [hz, mul_zero] at hm; omega
        simp [ArithmeticFunction.zeta_apply, hq0]
      rw [hl, ArithmeticFunction.one_apply] at h1
      have hC : (∑ e ∈ (Nat.gcd n r).divisors, (ArithmeticFunction.moebius e : ℂ)) =
          ((if Nat.gcd n r = 1 then (1 : ℤ) else 0) : ℂ) := by exact_mod_cast h1
      rw [hC]; unfold Nat.Coprime; split_ifs <;> simp
    have h1 :
        (∑ ℓ' ∈ Finset.Icc 1 N', if Nat.Coprime ℓ' r then TripleDivisor.trapBumpC A' B' Δ' (ℓ' : ℝ) * ψ (ℓ' : ZMod f) else 0) =
        ∑ ℓ' ∈ Finset.Icc 1 N', ∑ e ∈ r.divisors,
          if e ∣ ℓ' then (ArithmeticFunction.moebius e : ℂ) * (TripleDivisor.trapBumpC A' B' Δ' (ℓ' : ℝ) * ψ (ℓ' : ZMod f)) else 0 := by
      refine sum_congr rfl fun ℓ' _ => ?_
      have hite : (if Nat.Coprime ℓ' r then TripleDivisor.trapBumpC A' B' Δ' (ℓ' : ℝ) * ψ (ℓ' : ZMod f) else 0) =
          (if Nat.Coprime ℓ' r then (1 : ℂ) else 0) * (TripleDivisor.trapBumpC A' B' Δ' (ℓ' : ℝ) * ψ (ℓ' : ZMod f)) := by
        split_ifs <;> ring
      rw [hite, hcop_ind ℓ', sum_mul]
      refine sum_congr rfl fun _ _ => by split_ifs <;> ring
    rw [h1, sum_comm]
    refine sum_congr rfl fun e he => ?_
    have he1 : 1 ≤ e := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp he).1 (by omega)
    have hepos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he1
    rw [← sum_filter, mul_sum]
    refine Finset.sum_bij (fun ℓ' _ => ℓ' / e) ?_ ?_ ?_ ?_
    · intro ℓ' hℓ'
      obtain ⟨hI, hdvd⟩ := mem_filter.mp hℓ'
      have hq1 : 1 ≤ ℓ' / e := Nat.pos_of_ne_zero fun hz => by
        have hm := Nat.mul_div_cancel' hdvd; rw [hz, mul_zero] at hm; have := (mem_Icc.mp hI).1; omega
      exact mem_Icc.mpr ⟨hq1, Nat.div_le_div_right (mem_Icc.mp hI).2⟩
    · intro x hx y hy h
      rw [← Nat.mul_div_cancel' (mem_filter.mp hx).2, ← Nat.mul_div_cancel' (mem_filter.mp hy).2, h]
    · intro u hu
      obtain ⟨hu1, huN⟩ := mem_Icc.mp hu
      have heu : e * u ≤ N' := (Nat.mul_le_mul_left e huN).trans (Nat.mul_div_le N' e)
      have heu1 : 1 ≤ e * u := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
      exact ⟨e * u, mem_filter.mpr ⟨mem_Icc.mpr ⟨heu1, heu⟩, dvd_mul_right e u⟩, Nat.mul_div_cancel_left u (by omega)⟩
    · intro ℓ' hℓ'
      have hdvd := (mem_filter.mp hℓ').2
      have hm : e * (ℓ' / e) = ℓ' := Nat.mul_div_cancel' hdvd
      have harg : (ℓ' : ℝ) = (e : ℝ) * ((ℓ' / e : ℕ) : ℝ) := by exact_mod_cast hm.symm
      have hcast : (ℓ' : ZMod f) = (e : ZMod f) * ((ℓ' / e : ℕ) : ZMod f) := by rw [← Nat.cast_mul, hm]
      rw [harg, trapBumpC_scale hepos hΔ', hcast, map_mul]; ring
  rw [hmob]

  have hW_nn : 0 ≤ W_bd := le_trans (div_nonneg (Nat.cast_nonneg N') hΔ'.le) hW2
  have hper_e (e : ℕ) (he : e ∈ r.divisors) :
      ‖(ArithmeticFunction.moebius e : ℂ) * ψ (e : ZMod f) *
        ∑ u ∈ Finset.Icc 1 (N' / e),
          TripleDivisor.trapBumpC (A' / (e : ℝ)) (B' / (e : ℝ)) (Δ' / (e : ℝ)) (u : ℝ) * ψ (u : ZMod f)‖ ≤
      (C₀ * (f : ℝ) + 1) * W_bd := by
    have he1 : 1 ≤ e := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp he).1 (by omega)
    have hepos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he1
    have hmu1 : ‖(ArithmeticFunction.moebius e : ℂ)‖ ≤ 1 := by
      by_cases hsq : Squarefree e
      · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; push_cast; simp
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp
    have hpre : ‖(ArithmeticFunction.moebius e : ℂ) * ψ (e : ZMod f)‖ ≤ 1 := by
      rw [norm_mul]; exact (mul_le_mul hmu1 (ψ.norm_le_one _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) hpre).trans ?_
    by_cases hsm : (e : ℝ) ≤ Δ'
    ·
      have hΔe : 0 < Δ' / (e : ℝ) := div_pos hΔ' hepos
      have hA4e : 4 * (Δ' / (e : ℝ)) ≤ A' / (e : ℝ) := by
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hA4' hepos.le
      have hABe : A' / (e : ℝ) ≤ B' / (e : ℝ) := div_le_div_of_nonneg_right hAB' hepos.le
      have hBNe : B' / (e : ℝ) + 5 * (Δ' / (e : ℝ)) ≤ ((N' / e : ℕ) : ℝ) := by
        have hlt : N' < e * (N' / e + 1) := by linarith only [Nat.lt_div_mul_add (a := N') (show 0 < e by omega)]
        have hltR : (N' : ℝ) < (e : ℝ) * (((N' / e : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
        have hdiv : (N' : ℝ) / (e : ℝ) - 1 < ((N' / e : ℕ) : ℝ) := by
          rw [sub_lt_iff_lt_add, div_lt_iff₀ hepos]; linarith only [hltR]
        have hstep : B' / (e : ℝ) + 5 * (Δ' / (e : ℝ)) ≤ (N' : ℝ) / (e : ℝ) - 1 := by
          rw [le_sub_iff_add_le, show B' / (e : ℝ) + 5 * (Δ' / (e : ℝ)) + 1 = (B' + 5 * Δ' + (e : ℝ)) / (e : ℝ) by
            field_simp [hepos.ne']]
          exact div_le_div_of_nonneg_right (by linarith only [hBN6', hsm]) hepos.le
        linarith only [hstep, hdiv]
      have hpart :
          (∑ u ∈ Finset.Icc 1 (N' / e),
            TripleDivisor.trapBumpC (A' / (e : ℝ)) (B' / (e : ℝ)) (Δ' / (e : ℝ)) (u : ℝ) * ψ (u : ZMod f)) =
          ∑ b ∈ Finset.range f, ψ (b : ZMod f) *
            ((∑ u ∈ (Finset.Icc 1 (N' / e)).filter (fun u => u % f = b),
                TripleDivisor.trapBumpC (A' / (e : ℝ)) (B' / (e : ℝ)) (Δ' / (e : ℝ)) (u : ℝ)) -
              ((((B' / (e : ℝ) - A' / (e : ℝ) + 4 * (Δ' / (e : ℝ))) / (f : ℝ)) : ℝ) : ℂ)) := by
        have hzero_main :
            (∑ b ∈ Finset.range f, ψ (b : ZMod f) *
              ((((B' / (e : ℝ) - A' / (e : ℝ) + 4 * (Δ' / (e : ℝ))) / (f : ℝ)) : ℝ) : ℂ)) = 0 := by
          rw [← sum_mul, sum_primitive_char_range_eq_zero hf ψ hprim, zero_mul]
        have hsub :
            (∑ b ∈ Finset.range f, ψ (b : ZMod f) *
              ((∑ u ∈ (Finset.Icc 1 (N' / e)).filter (fun u => u % f = b),
                  TripleDivisor.trapBumpC (A' / (e : ℝ)) (B' / (e : ℝ)) (Δ' / (e : ℝ)) (u : ℝ)) -
                ((((B' / (e : ℝ) - A' / (e : ℝ) + 4 * (Δ' / (e : ℝ))) / (f : ℝ)) : ℝ) : ℂ))) =
            ∑ b ∈ Finset.range f, ψ (b : ZMod f) *
              ∑ u ∈ (Finset.Icc 1 (N' / e)).filter (fun u => u % f = b),
                TripleDivisor.trapBumpC (A' / (e : ℝ)) (B' / (e : ℝ)) (Δ' / (e : ℝ)) (u : ℝ) := by
          simp_rw [mul_sub, sum_sub_distrib, hzero_main, sub_zero]
        rw [hsub]
        have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.Icc 1 (N' / e)) (t := Finset.range f)
          (g := fun u => u % f) (fun u _ => mem_range.mpr (Nat.mod_lt u (by omega)))
          (fun u => TripleDivisor.trapBumpC (A' / (e : ℝ)) (B' / (e : ℝ)) (Δ' / (e : ℝ)) (u : ℝ) * ψ (u : ZMod f))
        rw [← hfib]
        refine sum_congr rfl fun b _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun u hu => ?_
        have hmod : u % f = b := (mem_filter.mp hu).2
        have hcast : (u : ZMod f) = (b : ZMod f) := by rw [← hmod, ZMod.natCast_mod]
        rw [hcast]; ring
      rw [hpart]
      have hrat : (B' / (e : ℝ) - A' / (e : ℝ) + 4 * (Δ' / (e : ℝ))) / (Δ' / (e : ℝ)) = (B' - A' + 4 * Δ') / Δ' := by
        field_simp [hepos.ne', hΔ'.ne']
      calc ‖_‖ ≤ ∑ b ∈ Finset.range f, C₀ * ((B' - A' + 4 * Δ') / Δ') := by
            refine (norm_sum_le _ _).trans (sum_le_sum fun b hb => ?_)
            rw [norm_mul]
            refine (mul_le_of_le_one_left (norm_nonneg _) (ψ.norm_le_one _)).trans ?_
            simpa only [hrat] using hzero f b (N' / e) (by omega) (mem_range.mp hb)
              (A' / (e : ℝ)) (B' / (e : ℝ)) (Δ' / (e : ℝ)) hΔe hA4e hABe hBNe
        _ = C₀ * (f : ℝ) * ((B' - A' + 4 * Δ') / Δ') := by rw [sum_const, card_range, nsmul_eq_mul]; ring
        _ ≤ (C₀ * (f : ℝ) + 1) * W_bd :=
            mul_le_mul (by linarith only) hW1 (div_nonneg (by linarith only [hAB', hΔ']) hΔ'.le) (by positivity)
    ·
      have hgt : Δ' < (e : ℝ) := lt_of_not_ge hsm
      have hcard_le : ((N' / e : ℕ) : ℝ) ≤ W_bd := by
        have h1 : ((N' / e : ℕ) : ℝ) ≤ (N' : ℝ) / (e : ℝ) := by
          rw [le_div_iff₀ hepos]; exact_mod_cast Nat.div_mul_le_self N' e
        exact h1.trans ((div_le_div_of_nonneg_left (Nat.cast_nonneg _) hΔ' hgt.le).trans hW2)
      calc ‖∑ u ∈ Finset.Icc 1 (N' / e),
              TripleDivisor.trapBumpC (A' / (e : ℝ)) (B' / (e : ℝ)) (Δ' / (e : ℝ)) (u : ℝ) * ψ (u : ZMod f)‖
          ≤ ∑ _u ∈ Finset.Icc 1 (N' / e), (1 : ℝ) := by
            refine (norm_sum_le _ _).trans (sum_le_sum fun u _ => ?_)
            rw [norm_mul]
            exact (mul_le_mul (norm_trapBumpC_le_one (div_le_div_of_nonneg_right hAB' hepos.le) (div_pos hΔ' hepos) _)
              (ψ.norm_le_one _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
        _ = ((N' / e : ℕ) : ℝ) := by simp [Nat.card_Icc]
        _ ≤ W_bd := hcard_le
        _ ≤ (C₀ * (f : ℝ) + 1) * W_bd := le_mul_of_one_le_left hW_nn (by linarith only [show (0 : ℝ) ≤ C₀ * (f : ℝ) by positivity])
  exact (norm_sum_le _ _).trans ((sum_le_sum hper_e).trans_eq (by rw [sum_const, nsmul_eq_mul]; ring))




set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma large_conductor_dyadic_ls_le {F N' : ℕ} (hF : 1 ≤ F) (hN' : 1 ≤ N')
    {K M A' B' Δ' T : ℝ} (hK : 1 ≤ K) (hM : 1 ≤ M) (hAB' : A' ≤ B') (hΔ' : 0 < Δ') (hT : 0 ≤ T)
    (r : ℕ) (ηt βt : ℕ → ℂ)
    (hη : ∀ k ∈ dyadicIoc K, ‖ηt k‖ ≤ T) (hβ : ∀ m ∈ dyadicIoc M, ‖βt m‖ ≤ T) :
    let X₁ : ℕ := ⌊2 * K⌋₊ * N'
    (∑ f ∈ Finset.Ioc F (2 * F), ((1 : ℝ) / (Nat.totient f : ℝ)) *
      ∑ ψ : DirichletCharacter ℂ f,
        if ψ.IsPrimitive then
          ‖(∑ k ∈ dyadicIoc K, if Nat.Coprime k r then ηt k * ψ (k : ZMod f) else 0) *
           (∑ ℓ' ∈ Finset.Icc 1 N', if Nat.Coprime ℓ' r then TripleDivisor.trapBumpC A' B' Δ' (ℓ' : ℝ) * ψ (ℓ' : ZMod f) else 0)‖ *
          ‖∑ m ∈ dyadicIoc M, if Nat.Coprime m r then βt m * ψ (m : ZMod f) else 0‖
        else 0) ≤
    (2 * (1 + Real.log ((2 * F : ℕ) : ℝ)) / (F : ℝ)) *
      Real.sqrt ((4 * (X₁ : ℝ) + 4 * (F : ℝ) ^ 2) * (T ^ 2 * (X₁ : ℝ) * (Real.log (X₁ : ℝ) + 1) ^ 4)) *
      Real.sqrt ((4 * (2 * M) + 4 * (F : ℝ) ^ 2) * (T ^ 2 * (2 * M))) := by
  intro X₁
  have hFpos : (0 : ℝ) < (F : ℝ) := by exact_mod_cast hF
  have h2K1 : 1 ≤ ⌊2 * K⌋₊ := Nat.le_floor (by rw [Nat.cast_one]; linarith only [hK])
  have hX1_pos : 1 ≤ X₁ := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))

  let c_r (n : ℕ) : ℂ :=
    ∑ k ∈ dyadicIoc K, ∑ ℓ' ∈ Finset.Icc 1 N',
      if k * ℓ' = n ∧ Nat.Coprime k r ∧ Nat.Coprime ℓ' r then
        ηt k * TripleDivisor.trapBumpC A' B' Δ' (ℓ' : ℝ)
      else 0
  let b_r (m : ℕ) : ℂ := if Nat.Coprime m r then βt m else 0
  have hprod_eq (f : ℕ) (ψ : DirichletCharacter ℂ f) :
      (∑ k ∈ dyadicIoc K, if Nat.Coprime k r then ηt k * ψ (k : ZMod f) else 0) *
        (∑ ℓ' ∈ Finset.Icc 1 N', if Nat.Coprime ℓ' r then TripleDivisor.trapBumpC A' B' Δ' (ℓ' : ℝ) * ψ (ℓ' : ZMod f) else 0) =
      ∑ n ∈ Finset.Ioc 0 X₁, c_r n * ψ (n : ZMod f) := by
    have h1 : (∑ n ∈ Finset.Ioc 0 X₁, c_r n * ψ (n : ZMod f)) =
        ∑ k ∈ dyadicIoc K, ∑ ℓ' ∈ Finset.Icc 1 N', ∑ n ∈ Finset.Ioc 0 X₁,
          if k * ℓ' = n ∧ Nat.Coprime k r ∧ Nat.Coprime ℓ' r then
            ηt k * TripleDivisor.trapBumpC A' B' Δ' (ℓ' : ℝ) * ψ (n : ZMod f)
          else 0 := by
      dsimp only [c_r]
      have hmul : ∀ n : ℕ, (∑ k ∈ dyadicIoc K, ∑ ℓ' ∈ Finset.Icc 1 N',
          if k * ℓ' = n ∧ Nat.Coprime k r ∧ Nat.Coprime ℓ' r then
            ηt k * TripleDivisor.trapBumpC A' B' Δ' (ℓ' : ℝ) else 0) * ψ (n : ZMod f) =
          ∑ k ∈ dyadicIoc K, ∑ ℓ' ∈ Finset.Icc 1 N',
            if k * ℓ' = n ∧ Nat.Coprime k r ∧ Nat.Coprime ℓ' r then
              ηt k * TripleDivisor.trapBumpC A' B' Δ' (ℓ' : ℝ) * ψ (n : ZMod f) else 0 := by
        intro n; simp_rw [sum_mul]; refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by split_ifs <;> ring
      simp_rw [hmul]
      rw [sum_comm]; refine sum_congr rfl fun _ _ => sum_comm
    rw [h1, sum_mul]
    refine sum_congr rfl fun k hk => ?_
    rw [mul_sum]
    refine sum_congr rfl fun ℓ' hℓ' => ?_
    have hk1 : 1 ≤ k := by have := (mem_Ioc.mp hk).1; omega
    have hk2 : k ≤ ⌊2 * K⌋₊ := (mem_Ioc.mp hk).2
    have hℓ1 : 1 ≤ ℓ' := (mem_Icc.mp hℓ').1
    have hℓ2 : ℓ' ≤ N' := (mem_Icc.mp hℓ').2
    have hmem : k * ℓ' ∈ Finset.Ioc 0 X₁ :=
      mem_Ioc.mpr ⟨Nat.mul_pos (by omega) (by omega), Nat.mul_le_mul hk2 hℓ2⟩
    by_cases hck : Nat.Coprime k r
    · by_cases hcℓ : Nat.Coprime ℓ' r
      · simp only [eq_true hck, eq_true hcℓ, and_true, ↓reduceIte]
        rw [Finset.sum_ite_eq (Finset.Ioc 0 X₁) (k * ℓ')]
        simp only [hmem, ↓reduceIte, Nat.cast_mul, map_mul]; ring
      · simp only [eq_false hcℓ, and_false, ↓reduceIte, mul_zero, sum_const_zero]
    · simp only [eq_false hck, false_and, and_false, ↓reduceIte, zero_mul, sum_const_zero]
  have hb_eq (f : ℕ) (ψ : DirichletCharacter ℂ f) :
      (∑ m ∈ dyadicIoc M, if Nat.Coprime m r then βt m * ψ (m : ZMod f) else 0) =
      ∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, b_r m * ψ (m : ZMod f) :=
    sum_congr rfl fun m _ => by dsimp only [b_r]; split_ifs <;> ring

  have hc_l2 : (∑ n ∈ Finset.Ioc 0 X₁, ‖c_r n‖ ^ 2) ≤ T ^ 2 * (X₁ : ℝ) * (Real.log (X₁ : ℝ) + 1) ^ 4 := by
    have hpt (n : ℕ) (hn : n ∈ Finset.Ioc 0 X₁) : ‖c_r n‖ ≤ T * (n.divisors.card : ℝ) := by
      have hn1 : 1 ≤ n := (mem_Ioc.mp hn).1
      dsimp only [c_r]
      have h1 : ‖∑ k ∈ dyadicIoc K, ∑ ℓ' ∈ Finset.Icc 1 N',
            if k * ℓ' = n ∧ Nat.Coprime k r ∧ Nat.Coprime ℓ' r then
              ηt k * TripleDivisor.trapBumpC A' B' Δ' (ℓ' : ℝ) else 0‖ ≤
          ∑ k ∈ dyadicIoc K, ∑ ℓ' ∈ Finset.Icc 1 N', if k * ℓ' = n then T else 0 := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun k hk => (norm_sum_le _ _).trans (sum_le_sum fun ℓ' _ => ?_))
        split_ifs with h1 h2 h2
        · rw [norm_mul]
          exact (mul_le_mul (hη k hk) (norm_trapBumpC_le_one hAB' hΔ' _) (norm_nonneg _) hT).trans_eq (mul_one T)
        · exact absurd h1.1 h2
        · rw [norm_zero]; exact hT
        · rw [norm_zero]
      have hcnt : (∑ k ∈ dyadicIoc K, ∑ ℓ' ∈ Finset.Icc 1 N', if k * ℓ' = n then (1 : ℝ) else 0) ≤
          (n.divisors.card : ℝ) := by
        let S := (dyadicIoc K ×ˢ Finset.Icc 1 N').filter (fun p => p.1 * p.2 = n)
        have hS : (∑ k ∈ dyadicIoc K, ∑ ℓ' ∈ Finset.Icc 1 N', if k * ℓ' = n then (1 : ℝ) else 0) = (S.card : ℝ) := by
          change _ = (((dyadicIoc K ×ˢ Finset.Icc 1 N').filter (fun p => p.1 * p.2 = n)).card : ℝ)
          rw [← mul_one (((dyadicIoc K ×ˢ Finset.Icc 1 N').filter (fun p => p.1 * p.2 = n)).card : ℝ),
            ← nsmul_eq_mul, ← sum_const, sum_filter, sum_product]
        rw [hS]
        have hinj : Set.InjOn Prod.fst (S : Set (ℕ × ℕ)) := by
          rintro ⟨k₁, l₁⟩ h₁ ⟨k₂, l₂⟩ h₂ heq
          dsimp only at heq; subst heq
          have e1 := (mem_filter.mp h₁).2; have e2 := (mem_filter.mp h₂).2
          have hkpos : 0 < k₁ := Nat.pos_of_ne_zero fun hz => by rw [hz, zero_mul] at e1; omega
          have hl : l₁ = l₂ := Nat.eq_of_mul_eq_mul_left hkpos (e1.trans e2.symm)
          subst hl; rfl
        have hsub : S.image Prod.fst ⊆ n.divisors := fun k hk => by
          obtain ⟨⟨k, l⟩, hx, rfl⟩ := mem_image.mp hk
          exact Nat.mem_divisors.mpr ⟨⟨l, (mem_filter.mp hx).2.symm⟩, by omega⟩
        exact_mod_cast (card_image_of_injOn hinj).symm.le.trans (card_le_card hsub)
      refine h1.trans ?_
      have hrew : (∑ k ∈ dyadicIoc K, ∑ ℓ' ∈ Finset.Icc 1 N', if k * ℓ' = n then T else 0) =
          T * ∑ k ∈ dyadicIoc K, ∑ ℓ' ∈ Finset.Icc 1 N', if k * ℓ' = n then (1 : ℝ) else 0 := by
        rw [mul_sum]; refine sum_congr rfl fun _ _ => ?_
        rw [mul_sum]; refine sum_congr rfl fun _ _ => by split_ifs <;> ring
      rw [hrew]; exact mul_le_mul_of_nonneg_left hcnt hT
    have hIoc_eq : Finset.Ioc 0 X₁ = Finset.Icc 1 X₁ := by ext n; simp only [mem_Ioc, mem_Icc]; omega
    calc (∑ n ∈ Finset.Ioc 0 X₁, ‖c_r n‖ ^ 2)
        ≤ ∑ n ∈ Finset.Ioc 0 X₁, (T * (n.divisors.card : ℝ)) ^ 2 :=
          sum_le_sum fun n hn => pow_le_pow_left₀ (norm_nonneg _) (hpt n hn) 2
      _ = T ^ 2 * ∑ n ∈ Finset.Icc 1 X₁, (n.divisors.card : ℝ) ^ 2 := by
          rw [hIoc_eq, mul_sum]; refine sum_congr rfl fun _ _ => by ring
      _ ≤ T ^ 2 * ((X₁ : ℝ) * (Real.log (X₁ : ℝ) + 1) ^ 4) :=
          mul_le_mul_of_nonneg_left (sum_divisors_pow_le_log 2 hX1_pos) (sq_nonneg T)
      _ = T ^ 2 * (X₁ : ℝ) * (Real.log (X₁ : ℝ) + 1) ^ 4 := by ring
  have hb_l2 : (∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖b_r m‖ ^ 2) ≤ T ^ 2 * (2 * M) := by
    calc (∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖b_r m‖ ^ 2)
        ≤ ∑ _m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, T ^ 2 := sum_le_sum fun m hm => by
          dsimp only [b_r]; split_ifs
          · exact pow_le_pow_left₀ (norm_nonneg _) (hβ m hm) 2
          · simp [sq_nonneg T]
      _ = (((Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊).card : ℕ) : ℝ) * T ^ 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (2 * M) * T ^ 2 := mul_le_mul_of_nonneg_right
          ((Nat.cast_le.mpr (by simp only [Nat.card_Ioc]; omega)).trans (Nat.floor_le (by positivity))) (sq_nonneg T)
      _ = T ^ 2 * (2 * M) := by ring

  have hpull :
      (∑ f ∈ Finset.Ioc F (2 * F), ((1 : ℝ) / (Nat.totient f : ℝ)) *
        ∑ ψ : DirichletCharacter ℂ f,
          if ψ.IsPrimitive then
            ‖∑ n ∈ Finset.Ioc 0 X₁, c_r n * ψ (n : ZMod f)‖ *
            ‖∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, b_r m * ψ (m : ZMod f)‖
          else 0) ≤
      (2 * (1 + Real.log ((2 * F : ℕ) : ℝ)) / (F : ℝ)) *
        ∑ f ∈ Finset.Icc 1 (2 * F), ∑ ψ : DirichletCharacter ℂ f,
          if ψ.IsPrimitive then
            ‖∑ n ∈ Finset.Ioc 0 X₁, c_r n * ψ (n : ZMod f)‖ *
            ‖∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, b_r m * ψ (m : ZMod f)‖
          else 0 := by
    have hsub : Finset.Ioc F (2 * F) ⊆ Finset.Icc 1 (2 * F) := fun f hf => by
      obtain ⟨h1, h2⟩ := mem_Ioc.mp hf; exact mem_Icc.mpr ⟨by omega, h2⟩
    calc _ ≤ ∑ f ∈ Finset.Ioc F (2 * F), (2 * (1 + Real.log ((2 * F : ℕ) : ℝ)) / (F : ℝ)) *
            ∑ ψ : DirichletCharacter ℂ f,
              if ψ.IsPrimitive then
                ‖∑ n ∈ Finset.Ioc 0 X₁, c_r n * ψ (n : ZMod f)‖ *
                ‖∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, b_r m * ψ (m : ZMod f)‖
              else 0 := by
          refine sum_le_sum fun f hf => ?_
          obtain ⟨hFf, hf2F⟩ := mem_Ioc.mp hf
          have hf1 : 1 ≤ f := by omega
          have hfpos : (0 : ℝ) < (f : ℝ) := by exact_mod_cast hf1
          have htot := TripleDispersion.div_totient_le_two_mul_one_add_log f hf1
          have hlogf : Real.log (f : ℝ) ≤ Real.log ((2 * F : ℕ) : ℝ) :=
            Real.log_le_log hfpos (by exact_mod_cast hf2F)
          have hinv : (1 : ℝ) / (Nat.totient f : ℝ) ≤ 2 * (1 + Real.log ((2 * F : ℕ) : ℝ)) / (F : ℝ) := by
            have h1 : (1 : ℝ) / (Nat.totient f : ℝ) ≤ 2 * (1 + Real.log (f : ℝ)) / (f : ℝ) := by
              rw [div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.totient_pos.mpr hf1)) hfpos]
              have := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.totient_pos.mpr hf1))).mp htot
              linarith only [this]
            have h2 : 2 * (1 + Real.log (f : ℝ)) / (f : ℝ) ≤ 2 * (1 + Real.log ((2 * F : ℕ) : ℝ)) / (F : ℝ) :=
              div_le_div₀ (by positivity) (by linarith only [hlogf]) hFpos (by exact_mod_cast hFf.le)
            exact h1.trans h2
          exact mul_le_mul_of_nonneg_right hinv (sum_nonneg fun _ _ => by split_ifs <;> positivity)
      _ = (2 * (1 + Real.log ((2 * F : ℕ) : ℝ)) / (F : ℝ)) *
            ∑ f ∈ Finset.Ioc F (2 * F), ∑ ψ : DirichletCharacter ℂ f,
              if ψ.IsPrimitive then
                ‖∑ n ∈ Finset.Ioc 0 X₁, c_r n * ψ (n : ZMod f)‖ *
                ‖∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, b_r m * ψ (m : ZMod f)‖
              else 0 := (mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left
            (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sum_nonneg fun _ _ => by split_ifs <;> positivity)
            (by positivity)

  have hcs_ls :
      (∑ f ∈ Finset.Icc 1 (2 * F), ∑ ψ : DirichletCharacter ℂ f,
        if ψ.IsPrimitive then
          ‖∑ n ∈ Finset.Ioc 0 X₁, c_r n * ψ (n : ZMod f)‖ *
          ‖∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, b_r m * ψ (m : ZMod f)‖
        else 0) ≤
      Real.sqrt ((4 * (X₁ : ℝ) + 4 * (F : ℝ) ^ 2) * (T ^ 2 * (X₁ : ℝ) * (Real.log (X₁ : ℝ) + 1) ^ 4)) *
      Real.sqrt ((4 * (2 * M) + 4 * (F : ℝ) ^ 2) * (T ^ 2 * (2 * M))) := by
    let S_sig := (Finset.Icc 1 (2 * F)).sigma (fun f => (Finset.univ : Finset (DirichletCharacter ℂ f)))
    let A_fn (x : Σ f : ℕ, DirichletCharacter ℂ f) : ℝ :=
      if x.2.IsPrimitive then ‖∑ n ∈ Finset.Ioc 0 X₁, c_r n * x.2 (n : ZMod x.1)‖ else 0
    let B_fn (x : Σ f : ℕ, DirichletCharacter ℂ f) : ℝ :=
      if x.2.IsPrimitive then ‖∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, b_r m * x.2 (m : ZMod x.1)‖ else 0
    have hlhs : (∑ f ∈ Finset.Icc 1 (2 * F), ∑ ψ : DirichletCharacter ℂ f,
        if ψ.IsPrimitive then
          ‖∑ n ∈ Finset.Ioc 0 X₁, c_r n * ψ (n : ZMod f)‖ *
          ‖∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, b_r m * ψ (m : ZMod f)‖
        else 0) = ∑ x ∈ S_sig, A_fn x * B_fn x := by
      rw [Finset.sum_sigma]
      refine sum_congr rfl fun _ _ => sum_congr rfl fun ψ _ => by dsimp only [A_fn, B_fn]; split_ifs <;> ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S_sig A_fn B_fn
    have hA_sq : (∑ x ∈ S_sig, A_fn x ^ 2) ≤ (4 * (X₁ : ℝ) + 4 * (F : ℝ) ^ 2) * (T ^ 2 * (X₁ : ℝ) * (Real.log (X₁ : ℝ) + 1) ^ 4) := by
      have heq : (∑ x ∈ S_sig, A_fn x ^ 2) =
          ∑ f ∈ Finset.Icc 1 (2 * F), ∑ ψ : DirichletCharacter ℂ f,
            if ψ.IsPrimitive then ‖∑ n ∈ Finset.Ioc 0 X₁, c_r n * ψ (n : ZMod f)‖ ^ 2 else 0 := by
        rw [Finset.sum_sigma]
        refine sum_congr rfl fun _ _ => sum_congr rfl fun ψ _ => by dsimp only [A_fn]; split_ifs <;> simp
      rw [heq]
      have hls := medium_large_sieve_Ioc (2 * F) 0 X₁ (Nat.zero_le X₁) c_r
      have hpi4 : Real.pi * ((X₁ - 0 : ℕ) : ℝ) + ((2 * F : ℕ) : ℝ) ^ 2 ≤ 4 * (X₁ : ℝ) + 4 * (F : ℝ) ^ 2 := by
        simp only [Nat.sub_zero, Nat.cast_mul, Nat.cast_ofNat]
        have h1 : Real.pi * (X₁ : ℝ) ≤ 4 * (X₁ : ℝ) := mul_le_mul_of_nonneg_right Real.pi_lt_four.le (Nat.cast_nonneg _)
        linarith only [h1, show (2 * (F : ℝ)) ^ 2 = 4 * (F : ℝ) ^ 2 by ring]
      exact hls.trans (mul_le_mul hpi4 hc_l2 (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
    have hB_sq : (∑ x ∈ S_sig, B_fn x ^ 2) ≤ (4 * (2 * M) + 4 * (F : ℝ) ^ 2) * (T ^ 2 * (2 * M)) := by
      have heq : (∑ x ∈ S_sig, B_fn x ^ 2) =
          ∑ f ∈ Finset.Icc 1 (2 * F), ∑ ψ : DirichletCharacter ℂ f,
            if ψ.IsPrimitive then ‖∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, b_r m * ψ (m : ZMod f)‖ ^ 2 else 0 := by
        rw [Finset.sum_sigma]
        refine sum_congr rfl fun _ _ => sum_congr rfl fun ψ _ => by dsimp only [B_fn]; split_ifs <;> simp
      rw [heq]
      have hMle : ⌊M⌋₊ ≤ ⌊2 * M⌋₊ := Nat.floor_mono (by linarith only [hM])
      have hls := medium_large_sieve_Ioc (2 * F) ⌊M⌋₊ ⌊2 * M⌋₊ hMle b_r
      have hlen : ((⌊2 * M⌋₊ - ⌊M⌋₊ : ℕ) : ℝ) ≤ 2 * M :=
        (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le (by positivity))
      have hpi4 : Real.pi * ((⌊2 * M⌋₊ - ⌊M⌋₊ : ℕ) : ℝ) + ((2 * F : ℕ) : ℝ) ^ 2 ≤ 4 * (2 * M) + 4 * (F : ℝ) ^ 2 := by
        simp only [Nat.cast_mul, Nat.cast_ofNat]
        have h1 : Real.pi * ((⌊2 * M⌋₊ - ⌊M⌋₊ : ℕ) : ℝ) ≤ 4 * (2 * M) :=
          mul_le_mul Real.pi_lt_four.le hlen (Nat.cast_nonneg _) (by norm_num)
        linarith only [h1, show (2 * (F : ℝ)) ^ 2 = 4 * (F : ℝ) ^ 2 by ring]
      exact hls.trans (mul_le_mul hpi4 hb_l2 (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
    rw [hlhs]
    have h1 : (∑ x ∈ S_sig, A_fn x * B_fn x) ≤
        Real.sqrt (∑ x ∈ S_sig, A_fn x ^ 2) * Real.sqrt (∑ x ∈ S_sig, B_fn x ^ 2) := by
      rw [← Real.sqrt_mul (sum_nonneg fun _ _ => sq_nonneg _)]
      exact Real.le_sqrt_of_sq_le hcs
    exact h1.trans (mul_le_mul (Real.sqrt_le_sqrt hA_sq) (Real.sqrt_le_sqrt hB_sq) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hcongr :
      (∑ f ∈ Finset.Ioc F (2 * F), ((1 : ℝ) / (Nat.totient f : ℝ)) *
        ∑ ψ : DirichletCharacter ℂ f,
          if ψ.IsPrimitive then
            ‖(∑ k ∈ dyadicIoc K, if Nat.Coprime k r then ηt k * ψ (k : ZMod f) else 0) *
             (∑ ℓ' ∈ Finset.Icc 1 N', if Nat.Coprime ℓ' r then TripleDivisor.trapBumpC A' B' Δ' (ℓ' : ℝ) * ψ (ℓ' : ZMod f) else 0)‖ *
            ‖∑ m ∈ dyadicIoc M, if Nat.Coprime m r then βt m * ψ (m : ZMod f) else 0‖
          else 0) =
      ∑ f ∈ Finset.Ioc F (2 * F), ((1 : ℝ) / (Nat.totient f : ℝ)) *
        ∑ ψ : DirichletCharacter ℂ f,
          if ψ.IsPrimitive then
            ‖∑ n ∈ Finset.Ioc 0 X₁, c_r n * ψ (n : ZMod f)‖ *
            ‖∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, b_r m * ψ (m : ZMod f)‖
          else 0 := by
    refine sum_congr rfl fun f _ => congrArg _ (sum_congr rfl fun ψ _ => ?_)
    split_ifs <;> [rw [hprod_eq f ψ, hb_eq f ψ]; rfl]
  rw [hcongr]
  calc _ ≤ (2 * (1 + Real.log ((2 * F : ℕ) : ℝ)) / (F : ℝ)) *
          (Real.sqrt ((4 * (X₁ : ℝ) + 4 * (F : ℝ) ^ 2) * (T ^ 2 * (X₁ : ℝ) * (Real.log (X₁ : ℝ) + 1) ^ 4)) *
           Real.sqrt ((4 * (2 * M) + 4 * (F : ℝ) ^ 2) * (T ^ 2 * (2 * M)))) :=
        hpull.trans (mul_le_mul_of_nonneg_left hcs_ls (by positivity))
    _ = _ := by ring


private lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (t : ι → Finset α) (g : α → ℝ) (hg : ∀ a, 0 ≤ g a) :
    (∑ a ∈ s.biUnion t, g a) ≤ ∑ i ∈ s, ∑ a ∈ t i, g a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have hunion : (∑ a ∈ t i ∪ s.biUnion t, g a) ≤ (∑ a ∈ t i, g a) + ∑ a ∈ s.biUnion t, g a := by
      have h := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := g)
      have hnn : 0 ≤ ∑ a ∈ t i ∩ s.biUnion t, g a := sum_nonneg fun a _ => hg a
      linarith only [h, hnn]
    exact hunion.trans (add_le_add le_rfl ih)


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma stage3_small_conductors_le {ε c₂ C₀ x Q K L M A' B' Δ' : ℝ}
    {D_cut C_sm N' q_top F₀ : ℕ}
    (hε : 0 < ε) (hc₂ : 0 < c₂) (hC₀ : 0 < C₀)
    (hx16 : 16 ≤ x) (hQ : 1 ≤ Q) (hKpos : 0 < K) (_hLpos : 0 < L) (hMpos : 0 < M)
    (hLx_ge20 : 20 ≤ Real.log x + 1)
    (hc2_le : K * L * M ≤ c₂ * x) (hL : x ^ ε ≤ L)
    (hΔ'_pos : 0 < Δ') (hA4' : 4 * Δ' ≤ A') (hAB' : A' ≤ B') (hBN6' : B' + 6 * Δ' ≤ (N' : ℝ))
    (hW1 : (B' - A' + 4 * Δ') / Δ' ≤ 3 * (Real.log x + 1) ^ C_sm)
    (hW2 : (N' : ℝ) / Δ' ≤ 3 * (Real.log x + 1) ^ C_sm)
    (hqtop1 : 1 ≤ q_top) (hqtop_le : (q_top : ℝ) ≤ 2 * Q)
    (hF0_ge2 : 2 ≤ F₀) (hF0_le : (F₀ : ℝ) ≤ x ^ (ε / 4))
    (hlog2Q_le : Real.log (2 * Q) + 1 ≤ 2 * (Real.log x + 1))
    (hxl1' : (Real.log x + 1) ^ ((2 * D_cut + C_sm + 10 : ℕ) : ℝ) ≤ x ^ (ε / 20))
    (hxc'' : 100000 * (C₀ + 12) * (1 + c₂) ≤ x ^ (ε / 20))
    (hzero : ∀ (q r N : ℕ), 1 ≤ q → r < q → ∀ A B Δ : ℝ, 0 < Δ → 4 * Δ ≤ A → A ≤ B → B + 5 * Δ ≤ (N : ℝ) →
      ‖(∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % q = r), TripleDivisor.trapBumpC A B Δ (n : ℝ)) -
        (((B - A + 4 * Δ) / (q : ℝ) : ℝ) : ℂ)‖ ≤ C₀ * ((B - A + 4 * Δ) / Δ))
    (ηt βt : ℕ → ℂ)
    (hη : ∀ k ∈ dyadicIoc K, ‖ηt k‖ ≤ (Real.log x + 1) ^ D_cut)
    (hβ : ∀ m ∈ dyadicIoc M, ‖βt m‖ ≤ (Real.log x + 1) ^ D_cut) :
    (∑ r ∈ Finset.Icc 1 q_top, ((1 : ℝ) / (Nat.totient r : ℝ)) *
      ∑ f ∈ Finset.Icc 2 F₀, ((1 : ℝ) / (Nat.totient f : ℝ)) *
        ∑ ψ : DirichletCharacter ℂ f,
          if ψ.IsPrimitive then
            ‖(∑ k ∈ dyadicIoc K, if Nat.Coprime k r then ηt k * ψ (k : ZMod f) else 0) *
             (∑ ℓ' ∈ Finset.Icc 1 N', if Nat.Coprime ℓ' r then TripleDivisor.trapBumpC A' B' Δ' (ℓ' : ℝ) * ψ (ℓ' : ZMod f) else 0)‖ *
            ‖∑ m ∈ dyadicIoc M, if Nat.Coprime m r then βt m * ψ (m : ZMod f) else 0‖
          else 0) ≤
    (1 / 2 : ℝ) * x ^ (1 - ε / 40) := by
  have hxpos : 0 < x := by linarith only [hx16]
  set L_x : ℝ := Real.log x + 1
  let T : ℝ := L_x ^ D_cut
  let W_bd : ℝ := 3 * L_x ^ C_sm
  have hTnn : 0 ≤ T := by dsimp only [T]; positivity
  have hWnn : 0 ≤ W_bd := by dsimp only [W_bd]; positivity
  have hlog2Q_nn : 0 ≤ Real.log (2 * Q) := Real.log_nonneg (by linarith only [hQ])
  have hSK_bd (r f : ℕ) (ψ : DirichletCharacter ℂ f) :
      ‖∑ k ∈ dyadicIoc K, if Nat.Coprime k r then ηt k * ψ (k : ZMod f) else 0‖ ≤ 2 * K * T := by
    calc _ ≤ ∑ _k ∈ dyadicIoc K, T :=
          (norm_sum_le _ _).trans (sum_le_sum fun k hk => by
            split_ifs
            · rw [norm_mul]; exact (mul_le_mul (hη k hk) (ψ.norm_le_one _) (norm_nonneg _) hTnn).trans_eq (mul_one T)
            · simp [hTnn])
      _ = ((dyadicIoc K).card : ℝ) * T := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (2 * K) * T := mul_le_mul_of_nonneg_right
          ((Nat.cast_le.mpr (by unfold dyadicIoc; simp only [Nat.card_Ioc]; omega)).trans (Nat.floor_le (by positivity))) hTnn
  have hSM_bd (r f : ℕ) (ψ : DirichletCharacter ℂ f) :
      ‖∑ m ∈ dyadicIoc M, if Nat.Coprime m r then βt m * ψ (m : ZMod f) else 0‖ ≤ 2 * M * T := by
    calc _ ≤ ∑ _m ∈ dyadicIoc M, T :=
          (norm_sum_le _ _).trans (sum_le_sum fun m hm => by
            split_ifs
            · rw [norm_mul]; exact (mul_le_mul (hβ m hm) (ψ.norm_le_one _) (norm_nonneg _) hTnn).trans_eq (mul_one T)
            · simp [hTnn])
      _ = ((dyadicIoc M).card : ℝ) * T := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (2 * M) * T := mul_le_mul_of_nonneg_right
          ((Nat.cast_le.mpr (by unfold dyadicIoc; simp only [Nat.card_Ioc]; omega)).trans (Nat.floor_le (by positivity))) hTnn
  have hG_small (r f : ℕ) (hr : 1 ≤ r) (hf : 2 ≤ f) :
      ((1 : ℝ) / (Nat.totient f : ℝ)) *
        (∑ ψ : DirichletCharacter ℂ f,
          if ψ.IsPrimitive then
            ‖(∑ k ∈ dyadicIoc K, if Nat.Coprime k r then ηt k * ψ (k : ZMod f) else 0) *
             (∑ ℓ' ∈ Finset.Icc 1 N', if Nat.Coprime ℓ' r then TripleDivisor.trapBumpC A' B' Δ' (ℓ' : ℝ) * ψ (ℓ' : ZMod f) else 0)‖ *
            ‖∑ m ∈ dyadicIoc M, if Nat.Coprime m r then βt m * ψ (m : ZMod f) else 0‖
          else 0) ≤
        (4 * (K * M) * T ^ 2 * W_bd) * (r.divisors.card : ℝ) * (C₀ * (f : ℝ) + 1) := by
    have hphi_pos : (0 : ℝ) < (Nat.totient f : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
    have hG_le :
        (∑ ψ : DirichletCharacter ℂ f,
          if ψ.IsPrimitive then
            ‖(∑ k ∈ dyadicIoc K, if Nat.Coprime k r then ηt k * ψ (k : ZMod f) else 0) *
             (∑ ℓ' ∈ Finset.Icc 1 N', if Nat.Coprime ℓ' r then TripleDivisor.trapBumpC A' B' Δ' (ℓ' : ℝ) * ψ (ℓ' : ZMod f) else 0)‖ *
            ‖∑ m ∈ dyadicIoc M, if Nat.Coprime m r then βt m * ψ (m : ZMod f) else 0‖
          else 0) ≤
        (Nat.totient f : ℝ) * ((4 * (K * M) * T ^ 2 * W_bd) * (r.divisors.card : ℝ) * (C₀ * (f : ℝ) + 1)) := by
      calc _ ≤ ∑ _ψ : DirichletCharacter ℂ f,
              ((4 * (K * M) * T ^ 2 * W_bd) * (r.divisors.card : ℝ) * (C₀ * (f : ℝ) + 1)) := by
            refine sum_le_sum fun ψ _ => ?_
            split_ifs with hprim
            · rw [norm_mul]
              have hL_bd := small_conductor_L_sum_le hC₀ hzero hr hf ψ hprim hΔ'_pos hA4' hAB' hBN6' hW1 hW2
              calc _ ≤ ((2 * K * T) * ((r.divisors.card : ℝ) * (C₀ * (f : ℝ) + 1) * W_bd)) * (2 * M * T) :=
                    mul_le_mul (mul_le_mul (hSK_bd r f ψ) hL_bd (norm_nonneg _) (by positivity))
                      (hSM_bd r f ψ) (norm_nonneg _) (by positivity)
                _ = _ := by ring
            · positivity
        _ = (Fintype.card (DirichletCharacter ℂ f) : ℝ) * _ := by rw [sum_const, card_univ, nsmul_eq_mul]
        _ = (Nat.totient f : ℝ) * _ := by rw [card_dirichletChar_eq_totient (by omega)]
    calc _ ≤ ((1 : ℝ) / (Nat.totient f : ℝ)) * ((Nat.totient f : ℝ) *
            ((4 * (K * M) * T ^ 2 * W_bd) * (r.divisors.card : ℝ) * (C₀ * (f : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hG_le (by positivity)
      _ = _ := by field_simp [hphi_pos.ne']
  have hf_sum : (∑ f ∈ Finset.Icc 2 F₀, (C₀ * (f : ℝ) + 1)) ≤ (C₀ + 1) * x ^ (ε / 2) := by
    calc _ ≤ ∑ _f ∈ Finset.Icc 2 F₀, (C₀ + 1) * (F₀ : ℝ) := by
          refine sum_le_sum fun f hf => ?_
          have hfF : (f : ℝ) ≤ (F₀ : ℝ) := by exact_mod_cast (mem_Icc.mp hf).2
          have hF1 : (1 : ℝ) ≤ (F₀ : ℝ) := by exact_mod_cast (show 1 ≤ F₀ by omega)
          nlinarith only [hfF, hF1, hC₀]
      _ = ((Finset.Icc 2 F₀).card : ℝ) * ((C₀ + 1) * (F₀ : ℝ)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (F₀ : ℝ) * ((C₀ + 1) * (F₀ : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (show (Finset.Icc 2 F₀).card ≤ F₀ by rw [Nat.card_Icc]; omega)) (by positivity)
      _ = (C₀ + 1) * (F₀ : ℝ) ^ 2 := by ring
      _ ≤ (C₀ + 1) * (x ^ (ε / 4)) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hF0_le 2) (by positivity)
      _ = (C₀ + 1) * x ^ (ε / 2) := by
          rw [← Real.rpow_natCast (x ^ (ε / 4)) 2, ← Real.rpow_mul hxpos.le]; congr 2; ring
  have hr_sum : (∑ r ∈ Finset.Icc 1 q_top, (r.divisors.card : ℝ) / (Nat.totient r : ℝ)) ≤ 16 * L_x ^ 3 := by
    have hlogq : Real.log (q_top : ℝ) ≤ Real.log (2 * Q) :=
      Real.log_le_log (by exact_mod_cast hqtop1) hqtop_le
    calc (∑ r ∈ Finset.Icc 1 q_top, (r.divisors.card : ℝ) / (Nat.totient r : ℝ))
        ≤ ∑ r ∈ Finset.Icc 1 q_top, (2 * (Real.log (2 * Q) + 1)) * ((r.divisors.card : ℝ) ^ 1 / (r : ℝ)) := by
          refine sum_le_sum fun r hr => ?_
          have hr1 : 1 ≤ r := (mem_Icc.mp hr).1
          have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
          have htot := TripleDispersion.div_totient_le_two_mul_one_add_log r hr1
          have hrl : Real.log (r : ℝ) ≤ Real.log (2 * Q) :=
            (Real.log_le_log hrpos (by exact_mod_cast (mem_Icc.mp hr).2)).trans hlogq
          have hinv : (1 : ℝ) / (Nat.totient r : ℝ) ≤ 2 * (Real.log (2 * Q) + 1) / (r : ℝ) := by
            rw [div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.totient_pos.mpr hr1)) hrpos]
            have := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.totient_pos.mpr hr1))).mp htot
            have htnn : (0 : ℝ) ≤ (Nat.totient r : ℝ) := Nat.cast_nonneg _
            nlinarith only [this, hrl, htnn]
          rw [pow_one]
          calc (r.divisors.card : ℝ) / (Nat.totient r : ℝ) = (r.divisors.card : ℝ) * (1 / (Nat.totient r : ℝ)) := by ring
            _ ≤ (r.divisors.card : ℝ) * (2 * (Real.log (2 * Q) + 1) / (r : ℝ)) := mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg _)
            _ = (2 * (Real.log (2 * Q) + 1)) * ((r.divisors.card : ℝ) / (r : ℝ)) := by ring
      _ = (2 * (Real.log (2 * Q) + 1)) * ∑ r ∈ Finset.Icc 1 q_top, (r.divisors.card : ℝ) ^ 1 / (r : ℝ) := (mul_sum _ _ _).symm
      _ ≤ (2 * (Real.log (2 * Q) + 1)) * (Real.log (2 * Q) + 1) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ((sum_divisors_pow_div_le 1 q_top hqtop1).trans ?_)
            (by linarith only [hlog2Q_nn])
          exact pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity)
            ((harmonic_le_log_add_one hqtop1).trans (by linarith only [hlogq])) 2
      _ = 2 * (Real.log (2 * Q) + 1) ^ 3 := by ring
      _ ≤ 2 * (2 * L_x) ^ 3 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by linarith only [hlog2Q_nn]) hlog2Q_le 3) zero_le_two
      _ = 16 * L_x ^ 3 := by ring
  have hKM_le : K * M ≤ c₂ * x ^ (1 - ε) := by
    have h1 : K * M * x ^ ε ≤ c₂ * x :=
      (mul_le_mul_of_nonneg_left hL (by positivity)).trans (by linarith only [hc2_le])
    rw [show x ^ (1 - ε) = x / x ^ ε by rw [Real.rpow_sub hxpos, Real.rpow_one],
      ← mul_div_assoc, le_div_iff₀ (Real.rpow_pos_of_pos hxpos ε)]
    exact h1
  have h4KM : 4 * (K * M) * T ^ 2 * W_bd ≤ 4 * (c₂ * x ^ (1 - ε)) * T ^ 2 * W_bd :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hKM_le (by norm_num)) (sq_nonneg T)) hWnn
  calc _ ≤ ∑ r ∈ Finset.Icc 1 q_top, ((1 : ℝ) / (Nat.totient r : ℝ)) *
          ∑ f ∈ Finset.Icc 2 F₀, (4 * (K * M) * T ^ 2 * W_bd) * (r.divisors.card : ℝ) * (C₀ * (f : ℝ) + 1) :=
        sum_le_sum fun r hr => mul_le_mul_of_nonneg_left
          (sum_le_sum fun f hf => hG_small r f (mem_Icc.mp hr).1 (mem_Icc.mp hf).1) (by positivity)
    _ = (4 * (K * M) * T ^ 2 * W_bd) *
          (∑ r ∈ Finset.Icc 1 q_top, (r.divisors.card : ℝ) / (Nat.totient r : ℝ)) *
          (∑ f ∈ Finset.Icc 2 F₀, (C₀ * (f : ℝ) + 1)) := by
        have hpull : ∀ r : ℕ, ((1 : ℝ) / (Nat.totient r : ℝ)) *
            (∑ f ∈ Finset.Icc 2 F₀, (4 * (K * M) * T ^ 2 * W_bd) * (r.divisors.card : ℝ) * (C₀ * (f : ℝ) + 1)) =
            ((4 * (K * M) * T ^ 2 * W_bd) * ((r.divisors.card : ℝ) / (Nat.totient r : ℝ))) *
              (∑ f ∈ Finset.Icc 2 F₀, (C₀ * (f : ℝ) + 1)) := fun r => by
          rw [mul_sum, mul_sum]; refine sum_congr rfl fun _ _ => by ring
        simp_rw [hpull, ← sum_mul, ← mul_sum]
    _ ≤ (4 * (c₂ * x ^ (1 - ε)) * T ^ 2 * W_bd) * (16 * L_x ^ 3) * ((C₀ + 1) * x ^ (ε / 2)) :=
        mul_le_mul (mul_le_mul h4KM hr_sum (sum_nonneg fun _ _ => by positivity) (by positivity))
          hf_sum (sum_nonneg fun _ _ => by positivity) (by positivity)
    _ = (192 * (C₀ + 1) * c₂) * L_x ^ (2 * D_cut + C_sm + 3) * x ^ (1 - ε / 2) := by
        dsimp only [T, W_bd]
        have hpow : (L_x ^ D_cut) ^ 2 * L_x ^ C_sm * L_x ^ 3 = L_x ^ (2 * D_cut + C_sm + 3) := by
          rw [← pow_mul, mul_comm D_cut 2, ← pow_add, ← pow_add]
        have hxr : x ^ (1 - ε) * x ^ (ε / 2) = x ^ (1 - ε / 2) := by rw [← Real.rpow_add hxpos]; congr 1; ring
        calc (4 * (c₂ * x ^ (1 - ε)) * (L_x ^ D_cut) ^ 2 * (3 * L_x ^ C_sm)) * (16 * L_x ^ 3) * ((C₀ + 1) * x ^ (ε / 2))
            = (192 * (C₀ + 1) * c₂) * ((L_x ^ D_cut) ^ 2 * L_x ^ C_sm * L_x ^ 3) * (x ^ (1 - ε) * x ^ (ε / 2)) := by ring
          _ = _ := by rw [hpow, hxr]
    _ ≤ ((1 / 2 : ℝ) * x ^ (ε / 20)) * x ^ (ε / 20) * x ^ (1 - ε / 2) := by
        have hC : 192 * (C₀ + 1) * c₂ ≤ (1 / 2 : ℝ) * x ^ (ε / 20) := by
          have : 2 * (192 * (C₀ + 1) * c₂) ≤ 100000 * (C₀ + 12) * (1 + c₂) := by nlinarith only [hC₀, hc₂]
          linarith only [this, hxc'']
        have hL_p : L_x ^ (2 * D_cut + C_sm + 3) ≤ x ^ (ε / 20) :=
          (pow_le_pow_right₀ (n := 2 * D_cut + C_sm + 10) (by linarith only [hLx_ge20]) (by omega)).trans
            (by simpa only [Real.rpow_natCast] using hxl1')
        exact mul_le_mul_of_nonneg_right (mul_le_mul hC hL_p (by positivity) (by positivity)) (Real.rpow_nonneg hxpos.le _)
    _ = (1 / 2 : ℝ) * x ^ (1 - 2 * ε / 5) := by
        rw [mul_assoc, mul_assoc, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; congr 2; ring
    _ ≤ (1 / 2 : ℝ) * x ^ (1 - ε / 40) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε])) (by norm_num)


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma stage3_large_conductors_le {ε c₂ C₀ x Q K L M A' B' Δ' : ℝ}
    {D_cut C_sm N' q_top F₀ : ℕ}
    (hε : 0 < ε) (hc₂ : 0 < c₂) (hC₀ : 0 < C₀)
    (hx16 : 16 ≤ x) (hQ : 1 ≤ Q) (hK1 : 1 ≤ K) (hM1 : 1 ≤ M)
    (hK : x ^ ε ≤ K) (hL : x ^ ε ≤ L) (hM : x ^ ε ≤ M)
    (hlogx_ge : 20 + Real.log (24 * c₂ + 2) ≤ Real.log x)
    (hc2_le : K * L * M ≤ c₂ * x) (hQ_sq_le : Q ^ 2 ≤ c₂ * x ^ (1 - 9 * ε / 8))
    (hΔ'_pos : 0 < Δ') (hAB' : A' ≤ B') (hN'_ge1 : 1 ≤ N') (hN'_le_3L : (N' : ℝ) ≤ 3 * L)
    (hqtop1 : 1 ≤ q_top) (hqtop_le : (q_top : ℝ) ≤ 2 * Q)
    (hF0_ge2 : 2 ≤ F₀) (hF0_ge_half : x ^ (ε / 4) / 2 ≤ (F₀ : ℝ))
    (hlog4Q_le : Real.log (4 * Q) + 1 ≤ 2 * (Real.log x + 1))
    (hlog2Q_le : Real.log (2 * Q) + 1 ≤ 2 * (Real.log x + 1))
    (hxl1' : (Real.log x + 1) ^ ((2 * D_cut + C_sm + 10 : ℕ) : ℝ) ≤ x ^ (ε / 20))
    (hxc'' : 100000 * (C₀ + 12) * (1 + c₂) ≤ x ^ (ε / 20))
    (ηt βt : ℕ → ℂ)
    (hη : ∀ k ∈ dyadicIoc K, ‖ηt k‖ ≤ (Real.log x + 1) ^ D_cut)
    (hβ : ∀ m ∈ dyadicIoc M, ‖βt m‖ ≤ (Real.log x + 1) ^ D_cut) :
    (∑ r ∈ Finset.Icc 1 q_top, ((1 : ℝ) / (Nat.totient r : ℝ)) *
      ∑ f ∈ Finset.Ioc F₀ q_top, ((1 : ℝ) / (Nat.totient f : ℝ)) *
        ∑ ψ : DirichletCharacter ℂ f,
          if ψ.IsPrimitive then
            ‖(∑ k ∈ dyadicIoc K, if Nat.Coprime k r then ηt k * ψ (k : ZMod f) else 0) *
             (∑ ℓ' ∈ Finset.Icc 1 N', if Nat.Coprime ℓ' r then TripleDivisor.trapBumpC A' B' Δ' (ℓ' : ℝ) * ψ (ℓ' : ZMod f) else 0)‖ *
            ‖∑ m ∈ dyadicIoc M, if Nat.Coprime m r then βt m * ψ (m : ZMod f) else 0‖
          else 0) ≤
    (1 / 2 : ℝ) * x ^ (1 - ε / 40) := by
  have hxpos : 0 < x := by linarith only [hx16]
  have hKpos : 0 < K := by linarith only [hK1]
  have hLpos : 0 < L := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos ε) hL
  have hMpos : 0 < M := by linarith only [hM1]
  have hlog24_nn : 0 ≤ Real.log (24 * c₂ + 2) := Real.log_nonneg (by linarith only [hc₂])
  set L_x : ℝ := Real.log x + 1
  have hLx_ge20 : 20 ≤ L_x := by dsimp only [L_x]; linarith only [hlogx_ge, hlog24_nn]
  let T : ℝ := L_x ^ D_cut
  have hTnn : 0 ≤ T := by dsimp only [T]; positivity
  let G (r f : ℕ) : ℝ :=
    ∑ ψ : DirichletCharacter ℂ f,
      if ψ.IsPrimitive then
        ‖(∑ k ∈ dyadicIoc K, if Nat.Coprime k r then ηt k * ψ (k : ZMod f) else 0) *
         (∑ ℓ' ∈ Finset.Icc 1 N', if Nat.Coprime ℓ' r then TripleDivisor.trapBumpC A' B' Δ' (ℓ' : ℝ) * ψ (ℓ' : ZMod f) else 0)‖ *
        ‖∑ m ∈ dyadicIoc M, if Nat.Coprime m r then βt m * ψ (m : ZMod f) else 0‖
      else 0
  have hG_nn (r f : ℕ) : 0 ≤ G r f := sum_nonneg fun _ _ => by split_ifs <;> positivity
  change (∑ r ∈ Finset.Icc 1 q_top, ((1 : ℝ) / (Nat.totient r : ℝ)) *
    ∑ f ∈ Finset.Ioc F₀ q_top, ((1 : ℝ) / (Nat.totient f : ℝ)) * G r f) ≤ _
  by_cases hleF0 : q_top ≤ F₀
  · have hemp : Finset.Ioc F₀ q_top = ∅ := by ext f; simp only [mem_Ioc, notMem_empty, iff_false]; omega
    rw [hemp]; simp; positivity
  · have hltF0 : F₀ < q_top := lt_of_not_ge hleF0
    have hdiv_pos : 1 ≤ q_top / F₀ := Nat.div_pos hltF0.le (by omega)
    let J_d : ℕ := Nat.log 2 (q_top / F₀) + 1
    have hcov : Finset.Ioc F₀ q_top ⊆ (Finset.range J_d).biUnion (fun j => Finset.Ioc (F₀ * 2 ^ j) (2 * (F₀ * 2 ^ j))) := by
      intro f hf
      obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hf
      let j : ℕ := Nat.log 2 ((f - 1) / F₀)
      have h1le : 1 ≤ (f - 1) / F₀ := Nat.div_pos (by omega) (by omega)
      have hjlt : j < J_d := by
        dsimp only [j, J_d]
        have hle1 : (f - 1) / F₀ ≤ q_top / F₀ := Nat.div_le_div_right (by omega)
        exact Nat.lt_succ_of_le (Nat.log_mono_right hle1)
      refine mem_biUnion.mpr ⟨j, mem_range.mpr hjlt, mem_Ioc.mpr ⟨?_, ?_⟩⟩
      · have hpow : 2 ^ j ≤ (f - 1) / F₀ := Nat.pow_log_le_self 2 (by omega)
        have hmul : F₀ * 2 ^ j ≤ f - 1 := (Nat.mul_le_mul_left F₀ hpow).trans (Nat.mul_div_le (f - 1) F₀)
        omega
      · have hpow : (f - 1) / F₀ < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
        have hmul : f - 1 < F₀ * ((f - 1) / F₀ + 1) := by
          have := Nat.lt_div_mul_add (a := f - 1) (show 0 < F₀ by omega)
          rw [mul_comm] at this; linarith only [this]
        have hmul2 : F₀ * ((f - 1) / F₀ + 1) ≤ F₀ * 2 ^ (j + 1) := Nat.mul_le_mul_left F₀ hpow
        have h2eq : F₀ * 2 ^ (j + 1) = 2 * (F₀ * 2 ^ j) := by rw [pow_succ]; ring
        omega
    have hJd_le : (J_d : ℝ) ≤ 4 * L_x := by
      have hpow : 2 ^ Nat.log 2 (q_top / F₀) ≤ q_top :=
        (Nat.pow_log_le_self 2 (by omega)).trans (Nat.div_le_self q_top F₀)
      have hpowR : (2 : ℝ) ^ Nat.log 2 (q_top / F₀) ≤ 2 * Q :=
        (by exact_mod_cast hpow : (2 : ℝ) ^ Nat.log 2 (q_top / F₀) ≤ (q_top : ℝ)).trans hqtop_le
      have hlog := Real.log_le_log (by positivity) hpowR
      rw [Real.log_pow] at hlog
      have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
      have hnat : ((Nat.log 2 (q_top / F₀) : ℕ) : ℝ) ≤ 2 * Real.log (2 * Q) := by nlinarith only [hlog, hlog2]
      dsimp only [J_d]; push_cast; linarith only [hnat, hlog2Q_le, hLx_ge20]
    let X₁ : ℕ := ⌊2 * K⌋₊ * N'
    have hX1_le : (X₁ : ℝ) ≤ 6 * K * L := by
      dsimp only [X₁]; push_cast
      calc ((⌊2 * K⌋₊ : ℕ) : ℝ) * (N' : ℝ) ≤ (2 * K) * (3 * L) :=
            mul_le_mul (Nat.floor_le (by positivity)) hN'_le_3L (Nat.cast_nonneg _) (by positivity)
        _ = 6 * K * L := by ring
    have hX1M : (X₁ : ℝ) * M ≤ 6 * c₂ * x := by
      calc (X₁ : ℝ) * M ≤ (6 * K * L) * M := mul_le_mul_of_nonneg_right hX1_le hMpos.le
        _ = 6 * (K * L * M) := by ring
        _ ≤ 6 * c₂ * x := by linarith only [hc2_le]
    have hX1_le_x : (X₁ : ℝ) ≤ (24 * c₂ + 2) * x := by nlinarith only [hX1M, hM1, hx16, hc₂]
    have hlogX1 : Real.log (X₁ : ℝ) + 1 ≤ 2 * L_x := by
      have hX1_pos : (0 : ℝ) < (X₁ : ℝ) := by
        have h2K : 1 ≤ ⌊2 * K⌋₊ := Nat.le_floor (by rw [Nat.cast_one]; linarith only [hK1])
        exact_mod_cast Nat.mul_pos h2K hN'_ge1
      have h1 := Real.log_le_log hX1_pos hX1_le_x
      rw [Real.log_mul (by positivity) hxpos.ne'] at h1
      dsimp only [L_x]; linarith only [h1, hlogx_ge, hlog24_nn]
    have hblock_le (r j : ℕ) (hj : j ∈ Finset.range J_d) :
        (∑ f ∈ Finset.Ioc (F₀ * 2 ^ j) (2 * (F₀ * 2 ^ j)), ((1 : ℝ) / (Nat.totient f : ℝ)) * G r f) ≤
          1536 * L_x ^ 3 * T ^ 2 * (12 * c₂ * x ^ (1 - ε / 4)) := by
      let F : ℕ := F₀ * 2 ^ j
      have hF1 : 1 ≤ F := Nat.mul_pos (by omega) (by positivity)
      have hF_ge : x ^ (ε / 4) / 2 ≤ (F : ℝ) :=
        hF0_ge_half.trans (by exact_mod_cast Nat.le_mul_of_pos_right F₀ (by positivity : 0 < 2 ^ j))
      have hF_le : (F : ℝ) ≤ 2 * Q := by
        have hjle : j ≤ Nat.log 2 (q_top / F₀) := by have := mem_range.mp hj; dsimp only [J_d] at this; omega
        have hpow : 2 ^ j ≤ q_top / F₀ := (Nat.pow_le_pow_right (by norm_num) hjle).trans (Nat.pow_log_le_self 2 (by omega))
        have hmul : F ≤ q_top := (Nat.mul_le_mul_left F₀ hpow).trans (Nat.mul_div_le q_top F₀)
        exact (by exact_mod_cast hmul : (F : ℝ) ≤ (q_top : ℝ)).trans hqtop_le
      have hFpos : (0 : ℝ) < (F : ℝ) := by exact_mod_cast hF1
      have hls := large_conductor_dyadic_ls_le hF1 hN'_ge1 hK1 hM1 hAB' hΔ'_pos hTnn r ηt βt hη hβ
      have hlog2F : 1 + Real.log ((2 * F : ℕ) : ℝ) ≤ 2 * L_x := by
        have h1 : ((2 * F : ℕ) : ℝ) ≤ 4 * Q := by push_cast; linarith only [hF_le]
        have h2 := Real.log_le_log (by exact_mod_cast (show 0 < 2 * F by omega)) h1
        linarith only [h2, hlog4Q_le]
      have hsqA : Real.sqrt ((4 * (X₁ : ℝ) + 4 * (F : ℝ) ^ 2) * (T ^ 2 * (X₁ : ℝ) * (Real.log (X₁ : ℝ) + 1) ^ 4)) ≤
          (2 * Real.sqrt (X₁ : ℝ) + 2 * (F : ℝ)) * (T * Real.sqrt (X₁ : ℝ) * (2 * L_x) ^ 2) := by
        have h1 : Real.sqrt (4 * (X₁ : ℝ) + 4 * (F : ℝ) ^ 2) ≤ 2 * Real.sqrt (X₁ : ℝ) + 2 * (F : ℝ) := by
          have hsq : 4 * (X₁ : ℝ) + 4 * (F : ℝ) ^ 2 ≤ (2 * Real.sqrt (X₁ : ℝ) + 2 * (F : ℝ)) ^ 2 := by
            have hnn : 0 ≤ Real.sqrt (X₁ : ℝ) * (F : ℝ) := by positivity
            have hr : (2 * Real.sqrt (X₁ : ℝ) + 2 * (F : ℝ)) ^ 2 =
                4 * (Real.sqrt (X₁ : ℝ)) ^ 2 + 8 * (Real.sqrt (X₁ : ℝ) * (F : ℝ)) + 4 * (F : ℝ) ^ 2 := by ring
            rw [hr, Real.sq_sqrt (Nat.cast_nonneg _)]; linarith only [hnn]
          exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
        have h2 : Real.sqrt (T ^ 2 * (X₁ : ℝ) * (Real.log (X₁ : ℝ) + 1) ^ 4) ≤ T * Real.sqrt (X₁ : ℝ) * (2 * L_x) ^ 2 := by
          have hsq : T ^ 2 * (X₁ : ℝ) * (Real.log (X₁ : ℝ) + 1) ^ 4 ≤ (T * Real.sqrt (X₁ : ℝ) * (2 * L_x) ^ 2) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), show ((2 * L_x) ^ 2) ^ 2 = (2 * L_x) ^ 4 by ring]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
              (by linarith only [Real.log_nonneg (by exact_mod_cast (show 1 ≤ X₁ by
                have h2K : 1 ≤ ⌊2 * K⌋₊ := Nat.le_floor (by rw [Nat.cast_one]; linarith only [hK1])
                exact Nat.mul_pos h2K hN'_ge1) : (1 : ℝ) ≤ (X₁ : ℝ))]) hlogX1 4) (by positivity)
          exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
        rw [Real.sqrt_mul (by positivity)]
        exact mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
      have hsqB : Real.sqrt ((4 * (2 * M) + 4 * (F : ℝ) ^ 2) * (T ^ 2 * (2 * M))) ≤
          (3 * Real.sqrt M + 2 * (F : ℝ)) * (2 * T * Real.sqrt M) := by
        have h1 : Real.sqrt (4 * (2 * M) + 4 * (F : ℝ) ^ 2) ≤ 3 * Real.sqrt M + 2 * (F : ℝ) := by
          have hsq : 4 * (2 * M) + 4 * (F : ℝ) ^ 2 ≤ (3 * Real.sqrt M + 2 * (F : ℝ)) ^ 2 := by
            have hnn : 0 ≤ Real.sqrt M * (F : ℝ) := by positivity
            have hr : (3 * Real.sqrt M + 2 * (F : ℝ)) ^ 2 =
                9 * (Real.sqrt M) ^ 2 + 12 * (Real.sqrt M * (F : ℝ)) + 4 * (F : ℝ) ^ 2 := by ring
            rw [hr, Real.sq_sqrt hMpos.le]; linarith only [hnn, hMpos]
          exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
        have h2 : Real.sqrt (T ^ 2 * (2 * M)) ≤ 2 * T * Real.sqrt M := by
          have hsq : T ^ 2 * (2 * M) ≤ (2 * T * Real.sqrt M) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hMpos.le]
            have hnn : 0 ≤ T ^ 2 * M := by positivity
            linarith only [hnn]
          exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
        rw [Real.sqrt_mul (by positivity)]
        exact mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
      have h4terms :
          (2 * Real.sqrt (X₁ : ℝ) + 2 * (F : ℝ)) * (3 * Real.sqrt M + 2 * (F : ℝ)) *
            (Real.sqrt (X₁ : ℝ) * Real.sqrt M) / (F : ℝ) ≤
          48 * (12 * c₂ * x ^ (1 - ε / 4)) := by
        have hexp_eq :
            (2 * Real.sqrt (X₁ : ℝ) + 2 * (F : ℝ)) * (3 * Real.sqrt M + 2 * (F : ℝ)) *
              (Real.sqrt (X₁ : ℝ) * Real.sqrt M) / (F : ℝ) =
            6 * ((X₁ : ℝ) * M / (F : ℝ)) + 4 * ((X₁ : ℝ) * Real.sqrt M) +
              6 * (M * Real.sqrt (X₁ : ℝ)) + 4 * ((F : ℝ) * Real.sqrt ((X₁ : ℝ) * M)) := by
          have hxsq : Real.sqrt (X₁ : ℝ) * Real.sqrt (X₁ : ℝ) = (X₁ : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
          have hmsq : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt hMpos.le
          have hnum : (2 * Real.sqrt (X₁ : ℝ) + 2 * (F : ℝ)) * (3 * Real.sqrt M + 2 * (F : ℝ)) *
              (Real.sqrt (X₁ : ℝ) * Real.sqrt M) =
              6 * ((X₁ : ℝ) * M) + 4 * ((F : ℝ) * ((X₁ : ℝ) * Real.sqrt M)) +
              6 * ((F : ℝ) * (M * Real.sqrt (X₁ : ℝ))) + 4 * ((F : ℝ) ^ 2 * (Real.sqrt (X₁ : ℝ) * Real.sqrt M)) := by
            calc (2 * Real.sqrt (X₁ : ℝ) + 2 * (F : ℝ)) * (3 * Real.sqrt M + 2 * (F : ℝ)) *
                  (Real.sqrt (X₁ : ℝ) * Real.sqrt M)
                = 6 * ((Real.sqrt (X₁ : ℝ) * Real.sqrt (X₁ : ℝ)) * (Real.sqrt M * Real.sqrt M)) +
                  4 * ((F : ℝ) * ((Real.sqrt (X₁ : ℝ) * Real.sqrt (X₁ : ℝ)) * Real.sqrt M)) +
                  6 * ((F : ℝ) * ((Real.sqrt M * Real.sqrt M) * Real.sqrt (X₁ : ℝ))) +
                  4 * ((F : ℝ) ^ 2 * (Real.sqrt (X₁ : ℝ) * Real.sqrt M)) := by ring
              _ = _ := by rw [hxsq, hmsq]
          rw [hnum, Real.sqrt_mul (Nat.cast_nonneg _)]
          field_simp [hFpos.ne']
        rw [hexp_eq]
        have ht1 : (X₁ : ℝ) * M / (F : ℝ) ≤ 12 * c₂ * x ^ (1 - ε / 4) := by
          calc (X₁ : ℝ) * M / (F : ℝ) ≤ (6 * c₂ * x) / (x ^ (ε / 4) / 2) :=
                div_le_div₀ (by positivity) hX1M (by positivity) hF_ge
            _ = 12 * c₂ * (x / x ^ (ε / 4)) := by ring
            _ = 12 * c₂ * x ^ (1 - ε / 4) := by rw [Real.rpow_sub hxpos, Real.rpow_one]
        have ht2 : (X₁ : ℝ) * Real.sqrt M ≤ 12 * c₂ * x ^ (1 - ε / 4) := by
          have hsqM : x ^ (ε / 2) ≤ Real.sqrt M := by
            rw [show x ^ (ε / 2) = Real.sqrt (x ^ ε) by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hxpos.le]; congr 1; ring]
            exact Real.sqrt_le_sqrt hM
          have h1 : (X₁ : ℝ) * Real.sqrt M = (X₁ : ℝ) * M / Real.sqrt M := by
            rw [eq_div_iff (Real.sqrt_pos.mpr hMpos).ne', mul_assoc, Real.mul_self_sqrt hMpos.le]
          rw [h1]
          calc (X₁ : ℝ) * M / Real.sqrt M ≤ (6 * c₂ * x) / x ^ (ε / 2) :=
                div_le_div₀ (by positivity) hX1M (by positivity) hsqM
            _ = 6 * c₂ * x ^ (1 - ε / 2) := by rw [mul_div_assoc, Real.rpow_sub hxpos, Real.rpow_one]
            _ ≤ 12 * c₂ * x ^ (1 - ε / 4) :=
                mul_le_mul (by linarith only [hc₂])
                  (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε]))
                  (Real.rpow_nonneg hxpos.le _) (by positivity)
        have ht3 : M * Real.sqrt (X₁ : ℝ) ≤ 12 * c₂ * x ^ (1 - ε / 4) := by
          have hsqKL : x ^ ε ≤ Real.sqrt (K * L) := by
            have hKL2 : x ^ (2 * ε) ≤ K * L := by
              rw [show x ^ (2 * ε) = x ^ ε * x ^ ε by rw [← Real.rpow_add hxpos]; congr 1; ring]
              exact mul_le_mul hK hL (by positivity) hKpos.le
            rw [show x ^ ε = Real.sqrt (x ^ (2 * ε)) by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hxpos.le]; congr 1; ring]
            exact Real.sqrt_le_sqrt hKL2
          have hsq6 : Real.sqrt (X₁ : ℝ) ≤ 3 * Real.sqrt (K * L) := by
            have : (X₁ : ℝ) ≤ (3 * Real.sqrt (K * L)) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith only [hX1_le, hKpos, hLpos]
            exact (Real.sqrt_le_sqrt this).trans_eq (Real.sqrt_sq (by positivity))
          calc M * Real.sqrt (X₁ : ℝ) ≤ M * (3 * Real.sqrt (K * L)) := mul_le_mul_of_nonneg_left hsq6 hMpos.le
            _ = 3 * (K * L * M) / Real.sqrt (K * L) := by
                rw [eq_div_iff (Real.sqrt_pos.mpr (by positivity)).ne']
                have hsq : Real.sqrt (K * L) * Real.sqrt (K * L) = K * L := Real.mul_self_sqrt (by positivity)
                calc M * (3 * Real.sqrt (K * L)) * Real.sqrt (K * L)
                    = 3 * M * (Real.sqrt (K * L) * Real.sqrt (K * L)) := by ring
                  _ = 3 * (K * L * M) := by rw [hsq]; ring
            _ ≤ (3 * c₂ * x) / x ^ ε := div_le_div₀ (by positivity) (by linarith only [hc2_le]) (by positivity) hsqKL
            _ = 3 * c₂ * x ^ (1 - ε) := by rw [mul_div_assoc, Real.rpow_sub hxpos, Real.rpow_one]
            _ ≤ 12 * c₂ * x ^ (1 - ε / 4) :=
                mul_le_mul (by linarith only [hc₂])
                  (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε]))
                  (Real.rpow_nonneg hxpos.le _) (by positivity)
        have ht4 : (F : ℝ) * Real.sqrt ((X₁ : ℝ) * M) ≤ 12 * c₂ * x ^ (1 - ε / 4) := by
          have hsqQ : Q ≤ Real.sqrt c₂ * x ^ ((1 : ℝ) / 2 - 9 * ε / 16) := by
            have hsq : Q ^ 2 ≤ (Real.sqrt c₂ * x ^ ((1 : ℝ) / 2 - 9 * ε / 16)) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt hc₂.le, ← Real.rpow_natCast (x ^ _) 2, ← Real.rpow_mul hxpos.le]
              exact hQ_sq_le.trans_eq (by congr 2; ring)
            exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (by positivity))
          have hsqX1M : Real.sqrt ((X₁ : ℝ) * M) ≤ 3 * Real.sqrt c₂ * x ^ ((1 : ℝ) / 2) := by
            have hsq : (X₁ : ℝ) * M ≤ (3 * Real.sqrt c₂ * x ^ ((1 : ℝ) / 2)) ^ 2 := by
              rw [mul_pow, mul_pow, Real.sq_sqrt hc₂.le, ← Real.rpow_natCast (x ^ _) 2, ← Real.rpow_mul hxpos.le]
              norm_num; nlinarith only [hX1M, hc₂, hxpos]
            exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
          calc (F : ℝ) * Real.sqrt ((X₁ : ℝ) * M)
              ≤ (2 * Q) * (3 * Real.sqrt c₂ * x ^ ((1 : ℝ) / 2)) :=
                mul_le_mul hF_le hsqX1M (Real.sqrt_nonneg _) (by positivity)
            _ ≤ (2 * (Real.sqrt c₂ * x ^ ((1 : ℝ) / 2 - 9 * ε / 16))) * (3 * Real.sqrt c₂ * x ^ ((1 : ℝ) / 2)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqQ zero_le_two) (by positivity)
            _ = 6 * (Real.sqrt c₂ * Real.sqrt c₂) * (x ^ ((1 : ℝ) / 2 - 9 * ε / 16) * x ^ ((1 : ℝ) / 2)) := by ring
            _ = 6 * c₂ * x ^ (1 - 9 * ε / 16) := by
                rw [Real.mul_self_sqrt hc₂.le, ← Real.rpow_add hxpos]; congr 2; ring
            _ ≤ 12 * c₂ * x ^ (1 - ε / 4) :=
                mul_le_mul (by linarith only [hc₂])
                  (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε]))
                  (Real.rpow_nonneg hxpos.le _) (by positivity)
        have hZnn : 0 ≤ 12 * c₂ * x ^ (1 - ε / 4) := by positivity
        linarith only [ht1, ht2, ht3, ht4, hZnn]
      calc _ ≤ (2 * (2 * L_x) / (F : ℝ)) *
              ((2 * Real.sqrt (X₁ : ℝ) + 2 * (F : ℝ)) * (T * Real.sqrt (X₁ : ℝ) * (2 * L_x) ^ 2)) *
              ((3 * Real.sqrt M + 2 * (F : ℝ)) * (2 * T * Real.sqrt M)) :=
            hls.trans (mul_le_mul (mul_le_mul (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlog2F zero_le_two) hFpos.le) hsqA (Real.sqrt_nonneg _) (by positivity))
              hsqB (Real.sqrt_nonneg _) (by positivity))
        _ = (32 * L_x ^ 3 * T ^ 2) *
              ((2 * Real.sqrt (X₁ : ℝ) + 2 * (F : ℝ)) * (3 * Real.sqrt M + 2 * (F : ℝ)) *
                (Real.sqrt (X₁ : ℝ) * Real.sqrt M) / (F : ℝ)) := by ring
        _ ≤ (32 * L_x ^ 3 * T ^ 2) * (48 * (12 * c₂ * x ^ (1 - ε / 4))) :=
            mul_le_mul_of_nonneg_left h4terms (by positivity)
        _ = 1536 * L_x ^ 3 * T ^ 2 * (12 * c₂ * x ^ (1 - ε / 4)) := by ring
    have hphi_r : (∑ r ∈ Finset.Icc 1 q_top, (1 : ℝ) / (Nat.totient r : ℝ)) ≤ 8 * L_x ^ 2 := by
      have hlogq : Real.log (q_top : ℝ) ≤ Real.log (2 * Q) :=
        Real.log_le_log (by exact_mod_cast hqtop1) hqtop_le
      have hnn : 0 ≤ Real.log (q_top : ℝ) := Real.log_nonneg (by exact_mod_cast hqtop1)
      calc _ ≤ (2 * Real.log (q_top : ℝ) + 1) * (Real.log (q_top : ℝ) + 1) :=
            TripleDispersion.sum_inv_totient_Icc_le q_top hqtop1
        _ ≤ 2 * (Real.log (2 * Q) + 1) ^ 2 := by nlinarith only [hlogq, hnn]
        _ ≤ 2 * (2 * L_x) ^ 2 := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by linarith only [hlogq, hnn]) hlog2Q_le 2) zero_le_two
        _ = 8 * L_x ^ 2 := by ring
    have hinner_r (r : ℕ) :
        (∑ f ∈ Finset.Ioc F₀ q_top, ((1 : ℝ) / (Nat.totient f : ℝ)) * G r f) ≤
        (4 * L_x) * (1536 * L_x ^ 3 * T ^ 2 * (12 * c₂ * x ^ (1 - ε / 4))) := by
      calc _ ≤ ∑ f ∈ (Finset.range J_d).biUnion (fun j => Finset.Ioc (F₀ * 2 ^ j) (2 * (F₀ * 2 ^ j))),
              ((1 : ℝ) / (Nat.totient f : ℝ)) * G r f :=
            sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => mul_nonneg (by positivity) (hG_nn _ _)
        _ ≤ ∑ j ∈ Finset.range J_d, ∑ f ∈ Finset.Ioc (F₀ * 2 ^ j) (2 * (F₀ * 2 ^ j)),
              ((1 : ℝ) / (Nat.totient f : ℝ)) * G r f :=
            sum_biUnion_le_of_nonneg _ _ _ fun _ => mul_nonneg (by positivity) (hG_nn _ _)
        _ ≤ ∑ _j ∈ Finset.range J_d, (1536 * L_x ^ 3 * T ^ 2 * (12 * c₂ * x ^ (1 - ε / 4))) :=
            sum_le_sum fun j hj => hblock_le r j hj
        _ = (J_d : ℝ) * (1536 * L_x ^ 3 * T ^ 2 * (12 * c₂ * x ^ (1 - ε / 4))) := by
            rw [sum_const, card_range, nsmul_eq_mul]
        _ ≤ (4 * L_x) * (1536 * L_x ^ 3 * T ^ 2 * (12 * c₂ * x ^ (1 - ε / 4))) :=
            mul_le_mul_of_nonneg_right hJd_le (by positivity)
    calc _ ≤ (∑ r ∈ Finset.Icc 1 q_top, (1 : ℝ) / (Nat.totient r : ℝ)) *
            ((4 * L_x) * (1536 * L_x ^ 3 * T ^ 2 * (12 * c₂ * x ^ (1 - ε / 4)))) := by
          rw [sum_mul]; exact sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hinner_r r) (by positivity)
      _ ≤ (8 * L_x ^ 2) * ((4 * L_x) * (1536 * L_x ^ 3 * T ^ 2 * (12 * c₂ * x ^ (1 - ε / 4)))) :=
          mul_le_mul_of_nonneg_right hphi_r (by positivity)
      _ = (589824 * c₂) * L_x ^ (2 * D_cut + 6) * x ^ (1 - ε / 4) := by
          dsimp only [T]
          have hpow : L_x ^ 2 * L_x * L_x ^ 3 * (L_x ^ D_cut) ^ 2 = L_x ^ (2 * D_cut + 6) := by
            calc L_x ^ 2 * L_x * L_x ^ 3 * (L_x ^ D_cut) ^ 2
                = L_x ^ 6 * L_x ^ (2 * D_cut) := by rw [← pow_mul, mul_comm D_cut 2]; ring
              _ = L_x ^ (2 * D_cut + 6) := by rw [← pow_add, add_comm]
          calc (8 * L_x ^ 2) * (4 * L_x * (1536 * L_x ^ 3 * (L_x ^ D_cut) ^ 2 * (12 * c₂ * x ^ (1 - ε / 4))))
              = (589824 * c₂) * (L_x ^ 2 * L_x * L_x ^ 3 * (L_x ^ D_cut) ^ 2) * x ^ (1 - ε / 4) := by ring
            _ = _ := by rw [hpow]
      _ ≤ ((1 / 2 : ℝ) * x ^ (ε / 20)) * x ^ (ε / 20) * x ^ (1 - ε / 4) := by
          have hC : 589824 * c₂ ≤ (1 / 2 : ℝ) * x ^ (ε / 20) := by
            have : 2 * (589824 * c₂) ≤ 100000 * (C₀ + 12) * (1 + c₂) := by nlinarith only [hC₀, hc₂]
            linarith only [this, hxc'']
          have hL_p : L_x ^ (2 * D_cut + 6) ≤ x ^ (ε / 20) :=
            (pow_le_pow_right₀ (n := 2 * D_cut + C_sm + 10) (by linarith only [hLx_ge20]) (by omega)).trans
              (by simpa only [Real.rpow_natCast] using hxl1')
          exact mul_le_mul_of_nonneg_right (mul_le_mul hC hL_p (by positivity) (by positivity)) (Real.rpow_nonneg hxpos.le _)
      _ = (1 / 2 : ℝ) * x ^ (1 - 3 * ε / 20) := by
          rw [mul_assoc, mul_assoc, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; congr 2; ring
      _ ≤ (1 / 2 : ℝ) * x ^ (1 - ε / 40) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε])) (by norm_num)




set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem smoothTrunc_medium_regime (a : ℤ) (ε c₂ : ℝ) (D_cut C_sm : ℕ)
    (hε : 0 < ε) (hc₂ : 0 < c₂) :
    ∃ x₀ : ℝ, 16 ≤ x₀ ∧
      ∀ (x Q K L M : ℝ) (d : ℕ) (ηt βt : ℕ → ℂ) (L₁ L₂ : ℕ) (A_L B_L Δ_L : ℝ),
        x₀ ≤ x → 1 ≤ Q → K * L * M ≤ c₂ * x →
        x ^ ε ≤ K → x ^ ε ≤ L → x ^ ε ≤ M →
        Q * x ^ ε < K * L →
        Q ≤ M * x ^ (-(ε / 8)) →
        1 ≤ d → d ≤ ⌊y0Param x⌋₊ →
        ⌊L⌋₊ ≤ L₁ → L₂ ≤ ⌊2 * L⌋₊ →
        Δ_L = L / (Real.log x + 1) ^ C_sm →
        (L₁ : ℝ) + 12 * Δ_L ≤ (L₂ : ℝ) →
        A_L = (L₁ : ℝ) + 5 * Δ_L →
        B_L = (L₂ : ℝ) - 5 * Δ_L →
        (∀ k ∈ dyadicIoc K, ‖ηt k‖ ≤ (Real.log x + 1) ^ D_cut) →
        (∀ m ∈ dyadicIoc M, ‖βt m‖ ≤ (Real.log x + 1) ^ D_cut) →
        (∑ q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs),
          ‖smoothTruncSum a q d (⌊3 * L⌋₊ / d) K M (A_L / (d : ℝ)) (B_L / (d : ℝ)) (Δ_L / (d : ℝ)) ηt βt‖) ≤
          x ^ (1 - ε / 40) := by
  obtain ⟨C₀, hC₀, hzero⟩ := TripleDivisor.trapBump_ap_zero_err
  obtain ⟨x_l1, _, hxl1⟩ := eventually_log_add_one_rpow_le ((2 * D_cut + C_sm + 10 : ℕ) : ℝ)
    (by positivity) (by positivity : 0 < ε / 20)
  obtain ⟨x_y0, _, hxy0⟩ := eventually_y0Param_le_rpow (by positivity : 0 < ε / 100)
  obtain ⟨x_c, _, hxc⟩ := eventually_const_le_rpow (100000 * (C₀ + 12) * (1 + c₂)) (by positivity : 0 < ε / 20)
  let x₀ : ℝ := max (max (max x_l1 x_y0) x_c) (Real.exp (20 + Real.log (24 * c₂ + 2)))
  refine ⟨max 16 x₀, le_max_left _ _, ?_⟩
  intro x Q K L M d ηt βt L₁ L₂ A_L B_L Δ_L hx hQ hc2_le hK hL hM hQKL hQ_med hd1 hdy0 hL1 hL2
    hΔ_eq hlong hA_eq hB_eq hη hβ
  have hx16 : 16 ≤ x := (le_max_left 16 x₀).trans hx
  have hx0 : x₀ ≤ x := (le_max_right 16 x₀).trans hx
  have hxpos : 0 < x := by linarith only [hx16]
  have hxl1' := hxl1 x ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hx0)
  have hxy0' := hxy0 x ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hx0)
  have hxc'' : 100000 * (C₀ + 12) * (1 + c₂) ≤ x ^ (ε / 20) :=
    hxc x (((le_max_right _ _).trans (le_max_left _ _)).trans hx0)
  have hxexp : Real.exp (20 + Real.log (24 * c₂ + 2)) ≤ x := (le_max_right _ _).trans hx0
  have hlogx_ge : 20 + Real.log (24 * c₂ + 2) ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hxexp; rwa [Real.log_exp] at this
  have hlog24_nn : 0 ≤ Real.log (24 * c₂ + 2) := Real.log_nonneg (by linarith only [hc₂])
  set L_x : ℝ := Real.log x + 1
  have hLx_ge20 : 20 ≤ L_x := by dsimp only [L_x]; linarith only [hlogx_ge, hlog24_nn]
  have hLx_pos : 0 < L_x := by linarith only [hLx_ge20]
  have hKpos : 0 < K := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos ε) hK
  have hLpos : 0 < L := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos ε) hL
  have hMpos : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos ε) hM
  have hK1 : 1 ≤ K := (Real.one_le_rpow (by linarith only [hx16]) hε.le).trans hK
  have hL1R : 1 ≤ L := (Real.one_le_rpow (by linarith only [hx16]) hε.le).trans hL
  have hM1 : 1 ≤ M := (Real.one_le_rpow (by linarith only [hx16]) hε.le).trans hM
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hd_le_x : (d : ℝ) ≤ x ^ (ε / 100) :=
    ((Nat.cast_le.mpr hdy0).trans (Nat.floor_le (by unfold y0Param; positivity))).trans hxy0'
  have hΔ_pos : 0 < Δ_L := by rw [hΔ_eq]; positivity
  let A' : ℝ := A_L / (d : ℝ)
  let B' : ℝ := B_L / (d : ℝ)
  let Δ' : ℝ := Δ_L / (d : ℝ)
  let N' : ℕ := ⌊3 * L⌋₊ / d
  have hΔ'_pos : 0 < Δ' := div_pos hΔ_pos hdpos
  have hAB' : A' ≤ B' := by
    dsimp only [A', B']; exact div_le_div_of_nonneg_right (by linarith only [hA_eq, hB_eq, hlong, hΔ_pos]) hdpos.le
  have hA4' : 4 * Δ' ≤ A' := by
    dsimp only [A', Δ']; rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by rw [hA_eq]; linarith only [hΔ_pos, (Nat.cast_nonneg L₁ : (0 : ℝ) ≤ (L₁ : ℝ))]) hdpos.le
  have hxe20 : 100000 ≤ x ^ (ε / 20) :=
    (by nlinarith only [hC₀, hc₂] : (100000 : ℝ) ≤ 100000 * (C₀ + 12) * (1 + c₂)).trans hxc''
  have hΔ_le_L20 : 20 * Δ_L ≤ L := by
    by_cases hC0 : C_sm = 0
    · have hL2_le : (L₂ : ℝ) ≤ 2 * L := (Nat.cast_le.mpr hL2).trans (Nat.floor_le (by positivity))
      have hL1_ge : L - 1 < (L₁ : ℝ) := by
        have : L - 1 < ((⌊L⌋₊ : ℕ) : ℝ) := by linarith only [Nat.lt_floor_add_one L]
        have hcast : ((⌊L⌋₊ : ℕ) : ℝ) ≤ (L₁ : ℝ) := by exact_mod_cast hL1
        linarith only [this, hcast]
      have hL_big : 100 ≤ L := (by norm_num : (100 : ℝ) ≤ 100000).trans
        (hxe20.trans ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε])).trans hL))
      rw [hΔ_eq, hC0, pow_zero, div_one] at hlong
      linarith only [hlong, hL2_le, hL1_ge, hL_big]
    · have h1 : (20 : ℝ) ≤ L_x ^ C_sm := (hLx_ge20).trans
        ((pow_one L_x).symm.le.trans (pow_le_pow_right₀ (by linarith only [hLx_ge20]) (by omega)))
      rw [hΔ_eq, mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith only [h1, hLpos]
  have hd_small : 10 * ((d : ℝ) + 1) ≤ L := by
    have h20 : (20 : ℝ) ≤ x ^ (99 * ε / 100) := (by norm_num : (20 : ℝ) ≤ 100000).trans
      (hxe20.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε])))
    have h1 : (1 : ℝ) ≤ x ^ (ε / 100) := Real.one_le_rpow (by linarith only [hx16]) (by positivity)
    have hprod : 20 * x ^ (ε / 100) ≤ x ^ ε := by
      calc 20 * x ^ (ε / 100) ≤ x ^ (99 * ε / 100) * x ^ (ε / 100) := mul_le_mul_of_nonneg_right h20 (by positivity)
        _ = x ^ ε := by rw [← Real.rpow_add hxpos]; congr 1; ring
    linarith only [hd_le_x, h1, hprod, hL]
  have hBN6' : B' + 6 * Δ' ≤ (N' : ℝ) := by
    have hBL6 : B_L + 6 * Δ_L ≤ 2 * L + Δ_L := by
      rw [hB_eq]; linarith only [(Nat.cast_le.mpr hL2).trans (Nat.floor_le (by positivity : 0 ≤ 2 * L))]
    have hdiv : ((⌊3 * L⌋₊ : ℕ) : ℝ) / (d : ℝ) - 1 < (N' : ℝ) := by
      have hlt : ⌊3 * L⌋₊ < d * (N' + 1) := by
        have := Nat.lt_div_mul_add (a := ⌊3 * L⌋₊) (show 0 < d by omega)
        dsimp only [N']; linarith only [this]
      have hltR : ((⌊3 * L⌋₊ : ℕ) : ℝ) < (d : ℝ) * ((N' : ℝ) + 1) := by exact_mod_cast hlt
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hdpos]; linarith only [hltR]
    have hfl : 3 * L - 1 < ((⌊3 * L⌋₊ : ℕ) : ℝ) := by linarith only [Nat.lt_floor_add_one (3 * L)]
    have hstep : (B_L + 6 * Δ_L) / (d : ℝ) ≤ ((⌊3 * L⌋₊ : ℕ) : ℝ) / (d : ℝ) - 1 := by
      rw [le_sub_iff_add_le, div_add_one hdpos.ne', div_le_div_iff_of_pos_right hdpos]
      linarith only [hBL6, hΔ_le_L20, hfl, hd_small]
    calc B' + 6 * Δ' = (B_L + 6 * Δ_L) / (d : ℝ) := by dsimp only [B', Δ']; ring
      _ ≤ (N' : ℝ) := by linarith only [hstep, hdiv]
  have hN'_ge1 : 1 ≤ N' := by
    have hlt : (⌊3 * L⌋₊ : ℕ) ≥ d := by
      have h1R : (d : ℝ) ≤ 3 * L - 1 := by linarith only [hd_small]
      have hfl : 3 * L - 1 < ((⌊3 * L⌋₊ : ℕ) : ℝ) := by linarith only [Nat.lt_floor_add_one (3 * L)]
      exact_mod_cast (h1R.trans hfl.le)
    exact Nat.div_pos hlt (by omega)
  have hN'_le_3Ld : (N' : ℝ) ≤ 3 * L / (d : ℝ) := by
    rw [le_div_iff₀ hdpos]
    have h1 : ((N' * d : ℕ) : ℝ) ≤ ((⌊3 * L⌋₊ : ℕ) : ℝ) := by exact_mod_cast Nat.div_mul_le_self ⌊3 * L⌋₊ d
    push_cast at h1; exact h1.trans (Nat.floor_le (by positivity))
  have hN'_le_3L : (N' : ℝ) ≤ 3 * L :=
    hN'_le_3Ld.trans (div_le_self (by positivity) (by exact_mod_cast hd1 : (1 : ℝ) ≤ (d : ℝ)))
  have hW1 : (B' - A' + 4 * Δ') / Δ' ≤ 3 * L_x ^ C_sm := by
    have h1 : (B' - A' + 4 * Δ') / Δ' = (B_L - A_L + 4 * Δ_L) * L_x ^ C_sm / L := by
      dsimp only [A', B', Δ']; rw [hΔ_eq]; field_simp [hdpos.ne', hLpos.ne', hLx_pos.ne']
    have h2 : B_L - A_L + 4 * Δ_L ≤ 2 * L := by
      rw [hA_eq, hB_eq]
      linarith only [(Nat.cast_le.mpr hL2).trans (Nat.floor_le (by positivity : 0 ≤ 2 * L)), hΔ_pos,
        (Nat.cast_nonneg L₁ : (0 : ℝ) ≤ (L₁ : ℝ))]
    rw [h1, div_le_iff₀ hLpos]
    calc (B_L - A_L + 4 * Δ_L) * L_x ^ C_sm ≤ (2 * L) * L_x ^ C_sm := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ ≤ (3 * L_x ^ C_sm) * L := by
          have hnn : 0 ≤ L * L_x ^ C_sm := by positivity
          linarith only [hnn]
  have hW2 : (N' : ℝ) / Δ' ≤ 3 * L_x ^ C_sm := by
    calc (N' : ℝ) / Δ' ≤ (3 * L / (d : ℝ)) / (Δ_L / (d : ℝ)) :=
          div_le_div_of_nonneg_right hN'_le_3Ld hΔ'_pos.le
      _ = 3 * L / Δ_L := by field_simp [hdpos.ne', hΔ_pos.ne']
      _ = 3 * L_x ^ C_sm := by rw [hΔ_eq]; field_simp [hLpos.ne', hLx_pos.ne']
  let q_top : ℕ := ⌊2 * Q⌋₊
  have hqtop1 : 1 ≤ q_top := Nat.le_floor (by rw [Nat.cast_one]; linarith only [hQ])
  have hqtop_le : (q_top : ℝ) ≤ 2 * Q := Nat.floor_le (by positivity)
  let F₀ : ℕ := ⌊x ^ (ε / 4)⌋₊
  have hxe4_ge : 100000 ≤ x ^ (ε / 4) :=
    hxe20.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε]))
  have hF0_ge2 : 2 ≤ F₀ := Nat.le_floor (by norm_num; linarith only [hxe4_ge])
  have hF0_ge_half : x ^ (ε / 4) / 2 ≤ (F₀ : ℝ) := by
    have hfl : x ^ (ε / 4) - 1 < (F₀ : ℝ) := by linarith only [Nat.lt_floor_add_one (x ^ (ε / 4))]
    linarith only [hfl, hxe4_ge]
  have hF0_le : (F₀ : ℝ) ≤ x ^ (ε / 4) := Nat.floor_le (by positivity)
  have hQ_sq_le : Q ^ 2 ≤ c₂ * x ^ (1 - 9 * ε / 8) := by
    have h1 : Q ^ 2 ≤ (M * x ^ (-(ε / 8))) * (K * L * x ^ (-ε)) := by
      have hQ1 : Q ≤ K * L * x ^ (-ε) := by
        rw [Real.rpow_neg hxpos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hxpos ε)]
        exact hQKL.le
      rw [sq]; exact mul_le_mul hQ_med hQ1 (by linarith only [hQ]) (by positivity)
    calc Q ^ 2 ≤ (K * L * M) * (x ^ (-(ε / 8)) * x ^ (-ε)) := h1.trans_eq (by ring)
      _ ≤ (c₂ * x) * (x ^ (-(ε / 8)) * x ^ (-ε)) := mul_le_mul_of_nonneg_right hc2_le (by positivity)
      _ = c₂ * x ^ (1 - 9 * ε / 8) := by
          rw [mul_assoc, ← Real.rpow_add hxpos, show x * x ^ (-(ε / 8) + -ε) = x ^ (1 - 9 * ε / 8) by
            conv_lhs => arg 1; rw [← Real.rpow_one x]
            rw [← Real.rpow_add hxpos]; congr 1; ring]
  have hQ_le_x : 4 * Q ≤ (24 * c₂ + 2) * x := by
    have hQ1 : Q ≤ c₂ * x := by
      have hKL1 : (1 : ℝ) ≤ K * L := by nlinarith only [hK1, hL1R]
      have hMx : M ≤ c₂ * x := by nlinarith only [hc2_le, hKL1, hMpos]
      have hneg : x ^ (-(ε / 8)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hx16]) (by linarith only [hε])
      exact hQ_med.trans ((mul_le_of_le_one_right hMpos.le hneg).trans hMx)
    nlinarith only [hQ1, hx16, hc₂]
  have hlog4Q_le : Real.log (4 * Q) + 1 ≤ 2 * L_x := by
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < 4 * Q) hQ_le_x
    rw [Real.log_mul (by positivity) hxpos.ne'] at h1
    dsimp only [L_x]; linarith only [h1, hlogx_ge, hlog24_nn]
  have hlog2Q_le : Real.log (2 * Q) + 1 ≤ 2 * L_x := by
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < 2 * Q) (by linarith only [hQ] : 2 * Q ≤ 4 * Q)
    linarith only [h1, hlog4Q_le]
  let G (r f : ℕ) : ℝ :=
    ∑ ψ : DirichletCharacter ℂ f,
      if ψ.IsPrimitive then
        ‖(∑ k ∈ dyadicIoc K, if Nat.Coprime k r then ηt k * ψ (k : ZMod f) else 0) *
         (∑ ℓ' ∈ Finset.Icc 1 N', if Nat.Coprime ℓ' r then TripleDivisor.trapBumpC A' B' Δ' (ℓ' : ℝ) * ψ (ℓ' : ZMod f) else 0)‖ *
        ‖∑ m ∈ dyadicIoc M, if Nat.Coprime m r then βt m * ψ (m : ZMod f) else 0‖
      else 0
  have hG_nn (r f : ℕ) : 0 ≤ G r f := sum_nonneg fun _ _ => by split_ifs <;> positivity
  have hdecomp := smoothTrunc_char_decomp_le a Q K M A' B' Δ' hQ d N' ηt βt
  have hsplit_r (r : ℕ) :
      (∑ f ∈ Finset.Icc 2 (q_top / r), ((1 : ℝ) / (Nat.totient f : ℝ)) * G r f) ≤
      (∑ f ∈ Finset.Icc 2 F₀, ((1 : ℝ) / (Nat.totient f : ℝ)) * G r f) +
      (∑ f ∈ Finset.Ioc F₀ q_top, ((1 : ℝ) / (Nat.totient f : ℝ)) * G r f) := by
    rw [← sum_filter_add_sum_filter_not (Finset.Icc 2 (q_top / r)) (fun f => f ≤ F₀)]
    refine add_le_add ?_ ?_
    · exact sum_le_sum_of_subset_of_nonneg (fun f hf => by
        obtain ⟨hI, hle⟩ := mem_filter.mp hf; exact mem_Icc.mpr ⟨(mem_Icc.mp hI).1, hle⟩)
        fun _ _ _ => mul_nonneg (by positivity) (hG_nn _ _)
    · exact sum_le_sum_of_subset_of_nonneg (fun f hf => by
        obtain ⟨hI, hgt⟩ := mem_filter.mp hf
        exact mem_Ioc.mpr ⟨by omega, (mem_Icc.mp hI).2.trans (Nat.div_le_self _ _)⟩)
        fun _ _ _ => mul_nonneg (by positivity) (hG_nn _ _)
  have hsmall_part := stage3_small_conductors_le hε hc₂ hC₀ hx16 hQ hKpos hLpos hMpos hLx_ge20
    hc2_le hL hΔ'_pos hA4' hAB' hBN6' hW1 hW2 hqtop1 hqtop_le hF0_ge2 hF0_le hlog2Q_le hxl1' hxc'' hzero ηt βt hη hβ
  have hlarge_part := stage3_large_conductors_le hε hc₂ hC₀ hx16 hQ hK1 hM1 hK hL hM hlogx_ge
    hc2_le hQ_sq_le hΔ'_pos hAB' hN'_ge1 hN'_le_3L hqtop1 hqtop_le hF0_ge2 hF0_ge_half hlog4Q_le hlog2Q_le hxl1' hxc'' ηt βt hη hβ
  have hcomb :
      (∑ r ∈ Finset.Icc 1 q_top, ((1 : ℝ) / (Nat.totient r : ℝ)) *
        ∑ f ∈ Finset.Icc 2 (q_top / r), ((1 : ℝ) / (Nat.totient f : ℝ)) * G r f) ≤
      (∑ r ∈ Finset.Icc 1 q_top, ((1 : ℝ) / (Nat.totient r : ℝ)) *
        ∑ f ∈ Finset.Icc 2 F₀, ((1 : ℝ) / (Nat.totient f : ℝ)) * G r f) +
      (∑ r ∈ Finset.Icc 1 q_top, ((1 : ℝ) / (Nat.totient r : ℝ)) *
        ∑ f ∈ Finset.Ioc F₀ q_top, ((1 : ℝ) / (Nat.totient f : ℝ)) * G r f) := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun r _ => (mul_le_mul_of_nonneg_left (hsplit_r r) (by positivity)).trans_eq (mul_add _ _ _)
  exact hdecomp.trans (hcomb.trans (by linarith only [hsmall_part, hlarge_part]))

end

end MaynardReduction.TripleSmooth
