import Conjectures.TriangleLogSaving.A062
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Finset ArithmeticFunction

private noncomputable def z082weight (k : ℕ) : ℝ :=
  if Even k then ∏ p ∈ k.primeFactors.filter (fun p => 2 < p), (1 + 1 / ((p : ℝ) - 2))
  else 0

private theorem z082weight_nonneg (k : ℕ) : 0 ≤ z082weight k := by
  unfold z082weight
  split
  · exact prod_nonneg fun p hp => by
      have hp' : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
      positivity
  · exact le_rfl

private theorem z082log_sqrt (n : ℕ) : Real.log (n : ℝ) ≤ 2 * Real.sqrt n := by
  have h := Real.log_le_rpow_div (x := (n : ℝ)) (ε := (1 / 2 : ℝ)) (by positivity) (by norm_num)
  rw [Real.sqrt_eq_rpow]
  convert h using 1
  ring

private theorem z082reflect (k : ℕ) (f : ℕ → ℝ) :
    (∑ a ∈ Icc 1 (k-1), f (k-a)) = ∑ a ∈ Icc 1 (k-1), f a := by
  refine sum_bij' (fun a _ => k-a) (fun a _ => k-a)
    (fun a ha => ?_) (fun a ha => ?_) (fun a ha => ?_) (fun a ha => ?_) (fun _ _ => rfl)
  · rw [mem_Icc] at ha ⊢
    omega
  · rw [mem_Icc] at ha ⊢
    omega
  · rw [mem_Icc] at ha
    omega
  · rw [mem_Icc] at ha
    omega

private theorem z082point (C0 B : ℝ) (hC0 : 0 < C0)
    (hB : ∀ x : ℝ, Chebyshev.psi x - Chebyshev.theta x ≤ B * Real.sqrt x)
    (hpairs : ∀ k : ℕ, 4 ≤ k → Even k →
      (((Icc 2 k).filter (fun p => Nat.Prime p ∧ Nat.Prime (k-p))).card : ℝ)
      ≤ C0 * ((k : ℝ) / (Real.log (k : ℝ)) ^ 2) *
        ∏ p ∈ k.primeFactors.filter (fun p => 2 < p), (1 + 1 / ((p : ℝ) - 2)))
    {N k : ℕ} (hN : 4 ≤ N) (hkN : k ≤ N) :
    (∑ a ∈ Icc 1 (k-1), vonMangoldt a * vonMangoldt (k-a)) ≤
      C0 * (N : ℝ) * z082weight k + (8 + 4 * |B|) * (N : ℝ) := by
  classical
  let S := Icc 1 (k-1)
  let P := S.filter (fun a => Nat.Prime a ∧ Nat.Prime (k-a))
  let bad (a : ℕ) : ℝ := if Nat.Prime a then 0 else vonMangoldt a
  let ln := Real.log (N : ℝ)
  have hln : 0 ≤ ln := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hv (a : ℕ) (ha : 1 ≤ a) (haN : a ≤ N) : vonMangoldt a ≤ ln :=
    vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast (show 0 < a by omega))
      (by exact_mod_cast haN))
  have hb (a : ℕ) : 0 ≤ bad a := by
    dsimp only [bad]
    split
    · exact le_rfl
    · exact vonMangoldt_nonneg
  have hbnd : (∑ a ∈ S, bad a) ≤ |B| * Real.sqrt N := by
    calc
      (∑ a ∈ S, bad a) ≤ ∑ a ∈ Ioc 0 N, bad a := by
        apply sum_le_sum_of_subset_of_nonneg _ (fun a _ _ => hb a)
        intro a ha
        have hh : 1 ≤ a ∧ a ≤ k-1 := mem_Icc.mp ha
        exact mem_Ioc.mpr ⟨by omega, by omega⟩
      _ = Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ) := by
        rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, sum_filter]
        apply sum_congr rfl
        intro a _
        by_cases hh : Nat.Prime a <;> simp [bad, hh]
      _ ≤ B * Real.sqrt N := hB (N : ℝ)
      _ ≤ |B| * Real.sqrt N := mul_le_mul_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _)
  have hlogN := z082log_sqrt N
  have hsquare : ln ^ 2 ≤ 4 * (N : ℝ) := by
    have hs := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) N)
    have hl : ln ≤ 2 * Real.sqrt N := hlogN
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (add_nonneg hln
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.sqrt_nonneg (N : ℝ))))]
  -- Reflecting the summation handles either of the two nonprime summands.
  have hrem : ln * ((∑ a ∈ S, bad a) + (∑ a ∈ S, bad (k-a))) ≤ 4 * |B| * (N : ℝ) := by
    rw [z082reflect k bad]
    have hmass : 0 ≤ ∑ a ∈ S, bad a := sum_nonneg fun a _ => hb a
    calc
      _ ≤ (2 * Real.sqrt N) * (|B| * Real.sqrt N + |B| * Real.sqrt N) :=
        mul_le_mul hlogN (add_le_add hbnd hbnd) (add_nonneg hmass hmass) (by positivity)
      _ = 4 * |B| * (Real.sqrt N) ^ 2 := by ring
      _ = 4 * |B| * (N : ℝ) := by rw [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) N)]
  have hprime : (∑ a ∈ P, vonMangoldt a * vonMangoldt (k-a)) ≤
      C0 * (N : ℝ) * z082weight k + 8 * (N : ℝ) := by
    by_cases he : 4 ≤ k ∧ Even k
    · have hks : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < k by omega))
      have hc : (P.card : ℝ) ≤ C0 * ((k : ℝ) / (Real.log (k : ℝ)) ^ 2) * z082weight k := by
        rw [z082weight, ite_eq_left he.2]
        refine le_trans ?_ (hpairs k he.1 he.2)
        exact_mod_cast (show P.card ≤ ((Icc 2 k).filter
            (fun p => Nat.Prime p ∧ Nat.Prime (k-p))).card from
          card_le_card (fun a ha => by
            obtain ⟨hma, hpa, hpb⟩ := mem_filter.mp ha
            exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpa.two_le,
              (mem_Icc.mp hma).2.trans (Nat.sub_le _ _)⟩, hpa, hpb⟩))
      calc
        _ ≤ ∑ _a ∈ P, (Real.log (k : ℝ)) ^ 2 := by
          apply sum_le_sum
          intro a ha
          obtain ⟨hma, hpa, hpb⟩ := mem_filter.mp ha
          have hm := mem_Icc.mp hma
          have hua : vonMangoldt a ≤ Real.log (k : ℝ) := vonMangoldt_le_log.trans
            (Real.log_le_log (by exact_mod_cast hpa.pos) (by exact_mod_cast (show a ≤ k by omega)))
          have hub : vonMangoldt (k-a) ≤ Real.log (k : ℝ) := vonMangoldt_le_log.trans
            (Real.log_le_log (by exact_mod_cast hpb.pos) (by exact_mod_cast (Nat.sub_le k a)))
          simpa only [pow_two] using mul_le_mul hua hub vonMangoldt_nonneg hks.le
        _ = (P.card : ℝ) * (Real.log (k : ℝ)) ^ 2 := by simp [nsmul_eq_mul]
        _ ≤ (C0 * ((k : ℝ) / (Real.log (k : ℝ)) ^ 2) * z082weight k) *
            (Real.log (k : ℝ)) ^ 2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
        _ = C0 * (k : ℝ) * z082weight k := by field_simp
        _ ≤ C0 * (N : ℝ) * z082weight k + 8 * (N : ℝ) := by
          have hh : (k : ℝ) ≤ N := by exact_mod_cast hkN
          have hu := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hC0.le)
            (z082weight_nonneg k)
          linarith [Nat.cast_nonneg (α := ℝ) N]
    · have hcard : P.card ≤ 2 := by
        apply le_trans (card_le_card (t := ({2, k-2} : Finset ℕ)) ?_) card_le_two
        intro a ha
        obtain ⟨hma, hpa, hpb⟩ := mem_filter.mp ha
        have hma' := mem_Icc.mp hma
        have ha2 := hpa.two_le
        have hb2 := hpb.two_le
        have hk4 : 4 ≤ k := by omega
        rcases hpa.eq_two_or_odd with h₂ | hp
        · simp [h₂]
        rcases hpb.eq_two_or_odd with h₂ | hq
        · have hea : a = k-2 := by omega
          simp [hea]
        · exfalso
          exact he ⟨hk4, even_iff_two_dvd.mpr (by omega)⟩
      calc
        _ ≤ ∑ _a ∈ P, ln ^ 2 := by
          apply sum_le_sum
          intro a ha
          obtain ⟨hma, hpa, hpb⟩ := mem_filter.mp ha
          have hm := mem_Icc.mp hma
          simpa only [pow_two] using
            mul_le_mul (hv a (by omega) (by omega)) (hv (k-a) (by omega) (by omega))
              vonMangoldt_nonneg hln
        _ = (P.card : ℝ) * ln ^ 2 := by simp [nsmul_eq_mul]
        _ ≤ 2 * ln ^ 2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)
        _ ≤ C0 * (N : ℝ) * z082weight k + 8 * (N : ℝ) := by
          have hplus : 0 ≤ C0 * (N : ℝ) * z082weight k :=
            mul_nonneg (mul_nonneg hC0.le (Nat.cast_nonneg _)) (z082weight_nonneg k)
          linarith
  have hsplit :
      (∑ a ∈ S, vonMangoldt a * vonMangoldt (k-a)) ≤
        (∑ a ∈ P, vonMangoldt a * vonMangoldt (k-a)) +
          ln * ((∑ a ∈ S, bad a) + (∑ a ∈ S, bad (k-a))) := by
    dsimp only [P]
    rw [sum_filter, mul_add, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro a ha
    have ha' : 1 ≤ a ∧ a ≤ k-1 := mem_Icc.mp ha
    by_cases hpa : Nat.Prime a <;> by_cases hpb : Nat.Prime (k-a)
    · simp [hpa, hpb, bad]
    · simp [hpa, hpb, bad]
      exact mul_le_mul_of_nonneg_right (hv a (by omega) (by omega)) vonMangoldt_nonneg
    · simp [hpa, hpb, bad]
      rw [mul_comm ln]
      exact mul_le_mul_of_nonneg_left (hv (k-a) (by omega) (by omega)) vonMangoldt_nonneg
    · simp [hpa, hpb, bad]
      have hl := mul_le_mul_of_nonneg_right (hv a (by omega) (by omega))
        (vonMangoldt_nonneg (n := k-a))
      have hu : 0 ≤ ln * vonMangoldt a := mul_nonneg hln vonMangoldt_nonneg
      linarith
  dsimp only [S] at hsplit
  linarith

theorem Conjectures.TriangleLogSaving.Z082 : (∀ (C0 : ℝ), 0 < C0 →
  ∃ C : ℝ, 0 < C ∧
    ∀ (N H : ℕ),
      4 ≤ N → 1 ≤ H → H ≤ N / 2 →
      (∀ k : ℕ, 4 ≤ k → Even k →
        (((Finset.Icc 2 k).filter (fun p => Nat.Prime p ∧ Nat.Prime (k - p))).card : ℝ)
          ≤ C0 * ((k : ℝ) / (Real.log (k : ℝ)) ^ 2) *
              ∏ p ∈ k.primeFactors.filter (fun p => 2 < p), (1 + 1 / ((p : ℝ) - 2))) →
      (∑ k ∈ Finset.Ioc (N - H) N,
        ∑ a ∈ Finset.Icc 1 (k - 1),
          ArithmeticFunction.vonMangoldt a * ArithmeticFunction.vonMangoldt (k - a))
        ≤ C * (N : ℝ) * ((H : ℝ) + Real.log (N : ℝ))) := by
  classical
  intro C0 hC0
  obtain ⟨C2,D,hC2,hD,_,hmean⟩ := Conjectures.TriangleLogSaving.A062
  obtain ⟨B,hB⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let E := 8 + 4 * |B|
  let C := E + C0 / (2 * C2) * (1 + 2 * D)
  have hE : 0 < E := by dsimp [E]; positivity
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro N H hN _ hH hpairs
  let I := Ioc (N-H) N
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hH' : H ≤ N := by omega
  have hNH : N-H+H = N := by omega
  have hcard : I.card = H := by dsimp [I]; rw [Nat.card_Ioc]; omega
  -- The established short interval mean controls the even-prime weight.
  have hmean' := hmean N (N-H) H (by omega) (by omega)
  rw [hNH, sum_sub_distrib] at hmean'
  have hone : (∑ _k ∈ I, (1 : ℝ)) = H := by simp [hcard, nsmul_eq_mul]
  have hsender :
      (∑ k ∈ I, if Even k then
          2 * C2 * ∏ p ∈ k.primeFactors.filter (fun p => 2 < p), (1 + 1 / ((p : ℝ) - 2))
        else 0) =
        (2 * C2) * ∑ k ∈ I, z082weight k := by
    rw [mul_sum]
    apply sum_congr rfl
    intro k _
    by_cases hk : Even k <;> simp [z082weight, hk]
  change |(∑ k ∈ I, if Even k then
    2 * C2 * ∏ p ∈ k.primeFactors.filter (fun p => 2 < p), (1 + 1 / ((p : ℝ) - 2))
    else 0) - (∑ _k ∈ I, (1 : ℝ))| ≤ D * Real.log (2 * (N : ℝ)) at hmean'
  rw [hsender, hone] at hmean'
  have hlog2 : Real.log (2 * (N : ℝ)) ≤ 2 * Real.log (N : ℝ) := by
    rw [Real.log_mul (by norm_num) hN0.ne']
    have ht := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
      (by exact_mod_cast (show 2 ≤ N by omega) : (2 : ℝ) ≤ N)
    linarith
  have hW : (∑ k ∈ I, z082weight k) ≤ (H + 2 * D * Real.log (N : ℝ)) / (2 * C2) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * C2)).2
    have he := (le_abs_self _).trans hmean'
    have ht := mul_le_mul_of_nonneg_left hlog2 hD.le
    linarith only [he, ht]
  have hmain :
      (∑ k ∈ I, ∑ a ∈ Icc 1 (k-1), vonMangoldt a * vonMangoldt (k-a)) ≤
      (∑ k ∈ I, (C0 * (N : ℝ) * z082weight k + E * (N : ℝ))) := by
    apply sum_le_sum
    intro k hk
    exact z082point C0 B hC0 hB hpairs hN (mem_Ioc.mp hk).2
  have hpart : (H : ℝ) + 2 * D * Real.log (N : ℝ) ≤
        (1 + 2 * D) * ((H : ℝ) + Real.log (N : ℝ)) := by
    have hh := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hD.le)
      (Nat.cast_nonneg (α := ℝ) H)
    linarith only [hh, hlog]
  calc
    _ ≤ ∑ k ∈ I, (C0 * (N : ℝ) * z082weight k + E * (N : ℝ)) := hmain
    _ = (C0 * (N : ℝ)) * (∑ k ∈ I, z082weight k) + (H : ℝ) * (E * (N : ℝ)) := by
      rw [sum_add_distrib, ← mul_sum, sum_const, hcard, nsmul_eq_mul]
    _ ≤ (C0 * (N : ℝ)) * ((H + 2 * D * Real.log (N : ℝ)) / (2 * C2)) +
        (H : ℝ) * (E * (N : ℝ)) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hW (by positivity : 0 ≤ C0 * (N : ℝ))) le_rfl
    _ ≤ (C0 * (N : ℝ)) *
        (((1 + 2 * D) * ((H : ℝ) + Real.log (N : ℝ))) / (2 * C2)) +
        ((H : ℝ) + Real.log (N : ℝ)) * (E * (N : ℝ)) := by
      exact add_le_add (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hpart (by positivity)) (by positivity))
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    _ = C * (N : ℝ) * ((H : ℝ) + Real.log (N : ℝ)) := by
      dsimp [C]
      ring
