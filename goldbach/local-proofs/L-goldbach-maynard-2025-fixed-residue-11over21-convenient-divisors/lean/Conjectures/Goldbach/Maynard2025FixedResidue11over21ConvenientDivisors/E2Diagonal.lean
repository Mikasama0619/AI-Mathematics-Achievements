import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.E2Polar

/-
Section 18. The physical off-diagonal of the private CRT transform.
We keep both signs of the dual variable, and insert the whole Mobius
identity only after completing the c sum. No cut on c depending on the
first frequency is permitted here.

The dyadic partition, generic Mobius reindexing, zero and high bounds
adapt TripleRoughBFICompletion and TripleRoughBFISlice in Goldbach
10ed3398bc0117481174ea2782e043bb1e15d31a (Meredith2328), with the
Erdos287 DI estimates (Apache-2.0, see LICENSE). The physical packet,
dependent label injection and signed family identities are for the private CRT.
-/

namespace MaynardReduction.TripleSpectrum

open Finset Filter Complex MeasureTheory
open MaynardReduction.TripleSpectrum.Raised
open MaynardReduction.TripleSpectrum.Raised.Additive
open Erdos287 Erdos287.DIMellin
open scoped BigOperators Topology Classical ComplexConjugate SchwartzMap FourierTransform

noncomputable section

-- The frequency windows are inclusive at both ends. The quarter shift
-- after the first window is essential for a genuine disjoint partition.
def lScale (k : ℕ) : ℝ := if k = 0 then 1 else ((2 ^ k : ℕ) : ℝ) + 1 / 4

lemma one_le_lScale (k : ℕ) : 1 ≤ lScale k := by
  unfold lScale; split_ifs
  · exact le_rfl
  · have h1 : (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow k 2 (by norm_num)
    linarith

lemma lScale_le (k : ℕ) : lScale k ≤ 2 * ((2 ^ k : ℕ) : ℝ) := by
  unfold lScale; split_ifs with hk
  · subst hk; norm_num
  · have h1 : (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow k 2 (by norm_num)
    linarith

lemma frequencyWindow_lScale (k : ℕ) :
    DIMellin.frequencyWindow (lScale k) =
      if k = 0 then Finset.Icc 1 2 else Finset.Ioc (2 ^ k) (2 ^ (k + 1)) := by
  have h1 : 0 ≤ lScale k := (zero_le_one).trans (one_le_lScale k)
  ext n
  have hmem : n ∈ DIMellin.frequencyWindow (lScale k) ↔
      lScale k ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * lScale k := by
    constructor
    · exact fun hn => frequencyWindow_bounds h1 hn
    · rintro ⟨hlo, hhi⟩
      have hpos : 1 ≤ n := by
        have : (1 : ℝ) ≤ (n : ℝ) := (one_le_lScale k).trans hlo
        exact_mod_cast this
      change n ∈ (Finset.Icc 1 ⌊2 * lScale k⌋₊).filter (fun m : ℕ => lScale k ≤ (m : ℝ))
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, Nat.le_floor hhi⟩, hlo⟩
  rw [hmem]
  split_ifs with hk
  · subst hk; simp only [lScale, ↓reduceIte, Finset.mem_Icc]
    constructor
    · rintro ⟨a, b⟩; exact ⟨by exact_mod_cast a, by exact_mod_cast (show (n : ℝ) ≤ 2 by linarith)⟩
    · rintro ⟨a, b⟩; exact ⟨by exact_mod_cast a, by norm_num; exact_mod_cast b⟩
  · simp only [lScale, hk, ↓reduceIte, Finset.mem_Ioc]
    have hpow : (2 : ℝ) ^ (k + 1) = 2 * ((2 ^ k : ℕ) : ℝ) := by rw [pow_succ']; push_cast; ring
    have hpowN : ((2 ^ (k + 1) : ℕ) : ℝ) = 2 * ((2 ^ k : ℕ) : ℝ) := by rw [pow_succ']; push_cast; ring
    constructor
    · rintro ⟨a, b⟩
      have hlt : ((2 ^ k : ℕ) : ℝ) < (n : ℝ) := by linarith
      have hle : (n : ℝ) < ((2 ^ (k + 1) + 1 : ℕ) : ℝ) := by push_cast; linarith
      exact ⟨by exact_mod_cast hlt, Nat.lt_succ_iff.mp (by exact_mod_cast hle)⟩
    · rintro ⟨a, b⟩
      have ha : ((2 ^ k : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by
        have : 2 ^ k + 1 ≤ n := by omega
        exact_mod_cast this
      have hb : (n : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast b
      exact ⟨by linarith, by linarith⟩

lemma lScale_pairwiseDisjoint (S : Finset ℕ) :
    (S : Set ℕ).PairwiseDisjoint (fun k => DIMellin.frequencyWindow (lScale k)) := by
  intro k₁ _ k₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]; intro n h1 h2
  rw [frequencyWindow_lScale] at h1 h2
  split_ifs at h1 h2 with hk1 hk2 hk2
  · exact hne (hk1.trans hk2.symm)
  · have hb1 := (Finset.mem_Icc.mp h1).2
    have ha2 := (Finset.mem_Ioc.mp h2).1
    have h2 : 2 ≤ 2 ^ k₂ := by
      have : 1 ≤ k₂ := Nat.pos_of_ne_zero hk2
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k₂ := Nat.pow_le_pow_right (by norm_num) this
    omega
  · have hb2 := (Finset.mem_Icc.mp h2).2
    have ha1 := (Finset.mem_Ioc.mp h1).1
    have h2 : 2 ≤ 2 ^ k₁ := by
      have : 1 ≤ k₁ := Nat.pos_of_ne_zero hk1
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k₁ := Nat.pow_le_pow_right (by norm_num) this
    omega
  · obtain ⟨a1, b1⟩ := Finset.mem_Ioc.mp h1
    obtain ⟨a2, b2⟩ := Finset.mem_Ioc.mp h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 2 ^ (k₁ + 1) ≤ 2 ^ k₂ := Nat.pow_le_pow_right (by norm_num) hlt
      omega
    · have : 2 ^ (k₂ + 1) ≤ 2 ^ k₁ := Nat.pow_le_pow_right (by norm_num) hgt
      omega

lemma biUnion_frequencyWindow_lScale (K : ℕ) :
    (Finset.range (K + 1)).biUnion (fun k => DIMellin.frequencyWindow (lScale k)) =
      Finset.Icc 1 (2 ^ (K + 1)) := by
  induction K with
  | zero =>
    simp [frequencyWindow_lScale]
  | succ k ih =>
    rw [Finset.range_add_one, Finset.biUnion_insert, ih, frequencyWindow_lScale]
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    ext n; simp only [Finset.mem_union, Finset.mem_Ioc, Finset.mem_Icc]
    have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ 2 (by norm_num)
    omega

set_option maxHeartbeats 1200000 in
theorem split_dual (K_L : ℕ) (G : ℤ → ℂ) (hsumm : Summable G) :
    (∑' ℓ : ℤ, G ℓ) =
      G 0 + (∑ σ_pos : Bool, ∑ k_l ∈ Finset.range (K_L + 1),
        ∑ p ∈ DIMellin.frequencyWindow (lScale k_l),
          G (if σ_pos then (p : ℤ) else -(p : ℤ))) +
        ∑' ℓ : ℤ, if ((2 ^ (K_L + 1) : ℕ) : ℝ) < (ℓ.natAbs : ℝ) then G ℓ else 0 := by
  set N : ℕ := 2 ^ (K_L + 1)
  have hsplit_tsum : (∑' ℓ : ℤ, G ℓ) =
      (∑ ℓ ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), G ℓ) +
      (∑' ℓ : ℤ, if (N : ℝ) < (ℓ.natAbs : ℝ) then G ℓ else 0) := by
    have h1 := (hsumm.sum_add_tsum_compl (s := Finset.Icc (-(N : ℤ)) (N : ℤ))).symm
    rw [h1]; congr 1
    rw [tsum_subtype (Finset.Icc (-(N : ℤ)) (N : ℤ) : Set ℤ)ᶜ G]
    refine tsum_congr fun ℓ => ?_
    by_cases h : (N : ℝ) < (ℓ.natAbs : ℝ)
    · have hnot : ℓ ∉ (Finset.Icc (-(N : ℤ)) (N : ℤ) : Set ℤ) := by
        rw [Finset.mem_coe, Finset.mem_Icc]
        have hNlt : N < ℓ.natAbs := by exact_mod_cast h
        omega
      rw [Set.indicator_of_mem hnot]; simp only [h, ↓reduceIte]
    · have hin : ℓ ∈ (Finset.Icc (-(N : ℤ)) (N : ℤ) : Set ℤ) := by
        rw [Finset.mem_coe, Finset.mem_Icc]
        have hNle : ℓ.natAbs ≤ N := by exact_mod_cast (not_lt.mp h)
        omega
      rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hin)]; simp only [h, ↓reduceIte]

  have hmid : (∑ ℓ ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), G ℓ) =
      G 0 + ∑ σ_pos : Bool, ∑ k_l ∈ Finset.range (K_L + 1), ∑ p ∈ DIMellin.frequencyWindow (lScale k_l),
        G (if σ_pos then (p : ℤ) else -(p : ℤ)) := by
    have h0mem : (0 : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) :=
      Finset.mem_Icc.mpr ⟨Int.neg_nonpos_of_nonneg (Int.natCast_nonneg N), Int.natCast_nonneg N⟩
    rw [← Finset.add_sum_erase _ _ h0mem]
    congr 1
    have hbi : ∀ σ_pos : Bool,
        (∑ k_l ∈ Finset.range (K_L + 1), ∑ p ∈ DIMellin.frequencyWindow (lScale k_l),
          G (if σ_pos then (p : ℤ) else -(p : ℤ))) =
        ∑ p ∈ Finset.Icc 1 N, G (if σ_pos then (p : ℤ) else -(p : ℤ)) := fun σ_pos => by
      rw [← Finset.sum_biUnion (lScale_pairwiseDisjoint _), biUnion_frequencyWindow_lScale]
    simp_rw [hbi, Fintype.sum_bool]
    have hunion : (Finset.Icc (-(N : ℤ)) (N : ℤ)).erase 0 =
        Finset.Icc (1 : ℤ) (N : ℤ) ∪ Finset.Icc (-(N : ℤ)) (-1) := by
      ext ℓ; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.Icc (1 : ℤ) (N : ℤ)) (Finset.Icc (-(N : ℤ)) (-1)) := by
      rw [Finset.disjoint_left]; intro ℓ h1 h2
      have := (Finset.mem_Icc.mp h1).1; have := (Finset.mem_Icc.mp h2).2; omega
    rw [hunion, Finset.sum_union hdisj]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_bij (fun (ℓ : ℤ) _ => ℓ.toNat) ?_ ?_ ?_ ?_
      · intro ℓ hℓ; obtain ⟨a, b⟩ := Finset.mem_Icc.mp hℓ; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro a ha b hb heq; obtain ⟨ha1, _⟩ := Finset.mem_Icc.mp ha; obtain ⟨hb1, _⟩ := Finset.mem_Icc.mp hb; omega
      · intro p hp; obtain ⟨hp1, hp2⟩ := Finset.mem_Icc.mp hp
        exact ⟨(p : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp⟩
      · intro ℓ hℓ; obtain ⟨ha1, _⟩ := Finset.mem_Icc.mp hℓ
        simp only [↓reduceIte, Int.toNat_of_nonneg (by omega : 0 ≤ ℓ)]
    · refine Finset.sum_bij (fun (ℓ : ℤ) _ => (-ℓ).toNat) ?_ ?_ ?_ ?_
      · intro ℓ hℓ; obtain ⟨a, b⟩ := Finset.mem_Icc.mp hℓ; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro a ha b hb heq; obtain ⟨_, ha2⟩ := Finset.mem_Icc.mp ha; obtain ⟨_, hb2⟩ := Finset.mem_Icc.mp hb; omega
      · intro p hp; obtain ⟨hp1, hp2⟩ := Finset.mem_Icc.mp hp
        exact ⟨-(p : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp⟩
      · intro ℓ hℓ; obtain ⟨_, hb2⟩ := Finset.mem_Icc.mp hℓ
        have h1 : -(((-ℓ).toNat : ℕ) : ℤ) = ℓ := by omega
        simp only [Bool.false_eq_true, ↓reduceIte, h1]
  rw [hsplit_tsum, hmid]

theorem mobius_reindex {r_e0 r₂ : ℕ} (hre0 : 0 < r_e0)
    {C_max : ℝ} (hC : 0 ≤ C_max) (T : ℕ → ℂ) :
    (∑ c ∈ (Finset.Icc 1 ⌊C_max⌋₊).filter (fun c => c.Coprime r_e0 ∧ c.Coprime r₂), T c) =
      ∑ S ∈ r_e0.divisors.filter (fun S => r₂.Coprime S),
        (ArithmeticFunction.moebius S : ℂ) *
          ∑ c' ∈ (Finset.Icc 1 ⌊C_max / (S : ℝ)⌋₊).filter (fun c' => r₂.Coprime c'), T (S * c') := by
  have hind : ∀ c : ℕ, (if c.Coprime r_e0 then T c else 0) =
      ∑ S ∈ r_e0.divisors, if S ∣ c then (ArithmeticFunction.moebius S : ℂ) * T c else 0 := by
    intro c
    have h1 : (∑ S ∈ r_e0.divisors, if S ∣ c then (ArithmeticFunction.moebius S : ℂ) else 0) =
        if c.Coprime r_e0 then (1 : ℂ) else 0 := by
      simpa only [Int.natAbs_natCast] using (TripleCRT.moebius_mask (a := (r_e0 : ℤ)) (by exact_mod_cast hre0.ne') c).symm
    calc (if c.Coprime r_e0 then T c else 0)
        = (if c.Coprime r_e0 then (1 : ℂ) else 0) * T c := by split_ifs <;> simp
      _ = (∑ S ∈ r_e0.divisors, if S ∣ c then (ArithmeticFunction.moebius S : ℂ) else 0) * T c := by rw [h1]
      _ = _ := by rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun S _ => by split_ifs <;> simp
  have hfil_split : (Finset.Icc 1 ⌊C_max⌋₊).filter (fun c => c.Coprime r_e0 ∧ c.Coprime r₂) =
      ((Finset.Icc 1 ⌊C_max⌋₊).filter (fun c => c.Coprime r₂)).filter (fun c => c.Coprime r_e0) := by
    ext c; simp only [Finset.mem_filter]; tauto
  rw [hfil_split, Finset.sum_filter]
  simp_rw [hind]
  rw [Finset.sum_comm]
  have hdrop : (∑ S ∈ r_e0.divisors,
        ∑ c ∈ (Finset.Icc 1 ⌊C_max⌋₊).filter (fun c => c.Coprime r₂),
          if S ∣ c then (ArithmeticFunction.moebius S : ℂ) * T c else 0) =
      ∑ S ∈ r_e0.divisors.filter (fun S => r₂.Coprime S),
        ∑ c ∈ (Finset.Icc 1 ⌊C_max⌋₊).filter (fun c => c.Coprime r₂),
          if S ∣ c then (ArithmeticFunction.moebius S : ℂ) * T c else 0 := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun S _ hnot => ?_
    apply Finset.sum_eq_zero; intro c hc
    split_ifs with hSc
    · exfalso; apply hnot
      exact Finset.mem_filter.mpr ⟨‹_›, ((Finset.mem_filter.mp hc).2.coprime_dvd_left hSc).symm⟩
    · rfl
  rw [hdrop]
  refine Finset.sum_congr rfl fun S hS => ?_
  obtain ⟨hS_div, hcop_r2S⟩ := Finset.mem_filter.mp hS
  have hS_pos : 0 < S := Nat.pos_of_mem_divisors hS_div
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS_pos
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  congr 1
  refine Finset.sum_bij (fun c _ => c / S) ?_ ?_ ?_ ?_
  · intro c hc
    obtain ⟨hc1, hSc⟩ := Finset.mem_filter.mp hc
    obtain ⟨hIcc, hcr2⟩ := Finset.mem_filter.mp hc1
    have hmul : S * (c / S) = c := Nat.mul_div_cancel' hSc
    have hc'_pos : 1 ≤ c / S := by
      have h1 := (Finset.mem_Icc.mp hIcc).1
      by_contra h0; have hz : c / S = 0 := Nat.eq_zero_of_not_pos (by omega); rw [hz, mul_zero] at hmul; omega
    have hc'_le : c / S ≤ ⌊C_max / (S : ℝ)⌋₊ := by
      refine Nat.le_floor ?_
      rw [le_div_iff₀ hSR, mul_comm]
      have h1 : (c : ℝ) ≤ C_max := (Nat.cast_le.mpr (Finset.mem_Icc.mp hIcc).2).trans (Nat.floor_le hC)
      have h2 : (S : ℝ) * ((c / S : ℕ) : ℝ) = (c : ℝ) := by exact_mod_cast hmul
      linarith
    have hc'_cop : r₂.Coprime (c / S) := by
      rw [← hmul] at hcr2; exact (Nat.coprime_mul_iff_right.mp hcr2.symm).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hc'_pos, hc'_le⟩, hc'_cop⟩
  · intro c₁ hc₁ c₂ hc₂ heq
    have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hc₁).2
    have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hc₂).2
    rw [← h1, ← h2, heq]
  · intro c' hc'
    obtain ⟨hIcc, hc'_cop⟩ := Finset.mem_filter.mp hc'
    have hc'_le : (c' : ℝ) ≤ C_max / (S : ℝ) :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hIcc).2).trans (Nat.floor_le (by positivity))
    have hSc'_le : S * c' ≤ ⌊C_max⌋₊ := by
      refine Nat.le_floor ?_
      have h1 := (le_div_iff₀ hSR).mp hc'_le
      push_cast; linarith
    refine ⟨S * c', Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.mul_pos hS_pos (Finset.mem_Icc.mp hIcc).1, hSc'_le⟩,
      (hcop_r2S.mul_right hc'_cop).symm⟩, dvd_mul_right S c'⟩, Nat.mul_div_cancel_left c' hS_pos⟩
  · intro c hc; rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hc).2]

-- We will commute two independent finite actions past one another.
-- The first one is the h-pair, masked at the resonant integer m = 0.
def rowAction (x : CRTLabel) (a : ℤ) (H : ℕ) (ω : ℝ) (F : ℤ → ℂ) : ℂ :=
  ∑ h ∈ positiveFreq H, ∑ k ∈ positiveFreq H,
    if TripleCRT.freq a h k x.e₁ x.e₂ x.n₁ x.n₂ = 0 then 0 else
      positiveFreqWeight H ω h * conj (positiveFreqWeight H ω k) *
        F (TripleCRT.freq a h k x.e₁ x.e₂ x.n₁ x.n₂)

theorem rowAction_add (x : CRTLabel) (a : ℤ) (H : ℕ) (ω : ℝ) (F G : ℤ → ℂ) :
    rowAction x a H ω (fun m => F m + G m) = rowAction x a H ω F + rowAction x a H ω G := by
  unfold rowAction
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp only [zero_add, mul_add]

theorem rowAction_scale (x : CRTLabel) (a : ℤ) (H : ℕ) (ω : ℝ) (z : ℂ) (F : ℤ → ℂ) :
    rowAction x a H ω (fun m => z * F m) = z * rowAction x a H ω F := by
  unfold rowAction
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> ring

theorem rowAction_sum {ι : Type*} (x : CRTLabel) (a : ℤ) (H : ℕ) (ω : ℝ)
    (I : Finset ι) (F : ι → ℤ → ℂ) :
    rowAction x a H ω (fun m => ∑ i ∈ I, F i m) = ∑ i ∈ I, rowAction x a H ω (F i) := by
  unfold rowAction
  rw [Finset.sum_comm (s := I)]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_comm (s := I)]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hz : TripleCRT.freq a h k x.e₁ x.e₂ x.n₁ x.n₂ = 0 <;>
    simp only [hz, ↓reduceIte, Finset.sum_const_zero, Finset.mul_sum]

theorem rowAction_bound (x : CRTLabel) (a : ℤ) (H : ℕ) (ω : ℝ) (F : ℤ → ℂ)
    {T : ℝ} (hT : 0 ≤ T) (h : ∀ h ∈ positiveFreq H, ∀ k ∈ positiveFreq H,
      let m := TripleCRT.freq a h k x.e₁ x.e₂ x.n₁ x.n₂
      m ≠ 0 → ‖F m‖ ≤ T) :
    ‖rowAction x a H ω F‖ ≤ (2 * (H : ℝ)) ^ 2 * positiveBudget ^ 2 * T := by
  have hW (r : ℤ) (hr : r ∈ positiveFreq H) : ‖positiveFreqWeight H ω r‖ ≤ positiveBudget := by
    rw [positiveFreqWeight_eq ω hr, norm_mul, Additive.norm_phase, mul_one]
    exact positiveBand_size _
  have hP := positiveBudget_nonneg
  have hc : (positiveFreq H).card = 2 * H := by
    unfold positiveFreq
    rw [Int.card_Icc]
    omega
  unfold rowAction
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _r ∈ positiveFreq H, ∑ _s ∈ positiveFreq H, positiveBudget ^ 2 * T := by
      refine Finset.sum_le_sum fun r hr => (norm_sum_le _ _).trans (Finset.sum_le_sum fun s hs => ?_)
      split_ifs with hz
      · rw [norm_zero]
        positivity
      · rw [norm_mul, norm_mul, RCLike.norm_conj, pow_two]
        exact mul_le_mul (mul_le_mul (hW _ hr) (hW _ hs) (norm_nonneg _) hP)
          (h r hr s hs hz) (norm_nonneg _) (by positivity)
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, hc, Nat.cast_mul, Nat.cast_ofNat]
      ring

def cRange (x : CRTLabel) (C : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊5 * C⌋₊).filter fun c => c.Coprime x.B ∧ c.Coprime x.r₂

def cFactor (x : CRTLabel) (C D : ℝ) (c : ℕ) : ℂ :=
  (cWeight ((c : ℝ) / C) : ℂ) * ((D / ((x.B : ℝ) * (c : ℝ)) : ℝ) : ℂ)

def cAction (x : CRTLabel) (C D : ℝ) (F : ℕ → ℂ) : ℂ :=
  ∑ c ∈ cRange x C, cFactor x C D c * F c

theorem cAction_add (x : CRTLabel) (C D : ℝ) (F G : ℕ → ℂ) :
    cAction x C D (fun c => F c + G c) = cAction x C D F + cAction x C D G := by
  simp only [cAction, mul_add, Finset.sum_add_distrib]

theorem cAction_sum {ι : Type*} (x : CRTLabel) (C D : ℝ) (I : Finset ι) (F : ι → ℕ → ℂ) :
    cAction x C D (fun c => ∑ i ∈ I, F i c) = ∑ i ∈ I, cAction x C D (F i) := by
  simp only [cAction, Finset.mul_sum]
  exact Finset.sum_comm

theorem rowAction_cAction (x : CRTLabel) (a : ℤ) (H : ℕ) (ω C D : ℝ) (F : ℕ → ℤ → ℂ) :
    rowAction x a H ω (fun m => cAction x C D (fun c => F c m)) =
    cAction x C D (fun c => rowAction x a H ω (F c)) := by
  unfold cAction
  rw [rowAction_sum x a H ω _ (fun c m => cFactor x C D c * F c m)]
  exact Finset.sum_congr rfl fun c _ => rowAction_scale x a H ω _ (F c)

theorem dualPiece_summable {x : CRTLabel} (hB : 0 < x.B) {D : ℝ} (hD : 0 < D)
    {c : ℕ} (hc : 0 < c) (m : ℤ) : Summable (fun ℓ => dualPiece x D c ℓ m) := by
  let _ : NeZero c := ⟨hc.ne'⟩
  simp only [dualPiece, hc, ↓reduceDIte]
  exact (TripleCRT.dual_summable hB x.μ hD ((m : ZMod c) * (x.r₂ : ZMod c)⁻¹)).of_norm

def fullDual (x : CRTLabel) (C D : ℝ) (m : ℤ) : ℂ :=
  cAction x C D fun c => ∑' ℓ : ℤ, dualPiece x D c ℓ m

def centerDual (x : CRTLabel) (C D : ℝ) (m : ℤ) : ℂ :=
  cAction x C D fun c => dualPiece x D c 0 m

def tailDual (x : CRTLabel) (C D : ℝ) (K : ℕ) (m : ℤ) : ℂ :=
  cAction x C D fun c => ∑' ℓ : ℤ,
    if ((2 ^ (K + 1) : ℕ) : ℝ) < (ℓ.natAbs : ℝ) then dualPiece x D c ℓ m else 0

def bandDual (x : CRTLabel) (C D : ℝ) (σ : Bool) (P : ℝ) (m : ℤ) : ℂ :=
  cAction x C D fun c => ∑ p ∈ DIMellin.frequencyWindow P,
    dualPiece x D c (if σ then (p : ℤ) else -(p : ℤ)) m

theorem fullDual_eq {x : CRTLabel} (hB : 0 < x.B) (C : ℝ) {D : ℝ} (hD : 0 < D)
    (K : ℕ) (m : ℤ) :
    fullDual x C D m = centerDual x C D m +
      (∑ σ : Bool, ∑ k ∈ Finset.range (K + 1), bandDual x C D σ (lScale k) m) +
        tailDual x C D K m := by
  let G := fun σ : Bool => fun k c : ℕ => ∑ p ∈ DIMellin.frequencyWindow (lScale k),
    dualPiece x D c (if σ then (p : ℤ) else -(p : ℤ)) m
  have he : (∑ σ : Bool, ∑ k ∈ Finset.range (K + 1), bandDual x C D σ (lScale k) m) =
      cAction x C D (fun c => ∑ σ : Bool, ∑ k ∈ Finset.range (K + 1), G σ k c) := by
    rw [cAction_sum x C D _ (fun σ c => ∑ k ∈ Finset.range (K + 1), G σ k c)]
    exact Finset.sum_congr rfl fun σ _ => (cAction_sum x C D _ (G σ)).symm
  rw [he, centerDual, tailDual, ← cAction_add, ← cAction_add]
  unfold fullDual cAction
  refine Finset.sum_congr rfl fun c hc => congrArg (cFactor x C D c * ·) ?_
  exact split_dual K _ (dualPiece_summable hB hD (Finset.mem_Icc.mp (Finset.mem_filter.mp hc).1).1 m)

def actualPair (x : CRTLabel) (a : ℤ) (C D : ℝ) (h k : ℤ) : ℂ :=
  ∑ c ∈ Finset.Icc 1 ⌊5 * C⌋₊,
    if hc : 0 < c then
      letI : NeZero c := ⟨hc.ne'⟩
      (cWeight ((c : ℝ) / C) : ℂ) *
        TripleCRT.transformed c x.k a D ⟨x.e₁, x.n₁, h⟩ ⟨x.e₂, x.n₂, k⟩
    else 0

theorem actualPair_eq {x : CRTLabel}
    (hx : TripleCRT.Compatible x.k x.e₁ x.e₂ x.n₁ x.n₂)
    (a : ℤ) (C D : ℝ) (h k : ℤ) :
    actualPair x a C D h k = fullDual x C D (TripleCRT.freq a h k x.e₁ x.e₂ x.n₁ x.n₂) := by
  unfold actualPair fullDual cAction cRange
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hp := (Finset.mem_Icc.mp hc).1
  have hp' : 0 < c := hp
  let _ : NeZero c := ⟨hp'.ne'⟩
  have he : TripleCRT.Accepted c x.k ⟨x.e₁, x.n₁, h⟩ ⟨x.e₂, x.n₂, k⟩ ↔
      c.Coprime x.B ∧ c.Coprime x.r₂ :=
    ⟨fun hh => ⟨hh.hB, hh.hR⟩, fun hh => ⟨hx, hh.1, hh.2⟩⟩
  simp only [hp', ↓reduceDIte, TripleCRT.transformed, he, dualPiece, cFactor]
  split_ifs
  · rw [mul_assoc]
    rfl
  · exact mul_zero _

def physicalOff (x : CRTLabel) (a : ℤ) (H : ℕ) (ω C D : ℝ) : ℂ :=
  ∑ h ∈ positiveFreq H, ∑ k ∈ positiveFreq H,
    if TripleCRT.freq a h k x.e₁ x.e₂ x.n₁ x.n₂ = 0 then 0 else
      positiveFreqWeight H ω h * conj (positiveFreqWeight H ω k) * actualPair x a C D h k

theorem physicalOff_full {x : CRTLabel}
    (hx : TripleCRT.Compatible x.k x.e₁ x.e₂ x.n₁ x.n₂)
    (a : ℤ) (H : ℕ) (ω C D : ℝ) :
    physicalOff x a H ω C D = rowAction x a H ω (fullDual x C D) := by
  unfold physicalOff rowAction
  simp_rw [actualPair_eq hx]

theorem bandDual_rows (x : CRTLabel) (a : ℤ) (H : ℕ) (ω C D : ℝ) (σ : Bool) (P : ℝ) :
    rowAction x a H ω (bandDual x C D σ P) =
      cAction x C D (fun c => ∑ p ∈ DIMellin.frequencyWindow P,
        pairedKernel x a H ω D c (if σ then (p : ℤ) else -(p : ℤ))) := by
  let F := fun (c : ℕ) (p : ℕ) => dualPiece x D c (if σ then (p : ℤ) else -(p : ℤ))
  refine Eq.trans (rowAction_cAction x a H ω C D
    (fun c m => ∑ p ∈ DIMellin.frequencyWindow P, F c p m)) ?_
  exact congrArg (cAction x C D) (funext fun c => rowAction_sum x a H ω _ (F c))

-- Define the extra coordinate only after the full block has been completed.
def CRTLabel.rescale (x : CRTLabel) (S : ℕ) : CRTLabel := {x with S := S}

def CRTLabel.slices (x : CRTLabel) : Finset ℕ :=
  x.B.divisors.filter fun S => x.r₂.Coprime S

theorem CRTLabel.Valid.rescale {x : CRTLabel} (hx : x.Valid) {S : ℕ} (hS : S ∈ x.slices) :
    (x.rescale S).Valid ∧ (x.rescale S).S ∣ (x.rescale S).B := by
  obtain ⟨hd, hcop⟩ := Finset.mem_filter.mp hS
  exact ⟨⟨hx.crt, hx.n₁_pos, hx.n₂_pos, hx.unequal, Nat.pos_of_mem_divisors hd, hcop⟩,
    Nat.dvd_of_mem_divisors hd⟩

theorem bandDual_slices {x : CRTLabel}
    (hx : TripleCRT.Compatible x.k x.e₁ x.e₂ x.n₁ x.n₂) (a : ℤ) (H : ℕ)
    (ω : ℝ) {C : ℝ} (hC : 0 < C) (D : ℝ) (σ : Bool) (P : ℝ) :
    rowAction x a H ω (bandDual x C D σ P) =
      ∑ S ∈ x.slices, (ArithmeticFunction.moebius S : ℂ) *
        completionAction σ (x.rescale S) C D P (pairedKernel (x.rescale S) a H ω D) := by
  have hB : 0 < x.B := (Nat.zero_le _).trans_lt (TripleCRT.shift_bounds hx).1
  rw [bandDual_rows]
  exact mobius_reindex (r₂ := x.r₂) hB (C_max := 5 * C) (by positivity)
    (fun c => cFactor x C D c * ∑ p ∈ DIMellin.frequencyWindow P,
      pairedKernel x a H ω D c (if σ then (p : ℤ) else -(p : ℤ)))

def edgeDual (x : CRTLabel) (a : ℤ) (H : ℕ) (ω C D : ℝ) (K : ℕ) : ℂ :=
  rowAction x a H ω (centerDual x C D) + rowAction x a H ω (tailDual x C D K)

set_option maxHeartbeats 1000000 in
theorem physicalOff_split {x : CRTLabel}
    (hx : TripleCRT.Compatible x.k x.e₁ x.e₂ x.n₁ x.n₂) (a : ℤ) (H : ℕ)
    (ω : ℝ) {C D : ℝ} (hC : 0 < C) (hD : 0 < D) (K : ℕ) :
    physicalOff x a H ω C D =
    edgeDual x a H ω C D K +
      ∑ σ : Bool, ∑ k ∈ Finset.range (K + 1), ∑ S ∈ x.slices,
        (ArithmeticFunction.moebius S : ℂ) *
        completionAction σ (x.rescale S) C D (lScale k) (pairedKernel (x.rescale S) a H ω D) := by
  have hB : 0 < x.B := (Nat.zero_le _).trans_lt (TripleCRT.shift_bounds hx).1
  let F := fun σ : Bool => fun k => bandDual x C D σ (lScale k)
  have he : fullDual x C D = fun m => centerDual x C D m +
      (∑ σ : Bool, ∑ k ∈ Finset.range (K + 1), F σ k m) + tailDual x C D K m :=
    funext fun m => fullDual_eq hB C hD K m
  rw [physicalOff_full hx, he, rowAction_add, rowAction_add, edgeDual, add_right_comm,
    rowAction_sum x a H ω _ (fun σ m => ∑ k ∈ Finset.range (K + 1), F σ k m)]
  refine congrArg (fun z : ℂ => edgeDual x a H ω C D K + z) (Finset.sum_congr rfl fun σ _ => ?_)
  rw [rowAction_sum x a H ω _ (F σ)]
  exact Finset.sum_congr rfl fun k _ => bandDual_slices hx a H ω hC D σ (lScale k)

-- The enlarged index set does not force a sum of norms over Mobius slices.
abbrev SliceIndex (ι : Type*) := (Σ _ : ι, ℕ)

def expanded {ι : Type*} (Idx : Finset ι) (f : ι → CRTLabel) : Finset (SliceIndex ι) :=
  Idx.sigma (fun i => (f i).slices)

def expandedLabel {ι : Type*} (f : ι → CRTLabel) (p : SliceIndex ι) : CRTLabel :=
  (f p.1).rescale p.2

def expandedCoeff {ι : Type*} (w : ι → ℂ) (p : SliceIndex ι) : ℂ :=
  w p.1 * (ArithmeticFunction.moebius p.2 : ℂ)

theorem expanded_valid {ι : Type*} {Idx : Finset ι} {f : ι → CRTLabel}
    (hv : ∀ i ∈ Idx, (f i).Valid) (p : SliceIndex ι) (hp : p ∈ expanded Idx f) :
    (expandedLabel f p).Valid ∧ (expandedLabel f p).S ∣ (expandedLabel f p).B := by
  obtain ⟨hi, hS⟩ := Finset.mem_sigma.mp hp
  exact (hv _ hi).rescale hS

theorem expanded_injective {ι : Type*} {Idx : Finset ι} {f : ι → CRTLabel}
    (hinj : Set.InjOn f (Idx : Set ι)) (h1 : ∀ i ∈ Idx, (f i).S = 1) :
    Set.InjOn (expandedLabel f) (expanded Idx f : Set (SliceIndex ι)) := by
  rintro ⟨i, s⟩ hi ⟨j, t⟩ hj hij
  have h₁ : i ∈ Idx := (Finset.mem_sigma.mp hi).1
  have h₂ : j ∈ Idx := (Finset.mem_sigma.mp hj).1
  have hs : s = t := congrArg CRTLabel.S hij
  have he : (f i).rescale 1 = (f j).rescale 1 := congrArg (fun x => x.rescale 1) hij
  have hres (x : CRTLabel) (h : x.S = 1) : x.rescale 1 = x := by rw [← h]; rfl
  rw [hres _ (h1 _ h₁), hres _ (h1 _ h₂)] at he
  have h' : i = j := hinj h₁ h₂ he
  subst j
  subst t
  rfl

theorem expanded_norm {ι : Type*} (w : ι → ℂ) (p : SliceIndex ι) :
    ‖expandedCoeff w p‖ ≤ ‖w p.1‖ := by
  rw [expandedCoeff, norm_mul, Complex.norm_intCast]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := p.2)

def signedSlice {ι : Type*} (Idx : Finset ι) (f : ι → CRTLabel) (w : ι → ℂ)
    (a : ℤ) (H : ℕ) (ω C D : ℝ) (σ : Bool) (P : ℝ) : ℂ :=
  ∑ p ∈ expanded Idx f, expandedCoeff w p *
    completionAction σ (expandedLabel f p) C D P (pairedKernel (expandedLabel f p) a H ω D)

theorem signedSlice_eq {ι : Type*} (Idx : Finset ι) (f : ι → CRTLabel) (w : ι → ℂ)
    (a : ℤ) (H : ℕ) (ω C D : ℝ) (σ : Bool) (P : ℝ) :
    signedSlice Idx f w a H ω C D σ P =
      ∑ i ∈ Idx, w i * ∑ S ∈ (f i).slices, (ArithmeticFunction.moebius S : ℂ) *
        completionAction σ ((f i).rescale S) C D P (pairedKernel ((f i).rescale S) a H ω D) := by
  unfold signedSlice expanded
  rw [Finset.sum_sigma]
  simp only [expandedCoeff, expandedLabel, Finset.mul_sum, mul_assoc]

set_option maxHeartbeats 1600000 in
theorem physical_family_eq {ι : Type*} (Idx : Finset ι) (f : ι → CRTLabel) (w : ι → ℂ)
    (hv : ∀ i ∈ Idx, TripleCRT.Compatible (f i).k (f i).e₁ (f i).e₂ (f i).n₁ (f i).n₂)
    (a : ℤ) (H : ℕ) (ω : ℝ) {C D : ℝ} (hC : 0 < C) (hD : 0 < D) (K : ℕ) :
    (∑ i ∈ Idx, w i * physicalOff (f i) a H ω C D) =
      (∑ i ∈ Idx, w i * edgeDual (f i) a H ω C D K) +
        ∑ σ : Bool, ∑ k ∈ Finset.range (K + 1), signedSlice Idx f w a H ω C D σ (lScale k) := by
  let F := fun (i : ι) (σ : Bool) (k : ℕ) => ∑ S ∈ (f i).slices,
    (ArithmeticFunction.moebius S : ℂ) *
      completionAction σ ((f i).rescale S) C D (lScale k) (pairedKernel ((f i).rescale S) a H ω D)
  trans ∑ i ∈ Idx, w i * (edgeDual (f i) a H ω C D K +
    ∑ σ : Bool, ∑ k ∈ Finset.range (K + 1), F i σ k)
  · exact Finset.sum_congr rfl fun i hi => congrArg (w i * ·)
      (physicalOff_split (hv i hi) a H ω hC hD K)
  simp only [mul_add, Finset.sum_add_distrib]
  refine congrArg (_ + ·) ?_
  simp_rw [signedSlice_eq]
  change (∑ i ∈ Idx, w i * ∑ σ : Bool, ∑ k ∈ Finset.range (K + 1), F i σ k) =
    ∑ σ : Bool, ∑ k ∈ Finset.range (K + 1), ∑ i ∈ Idx, w i * F i σ k
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := Idx)]
  exact Finset.sum_congr rfl fun σ _ => Finset.sum_comm

set_option maxHeartbeats 1400000 in
theorem all_signed_packets {ι : Type*} (Idx : Finset ι) (f : ι → CRTLabel) (w : ι → ℂ)
    (hv : ∀ i ∈ Idx, TripleCRT.Compatible (f i).k (f i).e₁ (f i).e₂ (f i).n₁ (f i).n₂)
    {a : ℤ} {H J : ℕ} {L : ℝ} (ha : a ≠ 0)
    (hu : ∀ i ∈ Idx, ((f i).u : ℝ) ≤ 4 * L) (hvr : ∀ i ∈ Idx, ((f i).v : ℝ) ≤ 4 * L)
    (hJ : 16 * (H : ℝ) * L ≤ ((3 : ℝ) / 2) ^ J) (ω : ℝ)
    {C D : ℝ} (hC : 0 < C) (hD : 0 < D) (K : ℕ) :
    let F := fun (σ : Bool) (k : ℕ) (forward : Bool) (j : ℕ) =>
      ∑ p ∈ expanded Idx f, expandedCoeff w p *
        packetSlice σ (expandedLabel f p) a H ω C D (lScale k) forward j
    (∑ i ∈ Idx, w i * physicalOff (f i) a H ω C D) =
      (∑ i ∈ Idx, w i * edgeDual (f i) a H ω C D K) +
        ∑ σ : Bool, ∑ k ∈ Finset.range (K + 1),
        ((∑ j ∈ activeScales H L J, F σ k true j) + ∑ j ∈ activeScales H L J, F σ k false j) := by
  intro F
  rw [physical_family_eq Idx f w hv a H ω hC hD K]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun k _ => ?_)
  exact completed_family_eq (expanded Idx f) (expandedLabel f) (expandedCoeff w) ha
    (fun p hp => hu p.1 (Finset.mem_sigma.mp hp).1)
    (fun p hp => hvr p.1 (Finset.mem_sigma.mp hp).1) hJ σ ω C D (lScale k)

theorem zero_freq_c_sum_bound (S_c : Finset ℕ) {B r₂ : ℕ} (hB : 0 < B)
    {C D : ℝ} (hC : 0 < C) (hD : 0 < D)
    (hS : ∀ c ∈ S_c, 0 < c ∧ C / 2 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 5 * C ∧ r₂.Coprime c)
    {m : ℤ} (hm : m ≠ 0) :
    ‖∑ c ∈ S_c,
        (cWeight ((c : ℝ) / C) : ℂ) * ((D / ((B : ℝ) * (c : ℝ)) : ℝ) : ℂ) *
        (𝓕 (DICutoff.schwartzPhi DICutoff.order)) 0 *
        klSum c 0 m r₂‖ ≤
      400 * (D / (B : ℝ)) * (m.natAbs.divisors.card : ℝ) := by
  have hBR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hterm : ∀ c ∈ S_c,
      ‖(cWeight ((c : ℝ) / C) : ℂ) * ((D / ((B : ℝ) * (c : ℝ)) : ℝ) : ℂ) *
        (𝓕 (DICutoff.schwartzPhi DICutoff.order)) 0 *
        klSum c 0 m r₂‖ ≤
      (40 * (D / (B : ℝ))) * ((m.natAbs.gcd c : ℝ) / (c : ℝ)) := by
    intro c hc
    obtain ⟨hcpos, _, _, hr2c⟩ := hS c hc
    have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hcpos
    let : NeZero c := ⟨hcpos.ne'⟩
    rw [klSum_eq, Int.cast_zero]
    have hcw : ‖cWeight ((c : ℝ) / C)‖ ≤ 8 := by
      rw [Real.norm_of_nonneg (cWeight_nonneg _)]
      exact cWeight_le_eight _
    have hft : ‖(𝓕 (DICutoff.schwartzPhi DICutoff.order)) 0‖ ≤ 5 :=
      DICutoff.schwartzPhi_fourier_bound DICutoff.order 0
    have hram : ‖Kloosterman.sum c 0 ((m : ZMod c) * (r₂ : ZMod c)⁻¹)‖ ≤ (m.natAbs.gcd c : ℝ) := by
      rw [Nat.gcd_comm]
      exact DIZeroFrequency.ramanujan_raw_inverse_bound c m r₂ hr2c
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg hD.le (mul_nonneg hBR.le hcR.le))]
    calc ‖cWeight ((c : ℝ) / C)‖ * (D / ((B : ℝ) * (c : ℝ))) *
          ‖(𝓕 (DICutoff.schwartzPhi DICutoff.order)) 0‖ *
          ‖Kloosterman.sum c 0 ((m : ZMod c) * (r₂ : ZMod c)⁻¹)‖
        ≤ 8 * (D / ((B : ℝ) * (c : ℝ))) * 5 * (m.natAbs.gcd c : ℝ) := by gcongr
      _ = (40 * (D / (B : ℝ))) * ((m.natAbs.gcd c : ℝ) / (c : ℝ)) := by ring
  have hsum_gcd := DIZeroFrequency.sum_gcd_div_le S_c hC
    (fun c hc => ⟨(hS c hc).1, (hS c hc).2.1, (hS c hc).2.2.1⟩) m.natAbs (Int.natAbs_pos.mpr hm)
  calc ‖∑ c ∈ S_c, _‖
      ≤ ∑ c ∈ S_c, (40 * (D / (B : ℝ))) * ((m.natAbs.gcd c : ℝ) / (c : ℝ)) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    _ = (40 * (D / (B : ℝ))) * ∑ c ∈ S_c, (m.natAbs.gcd c : ℝ) / (c : ℝ) := by rw [← Finset.mul_sum]
    _ ≤ (40 * (D / (B : ℝ))) * (10 * (m.natAbs.divisors.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_gcd (by positivity)
    _ = 400 * (D / (B : ℝ)) * (m.natAbs.divisors.card : ℝ) := by ring

theorem schwartzPhi_fourier_any_decay (j : ℕ) :
    ∃ C_j : ℝ, 0 < C_j ∧ ∀ t : ℝ, t ≠ 0 →
      ‖(𝓕 (DICutoff.schwartzPhi DICutoff.order)) t‖ ≤ C_j / |t| ^ j := by
  let g : 𝓢(ℝ, ℂ) := 𝓕 (DICutoff.schwartzPhi DICutoff.order)
  obtain ⟨C, hC⟩ := g.decay' j 0
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun t ht => ?_⟩
  have h1 := hC t
  simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1
  change |t| ^ j * ‖(𝓕 (DICutoff.schwartzPhi DICutoff.order)) t‖ ≤ C at h1
  exact (le_div_iff₀' (pow_pos (abs_pos.mpr ht) j)).mpr (h1.trans (le_max_left _ _))

private lemma summable_tail_nat_rpow' {j : ℕ} (hj2 : 2 ≤ j) (L_cut : ℝ) :
    Summable (fun n : ℕ => if L_cut < (n : ℝ) then (n : ℝ) ^ (-(j : ℝ)) else 0) := by
  have hbase : Summable (fun n : ℕ => (n : ℝ) ^ (-(j : ℝ))) := by
    have hj1 : (1 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 1 < j)
    simpa [Real.rpow_neg (Nat.cast_nonneg _)] using Real.summable_nat_rpow_inv.mpr hj1
  exact hbase.of_nonneg_of_le
    (fun n => by split_ifs; exact Real.rpow_nonneg (Nat.cast_nonneg _) _; exact le_rfl)
    (fun n => by split_ifs; exact le_rfl; exact Real.rpow_nonneg (Nat.cast_nonneg _) _)

set_option maxHeartbeats 1600000 in
private lemma tail_nat_rpow_le' {j : ℕ} (hj2 : 2 ≤ j) {L_cut : ℝ} (hL : 1 ≤ L_cut) :
    (∑' n : ℕ, if L_cut < (n : ℝ) then (n : ℝ) ^ (-(j : ℝ)) else 0) ≤
      2 * L_cut ^ (1 - (j : ℝ)) := by
  have hsum_nat := summable_tail_nat_rpow' hj2 L_cut
  have hL_pos : 0 < L_cut := lt_of_lt_of_le zero_lt_one hL
  set N₀ : ℕ := ⌊L_cut⌋₊
  have hN0_gt : L_cut < ((N₀ + 1 : ℕ) : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one L_cut
  have hN01_pos : (0 : ℝ) < ((N₀ + 1 : ℕ) : ℝ) := lt_trans hL_pos hN0_gt
  have hsplit' : (∑' n : ℕ, if L_cut < (n : ℝ) then (n : ℝ) ^ (-(j : ℝ)) else 0) =
      ∑' k : ℕ, ((k + (N₀ + 1) : ℕ) : ℝ) ^ (-(j : ℝ)) := by
    rw [← hsum_nat.sum_add_tsum_nat_add (N₀ + 1)]
    have h0 : (∑ n ∈ Finset.range (N₀ + 1), if L_cut < (n : ℝ) then (n : ℝ) ^ (-(j : ℝ)) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro n hn
      have hle : (n : ℝ) ≤ L_cut :=
        (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))).trans (Nat.floor_le hL_pos.le)
      simp [not_lt.mpr hle]
    rw [h0, zero_add]
    refine tsum_congr fun k => ?_
    have hgt : L_cut < ((k + (N₀ + 1) : ℕ) : ℝ) :=
      lt_of_lt_of_le hN0_gt (by exact_mod_cast Nat.le_add_left (N₀ + 1) k)
    simp only [hgt, ↓reduceIte]
  have hsum_k : Summable (fun k : ℕ => ((k + (N₀ + 1) : ℕ) : ℝ) ^ (-(j : ℝ))) := by
    have h1 := (summable_nat_add_iff (N₀ + 1)).mpr hsum_nat
    exact h1.congr fun k => by
      have hgt : L_cut < ((k + (N₀ + 1) : ℕ) : ℝ) :=
        lt_of_lt_of_le hN0_gt (by exact_mod_cast Nat.le_add_left (N₀ + 1) k)
      simp only [hgt, ↓reduceIte]
  rw [hsplit', hsum_k.tsum_eq_zero_add]
  have hfirst : (((0 + (N₀ + 1) : ℕ) : ℝ) ^ (-(j : ℝ))) ≤ L_cut ^ (1 - (j : ℝ)) := by
    simp only [Nat.zero_add]
    have h1 : ((N₀ + 1 : ℕ) : ℝ) ^ (-(j : ℝ)) ≤ L_cut ^ (-(j : ℝ)) := by
      rw [Real.rpow_neg hN01_pos.le, Real.rpow_neg hL_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hL_pos _) (Real.rpow_le_rpow hL_pos.le hN0_gt.le (by positivity))
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hL (by linarith))
  have hj2R : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
  have htele : ∀ k : ℕ, (((k + 1 + (N₀ + 1) : ℕ) : ℝ) ^ (-(j : ℝ))) ≤
      (1 / ((j : ℝ) - 1)) *
        ((((k + (N₀ + 1) : ℕ) : ℝ) ^ (1 - (j : ℝ))) - (((k + 1 + (N₀ + 1) : ℕ) : ℝ) ^ (1 - (j : ℝ)))) := by
    intro k
    have ha : (0 : ℝ) < ((k + (N₀ + 1) : ℕ) : ℝ) := by exact_mod_cast (show 0 < k + (N₀ + 1) by omega)
    have hb : ((k + (N₀ + 1) : ℕ) : ℝ) ≤ ((k + 1 + (N₀ + 1) : ℕ) : ℝ) := by
      exact_mod_cast (show k + (N₀ + 1) ≤ k + 1 + (N₀ + 1) by omega)
    have hint : (∫ t in ((k + (N₀ + 1) : ℕ) : ℝ)..((k + 1 + (N₀ + 1) : ℕ) : ℝ), t ^ (-(j : ℝ))) =
        (((k + 1 + (N₀ + 1) : ℕ) : ℝ) ^ (-(j : ℝ) + 1) - ((k + (N₀ + 1) : ℕ) : ℝ) ^ (-(j : ℝ) + 1)) / (-(j : ℝ) + 1) := by
      apply integral_rpow; right; refine ⟨by linarith, ?_⟩
      rw [Set.uIcc_of_le hb]; intro h0; linarith [h0.1]
    have hge : (((k + 1 + (N₀ + 1) : ℕ) : ℝ) ^ (-(j : ℝ))) ≤
        ∫ t in ((k + (N₀ + 1) : ℕ) : ℝ)..((k + 1 + (N₀ + 1) : ℕ) : ℝ), t ^ (-(j : ℝ)) := by
      have h1 : (((k + 1 + (N₀ + 1) : ℕ) : ℝ) ^ (-(j : ℝ))) =
          ∫ _t in ((k + (N₀ + 1) : ℕ) : ℝ)..((k + 1 + (N₀ + 1) : ℕ) : ℝ),
            (((k + 1 + (N₀ + 1) : ℕ) : ℝ) ^ (-(j : ℝ))) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        have : ((k + 1 + (N₀ + 1) : ℕ) : ℝ) - ((k + (N₀ + 1) : ℕ) : ℝ) = 1 := by push_cast; ring
        rw [this, one_mul]
      rw [h1]
      apply intervalIntegral.integral_mono_on hb intervalIntegrable_const
      · exact ContinuousOn.intervalIntegrable (ContinuousOn.rpow_const continuousOn_id fun t ht => by
          left; rw [Set.uIcc_of_le hb] at ht; linarith [ht.1])
      · intro t ht
        have htpos : 0 < t := lt_of_lt_of_le ha ht.1
        rw [Real.rpow_neg (by positivity), Real.rpow_neg htpos.le,
          inv_le_inv₀ (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos htpos _)]
        exact Real.rpow_le_rpow htpos.le ht.2 (by positivity)
    refine hge.trans ?_
    rw [hint, show -(j : ℝ) + 1 = 1 - (j : ℝ) by ring]
    have hne : (j : ℝ) - 1 ≠ 0 := by linarith
    have hrew : ((((k + 1 + (N₀ + 1) : ℕ) : ℝ) ^ (1 - (j : ℝ)) - ((k + (N₀ + 1) : ℕ) : ℝ) ^ (1 - (j : ℝ))) / (1 - (j : ℝ))) =
        (1 / ((j : ℝ) - 1)) * (((k + (N₀ + 1) : ℕ) : ℝ) ^ (1 - (j : ℝ)) - ((k + 1 + (N₀ + 1) : ℕ) : ℝ) ^ (1 - (j : ℝ))) := by
      field_simp [hne, show (1 : ℝ) - (j : ℝ) ≠ 0 by linarith]; ring
    rw [hrew]
  have hsum_shift : Summable (fun k : ℕ => (((k + 1 + (N₀ + 1) : ℕ) : ℝ) ^ (-(j : ℝ)))) :=
    (summable_nat_add_iff 1).mpr hsum_k
  have hrest : (∑' k : ℕ, (((k + 1 + (N₀ + 1) : ℕ) : ℝ) ^ (-(j : ℝ)))) ≤ L_cut ^ (1 - (j : ℝ)) := by
    refine hsum_shift.tsum_le_of_sum_range_le fun M => ?_
    calc (∑ k ∈ Finset.range M, (((k + 1 + (N₀ + 1) : ℕ) : ℝ) ^ (-(j : ℝ))))
        ≤ ∑ k ∈ Finset.range M, (1 / ((j : ℝ) - 1)) *
            ((((k + (N₀ + 1) : ℕ) : ℝ) ^ (1 - (j : ℝ))) - (((k + 1 + (N₀ + 1) : ℕ) : ℝ) ^ (1 - (j : ℝ)))) :=
          Finset.sum_le_sum fun k _ => htele k
      _ = (1 / ((j : ℝ) - 1)) *
            ((((N₀ + 1 : ℕ) : ℝ) ^ (1 - (j : ℝ))) - (((M + (N₀ + 1) : ℕ) : ℝ) ^ (1 - (j : ℝ)))) := by
          rw [← Finset.mul_sum]; congr 1
          simpa [Nat.zero_add] using Finset.sum_range_sub' (fun k : ℕ => (((k + (N₀ + 1) : ℕ) : ℝ) ^ (1 - (j : ℝ)))) M
      _ ≤ (1 / ((j : ℝ) - 1)) * (((N₀ + 1 : ℕ) : ℝ) ^ (1 - (j : ℝ))) :=
          mul_le_mul_of_nonneg_left (sub_le_self _ (Real.rpow_nonneg (Nat.cast_nonneg _) _))
            (div_nonneg zero_le_one (by linarith))
      _ ≤ 1 * (L_cut ^ (1 - (j : ℝ))) := by
          have hj_inv : 1 / ((j : ℝ) - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
          have hrpow : ((N₀ + 1 : ℕ) : ℝ) ^ (1 - (j : ℝ)) ≤ L_cut ^ (1 - (j : ℝ)) := by
            rw [show (1 : ℝ) - (j : ℝ) = -((j : ℝ) - 1) by ring,
              Real.rpow_neg hN01_pos.le, Real.rpow_neg hL_pos.le]
            exact inv_anti₀ (Real.rpow_pos_of_pos hL_pos _)
              (Real.rpow_le_rpow hL_pos.le hN0_gt.le (by linarith))
          exact mul_le_mul hj_inv hrpow (Real.rpow_nonneg hN01_pos.le _) zero_le_one
      _ = L_cut ^ (1 - (j : ℝ)) := one_mul _
  linarith

set_option maxHeartbeats 1800000 in
theorem high_freq_tail_any_j (j : ℕ) (hj2 : 2 ≤ j) :
    ∃ C_j : ℝ, 0 < C_j ∧
      ∀ {c B : ℕ} [NeZero c], 0 < B → ∀ {C D L_cut : ℝ},
        0 < C → 0 < D → 1 ≤ L_cut → (c : ℝ) ≤ 5 * C → ∀ (θ : ℝ) (b : ZMod c),
        ‖∑' ℓ : ℤ, if L_cut < (ℓ.natAbs : ℝ) then
            (Real.fourierChar ((ℓ : ℝ) * θ) •
              (𝓕 (DICutoff.schwartzPhi DICutoff.order)) (((D / (B : ℝ)) / (c : ℝ)) * (ℓ : ℝ))) *
              Kloosterman.sum c (ℓ : ZMod c) b
          else 0‖ ≤
          C_j * (c : ℝ) * ((5 * (B : ℝ) * C / D) ^ j) * L_cut ^ (1 - (j : ℝ)) := by
  obtain ⟨C0, hC0, hdec⟩ := schwartzPhi_fourier_any_decay j
  refine ⟨4 * C0, by positivity, ?_⟩
  intro c B _ hB C D L_cut hC hD hL hc_le θ b
  have hc : 0 < c := NeZero.pos c
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hBR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  set M_const : ℝ := C0 * (c : ℝ) * (5 * (B : ℝ) * C / D) ^ j
  have hM_nn : 0 ≤ M_const := by dsimp only [M_const]; positivity
  have hpt : ∀ ℓ : ℤ, ‖if L_cut < (ℓ.natAbs : ℝ) then
        (Real.fourierChar ((ℓ : ℝ) * θ) •
          (𝓕 (DICutoff.schwartzPhi DICutoff.order)) (((D / (B : ℝ)) / (c : ℝ)) * (ℓ : ℝ))) *
          Kloosterman.sum c (ℓ : ZMod c) b
      else 0‖ ≤
      if L_cut < (ℓ.natAbs : ℝ) then M_const * ((ℓ.natAbs : ℝ) ^ (-(j : ℝ))) else 0 := by
    intro ℓ; split_ifs with hgt
    · have hℓpos : (0 : ℝ) < (ℓ.natAbs : ℝ) := lt_trans (lt_of_lt_of_le zero_lt_one hL) hgt
      have hℓne : (ℓ : ℝ) ≠ 0 := by
        intro h0; have : ℓ = 0 := Int.cast_eq_zero.mp h0; simp [this] at hℓpos
      have harg_ne : ((D / (B : ℝ)) / (c : ℝ)) * (ℓ : ℝ) ≠ 0 :=
        mul_ne_zero (div_pos (div_pos hD hBR) hcR).ne' hℓne
      have habs : D / (5 * (B : ℝ) * C) * (ℓ.natAbs : ℝ) ≤ |((D / (B : ℝ)) / (c : ℝ)) * (ℓ : ℝ)| := by
        rw [abs_mul, abs_of_pos (div_pos (div_pos hD hBR) hcR)]
        have hℓabs : |(ℓ : ℝ)| = (ℓ.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
        rw [hℓabs]
        have hden : (D / (B : ℝ)) / (5 * C) ≤ (D / (B : ℝ)) / (c : ℝ) :=
          div_le_div_of_nonneg_left (div_pos hD hBR).le hcR hc_le
        calc D / (5 * (B : ℝ) * C) * (ℓ.natAbs : ℝ)
            = ((D / (B : ℝ)) / (5 * C)) * (ℓ.natAbs : ℝ) := by ring
          _ ≤ ((D / (B : ℝ)) / (c : ℝ)) * (ℓ.natAbs : ℝ) := mul_le_mul_of_nonneg_right hden hℓpos.le
      have hph : ‖Real.fourierChar ((ℓ : ℝ) * θ) •
            (𝓕 (DICutoff.schwartzPhi DICutoff.order)) (((D / (B : ℝ)) / (c : ℝ)) * (ℓ : ℝ))‖ =
          ‖(𝓕 (DICutoff.schwartzPhi DICutoff.order)) (((D / (B : ℝ)) / (c : ℝ)) * (ℓ : ℝ))‖ := by
        rw [fourierChar_smul_eq_phase, norm_mul, norm_slicePhase, one_mul]
      rw [norm_mul, hph]
      have hft := (hdec _ harg_ne).trans
        (div_le_div_of_nonneg_left hC0.le (pow_pos (mul_pos (div_pos hD (by positivity)) hℓpos) j)
          (pow_le_pow_left₀ (by positivity) habs j))
      have hkl := DIPoisson.kloosterman_norm_le_modulus (ℓ : ZMod c) b
      calc ‖(𝓕 (DICutoff.schwartzPhi DICutoff.order)) _‖ * ‖Kloosterman.sum c (ℓ : ZMod c) b‖
          ≤ (C0 / (D / (5 * (B : ℝ) * C) * (ℓ.natAbs : ℝ)) ^ j) * (c : ℝ) :=
            mul_le_mul hft hkl (norm_nonneg _) (by positivity)
        _ = M_const * ((ℓ.natAbs : ℝ) ^ (-(j : ℝ))) := by
            dsimp only [M_const]
            rw [mul_pow, div_pow, div_pow, Real.rpow_neg hℓpos.le, Real.rpow_natCast]
            field_simp [hD.ne', hBR.ne', hC.ne', hℓpos.ne']
    · simp
  have hsum_nat := summable_tail_nat_rpow' hj2 L_cut
  have hsM : Summable (fun n : ℕ => if L_cut < (n : ℝ) then M_const * ((n : ℝ) ^ (-(j : ℝ))) else 0) :=
    (hsum_nat.mul_left M_const).congr fun n => by split_ifs <;> ring
  have hsum_int : Summable (fun ℓ : ℤ => if L_cut < (ℓ.natAbs : ℝ) then M_const * ((ℓ.natAbs : ℝ) ^ (-(j : ℝ))) else 0) := by
    refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩
    · exact hsM.congr fun n => by simp only [Int.natAbs_natCast]
    · exact hsM.congr fun n => by simp only [Int.natAbs_neg, Int.natAbs_natCast]
  have hsum_lhs : Summable (fun ℓ : ℤ => ‖if L_cut < (ℓ.natAbs : ℝ) then
      (Real.fourierChar ((ℓ : ℝ) * θ) •
        (𝓕 (DICutoff.schwartzPhi DICutoff.order)) (((D / (B : ℝ)) / (c : ℝ)) * (ℓ : ℝ))) *
        Kloosterman.sum c (ℓ : ZMod c) b
    else 0‖) := hsum_int.of_nonneg_of_le (fun _ => norm_nonneg _) hpt
  have htsum_int_le : (∑' ℓ : ℤ, if L_cut < (ℓ.natAbs : ℝ) then M_const * ((ℓ.natAbs : ℝ) ^ (-(j : ℝ))) else 0) ≤
      4 * M_const * L_cut ^ (1 - (j : ℝ)) := by
    have h1 : (∑' ℓ : ℤ, if L_cut < (ℓ.natAbs : ℝ) then M_const * ((ℓ.natAbs : ℝ) ^ (-(j : ℝ))) else 0) =
        (∑' n : ℕ, if L_cut < (n : ℝ) then M_const * ((n : ℝ) ^ (-(j : ℝ))) else 0) +
        (∑' n : ℕ, if L_cut < ((n + 1 : ℕ) : ℝ) then M_const * (((n + 1 : ℕ) : ℝ) ^ (-(j : ℝ))) else 0) := by
      have hna : ∀ n : ℕ, (-((n : ℤ) + 1)).natAbs = n + 1 := fun n => by omega
      have hsplit := tsum_of_nat_of_neg_add_one
        (f := fun ℓ : ℤ => if L_cut < (ℓ.natAbs : ℝ) then M_const * ((ℓ.natAbs : ℝ) ^ (-(j : ℝ))) else 0)
        (hsM.congr fun n => by simp only [Int.natAbs_natCast])
        (((summable_nat_add_iff 1).mpr hsM).congr fun n => by simp only [hna])
      rw [hsplit]
      refine congrArg₂ (· + ·) (tsum_congr fun n => by simp only [Int.natAbs_natCast])
        (tsum_congr fun n => by simp only [hna])
    have h2 : (∑' n : ℕ, if L_cut < ((n + 1 : ℕ) : ℝ) then M_const * (((n + 1 : ℕ) : ℝ) ^ (-(j : ℝ))) else 0) =
        ∑' n : ℕ, if L_cut < (n : ℝ) then M_const * ((n : ℝ) ^ (-(j : ℝ))) else 0 := by
      rw [hsM.tsum_eq_zero_add]
      have h0 : ¬ (L_cut < ((0 : ℕ) : ℝ)) := by simp; linarith
      simp only [h0, ↓reduceIte, zero_add]
    have h3 : (∑' n : ℕ, if L_cut < (n : ℝ) then M_const * ((n : ℝ) ^ (-(j : ℝ))) else 0) =
        M_const * ∑' n : ℕ, if L_cut < (n : ℝ) then (n : ℝ) ^ (-(j : ℝ)) else 0 := by
      rw [← tsum_mul_left]; refine tsum_congr fun n => by split_ifs <;> ring
    rw [h1, h2, h3]
    linarith [mul_le_mul_of_nonneg_left (tail_nat_rpow_le' hj2 hL) hM_nn]
  calc ‖∑' ℓ : ℤ, _‖
      ≤ ∑' ℓ : ℤ, ‖_‖ := norm_tsum_le_tsum_norm hsum_lhs
    _ ≤ ∑' ℓ : ℤ, if L_cut < (ℓ.natAbs : ℝ) then M_const * ((ℓ.natAbs : ℝ) ^ (-(j : ℝ))) else 0 :=
        hsum_lhs.tsum_le_tsum hpt hsum_int
    _ ≤ 4 * M_const * L_cut ^ (1 - (j : ℝ)) := htsum_int_le
    _ = (4 * C0) * (c : ℝ) * ((5 * (B : ℝ) * C / D) ^ j) * L_cut ^ (1 - (j : ℝ)) := by
        dsimp only [M_const]; ring

theorem centerDual_bound {x : CRTLabel} (hB : 0 < x.B) {C D : ℝ} (hC : 0 < C) (hD : 0 < D)
    {m : ℤ} (hm : m ≠ 0) :
    ‖centerDual x C D m‖ ≤ 400 * (D / (x.B : ℝ)) * (m.natAbs.divisors.card : ℝ) := by
  let S : Finset ℕ := (cRange x C).filter fun c : ℕ => C / 2 ≤ (c : ℝ)
  have hS : ∀ c ∈ S, 0 < c ∧ C / 2 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 5 * C ∧ x.r₂.Coprime c := by
    intro c hc
    obtain ⟨hin, hlo⟩ := Finset.mem_filter.mp hc
    obtain ⟨hi, _, hcop⟩ := Finset.mem_filter.mp hin
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hi
    exact ⟨hl, hlo, (Nat.cast_le.mpr hu).trans (Nat.floor_le (by positivity)), hcop.symm⟩
  apply le_trans _ (zero_freq_c_sum_bound S hB hC hD hS hm)
  apply le_of_eq
  congr 1
  unfold centerDual cAction
  rw [← Finset.sum_subset (f := fun c => cFactor x C D c * dualPiece x D c 0 m) (show S ⊆ cRange x C from Finset.filter_subset _ _) (by
    intro c hc hnot
    have hlo : (c : ℝ) < C / 2 := lt_of_not_ge fun h => hnot (Finset.mem_filter.mpr ⟨hc, h⟩)
    have hdiv : (c : ℝ) / C ≤ 1 / 2 := (div_le_iff₀ hC).mpr (by linarith)
    simp only [cFactor, cWeight_eq_zero_left hdiv, Complex.ofReal_zero, zero_mul])]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [dualPiece_eq]
  simp [cFactor, mul_assoc]

def tailBudget (x : CRTLabel) (C D : ℝ) (K j : ℕ) (R : ℝ) : ℝ :=
  40 * C * R * (D / (x.B : ℝ)) * (5 * (x.B : ℝ) * C / D) ^ j *
    ((2 ^ (K + 1) : ℕ) : ℝ) ^ (1 - (j : ℝ))

set_option maxHeartbeats 1600000 in
theorem tailDual_bound {j : ℕ} (hj : 2 ≤ j) :
    ∃ R : ℝ, 0 < R ∧ ∀ {x : CRTLabel}, 0 < x.B → ∀ {C D : ℝ}, 0 < C → 0 < D →
      ∀ (K : ℕ) (m : ℤ), ‖tailDual x C D K m‖ ≤ tailBudget x C D K j R := by
  obtain ⟨R, hR, ht⟩ := high_freq_tail_any_j j hj
  refine ⟨R, hR, ?_⟩
  intro x hB C D hC hD K m
  let N : ℝ := ((2 ^ (K + 1) : ℕ) : ℝ)
  have hN : 1 ≤ N := Nat.one_le_cast.mpr (Nat.one_le_pow (K + 1) 2 (by norm_num))
  let A := 8 * R * (D / (x.B : ℝ)) * (5 * (x.B : ℝ) * C / D) ^ j * N ^ (1 - (j : ℝ))
  have hA : 0 ≤ A := by dsimp only [A, N]; positivity
  have hcard : ((cRange x C).card : ℝ) ≤ 5 * C := by
    have hc : (cRange x C).card ≤ (Finset.Icc 1 ⌊5 * C⌋₊).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    rw [Nat.card_Icc] at hc
    have hh : (cRange x C).card ≤ ⌊5 * C⌋₊ := by omega
    exact (Nat.cast_le.mpr hh).trans (Nat.floor_le (by positivity))
  unfold tailDual cAction
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _c ∈ cRange x C, A := by
      refine Finset.sum_le_sum fun c hc => ?_
      obtain ⟨hp, hu⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hc).1
      have hp' : 0 < c := hp
      let _ : NeZero c := ⟨hp'.ne'⟩
      have hcR : (0 : ℝ) < c := Nat.cast_pos.mpr hp'
      have hB' : (0 : ℝ) < x.B := Nat.cast_pos.mpr hB
      have hle : (c : ℝ) ≤ 5 * C := (Nat.cast_le.mpr hu).trans (Nat.floor_le (by positivity))
      have bound := ht hB hC hD hN hle ((x.μ : ℝ) / x.B)
        ((m : ZMod c) * (x.r₂ : ZMod c)⁻¹)
      have hfactor : ‖cFactor x C D c‖ ≤ 8 * (D / ((x.B : ℝ) * c)) := by
        rw [cFactor, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (cWeight_nonneg _), Real.norm_of_nonneg (by positivity : 0 ≤ D / ((x.B : ℝ) * c))]
        exact mul_le_mul_of_nonneg_right (cWeight_le_eight _) (by positivity)
      rw [norm_mul]
      simp only [dualPiece, hp', ↓reduceDIte, TripleCRT.smoothDual]
      refine (mul_le_mul hfactor bound (norm_nonneg _) (by positivity)).trans_eq ?_
      dsimp only [A]
      field_simp <;> ring
    _ = ((cRange x C).card : ℝ) * A := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (5 * C) * A := mul_le_mul_of_nonneg_right hcard hA
    _ = _ := by dsimp only [A, tailBudget, N]; ring

def rowDivisors (a : ℤ) (H : ℕ) (L : ℝ) : ℝ :=
  ((Finset.Icc 0 ⌊16 * (a.natAbs : ℝ) * H * L⌋₊).sup
    (fun m : ℕ => m.divisors.card) : ℕ)

theorem rowDivisors_bound {x : CRTLabel} (a : ℤ) {H : ℕ} {L : ℝ}
    (hu : (x.u : ℝ) ≤ 4 * L) (hv : (x.v : ℝ) ≤ 4 * L)
    {h k : ℤ} (hh : h ∈ positiveFreq H) (hk : k ∈ positiveFreq H) :
    ((TripleCRT.freq a h k x.e₁ x.e₂ x.n₁ x.n₂).natAbs.divisors.card : ℝ) ≤ rowDivisors a H L := by
  let m := TripleCRT.freq a h k x.e₁ x.e₂ x.n₁ x.n₂
  obtain ⟨hh₁, hh₂⟩ := Finset.mem_Icc.mp hh
  obtain ⟨hk₁, hk₂⟩ := Finset.mem_Icc.mp hk
  have hhr : (h : ℝ) ≤ 2 * H := by exact_mod_cast hh₂
  have hkr : (k : ℝ) ≤ 2 * H := by exact_mod_cast hk₂
  have h₀ : 0 ≤ (h : ℝ) := by exact_mod_cast (by omega : 0 ≤ h)
  have k₀ : 0 ≤ (k : ℝ) := by exact_mod_cast (by omega : 0 ≤ k)
  have hmul := mul_le_mul hhr hu (Nat.cast_nonneg x.u) (by positivity)
  have kmul := mul_le_mul hkr hv (Nat.cast_nonneg x.v) (by positivity)
  have hle : (m.natAbs : ℝ) ≤ 16 * (a.natAbs : ℝ) * H * L := by
    have he : (m : ℝ) = (a : ℝ) * (h * (x.u : ℝ) - k * (x.v : ℝ)) := by
      unfold m TripleCRT.freq
      push_cast; rfl
    have hma : |(m : ℝ)| = (m.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
    rw [← hma, he, abs_mul]
    have hab : |(h : ℝ) * (x.u : ℝ) - k * (x.v : ℝ)| ≤ 16 * (H : ℝ) * L := by
      have h₁ : 0 ≤ (h : ℝ) * x.u := by positivity
      have h₂ : 0 ≤ (k : ℝ) * x.v := by positivity
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have ha : |(a : ℝ)| = (a.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
    rw [ha]
    exact (mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg _)).trans_eq (by ring)
  exact Nat.cast_le.mpr (Finset.le_sup (f := fun m : ℕ => m.divisors.card)
    (Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.le_floor hle⟩))

theorem edgeDual_bound {j : ℕ} (hj : 2 ≤ j) :
    ∃ R : ℝ, 0 < R ∧ ∀ {x : CRTLabel}, 0 < x.B → ∀ {C D : ℝ}, 0 < C → 0 < D →
      ∀ {L : ℝ}, (x.u : ℝ) ≤ 4 * L → (x.v : ℝ) ≤ 4 * L →
      ∀ (a : ℤ) (H K : ℕ) (ω : ℝ),
        ‖edgeDual x a H ω C D K‖ ≤
          (2 * (H : ℝ)) ^ 2 * positiveBudget ^ 2 *
            (400 * (D / (x.B : ℝ)) * rowDivisors a H L + tailBudget x C D K j R) := by
  obtain ⟨R, hR, ht⟩ := tailDual_bound hj
  refine ⟨R, hR, ?_⟩
  intro x hB C D hC hD L hu hv a H K ω
  rw [edgeDual, mul_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine rowAction_bound x a H ω _ (by unfold rowDivisors; positivity) ?_
    intro h hh k hk m hm
    exact (centerDual_bound hB hC hD hm).trans
      (mul_le_mul_of_nonneg_left (rowDivisors_bound a hu hv hh hk) (by positivity))
  · exact rowAction_bound x a H ω _ (by unfold tailBudget; positivity)
      (fun _ _ _ _ _ => ht hB hC hD K _)

end
end MaynardReduction.TripleSpectrum

/-
Section 18. The resonant frequency of an arbitrary finite family of
private CRT labels. Project to k,h,e₁,n₂. Two divisors of h e₁ n₂
recover e₂ and n₁ and the remaining h is forced. No coprimality,
squarefree conditions, or inequality between the n entries are needed
for the count. The physical average uses just one live congruence,
before any Kloosterman estimate.

The projection follows the diagonal argument of TripleRoughBFIReduction,
Goldbach 10ed3398bc0117481174ea2782e043bb1e15d31a (Meredith2328).
-/

namespace MaynardReduction.TripleSpectrum

open Finset Erdos287
open MaynardReduction.TripleSpectrum.Raised
open MaynardReduction.TripleSpectrum.Raised.Additive
open scoped BigOperators Classical ComplexConjugate

noncomputable section

theorem congruence_count (N M b : ℕ) :
    (((Finset.Icc 1 N).filter (fun c => b ≡ c [MOD M])).card : ℝ) ≤
      1 + (N : ℝ) / M := by
  let S := (Finset.Icc 1 N).filter fun c => b ≡ c [MOD M]
  have hs : S.card ≤ (Finset.range (N / M + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun c => c / M) ?_ ?_
    · intro c hc
      have hu := (Finset.mem_Icc.mp (Finset.mem_filter.mp (show c ∈ S from hc)).1).2
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hu))
    · intro c hc d hd hcd
      have hc' := (Finset.mem_filter.mp (show c ∈ S from hc)).2
      have hd' := (Finset.mem_filter.mp (show d ∈ S from hd)).2
      exact Nat.ext_div_modEq hcd (hc'.symm.trans hd')
  rw [Finset.card_range] at hs
  have hdiv : ((N / M : ℕ) : ℝ) ≤ (N : ℝ) / M := Nat.cast_div_le
  refine (Nat.cast_le.mpr hs).trans ?_
  push_cast
  linarith

theorem norm_live_row {c : ℕ} [NeZero c] (k d : ℕ) (a : ℤ) (i : TripleCRT.Entry) :
    ‖TripleCRT.row c k d a i‖ ≤ 1 := by
  unfold TripleCRT.row TripleCRT.recip
  split_ifs
  · simpa only [Kloosterman.stdAddChar_norm] using (le_refl (1 : ℝ))
  · simp

theorem live_pair_count {c : ℕ} [NeZero c] (x : CRTLabel) (a h j : ℤ) (D : ℝ) (d : ℕ) :
    ‖TripleCRT.row c x.k d a ⟨x.e₁, x.n₁, h⟩ *
      star (TripleCRT.row c x.k d a ⟨x.e₂, x.n₂, j⟩) *
      DICutoff.schwartzPhi DICutoff.order ((d : ℝ) / D)‖ ≤
    if d * x.n₁ ≡ c [MOD x.k * x.e₁] then (1 : ℝ) else 0 := by
  split_ifs with hl
  · rw [norm_mul, norm_mul, norm_star, DICutoff.schwartzPhi_apply, Complex.norm_real,
      Real.norm_of_nonneg (DICutoff.phi_bounds _ _).1]
    apply (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (DICutoff.phi_bounds _ _).2).trans
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_live_row _ _ _ _)).trans
      (norm_live_row _ _ _ _)
  · have hn : ¬TripleCRT.Live c x.k d x.e₁ x.n₁ := fun hp => hl hp.2.2.2
    simp [TripleCRT.row, hn]

set_option maxHeartbeats 900000 in
theorem actualPair_bound {x : CRTLabel} (hk : 0 < x.k) (h₁ : 0 < x.e₁) (h₂ : 0 < x.e₂)
    {C D T : ℝ} (hC : 0 < C) (hD : 0 < D) (hT : 0 < T) (hl : T ≤ ((x.k * x.e₁ : ℕ) : ℝ))
    (a h j : ℤ) :
    ‖actualPair x a C D h j‖ ≤ 40 * D * (1 + 5 * C / T) := by
  let I := Finset.Icc 1 ⌊5 * C⌋₊
  let J := Finset.Icc 1 ⌊5 * D⌋₊
  let F : ℕ → ℕ → ℝ := fun c d => if d * x.n₁ ≡ c [MOD x.k * x.e₁] then 1 else 0
  have hcol : ∀ d ∈ J, (∑ c ∈ I, F c d) ≤ 1 + 5 * C / T := by
    intro d _
    dsimp only [F, I]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    refine (congruence_count _ _ _).trans (add_le_add le_rfl ?_)
    exact div_le_div₀ (by positivity) (Nat.floor_le (by positivity)) hT hl
  have hcard : (J.card : ℝ) ≤ 5 * D := by
    have hc : J.card ≤ ⌊5 * D⌋₊ := by simp [J]
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity))
  unfold actualPair
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ c ∈ I, 8 * ∑ d ∈ J, F c d := by
      refine Finset.sum_le_sum fun c hc => ?_
      have hc' : 0 < c := (Finset.mem_Icc.mp hc).1
      let _ : NeZero c := ⟨hc'.ne'⟩
      rw [dite_eq_left hc', norm_mul, Complex.norm_real, Real.norm_of_nonneg (cWeight_nonneg _)]
      refine mul_le_mul (cWeight_le_eight _) ?_ (norm_nonneg _) (by norm_num)
      rw [← TripleCRT.paired_poisson hk hD a
        (i := ⟨x.e₁, x.n₁, h⟩) (j := ⟨x.e₂, x.n₂, j⟩) h₁ h₂]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => live_pair_count x a h j D d)
    _ = 8 * ∑ d ∈ J, ∑ c ∈ I, F c d := by rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ 8 * ∑ _d ∈ J, (1 + 5 * C / T) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcol) (by norm_num)
    _ = 8 * (J.card : ℝ) * (1 + 5 * C / T) := by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ 8 * (5 * D) * (1 + 5 * C / T) := by gcongr
    _ = _ := by ring

def CRTLabel.Resonant (x : CRTLabel) (a h j : ℤ) : Prop :=
  TripleCRT.freq a h j x.e₁ x.e₂ x.n₁ x.n₂ = 0

theorem CRTLabel.Resonant.product {x : CRTLabel} {a h j : ℤ}
    (hr : x.Resonant a h j) (ha : a ≠ 0) (hh : 0 ≤ h) (hj : 0 ≤ j) :
    h.toNat * x.e₁ * x.n₂ = j.toNat * x.e₂ * x.n₁ := by
  have hm : a * (h * (x.u : ℤ) - j * (x.v : ℤ)) = 0 := hr
  have h0 := sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left ha)
  have h1 : h.toNat * x.u = j.toNat * x.v := by
    apply (Nat.cast_injective (R := ℤ))
    rw [Nat.cast_mul, Nat.cast_mul, Int.toNat_of_nonneg hh, Int.toNat_of_nonneg hj, h0]
  have hu : x.u * (x.e₀ * x.n₀) = x.e₁ * x.n₂ := by
    change x.e₁ / x.e₀ * (x.n₂ / x.n₀) * (x.e₀ * x.n₀) = _
    rw [mul_mul_mul_comm, e₀, n₀, Nat.div_mul_cancel (Nat.gcd_dvd_left x.e₁ x.e₂),
      Nat.div_mul_cancel (Nat.gcd_dvd_right x.n₁ x.n₂)]
  have hv : x.v * (x.e₀ * x.n₀) = x.e₂ * x.n₁ := by
    change x.e₂ / x.e₀ * (x.n₁ / x.n₀) * (x.e₀ * x.n₀) = _
    rw [mul_mul_mul_comm, e₀, n₀, Nat.div_mul_cancel (Nat.gcd_dvd_right x.e₁ x.e₂),
      Nat.div_mul_cancel (Nat.gcd_dvd_left x.n₁ x.n₂)]
  rw [mul_assoc, mul_assoc j.toNat, ← hu, ← hv, ← mul_assoc, ← mul_assoc j.toNat, h1]

structure DiagBox (R E N : Finset ℕ) (x : CRTLabel) : Prop where
  k_mem : x.k ∈ R
  e_mem : x.e₁ ∈ E
  n_mem : x.n₂ ∈ N
  k_pos : 0 < x.k
  e₁_pos : 0 < x.e₁
  e₂_pos : 0 < x.e₂
  n₁_pos : 0 < x.n₁
  n₂_pos : 0 < x.n₂
  base : x.S = 1

abbrev DiagProjection := ℕ × ℤ × ℕ × ℕ
abbrev DiagIndex (ι : Type*) := ι × ℤ × ℤ

def diagKey {ι : Type*} (f : ι → CRTLabel) (p : DiagIndex ι) : DiagProjection :=
  ((f p.1).k, p.2.1, (f p.1).e₁, (f p.1).n₂)

def diagTicket {ι : Type*} (f : ι → CRTLabel) (p : DiagIndex ι) : ℕ × ℕ :=
  ((f p.1).e₂, (f p.1).n₁)

def diagNumber (q : DiagProjection) : ℕ := q.2.1.toNat * q.2.2.1 * q.2.2.2

def diagField (R E N : Finset ℕ) (H : ℕ) : Finset DiagProjection :=
  R ×ˢ (positiveFreq H ×ˢ (E ×ˢ N))

def diagTau (R E N : Finset ℕ) (H : ℕ) : ℕ :=
  (diagField R E N H).sup fun q => (diagNumber q).divisors.card

def resonance {ι : Type*} (Idx : Finset ι) (f : ι → CRTLabel) (a : ℤ) (H : ℕ) :
    Finset (DiagIndex ι) :=
  (Idx ×ˢ (positiveFreq H ×ˢ positiveFreq H)).filter
    fun p => (f p.1).Resonant a p.2.1 p.2.2

theorem resonance_mem {ι : Type*} {Idx : Finset ι} {f : ι → CRTLabel} {a : ℤ} {H : ℕ}
    {p : DiagIndex ι} (hp : p ∈ resonance Idx f a H) :
    p.1 ∈ Idx ∧ p.2.1 ∈ positiveFreq H ∧ p.2.2 ∈ positiveFreq H ∧
      (f p.1).Resonant a p.2.1 p.2.2 := by
  obtain ⟨hm, hr⟩ := Finset.mem_filter.mp hp
  obtain ⟨hi, hhj⟩ := Finset.mem_product.mp hm
  obtain ⟨hh, hj⟩ := Finset.mem_product.mp hhj
  exact ⟨hi, hh, hj, hr⟩

theorem resonance_ticket {ι : Type*} {Idx : Finset ι} {f : ι → CRTLabel} {a : ℤ} {H : ℕ}
    {R E N : Finset ℕ} (hb : ∀ i ∈ Idx, DiagBox R E N (f i)) (ha : a ≠ 0)
    {p : DiagIndex ι} (hp : p ∈ resonance Idx f a H) :
    diagKey f p ∈ diagField R E N H ∧
    diagNumber (diagKey f p) = p.2.2.toNat * (f p.1).e₂ * (f p.1).n₁ ∧
    diagTicket f p ∈ (diagNumber (diagKey f p)).divisors ×ˢ (diagNumber (diagKey f p)).divisors := by
  obtain ⟨hi, hh, hj, hr⟩ := resonance_mem hp
  have b := hb _ hi
  have hh' : 1 ≤ p.2.1 := (Finset.mem_Icc.mp hh).1
  have hj' : 1 ≤ p.2.2 := (Finset.mem_Icc.mp hj).1
  have he := hr.product ha (by omega) (by omega)
  refine ⟨Finset.mem_product.mpr ⟨b.k_mem, Finset.mem_product.mpr ⟨hh,
    Finset.mem_product.mpr ⟨b.e_mem, b.n_mem⟩⟩⟩, he, ?_⟩
  have hn : 0 < diagNumber (diagKey f p) :=
    Nat.mul_pos (Nat.mul_pos (show 0 < p.2.1.toNat by omega) b.e₁_pos) b.n₂_pos
  have hnum : diagNumber (diagKey f p) = p.2.2.toNat * (f p.1).e₂ * (f p.1).n₁ := he
  exact Finset.mem_product.mpr
    ⟨Nat.mem_divisors.mpr ⟨by rw [hnum]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _, hn.ne'⟩,
     Nat.mem_divisors.mpr ⟨by rw [hnum]; exact dvd_mul_left _ _, hn.ne'⟩⟩

theorem resonance_reconstruct {ι : Type*} {Idx : Finset ι} {f : ι → CRTLabel} {a : ℤ} {H : ℕ}
    {R E N : Finset ℕ} (hb : ∀ i ∈ Idx, DiagBox R E N (f i)) (ha : a ≠ 0)
    (hinj : Set.InjOn f (Idx : Set ι)) {p q : DiagIndex ι}
    (hp : p ∈ resonance Idx f a H) (hq : q ∈ resonance Idx f a H)
    (hkey : diagKey f p = diagKey f q) (ht : diagTicket f p = diagTicket f q) : p = q := by
  obtain ⟨hi, _, hj, _⟩ := resonance_mem hp
  obtain ⟨hi', _, hj', _⟩ := resonance_mem hq
  have b := hb _ hi
  have b' := hb _ hi'
  have he : (f p.1).e₂ = (f q.1).e₂ := congrArg Prod.fst ht
  have hn : (f p.1).n₁ = (f q.1).n₁ := congrArg Prod.snd ht
  have hk : (f p.1).k = (f q.1).k := congrArg Prod.fst hkey
  have hh : p.2.1 = q.2.1 := congrArg (fun r : DiagProjection => r.2.1) hkey
  have he' : (f p.1).e₁ = (f q.1).e₁ := congrArg (fun r : DiagProjection => r.2.2.1) hkey
  have hn' : (f p.1).n₂ = (f q.1).n₂ := congrArg (fun r : DiagProjection => r.2.2.2) hkey
  have hlabel : f p.1 = f q.1 := by
    calc
      _ = CRTLabel.mk (f p.1).k (f p.1).e₁ (f p.1).e₂ (f p.1).n₁ (f p.1).n₂ (f p.1).S := rfl
      _ = f q.1 := by rw [hk, he', he, hn, hn', b.base.trans b'.base.symm]
  have hidx : p.1 = q.1 := hinj hi hi' hlabel
  have ht₁ := (resonance_ticket hb ha hp).2.1
  have ht₂ := (resonance_ticket hb ha hq).2.1
  rw [hkey, ht₂, ← he, ← hn] at ht₁
  have hj₀ := mul_right_cancel₀ b.e₂_pos.ne' (mul_right_cancel₀ b.n₁_pos.ne' ht₁)
  have hj₁ := (Finset.mem_Icc.mp hj).1
  have hj₂ := (Finset.mem_Icc.mp hj').1
  have hlast : p.2.2 = q.2.2 := by omega
  exact Prod.ext hidx (Prod.ext hh hlast)

set_option maxHeartbeats 1000000 in
theorem resonance_count {ι : Type*} {Idx : Finset ι} {f : ι → CRTLabel} {a : ℤ} (H : ℕ)
    {R E N : Finset ℕ} (hb : ∀ i ∈ Idx, DiagBox R E N (f i)) (ha : a ≠ 0)
    (hinj : Set.InjOn f (Idx : Set ι)) :
    (resonance Idx f a H).card ≤ R.card * (2 * H) * E.card * N.card * diagTau R E N H ^ 2 := by
  let S := resonance Idx f a H
  let A := diagField R E N H
  have hm : Set.MapsTo (diagKey f) (S : Set (DiagIndex ι)) (A : Set DiagProjection) :=
    fun p hp => (resonance_ticket hb ha hp).1
  have hcount (q : DiagProjection) (hq : q ∈ A) :
      (S.filter fun p => diagKey f p = q).card ≤ diagTau R E N H ^ 2 := by
    let D := (diagNumber q).divisors
    have hτ : D.card ≤ diagTau R E N H :=
      Finset.le_sup (f := fun y => (diagNumber y).divisors.card) hq
    have hc : (D ×ˢ D).card ≤ diagTau R E N H ^ 2 := by
      rw [Finset.card_product, pow_two]
      exact Nat.mul_le_mul hτ hτ
    refine le_trans (Finset.card_le_card_of_injOn (diagTicket f) ?_ ?_) hc
    · intro p hp
      obtain ⟨hp₀, hp₁⟩ := Finset.mem_filter.mp (show p ∈ S.filter fun r => diagKey f r = q from hp)
      have h := (resonance_ticket hb ha hp₀).2.2
      rw [hp₁] at h
      exact h
    · intro p hp p' hp' he
      obtain ⟨hp₀, hp₁⟩ := Finset.mem_filter.mp (show p ∈ S.filter fun r => diagKey f r = q from hp)
      obtain ⟨hp₀', hp₁'⟩ := Finset.mem_filter.mp (show p' ∈ S.filter fun r => diagKey f r = q from hp')
      exact resonance_reconstruct hb ha hinj hp₀ hp₀' (hp₁.trans hp₁'.symm) he
  have hH : (positiveFreq H).card = 2 * H := by unfold positiveFreq; rw [Int.card_Icc]; omega
  calc
    _ = ∑ q ∈ A, (S.filter fun p => diagKey f p = q).card := Finset.card_eq_sum_card_fiberwise hm
    _ ≤ ∑ _q ∈ A, diagTau R E N H ^ 2 := Finset.sum_le_sum hcount
    _ = _ := by
      simp only [A, diagField, Finset.sum_const, smul_eq_mul, Finset.card_product, hH]
      ring

def weightedDiag (x : CRTLabel) (a : ℤ) (H : ℕ) (W : ℤ → ℂ) (C D : ℝ) : ℂ :=
  ∑ h ∈ positiveFreq H, ∑ j ∈ positiveFreq H,
    if x.Resonant a h j then W h * star (W j) * actualPair x a C D h j else 0

def physicalDiag (x : CRTLabel) (a : ℤ) (H : ℕ) (ω C D : ℝ) : ℂ :=
  weightedDiag x a H (positiveFreqWeight H ω) C D

theorem physical_row_split (x : CRTLabel) (a : ℤ) (H : ℕ) (ω C D : ℝ) :
    (∑ h ∈ positiveFreq H, ∑ j ∈ positiveFreq H, positiveFreqWeight H ω h *
        star (positiveFreqWeight H ω j) * actualPair x a C D h j) =
    physicalDiag x a H ω C D + physicalOff x a H ω C D := by
  unfold physicalDiag weightedDiag physicalOff
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold CRTLabel.Resonant
  split_ifs <;> simp only [add_zero, zero_add, Complex.star_def]

theorem diagonal_identity {ι : Type*} (Idx : Finset ι) (f : ι → CRTLabel) (w : ι → ℂ)
    (a : ℤ) (H : ℕ) (W : ℤ → ℂ) (C D : ℝ) :
    (∑ i ∈ Idx, w i * weightedDiag (f i) a H W C D) =
      ∑ p ∈ resonance Idx f a H, w p.1 * (W p.2.1 * star (W p.2.2) *
        actualPair (f p.1) a C D p.2.1 p.2.2) := by
  unfold weightedDiag resonance
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_product]
  simp only [Finset.mul_sum, mul_ite, mul_zero]

set_option maxHeartbeats 1100000 in
theorem diagonal_mass {ι : Type*} (Idx : Finset ι) (f : ι → CRTLabel) (w : ι → ℂ)
    {a : ℤ} (ha : a ≠ 0) (H : ℕ) (W : ℤ → ℂ)
    {R E N : Finset ℕ} (hb : ∀ i ∈ Idx, DiagBox R E N (f i))
    (hinj : Set.InjOn f (Idx : Set ι)) {C D T M U : ℝ}
    (hC : 0 < C) (hD : 0 < D) (hT : 0 < T)
    (hl : ∀ i ∈ Idx, T ≤ (((f i).k * (f i).e₁ : ℕ) : ℝ))
    (hM : 0 ≤ M) (hw : ∀ i ∈ Idx, ‖w i‖ ≤ M) (hU : 0 ≤ U)
    (hW : ∀ h ∈ positiveFreq H, ‖W h‖ ≤ U) :
    ‖∑ i ∈ Idx, w i * weightedDiag (f i) a H W C D‖ ≤
      ((R.card : ℝ) * (2 * H) * E.card * N.card * (diagTau R E N H : ℝ) ^ 2) *
        (M * (U ^ 2 * (40 * D * (1 + 5 * C / T)))) := by
  let V := M * (U ^ 2 * (40 * D * (1 + 5 * C / T)))
  rw [diagonal_identity]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _p ∈ resonance Idx f a H, V := by
      refine Finset.sum_le_sum fun p hp => ?_
      obtain ⟨hi, hh, hj, _⟩ := resonance_mem hp
      have b := hb _ hi
      dsimp only [V]
      rw [norm_mul, norm_mul, norm_mul, norm_star, pow_two]
      refine mul_le_mul (hw _ hi) ?_ (by positivity) hM
      exact mul_le_mul (mul_le_mul (hW _ hh) (hW _ hj) (norm_nonneg _) hU)
        (actualPair_bound b.k_pos b.e₁_pos b.e₂_pos hC hD hT (hl _ hi) a p.2.1 p.2.2)
        (norm_nonneg _) (by positivity)
    _ = ((resonance Idx f a H).card : ℝ) * V := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ?_ (by unfold V; positivity)
      exact_mod_cast resonance_count H hb ha hinj

theorem physicalDiag_bound {ι : Type*} (Idx : Finset ι) (f : ι → CRTLabel) (w : ι → ℂ)
    {a : ℤ} (ha : a ≠ 0) (H : ℕ) (ω : ℝ)
    {R E N : Finset ℕ} (hb : ∀ i ∈ Idx, DiagBox R E N (f i))
    (hinj : Set.InjOn f (Idx : Set ι)) {C D T M : ℝ}
    (hC : 0 < C) (hD : 0 < D) (hT : 0 < T)
    (hl : ∀ i ∈ Idx, T ≤ (((f i).k * (f i).e₁ : ℕ) : ℝ))
    (hM : 0 ≤ M) (hw : ∀ i ∈ Idx, ‖w i‖ ≤ M) :
    ‖∑ i ∈ Idx, w i * physicalDiag (f i) a H ω C D‖ ≤
      ((R.card : ℝ) * (2 * H) * E.card * N.card * (diagTau R E N H : ℝ) ^ 2) *
        (M * (positiveBudget ^ 2 * (40 * D * (1 + 5 * C / T)))) := by
  refine diagonal_mass Idx f w ha H (positiveFreqWeight H ω) hb hinj
    hC hD hT hl hM hw positiveBudget_nonneg ?_
  intro h hh
  rw [positiveFreqWeight_eq ω hh, norm_mul, Additive.norm_phase, mul_one]
  exact positiveBand_size _

end
end MaynardReduction.TripleSpectrum

/-
Section 18. Keep each fixed label signed until the spectral bound is applied.
The natural branch needs only primitive directions, including equal n entries.
A fixed value of u h - v k puts h in one class modulo v, and fixes k once h
is known. Summing these disjoint lines before taking the maximum saves the
full length of the m window. On unequal entries we instead combine the
two primitive projections with the rational and polar raised heights.
-/

namespace MaynardReduction.TripleSpectrum

open Finset Erdos287 Erdos287.DIMellin Erdos287.PairPrimeMoment
open MaynardReduction.TripleSpectrum.Raised
open MaynardReduction.TripleSpectrum.Raised.Additive
open MaynardReduction.TripleSpectrum.Raised.Double
open scoped BigOperators Classical ComplexConjugate

noncomputable section

def frequencyLine (H u v : ℕ) (m : ℤ) : Finset (ℤ × ℤ) :=
  (positiveFreq H ×ˢ positiveFreq H).filter fun p => step u v p.1 p.2 = m

theorem frequencyLine_mem {H u v : ℕ} {m : ℤ} {p : ℤ × ℤ} (hp : p ∈ frequencyLine H u v m) :
    1 ≤ p.1 ∧ p.1 ≤ 2 * (H : ℤ) ∧ 1 ≤ p.2 ∧ p.2 ≤ 2 * (H : ℤ) ∧
      (u : ℤ) * p.1 - (v : ℤ) * p.2 = m := by
  obtain ⟨h, hstep⟩ := Finset.mem_filter.mp hp
  obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp h
  obtain ⟨h₁l, h₁u⟩ := Finset.mem_Icc.mp h₁
  obtain ⟨h₂l, h₂u⟩ := Finset.mem_Icc.mp h₂
  exact ⟨h₁l, h₁u, h₂l, h₂u, hstep⟩

theorem frequencyLine_count {u v : ℕ} (hc : u.Coprime v) (hv : 0 < v) (H : ℕ) (m : ℤ) :
    (frequencyLine H u v m).card ≤ (2 * H) / v + 1 := by
  let f := fun p : ℤ × ℤ => p.1.toNat / v
  have hcard : (frequencyLine H u v m).card ≤ (Finset.range (2 * H / v + 1)).card := by
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro p hp
      have hu := (frequencyLine_mem hp).2.1
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (by omega : p.1.toNat ≤ 2 * H)))
    · intro p hp q hq heq
      obtain ⟨hp₀, _, _, _, hp'⟩ := frequencyLine_mem hp
      obtain ⟨hq₀, _, _, _, hq'⟩ := frequencyLine_mem hq
      have ha : u * p.1.toNat ≡ u * q.1.toNat [MOD v] := by
        rw [Nat.modEq_iff_dvd, Nat.cast_mul, Nat.cast_mul, Int.toNat_of_nonneg (by omega : 0 ≤ p.1),
          Int.toNat_of_nonneg (by omega : 0 ≤ q.1)]
        refine ⟨q.2 - p.2, ?_⟩
        linear_combination hq' - hp'
      have hb := Nat.ModEq.cancel_left_of_coprime hc.symm.gcd_eq_one ha
      have ht := Nat.ext_div_modEq heq hb
      have hh : p.1 = q.1 := by omega
      rw [hh] at hp'
      exact Prod.ext hh (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hv.ne' : (v : ℤ) ≠ 0)
        (sub_right_inj.mp (hp'.trans hq'.symm)))
  simpa only [Finset.card_range] using hcard

theorem frequencyLine_norm {a H u v n : ℕ} (hd : a ∣ n) (P ω : ℝ) :
    ‖poleWeight a H u v P ω n‖ ≤
      ((frequencyLine H u v ((n / a : ℕ) : ℤ)).card : ℝ) * positiveBudget ^ 2 := by
  rw [poleWeight, polarColumn_of_dvd hd, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (χ_nonneg _)]
  refine (mul_le_of_le_one_left (norm_nonneg _) (χ_le_one _)).trans ?_
  let F := fun p : ℤ × ℤ =>
    (positiveBand (p.1 / (H : ℝ)) * Additive.phase (p.1 * ω)) *
    (positiveBand (p.2 / (H : ℝ)) * Additive.phase (p.2 * (-ω)))
  let S := frequencyLine H u v ((n / a : ℕ) : ℤ)
  have hs : packet (positiveFreq H) (positiveFreq H) u v H ω (-ω) positiveBand
      positiveBand ((n / a : ℕ) : ℤ) = ∑ p ∈ S, F p := by
    simp only [S, frequencyLine, F, Finset.sum_filter, Finset.sum_product, packet]
  rw [hs]
  calc
    _ ≤ ∑ p ∈ S, ‖F p‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ S, positiveBudget ^ 2 := by
      refine Finset.sum_le_sum fun p _ => ?_
      simp only [F, norm_mul, Additive.norm_phase, mul_one, pow_two]
      exact mul_le_mul (positiveBand_size _) (positiveBand_size _) (norm_nonneg _) positiveBudget_nonneg
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

theorem frequencyLine_total {a : ℕ} (H u v : ℕ) (T : Finset ℕ)
    (hd : ∀ n ∈ T, a ∣ n) :
    (∑ n ∈ T, (frequencyLine H u v ((n / a : ℕ) : ℤ)).card) ≤ (2 * H) ^ 2 := by
  let A := positiveFreq H ×ˢ positiveFreq H
  let test := fun p : ℤ × ℤ => fun n : ℕ => step u v p.1 p.2 = ((n / a : ℕ) : ℤ)
  have hterm (p : ℤ × ℤ) (hp : p ∈ A) : (T.filter (test p)).card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro n hn n' hn'
    obtain ⟨hm, he⟩ := Finset.mem_filter.mp hn
    obtain ⟨hm', he'⟩ := Finset.mem_filter.mp hn'
    change step u v p.1 p.2 = ((n / a : ℕ) : ℤ) at he
    change step u v p.1 p.2 = ((n' / a : ℕ) : ℤ) at he'
    have ht := Int.ofNat.inj (he.symm.trans he')
    calc
      _ = a * (n / a) := (Nat.mul_div_cancel' (hd n hm)).symm
      _ = a * (n' / a) := by rw [ht]
      _ = _ := Nat.mul_div_cancel' (hd n' hm')
  have hH : (positiveFreq H).card = 2 * H := by unfold positiveFreq; rw [Int.card_Icc]; omega
  calc
    _ = ∑ n ∈ T, ∑ p ∈ A, if test p n then (1 : ℕ) else 0 := by
      simp only [A, test, frequencyLine, Finset.sum_boole, Nat.cast_id]
    _ = ∑ p ∈ A, (T.filter (test p)).card := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_boole, Nat.cast_id]
    _ ≤ ∑ _p ∈ A, 1 := Finset.sum_le_sum hterm
    _ = _ := by simp [A, hH, pow_two]

def lineBudget (H : ℕ) (L : ℝ) : ℝ :=
  (2 * (H : ℝ)) ^ 2 * ((1 + 8 * (H : ℝ) / L) * positiveBudget ^ 4)

set_option maxHeartbeats 1100000 in
theorem fixed_line_energy {u v : ℕ} {L : ℝ} (hL : 1 ≤ L) (hv : L ≤ 4 * (v : ℝ))
    (hc : u.Coprime v) (a H : ℕ) (P ω : ℝ) (W : Finset ℕ) :
    (∑ n ∈ W, ‖poleWeight a H u v P ω n‖ ^ 2) ≤ lineBudget H L := by
  let T := W.filter fun n => a ∣ n
  let A := 1 + 8 * (H : ℝ) / L
  let F := fun n : ℕ => (frequencyLine H u v ((n / a : ℕ) : ℤ)).card
  have hvR : 0 < (v : ℝ) := by linarith
  have hv' : 0 < v := Nat.cast_pos.mp hvR
  have hcap (n : ℕ) : (F n : ℝ) ≤ A := by
    refine (Nat.cast_le.mpr (frequencyLine_count hc hv' H ((n / a : ℕ) : ℤ))).trans ?_
    have hd : ((2 * H / v : ℕ) : ℝ) ≤ ((2 * H : ℕ) : ℝ) / (v : ℝ) := Nat.cast_div_le
    dsimp only [A]
    rw [Nat.cast_add, Nat.cast_one, add_comm _ (1 : ℝ)]
    refine add_le_add le_rfl (hd.trans ?_)
    push_cast
    rw [div_le_div_iff₀ hvR (by positivity : 0 < L)]
    exact (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 2 * (H : ℝ))).trans_eq (by ring)
  have htot : (∑ n ∈ T, (F n : ℝ)) ≤ (2 * (H : ℝ)) ^ 2 := by
    exact_mod_cast frequencyLine_total (a := a) H u v T (fun _ hn => (Finset.mem_filter.mp hn).2)
  calc
    _ = ∑ n ∈ T, ‖poleWeight a H u v P ω n‖ ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnot => ?_
      have hnd : ¬a ∣ n := fun hd => hnot (Finset.mem_filter.mpr ⟨hn, hd⟩)
      simp [poleWeight, polarColumn_of_not_dvd hnd]
    _ ≤ ∑ n ∈ T, (F n : ℝ) * (A * positiveBudget ^ 4) := by
      refine Finset.sum_le_sum fun n hn => ?_
      have h := frequencyLine_norm (u := u) (v := v) (H := H) (Finset.mem_filter.mp hn).2 P ω
      calc
        _ ≤ ((F n : ℝ) * positiveBudget ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
        _ = (F n : ℝ) * ((F n : ℝ) * positiveBudget ^ 4) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hcap n) (by positivity)) (by positivity)
    _ = (∑ n ∈ T, (F n : ℝ)) * (A * positiveBudget ^ 4) := (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right htot (by dsimp only [A]; positivity)

-- A single interval for the physical length sqrt(r₂) C will suffice.
structure SpectralWindow where
  C : ℝ
  D : ℝ
  Bmin : ℝ
  Bmax : ℝ
  M : ℝ
  weight : ℝ
  low : ℝ
  high : ℝ
  Cpos : 0 < C
  Dpos : 0 < D
  bpos : 0 < Bmin
  Bpos : 0 < Bmax
  Mpos : 0 < M
  wnn : 0 ≤ weight
  low_nn : 0 ≤ low
  high_nn : 0 ≤ high

namespace SpectralWindow

def cap (A : SpectralWindow) (P Q : ℝ) : ℝ := max 1 (A.high / (4 * Real.pi * Real.sqrt (P * Q)))

def Wide (A : SpectralWindow) (P Q : ℝ) : Prop :=
  100 * Real.exp 6 ≤ A.low / (4 * Real.pi * Real.sqrt (P * Q))

def height (A : SpectralWindow) (P Q : ℝ) (x : CRTLabel) : ℝ :=
  spectralHeight x.r₂ x.S (A.C / (x.S : ℝ)) P Q

structure Fits (A : SpectralWindow) (x : CRTLabel) (w : ℂ) : Prop where
  bmin : A.Bmin ≤ (x.B : ℝ)
  bmax : (x.B : ℝ) ≤ A.Bmax
  level : A.M ≤ ((x.r₂ * x.S : ℕ) : ℝ)
  low : A.low ≤ Real.sqrt (x.r₂ : ℝ) * A.C
  high : Real.sqrt (x.r₂ : ℝ) * A.C ≤ A.high
  coef : ‖w‖ ≤ A.weight

theorem scale_eq (A : SpectralWindow) {x : CRTLabel} (hS : 0 < x.S) :
    Real.sqrt (x.r₂ : ℝ) * (x.S : ℝ) * (A.C / (x.S : ℝ)) =
      Real.sqrt (x.r₂ : ℝ) * A.C := by
  have hs : (0 : ℝ) < x.S := Nat.cast_pos.mpr hS
  field_simp

theorem Fits.low_height {A : SpectralWindow} {x : CRTLabel} {w : ℂ} (h : A.Fits x w)
    (hS : 0 < x.S) {P Q : ℝ} (hw : A.Wide P Q) :
    100 * Real.exp 6 ≤ A.height P Q x := by
  rw [height, spectralHeight, A.scale_eq hS]
  exact le_trans hw (div_le_div_of_nonneg_right h.low (by positivity))

theorem Fits.high_height {A : SpectralWindow} {x : CRTLabel} {w : ℂ} (h : A.Fits x w)
    (hS : 0 < x.S) (P Q : ℝ) : A.height P Q x ≤ A.cap P Q := by
  rw [height, spectralHeight, A.scale_eq hS]
  exact (div_le_div_of_nonneg_right h.high (by positivity)).trans (le_max_right _ _)

-- The exceptional cost is the fourth root of the deficit after both heights.
def loss (A : SpectralWindow) (P Q Z₁ Z₂ : ℝ) : ℝ :=
  max 1 (Real.sqrt (Real.sqrt (A.cap P Q ^ 2 / (Z₁ * Z₂))))

theorem loss_one (A : SpectralWindow) (P Q Z₁ Z₂ : ℝ) : 1 ≤ A.loss P Q Z₁ Z₂ :=
  le_max_left _ _

theorem Fits.loss_bound {A : SpectralWindow} {x : CRTLabel} {w : ℂ} (h : A.Fits x w)
    (hS : 0 < x.S) (P Q : ℝ) {Z₁ Z₂ z₁ z₂ : ℝ}
    (hZ₁ : 0 < Z₁) (hZ₂ : 0 < Z₂) (hz₁ : Z₁ ≤ z₁) (hz₂ : Z₂ ≤ z₂) :
    A.height P Q x ^ 2 ≤ A.loss P Q Z₁ Z₂ ^ 4 * (z₁ * z₂) := by
  have h₀ : 0 ≤ A.height P Q x := by
    have hC := A.Cpos
    unfold height spectralHeight
    positivity
  have hroot (a : ℝ) (ha : 0 ≤ a) : Real.sqrt (Real.sqrt a) ^ 4 = a := by
    rw [show 4 = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt ha]
  have hc : A.cap P Q ^ 2 / (Z₁ * Z₂) ≤ A.loss P Q Z₁ Z₂ ^ 4 :=
    (hroot (A.cap P Q ^ 2 / (Z₁ * Z₂)) (by positivity)).symm.le.trans
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) _)
  calc
    _ ≤ A.cap P Q ^ 2 := pow_le_pow_left₀ h₀ (h.high_height hS P Q) 2
    _ ≤ A.loss P Q Z₁ Z₂ ^ 4 * (Z₁ * Z₂) := (div_le_iff₀ (by positivity)).mp hc
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul hz₁ hz₂ hZ₂.le (hZ₁.le.trans hz₁)) (by positivity)

def natural (A : SpectralWindow) (P : ℝ) : ℝ := max 1 (A.M / P)
def raisedFloor (A : SpectralWindow) : ℝ := A.M / A.Bmax

theorem natural_pos (A : SpectralWindow) (P : ℝ) : 0 < A.natural P :=
  zero_lt_one.trans_le (le_max_left _ _)

theorem raisedFloor_pos (A : SpectralWindow) : 0 < A.raisedFloor := div_pos A.Mpos A.Bpos

theorem Fits.natural_le {A : SpectralWindow} {x : CRTLabel} {w : ℂ} (h : A.Fits x w)
    {P : ℝ} (hP : 0 < P) : A.natural P ≤ max 1 (((x.r₂ * x.S : ℕ) : ℝ) / P) :=
  max_le_max le_rfl (div_le_div_of_nonneg_right h.level hP.le)

theorem Fits.raisedFloor_le {A : SpectralWindow} {x : CRTLabel} {w : ℂ} (h : A.Fits x w) :
    A.raisedFloor ≤ (((x.r₂ * x.S : ℕ) : ℝ) / (x.B : ℝ)) :=
  div_le_div₀ (Nat.cast_nonneg _) h.level (A.bpos.trans_le h.bmin) h.bmax

def price (A : SpectralWindow) (P Q Z₁ Z₂ EA EB MA MB : ℝ) : ℝ :=
  (40 * A.weight * A.D / (A.Bmin * A.C)) *
    ((10 ^ 20 * fixedSourceConstant ^ 8 * Real.exp 200) * A.high * (1 + Real.log (2 * A.cap P Q)) *
      (Real.sqrt ((1 + P / A.M) * EA) * Real.sqrt ((1 + Q / A.M) * EB) +
       A.loss P Q Z₁ Z₂ * Real.sqrt (Real.exp 301000 * (1 + P / A.M) * EA + MA) *
           Real.sqrt (Real.exp 301000 * (1 + Q / A.M) * EB + MB)))

def naturalMass (A : SpectralWindow) (P E : ℝ) : ℝ := 100000000 * (1 + P / A.M) * E

end SpectralWindow

-- Equal n entries: no raised estimate is needed or assumed.
structure CRTLabel.EqualRow (x : CRTLabel) : Prop where
  crt : TripleCRT.Compatible x.k x.e₁ x.e₂ x.n₁ x.n₂
  hn : 1 < x.n₁
  same : x.n₁ = x.n₂
  S_pos : 0 < x.S
  cop : x.r₂.Coprime x.S

theorem CRTLabel.EqualRow.tower {x : CRTLabel} (h : x.EqualRow) : 1 < x.r₂ := by
  have hl := h.crt.h₁
  have hr := h.crt.h₂
  have hg := Nat.gcd_pos_of_pos_left x.e₂ hl
  have h₁ := Nat.div_pos (Nat.le_of_dvd hl (Nat.gcd_dvd_left x.e₁ x.e₂)) hg
  have h₂ := Nat.div_pos (Nat.le_of_dvd hr (Nat.gcd_dvd_right x.e₁ x.e₂)) hg
  unfold r₂ TripleCRT.tower
  rw [← h.same, Nat.lcm_self]
  exact (h.hn.trans_le (Nat.le_mul_of_pos_right _ h₁)).trans_le (Nat.le_mul_of_pos_right _ h₂)

theorem CRTLabel.EqualRow.coprime {x : CRTLabel} (h : x.EqualRow) (forward : Bool) :
    (x.project forward).2.1.Coprime (x.project forward).2.2 := by
  have hp := zero_lt_one.trans h.hn
  have he := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left x.e₂ h.crt.h₁)
  have hc : x.u.Coprime x.v := by
    unfold u v TripleCRT.leftIndex TripleCRT.rightIndex
    rw [← h.same, Nat.gcd_self, Nat.div_self hp, mul_one, mul_one]
    exact he
  cases forward
  · exact hc.symm
  · exact hc

def firstEnergy {ι : Type*} (Idx : Finset ι) (P : ℝ) : ℝ :=
  (Idx.card : ℝ) * (DIMellin.frequencyWindow P).card

def raisedEnergy {ι : Type*} (Idx : Finset ι) (f : ι → CRTLabel) (A : SpectralWindow) (P : ℝ) : ℝ :=
  ∑ i ∈ Idx, raisedBudget ((f i).r₂ * (f i).S) (f i).B P A.C A.D

def equalCost {ι : Type*} (Idx : Finset ι) (A : SpectralWindow) (H : ℕ) (L P Q : ℝ) : ℝ :=
  let EA := firstEnergy Idx P
  let EB := (Idx.card : ℝ) * lineBudget H L
  A.price P Q (A.natural P) (A.natural Q) EA EB (A.naturalMass P EA) (A.naturalMass Q EB)

set_option maxHeartbeats 1500000 in
theorem equal_packet {ι : Type*} [DecidableEq ι] (Idx : Finset ι) (f : ι → CRTLabel)
    (w : ι → ℂ) (A : SpectralWindow) (σ forward : Bool) {a : ℤ} (ha : a ≠ 0)
    (H : ℕ) (ω : ℝ) {L P : ℝ} (hL : 1 ≤ L) (hP : 0 < P) (j : ℕ)
    (he : ∀ i ∈ Idx, (f i).EqualRow)
    (hv : ∀ i ∈ Idx, L ≤ 4 * (((f i).project forward).2.2 : ℝ))
    (hfit : ∀ i ∈ Idx, A.Fits (f i) (w i))
    (hwide : A.Wide P ((a.natAbs : ℝ) * bandScale j)) :
    ‖∑ i ∈ Idx, w i * packetSlice σ (f i) a H ω A.C A.D P forward j‖ ≤
      equalCost Idx A H L P ((a.natAbs : ℝ) * bandScale j) := by
  let Q := (a.natAbs : ℝ) * bandScale j
  let π := fun i => (f i).project forward
  let g := fun i => poleWeight a.natAbs H (π i).2.1 (π i).2.2 (bandScale j)
    (if forward then ω else -ω)
  have hQ : 0 < Q := mul_pos (Nat.cast_pos.mpr (Int.natAbs_pos.mpr ha)) (bandScale_pos j)
  have hS : ∀ i ∈ Idx, 0 < (f i).S := fun i hi => (he i hi).S_pos
  have hEB : (∑ i ∈ Idx, ∑ n ∈ DIMellin.frequencyWindow Q, ‖g i n‖ ^ 2) ≤
      (Idx.card : ℝ) * lineBudget H L := by
    calc
      _ ≤ ∑ _i ∈ Idx, lineBudget H L := Finset.sum_le_sum fun i hi =>
        fixed_line_energy hL (hv i hi) ((he i hi).coprime forward) _ _ _ _ _
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  exact stageB_family_natural Idx σ (outputSign a forward)
    (fun i => (f i).S) (fun i => (f i).B) (fun i => (f i).μ) (fun i => (f i).r₂)
    hS (fun i hi => Nat.cast_pos.mp (A.bpos.trans_le (hfit i hi).bmin))
    (fun i hi => (he i hi).tower) (fun i hi => (he i hi).cop) w g
    A.Cpos A.Dpos hP hQ A.bpos A.wnn A.high_nn (show 1 ≤ A.cap P Q from le_max_left _ _)
    (A.loss_one P Q (A.natural P) (A.natural Q)) A.Mpos
    (fun i hi => (hfit i hi).bmin) (fun i hi => (hfit i hi).coef)
    (fun i hi => (hfit i hi).low_height (hS i hi) hwide)
    (fun i hi => (hfit i hi).high_height (hS i hi) P Q)
    (fun i hi => (hfit i hi).level)
    (fun i hi => (A.scale_eq (hS i hi)).le.trans (hfit i hi).high)
    (fun i hi => (hfit i hi).loss_bound (hS i hi) P Q (A.natural_pos P)
      (A.natural_pos Q) ((hfit i hi).natural_le hP) ((hfit i hi).natural_le hQ)) hEB

def compressedCost {ι : Type*} (Idx : Finset ι) (f : ι → CRTLabel) (A : SpectralWindow)
    (H : ℕ) (G₀ L P Pm Q : ℝ) : ℝ :=
  let EB := (CRTLabel.fiberTau G₀ L : ℝ) ^ 5 *
    ordinaryBudget G₀ L H Pm positiveBudget (polarEnvelope G₀ L H 0)
  A.price P Q A.raisedFloor (A.natural Q) (firstEnergy Idx P) EB (raisedEnergy Idx f A P) (A.naturalMass Q EB)

set_option maxHeartbeats 1500000 in
theorem compressed_packet {ι : Type*} [DecidableEq ι] (Idx : Finset ι) (f : ι → CRTLabel)
    (w : ι → ℂ) (A : SpectralWindow) (σ forward : Bool) {a : ℤ} (ha : a ≠ 0)
    {H : ℕ} (hH : 1 ≤ H) (ω : ℝ) {G₀ L P : ℝ} (hG₀ : 0 < G₀) (hL : 1 ≤ L)
    (hP : 1 ≤ P) (j : ℕ)
    (hinj : Set.InjOn f (Idx : Set ι)) (hv : ∀ i ∈ Idx, (f i).Valid)
    (hd : ∀ i ∈ Idx, (f i).S ∣ (f i).B)
    (hb : ∀ i ∈ Idx, TripleBox G₀ L ((f i).band false forward))
    (hfit : ∀ i ∈ Idx, A.Fits (f i) (w i))
    (hwide : A.Wide P ((a.natAbs : ℝ) * bandScale j)) :
    ‖∑ i ∈ Idx, w i * packetSlice σ (f i) a H ω A.C A.D P forward j‖ ≤
      compressedCost Idx f A H G₀ L P (bandScale j) ((a.natAbs : ℝ) * bandScale j) := by
  let Q := (a.natAbs : ℝ) * bandScale j
  let π := fun i => (f i).project forward
  let g := fun i => poleWeight a.natAbs H (π i).2.1 (π i).2.2 (bandScale j)
    (if forward then ω else -ω)
  have hQ : 0 < Q := mul_pos (Nat.cast_pos.mpr (Int.natAbs_pos.mpr ha)) (bandScale_pos j)
  have hS : ∀ i ∈ Idx, 0 < (f i).S := fun i hi => (hv i hi).S_pos
  have hEB := compressed_energy Idx f hinj hv hd forward hG₀ hL hb (Int.natAbs_pos.mpr ha)
    hH (bandScale_pos j) (if forward then ω else -ω)
  exact stageB_family_rational Idx σ (outputSign a forward)
    (fun i => (f i).S) (fun i => (f i).B) (fun i => (f i).μ) (fun i => (f i).r₂)
    hS (fun i hi => Nat.cast_pos.mp (A.bpos.trans_le (hfit i hi).bmin))
    (fun i hi => (hv i hi).one_lt_and_scale.1) (fun i hi => (hv i hi).cop)
    (fun i hi => (hv i hi).one_lt_and_scale.2)
    (fun i hi => (TripleCRT.shift_bounds (hv i hi).crt).1)
    (fun i hi => (TripleCRT.shift_bounds (hv i hi).crt).2.coprime_div_right (Nat.gcd_dvd_left _ _))
    w g A.Cpos A.Dpos hP hQ A.bpos A.wnn A.high_nn (show 1 ≤ A.cap P Q from le_max_left _ _)
    (A.loss_one P Q A.raisedFloor (A.natural Q)) A.Mpos
    (fun i hi => (hfit i hi).bmin) (fun i hi => (hfit i hi).coef)
    (fun i hi => (hfit i hi).low_height (hS i hi) hwide)
    (fun i hi => (hfit i hi).high_height (hS i hi) P Q)
    (fun i hi => (hfit i hi).level)
    (fun i hi => (A.scale_eq (hS i hi)).le.trans (hfit i hi).high)
    (fun i hi => (hfit i hi).loss_bound (hS i hi) P Q A.raisedFloor_pos
      (A.natural_pos Q) (hfit i hi).raisedFloor_le ((hfit i hi).natural_le hQ)) hEB

def polarWidth (a H : ℕ) (Pm L : ℝ) : ℝ :=
  max 1 (max (10 ^ 8 * (a : ℝ) * Pm / L) (10 ^ 8 * Pm * (H : ℝ) / L))

def polarGain (a H : ℕ) (G L : ℝ) : ℝ := G * L * H / (a : ℝ)

def polarCost {ι : Type*} (Idx : Finset ι) (f : ι → CRTLabel) (A : SpectralWindow)
    (forward : Bool) (a H : ℕ) (G L P Pm ω : ℝ) : ℝ :=
  let U := polarWidth a H Pm L
  let V := polarGain a H G L
  let W := max 1 (|ω| * (H : ℝ))
  let EB := poleMultiplicity Idx (fun i => (f i).project forward) *
    columnBudget G L H Pm U W positiveBudget (polarEnvelope G L H U) V
  A.price P ((a : ℝ) * Pm) A.raisedFloor V (firstEnergy Idx P) EB (raisedEnergy Idx f A P) EB

def PolarReady (a H : ℕ) (G L Pm : ℝ) : Prop :=
  8 * (a : ℝ) ≤ G * L ∧ (a : ℝ) * H ≤ G * L ∧ (H : ℝ) ≤ 8 * L ∧ L ≤ 10 ^ 8 * Pm

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 6000 in
theorem polar_packet {ι : Type*} [DecidableEq ι] (Idx : Finset ι) (f : ι → CRTLabel)
    (w : ι → ℂ) (A : SpectralWindow) (σ forward : Bool) {a : ℤ} (ha : a ≠ 0)
    {H : ℕ} (hH : 1 ≤ H) (ω : ℝ) {G L P : ℝ} (hG : 0 < G) (hL : 1 ≤ L)
    (hP : 1 ≤ P) (j : ℕ) (hwidth : bandScale j ≤ 16 * (H : ℝ) * L)
    (hv : ∀ i ∈ Idx, (f i).Valid)
    (hb : ∀ i ∈ Idx, TripleBox G L ((f i).project forward))
    (hfit : ∀ i ∈ Idx, A.Fits (f i) (w i))
    (hwide : A.Wide P ((a.natAbs : ℝ) * bandScale j))
    (hready : PolarReady a.natAbs H G L (bandScale j)) :
    ‖∑ i ∈ Idx, w i * packetSlice σ (f i) a H ω A.C A.D P forward j‖ ≤
      polarCost Idx f A forward a.natAbs H G L P (bandScale j) ω := by
  let Q := (a.natAbs : ℝ) * bandScale j
  let U := polarWidth a.natAbs H (bandScale j) L
  let V := polarGain a.natAbs H G L
  let W := max 1 (|ω| * (H : ℝ))
  have ha' : (0 : ℝ) < a.natAbs := Nat.cast_pos.mpr (Int.natAbs_pos.mpr ha)
  have hHr : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hS : ∀ i ∈ Idx, 0 < (f i).S := fun i hi => (hv i hi).S_pos
  obtain ⟨hsmall, hheight, hHL, hPL⟩ := hready
  have hV : 1 ≤ V := by
    refine (one_le_div ha').mpr ?_
    exact (le_mul_of_one_le_right ha'.le hHr).trans
      (hheight.trans (le_mul_of_one_le_right (by positivity) hHr))
  have hboost : (a.natAbs : ℝ) * V ≤ G * L * H := by
    unfold V polarGain
    rw [mul_div_cancel₀ _ ha'.ne']
  have hω : |if forward then ω else -ω| * (H : ℝ) ≤ W := by
    cases forward <;> simpa only [Bool.false_eq_true, ↓reduceIte, abs_neg] using
      (show |ω| * (H : ℝ) ≤ W from le_max_right _ _)
  have hdiv : 10 ^ 8 * (a.natAbs : ℝ) * bandScale j / L ≤ U :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hDH : 10 ^ 8 * bandScale j * (H : ℝ) / L ≤ U :=
    (le_max_right _ _).trans (le_max_right _ _)
  exact stageB_crt_polar Idx σ (outputSign a forward) forward f hv w (Int.natAbs_pos.mpr ha)
    hH hG hL (bandScale_pos j) (show 1 ≤ U from le_max_left _ _)
    hsmall hheight hwidth hdiv hb hV hboost hDH hHL hPL (show 1 ≤ W from le_max_left _ _) hω
    A.Cpos A.Dpos hP A.bpos A.wnn A.high_nn (show 1 ≤ A.cap P Q from le_max_left _ _)
    (A.loss_one P Q A.raisedFloor V) A.Mpos
    (fun i hi => (hfit i hi).bmin) (fun i hi => (hfit i hi).coef)
    (fun i hi => (hfit i hi).low_height (hS i hi) hwide)
    (fun i hi => (hfit i hi).high_height (hS i hi) P Q)
    (fun i hi => (hfit i hi).level)
    (fun i hi => (A.scale_eq (hS i hi)).le.trans (hfit i hi).high)
    (fun i hi => (hfit i hi).loss_bound (hS i hi) P Q A.raisedFloor_pos
      (zero_lt_one.trans_le hV) (hfit i hi).raisedFloor_le le_rfl)

structure Sector where
  A : SpectralWindow
  equal : Bool
  G₀ : ℝ
  G : ℝ
  G₀pos : 0 < G₀
  Gpos : 0 < G

namespace Sector

-- The first projection only controls ordinary counting. The polar projection
-- uses a different first coordinate, and therefore a separate dyadic scale.
structure Fits (s : Sector) (L : ℝ) (x : CRTLabel) (w : ℂ) : Prop where
  fits : s.A.Fits x w
  divisor : x.S ∣ x.B
  ordinary : ∀ forward, TripleBox s.G₀ L (x.band false forward)
  eqrow : s.equal = true → x.EqualRow
  nerow : s.equal = false → x.Valid
  polar : s.equal = false → ∀ forward, TripleBox s.G L (x.project forward)

def price {ι : Type*} (s : Sector) (Idx : Finset ι) (f : ι → CRTLabel)
    (forward : Bool) (a H : ℕ) (L P Pm ω : ℝ) : ℝ :=
  let Q := (a : ℝ) * Pm
  if s.equal then equalCost Idx s.A H L P Q else
    let base := compressedCost Idx f s.A H s.G₀ L P Pm Q
    if PolarReady a H s.G L Pm then min base (polarCost Idx f s.A forward a H s.G L P Pm ω)
    else base

set_option maxHeartbeats 1500000 in
theorem packet_le {ι : Type*} [DecidableEq ι] (s : Sector) (Idx : Finset ι) (f : ι → CRTLabel)
    (w : ι → ℂ) (σ forward : Bool) {a : ℤ} (ha : a ≠ 0)
    {H : ℕ} (hH : 1 ≤ H) (ω : ℝ) {L P : ℝ} (hL : 1 ≤ L)
    (hP : 1 ≤ P) (j : ℕ) (hwidth : bandScale j ≤ 16 * (H : ℝ) * L)
    (hinj : Set.InjOn f (Idx : Set ι)) (hfit : ∀ i ∈ Idx, s.Fits L (f i) (w i))
    (hwide : s.A.Wide P ((a.natAbs : ℝ) * bandScale j)) :
    ‖∑ i ∈ Idx, w i * packetSlice σ (f i) a H ω s.A.C s.A.D P forward j‖ ≤
      s.price Idx f forward a.natAbs H L P (bandScale j) ω := by
  have hf := fun i hi => (hfit i hi).fits
  have ho := fun i hi => (hfit i hi).ordinary forward
  cases he : s.equal
  · have hv := fun i hi => (hfit i hi).nerow he
    have hc := compressed_packet Idx f w s.A σ forward ha hH ω s.G₀pos hL hP j hinj hv
      (fun i hi => (hfit i hi).divisor) ho hf hwide
    simp only [price, he, Bool.false_eq_true, ↓reduceIte]
    split_ifs with hr
    · exact le_min hc (polar_packet Idx f w s.A σ forward ha hH ω s.Gpos hL hP j hwidth hv
        (fun i hi => (hfit i hi).polar he forward) hf hwide hr)
    · exact hc
  · simp only [price, he, ↓reduceIte]
    exact equal_packet Idx f w s.A σ forward ha H ω hL (zero_lt_one.trans_le hP) j
      (fun i hi => (hfit i hi).eqrow he) (fun i hi => (ho i hi).v₁) hf hwide

def Coverage (s : Sector) (C D : ℝ) (a H K : ℕ) (L : ℝ) : Prop :=
  s.A.C = C ∧ s.A.D = D ∧
    s.A.Wide ((2 ^ (K + 1) : ℕ) : ℝ) ((a : ℝ) * (16 * H * L))

theorem Coverage.wide {s : Sector} {C D L : ℝ} {a H K : ℕ} (hc : s.Coverage C D a H K L)
    (ha : 0 < a) {k j : ℕ} (hk : k ∈ Finset.range (K + 1))
    (hwidth : bandScale j ≤ 16 * (H : ℝ) * L) :
    s.A.Wide (lScale k) ((a : ℝ) * bandScale j) := by
  have hp := one_le_lScale k
  have hq := bandScale_pos j
  have hm : lScale k ≤ ((2 ^ (K + 1) : ℕ) : ℝ) := by
    calc
      _ ≤ 2 * ((2 ^ k : ℕ) : ℝ) := lScale_le k
      _ = ((2 ^ (k + 1) : ℕ) : ℝ) := by rw [pow_succ']; push_cast; rfl
      _ ≤ _ := Nat.cast_le.mpr (Nat.pow_le_pow_right (by norm_num) (Finset.mem_range.mp hk))
  have hu := mul_le_mul_of_nonneg_left hwidth (Nat.cast_nonneg a : (0 : ℝ) ≤ a)
  have hprod := mul_le_mul hm hu (by positivity) (by positivity)
  refine le_trans hc.2.2 ?_
  exact div_le_div_of_nonneg_left s.A.low_nn (by positivity)
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hprod) (by positivity))

end Sector

def subfamily {ι κ : Type*} [DecidableEq κ] (Idx : Finset ι) (tag : ι → κ) (t : κ) : Finset ι :=
  Idx.filter fun i => tag i = t

def packetBill {ι κ : Type*} [DecidableEq κ] (Idx : Finset ι) (f : ι → CRTLabel)
    (tag : ι → κ) (s : κ → Sector) (a H : ℕ) (L P Pm ω : ℝ) (forward : Bool) : ℝ :=
  ∑ t ∈ Idx.image tag, (s t).price (subfamily Idx tag t) f forward a H L P Pm ω

set_option maxHeartbeats 1500000 in
theorem partition_packet {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (Idx : Finset ι)
    (f : ι → CRTLabel) (w : ι → ℂ) (tag : ι → κ) (s : κ → Sector)
    {a : ℤ} (ha : a ≠ 0) {H : ℕ} (hH : 1 ≤ H) (ω : ℝ)
    {C D L : ℝ} (hL : 1 ≤ L) {K : ℕ}
    (hinj : Set.InjOn f (Idx : Set ι)) (hfit : ∀ i ∈ Idx, (s (tag i)).Fits L (f i) (w i))
    (hcover : ∀ t ∈ Idx.image tag, (s t).Coverage C D a.natAbs H K L)
    (σ forward : Bool) {k j : ℕ} (hk : k ∈ Finset.range (K + 1))
    (hwidth : bandScale j ≤ 16 * (H : ℝ) * L) :
    ‖∑ i ∈ Idx, w i * packetSlice σ (f i) a H ω C D (lScale k) forward j‖ ≤
      packetBill Idx f tag s a.natAbs H L (lScale k) (bandScale j) ω forward := by
  let F := fun i => w i * packetSlice σ (f i) a H ω C D (lScale k) forward j
  have hmem : ∀ i ∈ Idx, tag i ∈ Idx.image tag := fun i hi => Finset.mem_image_of_mem _ hi
  change ‖∑ i ∈ Idx, F i‖ ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to hmem F]
  unfold packetBill
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t ht => ?_)
  have hcov := hcover t ht
  have hsub : subfamily Idx tag t ⊆ Idx := Finset.filter_subset _ _
  have hfit' : ∀ i ∈ subfamily Idx tag t, (s t).Fits L (f i) (w i) := by
    intro i hi
    obtain ⟨hi', ht'⟩ := Finset.mem_filter.mp hi
    rw [← ht']
    exact hfit _ hi'
  have hi' : Set.InjOn f (subfamily Idx tag t : Set ι) := fun _ hi _ hj => hinj (hsub hi) (hsub hj)
  have h := (s t).packet_le (subfamily Idx tag t) f w σ forward ha hH ω hL
    (one_le_lScale k) j hwidth hi' hfit' (hcov.wide (Int.natAbs_pos.mpr ha) hk hwidth)
  rw [hcov.1, hcov.2.1] at h
  exact h

-- Final finite estimate. The partition is free to vary with the Mobius
-- coordinate. Only the length and exclusion of repeated base labels are
-- imposed before that expansion. Neither a Kloosterman estimate nor a
-- spectral mass inequality remains among the inputs.
def offBill {ι κ : Type*} [DecidableEq κ] (Idx : Finset ι) (f : ι → CRTLabel)
    (tag : SliceIndex ι → κ) (s : κ → Sector) (a H K J : ℕ) (L ω : ℝ) : ℝ :=
  2 * ∑ k ∈ Finset.range (K + 1),
    ((∑ j ∈ activeScales H L J, packetBill (expanded Idx f) (expandedLabel f) tag s
      a H L (lScale k) (bandScale j) ω true) +
     (∑ j ∈ activeScales H L J, packetBill (expanded Idx f) (expandedLabel f) tag s
      a H L (lScale k) (bandScale j) ω false))

def edgeBill (x : CRTLabel) (a : ℤ) (H K b : ℕ) (C D L R : ℝ) : ℝ :=
  (2 * (H : ℝ)) ^ 2 * positiveBudget ^ 2 *
    (400 * (D / (x.B : ℝ)) * rowDivisors a H L + tailBudget x C D K b R)

def edgeRate (b : ℕ) (hb : 2 ≤ b) : ℝ := (edgeDual_bound hb).choose

theorem edgeRate_pos (b : ℕ) (hb : 2 ≤ b) : 0 < edgeRate b hb :=
  (edgeDual_bound hb).choose_spec.1

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 6500 in
theorem physicalOff_bound {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (Idx : Finset ι) (f : ι → CRTLabel) (w : ι → ℂ)
    (tag : SliceIndex ι → κ) (s : κ → Sector) {a : ℤ} (ha : a ≠ 0)
    {H : ℕ} (hH : 1 ≤ H) (ω : ℝ) {C D L : ℝ} (hC : 0 < C) (hD : 0 < D) (hL : 1 ≤ L)
    {K J : ℕ} (hJ : 16 * (H : ℝ) * L ≤ ((3 : ℝ) / 2) ^ J)
    (hinj : Set.InjOn f (Idx : Set ι)) (h1 : ∀ i ∈ Idx, (f i).S = 1)
    (hv : ∀ i ∈ Idx, TripleCRT.Compatible (f i).k (f i).e₁ (f i).e₂ (f i).n₁ (f i).n₂)
    (hu : ∀ i ∈ Idx, ((f i).u : ℝ) ≤ 4 * L) (hvr : ∀ i ∈ Idx, ((f i).v : ℝ) ≤ 4 * L)
    (hfit : ∀ p ∈ expanded Idx f, (s (tag p)).Fits L (expandedLabel f p) (expandedCoeff w p))
    (hcover : ∀ t ∈ (expanded Idx f).image tag, (s t).Coverage C D a.natAbs H K L)
    {b : ℕ} (hb : 2 ≤ b) :
    ‖∑ i ∈ Idx, w i * physicalOff (f i) a H ω C D‖ ≤
      (∑ i ∈ Idx, ‖w i‖ * edgeBill (f i) a H K b C D L (edgeRate b hb)) +
      offBill Idx f tag s a.natAbs H K J L ω := by

  let F := fun (σ : Bool) (k : ℕ) (forward : Bool) (j : ℕ) =>
    ∑ p ∈ expanded Idx f, expandedCoeff w p *
      packetSlice σ (expandedLabel f p) a H ω C D (lScale k) forward j
  let B := fun (k : ℕ) (forward : Bool) (j : ℕ) =>
    packetBill (expanded Idx f) (expandedLabel f) tag s a.natAbs H L
      (lScale k) (bandScale j) ω forward
  have hsum (σ : Bool) (k : ℕ) (hk : k ∈ Finset.range (K + 1)) (forward : Bool) :
      ‖∑ j ∈ activeScales H L J, F σ k forward j‖ ≤
      ∑ j ∈ activeScales H L J, B k forward j := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    exact partition_packet (expanded Idx f) (expandedLabel f) (expandedCoeff w) tag s ha hH ω hL
      (expanded_injective hinj h1) hfit hcover σ forward hk (mem_activeScales.mp hj).2
  have hmain (σ : Bool) :
      ‖∑ k ∈ Finset.range (K + 1),
        ((∑ j ∈ activeScales H L J, F σ k true j) + ∑ j ∈ activeScales H L J, F σ k false j)‖ ≤
      ∑ k ∈ Finset.range (K + 1),
        ((∑ j ∈ activeScales H L J, B k true j) + ∑ j ∈ activeScales H L J, B k false j) := by
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk =>
      (norm_add_le _ _).trans (add_le_add (hsum σ k hk true) (hsum σ k hk false)))
  have hside : ‖∑ i ∈ Idx, w i * edgeDual (f i) a H ω C D K‖ ≤
      ∑ i ∈ Idx, ‖w i‖ * edgeBill (f i) a H K b C D L (edgeRate b hb) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    have hB : 0 < (f i).B := (Nat.zero_le _).trans_lt (TripleCRT.shift_bounds (hv i hi)).1
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((edgeDual_bound hb).choose_spec.2 (x := f i) hB hC hD (hu i hi) (hvr i hi) a H K ω) (norm_nonneg _)
  rw [all_signed_packets Idx f w hv ha hu hvr hJ ω hC hD K]
  refine (norm_add_le _ _).trans (add_le_add hside ?_)
  rw [Fintype.sum_bool, offBill, two_mul]
  exact (norm_add_le _ _).trans (add_le_add (hmain true) (hmain false))

end
end MaynardReduction.TripleSpectrum
