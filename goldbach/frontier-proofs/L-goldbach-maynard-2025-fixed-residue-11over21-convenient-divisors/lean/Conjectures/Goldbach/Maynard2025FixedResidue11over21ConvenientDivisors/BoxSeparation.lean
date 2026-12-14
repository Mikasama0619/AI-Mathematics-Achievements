import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TypePrep

/- Boundary allocation for the monomial separation theorem of Separation.
Finite estimates adapted from Meredith2328, Goldbach
10ed3398bc0117481174ea2782e043bb1e15d31a, with the private TypePrep
and RoughWindows inputs in place of the original proof environment. -/
namespace MaynardReduction.TypePrep
open Finset Filter TripleBoxes TripleDispersion TripleBDH RoughWindows
open scoped BigOperators Classical
noncomputable section

private lemma prod_le_prod_nonneg {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    exact mul_le_mul (hfg a (Finset.mem_insert_self _ _))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self _ _)).trans (hfg a (Finset.mem_insert_self _ _)))

def subIoc (a b K j : ℕ) : Finset ℕ :=
  Finset.Ioc (a + j * (b - a) / K) (a + (j + 1) * (b - a) / K)

lemma subIoc_subset {a b K j : ℕ} (hK : 1 ≤ K) (hj : j < K) :
    subIoc a b K j ⊆ Finset.Ioc a b := by
  intro n hn
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hn
  have h0 : a ≤ a + j * (b - a) / K := Nat.le_add_right a _
  have hle1 : (j + 1) * (b - a) ≤ K * (b - a) := Nat.mul_le_mul_right (b - a) hj
  have hle2 : (j + 1) * (b - a) / K ≤ b - a :=
    (Nat.div_le_div_right hle1).trans_eq (Nat.mul_div_cancel_left (b - a) (by omega))
  by_cases hab : a ≤ b
  · exact Finset.mem_Ioc.mpr ⟨lt_of_le_of_lt h0 hlo, hhi.trans (by omega)⟩
  · have hba0 : b - a = 0 := Nat.sub_eq_zero_of_le (by omega)
    rw [hba0] at hlo hhi; simp at hlo hhi; omega

lemma biUnion_subIoc {a b K : ℕ} (hab : a ≤ b) (hK : 1 ≤ K) :
    (Finset.range K).biUnion (subIoc a b K) = Finset.Ioc a b := by
  ext n
  simp only [Finset.mem_biUnion, Finset.mem_range, subIoc, Finset.mem_Ioc]
  constructor
  · rintro ⟨j, hj, hlo, hhi⟩
    have h0 : a ≤ a + j * (b - a) / K := Nat.le_add_right a _
    have hle1 : (j + 1) * (b - a) ≤ K * (b - a) := Nat.mul_le_mul_right (b - a) hj
    have hle2 : (j + 1) * (b - a) / K ≤ b - a :=
      (Nat.div_le_div_right hle1).trans_eq (Nat.mul_div_cancel_left (b - a) (by omega))
    exact ⟨lt_of_le_of_lt h0 hlo, hhi.trans (by omega)⟩
  · rintro ⟨hlo, hhi⟩
    let S := (Finset.range K).filter (fun j => a + j * (b - a) / K < n)
    have h0S : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simpa using hlo⟩
    have hSnon : S.Nonempty := ⟨0, h0S⟩
    let j := S.max' hSnon
    have hjS : j ∈ S := Finset.max'_mem S hSnon
    obtain ⟨hjK, hjLt⟩ := Finset.mem_filter.mp hjS
    refine ⟨j, Finset.mem_range.mp hjK, hjLt, ?_⟩
    by_cases hj1 : j + 1 < K
    · by_contra! hgt
      have hmem : j + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj1, hgt⟩
      have hle : j + 1 ≤ j := Finset.le_max' S (j + 1) hmem
      omega
    · have hjEq : j + 1 = K := by have := Finset.mem_range.mp hjK; omega
      rw [hjEq, Nat.mul_div_cancel_left (b - a) (by omega)]
      omega

lemma pairwiseDisjoint_subIoc (a b K : ℕ) :
    Set.PairwiseDisjoint (Finset.range K : Set ℕ) (subIoc a b K) := by
  intro j₁ _ j₂ _ hne
  dsimp [Function.onFun]
  rw [Finset.disjoint_left]
  intro n h1 h2
  obtain ⟨hlo1, hhi1⟩ := Finset.mem_Ioc.mp h1
  obtain ⟨hlo2, hhi2⟩ := Finset.mem_Ioc.mp h2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstep : (j₁ + 1) * (b - a) / K ≤ j₂ * (b - a) / K :=
      Nat.div_le_div_right (Nat.mul_le_mul_right (b - a) hlt)
    omega
  · have hstep : (j₂ + 1) * (b - a) / K ≤ j₁ * (b - a) / K :=
      Nat.div_le_div_right (Nat.mul_le_mul_right (b - a) hgt)
    omega

lemma card_subIoc_le (a b K j : ℕ) (hK : 1 ≤ K) :
    (subIoc a b K j).card ≤ (b - a) / K + 1 := by
  dsimp [subIoc]
  rw [Nat.card_Ioc]
  have h1 : (j + 1) * (b - a) = j * (b - a) + (b - a) := by ring
  rw [h1]
  have hdiv : (j * (b - a) + (b - a)) / K ≤ j * (b - a) / K + (b - a) / K + 1 := by
    have hKpos : 0 < K := by omega
    have hmod1 := Nat.div_add_mod (j * (b - a)) K
    have hmod2 := Nat.div_add_mod (b - a) K
    have hm1 := Nat.mod_lt (j * (b - a)) hKpos
    have hm2 := Nat.mod_lt (b - a) hKpos
    have hlt : j * (b - a) + (b - a) < K * (j * (b - a) / K + (b - a) / K + 2) := by
      nlinarith
    have := Nat.div_lt_of_lt_mul hlt
    omega
  have hsub : a + (j * (b - a) + (b - a)) / K - (a + j * (b - a) / K) =
      (j * (b - a) + (b - a)) / K - j * (b - a) / K := Nat.add_sub_add_left a _ _
  rw [hsub]
  exact Nat.sub_le_of_le_add (by omega)

lemma subIoc_dyadic_ratio_le {N : ℝ} (hN : 1 ≤ N) {K : ℕ} (hK : 1 ≤ K) (j : ℕ)
    {n₁ n₂ : ℕ} (h1 : n₁ ∈ subIoc ⌊N⌋₊ ⌊2 * N⌋₊ K j) (h2 : n₂ ∈ subIoc ⌊N⌋₊ ⌊2 * N⌋₊ K j) :
    (n₁ : ℝ) ≤ (n₂ : ℝ) * (1 + 2 / (K : ℝ)) := by
  let a := ⌊N⌋₊
  let b := ⌊2 * N⌋₊
  have ha1 : 1 ≤ a := Nat.le_floor hN
  have hba : b - a ≤ 2 * a := by
    have hlt : 2 * N < 2 * ((a : ℝ) + 1) := by linarith [Nat.lt_floor_add_one N]
    have hfl : (b : ℝ) < 2 * (a : ℝ) + 2 := (Nat.floor_le (by positivity)).trans_lt (by linarith)
    have hnat : b < 2 * a + 2 := by exact_mod_cast hfl
    omega
  obtain ⟨hlo1, hhi1⟩ := Finset.mem_Ioc.mp h1
  obtain ⟨hlo2, hhi2⟩ := Finset.mem_Ioc.mp h2
  have hcard := card_subIoc_le a b K j hK
  have hhiLo : a + (j + 1) * (b - a) / K - (a + j * (b - a) / K) ≤ (b - a) / K + 1 := by
    simpa [subIoc, Nat.card_Ioc] using hcard
  have hlo1' : a + j * (b - a) / K < n₁ := hlo1
  have hhi1' : n₁ ≤ a + (j + 1) * (b - a) / K := hhi1
  have hlo2' : a + j * (b - a) / K < n₂ := hlo2
  have hdiff : n₁ ≤ n₂ + (b - a) / K := by omega
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hdivR : (((b - a) / K : ℕ) : ℝ) ≤ 2 * (a : ℝ) / (K : ℝ) := by
    have h1' : (((b - a) / K : ℕ) : ℝ) ≤ ((b - a : ℕ) : ℝ) / (K : ℝ) := Nat.cast_div_le
    have h2' : ((b - a : ℕ) : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast hba
    exact h1'.trans (div_le_div_of_nonneg_right h2' hKpos.le)
  have haLeN2 : (a : ℝ) ≤ (n₂ : ℝ) := by
    have : a ≤ n₂ := le_of_lt (lt_of_le_of_lt (Nat.le_add_right a _) hlo2')
    exact_mod_cast this
  have hn1Le : (n₁ : ℝ) ≤ (n₂ : ℝ) + (((b - a) / K : ℕ) : ℝ) := by exact_mod_cast hdiff
  have h2aLe : 2 * (a : ℝ) / (K : ℝ) ≤ (n₂ : ℝ) * (2 / (K : ℝ)) := by
    rw [show (n₂ : ℝ) * (2 / (K : ℝ)) = 2 * (n₂ : ℝ) / (K : ℝ) by ring]
    exact div_le_div_of_nonneg_right (by linarith) hKpos.le
  linarith

lemma subIoc_dyadic_separation_gt {N : ℝ} (hN : 1 ≤ N) {K D : ℕ} (hK : 1 ≤ K) (hD : 2 ≤ D)
    {j₁ j₂ : ℕ} (hsep : j₁ + D ≤ j₂)
    {n₁ n₂ : ℕ} (h1 : n₁ ∈ subIoc ⌊N⌋₊ ⌊2 * N⌋₊ K j₁) (h2 : n₂ ∈ subIoc ⌊N⌋₊ ⌊2 * N⌋₊ K j₂)
    (hj1K : j₁ < K) :
    (n₁ : ℝ) * (1 + ((D - 1 : ℕ) : ℝ) / (3 * (K : ℝ))) < (n₂ : ℝ) := by
  let a := ⌊N⌋₊
  let b := ⌊2 * N⌋₊
  have ha1 : 1 ≤ a := Nat.le_floor hN
  have h2aLeB : 2 * a ≤ b := Nat.le_floor (by
    have := Nat.floor_le (show 0 ≤ N by linarith)
    push_cast; linarith)
  have huGeA : a ≤ b - a := by omega
  have hbLe3a : b ≤ 3 * a := by
    have hlt : 2 * N < 2 * ((a : ℝ) + 1) := by linarith [Nat.lt_floor_add_one N]
    have hfl : (b : ℝ) < 2 * (a : ℝ) + 2 := (Nat.floor_le (by positivity)).trans_lt (by linarith)
    have hnat : b < 2 * a + 2 := by exact_mod_cast hfl
    omega
  obtain ⟨_, hhi1⟩ := Finset.mem_Ioc.mp h1
  obtain ⟨hlo2, _⟩ := Finset.mem_Ioc.mp h2
  have hn1LeB : n₁ ≤ b := (Finset.mem_Ioc.mp (subIoc_subset hK hj1K h1)).2
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have h1R : (n₁ : ℝ) ≤ (a : ℝ) + ((j₁ + 1 : ℕ) : ℝ) * ((b - a : ℕ) : ℝ) / (K : ℝ) := by
    have hle : (n₁ : ℝ) ≤ (a : ℝ) + (((j₁ + 1) * (b - a) / K : ℕ) : ℝ) := by exact_mod_cast hhi1
    have hdiv : (((j₁ + 1) * (b - a) / K : ℕ) : ℝ) ≤ (((j₁ + 1) * (b - a) : ℕ) : ℝ) / (K : ℝ) := Nat.cast_div_le
    push_cast at hdiv ⊢
    linarith
  have h2R : (a : ℝ) + (j₂ : ℝ) * ((b - a : ℕ) : ℝ) / (K : ℝ) < (n₂ : ℝ) := by
    have hge : (a : ℝ) + ((j₂ * (b - a) / K : ℕ) : ℝ) + 1 ≤ (n₂ : ℝ) := by exact_mod_cast hlo2
    have hmod : j₂ * (b - a) < K * (j₂ * (b - a) / K + 1) := by
      have := Nat.div_add_mod (j₂ * (b - a)) K
      have := Nat.mod_lt (j₂ * (b - a)) (by omega : 0 < K)
      nlinarith
    have hmodR : (j₂ : ℝ) * ((b - a : ℕ) : ℝ) < (K : ℝ) * (((j₂ * (b - a) / K : ℕ) : ℝ) + 1) := by
      exact_mod_cast hmod
    have hdivLt : (j₂ : ℝ) * ((b - a : ℕ) : ℝ) / (K : ℝ) < ((j₂ * (b - a) / K : ℕ) : ℝ) + 1 :=
      (div_lt_iff₀' hKpos).mpr hmodR
    linarith
  have hsepR : ((D - 1 : ℕ) : ℝ) ≤ (j₂ : ℝ) - ((j₁ + 1 : ℕ) : ℝ) := by
    have : j₁ + 1 + (D - 1) ≤ j₂ := by omega
    have hR : ((j₁ + 1 : ℕ) : ℝ) + ((D - 1 : ℕ) : ℝ) ≤ (j₂ : ℝ) := by exact_mod_cast this
    linarith
  have hdiffGt : ((D - 1 : ℕ) : ℝ) * ((b - a : ℕ) : ℝ) / (K : ℝ) < (n₂ : ℝ) - (n₁ : ℝ) := by
    have hmul : ((D - 1 : ℕ) : ℝ) * ((b - a : ℕ) : ℝ) / (K : ℝ) ≤
        ((j₂ : ℝ) - ((j₁ + 1 : ℕ) : ℝ)) * ((b - a : ℕ) : ℝ) / (K : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsepR (Nat.cast_nonneg _)) hKpos.le
    have hEq : ((j₂ : ℝ) - ((j₁ + 1 : ℕ) : ℝ)) * ((b - a : ℕ) : ℝ) / (K : ℝ) =
        (j₂ : ℝ) * ((b - a : ℕ) : ℝ) / (K : ℝ) - ((j₁ + 1 : ℕ) : ℝ) * ((b - a : ℕ) : ℝ) / (K : ℝ) := by ring
    linarith
  have hn1Le3a : (n₁ : ℝ) ≤ 3 * (a : ℝ) := by exact_mod_cast (hn1LeB.trans hbLe3a)
  have huGeAR : (a : ℝ) ≤ ((b - a : ℕ) : ℝ) := by exact_mod_cast huGeA
  have hterm : (n₁ : ℝ) * (((D - 1 : ℕ) : ℝ) / (3 * (K : ℝ))) ≤
      ((D - 1 : ℕ) : ℝ) * ((b - a : ℕ) : ℝ) / (K : ℝ) := by
    calc
      (n₁ : ℝ) * (((D - 1 : ℕ) : ℝ) / (3 * (K : ℝ)))
          ≤ (3 * (a : ℝ)) * (((D - 1 : ℕ) : ℝ) / (3 * (K : ℝ))) :=
        mul_le_mul_of_nonneg_right hn1Le3a (by positivity)
      _ = ((D - 1 : ℕ) : ℝ) * (a : ℝ) / (K : ℝ) := by field_simp [hKpos.ne']
      _ ≤ ((D - 1 : ℕ) : ℝ) * ((b - a : ℕ) : ℝ) / (K : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left huGeAR (Nat.cast_nonneg _)) hKpos.le
  linarith

structure MonomialConstraint (r : ℕ) where
  exp : Fin r → ℝ
  bound : ℝ
  isStrict : Bool
  pivot : Fin r
  pivot_ne : exp pivot ≠ 0

def MonomialConstraint.holds {r : ℕ} (c : MonomialConstraint r) (n : Fin r → ℕ) : Prop :=
  if c.isStrict then (∏ i : Fin r, (n i : ℝ) ^ (c.exp i)) < c.bound
  else (∏ i : Fin r, (n i : ℝ) ^ (c.exp i)) ≤ c.bound

def MonomialConstraint.sepWidth {r : ℕ} (c : MonomialConstraint r) : ℕ :=
  ⌈12 * (∑ i : Fin r, |c.exp i|) / |c.exp c.pivot|⌉₊ + 4

def subBox {r : ℕ} (N : Fin r → ℝ) (K : ℕ) (j : Fin r → ℕ) : Finset (Fin r → ℕ) :=
  Fintype.piFinset fun i => subIoc ⌊N i⌋₊ ⌊2 * N i⌋₊ K (j i)

def dyadicBox {r : ℕ} (N : Fin r → ℝ) : Finset (Fin r → ℕ) :=
  Fintype.piFinset fun i => dyadicIoc (N i)

lemma biUnion_subBox {r : ℕ} {N : Fin r → ℝ} (hN : ∀ i, 1 ≤ N i) {K : ℕ} (hK : 1 ≤ K) :
    (Fintype.piFinset fun _ : Fin r => Finset.range K).biUnion (subBox N K) = dyadicBox N := by
  ext n
  simp only [Finset.mem_biUnion, Fintype.mem_piFinset, subBox, dyadicBox, dyadicIoc]
  constructor
  · rintro ⟨j, hj, hn⟩ i
    exact subIoc_subset hK (Finset.mem_range.mp (hj i)) (hn i)
  · intro hn
    have hEx : ∀ i : Fin r, ∃ ji ∈ Finset.range K, n i ∈ subIoc ⌊N i⌋₊ ⌊2 * N i⌋₊ K ji := by
      intro i
      have hab : ⌊N i⌋₊ ≤ ⌊2 * N i⌋₊ := Nat.floor_mono (by linarith [hN i])
      have hmem : n i ∈ (Finset.range K).biUnion (subIoc ⌊N i⌋₊ ⌊2 * N i⌋₊ K) := by
        rw [biUnion_subIoc hab hK]; exact hn i
      exact Finset.mem_biUnion.mp hmem
    choose j hj using hEx
    exact ⟨j, fun i => (hj i).1, fun i => (hj i).2⟩

lemma pairwiseDisjoint_subBox {r : ℕ} (N : Fin r → ℝ) (K : ℕ) :
    Set.PairwiseDisjoint (Fintype.piFinset fun _ : Fin r => Finset.range K : Set (Fin r → ℕ))
      (subBox N K) := by
  intro j₁ h1 j₂ h2 hne
  dsimp [Function.onFun]
  rw [Finset.disjoint_left]
  intro n hn1 hn2
  have hEx : ∃ i : Fin r, j₁ i ≠ j₂ i := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨i, hi⟩ := hEx
  have hdisj := pairwiseDisjoint_subIoc ⌊N i⌋₊ ⌊2 * N i⌋₊ K
    (Fintype.mem_piFinset.mp h1 i) (Fintype.mem_piFinset.mp h2 i) hi
  exact Finset.disjoint_left.mp hdisj (Fintype.mem_piFinset.mp hn1 i) (Fintype.mem_piFinset.mp hn2 i)

private lemma exp_half_le_one_add {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp (t / 2) ≤ 1 + t := by
  have h1 : Real.exp (t / 2) ≤ 1 / (1 - t / 2) := by
    have hpos : 0 < 1 - t / 2 := by linarith
    have he := Real.add_one_le_exp (-(t / 2))
    rw [Real.exp_neg] at he
    have hinv := inv_anti₀ hpos (by linarith : 1 - t / 2 ≤ (Real.exp (t / 2))⁻¹)
    rwa [inv_inv, ← one_div] at hinv
  have h2 : 1 / (1 - t / 2) ≤ 1 + t := by
    rw [div_le_iff₀ (by linarith : 0 < 1 - t / 2)]
    nlinarith
  exact h1.trans h2

set_option maxHeartbeats 2000000 in
private lemma monomial_strict_sep {r : ℕ} (c : MonomialConstraint r) {N : Fin r → ℝ}
    (hN : ∀ i, 1 ≤ N i) {K : ℕ} (hK : 2 * c.sepWidth ≤ K)
    {j₁ j₂ : Fin r → ℕ}
    (hAgree : ∀ i, i ≠ c.pivot → j₁ i = j₂ i)
    (hj1K : ∀ i, j₁ i < K)
    (hSep : j₁ c.pivot + c.sepWidth ≤ j₂ c.pivot)
    {n₁ n₂ : Fin r → ℕ} (hn1 : n₁ ∈ subBox N K j₁) (hn2 : n₂ ∈ subBox N K j₂) :
    (0 < c.exp c.pivot → (∏ i : Fin r, (n₁ i : ℝ) ^ (c.exp i)) < ∏ i : Fin r, (n₂ i : ℝ) ^ (c.exp i)) ∧
    (c.exp c.pivot < 0 → (∏ i : Fin r, (n₂ i : ℝ) ^ (c.exp i)) < ∏ i : Fin r, (n₁ i : ℝ) ^ (c.exp i)) := by
  have hK1 : 1 ≤ K := by dsimp [MonomialConstraint.sepWidth] at hK; omega
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  have hn1Pos : ∀ i, (0 : ℝ) < (n₁ i : ℝ) := fun i => by
    have hmem := subIoc_subset hK1 (hj1K i) (Fintype.mem_piFinset.mp hn1 i)
    have h1 : 1 ≤ ⌊N i⌋₊ := Nat.le_floor (hN i)
    have hlt := (Finset.mem_Ioc.mp hmem).1
    exact_mod_cast (show 0 < n₁ i by omega)
  have hn2Pos : ∀ i, (0 : ℝ) < (n₂ i : ℝ) := fun i => by
    have hmem := Fintype.mem_piFinset.mp hn2 i
    have h1 : 1 ≤ ⌊N i⌋₊ := Nat.le_floor (hN i)
    have hlt := (Finset.mem_Ioc.mp hmem).1
    have h0 : ⌊N i⌋₊ ≤ ⌊N i⌋₊ + j₂ i * (⌊2 * N i⌋₊ - ⌊N i⌋₊) / K := Nat.le_add_right _ _
    exact_mod_cast (show 0 < n₂ i by omega)
  have hOff : ∀ i, i ≠ c.pivot →
      -(2 * |c.exp i| / (K : ℝ)) ≤ c.exp i * Real.log ((n₂ i : ℝ) / (n₁ i : ℝ)) ∧
      c.exp i * Real.log ((n₂ i : ℝ) / (n₁ i : ℝ)) ≤ 2 * |c.exp i| / (K : ℝ) := by
    intro i hi
    have hm1 : n₁ i ∈ subIoc ⌊N i⌋₊ ⌊2 * N i⌋₊ K (j₁ i) := Fintype.mem_piFinset.mp hn1 i
    have hm2 : n₂ i ∈ subIoc ⌊N i⌋₊ ⌊2 * N i⌋₊ K (j₁ i) := by
      rw [hAgree i hi]; exact Fintype.mem_piFinset.mp hn2 i
    have hr1 := subIoc_dyadic_ratio_le (hN i) hK1 (j₁ i) hm2 hm1
    have hr2 := subIoc_dyadic_ratio_le (hN i) hK1 (j₁ i) hm1 hm2
    have hlog1 : Real.log ((n₂ i : ℝ) / (n₁ i : ℝ)) ≤ 2 / (K : ℝ) := by
      have hdiv : (n₂ i : ℝ) / (n₁ i : ℝ) ≤ 1 + 2 / (K : ℝ) := (div_le_iff₀ (hn1Pos i)).mpr (by linarith)
      have hle := Real.log_le_log (div_pos (hn2Pos i) (hn1Pos i)) hdiv
      have h2 := Real.log_le_sub_one_of_pos (show 0 < 1 + 2 / (K : ℝ) by positivity)
      linarith
    have hlog2 : -(2 / (K : ℝ)) ≤ Real.log ((n₂ i : ℝ) / (n₁ i : ℝ)) := by
      have hdiv : (n₁ i : ℝ) / (n₂ i : ℝ) ≤ 1 + 2 / (K : ℝ) := (div_le_iff₀ (hn2Pos i)).mpr (by linarith)
      have hle := Real.log_le_log (div_pos (hn1Pos i) (hn2Pos i)) hdiv
      have h2 := Real.log_le_sub_one_of_pos (show 0 < 1 + 2 / (K : ℝ) by positivity)
      rw [Real.log_div (hn1Pos i).ne' (hn2Pos i).ne'] at hle
      rw [Real.log_div (hn2Pos i).ne' (hn1Pos i).ne']
      linarith
    have habs : |Real.log ((n₂ i : ℝ) / (n₁ i : ℝ))| ≤ 2 / (K : ℝ) := abs_le.mpr ⟨hlog2, hlog1⟩
    have hmul : |c.exp i * Real.log ((n₂ i : ℝ) / (n₁ i : ℝ))| ≤ 2 * |c.exp i| / (K : ℝ) := by
      rw [abs_mul]
      calc
        |c.exp i| * |Real.log ((n₂ i : ℝ) / (n₁ i : ℝ))| ≤ |c.exp i| * (2 / (K : ℝ)) :=
          mul_le_mul_of_nonneg_left habs (abs_nonneg _)
        _ = 2 * |c.exp i| / (K : ℝ) := by ring
    exact abs_le.mp hmul
  let D := c.sepWidth
  have hD2 : 2 ≤ D := by dsimp [D, MonomialConstraint.sepWidth]; omega
  have hPivotGt : ((D - 1 : ℕ) : ℝ) / (6 * (K : ℝ)) < Real.log ((n₂ c.pivot : ℝ) / (n₁ c.pivot : ℝ)) := by
    have hsep := subIoc_dyadic_separation_gt (hN c.pivot) hK1 hD2 hSep
      (Fintype.mem_piFinset.mp hn1 c.pivot) (Fintype.mem_piFinset.mp hn2 c.pivot) (hj1K c.pivot)
    have hdivGt : 1 + ((D - 1 : ℕ) : ℝ) / (3 * (K : ℝ)) < (n₂ c.pivot : ℝ) / (n₁ c.pivot : ℝ) :=
      (lt_div_iff₀ (hn1Pos c.pivot)).mpr (by linarith)
    have ht1 : ((D - 1 : ℕ) : ℝ) / (3 * (K : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : D - 1 ≤ 3 * K := by omega
      exact_mod_cast this
    have hexp := exp_half_le_one_add (by positivity) ht1
    have hltExp : Real.exp (((D - 1 : ℕ) : ℝ) / (6 * (K : ℝ))) < (n₂ c.pivot : ℝ) / (n₁ c.pivot : ℝ) := by
      have hEq : ((D - 1 : ℕ) : ℝ) / (3 * (K : ℝ)) / 2 = ((D - 1 : ℕ) : ℝ) / (6 * (K : ℝ)) := by ring
      rw [hEq] at hexp
      exact lt_of_le_of_lt hexp hdivGt
    have hlogLt := Real.log_lt_log (Real.exp_pos _) hltExp
    rwa [Real.log_exp] at hlogLt
  let S : ℝ := ∑ i : Fin r, |c.exp i|
  have hPivotDom : 2 * S / (K : ℝ) ≤ |c.exp c.pivot| * (((D - 1 : ℕ) : ℝ) / (6 * (K : ℝ))) := by
    have hpPos : 0 < |c.exp c.pivot| := abs_pos.mpr c.pivot_ne
    have hDge : 12 * S / |c.exp c.pivot| ≤ ((D - 1 : ℕ) : ℝ) := by
      have h1 : 12 * S / |c.exp c.pivot| ≤ (⌈12 * S / |c.exp c.pivot|⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈12 * S / |c.exp c.pivot|⌉₊ : ℝ) ≤ ((D - 1 : ℕ) : ℝ) := by
        have : ⌈12 * S / |c.exp c.pivot|⌉₊ ≤ D - 1 := by dsimp [D, MonomialConstraint.sepWidth, S]; omega
        exact_mod_cast this
      exact h1.trans h2
    have hmul := mul_le_mul_of_nonneg_left hDge hpPos.le
    rw [mul_div_cancel₀ _ hpPos.ne'] at hmul
    have hdiv := div_le_div_of_nonneg_right hmul (show (0 : ℝ) ≤ 6 * (K : ℝ) by positivity)
    have hL : 12 * S / (6 * (K : ℝ)) = 2 * S / (K : ℝ) := by field_simp [hKpos.ne']; ring
    have hR : |c.exp c.pivot| * ((D - 1 : ℕ) : ℝ) / (6 * (K : ℝ)) =
        |c.exp c.pivot| * (((D - 1 : ℕ) : ℝ) / (6 * (K : ℝ))) := by ring
    linarith
  have hSumOffLe : (∑ i ∈ Finset.univ.erase c.pivot, 2 * |c.exp i| / (K : ℝ)) ≤ 2 * S / (K : ℝ) := by
    have h1 : (∑ i ∈ Finset.univ.erase c.pivot, 2 * |c.exp i| / (K : ℝ)) =
        (2 / (K : ℝ)) * ∑ i ∈ Finset.univ.erase c.pivot, |c.exp i| := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [h1]
    have hsub : (∑ i ∈ Finset.univ.erase c.pivot, |c.exp i|) ≤ S :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => abs_nonneg _)
    calc
      (2 / (K : ℝ)) * ∑ i ∈ Finset.univ.erase c.pivot, |c.exp i|
          ≤ (2 / (K : ℝ)) * S := mul_le_mul_of_nonneg_left hsub (by positivity)
      _ = 2 * S / (K : ℝ) := by ring
  have hLogRatio : Real.log ((∏ i : Fin r, (n₂ i : ℝ) ^ (c.exp i)) / (∏ i : Fin r, (n₁ i : ℝ) ^ (c.exp i))) =
      ∑ i : Fin r, c.exp i * Real.log ((n₂ i : ℝ) / (n₁ i : ℝ)) := by
    have hProdDiv : (∏ i : Fin r, (n₂ i : ℝ) ^ (c.exp i)) / (∏ i : Fin r, (n₁ i : ℝ) ^ (c.exp i)) =
        ∏ i : Fin r, ((n₂ i : ℝ) / (n₁ i : ℝ)) ^ (c.exp i) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun i _ => (Real.div_rpow (hn2Pos i).le (hn1Pos i).le (c.exp i)).symm
    rw [hProdDiv, Real.log_prod (fun i _ => (Real.rpow_pos_of_pos (div_pos (hn2Pos i) (hn1Pos i)) _).ne')]
    refine Finset.sum_congr rfl fun i _ => Real.log_rpow (div_pos (hn2Pos i) (hn1Pos i)) _
  have hProdPos1 : 0 < ∏ i : Fin r, (n₁ i : ℝ) ^ (c.exp i) :=
    Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hn1Pos i) _
  have hProdPos2 : 0 < ∏ i : Fin r, (n₂ i : ℝ) ^ (c.exp i) :=
    Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hn2Pos i) _
  constructor
  · intro hpos
    have hsumPos : 0 < ∑ i : Fin r, c.exp i * Real.log ((n₂ i : ℝ) / (n₁ i : ℝ)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c.pivot)]
      have h1 : c.exp c.pivot * (((D - 1 : ℕ) : ℝ) / (6 * (K : ℝ))) <
          c.exp c.pivot * Real.log ((n₂ c.pivot : ℝ) / (n₁ c.pivot : ℝ)) :=
        mul_lt_mul_of_pos_left hPivotGt hpos
      have h2 : -(2 * S / (K : ℝ)) ≤ ∑ i ∈ Finset.univ.erase c.pivot, c.exp i * Real.log ((n₂ i : ℝ) / (n₁ i : ℝ)) := by
        have hlo : (∑ i ∈ Finset.univ.erase c.pivot, -(2 * |c.exp i| / (K : ℝ))) ≤
            ∑ i ∈ Finset.univ.erase c.pivot, c.exp i * Real.log ((n₂ i : ℝ) / (n₁ i : ℝ)) :=
          Finset.sum_le_sum fun i hi => (hOff i (Finset.ne_of_mem_erase hi)).1
        rw [Finset.sum_neg_distrib] at hlo
        linarith [hSumOffLe, hlo]
      rw [abs_of_pos hpos] at hPivotDom
      linarith
    rw [← hLogRatio] at hsumPos
    have hgt1 : 1 < (∏ i : Fin r, (n₂ i : ℝ) ^ (c.exp i)) / (∏ i : Fin r, (n₁ i : ℝ) ^ (c.exp i)) := by
      have := Real.exp_lt_exp.mpr hsumPos
      rwa [Real.exp_zero, Real.exp_log (div_pos hProdPos2 hProdPos1)] at this
    exact (one_lt_div hProdPos1).mp hgt1
  · intro hneg
    have hsumNeg : ∑ i : Fin r, c.exp i * Real.log ((n₂ i : ℝ) / (n₁ i : ℝ)) < 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c.pivot)]
      have h1 : c.exp c.pivot * Real.log ((n₂ c.pivot : ℝ) / (n₁ c.pivot : ℝ)) <
          c.exp c.pivot * (((D - 1 : ℕ) : ℝ) / (6 * (K : ℝ))) :=
        mul_lt_mul_of_neg_left hPivotGt hneg
      have h2 : (∑ i ∈ Finset.univ.erase c.pivot, c.exp i * Real.log ((n₂ i : ℝ) / (n₁ i : ℝ))) ≤ 2 * S / (K : ℝ) :=
        (Finset.sum_le_sum fun i hi => (hOff i (Finset.ne_of_mem_erase hi)).2).trans hSumOffLe
      rw [abs_of_neg hneg, neg_mul] at hPivotDom
      linarith
    rw [← hLogRatio] at hsumNeg
    have hlt1 : (∏ i : Fin r, (n₂ i : ℝ) ^ (c.exp i)) / (∏ i : Fin r, (n₁ i : ℝ) ^ (c.exp i)) < 1 := by
      have := Real.exp_lt_exp.mpr hsumNeg
      rwa [Real.exp_zero, Real.exp_log (div_pos hProdPos2 hProdPos1)] at this
    exact (div_lt_one hProdPos1).mp hlt1

def isBoundaryBox {r : ℕ} (N : Fin r → ℝ) (K : ℕ) (c : MonomialConstraint r) (j : Fin r → ℕ) : Prop :=
  (∃ n ∈ subBox N K j, c.holds n) ∧ (∃ n ∈ subBox N K j, ¬ c.holds n)

set_option maxHeartbeats 2000000 in
lemma card_biUnion_boundary_boxes_single {r : ℕ} (c : MonomialConstraint r)
    {N : Fin r → ℝ} (hN : ∀ i, 1 ≤ N i) {K : ℕ} (hK : 2 * c.sepWidth ≤ K)
    (hPivotLen : (K : ℝ) ≤ N c.pivot) :
    ((((Fintype.piFinset fun _ : Fin r => Finset.range K).filter (isBoundaryBox N K c)).biUnion
      (subBox N K)).card : ℝ) ≤
      3 * (2 : ℝ) ^ r * (c.sepWidth : ℝ) * (∏ i : Fin r, N i) / (K : ℝ) := by
  have hK1 : 1 ≤ K := by dsimp [MonomialConstraint.sepWidth] at hK; omega
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  let Grid := Fintype.piFinset fun _ : Fin r => Finset.range K
  let B := Grid.filter (isBoundaryBox N K c)
  let U := B.biUnion (subBox N K)

  let off : (Fin r → ℕ) → (Fin r → ℕ) := fun n => Function.update n c.pivot 0
  let OffBox := Fintype.piFinset fun i : Fin r => if i = c.pivot then ({0} : Finset ℕ) else dyadicIoc (N i)
  have hMap : ∀ n ∈ U, off n ∈ OffBox := by
    intro n hn
    obtain ⟨j, hjB, hnj⟩ := Finset.mem_biUnion.mp hn
    have hjG := (Finset.mem_filter.mp hjB).1
    refine Fintype.mem_piFinset.mpr fun i => ?_
    dsimp [off]
    by_cases hi : i = c.pivot
    · subst hi; simp
    · simp only [hi, ite_false, Function.update_of_ne hi]
      exact subIoc_subset hK1 (Finset.mem_range.mp (Fintype.mem_piFinset.mp hjG i))
        (Fintype.mem_piFinset.mp hnj i)

  have hOffCard : (OffBox.card : ℝ) ≤ ∏ i ∈ Finset.univ.erase c.pivot, (2 * N i) := by
    dsimp [OffBox]
    rw [Fintype.card_piFinset, Nat.cast_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ c.pivot)]
    simp only [ite_true, Finset.card_singleton, Nat.cast_one, one_mul]
    refine prod_le_prod_nonneg (fun _ _ => Nat.cast_nonneg _) fun i hi => ?_
    have hne := Finset.ne_of_mem_erase hi
    simp only [hne, ite_false]
    have hle : (dyadicIoc (N i)).card ≤ ⌊2 * N i⌋₊ := by
      dsimp [dyadicIoc]; simp [Nat.card_Ioc]
    exact (Nat.cast_le.mpr hle).trans (Nat.floor_le (by linarith [hN i]))

  have hFibCard : ∀ b ∈ OffBox, ((U.filter (fun n => off n = b)).card : ℝ) ≤
      (c.sepWidth : ℝ) * (3 * N c.pivot / (K : ℝ)) := by
    intro b _
    let F := U.filter (fun n => off n = b)
    by_cases hF : F.Nonempty
    ·
      have hExJ : ∀ n ∈ F, ∃ j ∈ B, n ∈ subBox N K j := fun n hn =>
        Finset.mem_biUnion.mp (Finset.mem_filter.mp hn).1

      obtain ⟨nstar, hnstarF⟩ := hF
      obtain ⟨jstar, hjstarB, hnstarBox⟩ := hExJ nstar hnstarF
      have hOffAgree : ∀ j ∈ B, (∃ n ∈ F, n ∈ subBox N K j) → ∀ i, i ≠ c.pivot → j i = jstar i := by
        intro j hjB ⟨n, hnF, hnBox⟩ i hi
        have hEqCoord : n i = nstar i := by
          have e1 : off n i = n i := Function.update_of_ne hi 0 n
          have e2 : off nstar i = nstar i := Function.update_of_ne hi 0 nstar
          rw [← e1, ← e2, (Finset.mem_filter.mp hnF).2, (Finset.mem_filter.mp hnstarF).2]
        have hjK : j i ∈ Finset.range K := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hjB).1 i
        have hjstarK : jstar i ∈ Finset.range K := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hjstarB).1 i
        by_contra hne
        have hdisj := pairwiseDisjoint_subIoc ⌊N i⌋₊ ⌊2 * N i⌋₊ K hjK hjstarK hne
        have hm1 : n i ∈ subIoc ⌊N i⌋₊ ⌊2 * N i⌋₊ K (j i) := Fintype.mem_piFinset.mp hnBox i
        have hm2 : n i ∈ subIoc ⌊N i⌋₊ ⌊2 * N i⌋₊ K (jstar i) := hEqCoord ▸ Fintype.mem_piFinset.mp hnstarBox i
        exact Finset.disjoint_left.mp hdisj hm1 hm2

      let B_b := B.filter (fun j => ∃ n ∈ F, n ∈ subBox N K j)
      let T := B_b.image (fun j => j c.pivot)
      have hjstarBb : jstar ∈ B_b := Finset.mem_filter.mpr ⟨hjstarB, ⟨nstar, hnstarF, hnstarBox⟩⟩
      have hTnon : T.Nonempty := ⟨jstar c.pivot, Finset.mem_image_of_mem _ hjstarBb⟩
      let t₀ := T.min' hTnon
      have ht0T : t₀ ∈ T := Finset.min'_mem T hTnon
      obtain ⟨j₀, hj0Bb, hj0Eq⟩ := Finset.mem_image.mp ht0T
      have hTsub : T ⊆ Finset.Ico t₀ (t₀ + c.sepWidth) := by
        intro t ht
        have htGe : t₀ ≤ t := Finset.min'_le T t ht
        refine Finset.mem_Ico.mpr ⟨htGe, ?_⟩
        by_contra! hSep
        obtain ⟨j₁, hj1Bb, hj1Eq⟩ := Finset.mem_image.mp ht
        have hj0B := (Finset.mem_filter.mp hj0Bb).1
        have hj1B := (Finset.mem_filter.mp hj1Bb).1
        have hAgree : ∀ i, i ≠ c.pivot → j₀ i = j₁ i := fun i hi =>
          (hOffAgree j₀ hj0B (Finset.mem_filter.mp hj0Bb).2 i hi).trans
            (hOffAgree j₁ hj1B (Finset.mem_filter.mp hj1Bb).2 i hi).symm
        have hj0K : ∀ i, j₀ i < K := fun i =>
          Finset.mem_range.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hj0B).1 i)
        have hSepJ : j₀ c.pivot + c.sepWidth ≤ j₁ c.pivot := by omega
        have hBd0 := (Finset.mem_filter.mp hj0B).2
        have hBd1 := (Finset.mem_filter.mp hj1B).2
        rcases lt_or_gt_of_ne c.pivot_ne with hneg | hpos
        · obtain ⟨n₀, hn0, hHolds0⟩ := hBd0.1
          obtain ⟨n₁, hn1, hFails1⟩ := hBd1.2
          have hlt := (monomial_strict_sep c hN hK hAgree hj0K hSepJ hn0 hn1).2 hneg
          dsimp [MonomialConstraint.holds] at hHolds0 hFails1
          cases hc : c.isStrict <;> simp only [hc, Bool.false_eq_true, ite_true, ite_false] at hHolds0 hFails1 <;> linarith
        · obtain ⟨n₀, hn0, hFails0⟩ := hBd0.2
          obtain ⟨n₁, hn1, hHolds1⟩ := hBd1.1
          have hlt := (monomial_strict_sep c hN hK hAgree hj0K hSepJ hn0 hn1).1 hpos
          dsimp [MonomialConstraint.holds] at hHolds1 hFails0
          cases hc : c.isStrict <;> simp only [hc, Bool.false_eq_true, ite_true, ite_false] at hHolds1 hFails0 <;> linarith

      have hInj : Set.InjOn (fun n : Fin r → ℕ => n c.pivot) (F : Set (Fin r → ℕ)) := by
        intro n₁ h1 n₂ h2 heq
        funext i
        by_cases hi : i = c.pivot
        · subst hi; exact heq
        · have e1 : off n₁ i = n₁ i := Function.update_of_ne hi 0 n₁
          have e2 : off n₂ i = n₂ i := Function.update_of_ne hi 0 n₂
          rw [← e1, ← e2, (Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
      have hImgSub : F.image (fun n => n c.pivot) ⊆
          (Finset.Ico t₀ (t₀ + c.sepWidth)).biUnion (subIoc ⌊N c.pivot⌋₊ ⌊2 * N c.pivot⌋₊ K) := by
        intro x hx
        obtain ⟨n, hnF, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨j, hjB, hnj⟩ := hExJ n hnF
        have hjBb : j ∈ B_b := Finset.mem_filter.mpr ⟨hjB, ⟨n, hnF, hnj⟩⟩
        exact Finset.mem_biUnion.mpr ⟨j c.pivot, hTsub (Finset.mem_image_of_mem _ hjBb),
          Fintype.mem_piFinset.mp hnj c.pivot⟩
      have hCardSub : ∀ t : ℕ, ((subIoc ⌊N c.pivot⌋₊ ⌊2 * N c.pivot⌋₊ K t).card : ℝ) ≤
          3 * N c.pivot / (K : ℝ) := by
        intro t
        have h1 : (subIoc ⌊N c.pivot⌋₊ ⌊2 * N c.pivot⌋₊ K t).card ≤
            (⌊2 * N c.pivot⌋₊ - ⌊N c.pivot⌋₊) / K + 1 := card_subIoc_le _ _ K t hK1
        have h2 : (((⌊2 * N c.pivot⌋₊ - ⌊N c.pivot⌋₊) / K : ℕ) : ℝ) ≤ 2 * N c.pivot / (K : ℝ) := by
          have hdiv : (((⌊2 * N c.pivot⌋₊ - ⌊N c.pivot⌋₊) / K : ℕ) : ℝ) ≤
              ((⌊2 * N c.pivot⌋₊ - ⌊N c.pivot⌋₊ : ℕ) : ℝ) / (K : ℝ) := Nat.cast_div_le
          have hle : ((⌊2 * N c.pivot⌋₊ - ⌊N c.pivot⌋₊ : ℕ) : ℝ) ≤ 2 * N c.pivot := by
            have : ⌊2 * N c.pivot⌋₊ - ⌊N c.pivot⌋₊ ≤ ⌊2 * N c.pivot⌋₊ := Nat.sub_le _ _
            exact (Nat.cast_le.mpr this).trans (Nat.floor_le (by linarith [hN c.pivot]))
          exact hdiv.trans (div_le_div_of_nonneg_right hle hKpos.le)
        have h1Le : (1 : ℝ) ≤ N c.pivot / (K : ℝ) := (one_le_div hKpos).mpr hPivotLen
        have h1R : ((subIoc ⌊N c.pivot⌋₊ ⌊2 * N c.pivot⌋₊ K t).card : ℝ) ≤
            (((⌊2 * N c.pivot⌋₊ - ⌊N c.pivot⌋₊) / K : ℕ) : ℝ) + 1 := by exact_mod_cast h1
        linarith [show 2 * N c.pivot / (K : ℝ) + N c.pivot / (K : ℝ) = 3 * N c.pivot / (K : ℝ) by ring]
      calc
        (F.card : ℝ) = ((F.image (fun n => n c.pivot)).card : ℝ) := by
          rw [Finset.card_image_of_injOn hInj]
        _ ≤ (((Finset.Ico t₀ (t₀ + c.sepWidth)).biUnion
              (subIoc ⌊N c.pivot⌋₊ ⌊2 * N c.pivot⌋₊ K)).card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card hImgSub)
        _ ≤ ∑ t ∈ Finset.Ico t₀ (t₀ + c.sepWidth),
              ((subIoc ⌊N c.pivot⌋₊ ⌊2 * N c.pivot⌋₊ K t).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ _t ∈ Finset.Ico t₀ (t₀ + c.sepWidth), (3 * N c.pivot / (K : ℝ)) :=
          Finset.sum_le_sum fun t _ => hCardSub t
        _ = (c.sepWidth : ℝ) * (3 * N c.pivot / (K : ℝ)) := by simp [Nat.card_Ico]
    · change (F.card : ℝ) ≤ _
      rw [Finset.not_nonempty_iff_eq_empty.mp hF]; simp
      have hNp : 0 ≤ N c.pivot := by linarith [hN c.pivot]
      positivity
  have hOffProd : (∏ i ∈ Finset.univ.erase c.pivot, (2 * N i)) * (3 * N c.pivot / (K : ℝ)) ≤
      3 * (2 : ℝ) ^ r * (∏ i : Fin r, N i) / (K : ℝ) := by
    have h1 : (∏ i ∈ Finset.univ.erase c.pivot, (2 * N i)) =
        (2 : ℝ) ^ (r - 1) * ∏ i ∈ Finset.univ.erase c.pivot, N i := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ c.pivot),
        Finset.card_fin]
    have h2 : (∏ i ∈ Finset.univ.erase c.pivot, N i) * N c.pivot = ∏ i : Fin r, N i := by
      rw [mul_comm, Finset.mul_prod_erase _ _ (Finset.mem_univ c.pivot)]
    have h2pow : (2 : ℝ) ^ (r - 1) ≤ (2 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) (Nat.sub_le r 1)
    have hNprodNn : 0 ≤ ∏ i : Fin r, N i := Finset.prod_nonneg fun i _ => by linarith [hN i]
    rw [h1]
    calc
      (2 : ℝ) ^ (r - 1) * (∏ i ∈ Finset.univ.erase c.pivot, N i) * (3 * N c.pivot / (K : ℝ))
          = 3 * (2 : ℝ) ^ (r - 1) * ((∏ i ∈ Finset.univ.erase c.pivot, N i) * N c.pivot) / (K : ℝ) := by ring
      _ = 3 * (2 : ℝ) ^ (r - 1) * (∏ i : Fin r, N i) / (K : ℝ) := by rw [h2]
      _ ≤ 3 * (2 : ℝ) ^ r * (∏ i : Fin r, N i) / (K : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ hKpos.le
        exact mul_le_mul_of_nonneg_right (by linarith) hNprodNn
  calc
    (U.card : ℝ) = ∑ b ∈ OffBox, ((U.filter (fun n => off n = b)).card : ℝ) := by
      exact_mod_cast Finset.card_eq_sum_card_fiberwise hMap
    _ ≤ ∑ _b ∈ OffBox, ((c.sepWidth : ℝ) * (3 * N c.pivot / (K : ℝ))) := Finset.sum_le_sum hFibCard
    _ = (OffBox.card : ℝ) * ((c.sepWidth : ℝ) * (3 * N c.pivot / (K : ℝ))) := by simp
    _ ≤ (∏ i ∈ Finset.univ.erase c.pivot, (2 * N i)) * ((c.sepWidth : ℝ) * (3 * N c.pivot / (K : ℝ))) := by
      have hNp : 0 ≤ N c.pivot := by linarith [hN c.pivot]
      exact mul_le_mul_of_nonneg_right hOffCard (by positivity)
    _ = (c.sepWidth : ℝ) * ((∏ i ∈ Finset.univ.erase c.pivot, (2 * N i)) * (3 * N c.pivot / (K : ℝ))) := by ring
    _ ≤ (c.sepWidth : ℝ) * (3 * (2 : ℝ) ^ r * (∏ i : Fin r, N i) / (K : ℝ)) :=
      mul_le_mul_of_nonneg_left hOffProd (Nat.cast_nonneg _)
    _ = 3 * (2 : ℝ) ^ r * (c.sepWidth : ℝ) * (∏ i : Fin r, N i) / (K : ℝ) := by ring

lemma card_fiber_prod_le_tau_pow {r : ℕ} (N : Fin r → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    ((dyadicBox N).filter (fun n : Fin r → ℕ => (∏ i : Fin r, n i) = m)).card ≤
      m.divisors.card ^ r := by
  have hm0 : m ≠ 0 := by omega
  have hSub : (dyadicBox N).filter (fun n : Fin r → ℕ => (∏ i : Fin r, n i) = m) ⊆
      Fintype.piFinset fun _ : Fin r => m.divisors := by
    intro n hn
    have hprod := (Finset.mem_filter.mp hn).2
    refine Fintype.mem_piFinset.mpr fun i => Nat.mem_divisors.mpr ⟨?_, hm0⟩
    rw [← hprod]
    exact Finset.dvd_prod_of_mem n (Finset.mem_univ i)
  calc
    ((dyadicBox N).filter (fun n : Fin r → ℕ => (∏ i : Fin r, n i) = m)).card
        ≤ (Fintype.piFinset fun _ : Fin r => m.divisors).card := Finset.card_le_card hSub
    _ = m.divisors.card ^ r := by rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_fin]

lemma separation_monomial_split_apC {r : ℕ} (a : ℤ) (Q₁ Q₂ : ℝ)
    {N : Fin r → ℝ} (hN : ∀ i, 1 ≤ N i)
    (constraints : List (MonomialConstraint r))
    {K : ℕ} (hK1 : 1 ≤ K)
    (hKc : ∀ c ∈ constraints, 2 * c.sepWidth ≤ K ∧ (K : ℝ) ≤ N c.pivot)
    (α : (Fin r → ℕ) → ℂ) :
    ∃ Bad : Finset (Fin r → ℕ),
      Bad ⊆ dyadicBox N ∧
      (Bad.card : ℝ) ≤
        3 * (2 : ℝ) ^ r * ((constraints.map MonomialConstraint.sepWidth).sum : ℝ) *
          (∏ i : Fin r, N i) / (K : ℝ) ∧
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ n ∈ (dyadicBox N).filter (fun n => ∀ c ∈ constraints, c.holds n),
              α n * apWeightC a (q₁ * q₂) (∏ i : Fin r, n i)‖) ≤
      (∑ j ∈ (Fintype.piFinset fun _ : Fin r => Finset.range K).filter
          (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n),
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ n ∈ subBox N K j, α n * apWeightC a (q₁ * q₂) (∏ i : Fin r, n i)‖) +
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ n ∈ Bad, α n * apWeightC a (q₁ * q₂) (∏ i : Fin r, n i)‖) := by
  let Grid := Fintype.piFinset fun _ : Fin r => Finset.range K
  let GoodJ := Grid.filter (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n)
  let BadJ := Grid.filter (fun j => ∃ c ∈ constraints, isBoundaryBox N K c j)
  let Bad := (BadJ.biUnion (subBox N K)).filter (fun n => ∀ c ∈ constraints, c.holds n)
  have hBadSub : Bad ⊆ dyadicBox N := by
    intro n hn
    have h1 := (Finset.mem_filter.mp hn).1
    obtain ⟨j, hjB, hnj⟩ := Finset.mem_biUnion.mp h1
    rw [← biUnion_subBox hN hK1]
    exact Finset.mem_biUnion.mpr ⟨j, (Finset.mem_filter.mp hjB).1, hnj⟩
  have hBadCard : (Bad.card : ℝ) ≤
      3 * (2 : ℝ) ^ r * ((constraints.map MonomialConstraint.sepWidth).sum : ℝ) *
        (∏ i : Fin r, N i) / (K : ℝ) := by
    have hSubUnion : Bad ⊆ constraints.toFinset.biUnion
        (fun c => (Grid.filter (isBoundaryBox N K c)).biUnion (subBox N K)) := by
      intro n hn
      obtain ⟨j, hjB, hnj⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hn).1
      obtain ⟨hjG, c, hcMem, hbd⟩ := Finset.mem_filter.mp hjB
      exact Finset.mem_biUnion.mpr ⟨c, List.mem_toFinset.mpr hcMem,
        Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨hjG, hbd⟩, hnj⟩⟩
    have hSumList : ∀ L : List (MonomialConstraint r),
        (∀ c ∈ L, 2 * c.sepWidth ≤ K ∧ (K : ℝ) ≤ N c.pivot) →
        ((L.toFinset.biUnion (fun c => (Grid.filter (isBoundaryBox N K c)).biUnion (subBox N K))).card : ℝ) ≤
        3 * (2 : ℝ) ^ r * ((L.map MonomialConstraint.sepWidth).sum : ℝ) *
          (∏ i : Fin r, N i) / (K : ℝ) := by
      intro L hL
      induction L with
      | nil => simp
      | cons c tail ih =>
        have hc := hL c (by simp)
        have htail : ∀ c' ∈ tail, 2 * c'.sepWidth ≤ K ∧ (K : ℝ) ≤ N c'.pivot :=
          fun c' hc' => hL c' (by simp [hc'])
        have hSubCons : (c :: tail).toFinset.biUnion
              (fun c' => (Grid.filter (isBoundaryBox N K c')).biUnion (subBox N K)) ⊆
            ((Grid.filter (isBoundaryBox N K c)).biUnion (subBox N K)) ∪
            (tail.toFinset.biUnion (fun c' => (Grid.filter (isBoundaryBox N K c')).biUnion (subBox N K))) := by
          intro n hn
          obtain ⟨c', hc', hnc'⟩ := Finset.mem_biUnion.mp hn
          rcases List.mem_cons.mp (List.mem_toFinset.mp hc') with rfl | hmem
          · exact Finset.mem_union_left _ hnc'
          · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c', List.mem_toFinset.mpr hmem, hnc'⟩)
        have h1 : (((c :: tail).toFinset.biUnion
              (fun c' => (Grid.filter (isBoundaryBox N K c')).biUnion (subBox N K))).card : ℝ) ≤
            (((Grid.filter (isBoundaryBox N K c)).biUnion (subBox N K)).card : ℝ) +
            ((tail.toFinset.biUnion
              (fun c' => (Grid.filter (isBoundaryBox N K c')).biUnion (subBox N K))).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hSubCons).trans (Finset.card_union_le _ _)
        have h2 := card_biUnion_boundary_boxes_single c hN hc.1 hc.2
        have h3 := ih htail
        simp only [List.map_cons, List.sum_cons, Nat.cast_add]
        linarith [show 3 * (2 : ℝ) ^ r * ((c.sepWidth : ℝ) + ((tail.map MonomialConstraint.sepWidth).sum : ℝ)) *
            (∏ i : Fin r, N i) / (K : ℝ) =
            3 * (2 : ℝ) ^ r * (c.sepWidth : ℝ) * (∏ i : Fin r, N i) / (K : ℝ) +
            3 * (2 : ℝ) ^ r * ((tail.map MonomialConstraint.sepWidth).sum : ℝ) * (∏ i : Fin r, N i) / (K : ℝ) by ring]
    exact (Nat.cast_le.mpr (Finset.card_le_card hSubUnion)).trans (hSumList constraints hKc)
  refine ⟨Bad, hBadSub, hBadCard, ?_⟩

  have hPointwise : ∀ q : ℕ,
      (∑ n ∈ (dyadicBox N).filter (fun n => ∀ c ∈ constraints, c.holds n),
          α n * apWeightC a q (∏ i : Fin r, n i)) =
      (∑ j ∈ GoodJ, ∑ n ∈ subBox N K j, α n * apWeightC a q (∏ i : Fin r, n i)) +
      (∑ n ∈ Bad, α n * apWeightC a q (∏ i : Fin r, n i)) := by
    intro q
    have hSetEq : (dyadicBox N).filter (fun n => ∀ c ∈ constraints, c.holds n) =
        (GoodJ.biUnion (subBox N K)) ∪ Bad := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_biUnion, Bad]
      constructor
      · rintro ⟨hnBox, hAll⟩
        rw [← biUnion_subBox hN hK1] at hnBox
        obtain ⟨j, hjG, hnj⟩ := Finset.mem_biUnion.mp hnBox
        by_cases hjGood : ∀ m ∈ subBox N K j, ∀ c ∈ constraints, c.holds m
        · left; exact ⟨j, Finset.mem_filter.mpr ⟨hjG, hjGood⟩, hnj⟩
        · right
          push Not at hjGood
          obtain ⟨m, hmj, c, hcMem, hFails⟩ := hjGood
          refine ⟨⟨j, Finset.mem_filter.mpr ⟨hjG, ⟨c, hcMem, ⟨n, hnj, hAll c hcMem⟩, ⟨m, hmj, hFails⟩⟩⟩, hnj⟩, hAll⟩
      · rintro (⟨j, hjGood, hnj⟩ | ⟨⟨j, hjB, hnj⟩, hAll⟩)
        · obtain ⟨hjG, hGood⟩ := Finset.mem_filter.mp hjGood
          refine ⟨?_, hGood n hnj⟩
          rw [← biUnion_subBox hN hK1]; exact Finset.mem_biUnion.mpr ⟨j, hjG, hnj⟩
        · refine ⟨?_, hAll⟩
          rw [← biUnion_subBox hN hK1]
          exact Finset.mem_biUnion.mpr ⟨j, (Finset.mem_filter.mp hjB).1, hnj⟩
    have hDisjGB : Disjoint (GoodJ.biUnion (subBox N K)) Bad := by
      rw [Finset.disjoint_left]
      intro n h1 h2
      obtain ⟨j₁, hj1, hnj1⟩ := Finset.mem_biUnion.mp h1
      obtain ⟨j₂, hj2, hnj2⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp h2).1
      have hEqJ : j₁ = j₂ := by
        by_contra hne
        have hdisj := pairwiseDisjoint_subBox N K (Finset.mem_filter.mp hj1).1 (Finset.mem_filter.mp hj2).1 hne
        exact Finset.disjoint_left.mp hdisj hnj1 hnj2
      subst hEqJ
      obtain ⟨c, hcMem, _, ⟨m, hmj, hFails⟩⟩ := (Finset.mem_filter.mp hj2).2
      exact hFails ((Finset.mem_filter.mp hj1).2 m hmj c hcMem)
    have hDisjGood : Set.PairwiseDisjoint (GoodJ : Set (Fin r → ℕ)) (subBox N K) :=
      (pairwiseDisjoint_subBox N K).subset (Finset.filter_subset _ _)
    rw [hSetEq, Finset.sum_union hDisjGB, Finset.sum_biUnion hDisjGood]
  have hTri : ∀ q₁ q₂ : ℕ,
      ‖∑ n ∈ (dyadicBox N).filter (fun n => ∀ c ∈ constraints, c.holds n),
          α n * apWeightC a (q₁ * q₂) (∏ i : Fin r, n i)‖ ≤
      (∑ j ∈ GoodJ, ‖∑ n ∈ subBox N K j, α n * apWeightC a (q₁ * q₂) (∏ i : Fin r, n i)‖) +
      ‖∑ n ∈ Bad, α n * apWeightC a (q₁ * q₂) (∏ i : Fin r, n i)‖ := by
    intro q₁ q₂
    rw [hPointwise (q₁ * q₂)]
    exact (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) (le_refl _))
  calc
    _ ≤ ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ((∑ j ∈ GoodJ, ‖∑ n ∈ subBox N K j, α n * apWeightC a (q₁ * q₂) (∏ i : Fin r, n i)‖) +
             ‖∑ n ∈ Bad, α n * apWeightC a (q₁ * q₂) (∏ i : Fin r, n i)‖) :=
      Finset.sum_le_sum fun q₁ _ => Finset.sum_le_sum fun q₂ _ => hTri q₁ q₂
    _ = (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ∑ j ∈ GoodJ, ‖∑ n ∈ subBox N K j, α n * apWeightC a (q₁ * q₂) (∏ i : Fin r, n i)‖) +
        (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ n ∈ Bad, α n * apWeightC a (q₁ * q₂) (∏ i : Fin r, n i)‖) := by
      simp_rw [Finset.sum_add_distrib]
    _ = (∑ j ∈ GoodJ,
          ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
            ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
              ‖∑ n ∈ subBox N K j, α n * apWeightC a (q₁ * q₂) (∏ i : Fin r, n i)‖) +
        (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ n ∈ Bad, α n * apWeightC a (q₁ * q₂) (∏ i : Fin r, n i)‖) := by
      congr 1
      calc
        _ = ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
              ∑ j ∈ GoodJ, ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
                ‖∑ n ∈ subBox N K j, α n * apWeightC a (q₁ * q₂) (∏ i : Fin r, n i)‖ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm

set_option maxHeartbeats 2000000 in
private lemma separation_bad_half_le {r : ℕ} (B₀ C_K : ℕ) (a : ℤ)
    (A x Q C_phi M_scale B_bad : ℝ) (N : Fin r → ℝ) (Bad : Finset (Fin r → ℕ))
    (α : (Fin r → ℕ) → ℂ) (X : ℕ)
    (hx16 : 16 ≤ x)
    (hLog14 : (Real.log x) ^ (A + 3) ≤ x ^ ((1 : ℝ) / 4))
    (hLog2M : Real.log (2 * M_scale * x + (a.natAbs : ℝ) + 4) ≤ 2 * Real.log x)
    (haLe : (a.natAbs : ℝ) ≤ x)
    (hMscalePos : 0 < M_scale) (hBbadNn : 0 ≤ B_bad) (hCphiPos : 0 < C_phi)
    (hPhiBd : ∀ Q' : ℝ, 1 ≤ Q' →
      (∑ q ∈ dyadicIoc Q', ((q.divisors.card : ℝ) ^ 1) / (Nat.totient q : ℝ)) ≤
        C_phi * (Real.log (max Q' 3)) ^ (2 ^ 1 + 1))
    (hCKge : 2 * A + (2 : ℝ) ^ (4 * B₀ + 2 * r) + 300 ≤ (C_K : ℝ))
    (hQge1 : 1 ≤ Q) (hQle : Q ≤ 2 * x ^ ((3 : ℝ) / 4))
    (hX3 : 3 ≤ X) (hXle : (X : ℝ) ≤ M_scale * x)
    (hBadSub : Bad ⊆ dyadicBox N)
    (hProdBd : ∀ n ∈ dyadicBox N, 1 ≤ (∏ i : Fin r, n i) ∧ (∏ i : Fin r, n i) ≤ X)
    (hα : ∀ n ∈ dyadicBox N, ‖α n‖ ≤ ((∏ i : Fin r, n i).divisors.card : ℝ) ^ B₀)
    (hBadCard2 : (Bad.card : ℝ) ≤ B_bad * x / (Real.log x) ^ C_K) :
    let d1 : ℕ := 4 * B₀ + 2 * r
    let d2 : ℕ := 8
    let d3 : ℕ := 2 * B₀ + r
    let C_na : ℝ := 2 * (((a.natAbs.divisors.card : ℝ) ^ (B₀ + r) + 1) * 36)
    let C_t2 : ℝ := 2 * Real.sqrt B_bad *
      Real.sqrt (Real.sqrt (M_scale * (3 : ℝ) ^ (2 ^ d1))) *
      Real.sqrt (Real.sqrt (2 * (2 * M_scale + 1) * (3 : ℝ) ^ (2 ^ d2)))
    let C_t3 : ℝ := 2 * (C_phi * (2 : ℝ) ^ 3) * Real.sqrt B_bad *
      Real.sqrt (M_scale * (3 : ℝ) ^ (2 ^ d3))
    (∑ q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs),
      ((q.divisors.card : ℝ) ^ 1) * ‖∑ n ∈ Bad, α n * apWeightC a q (∏ i : Fin r, n i)‖) ≤
    ((C_na + C_t2 + C_t3 + 1) / 2) * x / (Real.log x) ^ A := by
  intro d1 d2 d3 C_na C_t2 C_t3
  have hxPos : 0 < x := by linarith
  have hlogXpos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogXge2 : 2 ≤ Real.log x := by
    have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h2 : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  have hSS := smallSets_tuple_apC_le 1 B₀ r a X hX3 Q (dyadicBox N) Bad hBadSub
    (fun n => ∏ i : Fin r, n i) hProdBd α hα
    (fun m hm => card_fiber_prod_le_tau_pow N (Finset.mem_Icc.mp hm).1)

  have hTerm1 :
      (if 1 ≤ a ∧ a.natAbs ≤ X then
        ((a.natAbs.divisors.card : ℝ) ^ (B₀ + r)) * (∑ q ∈ dyadicIoc Q, ((q.divisors.card : ℝ) ^ 1))
      else 0) ≤ (C_na / 2) * x / (Real.log x) ^ A := by
    have hSumTauQ : (∑ q ∈ dyadicIoc Q, ((q.divisors.card : ℝ) ^ 1)) ≤
        (2 * Q) * (3 * Real.log x) ^ 2 := by
      have hsub : dyadicIoc Q ⊆ Finset.Icc 1 ⌊2 * Q⌋₊ := by
        intro q hq
        obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hq
        exact Finset.mem_Icc.mpr ⟨by omega, hhi⟩
      have hfl1 : 1 ≤ ⌊2 * Q⌋₊ := Nat.le_floor (by norm_num; linarith)
      have hFlLe : (⌊2 * Q⌋₊ : ℝ) ≤ 2 * Q := Nat.floor_le (by linarith)
      have hbd := sum_divisors_pow_le_log 1 hfl1
      have hlogQ : Real.log (⌊2 * Q⌋₊ : ℝ) ≤ 2 * Real.log x := by
        have hleX2 : (⌊2 * Q⌋₊ : ℝ) ≤ x ^ 2 := by
          have hx34 : x ^ ((3 : ℝ) / 4) ≤ x := by
            simpa using Real.rpow_le_rpow_of_exponent_le (by linarith) (show (3 : ℝ) / 4 ≤ 1 by norm_num)
          nlinarith [hFlLe, hQle, hx34, hx16]
        calc
          Real.log (⌊2 * Q⌋₊ : ℝ) ≤ Real.log (x ^ 2) :=
            Real.log_le_log (by exact_mod_cast (show 0 < ⌊2 * Q⌋₊ by omega)) hleX2
          _ = 2 * Real.log x := by rw [Real.log_pow]; ring
      have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans hbd
      have hlogNn : 0 ≤ Real.log (⌊2 * Q⌋₊ : ℝ) + 1 := by
        have := Real.log_nonneg (show (1 : ℝ) ≤ (⌊2 * Q⌋₊ : ℝ) by exact_mod_cast hfl1)
        linarith
      have hlogAdd : Real.log (⌊2 * Q⌋₊ : ℝ) + 1 ≤ 3 * Real.log x := by linarith
      have hpow : (Real.log (⌊2 * Q⌋₊ : ℝ) + 1) ^ 2 ≤ (3 * Real.log x) ^ 2 :=
        pow_le_pow_left₀ hlogNn hlogAdd 2
      calc
        (∑ q ∈ dyadicIoc Q, ((q.divisors.card : ℝ) ^ 1))
            ≤ (⌊2 * Q⌋₊ : ℝ) * (Real.log (⌊2 * Q⌋₊ : ℝ) + 1) ^ 2 := by simpa using h1
        _ ≤ (2 * Q) * (3 * Real.log x) ^ 2 :=
          mul_le_mul hFlLe hpow (sq_nonneg _) (by positivity)
    have hT1base : ((a.natAbs.divisors.card : ℝ) ^ (B₀ + r)) * (∑ q ∈ dyadicIoc Q, ((q.divisors.card : ℝ) ^ 1)) ≤
        (C_na / 2) * x ^ ((3 : ℝ) / 4) * (Real.log x) ^ 2 := by
      have h1 : ((a.natAbs.divisors.card : ℝ) ^ (B₀ + r)) * (∑ q ∈ dyadicIoc Q, ((q.divisors.card : ℝ) ^ 1)) ≤
          ((a.natAbs.divisors.card : ℝ) ^ (B₀ + r) + 1) * ((4 * x ^ ((3 : ℝ) / 4)) * (3 * Real.log x) ^ 2) := by
        refine mul_le_mul (by linarith) (hSumTauQ.trans ?_) (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      have hEq : ((a.natAbs.divisors.card : ℝ) ^ (B₀ + r) + 1) * ((4 * x ^ ((3 : ℝ) / 4)) * (3 * Real.log x) ^ 2) =
          (C_na / 2) * x ^ ((3 : ℝ) / 4) * (Real.log x) ^ 2 := by dsimp [C_na]; ring
      linarith
    have hPowFin : x ^ ((3 : ℝ) / 4) * (Real.log x) ^ 2 ≤ x / (Real.log x) ^ A := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogXpos A)]
      have hL : (Real.log x) ^ 2 * (Real.log x) ^ A ≤ (Real.log x) ^ (A + 3) := by
        have hEq : (Real.log x) ^ 2 * (Real.log x) ^ A = (Real.log x) ^ (A + 2) := by
          rw [show A + 2 = 2 + A by ring, Real.rpow_add hlogXpos, Real.rpow_two]
        rw [hEq]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      calc
        x ^ ((3 : ℝ) / 4) * (Real.log x) ^ 2 * (Real.log x) ^ A
            = x ^ ((3 : ℝ) / 4) * ((Real.log x) ^ 2 * (Real.log x) ^ A) := by ring
        _ ≤ x ^ ((3 : ℝ) / 4) * (Real.log x) ^ (A + 3) := mul_le_mul_of_nonneg_left hL (by positivity)
        _ ≤ x ^ ((3 : ℝ) / 4) * x ^ ((1 : ℝ) / 4) := mul_le_mul_of_nonneg_left hLog14 (by positivity)
        _ = x := by rw [← Real.rpow_add hxPos]; norm_num
    split_ifs
    · exact hT1base.trans (by
        have := mul_le_mul_of_nonneg_left hPowFin (show 0 ≤ C_na / 2 by positivity)
        linarith [show (C_na / 2) * (x ^ ((3 : ℝ) / 4) * (Real.log x) ^ 2) =
            (C_na / 2) * x ^ ((3 : ℝ) / 4) * (Real.log x) ^ 2 by ring,
          show (C_na / 2) * (x / (Real.log x) ^ A) = (C_na / 2) * x / (Real.log x) ^ A by ring])
    · positivity

  have hLogXbd : Real.log (X : ℝ) ≤ 2 * Real.log x := by
    have hle : (X : ℝ) ≤ 2 * M_scale * x + (a.natAbs : ℝ) + 4 := by linarith [hXle, hxPos, hMscalePos]
    exact (Real.log_le_log (by exact_mod_cast (show 0 < X by omega)) hle).trans hLog2M
  have hDivSum : ∀ d : ℕ, (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ d)) ≤
      M_scale * (3 : ℝ) ^ (2 ^ d) * x * (Real.log x) ^ (2 ^ d) := by
    intro d
    have h1 := sum_divisors_pow_le_log d (by omega : 1 ≤ X)
    have hlogNn : 0 ≤ Real.log (X : ℝ) + 1 := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ (X : ℝ) by exact_mod_cast (show 1 ≤ X by omega))
      linarith
    have hpow := pow_le_pow_left₀ hlogNn (show Real.log (X : ℝ) + 1 ≤ 3 * Real.log x by linarith) (2 ^ d)
    rw [mul_pow] at hpow
    calc
      (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ d))
          ≤ (X : ℝ) * (Real.log (X : ℝ) + 1) ^ (2 ^ d) := h1
      _ ≤ (M_scale * x) * ((3 : ℝ) ^ (2 ^ d) * (Real.log x) ^ (2 ^ d)) :=
        mul_le_mul hXle hpow (by positivity) (by positivity)
      _ = M_scale * (3 : ℝ) ^ (2 ^ d) * x * (Real.log x) ^ (2 ^ d) := by ring
  have hShiftSum : (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
        ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 8)) ≤
      2 * (2 * M_scale + 1) * (3 : ℝ) ^ (2 ^ d2) * x * (Real.log x) ^ (2 ^ d2) := by
    let Y : ℕ := X + a.natAbs
    have hY1 : 1 ≤ Y := by dsimp [Y]; omega
    have hYle : (Y : ℝ) ≤ (2 * M_scale + 1) * x := by
      dsimp [Y]; push_cast; linarith [hXle, haLe, hxPos, hMscalePos]
    have h2to1 : (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
          ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 8)) ≤
        2 * ∑ m ∈ Finset.Icc 1 Y, ((m.divisors.card : ℝ) ^ 8) := by
      let Spos := ((Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a)).filter (fun n : ℕ => a < (n : ℤ))
      let Sneg := ((Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a)).filter (fun n : ℕ => ¬ a < (n : ℤ))
      have hSplitS := (Finset.sum_filter_add_sum_filter_not
        ((Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a))
        (fun n : ℕ => a < (n : ℤ))
        (fun n : ℕ => ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 8))).symm
      have hSide : ∀ S : Finset ℕ, S ⊆ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a) →
          Set.InjOn (fun n : ℕ => ((n : ℤ) - a).natAbs) (S : Set ℕ) →
          (∑ n ∈ S, ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 8)) ≤
          ∑ m ∈ Finset.Icc 1 Y, ((m.divisors.card : ℝ) ^ 8) := by
        intro S hSsub hInj
        have hImg : S.image (fun n : ℕ => ((n : ℤ) - a).natAbs) ⊆ Finset.Icc 1 Y := by
          intro m hm
          obtain ⟨n, hnS, rfl⟩ := Finset.mem_image.mp hm
          obtain ⟨hnI, hne⟩ := Finset.mem_filter.mp (hSsub hnS)
          have hnX := (Finset.mem_Icc.mp hnI).2
          refine Finset.mem_Icc.mpr ⟨by omega, ?_⟩
          dsimp [Y]; omega
        rw [← Finset.sum_image (f := fun m : ℕ => ((m.divisors.card : ℝ) ^ 8))
          (fun x hx y hy h => hInj hx hy h)]
        exact Finset.sum_le_sum_of_subset_of_nonneg hImg (fun _ _ _ => by positivity)
      have hP := hSide Spos (Finset.filter_subset _ _) (fun n₁ h1 n₂ h2 heq => by
        dsimp only at heq
        have ht1 := (Finset.mem_filter.mp h1).2
        have ht2 := (Finset.mem_filter.mp h2).2
        omega)
      have hN' := hSide Sneg (Finset.filter_subset _ _) (fun n₁ h1 n₂ h2 heq => by
        dsimp only at heq
        have ht1 := (Finset.mem_filter.mp h1).2
        have ht2 := (Finset.mem_filter.mp h2).2
        have hne1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
        have hne2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
        omega)
      linarith
    have hYbd := sum_divisors_pow_le_log 8 hY1
    have hLogY : Real.log (Y : ℝ) ≤ 2 * Real.log x := by
      have hle : (Y : ℝ) ≤ 2 * M_scale * x + (a.natAbs : ℝ) + 4 := by
        dsimp [Y]; push_cast; linarith [hXle, hxPos, hMscalePos]
      exact (Real.log_le_log (by exact_mod_cast (show 0 < Y by omega)) hle).trans hLog2M
    have hlogNn : 0 ≤ Real.log (Y : ℝ) + 1 := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ (Y : ℝ) by exact_mod_cast hY1)
      linarith
    have hpow := pow_le_pow_left₀ hlogNn (show Real.log (Y : ℝ) + 1 ≤ 3 * Real.log x by linarith) (2 ^ 8)
    rw [mul_pow] at hpow
    calc
      (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
          ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 8))
          ≤ 2 * ((Y : ℝ) * (Real.log (Y : ℝ) + 1) ^ (2 ^ 8)) :=
        h2to1.trans (mul_le_mul_of_nonneg_left hYbd (by norm_num))
      _ ≤ 2 * (((2 * M_scale + 1) * x) * ((3 : ℝ) ^ (2 ^ 8) * (Real.log x) ^ (2 ^ 8))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hYle hpow (by positivity) (by positivity))
          (by norm_num)
      _ = 2 * (2 * M_scale + 1) * (3 : ℝ) ^ (2 ^ d2) * x * (Real.log x) ^ (2 ^ d2) := by
        dsimp [d2]; ring
  have hSqrtLogPow : ∀ m : ℕ, Real.sqrt ((Real.log x) ^ m) = (Real.log x) ^ ((m : ℝ) / 2) := by
    intro m
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (Real.log x) m, ← Real.rpow_mul hlogXpos.le]
    congr 1; ring
  have hSqrtSqrtLogPow : ∀ m : ℕ,
      Real.sqrt (Real.sqrt ((Real.log x) ^ m)) = (Real.log x) ^ ((m : ℝ) / 4) := by
    intro m
    rw [hSqrtLogPow m, Real.sqrt_eq_rpow, ← Real.rpow_mul hlogXpos.le]
    congr 1; ring
  have hSqrtSqrtX : Real.sqrt (Real.sqrt x) = x ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hxPos.le]
    congr 1; norm_num
  have hBadSqrt : Real.sqrt (Bad.card : ℝ) ≤
      Real.sqrt B_bad * Real.sqrt x / (Real.log x) ^ ((C_K : ℝ) / 2) := by
    have h1 := Real.sqrt_le_sqrt hBadCard2
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul hBbadNn, hSqrtLogPow C_K] at h1
    exact h1

  have hTerm2 :
      Real.sqrt (Bad.card : ℝ) *
        Real.sqrt (Real.sqrt (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ (4 * B₀ + 2 * r)))) *
        Real.sqrt (Real.sqrt (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
          ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ (4 * (1 + 1))))) ≤
      (C_t2 / 2) * x / (Real.log x) ^ A := by
    have hS1 : Real.sqrt (Real.sqrt (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ d1))) ≤
        Real.sqrt (Real.sqrt (M_scale * (3 : ℝ) ^ (2 ^ d1))) *
          x ^ ((1 : ℝ) / 4) * (Real.log x) ^ (((2 ^ d1 : ℕ) : ℝ) / 4) := by
      have h1 := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (hDivSum d1))
      have hEq : Real.sqrt (Real.sqrt (M_scale * (3 : ℝ) ^ (2 ^ d1) * x * (Real.log x) ^ (2 ^ d1))) =
          Real.sqrt (Real.sqrt (M_scale * (3 : ℝ) ^ (2 ^ d1))) *
            x ^ ((1 : ℝ) / 4) * (Real.log x) ^ (((2 ^ d1 : ℕ) : ℝ) / 4) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          hSqrtSqrtX, hSqrtSqrtLogPow (2 ^ d1)]
      exact h1.trans_eq hEq
    have hS2 : Real.sqrt (Real.sqrt (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
          ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 8))) ≤
        Real.sqrt (Real.sqrt (2 * (2 * M_scale + 1) * (3 : ℝ) ^ (2 ^ d2))) *
          x ^ ((1 : ℝ) / 4) * (Real.log x) ^ (((2 ^ d2 : ℕ) : ℝ) / 4) := by
      have h1 := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hShiftSum)
      have hEq : Real.sqrt (Real.sqrt (2 * (2 * M_scale + 1) * (3 : ℝ) ^ (2 ^ d2) * x * (Real.log x) ^ (2 ^ d2))) =
          Real.sqrt (Real.sqrt (2 * (2 * M_scale + 1) * (3 : ℝ) ^ (2 ^ d2))) *
            x ^ ((1 : ℝ) / 4) * (Real.log x) ^ (((2 ^ d2 : ℕ) : ℝ) / 4) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          hSqrtSqrtX, hSqrtSqrtLogPow (2 ^ d2)]
      exact h1.trans_eq hEq
    have hLogRatio : (Real.log x) ^ (((2 ^ d1 : ℕ) : ℝ) / 4) * (Real.log x) ^ (((2 ^ d2 : ℕ) : ℝ) / 4) /
        (Real.log x) ^ ((C_K : ℝ) / 2) ≤ 1 / (Real.log x) ^ A := by
      rw [← Real.rpow_add hlogXpos, div_le_div_iff₀ (Real.rpow_pos_of_pos hlogXpos _) (Real.rpow_pos_of_pos hlogXpos _),
        one_mul, ← Real.rpow_add hlogXpos]
      refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
      have hd2v : ((2 ^ d2 : ℕ) : ℝ) = 256 := by dsimp [d2]
      have hd1v : ((2 ^ d1 : ℕ) : ℝ) = (2 : ℝ) ^ d1 := by push_cast; rfl
      rw [hd1v, hd2v]; linarith
    have hXmul : Real.sqrt x * x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 4) = x := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hxPos, ← Real.rpow_add hxPos]; norm_num
    have hBadRhsNn : 0 ≤ Real.sqrt B_bad * Real.sqrt x / (Real.log x) ^ ((C_K : ℝ) / 2) :=
      div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.rpow_nonneg hlogXpos.le _)
    have hS1RhsNn : 0 ≤ Real.sqrt (Real.sqrt (M_scale * (3 : ℝ) ^ (2 ^ d1))) *
        x ^ ((1 : ℝ) / 4) * (Real.log x) ^ (((2 ^ d1 : ℕ) : ℝ) / 4) :=
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hxPos.le _)) (Real.rpow_nonneg hlogXpos.le _)
    have hProd := mul_le_mul (mul_le_mul hBadSqrt hS1 (Real.sqrt_nonneg _) hBadRhsNn) hS2
      (Real.sqrt_nonneg _) (mul_nonneg hBadRhsNn hS1RhsNn)
    have hReorg :
        (Real.sqrt B_bad * Real.sqrt x / (Real.log x) ^ ((C_K : ℝ) / 2)) *
          (Real.sqrt (Real.sqrt (M_scale * (3 : ℝ) ^ (2 ^ d1))) *
            x ^ ((1 : ℝ) / 4) * (Real.log x) ^ (((2 ^ d1 : ℕ) : ℝ) / 4)) *
          (Real.sqrt (Real.sqrt (2 * (2 * M_scale + 1) * (3 : ℝ) ^ (2 ^ d2))) *
            x ^ ((1 : ℝ) / 4) * (Real.log x) ^ (((2 ^ d2 : ℕ) : ℝ) / 4)) =
        (C_t2 / 2) * (Real.sqrt x * x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 4)) *
          ((Real.log x) ^ (((2 ^ d1 : ℕ) : ℝ) / 4) * (Real.log x) ^ (((2 ^ d2 : ℕ) : ℝ) / 4) /
            (Real.log x) ^ ((C_K : ℝ) / 2)) := by
      dsimp [C_t2]; ring
    rw [hReorg, hXmul] at hProd
    have hCt2Nn : 0 ≤ C_t2 / 2 :=
      div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) (by norm_num)
    calc
      _ ≤ (C_t2 / 2) * x * ((Real.log x) ^ (((2 ^ d1 : ℕ) : ℝ) / 4) * (Real.log x) ^ (((2 ^ d2 : ℕ) : ℝ) / 4) /
            (Real.log x) ^ ((C_K : ℝ) / 2)) := hProd
      _ ≤ (C_t2 / 2) * x * (1 / (Real.log x) ^ A) :=
        mul_le_mul_of_nonneg_left hLogRatio (mul_nonneg hCt2Nn hxPos.le)
      _ = (C_t2 / 2) * x / (Real.log x) ^ A := by ring

  have hTerm3 :
      (∑ q ∈ dyadicIoc Q, ((q.divisors.card : ℝ) ^ 1) / (Nat.totient q : ℝ)) *
        (Real.sqrt (Bad.card : ℝ) *
          Real.sqrt (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ (2 * B₀ + r)))) ≤
      (C_t3 / 2) * x / (Real.log x) ^ A := by
    have hPhi1 : (∑ q ∈ dyadicIoc Q, ((q.divisors.card : ℝ) ^ 1) / (Nat.totient q : ℝ)) ≤
        C_phi * (2 : ℝ) ^ 3 * (Real.log x) ^ 3 := by
      have h1 := hPhiBd Q hQge1
      have hmaxLe : max Q 3 ≤ x ^ 2 := by
        have hx34 : x ^ ((3 : ℝ) / 4) ≤ x := by
          simpa using Real.rpow_le_rpow_of_exponent_le (by linarith) (show (3 : ℝ) / 4 ≤ 1 by norm_num)
        exact max_le (by nlinarith only [hQle, hx34, hx16]) (by nlinarith only [hx16])
      have hlogMax : Real.log (max Q 3) ≤ 2 * Real.log x := by
        calc
          Real.log (max Q 3) ≤ Real.log (x ^ 2) := Real.log_le_log (by positivity) hmaxLe
          _ = 2 * Real.log x := by rw [Real.log_pow]; ring
      have hpow := pow_le_pow_left₀ (Real.log_nonneg (by linarith [le_max_right Q 3])) hlogMax 3
      rw [mul_pow] at hpow
      have h1' : (∑ q ∈ dyadicIoc Q, ((q.divisors.card : ℝ) ^ 1) / (Nat.totient q : ℝ)) ≤
          C_phi * (Real.log (max Q 3)) ^ 3 := by simpa using h1
      calc
        _ ≤ C_phi * ((2 : ℝ) ^ 3 * (Real.log x) ^ 3) := h1'.trans (mul_le_mul_of_nonneg_left hpow hCphiPos.le)
        _ = C_phi * (2 : ℝ) ^ 3 * (Real.log x) ^ 3 := by ring
    have hS3 : Real.sqrt (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ d3)) ≤
        Real.sqrt (M_scale * (3 : ℝ) ^ (2 ^ d3)) *
          Real.sqrt x * (Real.log x) ^ (((2 ^ d3 : ℕ) : ℝ) / 2) := by
      have h1 := Real.sqrt_le_sqrt (hDivSum d3)
      have hEq : Real.sqrt (M_scale * (3 : ℝ) ^ (2 ^ d3) * x * (Real.log x) ^ (2 ^ d3)) =
          Real.sqrt (M_scale * (3 : ℝ) ^ (2 ^ d3)) *
            Real.sqrt x * (Real.log x) ^ (((2 ^ d3 : ℕ) : ℝ) / 2) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), hSqrtLogPow (2 ^ d3)]
      exact h1.trans_eq hEq
    have hLogRatio : (Real.log x) ^ 3 * (Real.log x) ^ (((2 ^ d3 : ℕ) : ℝ) / 2) /
        (Real.log x) ^ ((C_K : ℝ) / 2) ≤ 1 / (Real.log x) ^ A := by
      have h3eq : (Real.log x) ^ 3 = (Real.log x) ^ (3 : ℝ) := (Real.rpow_natCast _ 3).symm
      rw [h3eq, ← Real.rpow_add hlogXpos,
        div_le_div_iff₀ (Real.rpow_pos_of_pos hlogXpos _) (Real.rpow_pos_of_pos hlogXpos _),
        one_mul, ← Real.rpow_add hlogXpos]
      refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
      have hd3le : (2 : ℕ) ^ d3 ≤ (2 : ℕ) ^ d1 := Nat.pow_le_pow_right (by norm_num) (by dsimp [d3, d1]; omega)
      have hd3leR : ((2 ^ d3 : ℕ) : ℝ) ≤ (2 : ℝ) ^ d1 := by
        have : ((2 ^ d3 : ℕ) : ℝ) ≤ ((2 ^ d1 : ℕ) : ℝ) := by exact_mod_cast hd3le
        simpa using this
      linarith
    have hBadRhsNn : 0 ≤ Real.sqrt B_bad * Real.sqrt x / (Real.log x) ^ ((C_K : ℝ) / 2) :=
      div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.rpow_nonneg hlogXpos.le _)
    have hPhiRhsNn : 0 ≤ C_phi * (2 : ℝ) ^ 3 * (Real.log x) ^ 3 := by positivity
    have hProd := mul_le_mul hPhi1 (mul_le_mul hBadSqrt hS3 (Real.sqrt_nonneg _) hBadRhsNn)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hPhiRhsNn
    have hReorg :
        (C_phi * (2 : ℝ) ^ 3 * (Real.log x) ^ 3) *
          ((Real.sqrt B_bad * Real.sqrt x / (Real.log x) ^ ((C_K : ℝ) / 2)) *
           (Real.sqrt (M_scale * (3 : ℝ) ^ (2 ^ d3)) *
             Real.sqrt x * (Real.log x) ^ (((2 ^ d3 : ℕ) : ℝ) / 2))) =
        (C_t3 / 2) * (Real.sqrt x * Real.sqrt x) *
          ((Real.log x) ^ 3 * (Real.log x) ^ (((2 ^ d3 : ℕ) : ℝ) / 2) / (Real.log x) ^ ((C_K : ℝ) / 2)) := by
      dsimp [C_t3]; ring
    rw [hReorg, Real.mul_self_sqrt hxPos.le] at hProd
    have hCt3Nn : 0 ≤ C_t3 / 2 :=
      div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _)) (by norm_num)
    calc
      _ ≤ (C_t3 / 2) * x * ((Real.log x) ^ 3 * (Real.log x) ^ (((2 ^ d3 : ℕ) : ℝ) / 2) /
            (Real.log x) ^ ((C_K : ℝ) / 2)) := hProd
      _ ≤ (C_t3 / 2) * x * (1 / (Real.log x) ^ A) := mul_le_mul_of_nonneg_left hLogRatio (mul_nonneg hCt3Nn hxPos.le)
      _ = (C_t3 / 2) * x / (Real.log x) ^ A := by ring
  have hSum3 : (C_na / 2) * x / (Real.log x) ^ A + (C_t2 / 2) * x / (Real.log x) ^ A +
      (C_t3 / 2) * x / (Real.log x) ^ A ≤ ((C_na + C_t2 + C_t3 + 1) / 2) * x / (Real.log x) ^ A := by
    have hEq : (C_na / 2) * x / (Real.log x) ^ A + (C_t2 / 2) * x / (Real.log x) ^ A +
        (C_t3 / 2) * x / (Real.log x) ^ A = ((C_na + C_t2 + C_t3) / 2) * x / (Real.log x) ^ A := by ring
    rw [hEq]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hxPos.le) (by positivity)
  linarith [hSS, hTerm1, hTerm2, hTerm3, hSum3]

set_option maxHeartbeats 2000000 in
theorem separation_monomial_apC {r : ℕ} (B₀ W_max : ℕ) (a : ℤ) (A c₂ : ℝ)
    (hA0 : 0 < A) (hc2 : 0 < c₂) :
    let C_K : ℕ := ⌈2 * A + (2 : ℝ) ^ (4 * B₀ + 2 * r) + 300⌉₊
    ∃ C_err : ℝ, 0 < C_err ∧ ∃ x₀ : ℝ, 16 ≤ x₀ ∧
      ∀ (x Q₁ Q₂ : ℝ) (N : Fin r → ℝ) (constraints : List (MonomialConstraint r))
        (α : (Fin r → ℕ) → ℂ),
        x₀ ≤ x → 1 ≤ Q₁ → 1 ≤ Q₂ → Q₁ * Q₂ ≤ x ^ ((3 : ℝ) / 4) →
        (∀ i, 1 ≤ N i) → (∏ i : Fin r, N i) ≤ c₂ * x →
        (constraints.map MonomialConstraint.sepWidth).sum ≤ W_max →
        (∀ c ∈ constraints, (⌊(Real.log x) ^ C_K⌋₊ : ℝ) ≤ N c.pivot) →
        (∀ n ∈ dyadicBox N, ‖α n‖ ≤ ((∏ i : Fin r, n i).divisors.card : ℝ) ^ B₀) →
        let K := ⌊(Real.log x) ^ C_K⌋₊
        (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ n ∈ (dyadicBox N).filter (fun n => ∀ c ∈ constraints, c.holds n),
                α n * apWeightC a (q₁ * q₂) (∏ i : Fin r, n i)‖) ≤
        C_err * x / (Real.log x) ^ A +
        ∑ j ∈ (Fintype.piFinset fun _ : Fin r => Finset.range K).filter
            (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n),
          ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
            ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
              ‖∑ n ∈ subBox N K j, α n * apWeightC a (q₁ * q₂) (∏ i : Fin r, n i)‖ := by
  intro C_K
  obtain ⟨C_phi, hCphiPos, hPhiBd⟩ := sum_dyadicIoc_tau_pow_div_totient_le 1
  let d1 : ℕ := 4 * B₀ + 2 * r
  let d2 : ℕ := 8
  let d3 : ℕ := 2 * B₀ + r
  let M_scale : ℝ := (2 : ℝ) ^ r * c₂
  have hMscalePos : 0 < M_scale := by positivity
  have hEvLog : ∀ᶠ x : ℝ in atTop,
      (Real.log x) ^ (A + 3) ≤ x ^ ((1 : ℝ) / 4) ∧
      (2 * W_max + 4 : ℝ) ≤ (Real.log x) ^ C_K ∧
      max 3 (2 * M_scale + (a.natAbs : ℝ) + 4) ≤ x ∧
      Real.log (2 * M_scale * x + (a.natAbs : ℝ) + 4) ≤ 2 * Real.log x := by
    have h1 : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ (A + 3) ≤ x ^ ((1 : ℝ) / 4) := by
      have ho := (isLittleO_log_rpow_rpow_atTop (A + 3) (by norm_num : (0 : ℝ) < 1 / 4)).bound
        (show (0 : ℝ) < 1 by norm_num)
      filter_upwards [ho, eventually_gt_atTop (1 : ℝ)] with x hx hx1
      have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1.le
      simpa only [one_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlog0 _),
        abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) _)] using hx
    have h2 : ∀ᶠ x : ℝ in atTop, (2 * W_max + 4 : ℝ) ≤ (Real.log x) ^ C_K := by
      have hCK1 : 1 ≤ C_K := by
        have hGe1 : (1 : ℝ) ≤ 2 * A + (2 : ℝ) ^ (4 * B₀ + 2 * r) + 300 := by
          linarith [hA0, show (0 : ℝ) ≤ (2 : ℝ) ^ (4 * B₀ + 2 * r) by positivity]
        have : (1 : ℝ) ≤ (C_K : ℝ) := hGe1.trans (Nat.le_ceil _)
        exact_mod_cast this
      filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (max 2 (2 * W_max + 4 : ℝ))] with x hx
      have hge1 : (1 : ℝ) ≤ Real.log x := (show (1 : ℝ) ≤ 2 by norm_num).trans ((le_max_left _ _).trans hx)
      calc
        (2 * W_max + 4 : ℝ) ≤ (Real.log x) ^ 1 := by rw [pow_one]; exact (le_max_right _ _).trans hx
        _ ≤ (Real.log x) ^ C_K := pow_le_pow_right₀ hge1 hCK1
    have h3 := eventually_ge_atTop (max 3 (2 * M_scale + (a.natAbs : ℝ) + 4))
    have h4 : ∀ᶠ x : ℝ in atTop, Real.log (2 * M_scale * x + (a.natAbs : ℝ) + 4) ≤ 2 * Real.log x := by
      filter_upwards [eventually_ge_atTop (max 2 (2 * M_scale + (a.natAbs : ℝ) + 4))] with x hx
      have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
      have hlin : 2 * M_scale * x + (a.natAbs : ℝ) + 4 ≤ x ^ 2 := by
        have hbig : 2 * M_scale + (a.natAbs : ℝ) + 4 ≤ x := (le_max_right _ _).trans hx
        nlinarith [hx2, hMscalePos]
      calc
        Real.log (2 * M_scale * x + (a.natAbs : ℝ) + 4) ≤ Real.log (x ^ 2) :=
          Real.log_le_log (by positivity) hlin
        _ = 2 * Real.log x := by rw [Real.log_pow]; ring
    filter_upwards [h1, h2, h3, h4] with x a1 a2 a3 a4
    exact ⟨a1, a2, a3, a4⟩
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.mp hEvLog
  let x₀ : ℝ := max 16 (max x₁ (3 / M_scale + 4))
  let C_na : ℝ := 2 * (((a.natAbs.divisors.card : ℝ) ^ (B₀ + r) + 1) * 36)
  let B_bad : ℝ := 6 * (2 : ℝ) ^ r * ((W_max : ℝ) + 1) * c₂
  let C_t2 : ℝ := 2 * Real.sqrt B_bad *
    Real.sqrt (Real.sqrt (M_scale * (3 : ℝ) ^ (2 ^ d1))) *
    Real.sqrt (Real.sqrt (2 * (2 * M_scale + 1) * (3 : ℝ) ^ (2 ^ d2)))
  let C_t3 : ℝ := 2 * (C_phi * (2 : ℝ) ^ 3) * Real.sqrt B_bad *
    Real.sqrt (M_scale * (3 : ℝ) ^ (2 ^ d3))
  let C_err : ℝ := C_na + C_t2 + C_t3 + 1
  refine ⟨C_err, by positivity, x₀, le_max_left _ _, ?_⟩
  intro x Q₁ Q₂ N constraints α hx hQ1 hQ2 hQprod hN hNprod hWsum hPivot hα K
  obtain ⟨hLog14, hLogCK, hxBig, hLog2M⟩ := hx₁ x ((le_max_left _ _).trans ((le_max_right 16 _).trans hx))
  have hx16 : 16 ≤ x := (le_max_left 16 _).trans hx
  have hxPos : 0 < x := by linarith
  have hlogXpos : 0 < Real.log x := Real.log_pos (by linarith)
  have hKge : 2 * W_max + 2 ≤ K := by
    have hlt := Nat.lt_floor_add_one ((Real.log x) ^ C_K)
    have h1 : (2 * W_max + 3 : ℝ) < (K : ℝ) + 1 := by linarith
    have h2 : (2 * W_max + 2 : ℝ) < (K : ℝ) := by linarith
    have h3 : ((2 * W_max + 2 : ℕ) : ℝ) < (K : ℝ) := by push_cast; linarith
    exact Nat.le_of_lt (by exact_mod_cast h3)
  have hK1 : 1 ≤ K := by omega
  have hKgeHalf : (1 / 2) * (Real.log x) ^ C_K ≤ (K : ℝ) := by
    have h1 : (Real.log x) ^ C_K < (K : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show 2 ≤ K by omega)
    linarith
  have hKc : ∀ c ∈ constraints, 2 * c.sepWidth ≤ K ∧ (K : ℝ) ≤ N c.pivot := by
    intro c hc
    have hle : c.sepWidth ≤ (constraints.map MonomialConstraint.sepWidth).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem hc)
    exact ⟨by omega, hPivot c hc⟩
  obtain ⟨Bad, hBadSub, hBadCard, hSplit⟩ := separation_monomial_split_apC a Q₁ Q₂ hN constraints hK1 hKc α
  have hBadSumLe :
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ n ∈ Bad, α n * apWeightC a (q₁ * q₂) (∏ i : Fin r, n i)‖) ≤
      C_err * x / (Real.log x) ^ A := by
    let X : ℕ := ⌊M_scale * x⌋₊
    have hX3 : 3 ≤ X := by
      apply Nat.le_floor
      have h1 : 3 / M_scale + 4 ≤ x := (le_max_right _ _).trans ((le_max_right 16 _).trans hx)
      have h2 := mul_le_mul_of_nonneg_left h1 hMscalePos.le
      rw [mul_add, mul_div_cancel₀ _ hMscalePos.ne'] at h2
      norm_num; linarith
    have hXle : (X : ℝ) ≤ M_scale * x := Nat.floor_le (by positivity)
    have hProdBd : ∀ n ∈ dyadicBox N, 1 ≤ (∏ i : Fin r, n i) ∧ (∏ i : Fin r, n i) ≤ X := by
      intro n hn
      constructor
      · refine Finset.one_le_prod fun i _ => ?_
        have h1 := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hn i)).1
        omega
      · apply Nat.le_floor
        rw [Nat.cast_prod]
        calc
          (∏ i : Fin r, (n i : ℝ)) ≤ ∏ i : Fin r, (2 * N i) := by
            refine prod_le_prod_nonneg (fun _ _ => Nat.cast_nonneg _) fun i _ => ?_
            have hhi := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hn i)).2
            exact (Nat.cast_le.mpr hhi).trans (Nat.floor_le (by linarith [hN i]))
          _ = (2 : ℝ) ^ r * (∏ i : Fin r, N i) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
          _ ≤ M_scale * x := by
            dsimp [M_scale]
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left hNprod (by positivity)
    have hBadCard2 : (Bad.card : ℝ) ≤ B_bad * x / (Real.log x) ^ C_K := by
      have hW : ((constraints.map MonomialConstraint.sepWidth).sum : ℝ) ≤ (W_max : ℝ) + 1 := by
        have : ((constraints.map MonomialConstraint.sepWidth).sum : ℝ) ≤ (W_max : ℝ) := by exact_mod_cast hWsum
        linarith
      calc
        (Bad.card : ℝ) ≤ 3 * (2 : ℝ) ^ r * ((constraints.map MonomialConstraint.sepWidth).sum : ℝ) *
            (∏ i : Fin r, N i) / (K : ℝ) := hBadCard
        _ ≤ 3 * (2 : ℝ) ^ r * ((W_max : ℝ) + 1) * (c₂ * x) / ((1 / 2) * (Real.log x) ^ C_K) := by
          refine div_le_div₀ (by positivity) ?_ (by positivity) hKgeHalf
          have h1 : 3 * (2 : ℝ) ^ r * ((constraints.map MonomialConstraint.sepWidth).sum : ℝ) ≤
              3 * (2 : ℝ) ^ r * ((W_max : ℝ) + 1) := mul_le_mul_of_nonneg_left hW (by positivity)
          exact mul_le_mul h1 hNprod (Finset.prod_nonneg fun i _ => by linarith [hN i]) (by positivity)
        _ = B_bad * x / (Real.log x) ^ C_K := by
          dsimp [B_bad]; field_simp [(pow_pos hlogXpos C_K).ne']; ring
    have haLe : (a.natAbs : ℝ) ≤ x := by
      have h1 : 2 * M_scale + (a.natAbs : ℝ) + 4 ≤ x := (le_max_right _ _).trans hxBig
      linarith
    have hCKge : 2 * A + (2 : ℝ) ^ (4 * B₀ + 2 * r) + 300 ≤ (C_K : ℝ) :=
      Nat.le_ceil (2 * A + (2 : ℝ) ^ (4 * B₀ + 2 * r) + 300)
    have hTwo := q1q2_sum_le_two_dyadic_single_q a hQ1 hQ2
      (fun q => ‖∑ n ∈ Bad, α n * apWeightC a q (∏ i : Fin r, n i)‖) (fun _ => norm_nonneg _)
    have hA1 := separation_bad_half_le B₀ C_K a A x (Q₁ * Q₂) C_phi M_scale B_bad N Bad α X
      hx16 hLog14 hLog2M haLe hMscalePos (by positivity) hCphiPos hPhiBd hCKge
      (by nlinarith [hQ1, hQ2]) (by linarith [hQprod, show (0 : ℝ) ≤ x ^ ((3 : ℝ) / 4) by positivity])
      hX3 hXle hBadSub hProdBd hα hBadCard2
    have hA2 := separation_bad_half_le B₀ C_K a A x (2 * (Q₁ * Q₂)) C_phi M_scale B_bad N Bad α X
      hx16 hLog14 hLog2M haLe hMscalePos (by positivity) hCphiPos hPhiBd hCKge
      (by nlinarith [hQ1, hQ2]) (by linarith) hX3 hXle hBadSub hProdBd hα hBadCard2
    simp only [pow_one] at hA1 hA2
    rw [← mul_assoc] at hA2
    change _ ≤ (C_err / 2) * x / (Real.log x) ^ A at hA1 hA2
    have hHalfSum : (C_err / 2) * x / (Real.log x) ^ A + (C_err / 2) * x / (Real.log x) ^ A =
        C_err * x / (Real.log x) ^ A := by ring
    exact hTwo.trans ((add_le_add hA1 hA2).trans_eq hHalfSum)
  linarith [hSplit, hBadSumLe]

end

end MaynardReduction.TypePrep
