import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TypeLambda

/-
Goldbach 10ed3398bc0117481174ea2782e043bb1e15d31a by Meredith2328,
TypeII.lean, Apache-2.0. Constrained prime tensor on a distinguished subset. The
nonempty balanced branch applies the private Zhang estimate,
with the complement treated by unconditional convolution and Vaughan
decomposition. Also expose the finite window estimate to TypeFour.
-/
namespace MaynardReduction.TypeBox
open Finset Filter TripleDispersion TripleBDH TripleBoxes RoughWindows TypePrep
open scoped BigOperators Classical
noncomputable section

set_option maxHeartbeats 700000 in
private lemma sum_piFinset_split_subset {J : ℕ} (S : Finset (Fin J)) (I : Fin J → Finset ℕ) (w : ℕ → ℂ) :
    (∑ n ∈ Fintype.piFinset I, w (∏ i : Fin J, n i)) =
    ∑ u ∈ Fintype.piFinset (fun i : {i : Fin J // i ∈ S} => I i.1),
      ∑ v ∈ Fintype.piFinset (fun i : {i : Fin J // i ∈ Sᶜ} => I i.1),
        w ((∏ i : {i : Fin J // i ∈ S}, u i) * (∏ i : {i : Fin J // i ∈ Sᶜ}, v i)) := by
  rw [← Finset.sum_product']
  let e : (Fin J → ℕ) ≃ ({i : Fin J // i ∈ S} → ℕ) × ({i : Fin J // i ∈ Sᶜ} → ℕ) :=
    { toFun := fun n => (fun i => n i.1, fun i => n i.1)
      invFun := fun uv i => if h : i ∈ S then uv.1 ⟨i, h⟩ else uv.2 ⟨i, Finset.mem_compl.mpr h⟩
      left_inv := fun n => by ext i; dsimp only; split_ifs <;> rfl
      right_inv := fun ⟨u, v⟩ => by
        ext i
        · simp [i.2]
        · have hnot : i.1 ∉ S := Finset.mem_compl.mp i.2
          simp [hnot] }
  refine Finset.sum_nbij e.toFun ?_ (fun _ _ _ _ h => e.injective h) ?_ ?_
  · intro n hn
    exact Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mp hn i.1,
      Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mp hn i.1⟩
  · intro uv huv
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
    refine ⟨e.symm uv, Fintype.mem_piFinset.mpr fun i => ?_, e.apply_symm_apply uv⟩
    dsimp [e]; split_ifs with h
    · exact Fintype.mem_piFinset.mp hu ⟨i, h⟩
    · exact Fintype.mem_piFinset.mp hv ⟨i, Finset.mem_compl.mpr h⟩
  · intro n _
    dsimp [e]
    rw [Finset.prod_attach S n, Finset.prod_attach Sᶜ n, Finset.prod_mul_prod_compl S n]

set_option maxHeartbeats 700000 in
private lemma sum_piFinset_eq_one {J : ℕ} {T : Finset (Fin J)} {i₁ : Fin J} (hT : T = {i₁})
    (I : Fin J → Finset ℕ) (w : ℕ → ℂ) :
    (∑ u ∈ Fintype.piFinset (fun i : {i : Fin J // i ∈ T} => I i.1), w (∏ i : {i : Fin J // i ∈ T}, u i)) =
    ∑ p₁ ∈ I i₁, w p₁ := by
  subst hT
  let e : ({i : Fin J // i ∈ ({i₁} : Finset (Fin J))} → ℕ) ≃ ℕ :=
    { toFun := fun u => u ⟨i₁, Finset.mem_singleton_self i₁⟩
      invFun := fun p _ => p
      left_inv := fun u => by
        ext ⟨i, hi⟩
        have h : i = i₁ := Finset.mem_singleton.mp hi
        subst h; rfl
      right_inv := fun _ => rfl }
  refine Finset.sum_nbij e.toFun ?_ (fun _ _ _ _ h => e.injective h) ?_ ?_
  · intro u hu; exact Fintype.mem_piFinset.mp hu ⟨i₁, Finset.mem_singleton_self i₁⟩
  · intro p hp
    refine ⟨e.symm p, Fintype.mem_piFinset.mpr fun ⟨i, hi⟩ => ?_, e.apply_symm_apply p⟩
    have h : i = i₁ := Finset.mem_singleton.mp hi
    subst h; exact hp
  · intro u _
    have hProd : (∏ i : {i : Fin J // i ∈ ({i₁} : Finset (Fin J))}, u i) = u ⟨i₁, Finset.mem_singleton_self i₁⟩ := by
      have : (Finset.univ : Finset {i : Fin J // i ∈ ({i₁} : Finset (Fin J))}) = {⟨i₁, Finset.mem_singleton_self i₁⟩} := by
        ext ⟨i, hi⟩; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Subtype.mk.injEq]
        exact Finset.mem_singleton.mp hi
      rw [this, Finset.prod_singleton]
    rw [hProd]

set_option maxHeartbeats 1300000 in
private lemma sum_piFinset_eq_two {J : ℕ} {T : Finset (Fin J)} {i₁ i₂ : Fin J}
    (hne : i₁ ≠ i₂) (hT : T = {i₁, i₂}) (I : Fin J → Finset ℕ) (w : ℕ → ℂ) :
    (∑ u ∈ Fintype.piFinset (fun i : {i : Fin J // i ∈ T} => I i.1), w (∏ i : {i : Fin J // i ∈ T}, u i)) =
    ∑ p₁ ∈ I i₁, ∑ p₂ ∈ I i₂, w (p₁ * p₂) := by
  subst hT
  rw [← Finset.sum_product']
  let m₁ : {i : Fin J // i ∈ ({i₁, i₂} : Finset (Fin J))} := ⟨i₁, by simp⟩
  let m₂ : {i : Fin J // i ∈ ({i₁, i₂} : Finset (Fin J))} := ⟨i₂, by simp⟩
  have hmne : m₁ ≠ m₂ := fun h => hne (congrArg Subtype.val h)
  let e : ({i : Fin J // i ∈ ({i₁, i₂} : Finset (Fin J))} → ℕ) ≃ ℕ × ℕ :=
    { toFun := fun u => (u m₁, u m₂)
      invFun := fun p i => if i.1 = i₁ then p.1 else p.2
      left_inv := fun u => by
        ext ⟨i, hi⟩; dsimp only
        rcases Finset.mem_insert.mp hi with rfl | h2
        · simp [m₁]
        · have hEq : i = i₂ := Finset.mem_singleton.mp h2
          subst hEq; simp [hne.symm, m₂]
      right_inv := fun ⟨p₁, p₂⟩ => by simp [m₁, m₂, hne.symm] }
  refine Finset.sum_nbij e.toFun ?_ (fun _ _ _ _ h => e.injective h) ?_ ?_
  · intro u hu; exact Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mp hu m₁, Fintype.mem_piFinset.mp hu m₂⟩
  · intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    refine ⟨e.symm p, Fintype.mem_piFinset.mpr fun ⟨i, hi⟩ => ?_, e.apply_symm_apply p⟩
    dsimp [e]
    rcases Finset.mem_insert.mp hi with rfl | h2
    · simpa using hp1
    · have hEq : i = i₂ := Finset.mem_singleton.mp h2
      subst hEq; simpa [hne.symm] using hp2
  · intro u _
    have hUniv : (Finset.univ : Finset {i : Fin J // i ∈ ({i₁, i₂} : Finset (Fin J))}) = {m₁, m₂} := by
      ext ⟨i, hi⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff, m₁, m₂, Subtype.mk.injEq]
      exact Finset.mem_insert.mp hi |> Or.imp id Finset.mem_singleton.mp
    rw [hUniv, Finset.prod_pair hmne]

set_option maxHeartbeats 1300000 in
private lemma sum_piFinset_eq_three {J : ℕ} {T : Finset (Fin J)} {i₁ i₂ i₃ : Fin J}
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃) (hT : T = {i₁, i₂, i₃})
    (I : Fin J → Finset ℕ) (w : ℕ → ℂ) :
    (∑ u ∈ Fintype.piFinset (fun i : {i : Fin J // i ∈ T} => I i.1), w (∏ i : {i : Fin J // i ∈ T}, u i)) =
    ∑ p₁ ∈ I i₁, ∑ p₂ ∈ I i₂, ∑ p₃ ∈ I i₃, w (p₁ * p₂ * p₃) := by
  subst hT
  rw [← Finset.sum_product', ← Finset.sum_product']
  let m₁ : {i : Fin J // i ∈ ({i₁, i₂, i₃} : Finset (Fin J))} := ⟨i₁, by simp⟩
  let m₂ : {i : Fin J // i ∈ ({i₁, i₂, i₃} : Finset (Fin J))} := ⟨i₂, by simp⟩
  let m₃ : {i : Fin J // i ∈ ({i₁, i₂, i₃} : Finset (Fin J))} := ⟨i₃, by simp⟩
  have hm12 : m₁ ≠ m₂ := fun h => h12 (congrArg Subtype.val h)
  have hm13 : m₁ ≠ m₃ := fun h => h13 (congrArg Subtype.val h)
  have hm23 : m₂ ≠ m₃ := fun h => h23 (congrArg Subtype.val h)
  let e : ({i : Fin J // i ∈ ({i₁, i₂, i₃} : Finset (Fin J))} → ℕ) ≃ (ℕ × ℕ) × ℕ :=
    { toFun := fun u => ((u m₁, u m₂), u m₃)
      invFun := fun p i => if i.1 = i₁ then p.1.1 else if i.1 = i₂ then p.1.2 else p.2
      left_inv := fun u => by
        ext ⟨i, hi⟩; dsimp only
        rcases Finset.mem_insert.mp hi with rfl | h23'
        · simp [m₁]
        · rcases Finset.mem_insert.mp h23' with rfl | h3
          · simp [h12.symm, m₂]
          · have hEq : i = i₃ := Finset.mem_singleton.mp h3
            subst hEq; simp [h13.symm, h23.symm, m₃]
      right_inv := fun ⟨⟨p₁, p₂⟩, p₃⟩ => by simp [m₁, m₂, m₃, h12.symm, h13.symm, h23.symm] }
  refine Finset.sum_nbij e.toFun ?_ (fun _ _ _ _ h => e.injective h) ?_ ?_
  · intro u hu
    exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mp hu m₁, Fintype.mem_piFinset.mp hu m₂⟩,
      Fintype.mem_piFinset.mp hu m₃⟩
  · intro p hp
    obtain ⟨hp12, hp3⟩ := Finset.mem_product.mp hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp12
    refine ⟨e.symm p, Fintype.mem_piFinset.mpr fun ⟨i, hi⟩ => ?_, e.apply_symm_apply p⟩
    dsimp [e]
    rcases Finset.mem_insert.mp hi with rfl | h23'
    · simpa using hp1
    · rcases Finset.mem_insert.mp h23' with rfl | h3
      · simpa [h12.symm] using hp2
      · have hEq : i = i₃ := Finset.mem_singleton.mp h3
        subst hEq; simpa [h13.symm, h23.symm] using hp3
  · intro u _
    have hUniv : (Finset.univ : Finset {i : Fin J // i ∈ ({i₁, i₂, i₃} : Finset (Fin J))}) = {m₁, m₂, m₃} := by
      ext ⟨i, hi⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff, m₁, m₂, m₃, Subtype.mk.injEq]
      rcases Finset.mem_insert.mp hi with h1 | h23'
      · exact Or.inl h1
      · rcases Finset.mem_insert.mp h23' with h2 | h3
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Finset.mem_singleton.mp h3))
    rw [hUniv, Finset.prod_insert (by simp [hm12, hm13]), Finset.prod_pair hm23, ← Nat.mul_assoc]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private lemma sum_piFinset_card_le_three_eq_conv {J : ℕ} (T : Finset (Fin J))
    (P : Fin J → ℝ) (lo hi : Fin J → ℕ)
    (hT1 : 1 ≤ T.card) (hT3 : T.card ≤ 3)
    (hP1 : ∀ i, 1 ≤ P i) (hLo : ∀ i, ⌊P i⌋₊ < lo i) (hHi : ∀ i, hi i ≤ ⌊2 * P i⌋₊) :
    ∃ β : ℕ → ℂ, DivisorBounded 2 β ∧
      ∀ (w : ℕ → ℂ),
        (∑ v ∈ Fintype.piFinset (fun i : {i : Fin J // i ∈ T} => (Finset.Icc (lo i.1) (hi i.1)).filter Nat.Prime),
          w (∏ i : {i : Fin J // i ∈ T}, v i)) =
        ∑ m ∈ Finset.Ioc ⌊∏ i ∈ T, P i⌋₊ ⌊(2 : ℝ) ^ T.card * (∏ i ∈ T, P i)⌋₊, β m * w m := by
  have h1I : ∀ i : Fin J, ∀ p ∈ (Finset.Icc (lo i) (hi i)).filter Nat.Prime, 1 ≤ p := fun i p hp => by
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    have := hLo i; omega
  have hGtP : ∀ i : Fin J, ∀ p ∈ (Finset.Icc (lo i) (hi i)).filter Nat.Prime, P i < (p : ℝ) := fun i p hp => by
    have : (⌊P i⌋₊ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast (lt_of_lt_of_le (hLo i) (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1)
    linarith [Nat.lt_floor_add_one (P i)]
  have hLe2P : ∀ i : Fin J, ∀ p ∈ (Finset.Icc (lo i) (hi i)).filter Nat.Prime, (p : ℝ) ≤ 2 * P i := fun i p hp =>
    (Nat.cast_le.mpr ((Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2.trans (hHi i))).trans (Nat.floor_le (by linarith [hP1 i]))
  have hDiv1 : DivisorBounded 0 (fun _ : ℕ => (1 : ℂ)) := fun _ _ => by simp
  have hCase : T.card = 1 ∨ T.card = 2 ∨ T.card = 3 := by omega
  rcases hCase with h1 | h2 | h3
  · obtain ⟨i₁, rfl⟩ := Finset.card_eq_one.mp h1
    let I₁ := (Finset.Icc (lo i₁) (hi i₁)).filter Nat.Prime
    let β : ℕ → ℂ := fun m => if m ∈ I₁ then (1 : ℂ) else 0
    refine ⟨β, fun n hn => ?_, fun w => ?_⟩
    · have hd1 : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by
        exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩⟩)
      have hb : ‖β n‖ ≤ 1 := by dsimp [β]; split_ifs <;> simp
      exact hb.trans (Real.one_le_rpow hd1 (by norm_num))
    · rw [sum_piFinset_eq_one rfl (fun i => (Finset.Icc (lo i) (hi i)).filter Nat.Prime) w]
      simp only [Finset.card_singleton, pow_one, Finset.prod_singleton]
      have hSub : I₁ ⊆ Finset.Ioc ⌊P i₁⌋₊ ⌊2 * P i₁⌋₊ := fun p hp => by
        obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
        exact Finset.mem_Ioc.mpr ⟨lt_of_lt_of_le (hLo i₁) ha, hb.trans (hHi i₁)⟩
      rw [← Finset.sum_subset hSub]
      · exact Finset.sum_congr rfl fun p hp => by simp [β, hp]
      · intro m _ hnot; simp [β, hnot]
  · obtain ⟨i₁, i₂, hne, rfl⟩ := Finset.card_eq_two.mp h2
    let I₁ := (Finset.Icc (lo i₁) (hi i₁)).filter Nat.Prime
    let I₂ := (Finset.Icc (lo i₂) (hi i₂)).filter Nat.Prime
    let β : ℕ → ℂ := restrictedConv I₁ I₂ (fun _ => 1) (fun _ => 1)
    have hDivβ : DivisorBounded 2 β :=
      typeII_divisorBounded_mono (by norm_num : (0 : ℝ) + 0 + 1 ≤ 2)
        (divisorBounded_restrictedConv (I₁ := I₁) (I₂ := I₂) le_rfl le_rfl (h1I i₁) (h1I i₂) hDiv1 hDiv1)
    refine ⟨β, hDivβ, fun w => ?_⟩
    rw [sum_piFinset_eq_two hne rfl (fun i => (Finset.Icc (lo i) (hi i)).filter Nat.Prime) w]
    simp only [Finset.card_pair hne, Finset.prod_pair hne]
    have hMem : ∀ p₁ ∈ I₁, ∀ p₂ ∈ I₂, p₁ * p₂ ∈ Finset.Ioc ⌊P i₁ * P i₂⌋₊ ⌊(2 : ℝ) ^ 2 * (P i₁ * P i₂)⌋₊ := fun p₁ hp₁ p₂ hp₂ => by
      refine Finset.mem_Ioc.mpr ⟨?_, Nat.le_floor ?_⟩
      · exact_mod_cast (Nat.floor_le (by nlinarith [hP1 i₁, hP1 i₂])).trans_lt
          (mul_lt_mul'' (hGtP i₁ p₁ hp₁) (hGtP i₂ p₂ hp₂) (by linarith [hP1 i₁]) (by linarith [hP1 i₂]))
      · push_cast; linarith only [mul_le_mul (hLe2P i₁ p₁ hp₁) (hLe2P i₂ p₂ hp₂) (Nat.cast_nonneg _) (by linarith [hP1 i₁]),
          show (2 * P i₁) * (2 * P i₂) = (2 : ℝ) ^ 2 * (P i₁ * P i₂) by ring]
    simpa only [one_mul] using (sum_mul_eq_sum_restrictedConv (f₁ := fun _ => (1 : ℂ)) (f₂ := fun _ => (1 : ℂ)) (w := w) hMem)
  · obtain ⟨i₁, i₂, i₃, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp h3
    let I₁ := (Finset.Icc (lo i₁) (hi i₁)).filter Nat.Prime
    let I₂ := (Finset.Icc (lo i₂) (hi i₂)).filter Nat.Prime
    let I₃ := (Finset.Icc (lo i₃) (hi i₃)).filter Nat.Prime
    let J₁₂ := Finset.Icc 1 ⌊4 * (P i₁ * P i₂)⌋₊
    let β₁₂ : ℕ → ℂ := restrictedConv I₁ I₂ (fun _ => 1) (fun _ => 1)
    let β : ℕ → ℂ := restrictedConv J₁₂ I₃ β₁₂ (fun _ => 1)
    have hDiv12 : DivisorBounded 1 β₁₂ := by
      have := divisorBounded_restrictedConv (I₁ := I₁) (I₂ := I₂) le_rfl le_rfl (h1I i₁) (h1I i₂) hDiv1 hDiv1
      simpa only [zero_add] using this
    have hDivβ : DivisorBounded 2 β := by
      have := divisorBounded_restrictedConv (I₁ := J₁₂) (I₂ := I₃) (by norm_num) le_rfl
        (fun u hu => (Finset.mem_Icc.mp hu).1) (h1I i₃) hDiv12 hDiv1
      simpa only [show (1 : ℝ) + 0 + 1 = 2 by norm_num] using this
    refine ⟨β, hDivβ, fun w => ?_⟩
    rw [sum_piFinset_eq_three h12 h13 h23 rfl (fun i => (Finset.Icc (lo i) (hi i)).filter Nat.Prime) w]
    have hCard3 : ({i₁, i₂, i₃} : Finset (Fin J)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
    have hProd3 : ∏ i ∈ ({i₁, i₂, i₃} : Finset (Fin J)), P i = P i₁ * P i₂ * P i₃ := by
      rw [Finset.prod_insert (by simp [h12, h13]), Finset.prod_pair h23, mul_assoc]
    rw [hCard3, hProd3]
    have hMem12 : ∀ p₁ ∈ I₁, ∀ p₂ ∈ I₂, p₁ * p₂ ∈ J₁₂ := fun p₁ hp₁ p₂ hp₂ => by
      refine Finset.mem_Icc.mpr ⟨Nat.mul_pos (h1I i₁ p₁ hp₁) (h1I i₂ p₂ hp₂), Nat.le_floor ?_⟩
      push_cast; linarith only [mul_le_mul (hLe2P i₁ p₁ hp₁) (hLe2P i₂ p₂ hp₂) (Nat.cast_nonneg _) (by linarith [hP1 i₁]),
        show (2 * P i₁) * (2 * P i₂) = 4 * (P i₁ * P i₂) by ring]
    have hMemAll : ∀ u ∈ J₁₂, ∀ p₃ ∈ I₃,
        β₁₂ u ≠ 0 → u * p₃ ∈ Finset.Ioc ⌊P i₁ * P i₂ * P i₃⌋₊ ⌊(2 : ℝ) ^ 3 * (P i₁ * P i₂ * P i₃)⌋₊ := fun u hu p₃ hp₃ hβu => by
      have hex : ∃ p₁ ∈ I₁, ∃ p₂ ∈ I₂, p₁ * p₂ = u := by
        by_contra hall; push Not at hall; apply hβu; dsimp [β₁₂, restrictedConv]
        exact Finset.sum_eq_zero fun p₁ hp₁ => Finset.sum_eq_zero fun p₂ hp₂ => by simp [hall p₁ hp₁ p₂ hp₂]
      obtain ⟨p₁, hp₁, p₂, hp₂, rfl⟩ := hex
      have hule : ((p₁ * p₂ : ℕ) : ℝ) ≤ 4 * (P i₁ * P i₂) :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp hu).2).trans (Nat.floor_le (by nlinarith [hP1 i₁, hP1 i₂]))
      refine Finset.mem_Ioc.mpr ⟨?_, Nat.le_floor ?_⟩
      · have hgt1 : P i₁ * P i₂ < (p₁ : ℝ) * (p₂ : ℝ) :=
          mul_lt_mul'' (hGtP i₁ p₁ hp₁) (hGtP i₂ p₂ hp₂) (by linarith [hP1 i₁]) (by linarith [hP1 i₂])
        have hgt2 : P i₁ * P i₂ * P i₃ < ((p₁ * p₂ * p₃ : ℕ) : ℝ) := by
          push_cast; exact mul_lt_mul'' hgt1 (hGtP i₃ p₃ hp₃) (by nlinarith [hP1 i₁, hP1 i₂]) (by linarith [hP1 i₃])
        have hP123nn : 0 ≤ P i₁ * P i₂ * P i₃ := mul_nonneg (mul_nonneg (by linarith [hP1 i₁]) (by linarith [hP1 i₂])) (by linarith [hP1 i₃])
        exact_mod_cast (Nat.floor_le hP123nn).trans_lt hgt2
      · push_cast
        have hle := mul_le_mul (by push_cast at hule; exact hule) (hLe2P i₃ p₃ hp₃) (Nat.cast_nonneg _) (by nlinarith [hP1 i₁, hP1 i₂])
        linarith only [hle, show (4 * (P i₁ * P i₂)) * (2 * P i₃) = (2 : ℝ) ^ 3 * (P i₁ * P i₂ * P i₃) by ring]
    have hRhs :
        (∑ m ∈ Finset.Ioc ⌊P i₁ * P i₂ * P i₃⌋₊ ⌊(2 : ℝ) ^ 3 * (P i₁ * P i₂ * P i₃)⌋₊, β m * w m) =
        ∑ u ∈ J₁₂, ∑ p₃ ∈ I₃, β₁₂ u * w (u * p₃) := by
      dsimp [β, restrictedConv]
      simp_rw [Finset.sum_mul, ite_mul, zero_mul, mul_one]
      rw [Finset.sum_comm]
      have hSw :
          (∑ u ∈ J₁₂, ∑ m ∈ Finset.Ioc ⌊P i₁ * P i₂ * P i₃⌋₊ ⌊(2 : ℝ) ^ 3 * (P i₁ * P i₂ * P i₃)⌋₊,
            ∑ p₃ ∈ I₃, if u * p₃ = m then β₁₂ u * w m else 0) =
          ∑ u ∈ J₁₂, ∑ p₃ ∈ I₃,
            ∑ m ∈ Finset.Ioc ⌊P i₁ * P i₂ * P i₃⌋₊ ⌊(2 : ℝ) ^ 3 * (P i₁ * P i₂ * P i₃)⌋₊,
              if u * p₃ = m then β₁₂ u * w m else 0 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [hSw]
      refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun p₃ hp₃ => ?_
      rw [Finset.sum_ite_eq]
      by_cases hβu : β₁₂ u = 0
      · simp [hβu]
      · simp only [hMemAll u hu p₃ hp₃ hβu, ↓reduceIte]
    rw [hRhs]
    simp_rw [← Finset.mul_sum]
    simpa only [one_mul] using (sum_mul_eq_sum_restrictedConv (f₁ := fun _ => (1 : ℂ)) (f₂ := fun _ => (1 : ℂ))
      (w := fun u => ∑ p₃ ∈ I₃, w (u * p₃)) hMem12)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private lemma prime_subset_split_basic_le

    {a : ℤ} (ha : a ≠ 0) (J : ℕ) {ε A c₁ c₂ : ℝ}
    (hε : 0 < ε) (hA : 0 < A) (hc1 : 0 < c₁) (hc12 : c₁ ≤ c₂) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x Q₁ Q₂ : ℝ) (P : Fin J → ℝ) (lo hi : Fin J → ℕ) (S : Finset (Fin J)),
        16 ≤ x →
        MaynardModuliRegion x ε Q₁ Q₂ →
        x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂ →
        1 ≤ S.card → S.card ≤ 3 → 1 ≤ Sᶜ.card → Sᶜ.card ≤ 3 →
        (∀ i : Fin J, z1Param x ε ≤ P i) →
        c₁ * x ≤ (∏ i : Fin J, P i) → (∏ i : Fin J, P i) ≤ c₂ * x →
        x ^ ((5 : ℝ) / 2 * internalEps ε) * (Q₁ * Q₂) ≤ (∏ i ∈ S, P i) →
        (∏ i ∈ S, P i) ≤ x ^ ((4 : ℝ) / 7 - (5 : ℝ) / 2 * internalEps ε) →
        (∀ i : Fin J, ⌊P i⌋₊ < lo i) → (∀ i : Fin J, hi i ≤ ⌊2 * P i⌋₊) →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ n ∈ Fintype.piFinset (fun i : Fin J => (Finset.Icc (lo i) (hi i)).filter Nat.Prime),
              apWeightC a (q₁ * q₂) (∏ i : Fin J, n i)‖ ≤
          C * x / (Real.log x) ^ A := by
  obtain ⟨C₁, hC1, hB1⟩ := basicTypeII_one_prime ha hε hA (by norm_num : (0 : ℝ) ≤ 2) hc1 (by linarith) (c₂ := 4 * c₂)
  obtain ⟨C₂, hC2, hB2⟩ := basicTypeII_two_primes ha hε hA (by norm_num : (0 : ℝ) ≤ 2) hc1 (by linarith) (c₂ := 4 * c₂)
  obtain ⟨C₃, hC3, hB3⟩ := basicTypeII_three_primes ha hε hA (by norm_num : (0 : ℝ) ≤ 2) hc1 (by linarith) (c₂ := 4 * c₂)
  let C_max : ℝ := max C₁ (max C₂ C₃)
  have hCmaxPos : 0 < C_max := lt_of_lt_of_le hC1 (le_max_left _ _)
  refine ⟨3 * C_max, by positivity, ?_⟩
  intro x Q₁ Q₂ P lo hi S hx16 hReg hQlo hS1 hS3 hSc1 hSc3 hPz hProdLo hProdHi hNlo hNhi hLo hHi
  have hxPos : 0 < x := by linarith
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith)
  have hP1 : ∀ i : Fin J, 1 ≤ P i := fun i =>
    (Real.one_le_rpow (by linarith) (by linarith [(internalEps_props hε).1])).trans (hPz i)
  let N_S : ℝ := ∏ i ∈ S, P i
  let M_S : ℝ := ∏ i ∈ Sᶜ, P i
  have hNS1 : 1 ≤ N_S := by
    simpa only [Finset.prod_const_one] using typeII_prod_le_prod_nn (fun _ _ => zero_le_one) (fun i _ => hP1 i)
  have hMS1 : 1 ≤ M_S := by
    simpa only [Finset.prod_const_one] using typeII_prod_le_prod_nn (fun _ _ => zero_le_one) (fun i _ => hP1 i)
  have hNMprod : N_S * M_S = ∏ i : Fin J, P i := Finset.prod_mul_prod_compl S P
  obtain ⟨β, hDivβ, hConv⟩ := sum_piFinset_card_le_three_eq_conv Sᶜ P lo hi hSc1 hSc3 hP1 hLo hHi
  let I_P : Fin J → Finset ℕ := fun i => (Finset.Icc (lo i) (hi i)).filter Nat.Prime
  have hSplit : ∀ q : ℕ,
      (∑ n ∈ Fintype.piFinset I_P, apWeightC a q (∏ i : Fin J, n i)) =
      ∑ t ∈ Finset.range Sᶜ.card,
        ∑ u ∈ Fintype.piFinset (fun i : {i : Fin J // i ∈ S} => I_P i.1),
          ∑ m ∈ dyadicIoc ((2 : ℝ) ^ t * M_S), β m * apWeightC a q ((∏ i : {i : Fin J // i ∈ S}, u i) * m) := fun q => by
    rw [sum_piFinset_split_subset S I_P (fun r => apWeightC a q r)]
    have hIn : ∀ u ∈ Fintype.piFinset (fun i : {i : Fin J // i ∈ S} => I_P i.1),
        (∑ v ∈ Fintype.piFinset (fun i : {i : Fin J // i ∈ Sᶜ} => I_P i.1),
          apWeightC a q ((∏ i : {i : Fin J // i ∈ S}, u i) * (∏ i : {i : Fin J // i ∈ Sᶜ}, v i))) =
        ∑ t ∈ Finset.range Sᶜ.card, ∑ m ∈ dyadicIoc ((2 : ℝ) ^ t * M_S),
          β m * apWeightC a q ((∏ i : {i : Fin J // i ∈ S}, u i) * m) := fun u _ => by
      rw [hConv (fun m => apWeightC a q ((∏ i : {i : Fin J // i ∈ S}, u i) * m)),
        Ioc_pow2_eq_biUnion_dyadicIoc (by linarith) Sᶜ.card,
        Finset.sum_biUnion (pairwiseDisjoint_dyadicIoc_pow2 (by linarith) Sᶜ.card)]
    rw [Finset.sum_congr rfl hIn, Finset.sum_comm]
  have hEachT : ∀ t ∈ Finset.range Sᶜ.card,
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ u ∈ Fintype.piFinset (fun i : {i : Fin J // i ∈ S} => I_P i.1),
            ∑ m ∈ dyadicIoc ((2 : ℝ) ^ t * M_S), β m * apWeightC a (q₁ * q₂) ((∏ i : {i : Fin J // i ∈ S}, u i) * m)‖) ≤
      C_max * x / (Real.log x) ^ A := by
    intro t ht
    have htLt : t < Sᶜ.card := Finset.mem_range.mp ht
    let M' : ℝ := (2 : ℝ) ^ t * M_S
    have h2tGe1 : (1 : ℝ) ≤ (2 : ℝ) ^ t := one_le_pow₀ (by norm_num)
    have h2tLe4 : (2 : ℝ) ^ t ≤ 4 := (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show t ≤ 2 by omega)).trans_eq (by norm_num)
    have hM'1 : 1 ≤ M' := by dsimp [M']; nlinarith only [h2tGe1, hMS1]
    have hNMn : 0 ≤ N_S * M_S := by nlinarith only [hNS1, hMS1]
    have hNM'lo : c₁ * x ≤ N_S * M' := by
      dsimp [M']; rw [show N_S * ((2 : ℝ) ^ t * M_S) = (2 : ℝ) ^ t * (N_S * M_S) by ring]
      nlinarith only [hProdLo, hNMprod, h2tGe1, hNMn]
    have hNM'hi : N_S * M' ≤ 4 * c₂ * x := by
      dsimp [M']; rw [show N_S * ((2 : ℝ) ^ t * M_S) = (2 : ℝ) ^ t * (N_S * M_S) by ring]
      nlinarith only [hProdHi, hNMprod, h2tLe4, hNMn]
    have hScase : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
    rcases hScase with hs1 | hs2 | hs3
    · obtain ⟨i₁, hSeq⟩ := Finset.card_eq_one.mp hs1
      have hNSe : N_S = P i₁ := by dsimp [N_S]; rw [hSeq, Finset.prod_singleton]
      have hRewrite : ∀ q : ℕ,
          (∑ u ∈ Fintype.piFinset (fun i : {i : Fin J // i ∈ S} => I_P i.1),
            ∑ m ∈ dyadicIoc M', β m * apWeightC a q ((∏ i : {i : Fin J // i ∈ S}, u i) * m)) =
          ∑ p ∈ (Finset.Icc (lo i₁) (hi i₁)).filter Nat.Prime, ∑ m ∈ dyadicIoc M', β m * apWeightC a q (p * m) := fun q =>
        sum_piFinset_eq_one hSeq I_P (fun r => ∑ m ∈ dyadicIoc M', β m * apWeightC a q (r * m))
      dsimp only [M'] at hRewrite
      simp_rw [hRewrite]
      rw [hNSe] at hNM'lo hNM'hi
      exact (hB1 x Q₁ Q₂ (P i₁) M' (lo i₁) (hi i₁) β hx16 hReg hQlo hM'1 hNM'lo hNM'hi
        (hNSe ▸ hNlo) (hNSe ▸ hNhi) (hLo i₁) (hHi i₁) hDivβ).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hxPos.le) (by positivity))
    · obtain ⟨i₁, i₂, hne, hSeq⟩ := Finset.card_eq_two.mp hs2
      have hNSe : N_S = P i₁ * P i₂ := by dsimp [N_S]; rw [hSeq, Finset.prod_pair hne]
      have hRewrite : ∀ q : ℕ,
          (∑ u ∈ Fintype.piFinset (fun i : {i : Fin J // i ∈ S} => I_P i.1),
            ∑ m ∈ dyadicIoc M', β m * apWeightC a q ((∏ i : {i : Fin J // i ∈ S}, u i) * m)) =
          ∑ p₁ ∈ (Finset.Icc (lo i₁) (hi i₁)).filter Nat.Prime,
            ∑ p₂ ∈ (Finset.Icc (lo i₂) (hi i₂)).filter Nat.Prime,
              ∑ m ∈ dyadicIoc M', β m * apWeightC a q (p₁ * p₂ * m) := fun q =>
        sum_piFinset_eq_two hne hSeq I_P (fun r => ∑ m ∈ dyadicIoc M', β m * apWeightC a q (r * m))
      dsimp only [M'] at hRewrite
      simp_rw [hRewrite]
      rw [hNSe] at hNM'lo hNM'hi
      exact (hB2 x Q₁ Q₂ (P i₁) (P i₂) M' (lo i₁) (hi i₁) (lo i₂) (hi i₂) β hx16 hReg hQlo
        (hPz i₁) (hPz i₂) hM'1 hNM'lo hNM'hi (hNSe ▸ hNlo) (hNSe ▸ hNhi)
        (hLo i₁) (hHi i₁) (hLo i₂) (hHi i₂) hDivβ).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ((le_max_left C₂ C₃).trans (le_max_right C₁ _)) hxPos.le) (by positivity))
    · obtain ⟨i₁, i₂, i₃, h12, h13, h23, hSeq⟩ := Finset.card_eq_three.mp hs3
      have hNSe : N_S = P i₁ * P i₂ * P i₃ := by
        dsimp [N_S]; rw [hSeq, Finset.prod_insert (by simp [h12, h13]), Finset.prod_pair h23, mul_assoc]
      have hRewrite : ∀ q : ℕ,
          (∑ u ∈ Fintype.piFinset (fun i : {i : Fin J // i ∈ S} => I_P i.1),
            ∑ m ∈ dyadicIoc M', β m * apWeightC a q ((∏ i : {i : Fin J // i ∈ S}, u i) * m)) =
          ∑ p₁ ∈ (Finset.Icc (lo i₁) (hi i₁)).filter Nat.Prime,
            ∑ p₂ ∈ (Finset.Icc (lo i₂) (hi i₂)).filter Nat.Prime,
              ∑ p₃ ∈ (Finset.Icc (lo i₃) (hi i₃)).filter Nat.Prime,
                ∑ m ∈ dyadicIoc M', β m * apWeightC a q (p₁ * p₂ * p₃ * m) := fun q =>
        sum_piFinset_eq_three h12 h13 h23 hSeq I_P (fun r => ∑ m ∈ dyadicIoc M', β m * apWeightC a q (r * m))
      dsimp only [M'] at hRewrite
      simp_rw [hRewrite]
      rw [hNSe] at hNM'lo hNM'hi
      exact (hB3 x Q₁ Q₂ (P i₁) (P i₂) (P i₃) M' (lo i₁) (hi i₁) (lo i₂) (hi i₂) (lo i₃) (hi i₃) β
        hx16 hReg hQlo (hPz i₁) (hPz i₂) (hPz i₃) hM'1 hNM'lo hNM'hi (hNSe ▸ hNlo) (hNSe ▸ hNhi)
        (hLo i₁) (hHi i₁) (hLo i₂) (hHi i₂) (hLo i₃) (hHi i₃) hDivβ).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ((le_max_right C₂ C₃).trans (le_max_right C₁ _)) hxPos.le) (by positivity))
  dsimp only [I_P] at hSplit
  simp_rw [hSplit]
  have hSwap :
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ∑ t ∈ Finset.range Sᶜ.card,
            ‖∑ u ∈ Fintype.piFinset (fun i : {i : Fin J // i ∈ S} => I_P i.1),
              ∑ m ∈ dyadicIoc ((2 : ℝ) ^ t * M_S), β m * apWeightC a (q₁ * q₂) ((∏ i : {i : Fin J // i ∈ S}, u i) * m)‖) =
      ∑ t ∈ Finset.range Sᶜ.card,
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ u ∈ Fintype.piFinset (fun i : {i : Fin J // i ∈ S} => I_P i.1),
              ∑ m ∈ dyadicIoc ((2 : ℝ) ^ t * M_S), β m * apWeightC a (q₁ * q₂) ((∏ i : {i : Fin J // i ∈ S}, u i) * m)‖ := by
    calc _ = ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
              ∑ t ∈ Finset.range Sᶜ.card, ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs), _ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  calc
    _ ≤ ∑ t ∈ Finset.range Sᶜ.card, (C_max * x / (Real.log x) ^ A) :=
      ((Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => norm_sum_le _ _).trans_eq hSwap).trans
        (Finset.sum_le_sum hEachT)
    _ = (Sᶜ.card : ℝ) * (C_max * x / (Real.log x) ^ A) := by simp
    _ ≤ 3 * (C_max * x / (Real.log x) ^ A) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hSc3) (by positivity)
    _ = 3 * C_max * x / (Real.log x) ^ A := by ring

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private lemma prime_subset_split_zhang_le

    {a : ℤ} (ha : a ≠ 0) (J : ℕ) {ε A c₁ c₂ : ℝ}
    (hε : 0 < ε) (hA : 0 < A) (hc1 : 0 < c₁) (hc12 : c₁ ≤ c₂) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x Q₁ Q₂ : ℝ) (P : Fin J → ℝ) (lo hi : Fin J → ℕ) (S : Finset (Fin J)),
        16 ≤ x →
        MaynardModuliRegion x ε Q₁ Q₂ →
        x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂ →
        1 ≤ S.card → S.card ≤ 3 → 1 ≤ Sᶜ.card → Sᶜ.card ≤ 3 →
        (∀ i : Fin J, z1Param x ε ≤ P i) →
        c₁ * x ≤ (∏ i : Fin J, P i) → (∏ i : Fin J, P i) ≤ c₂ * x →
        x ^ (1 - 3 * internalEps ε) / (Q₁ * Q₂) ≤ (∏ i ∈ S, P i) →
        (∏ i ∈ S, P i) ≤ x ^ ((5 : ℝ) / 2 * internalEps ε) * (Q₁ * Q₂) →
        (∀ i : Fin J, ⌊P i⌋₊ < lo i) → (∀ i : Fin J, hi i ≤ ⌊2 * P i⌋₊) →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ n ∈ Fintype.piFinset (fun i : Fin J => (Finset.Icc (lo i) (hi i)).filter Nat.Prime),
              apWeightC a (q₁ * q₂) (∏ i : Fin J, n i)‖ ≤
          C * x / (Real.log x) ^ A := by
  obtain ⟨C₁, hC1, hZ1⟩ := zhangTypeII_one_prime ha hε hA (by norm_num : (0 : ℝ) ≤ 2) hc1 (by linarith) (c₂ := 4 * c₂)
  obtain ⟨C₂, hC2, hZ2⟩ := zhangTypeII_two_primes ha hε hA (by norm_num : (0 : ℝ) ≤ 2) hc1 (by linarith) (c₂ := 4 * c₂)
  obtain ⟨C₃, hC3, hZ3⟩ := zhangTypeII_three_primes ha hε hA (by norm_num : (0 : ℝ) ≤ 2) hc1 (by linarith) (c₂ := 4 * c₂)
  let C_max : ℝ := max C₁ (max C₂ C₃)
  have hCmaxPos : 0 < C_max := lt_of_lt_of_le hC1 (le_max_left _ _)
  refine ⟨3 * C_max, by positivity, ?_⟩
  intro x Q₁ Q₂ P lo hi S hx16 hReg hQlo hS1 hS3 hSc1 hSc3 hPz hProdLo hProdHi hNlo hNhi hLo hHi
  have hxPos : 0 < x := by linarith
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith)
  have hP1 : ∀ i : Fin J, 1 ≤ P i := fun i =>
    (Real.one_le_rpow (by linarith) (by linarith [(internalEps_props hε).1])).trans (hPz i)
  let N_S : ℝ := ∏ i ∈ S, P i
  let M_S : ℝ := ∏ i ∈ Sᶜ, P i
  have hNS1 : 1 ≤ N_S := by
    simpa only [Finset.prod_const_one] using typeII_prod_le_prod_nn (fun _ _ => zero_le_one) (fun i _ => hP1 i)
  have hMS1 : 1 ≤ M_S := by
    simpa only [Finset.prod_const_one] using typeII_prod_le_prod_nn (fun _ _ => zero_le_one) (fun i _ => hP1 i)
  have hNMprod : N_S * M_S = ∏ i : Fin J, P i := Finset.prod_mul_prod_compl S P
  obtain ⟨β, hDivβ, hConv⟩ := sum_piFinset_card_le_three_eq_conv Sᶜ P lo hi hSc1 hSc3 hP1 hLo hHi
  let I_P : Fin J → Finset ℕ := fun i => (Finset.Icc (lo i) (hi i)).filter Nat.Prime
  have hSplit : ∀ q : ℕ,
      (∑ n ∈ Fintype.piFinset I_P, apWeightC a q (∏ i : Fin J, n i)) =
      ∑ t ∈ Finset.range Sᶜ.card,
        ∑ u ∈ Fintype.piFinset (fun i : {i : Fin J // i ∈ S} => I_P i.1),
          ∑ m ∈ dyadicIoc ((2 : ℝ) ^ t * M_S), β m * apWeightC a q ((∏ i : {i : Fin J // i ∈ S}, u i) * m) := fun q => by
    rw [sum_piFinset_split_subset S I_P (fun r => apWeightC a q r)]
    have hIn : ∀ u ∈ Fintype.piFinset (fun i : {i : Fin J // i ∈ S} => I_P i.1),
        (∑ v ∈ Fintype.piFinset (fun i : {i : Fin J // i ∈ Sᶜ} => I_P i.1),
          apWeightC a q ((∏ i : {i : Fin J // i ∈ S}, u i) * (∏ i : {i : Fin J // i ∈ Sᶜ}, v i))) =
        ∑ t ∈ Finset.range Sᶜ.card, ∑ m ∈ dyadicIoc ((2 : ℝ) ^ t * M_S),
          β m * apWeightC a q ((∏ i : {i : Fin J // i ∈ S}, u i) * m) := fun u _ => by
      rw [hConv (fun m => apWeightC a q ((∏ i : {i : Fin J // i ∈ S}, u i) * m)),
        Ioc_pow2_eq_biUnion_dyadicIoc (by linarith) Sᶜ.card,
        Finset.sum_biUnion (pairwiseDisjoint_dyadicIoc_pow2 (by linarith) Sᶜ.card)]
    rw [Finset.sum_congr rfl hIn, Finset.sum_comm]
  have hEachT : ∀ t ∈ Finset.range Sᶜ.card,
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ u ∈ Fintype.piFinset (fun i : {i : Fin J // i ∈ S} => I_P i.1),
            ∑ m ∈ dyadicIoc ((2 : ℝ) ^ t * M_S), β m * apWeightC a (q₁ * q₂) ((∏ i : {i : Fin J // i ∈ S}, u i) * m)‖) ≤
      C_max * x / (Real.log x) ^ A := by
    intro t ht
    have htLt : t < Sᶜ.card := Finset.mem_range.mp ht
    let M' : ℝ := (2 : ℝ) ^ t * M_S
    have h2tGe1 : (1 : ℝ) ≤ (2 : ℝ) ^ t := one_le_pow₀ (by norm_num)
    have h2tLe4 : (2 : ℝ) ^ t ≤ 4 := (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show t ≤ 2 by omega)).trans_eq (by norm_num)
    have hM'1 : 1 ≤ M' := by dsimp [M']; nlinarith only [h2tGe1, hMS1]
    have hNMn : 0 ≤ N_S * M_S := by nlinarith only [hNS1, hMS1]
    have hNM'lo : c₁ * x ≤ N_S * M' := by
      dsimp [M']; rw [show N_S * ((2 : ℝ) ^ t * M_S) = (2 : ℝ) ^ t * (N_S * M_S) by ring]
      nlinarith only [hProdLo, hNMprod, h2tGe1, hNMn]
    have hNM'hi : N_S * M' ≤ 4 * c₂ * x := by
      dsimp [M']; rw [show N_S * ((2 : ℝ) ^ t * M_S) = (2 : ℝ) ^ t * (N_S * M_S) by ring]
      nlinarith only [hProdHi, hNMprod, h2tLe4, hNMn]
    have hScase : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
    rcases hScase with hs1 | hs2 | hs3
    · obtain ⟨i₁, hSeq⟩ := Finset.card_eq_one.mp hs1
      have hNSe : N_S = P i₁ := by dsimp [N_S]; rw [hSeq, Finset.prod_singleton]
      have hRewrite : ∀ q : ℕ,
          (∑ u ∈ Fintype.piFinset (fun i : {i : Fin J // i ∈ S} => I_P i.1),
            ∑ m ∈ dyadicIoc M', β m * apWeightC a q ((∏ i : {i : Fin J // i ∈ S}, u i) * m)) =
          ∑ p ∈ (Finset.Icc (lo i₁) (hi i₁)).filter Nat.Prime, ∑ m ∈ dyadicIoc M', β m * apWeightC a q (p * m) := fun q =>
        sum_piFinset_eq_one hSeq I_P (fun r => ∑ m ∈ dyadicIoc M', β m * apWeightC a q (r * m))
      dsimp only [M'] at hRewrite
      simp_rw [hRewrite]
      rw [hNSe] at hNM'lo hNM'hi
      exact (hZ1 x Q₁ Q₂ (P i₁) M' (lo i₁) (hi i₁) β hx16 hReg hQlo hM'1 hNM'lo hNM'hi
        (hNSe ▸ hNlo) (hNSe ▸ hNhi) (hLo i₁) (hHi i₁) hDivβ).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hxPos.le) (by positivity))
    · obtain ⟨i₁, i₂, hne, hSeq⟩ := Finset.card_eq_two.mp hs2
      have hNSe : N_S = P i₁ * P i₂ := by dsimp [N_S]; rw [hSeq, Finset.prod_pair hne]
      have hRewrite : ∀ q : ℕ,
          (∑ u ∈ Fintype.piFinset (fun i : {i : Fin J // i ∈ S} => I_P i.1),
            ∑ m ∈ dyadicIoc M', β m * apWeightC a q ((∏ i : {i : Fin J // i ∈ S}, u i) * m)) =
          ∑ p₁ ∈ (Finset.Icc (lo i₁) (hi i₁)).filter Nat.Prime,
            ∑ p₂ ∈ (Finset.Icc (lo i₂) (hi i₂)).filter Nat.Prime,
              ∑ m ∈ dyadicIoc M', β m * apWeightC a q (p₁ * p₂ * m) := fun q =>
        sum_piFinset_eq_two hne hSeq I_P (fun r => ∑ m ∈ dyadicIoc M', β m * apWeightC a q (r * m))
      dsimp only [M'] at hRewrite
      simp_rw [hRewrite]
      rw [hNSe] at hNM'lo hNM'hi
      exact (hZ2 x Q₁ Q₂ (P i₁) (P i₂) M' (lo i₁) (hi i₁) (lo i₂) (hi i₂) β hx16 hReg hQlo
        (hPz i₁) (hPz i₂) hM'1 hNM'lo hNM'hi (hNSe ▸ hNlo) (hNSe ▸ hNhi)
        (hLo i₁) (hHi i₁) (hLo i₂) (hHi i₂) hDivβ).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ((le_max_left C₂ C₃).trans (le_max_right C₁ _)) hxPos.le) (by positivity))
    · obtain ⟨i₁, i₂, i₃, h12, h13, h23, hSeq⟩ := Finset.card_eq_three.mp hs3
      have hNSe : N_S = P i₁ * P i₂ * P i₃ := by
        dsimp [N_S]; rw [hSeq, Finset.prod_insert (by simp [h12, h13]), Finset.prod_pair h23, mul_assoc]
      have hRewrite : ∀ q : ℕ,
          (∑ u ∈ Fintype.piFinset (fun i : {i : Fin J // i ∈ S} => I_P i.1),
            ∑ m ∈ dyadicIoc M', β m * apWeightC a q ((∏ i : {i : Fin J // i ∈ S}, u i) * m)) =
          ∑ p₁ ∈ (Finset.Icc (lo i₁) (hi i₁)).filter Nat.Prime,
            ∑ p₂ ∈ (Finset.Icc (lo i₂) (hi i₂)).filter Nat.Prime,
              ∑ p₃ ∈ (Finset.Icc (lo i₃) (hi i₃)).filter Nat.Prime,
                ∑ m ∈ dyadicIoc M', β m * apWeightC a q (p₁ * p₂ * p₃ * m) := fun q =>
        sum_piFinset_eq_three h12 h13 h23 hSeq I_P (fun r => ∑ m ∈ dyadicIoc M', β m * apWeightC a q (r * m))
      dsimp only [M'] at hRewrite
      simp_rw [hRewrite]
      rw [hNSe] at hNM'lo hNM'hi
      exact (hZ3 x Q₁ Q₂ (P i₁) (P i₂) (P i₃) M' (lo i₁) (hi i₁) (lo i₂) (hi i₂) (lo i₃) (hi i₃) β
        hx16 hReg hQlo (hPz i₁) (hPz i₂) (hPz i₃) hM'1 hNM'lo hNM'hi (hNSe ▸ hNlo) (hNSe ▸ hNhi)
        (hLo i₁) (hHi i₁) (hLo i₂) (hHi i₂) (hLo i₃) (hHi i₃) hDivβ).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ((le_max_right C₂ C₃).trans (le_max_right C₁ _)) hxPos.le) (by positivity))
  dsimp only [I_P] at hSplit
  simp_rw [hSplit]
  have hSwap :
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ∑ t ∈ Finset.range Sᶜ.card,
            ‖∑ u ∈ Fintype.piFinset (fun i : {i : Fin J // i ∈ S} => I_P i.1),
              ∑ m ∈ dyadicIoc ((2 : ℝ) ^ t * M_S), β m * apWeightC a (q₁ * q₂) ((∏ i : {i : Fin J // i ∈ S}, u i) * m)‖) =
      ∑ t ∈ Finset.range Sᶜ.card,
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ u ∈ Fintype.piFinset (fun i : {i : Fin J // i ∈ S} => I_P i.1),
              ∑ m ∈ dyadicIoc ((2 : ℝ) ^ t * M_S), β m * apWeightC a (q₁ * q₂) ((∏ i : {i : Fin J // i ∈ S}, u i) * m)‖ := by
    calc _ = ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
              ∑ t ∈ Finset.range Sᶜ.card, ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs), _ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  calc
    _ ≤ ∑ t ∈ Finset.range Sᶜ.card, (C_max * x / (Real.log x) ^ A) :=
      ((Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => norm_sum_le _ _).trans_eq hSwap).trans
        (Finset.sum_le_sum hEachT)
    _ = (Sᶜ.card : ℝ) * (C_max * x / (Real.log x) ^ A) := by simp
    _ ≤ 3 * (C_max * x / (Real.log x) ^ A) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hSc3) (by positivity)
    _ = 3 * C_max * x / (Real.log x) ^ A := by ring

set_option maxHeartbeats 2100000 in
lemma typeII_prime_box_small_x_le
    {a : ℤ} {J : ℕ} {A c₂ X₀ x Q₁ Q₂ : ℝ} {P : Fin J → ℝ} {constraints : List (MonomialConstraint J)}
    (hA : 0 < A) (hc2 : 0 < c₂) (hx16 : 16 ≤ x) (hxLt : x < X₀)
    (hQ1 : 1 ≤ Q₁) (hQ2 : 1 ≤ Q₂) (hQleX : Q₁ * Q₂ ≤ x)
    (hP1 : ∀ i : Fin J, 1 ≤ P i) (hProdHi : (∏ i : Fin J, P i) ≤ c₂ * x) :
    ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
        ‖∑ n ∈ (dyadicBox P).filter (fun n => (∀ i : Fin J, (n i).Prime) ∧ ∀ c ∈ constraints, c.holds n),
          apWeightC a (q₁ * q₂) (∏ i : Fin J, n i)‖ ≤
      (8 * (2 : ℝ) ^ J * c₂ * X₀ ^ 2 * (Real.log X₀) ^ A) * x / (Real.log x) ^ A := by
  have hxPos : 0 < x := by linarith
  have hX0pos : 0 < X₀ := by linarith
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith)
  have hQ1leX : Q₁ ≤ x := (by nlinarith only [hQ1, hQ2] : Q₁ ≤ Q₁ * Q₂).trans hQleX
  have hQ2leX : Q₂ ≤ x := (by nlinarith only [hQ1, hQ2] : Q₂ ≤ Q₁ * Q₂).trans hQleX
  have hCardQ : ∀ Q : ℝ, 1 ≤ Q → Q ≤ x →
      (((dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs)).card : ℝ) ≤ 2 * X₀ := fun Q hQ hQle => by
    have hSub : (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs) ⊆ Finset.Icc 1 ⌊2 * Q⌋₊ := fun q hq => by
      obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1; exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
    have h1 : (((dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs)).card : ℝ) ≤ 2 * Q :=
      (Nat.cast_le.mpr ((Finset.card_le_card hSub).trans_eq (by simp [Nat.card_Icc]))).trans (Nat.floor_le (by linarith))
    linarith only [h1, hQle, hxLt]
  have hCardBox : ((dyadicBox P).card : ℝ) ≤ (2 : ℝ) ^ J * c₂ * x := by
    have h1 : ((dyadicBox P).card : ℝ) = ∏ i : Fin J, ((dyadicIoc (P i)).card : ℝ) := by
      dsimp [dyadicBox]; rw [Fintype.card_piFinset, Nat.cast_prod]
    have h2 : (∏ i : Fin J, ((dyadicIoc (P i)).card : ℝ)) ≤ ∏ i : Fin J, (2 * P i) :=
      typeII_prod_le_prod_nn (fun i _ => Nat.cast_nonneg _) fun i _ => by
        have hSub : dyadicIoc (P i) ⊆ Finset.Icc 1 ⌊2 * P i⌋₊ := fun u hu => by
          obtain ⟨a, b⟩ := Finset.mem_Ioc.mp hu; exact Finset.mem_Icc.mpr ⟨by omega, b⟩
        exact (Nat.cast_le.mpr ((Finset.card_le_card hSub).trans_eq (by simp [Nat.card_Icc]))).trans
          (Nat.floor_le (by linarith [hP1 i]))
    rw [h1]
    calc _ ≤ ∏ i : Fin J, (2 * P i) := h2
      _ = (2 : ℝ) ^ J * (∏ i : Fin J, P i) := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
      _ ≤ (2 : ℝ) ^ J * (c₂ * x) := mul_le_mul_of_nonneg_left hProdHi (by positivity)
      _ = (2 : ℝ) ^ J * c₂ * x := by ring
  have hEachQ : ∀ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∀ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
        ‖∑ n ∈ (dyadicBox P).filter (fun n => (∀ i : Fin J, (n i).Prime) ∧ ∀ c ∈ constraints, c.holds n),
          apWeightC a (q₁ * q₂) (∏ i : Fin J, n i)‖ ≤
        2 * (2 : ℝ) ^ J * c₂ * x := by
    intro q₁ hq1 q₂ hq2
    have hq1_1 : 1 ≤ q₁ := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq1).1).1; omega
    have hq2_1 : 1 ≤ q₂ := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq2).1).1; omega
    have hAp2 : ∀ r, ‖apWeightC a (q₁ * q₂) r‖ ≤ 2 := fun r => by
      have hphi1 : (1 : ℝ) ≤ ((q₁ * q₂).totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by nlinarith)
      have h1 := norm_apWeightC_le a (q₁ * q₂) r
      have h2 : (1 : ℝ) / ((q₁ * q₂).totient : ℝ) ≤ 1 := div_le_one_of_le₀ hphi1 (by positivity)
      have h3 : (if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((r : ℤ) - a) then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
      linarith
    calc
      _ ≤ ∑ _n ∈ (dyadicBox P).filter (fun n => (∀ i : Fin J, (n i).Prime) ∧ ∀ c ∈ constraints, c.holds n), (2 : ℝ) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => hAp2 _)
      _ = ((((dyadicBox P).filter (fun n => (∀ i : Fin J, (n i).Prime) ∧ ∀ c ∈ constraints, c.holds n)).card : ℝ)) * 2 := by simp
      _ ≤ ((dyadicBox P).card : ℝ) * 2 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))) (by norm_num)
      _ ≤ ((2 : ℝ) ^ J * c₂ * x) * 2 := mul_le_mul_of_nonneg_right hCardBox (by norm_num)
      _ = 2 * (2 : ℝ) ^ J * c₂ * x := by ring
  have hLogPow : (Real.log x) ^ A ≤ (Real.log X₀) ^ A :=
    Real.rpow_le_rpow hlogPos.le (Real.log_le_log hxPos hxLt.le) hA.le
  have hSumLe : _ ≤ (2 * X₀) * (2 * X₀) * (2 * (2 : ℝ) ^ J * c₂ * x) :=
    (Finset.sum_le_sum fun q₁ hq1 => Finset.sum_le_sum fun q₂ hq2 => hEachQ q₁ hq1 q₂ hq2).trans (by
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (hCardQ Q₁ hQ1 hQ1leX) (hCardQ Q₂ hQ2 hQ2leX) (Nat.cast_nonneg _) (by positivity))
        (by positivity))
  refine hSumLe.trans ?_
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogPos A)]
  calc (2 * X₀) * (2 * X₀) * (2 * (2 : ℝ) ^ J * c₂ * x) * (Real.log x) ^ A
        = 8 * (2 : ℝ) ^ J * c₂ * X₀ ^ 2 * x * (Real.log x) ^ A := by ring
    _ ≤ 8 * (2 : ℝ) ^ J * c₂ * X₀ ^ 2 * x * (Real.log X₀) ^ A := mul_le_mul_of_nonneg_left hLogPow (by positivity)
    _ = (8 * (2 : ℝ) ^ J * c₂ * X₀ ^ 2 * (Real.log X₀) ^ A) * x := by ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem typeII_prime_box_of_engines

    {a : ℤ} (ha : a ≠ 0) (J W_max : ℕ) {ε A c₁ c₂ : ℝ}
    (hε : 0 < ε) (hA : 0 < A) (hc1 : 0 < c₁) (hc12 : c₁ ≤ c₂) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x Q₁ Q₂ : ℝ) (P : Fin J → ℝ) (constraints : List (MonomialConstraint J)) (S : Finset (Fin J)),
        16 ≤ x →
        MaynardModuliRegion x ε Q₁ Q₂ →
        x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂ →
        (∀ i : Fin J, z1Param x ε ≤ P i) →
        c₁ * x ≤ (∏ i : Fin J, P i) → (∏ i : Fin J, P i) ≤ c₂ * x →
        z2Param x ε ≤ (∏ i ∈ S, P i) → (∏ i ∈ S, P i) ≤ z3Param x ε →
        (constraints.map MonomialConstraint.sepWidth).sum ≤ W_max →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ n ∈ (dyadicBox P).filter (fun n => (∀ i : Fin J, (n i).Prime) ∧ ∀ c ∈ constraints, c.holds n),
              apWeightC a (q₁ * q₂) (∏ i : Fin J, n i)‖ ≤
          C * x / (Real.log x) ^ A := by
  let ε₁ : ℝ := internalEps ε
  obtain ⟨hε1Pos, hε1Le, _⟩ := internalEps_props hε
  let C_K : ℕ := ⌈2 * A + (2 : ℝ) ^ (4 * 0 + 2 * J) + 300⌉₊
  obtain ⟨C_err, hCerrPos, x_sep, hxSep16, hSep⟩ :=
    separation_monomial_apC (r := J) 0 W_max a A c₂ hA (lt_of_lt_of_le hc1 hc12)
  let A_box : ℝ := A + ((J * C_K : ℕ) : ℝ)
  have hAboxPos : 0 < A_box := by dsimp [A_box]; positivity
  obtain ⟨C_bas, hCbasPos, hBas⟩ := prime_subset_split_basic_le ha J hε hAboxPos hc1 hc12
  obtain ⟨C_zh, hCzhPos, hZh⟩ := prime_subset_split_zhang_le ha J hε hAboxPos hc1 hc12
  have hEv : ∀ᶠ x : ℝ in atTop,
      (Real.log x) ^ C_K ≤ x ^ ((1 : ℝ) / 7) ∧
      max (1 / c₁) c₂ ≤ x ^ (ε₁ / 2) ∧
      (1 / c₁) < x ^ ((3 : ℝ) / 7) := by
    have h1 : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ C_K ≤ x ^ ((1 : ℝ) / 7) := by
      have ho := (isLittleO_log_rpow_rpow_atTop (C_K : ℝ) (by norm_num : (0 : ℝ) < 1 / 7)).bound (by norm_num : (0 : ℝ) < 1)
      filter_upwards [ho, eventually_ge_atTop (16 : ℝ)] with x hx hx16
      have hlogPos : 0 < Real.log x := Real.log_pos (by linarith)
      simpa only [Real.norm_eq_abs, Real.rpow_natCast, abs_of_nonneg (pow_nonneg hlogPos.le _),
        abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) _), one_mul] using hx
    have h2 := (tendsto_rpow_atTop (by positivity : 0 < ε₁ / 2)).eventually_ge_atTop (max (1 / c₁) c₂)
    have h3 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 7)).eventually_gt_atTop (1 / c₁)
    filter_upwards [h1, h2, h3] with x a1 a2 a3
    exact ⟨a1, a2, a3⟩
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.mp hEv
  let X₀ : ℝ := max x_sep x₁
  let C_box : ℝ := max C_bas C_zh
  let C_big : ℝ := C_err + C_box
  let C_small : ℝ := 8 * (2 : ℝ) ^ J * c₂ * X₀ ^ 2 * (Real.log X₀) ^ A + 1
  have hCbigPos : 0 < C_big := by dsimp [C_big, C_box]; linarith [le_max_left C_bas C_zh]
  refine ⟨max C_big C_small, lt_of_lt_of_le hCbigPos (le_max_left _ _), ?_⟩
  intro x Q₁ Q₂ P constraints S hx16 hReg hQlo hPz hProdLo hProdHi hNSlo hNShi hWsum
  have hxPos : 0 < x := by linarith
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith)
  have hP1 : ∀ i : Fin J, 1 ≤ P i := fun i =>
    (Real.one_le_rpow (by linarith) (by linarith)).trans (hPz i)
  have hQ11 : Q₁ * Q₂ ≤ x ^ ((11 : ℝ) / 21) :=
    (maynardModuliRegion_smallTypeII_bounds hx16 hReg).1.le.trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  by_cases hxBig : X₀ ≤ x
  · have hxSep : x_sep ≤ x := (le_max_left _ _).trans hxBig
    obtain ⟨hLogCK, hC12eps, hC1_37⟩ := hx₁ x ((le_max_right _ _).trans hxBig)
    have hQ34 : Q₁ * Q₂ ≤ x ^ ((3 : ℝ) / 4) :=
      hQ11.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
    let N_S : ℝ := ∏ i ∈ S, P i
    let M_S : ℝ := ∏ i ∈ Sᶜ, P i
    have hNMprod : N_S * M_S = ∏ i : Fin J, P i := Finset.prod_mul_prod_compl S P
    have hNSpos : 0 < N_S := Finset.prod_pos fun i _ => by linarith [hP1 i]

    have hS1 : 1 ≤ S.card := by
      by_contra h0
      have hEmp : S = ∅ := Finset.card_eq_zero.mp (by omega)
      have h1 : N_S = 1 := by dsimp [N_S]; rw [hEmp, Finset.prod_empty]
      have hGt1 : (1 : ℝ) < z2Param x ε := by
        dsimp [z2Param]; exact Real.one_lt_rpow (by linarith) (by positivity)
      linarith only [hNSlo, h1, hGt1]
    have hS3 : S.card ≤ 3 := by
      by_contra h4
      have hge4 : 4 ≤ S.card := by omega
      have hLower : (z1Param x ε) ^ 4 ≤ N_S := by
        have h1 : (z1Param x ε) ^ S.card ≤ N_S := by
          calc (z1Param x ε) ^ S.card = ∏ _i ∈ S, z1Param x ε := (Finset.prod_const _).symm
            _ ≤ ∏ i ∈ S, P i := typeII_prod_le_prod_nn (fun _ _ => by dsimp [z1Param]; positivity) (fun i _ => hPz i)
        have hZ1ge1 : 1 ≤ z1Param x ε := Real.one_le_rpow (by linarith) (by positivity)
        exact (pow_le_pow_right₀ hZ1ge1 hge4).trans h1
      have hGt : z3Param x ε < (z1Param x ε) ^ 4 := by
        dsimp [z1Param, z3Param]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hxPos.le]
        exact Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by push_cast; linarith)
      linarith only [hNShi, hLower, hGt]
    have hMSlo : c₁ * x ^ ((3 : ℝ) / 7 + 3 * ε₁) ≤ M_S := by
      have h1 : c₁ * x ^ ((3 : ℝ) / 7 + 3 * ε₁) * N_S ≤ M_S * N_S := by
        calc c₁ * x ^ ((3 : ℝ) / 7 + 3 * ε₁) * N_S
              ≤ c₁ * x ^ ((3 : ℝ) / 7 + 3 * ε₁) * x ^ ((4 : ℝ) / 7 - 3 * ε₁) :=
                mul_le_mul_of_nonneg_left hNShi (by positivity)
          _ = c₁ * (x ^ ((3 : ℝ) / 7 + 3 * ε₁) * x ^ ((4 : ℝ) / 7 - 3 * ε₁)) := by ring
          _ = c₁ * x := by rw [← Real.rpow_add hxPos, show (3 : ℝ) / 7 + 3 * ε₁ + (4 / 7 - 3 * ε₁) = 1 by ring, Real.rpow_one]
          _ ≤ N_S * M_S := hNMprod ▸ hProdLo
          _ = M_S * N_S := mul_comm _ _
      exact le_of_mul_le_mul_right h1 hNSpos
    have hMShi : M_S ≤ x ^ ((4 : ℝ) / 7 - (5 : ℝ) / 2 * ε₁) := by
      have h1 : M_S * z2Param x ε ≤ x ^ ((4 : ℝ) / 7 - (5 : ℝ) / 2 * ε₁) * z2Param x ε := by
        calc M_S * z2Param x ε ≤ M_S * N_S := mul_le_mul_of_nonneg_left hNSlo (Finset.prod_nonneg fun i _ => by linarith [hP1 i])
          _ = ∏ i : Fin J, P i := by rw [mul_comm, hNMprod]
          _ ≤ c₂ * x := hProdHi
          _ ≤ x ^ (ε₁ / 2) * x := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hC12eps) hxPos.le
          _ = x ^ ((4 : ℝ) / 7 - (5 : ℝ) / 2 * ε₁) * z2Param x ε := by
            dsimp [z2Param]; nth_rw 2 [← Real.rpow_one x]; rw [← Real.rpow_add hxPos, ← Real.rpow_add hxPos]; congr 1; ring
      exact le_of_mul_le_mul_right h1 (by dsimp [z2Param]; positivity)
    have hSc1 : 1 ≤ Sᶜ.card := by
      by_contra h0
      have hEmp : Sᶜ = ∅ := Finset.card_eq_zero.mp (by omega)
      have h1 : M_S = 1 := by dsimp [M_S]; rw [hEmp, Finset.prod_empty]
      have hGt1 : (1 : ℝ) < c₁ * x ^ ((3 : ℝ) / 7 + 3 * ε₁) := by
        have hlt : (1 : ℝ) < c₁ * x ^ ((3 : ℝ) / 7) := by
          have := mul_lt_mul_of_pos_left hC1_37 hc1; rwa [mul_one_div_cancel hc1.ne'] at this
        have hle : c₁ * x ^ ((3 : ℝ) / 7) ≤ c₁ * x ^ ((3 : ℝ) / 7 + 3 * ε₁) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) hc1.le
        linarith
      linarith only [hMSlo, h1, hGt1]
    have hSc3 : Sᶜ.card ≤ 3 := by
      by_contra h4
      have hge4 : 4 ≤ Sᶜ.card := by omega
      have hLower : (z1Param x ε) ^ 4 ≤ M_S := by
        have h1 : (z1Param x ε) ^ Sᶜ.card ≤ M_S := by
          calc (z1Param x ε) ^ Sᶜ.card = ∏ _i ∈ Sᶜ, z1Param x ε := (Finset.prod_const _).symm
            _ ≤ ∏ i ∈ Sᶜ, P i := typeII_prod_le_prod_nn (fun _ _ => by dsimp [z1Param]; positivity) (fun i _ => hPz i)
        have hZ1ge1 : 1 ≤ z1Param x ε := Real.one_le_rpow (by linarith) (by positivity)
        exact (pow_le_pow_right₀ hZ1ge1 hge4).trans h1
      have hGt : x ^ ((4 : ℝ) / 7 - (5 : ℝ) / 2 * ε₁) < (z1Param x ε) ^ 4 := by
        dsimp [z1Param]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hxPos.le]
        exact Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by push_cast; linarith)
      linarith only [hMShi, hLower, hGt]

    let α : (Fin J → ℕ) → ℂ := fun n => if ∀ i : Fin J, (n i).Prime then (1 : ℂ) else 0
    have hαBd : ∀ n ∈ dyadicBox P, ‖α n‖ ≤ ((∏ i : Fin J, n i).divisors.card : ℝ) ^ (0 : ℕ) := fun n _ => by
      simp only [pow_zero, α]; split_ifs <;> simp
    have hPivot : ∀ c ∈ constraints, (⌊(Real.log x) ^ C_K⌋₊ : ℝ) ≤ P c.pivot := fun c _ =>
      (Nat.floor_le (by positivity)).trans (hLogCK.trans
        ((Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans (hPz c.pivot)))
    have hSumEq : ∀ q : ℕ,
        (∑ n ∈ (dyadicBox P).filter (fun n => (∀ i : Fin J, (n i).Prime) ∧ ∀ c ∈ constraints, c.holds n),
          apWeightC a q (∏ i : Fin J, n i)) =
        ∑ n ∈ (dyadicBox P).filter (fun n => ∀ c ∈ constraints, c.holds n),
          α n * apWeightC a q (∏ i : Fin J, n i) := fun q => by
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      dsimp [α]; by_cases hP : ∀ i : Fin J, (n i).Prime <;> by_cases hC : ∀ c ∈ constraints, c.holds n <;>
        simp [hP, hC]
    simp_rw [hSumEq]
    have hSepRes := hSep x Q₁ Q₂ P constraints α hxSep hReg.1 hReg.2.1 hQ34 hP1 hProdHi hWsum hPivot hαBd
    refine hSepRes.trans ?_
    let K : ℕ := ⌊(Real.log x) ^ C_K⌋₊
    have hK1 : 1 ≤ K := Nat.le_floor (one_le_pow₀ (by
      have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
      have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
      linarith [Real.log_two_gt_d9]))
    have hEachJ : ∀ j ∈ (Fintype.piFinset fun _ : Fin J => Finset.range K).filter
          (fun j => ∀ n ∈ subBox P K j, ∀ c ∈ constraints, c.holds n),
        (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ n ∈ subBox P K j, α n * apWeightC a (q₁ * q₂) (∏ i : Fin J, n i)‖) ≤
        C_box * x / (Real.log x) ^ A_box := by
      intro j hj
      have hjG := (Finset.mem_filter.mp hj).1
      let lo : Fin J → ℕ := fun i => ⌊P i⌋₊ + j i * (⌊2 * P i⌋₊ - ⌊P i⌋₊) / K + 1
      let hi : Fin J → ℕ := fun i => ⌊P i⌋₊ + (j i + 1) * (⌊2 * P i⌋₊ - ⌊P i⌋₊) / K
      have hIocEq : ∀ i : Fin J, subIoc ⌊P i⌋₊ ⌊2 * P i⌋₊ K (j i) = Finset.Icc (lo i) (hi i) := fun i => by
        ext u; simp only [subIoc, lo, hi, Finset.mem_Ioc, Finset.mem_Icc]; omega
      have hLo : ∀ i : Fin J, ⌊P i⌋₊ < lo i := fun i => Nat.lt_succ_of_le (Nat.le_add_right _ _)
      have hHi : ∀ i : Fin J, hi i ≤ ⌊2 * P i⌋₊ := fun i => by
        have hji : j i < K := Finset.mem_range.mp (Fintype.mem_piFinset.mp hjG i)
        have h1 : (j i + 1) * (⌊2 * P i⌋₊ - ⌊P i⌋₊) / K ≤ ⌊2 * P i⌋₊ - ⌊P i⌋₊ :=
          (Nat.div_le_div_right (Nat.mul_le_mul_right _ hji)).trans_eq (Nat.mul_div_cancel_left _ (by omega))
        have h2 : ⌊P i⌋₊ ≤ ⌊2 * P i⌋₊ := Nat.floor_mono (by linarith [hP1 i])
        dsimp [hi]; omega
      have hSubEq : ∀ q : ℕ,
          (∑ n ∈ subBox P K j, α n * apWeightC a q (∏ i : Fin J, n i)) =
          ∑ n ∈ Fintype.piFinset (fun i : Fin J => (Finset.Icc (lo i) (hi i)).filter Nat.Prime),
            apWeightC a q (∏ i : Fin J, n i) := fun q => by
        have hBoxEq : subBox P K j = Fintype.piFinset (fun i : Fin J => Finset.Icc (lo i) (hi i)) := by
          dsimp [subBox]; exact congrArg Fintype.piFinset (funext hIocEq)
        rw [hBoxEq]
        have hSub : Fintype.piFinset (fun i : Fin J => (Finset.Icc (lo i) (hi i)).filter Nat.Prime) ⊆
            Fintype.piFinset (fun i : Fin J => Finset.Icc (lo i) (hi i)) := fun n hn =>
          Fintype.mem_piFinset.mpr fun i => (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hn i)).1
        symm
        rw [← Finset.sum_subset hSub]
        · refine Finset.sum_congr rfl fun n hn => ?_
          have hAllP : ∀ i : Fin J, (n i).Prime := fun i => (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hn i)).2
          simp [α, hAllP]
        · intro n hn hnot
          have hNotAll : ¬ ∀ i : Fin J, (n i).Prime := fun hAllP =>
            hnot (Fintype.mem_piFinset.mpr fun i => Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mp hn i, hAllP i⟩)
          simp [α, hNotAll]
      simp_rw [hSubEq]

      by_cases hReg1 : x ^ ((5 : ℝ) / 2 * ε₁) * (Q₁ * Q₂) ≤ N_S
      · have hNShi2 : N_S ≤ x ^ ((4 : ℝ) / 7 - (5 : ℝ) / 2 * ε₁) :=
          hNShi.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
        exact (hBas x Q₁ Q₂ P lo hi S hx16 hReg hQlo hS1 hS3 hSc1 hSc3 hPz hProdLo hProdHi hReg1 hNShi2 hLo hHi).trans
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hxPos.le) (by positivity))
      · by_cases hReg2 : N_S ≤ x ^ (1 - 3 * ε₁) / (Q₁ * Q₂)
        ·
          have hMSloQ : x ^ ((5 : ℝ) / 2 * ε₁) * (Q₁ * Q₂) ≤ M_S := by
            have h1 : x ^ ((5 : ℝ) / 2 * ε₁) * (Q₁ * Q₂) * N_S ≤ M_S * N_S := by
              have hC1le : (1 : ℝ) ≤ c₁ * x ^ (ε₁ / 2) := by
                have := mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hC12eps) hc1.le
                rwa [mul_one_div_cancel hc1.ne'] at this
              have hQprodPos : 0 < Q₁ * Q₂ := by nlinarith [hReg.1, hReg.2.1]
              calc x ^ ((5 : ℝ) / 2 * ε₁) * (Q₁ * Q₂) * N_S
                    ≤ x ^ ((5 : ℝ) / 2 * ε₁) * (Q₁ * Q₂) * (x ^ (1 - 3 * ε₁) / (Q₁ * Q₂)) :=
                      mul_le_mul_of_nonneg_left hReg2 (by positivity)
                _ = x ^ ((5 : ℝ) / 2 * ε₁) * x ^ (1 - 3 * ε₁) := by
                  rw [mul_assoc, mul_div_assoc', mul_div_cancel_left₀ _ hQprodPos.ne']
                _ = x ^ (1 - ε₁ / 2) := by rw [← Real.rpow_add hxPos]; congr 1; ring
                _ = 1 * x ^ (1 - ε₁ / 2) := (one_mul _).symm
                _ ≤ (c₁ * x ^ (ε₁ / 2)) * x ^ (1 - ε₁ / 2) := mul_le_mul_of_nonneg_right hC1le (by positivity)
                _ = c₁ * (x ^ (ε₁ / 2) * x ^ (1 - ε₁ / 2)) := by ring
                _ = c₁ * x := by rw [← Real.rpow_add hxPos, show ε₁ / 2 + (1 - ε₁ / 2) = 1 by ring, Real.rpow_one]
                _ ≤ N_S * M_S := hNMprod ▸ hProdLo
                _ = M_S * N_S := mul_comm _ _
            exact le_of_mul_le_mul_right h1 hNSpos
          have hScc : Sᶜᶜ = S := compl_compl S
          exact (hBas x Q₁ Q₂ P lo hi Sᶜ hx16 hReg hQlo hSc1 hSc3 (hScc.symm ▸ hS1) (hScc.symm ▸ hS3)
            hPz hProdLo hProdHi hMSloQ hMShi hLo hHi).trans
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hxPos.le) (by positivity))
        ·
          have hZlo : x ^ (1 - 3 * ε₁) / (Q₁ * Q₂) ≤ N_S := le_of_not_ge hReg2
          have hZhi : N_S ≤ x ^ ((5 : ℝ) / 2 * ε₁) * (Q₁ * Q₂) := le_of_not_ge hReg1
          exact (hZh x Q₁ Q₂ P lo hi S hx16 hReg hQlo hS1 hS3 hSc1 hSc3 hPz hProdLo hProdHi hZlo hZhi hLo hHi).trans
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hxPos.le) (by positivity))
    have hCardG : (((Fintype.piFinset fun _ : Fin J => Finset.range K).filter
          (fun j => ∀ n ∈ subBox P K j, ∀ c ∈ constraints, c.holds n)).card : ℝ) ≤ (Real.log x) ^ (J * C_K) := by
      have hc : ((Fintype.piFinset fun _ : Fin J => Finset.range K).filter
          (fun j => ∀ n ∈ subBox P K j, ∀ c ∈ constraints, c.holds n)).card ≤ K ^ J :=
        (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp [Fintype.card_piFinset])
      calc _ ≤ (K : ℝ) ^ J := by exact_mod_cast hc
        _ ≤ ((Real.log x) ^ C_K) ^ J := pow_le_pow_left₀ (Nat.cast_nonneg K) (Nat.floor_le (by positivity)) J
        _ = (Real.log x) ^ (J * C_K) := by rw [← pow_mul, mul_comm]
    have hSumGood :
        (∑ j ∈ (Fintype.piFinset fun _ : Fin J => Finset.range K).filter
            (fun j => ∀ n ∈ subBox P K j, ∀ c ∈ constraints, c.holds n),
          ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
            ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
              ‖∑ n ∈ subBox P K j, α n * apWeightC a (q₁ * q₂) (∏ i : Fin J, n i)‖) ≤
        C_box * x / (Real.log x) ^ A := by
      calc
        _ ≤ ∑ _j ∈ (Fintype.piFinset fun _ : Fin J => Finset.range K).filter
              (fun j => ∀ n ∈ subBox P K j, ∀ c ∈ constraints, c.holds n),
              (C_box * x / (Real.log x) ^ A_box) := Finset.sum_le_sum hEachJ
        _ = (((Fintype.piFinset fun _ : Fin J => Finset.range K).filter
              (fun j => ∀ n ∈ subBox P K j, ∀ c ∈ constraints, c.holds n)).card : ℝ) *
            (C_box * x / (Real.log x) ^ A_box) := by simp
        _ ≤ (Real.log x) ^ (J * C_K) * (C_box * x / (Real.log x) ^ A_box) :=
          mul_le_mul_of_nonneg_right hCardG (by dsimp [C_box]; positivity)
        _ = C_box * x / (Real.log x) ^ A := by
          dsimp [A_box]; rw [Real.rpow_add hlogPos, Real.rpow_natCast]
          field_simp [(Real.rpow_pos_of_pos hlogPos A).ne', (pow_pos hlogPos (J * C_K)).ne']
    have hTot : C_err * x / (Real.log x) ^ A + C_box * x / (Real.log x) ^ A ≤ max C_big C_small * x / (Real.log x) ^ A := by
      have h1 : C_err * x / (Real.log x) ^ A + C_box * x / (Real.log x) ^ A = C_big * x / (Real.log x) ^ A := by
        dsimp [C_big]; ring
      rw [h1]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hxPos.le) (by positivity)
    linarith only [hSumGood, hTot]
  ·
    have hQleX : Q₁ * Q₂ ≤ x :=
      hQ11.trans (by simpa only [Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16])
          (show (11 : ℝ) / 21 ≤ 1 by norm_num)))
    have hSmall := typeII_prime_box_small_x_le (a := a) (A := A) (c₂ := c₂) (X₀ := X₀)
      (P := P) (constraints := constraints)
      hA (lt_of_lt_of_le hc1 hc12) hx16 (lt_of_not_ge hxBig) hReg.1 hReg.2.1 hQleX hP1 hProdHi
    have hCsmLe : 8 * (2 : ℝ) ^ J * c₂ * X₀ ^ 2 * (Real.log X₀) ^ A ≤ max C_big C_small := by
      have : C_small ≤ max C_big C_small := le_max_right _ _
      dsimp [C_small] at this; linarith only [this]
    exact hSmall.trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCsmLe hxPos.le) (Real.rpow_nonneg hlogPos.le A))

end
end MaynardReduction.TypeBox
