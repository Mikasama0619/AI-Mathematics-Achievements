import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.AntOkPrimePowerUnitSumIff : (by
  classical
  exact ∀ (K : Type) [Field K] [NumberField K]
    (P : Ideal (NumberField.RingOfIntegers K)) (k : ℕ),
    P.IsPrime → P ≠ ⊥ → 1 ≤ k →
    ((∀ a : NumberField.RingOfIntegers K ⧸ (P ^ k),
        ∃ u v : NumberField.RingOfIntegers K ⧸ (P ^ k), IsUnit u ∧ IsUnit v ∧ u + v = a) ↔
      P.absNorm ≠ 2)) := by
  classical
  intro K _ _ P k hPprime hPne hk
  let O := NumberField.RingOfIntegers K
  have hPmax : P.IsMaximal := hPprime.isMaximal hPne
  have hPk_le : P ^ k ≤ P := Ideal.pow_le_self (by omega)
  have hgeom : ∀ (r : O) (n : ℕ), (1 - r) * (∑ i ∈ Finset.range n, r ^ i) = 1 - r ^ n := by
    intro r n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  have hunit_iff : ∀ x : O, IsUnit (Ideal.Quotient.mk (P ^ k) x) ↔ x ∉ P := by
    intro x
    constructor
    · intro hu hx
      obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective v
      rw [← map_mul, ← map_one (Ideal.Quotient.mk (P ^ k)), Ideal.Quotient.eq] at hv
      have hmemP : x * y - 1 ∈ P := hPk_le hv
      have hxy : x * y ∈ P := P.mul_mem_right y hx
      have h1 : (1 : O) ∈ P := by
        have := P.sub_mem hxy hmemP
        simpa using this
      exact hPprime.ne_top ((Ideal.eq_top_iff_one P).mpr h1)
    · intro hx
      have hsup : Ideal.span {x} ⊔ P = ⊤ := by
        by_contra hne_top
        have hpeq : P = Ideal.span {x} ⊔ P := hPmax.eq_of_le hne_top le_sup_right
        have hle : Ideal.span {x} ≤ P := le_sup_left.trans hpeq.symm.le
        exact hx (hle (Ideal.mem_span_singleton_self x))
      have h1mem : (1 : O) ∈ Ideal.span {x} ⊔ P := by rw [hsup]; trivial
      rcases Submodule.mem_sup.mp h1mem with ⟨a, ha, r, hr, har⟩
      rcases Ideal.mem_span_singleton.mp ha with ⟨y, rfl⟩
      have hrk : r ^ k ∈ P ^ k := Ideal.pow_mem_pow hr k
      have h1sub : 1 - r = x * y := by
        calc
          1 - r = (x * y + r) - r := by rw [har]
          _ = x * y := by ring
      have hprod : x * (y * ∑ i ∈ Finset.range k, r ^ i) - 1 = -(r ^ k) := by
        have hg := hgeom r k
        rw [h1sub] at hg
        calc
          x * (y * ∑ i ∈ Finset.range k, r ^ i) - 1 =
              (x * y) * (∑ i ∈ Finset.range k, r ^ i) - 1 := by ring
          _ = (1 - r ^ k) - 1 := by rw [hg]
          _ = -(r ^ k) := by ring
      refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk (P ^ k) (y * ∑ i ∈ Finset.range k, r ^ i), ?_⟩
      rw [← map_mul, ← map_one (Ideal.Quotient.mk (P ^ k)), Ideal.Quotient.eq, hprod]
      exact (P ^ k).neg_mem hrk
  have hcard_eq : P.absNorm = Nat.card (O ⧸ P) := Ideal.absNorm_apply P
  have hne0 : P.absNorm ≠ 0 := by
    intro h0
    exact hPne (Ideal.absNorm_eq_zero_iff.mp h0)
  have hne1 : P.absNorm ≠ 1 := by
    intro h1
    exact hPprime.ne_top (Ideal.absNorm_eq_one_iff.mp h1)
  have hfin : Finite (O ⧸ P) := Nat.finite_of_card_ne_zero (hcard_eq ▸ hne0)
  letI : Fintype (O ⧸ P) := Fintype.ofFinite (O ⧸ P)
  have hft_card : Fintype.card (O ⧸ P) = P.absNorm := by
    rw [hcard_eq, Nat.card_eq_fintype_card]
  have h01 : (0 : O ⧸ P) ≠ 1 := by
    intro h
    have h10 : Ideal.Quotient.mk P (1 : O) = 0 := by simpa using h.symm
    exact hPprime.ne_top ((Ideal.eq_top_iff_one P).mpr (Ideal.Quotient.eq_zero_iff_mem.mp h10))
  constructor
  · intro hall hnorm2
    obtain ⟨u, v, hu, hv, huv⟩ := hall 1
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective u
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective v
    have hx : x ∉ P := (hunit_iff x).mp hu
    have hy : y ∉ P := (hunit_iff y).mp hv
    have hx0 : Ideal.Quotient.mk P x ≠ 0 := fun h => hx (Ideal.Quotient.eq_zero_iff_mem.mp h)
    have hy0 : Ideal.Quotient.mk P y ≠ 0 := fun h => hy (Ideal.Quotient.eq_zero_iff_mem.mp h)
    have hcard2 : Fintype.card (O ⧸ P) = 2 := by rw [hft_card, hnorm2]
    have hpair : ({0, 1} : Finset (O ⧸ P)) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_pair h01, hcard2]
    have hx1 : Ideal.Quotient.mk P x = 1 := by
      have hmem : Ideal.Quotient.mk P x ∈ ({0, 1} : Finset (O ⧸ P)) := by rw [hpair]; exact Finset.mem_univ _
      rcases Finset.mem_insert.mp hmem with h0 | h1
      · exact (hx0 h0).elim
      · exact Finset.mem_singleton.mp h1
    have hy1 : Ideal.Quotient.mk P y = 1 := by
      have hmem : Ideal.Quotient.mk P y ∈ ({0, 1} : Finset (O ⧸ P)) := by rw [hpair]; exact Finset.mem_univ _
      rcases Finset.mem_insert.mp hmem with h0 | h1
      · exact (hy0 h0).elim
      · exact Finset.mem_singleton.mp h1
    rw [← map_add, ← map_one (Ideal.Quotient.mk (P ^ k)), Ideal.Quotient.eq] at huv
    have hsumP : Ideal.Quotient.mk P x + Ideal.Quotient.mk P y = 1 := by
      rw [← map_add, ← map_one (Ideal.Quotient.mk P), Ideal.Quotient.eq]
      exact hPk_le huv
    rw [hx1, hy1] at hsumP
    have h10 : (1 : O ⧸ P) = 0 := by
      have := congrArg (fun t => t - 1) hsumP
      simpa using this
    exact h01 h10.symm
  · intro hne2 a
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective a
    have hcard3 : 3 ≤ Fintype.card (O ⧸ P) := by
      rw [hft_card]
      omega
    set α : O ⧸ P := Ideal.Quotient.mk P z
    have hnot_univ : ({0, α} : Finset (O ⧸ P)) ≠ Finset.univ := by
      intro heq
      have hle : ({0, α} : Finset (O ⧸ P)).card ≤ 2 := Finset.card_le_two
      rw [heq, Finset.card_univ] at hle
      omega
    have hex : ∃ β : O ⧸ P, β ∉ ({0, α} : Finset (O ⧸ P)) := by
      by_contra hno
      push Not at hno
      apply hnot_univ
      ext β
      simp [hno β]
    obtain ⟨β, hβ⟩ := hex
    have hβ0 : β ≠ 0 := fun h => hβ (by simp [h])
    have hβα : β ≠ α := fun h => hβ (by simp [h])
    obtain ⟨x, hx_eq⟩ := Ideal.Quotient.mk_surjective β
    have hx_notP : x ∉ P := fun hx => hβ0 (by rw [← hx_eq]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hx)
    have hzx_notP : z - x ∉ P := by
      intro hzx
      have h0 : Ideal.Quotient.mk P (z - x) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hzx
      rw [map_sub, hx_eq] at h0
      exact hβα (sub_eq_zero.mp h0).symm
    refine ⟨Ideal.Quotient.mk (P ^ k) x, Ideal.Quotient.mk (P ^ k) (z - x),
      (hunit_iff x).mpr hx_notP, (hunit_iff (z - x)).mpr hzx_notP, ?_⟩
    rw [← map_add]
    congr 1
    ring
