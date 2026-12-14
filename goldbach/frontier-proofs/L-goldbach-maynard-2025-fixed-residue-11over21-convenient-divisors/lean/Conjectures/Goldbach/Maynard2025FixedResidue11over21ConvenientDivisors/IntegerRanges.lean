import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.RawEstimate

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

noncomputable def positives (y : ℝ) : Finset ℤ := Icc 1 (⌊y⌋₊ : ℤ)
noncomputable def signed (y : ℝ) : Finset ℤ := positives y ∪ (positives y).image Neg.neg

theorem pos_card (y : ℝ) : (positives y).card = ⌊y⌋₊ := by
  rw [positives,Int.card_Icc]
  omega

theorem signed_card (y : ℝ) : (signed y).card = 2*⌊y⌋₊ := by
  have hd : Disjoint (positives y) ((positives y).image Neg.neg) := by
    apply disjoint_left.mpr
    intro x hx h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    have h1 := (mem_Icc.mp hx).1
    have h2 := (mem_Icc.mp hz).1
    omega
  rw [signed,card_union_of_disjoint hd,card_image_of_injective _ neg_injective,pos_card,two_mul]

theorem pos_mem {y : ℝ} {z : ℤ} (hz : 0 < z) (hy : (z.natAbs : ℝ) ≤ y) :
    z ∈ positives y := by
  have h := Nat.le_floor hy
  exact mem_Icc.mpr ⟨by omega,by omega⟩

theorem signed_mem {y : ℝ} {z : ℤ} (hz : z ≠ 0) (hy : (z.natAbs : ℝ) ≤ y) :
    z ∈ signed y := by
  rcases lt_or_gt_of_ne hz with h | h
  · exact mem_union_right _ (mem_image.mpr ⟨-z,pos_mem (by omega) (by simpa using hy),neg_neg _⟩)
  exact mem_union_left _ (pos_mem h hy)

theorem signed_upper {H : Finset ℤ} {y : ℝ} (hy : 0 ≤ y) (hz : (0 : ℤ) ∉ H)
    (hh : ∀ z ∈ H, (z.natAbs : ℝ) ≤ y) : (H.card : ℝ) ≤ 2*y := by
  have hs : H ⊆ signed y :=
    fun z h => signed_mem (fun he => hz (he ▸ h)) (hh z h)
  apply le_trans (Nat.cast_le.mpr (card_le_card hs))
  rw [signed_card,Nat.cast_mul,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (Nat.floor_le hy) (by norm_num)

theorem double_floor {y : ℝ} (h : 1 ≤ y) : y ≤ 2*(⌊y⌋₊ : ℝ) := by
  have h1 : (1 : ℝ) ≤ ⌊y⌋₊ := by exact_mod_cast (Nat.le_floor (n := 1) (by simpa using h))
  linarith [Nat.lt_floor_add_one y]

theorem Scales.twice_frequency {x N Q R B : ℝ} (h : Scales x N Q R B) (hb : 2 ≤ B) :
    2*(Q*R^2*N*B/x) ≤ N*(N/Q) := by
  obtain ⟨hx,hn,hq,hr,hb',hl⟩ := h
  have hh : 2*B ≤ B^8 := by
    apply le_trans _ (pow_le_pow_right₀ hb' (show 2 ≤ 8 by decide))
    nlinarith
  have ht := (mul_le_mul_of_nonneg_left hh (show 0 ≤ Q^2*R^2 by positivity)).trans hl
  field_simp
  linarith only [ht]

theorem Scales.card_ranges {x N Q R B : ℝ} (h : Scales x N Q R B)
    (hb : 2 ≤ B) (hn : 1 ≤ N) (hk : 1 ≤ N/Q) {H V : Finset ℤ}
    (hz : (0 : ℤ) ∉ H) (hh : ∀ z ∈ H, (z.natAbs : ℝ) ≤ Q*R^2*N*B/x)
    (hv : (V.card : ℝ) ≤ 4*Q) :
    CardRanges H (positives (2*N)) (signed (N/Q)) V x N Q R B ∧
    H.card ≤ (positives (2*N)).card * (signed (N/Q)).card := by
  have ht := h.twice_frequency hb
  obtain ⟨hx,hN,hQ,hR,_,_⟩ := h
  have hu := signed_upper (by positivity : 0 ≤ Q*R^2*N*B/x) hz hh
  have hk' : 0 < N/Q := by positivity
  constructor
  · refine ⟨hu.trans (by gcongr; norm_num),?_,?_,hv⟩
    · rw [pos_card]
      linarith [Nat.floor_le (by positivity : 0 ≤ 2*N)]
    · rw [signed_card,Nat.cast_mul,Nat.cast_ofNat]
      linarith [Nat.floor_le hk'.le]
  · rw [pos_card,signed_card]
    have h1 : N ≤ (⌊2*N⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (2*N)]
    have hh' := (hu.trans ht).trans (mul_le_mul h1 (double_floor hk) hk'.le (by positivity))
    exact_mod_cast hh'

theorem power_height {n q r t x : ℝ} (hf : FouvryRange n q r t)
    (hx : 4 ≤ x) (hq : 0 ≤ q) (hn : 0 ≤ n) :
    2*x^n ≤ x ∧ x^n/x^q ≤ x ∧ x^n*(x^n/x^q) ≤ x := by
  have hx' : 1 < x := by linarith
  have hp : 0 < x := by linarith
  have hn' : 1 ≤ x^n := one_le_rpow hx'.le hn
  have h1 : x^n*x^n ≤ x := by
    rw [← Real.rpow_add hp]
    exact (rpow_le_rpow_of_exponent_le hx'.le (show n+n ≤ 1 by linarith [hf.small])).trans
      (Real.rpow_one x).le
  have h2 : 2*x^n ≤ x := by
    rcases le_total (x^n) 2 with h | h
    · linarith
    · nlinarith
  have h3 := div_le_self (by positivity : 0 ≤ x^n) (one_le_rpow hx'.le hq)
  exact ⟨h2,h3.trans (by linarith), (mul_le_mul_of_nonneg_left h3 (by positivity)).trans h1⟩

structure Reduced (T : Family) (V : Finset ℤ) : Prop where
  modulus : ∀ q ∈ V, 0 < q
  positive : ∀ q ∈ V, ∀ p ∈ T q, 0 < p.1 ∧ p.2 ≠ 0 ∧ 0 < shifted q p
  cop : ∀ q ∈ V, ∀ p ∈ T q, IsCoprime (shifted q p) p.1

theorem Reduced.raw {T : Family} {V : Finset ℤ} {N Q x : ℝ}
    (h : Reduced T V) (hr : LocalRanges T V N Q) (hn : 2*N ≤ x) (hk : N/Q ≤ x) :
    RawFamily T V (positives (2*N)) (signed (N/Q)) ⌊x⌋₊ := by
  refine ⟨h.modulus,?_,h.cop⟩
  intro q hq p hp
  obtain ⟨hn',hk',hu'⟩ := h.positive q hq p hp
  obtain ⟨ha,hb,hc⟩ := hr.bound q hq p hp
  exact ⟨pos_mem hn' ha,signed_mem hk' hc,hn',hk',hu',Nat.le_floor (ha.trans hn),
    Nat.le_floor (hc.trans hk),Nat.le_floor (hb.trans hn)⟩

theorem physical_ranges {t : ℝ} (ht : 0 < t) :
    ∀ᶠ x : ℝ in atTop, ∀ {n q r : ℝ} {H V : Finset ℤ} {T : Family},
      0 ≤ q → FouvryRange n q r t → Reduced T V → LocalRanges T V (x^n) (x^q) →
      (V.card : ℝ) ≤ 4*x^q → (0 : ℤ) ∉ H →
      (∀ h ∈ H, (h.natAbs : ℝ) ≤ x^q*(x^r)^2*x^n*(Real.log x)^5/x) →
      let U := positives (2*x^n)
      let K := signed (x^n/x^q)
      RawFamily T V U K ⌊x⌋₊ ∧ CardRanges H U K V x (x^n) (x^q) (x^r) (x^t) ∧
      H.card ≤ U.card*K.card ∧ ∀ h ∈ H, h.natAbs ≤ ⌊x⌋₊ := by
  filter_upwards [log_window (a := 1) ht,eventually_ge_atTop (4:ℝ),
    (tendsto_rpow_atTop ht).eventually (eventually_ge_atTop 2)] with x hlog hx hb
  intro n q r H V T hq hf hr hloc hv hz hcut
  have hx' : 1 < x := by linarith
  have hp : 0 < x := by linarith
  have hn : 0 ≤ n := by linarith [hf.short]
  have hsc := Fouvry_scales hf hx'
  have hk : 1 ≤ x^n/x^q := (one_le_div (by positivity)).mpr
    (Real.rpow_le_rpow_of_exponent_le hx'.le (by linarith [hf.short]))
  have hh : ∀ z ∈ H, (z.natAbs : ℝ) ≤ x^q*(x^r)^2*x^n*x^t/x := by
    intro z h
    simpa using hlog (by positivity) (by positivity) z (hcut z h)
  obtain ⟨hn',hk',hu⟩ := power_height hf hx hq hn
  obtain ⟨hcard,hsmall⟩ := hsc.card_ranges hb (one_le_rpow hx'.le hn) hk hz hh hv
  exact ⟨hr.raw hloc hn' hk',hcard,hsmall,
    fun h hh' => Nat.le_floor ((hh h hh').trans (hsc.frequency.trans hu))⟩

end FactorRow
end MaynardReduction
