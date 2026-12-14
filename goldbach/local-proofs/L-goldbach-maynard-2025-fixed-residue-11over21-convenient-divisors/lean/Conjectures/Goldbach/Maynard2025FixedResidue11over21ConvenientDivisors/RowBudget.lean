import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.RatioTail

namespace MaynardReduction
namespace FactorRow
open Finset Real

noncomputable def limitG (R S T : ℝ) := √T + S*T/R

theorem limitG_cost {L S T R : ℝ} (hr : 0 < R) (_hs : 0 < S) (ht : 0 < T)
    (hl : L*R ≤ (R+S*√T)^2) :
    T*L ≤ limitG R S T * (R*√T+S*T) := by
  unfold limitG
  have he : (√T+S*T/R)*(R*√T+S*T) = T*(R+S*√T)^2/R := by
    field_simp
    ring_nf
    simp only [show (√T)^2 = T from sq_sqrt ht.le]
    ring
  rw [he,le_div_iff₀ hr]
  linarith only [mul_le_mul_of_nonneg_left hl ht.le]

noncomputable def rowCost (R L S T : ℝ) := R*(L*S + S*(R*√T+S*T))

def GoodRatio (R L S T : ℝ) (p : Node) : Prop :=
  (content p:ℝ) ≤ (R*√T+S*T+L)/R ∨ T*L ≤ (content p:ℝ)*(R*√T+S*T+L)

noncomputable def keepRatio (R L S T : ℝ) (p : Node) (v : ℝ) : ℝ := by
  classical
  exact if GoodRatio R L S T p then v else 0

theorem keep_nonneg {v : ℝ} (hv : 0 ≤ v) (R L S T : ℝ) (p : Node) :
    0 ≤ keepRatio R L S T p v := by
  unfold keepRatio
  split <;> first | exact hv | exact le_rfl

theorem selected_grid {R H D : ℝ} (hr : 2 ≤ R) (hh : 1 ≤ H) (hd : 1 ≤ D)
    {a u j : ℕ} (ht : 4 ≤ scale j) (hcomp : scale j ≤ 8*scale u)
    {b c : ℤ} (hc : c ∈ smoothBox R) (hb : b ∈ band j)
    (hs : ∀ s ∈ band u, (s.natAbs.divisors.card:ℝ) ≤ D)
    (hm : ((b*c).natAbs.divisors.card:ℝ) ≤ D)
    {A : Finset Node} (ha : A ⊆ grid a u)
    (hf : ∀ p ∈ A, GoodRatio R (scale a) (scale u) (scale j) p) :
    ∑ p ∈ A, ‖oscRow R H c p.1 p.2 (b*c)‖^2 ≤
      136*rowCost R (scale a) (scale u) (scale j)*D^4*H^2 := by
  let T := scale j
  let S := scale u
  let L := scale a
  let f := fun p : Node => ‖oscRow R H c p.1 p.2 (b*c)‖^2
  let V := R*√T+S*T+L
  let G := V/R
  let B := A.filter (fun p => ¬ (content p:ℝ) ≤ G)
  have ht' : 0 < T := by unfold T; linarith
  have hs' : 0 < S := by unfold S scale; positivity
  have hl' : 0 < L := by unfold L scale; positivity
  have hr' : 0 < R := by linarith
  have hh' : 0 < H := by linarith
  have hd' : 0 < D := by linarith
  have hb' := band_lower hb
  have hbc := mul_pos (band_range hb).1 (box_pos hr' hc)
  have hcast : ((b*c).natAbs:ℝ) = (b:ℝ)*c := by
    rw [← Int.cast_natCast,Int.natAbs_of_nonneg hbc.le,Int.cast_mul]
  have hlow : 3*R/2 < ((b*c).natAbs:ℝ) := by
    rw [hcast]
    nlinarith [(box_mem.mp hc).1]
  have hu : ((b*c).natAbs:ℝ) ≤ 36*S*R := by
    rw [hcast]
    have h₁ : (b:ℝ) ≤ 16*S := by unfold S; linarith [(band_range hb).2]
    have h₂ : (0:ℝ) ≤ c := by linarith [(box_mem.mp hc).1]
    linarith only [mul_le_mul h₁ (box_mem.mp hc).2 h₂ (by positivity)]
  have hg : 0 < G := by unfold G V; positivity
  have hmain : ∑ p ∈ A.filter (fun p => (content p:ℝ) ≤ G), f p ≤
      88*rowCost R L S T := by
    apply (small_content_energy hl' hs' hg.le hr H c (b*c) hlow
      (fun _ h => grid_range (ha (mem_filter.mp h).1)) (fun _ h => (mem_filter.mp h).2)).trans
    have he : G*R = R*√T+S*T+L := div_mul_cancel₀ _ hr'.ne'
    unfold rowCost
    linarith only [mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ R*G),
      congrArg (fun z : ℝ => 72*R*S*z) he,show 0 ≤ R*S*(R*√T+S*T) by positivity]
  have htail : ∑ p ∈ B, f p ≤ 48*rowCost R L S T*D^4*H^2 := by
    apply le_trans (b := ∑ _p ∈ B, 16*R*T*H^2*D^3)
    · apply sum_le_sum
      intro p _
      apply (row_count_bound hr hh (by linarith : 1 ≤ scale j) hc hb rfl p.1 p.2).trans
      unfold T
      gcongr
    rw [sum_const,nsmul_eq_mul]
    have he : (B.card:ℝ)*T ≤ 3*S*D*V := by
      have h₁ : (B.card:ℝ)*(T*L) ≤ ∑ p ∈ B, (content p:ℝ)*V := by
        rw [← nsmul_eq_mul,← sum_const]
        apply sum_le_sum
        intro p hp
        obtain ⟨hp,hn⟩ := mem_filter.mp hp
        exact (hf p hp).resolve_left hn
      rw [← sum_mul] at h₁
      have h₂ : (∑ p ∈ B, (content p:ℝ)) ≤ 3*L*S*D :=
        (sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans ha)
          (fun _ _ _ => Nat.cast_nonneg _)).trans (grid_content hs)
      apply le_of_mul_le_mul_right _ hl'
      linarith only [h₁,mul_le_mul_of_nonneg_right h₂ (by unfold V; positivity : 0 ≤ V)]
    unfold rowCost
    unfold V at he
    linarith only [mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ 16*R*H^2*D^3)]
  apply (sum_filter_add_sum_filter_not A (fun p => (content p:ℝ) ≤ G) f).symm.le.trans
  have hx : 1 ≤ D^4*H^2 := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ hd) (one_le_pow₀ hh)
  have hq : 0 ≤ rowCost R L S T := by unfold rowCost; positivity
  change _ ≤ 136*rowCost R L S T*D^4*H^2
  linarith only [hmain,htail,mul_le_mul_of_nonneg_left hx hq]

theorem grid_kept {R H D : ℝ} (hr : 2 ≤ R) (hh : 1 ≤ H) (hd : 1 ≤ D)
    {a u j : ℕ} (ht : 4 ≤ scale j) (hcomp : scale j ≤ 8*scale u)
    {b c : ℤ} (hc : c ∈ smoothBox R) (hb : b ∈ band j)
    (hs : ∀ s ∈ band u, (s.natAbs.divisors.card:ℝ) ≤ D)
    (hm : ((b*c).natAbs.divisors.card:ℝ) ≤ D) :
    ∑ p ∈ grid a u, keepRatio R (scale a) (scale u) (scale j) p
        (‖oscRow R H c p.1 p.2 (b*c)‖^2) ≤
      136*rowCost R (scale a) (scale u) (scale j)*D^4*H^2 := by
  classical
  unfold keepRatio
  rw [← sum_filter]
  exact selected_grid hr hh hd ht hcomp hc hb hs hm (filter_subset _ _)
    (fun _ h => (mem_filter.mp h).2)

theorem row_cost_le {R L S T : ℝ} (hr : 0 ≤ R) (hl : 0 ≤ L)
    (hs : 0 ≤ S) (ht : 0 ≤ T) :
    R*T*rowCost R L S T ≤ spectralSize R R S T L := by
  have h : S*√T ≤ √((S*T+L)*S) := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow,sq_sqrt ht]
    nlinarith [mul_nonneg hl hs]
  unfold rowCost spectralSize
  linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ R^3*T),
    show 0 ≤ R^2*T*(S*T+L) by positivity,show 0 ≤ R^2*L*S by positivity]

noncomputable def sameMass (i : Block) (R H : ℝ) :=
  ∑ z ∈ rectangle i, ∑ c ∈ smoothBox R, ‖oscRow R H c z.1 z.2.1 (z.2.2*c)‖^2

noncomputable def remoteMass (i : Block) (R H : ℝ) :=
  ∑ z ∈ rectangle i,
    (crossSum (smoothBox R) (fun c => oscRow R H c z.1 z.2.1 (z.2.2*c))).re

theorem modulus_identity (i : Block) (R H : ℝ) :
    rectMass i (oscKernel R H) = sameMass i R H + remoteMass i R H := by
  unfold rectMass sameMass remoteMass
  rw [← sum_add_distrib]
  exact sum_congr rfl (fun z _ => diagonal_identity _ _)

def Room (R : ℝ) (i : Block) :=
  scale i.2.1*R ≤ (R+scale i.2.2.1*√(scale i.2.2.2))^2

noncomputable def keptMass (i : Block) (R H : ℝ) :=
  ∑ z ∈ rectangle i, ∑ c ∈ smoothBox R,
    keepRatio R (scale i.2.1) (scale i.2.2.1) (scale i.2.2.2) (z.1,z.2.1)
      (‖oscRow R H c z.1 z.2.1 (z.2.2*c)‖^2)

theorem kept_bound {i : Block} {R H D : ℝ} (hr : 2 ≤ R) (hh : 1 ≤ H) (hd : 1 ≤ D)
    (ht : 4 ≤ scale i.2.2.2) (hcomp : scale i.2.2.2 ≤ 8*scale i.2.2.1)
    (hs : ∀ s ∈ band i.2.2.1, (s.natAbs.divisors.card:ℝ) ≤ D)
    (hm : ∀ b ∈ band i.2.2.2, ∀ c ∈ smoothBox R, ((b*c).natAbs.divisors.card:ℝ) ≤ D) :
    keptMass i R H ≤ 272*D^4*H^2*tileCost R R i := by
  let T := scale i.2.2.2
  let S := scale i.2.2.1
  let L := scale i.2.1
  let E := rowCost R L S T
  have ht' : 0 ≤ T := by unfold T scale; positivity
  have hs' : 0 ≤ S := by unfold S scale; positivity
  have hl' : 0 ≤ L := by unfold L scale; positivity
  have hr' : 0 ≤ R := by linarith
  have he : 0 ≤ E := by unfold E rowCost; positivity
  unfold keptMass rectangle
  apply (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => sum_nonneg fun _ _ => keep_nonneg (sq_nonneg _) _ _ _ _ _)).trans
  rw [sum_product]
  simp_rw [sum_product]
  rw [sum_comm]
  apply le_trans (b := ∑ _b ∈ band i.2.2.2, ∑ _c ∈ smoothBox R, 136*E*D^4*H^2)
  · have perm (F : ℤ → ℤ → ℤ → ℤ → ℝ) :
        (∑ s ∈ band i.2.2.1, ∑ l ∈ band i.2.1, ∑ b ∈ band i.2.2.2, ∑ c ∈ smoothBox R,
          F l s b c) =
        ∑ b ∈ band i.2.2.2, ∑ c ∈ smoothBox R, ∑ p ∈ grid i.2.1 i.2.2.1, F p.1 p.2 b c := by
      rw [sum_comm]
      simp_rw [grid,sum_product]
      simp_rw [sum_comm (s := band i.2.2.1) (t := band i.2.2.2)]
      rw [sum_comm]
      apply sum_congr rfl
      intro b _
      simp_rw [sum_comm (s := band i.2.2.1) (t := smoothBox R)]
      rw [sum_comm]
    rw [perm (fun l s b c => keepRatio R L S T (l,s) (‖oscRow R H c l s (b*c)‖^2))]
    exact sum_le_sum fun b hb => sum_le_sum fun c hc =>
      grid_kept hr hh hd ht hcomp hc hb hs (hm b hb c hc)
  rw [sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul,band_card]
  change T*((_ : ℝ)*(136*E*D^4*H^2)) ≤ _
  have h₁ : R*T*E ≤ tileCost R R i := row_cost_le hr' hl' hs' ht'
  linarith only [mul_le_mul_of_nonneg_left (box_card hr) (by positivity : 0 ≤ T*136*E*D^4*H^2),
    mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 272*D^4*H^2)]

theorem room_good {L S T R : ℝ} (hr : 0 < R) (hs : 0 < S) (ht : 0 < T)
    (hl : 0 ≤ L) (h : L*R ≤ (R+S*√T)^2) (p : Node) : GoodRatio R L S T p := by
  have h₀ : limitG R S T * R = R*√T+S*T := by unfold limitG; field_simp
  unfold GoodRatio
  by_cases hg : (content p:ℝ) ≤ (R*√T+S*T+L)/R
  · exact Or.inl hg
  right
  have h₁ : limitG R S T ≤ (content p:ℝ) := by
    apply le_of_mul_le_mul_right _ hr
    linarith only [h₀,hl,(div_lt_iff₀ hr).mp (not_le.mp hg)]
  exact (limitG_cost hr hs ht h).trans
    (mul_le_mul h₁ (le_add_of_nonneg_right hl) (by positivity) (by positivity))

theorem same_eq_kept {R H : ℝ} {i : Block} (hr : 0 < R) (h : Room R i) :
    sameMass i R H = keptMass i R H := by
  have he := room_good hr (by unfold scale; positivity : 0 < scale i.2.2.1)
    (by unfold scale; positivity : 0 < scale i.2.2.2)
    (by unfold scale; positivity : 0 ≤ scale i.2.1) h
  unfold sameMass keptMass
  exact sum_congr rfl fun z _ => sum_congr rfl fun c _ => (ite_eq_left (he _)).symm

noncomputable def rareMass (i : Block) (R H : ℝ) :=
  sameMass i R H - keptMass i R H

noncomputable def rareSet (R : ℝ) (i : Block) := by
  classical
  exact (rectangle i).filter fun z =>
    ¬ GoodRatio R (scale i.2.1) (scale i.2.2.1) (scale i.2.2.2) (z.1,z.2.1)

theorem rare_exact (i : Block) (R H : ℝ) :
    rareMass i R H = ∑ z ∈ rareSet R i, ∑ c ∈ smoothBox R,
      ‖oscRow R H c z.1 z.2.1 (z.2.2*c)‖^2 := by
  classical
  unfold rareMass sameMass keptMass rareSet
  rw [← sum_sub_distrib,sum_filter]
  apply sum_congr rfl
  intro z _
  by_cases h : GoodRatio R (scale i.2.1) (scale i.2.2.1) (scale i.2.2.2) (z.1,z.2.1)
  · simp [keepRatio,h]
  simp [keepRatio,h]

theorem rare_card {R D : ℝ} {i : Block} (hr : 0 < R)
    (hs : ∀ s ∈ band i.2.2.1, (s.natAbs.divisors.card:ℝ) ≤ D) :
    ((rareSet R i).card:ℝ)*√(scale i.2.2.2) ≤
      3*scale i.2.1*scale i.2.2.1*D*scale i.2.2.2 := by
  classical
  let T := scale i.2.2.2
  let A := (grid i.2.1 i.2.2.1).filter fun p => ¬ (content p:ℝ) ≤ √T
  have he : (rareSet R i).card ≤ (A ×ˢ band i.2.2.2).card := by
    apply card_le_card_of_injOn fun z => ((z.1,z.2.1),z.2.2)
    · rintro ⟨l,s,b⟩ hz
      obtain ⟨hz,hh⟩ := mem_filter.mp hz
      obtain ⟨hl,hb⟩ := mem_product.mp (mem_filter.mp hz).1
      obtain ⟨h₁,h₂⟩ := mem_product.mp hb
      refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hl,h₁⟩,?_⟩,h₂⟩
      intro h
      apply hh
      left
      apply h.trans
      apply (le_div_iff₀ hr).mpr
      unfold T scale
      rw [mul_comm]
      exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
    rintro ⟨l,s,b⟩ _ ⟨l',s',b'⟩ _ h
    simp only [Prod.mk.injEq] at h ⊢
    tauto
  rw [card_product] at he
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he) (Real.sqrt_nonneg _)).trans
  rw [Nat.cast_mul,band_card,mul_right_comm]
  exact mul_le_mul_of_nonneg_right (grid_tail hs) (by unfold scale; positivity)

end FactorRow
end MaynardReduction
