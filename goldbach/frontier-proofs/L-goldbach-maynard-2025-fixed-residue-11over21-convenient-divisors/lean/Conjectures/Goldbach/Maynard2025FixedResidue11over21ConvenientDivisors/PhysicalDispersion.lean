import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.DispersionBundle
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.FouvryPacket

open scoped Classical

namespace MaynardReduction
namespace FactorRow
namespace SmallRow
namespace Recovery
open Finset Real

noncomputable def tau (n : ℕ) := (n.divisors.card:ℝ)
noncomputable def wt (j n : ℕ) := tau n^j/n
noncomputable def logs (j R : ℕ) := (1+Real.log R)^(2^j)

theorem tau_nonneg (n : ℕ) : 0 ≤ tau n := Nat.cast_nonneg _

theorem tau_one {n : ℕ} (h : 0 < n) : 1 ≤ tau n := by
  unfold tau
  exact_mod_cast (one_le_card.mpr ⟨1,Nat.one_mem_divisors.mpr h.ne'⟩ :
    1 ≤ n.divisors.card)

theorem tau_mul (n b : ℕ) : tau (n*b) ≤ tau n*tau b := by
  unfold tau
  exact_mod_cast card_submul n b

theorem wt_nonneg (j n : ℕ) : 0 ≤ wt j n := by unfold wt tau; positivity

theorem logs_nonneg (j R : ℕ) : 0 ≤ logs j R :=
  (sum_nonneg (s := Icc 1 R) (fun n _ => wt_nonneg j n)).trans (harmonic_tau j R)

theorem logs_mono {j k : ℕ} (R : ℕ) (h : j ≤ k) : logs j R ≤ logs k R := by
  have h₁ : 0 ≤ Real.log R := by
    by_cases hr : R = 0
    · simp [hr]
    exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr)
  exact pow_le_pow_right₀ (le_add_of_nonneg_right h₁)
    (pow_le_pow_right₀ (by norm_num : (1:ℕ) ≤ 2) h)

theorem sum_wt {Y : Finset ℕ} {R : ℕ} (h : Y ⊆ Icc 1 R) (j : ℕ) :
    ∑ b ∈ Y, wt j b ≤ logs j R :=
  (sum_le_sum_of_subset_of_nonneg h (f := wt j)
    (fun _ _ _ => wt_nonneg _ _)).trans (harmonic_tau j R)

theorem sum_multiples {Y : Finset ℕ} {R e : ℕ}
    (h : Y ⊆ Icc 1 R) (_he : 0 < e) (j : ℕ) :
    ∑ b ∈ Y.filter (fun b => e ∣ b), wt j b ≤ wt j e * logs j R := by
  let B := Y.filter (fun b => e ∣ b)
  let f := fun b : ℕ => b/e
  have hf (b : ℕ) (hb : b ∈ B) : e*f b = b := Nat.mul_div_cancel' (mem_filter.mp hb).2
  have hi : Set.InjOn f B := by
    intro b hb c hc hbc
    exact (hf _ hb).symm.trans ((congrArg (e*·) hbc).trans (hf _ hc))
  have hs : B.image f ⊆ Icc 1 R := by
    intro c hc
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hc
    obtain ⟨hb₁,hb₂⟩ := mem_Icc.mp (h (mem_filter.mp hb).1)
    have h₁ : f b ≠ 0 := by
      intro h₀
      have hh := hf b hb
      rw [h₀,mul_zero] at hh
      omega
    exact mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr h₁,(Nat.div_le_self b e).trans hb₂⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left (sum_wt hs j) (wt_nonneg _ _))
  rw [sum_image hi,mul_sum]
  apply sum_le_sum
  intro b hb
  calc
    wt j b = wt j (e*f b) := congrArg (wt j) (hf _ hb).symm
    _ ≤ wt j e*wt j (f b) := by
      unfold wt
      rw [div_mul_div_comm,Nat.cast_mul,← mul_pow]
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (tau_nonneg _) (tau_mul _ _) _) (by positivity)

theorem sum_rough_shared {Y : Finset ℕ} {R n : ℕ} {Z : ℝ}
    (h : Y ⊆ Icc 1 R) (hr : ∀ b ∈ Y, roughAt Z b)
    (hz : 0 < Z) (hn : 0 < n) (j : ℕ) :
    ∑ b ∈ Y, (if ¬ b.Coprime n then wt j b else 0) ≤ tau n^(j+1)/Z * logs j R := by
  let U := n.divisors.filter (fun e : ℕ => Z ≤ (e:ℝ))
  have he (e : ℕ) (he : e ∈ U) : wt j e ≤ tau n^j/Z := by
    have h₁ := (mem_filter.mp he).2
    have h₂ : tau e ≤ tau n := Nat.cast_le.mpr (card_le_card
      (Nat.divisors_subset_of_dvd hn.ne' (Nat.dvd_of_mem_divisors (mem_filter.mp he).1)))
    exact div_le_div₀ (pow_nonneg (tau_nonneg _) _) (pow_le_pow_left₀ (tau_nonneg e) h₂ j) hz h₁
  have hpart (b : ℕ) (hb : b ∈ Y) :
      (if ¬ b.Coprime n then wt j b else 0) ≤
        ∑ e ∈ U, if e ∣ b then wt j b else 0 := by
    have hn' (e : ℕ) : 0 ≤ if e ∣ b then wt j b else 0 := by
      by_cases h₀ : e ∣ b
      · rw [ite_eq_left h₀]
        exact wt_nonneg _ _
      simp only [ite_eq_right h₀,le_rfl]
    by_cases hp : b.Coprime n
    · rw [ite_eq_right (show ¬ ¬ b.Coprime n from fun hf => hf hp)]
      exact sum_nonneg fun e _ => hn' e
    rw [ite_eq_left hp]
    have hg := Nat.gcd_pos_of_pos_right b hn
    have hg' : Nat.gcd b n ≠ 1 := hp
    have h₁ := Nat.gcd_dvd_left b n
    have h₂ := Nat.gcd_dvd_right b n
    have hh : Nat.gcd b n ∈ U := mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨h₂,hn.ne'⟩,
      hr b hb _ (by omega) (Int.natCast_dvd_natCast.mpr h₁)⟩
    have ht := single_le_sum (f := fun e => if e ∣ b then wt j b else 0)
      (fun e _ => hn' e) hh
    rwa [ite_eq_left h₁] at ht
  apply (sum_le_sum hpart).trans
  rw [sum_comm]
  apply le_trans (b := ∑ _e ∈ U, tau n^j/Z * logs j R)
  · apply sum_le_sum
    intro e he'
    rw [← sum_filter]
    exact (sum_multiples h (Nat.pos_of_mem_divisors (mem_filter.mp he').1) j).trans
      (mul_le_mul_of_nonneg_right (he e he') (logs_nonneg _ _))
  rw [sum_const,nsmul_eq_mul]
  have hc : (U.card:ℝ) ≤ tau n := Nat.cast_le.mpr (card_filter_le _ _)
  apply (mul_le_mul_of_nonneg_right hc
    (mul_nonneg (div_nonneg (pow_nonneg (tau_nonneg _) _) hz.le) (logs_nonneg _ _))).trans
  rw [pow_succ']
  exact le_of_eq (by ring)

noncomputable def corner (j q n y b : ℕ) :=
  if ¬ b.Coprime (q*n*y) then wt j y*wt j b else 0

theorem corner_nonneg (j q n y b : ℕ) : 0 ≤ corner j q n y b := by
  unfold corner
  split
  · exact mul_nonneg (wt_nonneg _ _) (wt_nonneg _ _)
  exact le_rfl

theorem sum_corner {Y : Finset ℕ} {R n q : ℕ} {Z : ℝ}
    (h : Y ⊆ Icc 1 R) (hr : ∀ b ∈ Y, roughAt Z b)
    (hz : 0 < Z) (hq : 0 < q) (hn : 0 < n) (j : ℕ) :
    (∑ y ∈ Y, ∑ b ∈ Y, corner j q n y b) ≤
      (tau q*tau n)^(j+1)/Z * (logs (2*j+1) R)^2 := by
  let C := (tau q*tau n)^(j+1)/Z
  have hc : 0 ≤ C := by unfold C tau; positivity
  apply le_trans (b := ∑ y ∈ Y, C*logs j R*wt (2*j+1) y)
  · apply sum_le_sum
    intro y hy
    have hy' : 0 < y := (mem_Icc.mp (h hy)).1
    have h₁ := sum_rough_shared h hr hz (mul_pos (mul_pos hq hn) hy') j
    have h₂ := mul_le_mul_of_nonneg_left h₁ (wt_nonneg j y)
    rw [mul_sum] at h₂
    simp only [mul_ite,mul_zero] at h₂
    apply h₂.trans
    have h₃ : tau (q*n*y) ≤ tau q*tau n*tau y :=
      (tau_mul _ _).trans (mul_le_mul_of_nonneg_right (tau_mul _ _) (tau_nonneg _))
    apply le_trans (b := wt j y*((tau q*tau n*tau y)^(j+1)/Z * logs j R))
    · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (tau_nonneg _) h₃ _) hz.le)
        (logs_nonneg _ _)) (wt_nonneg _ _)
    unfold C wt
    rw [mul_pow _ (tau y),show 2*j+1 = j+(j+1) by omega,pow_add (tau y) j (j+1)]
    exact le_of_eq (by ring)
  rw [← mul_sum,sq,← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (logs_mono R (show j ≤ 2*j+1 by omega)) hc)
    (sum_wt h _) (sum_nonneg fun _ _ => wt_nonneg _ _)
    (mul_nonneg hc (logs_nonneg _ _))

def pairGate (n u : ℕ) := n ≠ u ∧ n.Coprime u
def gate (q n u y b : ℕ) := pairGate n u ∧ y.Coprime (q*n*b) ∧ b.Coprime (q*u*y)

noncomputable def pairLoss (Z : ℝ) (n u : ℕ) : ℝ := by
  classical
  exact (if pairGate n u then (0:ℝ) else 1)+2/Z

noncomputable def pairBudget (j n u : ℕ) := tau n^(3*j+1)+tau u^(3*j+1)

theorem pairBudget_bound {n u : ℕ} (_hn : 0 < n) (_hu : 0 < u) (j : ℕ) :
    tau n^j*tau u^j*tau n^(j+1) ≤ pairBudget j n u := by
  have h₁ := tau_nonneg n
  have h₂ := tau_nonneg u
  unfold pairBudget
  rcases le_total (tau n) (tau u) with h|h
  · apply le_trans _ (le_add_of_nonneg_left (pow_nonneg h₁ _))
    rw [show 3*j+1 = (j+j)+(j+1) by omega,pow_add (tau u) (j+j) (j+1),pow_add (tau u) j j]
    gcongr
  apply le_trans _ (le_add_of_nonneg_right (pow_nonneg h₂ _))
  rw [show 3*j+1 = (j+j)+(j+1) by omega,pow_add (tau n) (j+j) (j+1),pow_add (tau n) j j]
  gcongr

theorem pairBudget_basic {n u : ℕ} (hn : 0 < n) (hu : 0 < u) (j : ℕ) :
    tau n^j*tau u^j ≤ pairBudget j n u :=
  (le_mul_of_one_le_right (mul_nonneg (pow_nonneg (tau_nonneg _) _) (pow_nonneg (tau_nonneg _) _))
    (one_le_pow₀ (tau_one hn))).trans (pairBudget_bound hn hu j)

theorem sum_gate {Y : Finset ℕ} {R q n u : ℕ} {Z : ℝ}
    (h : Y ⊆ Icc 1 R) (hr : ∀ b ∈ Y, roughAt Z b)
    (hz : 0 < Z) (hq : 0 < q) (hn : 0 < n) (hu : 0 < u) (j : ℕ)
    (W : ℕ → ℕ → ℝ) (hw : ∀ y ∈ Y, ∀ b ∈ Y, W y b ≤
      tau n^j*tau u^j*(wt j y*wt j b)) (hg : ∀ y ∈ Y, ∀ b ∈ Y, gate q n u y b → W y b = 0) :
    (∑ y ∈ Y, ∑ b ∈ Y, W y b) ≤
      tau q^(j+1)*logs (2*j+1) R^2 * (pairBudget j n u*pairLoss Z n u) := by
  classical
  let K := tau n^j*tau u^j
  let A := if pairGate n u then (0:ℝ) else 1
  let H := logs (2*j+1) R
  let B := pairBudget j n u
  have hK : 0 ≤ K := by unfold K tau; positivity
  have hA : 0 ≤ A := by unfold A; split <;> norm_num
  have hB : 0 ≤ B := by unfold B pairBudget tau; positivity
  have hq' := tau_one hq
  have ht : 0 ≤ tau q := tau_nonneg q
  have ht' : 1 ≤ tau q^(j+1) := one_le_pow₀ hq'
  have h₁ (y : ℕ) (hy : y ∈ Y) (b : ℕ) (hb : b ∈ Y) :
      W y b ≤ K*((A*(wt j y*wt j b)+corner j q n b y)+corner j q u y b) := by
    have h₂ := corner_nonneg j q n b y
    have h₃ := corner_nonneg j q u y b
    have h₄ := mul_nonneg (wt_nonneg j y) (wt_nonneg j b)
    by_cases hc : gate q n u y b
    · rw [hg _ hy _ hb hc]
      positivity
    apply (hw _ hy _ hb).trans
    apply mul_le_mul_of_nonneg_left _ hK
    by_cases hp : pairGate n u
    · by_cases hi : y.Coprime (q*n*b)
      · have he : ¬ b.Coprime (q*u*y) := fun h' => hc ⟨hp,hi,h'⟩
        rw [show corner j q u y b = wt j y*wt j b from ite_eq_left he]
        exact le_add_of_nonneg_left (add_nonneg (mul_nonneg hA h₄) h₂)
      rw [show corner j q n b y = wt j b*wt j y from ite_eq_left hi,mul_comm (wt j b)]
      exact (le_add_of_nonneg_left (mul_nonneg hA h₄)).trans (le_add_of_nonneg_right h₃)
    rw [show A = 1 from ite_eq_right hp,one_mul]
    exact (le_add_of_nonneg_right h₂).trans (le_add_of_nonneg_right h₃)
  apply (sum_le_sum (fun y hy => sum_le_sum (h₁ y hy))).trans
  simp only [← mul_sum,sum_add_distrib]
  rw [sum_comm (f := fun y b => corner j q n b y)]
  have hbase : (∑ y ∈ Y, wt j y*(∑ b ∈ Y, wt j b)) ≤ H^2 := by
    rw [← sum_mul,← sq]
    exact pow_le_pow_left₀ (sum_nonneg fun _ _ => wt_nonneg _ _)
      ((sum_wt h j).trans (logs_mono R (by omega))) _
  have hc₁ := sum_corner h hr hz hq hn j
  have hc₂ := sum_corner h hr hz hq hu j
  apply (mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left hbase hA) hc₁) hc₂) hK).trans
  have ha : K ≤ tau q^(j+1)*B := (pairBudget_basic hn hu j).trans
    (le_mul_of_one_le_left hB ht')
  have hb : K*tau n^(j+1) ≤ B := pairBudget_bound hn hu j
  have hc : K*tau u^(j+1) ≤ B := by
    simpa only [K,B,pairBudget,mul_comm (tau u^j),add_comm] using pairBudget_bound hu hn j
  change K*(A*H^2+(tau q*tau n)^(j+1)/Z*H^2+(tau q*tau u)^(j+1)/Z*H^2) ≤
    tau q^(j+1)*H^2*(B*(A+2/Z))
  rw [mul_pow,mul_pow]
  let V := tau q^(j+1)*H^2/Z
  calc
    _ = K*(A*H^2)+(K*tau n^(j+1))*V+(K*tau u^(j+1))*V := by dsimp [V]; ring
    _ ≤ ((tau q^(j+1)*B)*(A*H^2))+B*V+B*V := add_le_add
      (add_le_add (mul_le_mul_of_nonneg_right ha (by positivity))
        (mul_le_mul_of_nonneg_right hb (by dsimp [V]; positivity)))
      (mul_le_mul_of_nonneg_right hc (by dsimp [V]; positivity))
    _ = _ := by dsimp [V]; ring

theorem class_card {N d : ℕ} {Z : ℝ} {I : Finset ℕ}
    (hi : I ⊆ Icc 1 N) (hn : 0 < N) (hz : 0 < Z) (hd : Z ≤ d)
    (hr : ∀ i ∈ I, ∀ j ∈ I, Nat.ModEq d i j) :
    (I.card:ℝ) ≤ (N:ℝ)/Z+1 := by
  let f := fun i : ℕ => (N:ℤ)+i
  have hf : Set.InjOn f I := by
    intro i _ j _ he
    unfold f at he
    omega
  rw [← card_image_of_injOn hf]
  apply progression_card (q := (d:ℤ)) hz (by exact_mod_cast hn) (by simpa only [Int.cast_natCast] using hd)
  · intro i h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    have hu : (j:ℝ) ≤ N := by exact_mod_cast (mem_Icc.mp (hi hj)).2
    unfold central f
    push_cast
    constructor <;> linarith
  intro i h j h'
  obtain ⟨u,hu,rfl⟩ := mem_image.mp h
  obtain ⟨v,hv,rfl⟩ := mem_image.mp h'
  unfold f
  rw [add_sub_add_left_eq_sub]
  exact (hr v hv u hu).dvd

theorem pair_card {N n g : ℕ} {Z : ℝ} {I : Finset ℕ}
    (hi : I ⊆ Icc 1 N) (hN : 0 < N) (hn : 0 < n) (hz : 0 < Z) (hg : 0 < g)
    (hr : roughAt Z n) (hc : n.Coprime g)
    (hp : ∀ u ∈ I, Nat.ModEq g n u) (hb : ∀ u ∈ I, ¬ pairGate n u) :
    (I.card:ℝ) ≤ 1+tau n*((N:ℝ)/(g*Z)+1) := by
  let U := n.divisors.filter fun e : ℕ => Z ≤ (e:ℝ)
  let Y := fun e : ℕ => I.filter fun u => Nat.ModEq (g*e) n u
  have hs : I ⊆ {n} ∪ U.biUnion Y := by
    intro u h
    by_cases he : n = u
    · exact mem_union_left _ (mem_singleton.mpr he.symm)
    have hn' : ¬ n.Coprime u := fun h' => hb _ h ⟨he,h'⟩
    let e := Nat.gcd n u
    have h₁ : 1 < e := by
      have h₂ : e ≠ 1 := hn'
      have h₃ : 0 < e := Nat.gcd_pos_of_pos_left u hn
      omega
    have hen : e ∣ n := Nat.gcd_dvd_left _ _
    have heu : e ∣ u := Nat.gcd_dvd_right _ _
    have he' : e ∈ U := mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hen,hn.ne'⟩,
      hr e h₁ (Int.natCast_dvd_natCast.mpr hen)⟩
    have heq := Nat.Coprime.of_dvd_right hen hc.symm
    have h₄ : Nat.ModEq e n u := Nat.modEq_iff_dvd.mpr
      (dvd_sub (Int.natCast_dvd_natCast.mpr heu) (Int.natCast_dvd_natCast.mpr hen))
    exact mem_union_right _ (mem_biUnion.mpr ⟨e,he',mem_filter.mpr
      ⟨h,(Nat.modEq_and_modEq_iff_modEq_mul heq).mp ⟨hp _ h,h₄⟩⟩⟩)
  have hY (e : ℕ) (h : e ∈ U) : ((Y e).card:ℝ) ≤ (N:ℝ)/(g*Z)+1 := by
    apply class_card (I := Y e) (d := g*e) ((filter_subset _ _).trans hi) hN (by positivity)
    · rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left (mem_filter.mp h).2 (by positivity)
    intro i h₁ j h₂
    exact (mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2
  apply (Nat.cast_le.mpr ((card_le_card hs).trans (card_union_le _ _))).trans
  rw [Nat.cast_add,card_singleton,Nat.cast_one]
  apply add_le_add le_rfl
  apply (Nat.cast_le.mpr card_biUnion_le).trans
  rw [Nat.cast_sum]
  apply (sum_le_sum hY).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) (by positivity)

theorem pairLoss_sum {N n g : ℕ} {Z : ℝ} {I : Finset ℕ}
    (hi : I ⊆ Icc 1 N) (hN : 0 < N) (hn : 0 < n) (hz : 1 ≤ Z) (hg : 0 < g)
    (hr : roughAt Z n) (hc : n.Coprime g) (hp : ∀ u ∈ I, Nat.ModEq g n u) :
    ∑ u ∈ I, pairLoss Z n u ≤ 4*tau n*((N:ℝ)/(g*Z)+1) := by
  classical
  have hz' : 0 < Z := zero_lt_one.trans_le hz
  let J := I.filter fun u => ¬ pairGate n u
  have he : ∑ u ∈ I, pairLoss Z n u = (J.card:ℝ)+I.card*(2/Z) := by
    unfold pairLoss
    rw [sum_add_distrib,sum_const,nsmul_eq_mul]
    have h (u : ℕ) : (if pairGate n u then (0:ℝ) else 1) =
        (if ¬ pairGate n u then 1 else 0) := by
      by_cases h₀ : pairGate n u <;> simp [h₀]
    simp only [h,← sum_filter,sum_const,nsmul_eq_mul,mul_one,J]
  have h₁ := pair_card (I := J) ((filter_subset _ _).trans hi) hN hn hz' hg hr hc
    (fun _ h => hp _ (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2)
  have h₂ := class_card (d := g) (Z := (g:ℝ)) hi hN (by positivity) le_rfl
    (fun i hi' j hj => (hp i hi').symm.trans (hp j hj))
  let T := (N:ℝ)/(g*Z)+1
  have h₃ : 1 ≤ T := le_add_of_nonneg_left (by positivity)
  have h₄ : T ≤ tau n*T := le_mul_of_one_le_left (zero_le_one.trans h₃) (tau_one hn)
  have h₅ : ((N:ℝ)/g+1)*(2/Z) ≤ 2*T := by
    unfold T
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg g)]
  rw [he]
  apply (add_le_add h₁ ((mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ 2/Z)).trans h₅)).trans
  change 1+tau n*T+2*T ≤ 4*tau n*T
  linarith only [h₃,h₄]

def pairs (I : Finset ℕ) (g : ℕ) :=
  (I ×ˢ I).filter fun t => Nat.ModEq g t.1 t.2

theorem pairLoss_symm (Z : ℝ) (n u : ℕ) : pairLoss Z u n = pairLoss Z n u := by
  have he : pairGate u n ↔ pairGate n u :=
    ⟨fun h => ⟨h.1.symm,h.2.symm⟩,fun h => ⟨h.1.symm,h.2.symm⟩⟩
  simp only [pairLoss,he]

theorem pair_total {N g : ℕ} {Z : ℝ} {I : Finset ℕ}
    (hi : I ⊆ Icc 1 N) (hN : 0 < N) (hz : 1 ≤ Z) (hg : 0 < g)
    (hr : ∀ n ∈ I, roughAt Z n) (hc : ∀ n ∈ I, n.Coprime g) (j : ℕ) :
    (∑ t ∈ pairs I g, pairBudget j t.1 t.2*pairLoss Z t.1 t.2) ≤
      8*((N:ℝ)/(g*Z)+1)*N*logs (3*j+2) N := by
  let A := fun n => tau n^(3*j+1)
  let T := (N:ℝ)/(g*Z)+1
  have hz' := zero_lt_one.trans_le hz
  have ht : 0 ≤ T := by unfold T; positivity
  have hs : (∑ t ∈ pairs I g, A t.2*pairLoss Z t.1 t.2) =
      ∑ t ∈ pairs I g, A t.1*pairLoss Z t.1 t.2 := by
    simp only [pairs,sum_filter,sum_product]
    rw [sum_comm]
    apply sum_congr rfl
    intro n _
    apply sum_congr rfl
    intro u _
    simp only [pairLoss_symm Z n u,show Nat.ModEq g u n ↔ Nat.ModEq g n u from
      ⟨fun h => h.symm,fun h => h.symm⟩]
  have h₁ : (∑ t ∈ pairs I g, A t.1*pairLoss Z t.1 t.2) ≤
      4*T*((N:ℝ)*logs (3*j+2) N) := by
    have hm : ∑ n ∈ I, tau n^(3*j+2) ≤ (N:ℝ)*logs (3*j+2) N :=
      (sum_le_sum_of_subset_of_nonneg hi
        (f := fun n => tau n^(3*j+2)) (fun _ _ _ => pow_nonneg (tau_nonneg _) _)).trans
        (tau_moment _ _)
    apply le_trans _ (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 4*T))
    rw [pairs,sum_filter,sum_product,mul_sum]
    apply sum_le_sum
    intro n h
    let J := I.filter fun u => Nat.ModEq g n u
    rw [← sum_filter]
    change (∑ u ∈ J, A n*pairLoss Z n u) ≤ _
    rw [← mul_sum]
    apply (mul_le_mul_of_nonneg_left
      (pairLoss_sum (I := J) ((filter_subset _ _).trans hi) hN
        (mem_Icc.mp (hi h)).1 hz hg (hr n h) (hc n h) (fun _ h' => (mem_filter.mp h').2))
      (show 0 ≤ A n by unfold A tau; positivity)).trans
    unfold A T
    rw [show 3*j+2 = (3*j+1)+1 by omega,pow_succ _ (3*j+1)]
    exact le_of_eq (by ring)
  unfold pairBudget
  simp only [add_mul,sum_add_distrib]
  change (∑ t ∈ pairs I g, A t.1*pairLoss Z t.1 t.2)+
    (∑ t ∈ pairs I g, A t.2*pairLoss Z t.1 t.2) ≤ _
  rw [hs]
  exact (add_le_add h₁ h₁).trans_eq (by unfold T; ring)

noncomputable def scale (j q s : ℕ) := 2*tau q^(2*j+1)/((q:ℝ)*s)
noncomputable def cost (j N Q R : ℕ) (D Z : ℝ) :=
  16*logs (3*j+2) Q*(logs (2*j+1) R)^2*((N:ℝ)/(D*Z)+1)*N*logs (3*j+2) N

theorem row_total {N R q g s : ℕ} {Z : ℝ} {I Y : Finset ℕ}
    (hi : I ⊆ Icc 1 N) (hy : Y ⊆ Icc 1 R) (hN : 0 < N) (hz : 1 ≤ Z)
    (hq : 0 < q) (hg : 0 < g) (hr : ∀ n ∈ I, roughAt Z n)
    (hc : ∀ n ∈ I, n.Coprime g) (hr' : ∀ b ∈ Y, roughAt Z b) (j : ℕ)
    (W : ℕ → ℕ → ℕ → ℕ → ℂ)
    (hw : ∀ t ∈ pairs I g, ∀ y ∈ Y, ∀ b ∈ Y, ‖W t.1 t.2 y b‖ ≤
      scale j q s*(tau t.1^j*tau t.2^j*(wt j y*wt j b)))
    (hgate : ∀ t ∈ pairs I g, ∀ y ∈ Y, ∀ b ∈ Y, gate q t.1 t.2 y b → W t.1 t.2 y b = 0) :
    ‖∑ t ∈ pairs I g, ∑ y ∈ Y, ∑ b ∈ Y, W t.1 t.2 y b‖ ≤
      scale j q s*(tau q^(j+1)*logs (2*j+1) R^2)*
        (8*((N:ℝ)/(g*Z)+1)*N*logs (3*j+2) N) := by
  classical
  have hsc : 0 ≤ scale j q s := by unfold scale tau; positivity
  have hq' := tau_nonneg q
  apply le_trans _ (mul_le_mul_of_nonneg_left (pair_total hi hN hz hg hr hc j)
    (show 0 ≤ scale j q s*(tau q^(j+1)*logs (2*j+1) R^2) by positivity))
  rw [mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro t h
  obtain ⟨hn,hu⟩ := mem_product.mp (mem_filter.mp h).1
  let F := fun y b => if gate q t.1 t.2 y b then (0:ℝ) else
    tau t.1^j*tau t.2^j*(wt j y*wt j b)
  have hF (y : ℕ) (_hy : y ∈ Y) (b : ℕ) (_hb : b ∈ Y) :
      F y b ≤ tau t.1^j*tau t.2^j*(wt j y*wt j b) := by
    unfold F
    split
    · unfold wt tau
      positivity
    exact le_rfl
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (sum_gate hy hr' (zero_lt_one.trans_le hz) hq (mem_Icc.mp (hi hn)).1
      (mem_Icc.mp (hi hu)).1 j F hF (fun _ _ _ _ h' => ite_eq_left h')) hsc)
  rw [mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro y h'
  rw [mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro b h''
  unfold F
  split_ifs with h₀
  · rw [hgate t h y h' b h'' h₀,norm_zero,mul_zero]
  exact hw t h y h' b h''

def step (i : Bool) (q : ℕ) := if i then q else 1
def den (i : Bool) (q : ℕ) := if i then 1 else q

theorem step_mul (i : Bool) (q : ℕ) : step i q*den i q = q := by
  cases i <;> simp [step,den]

def allowed (i : Bool) (q n u y b : ℕ) :=
  n.Coprime y ∧ u.Coprime b ∧ (i = true → pairGate n u ∧ b.Coprime (q*y))

theorem gate_allowed {q n u y b : ℕ} (i : Bool) (h : gate q n u y b) :
    allowed i q n u y b := by
  obtain ⟨hn,hy,hb⟩ := h
  have hy' := Nat.coprime_mul_iff_right.mp hy
  have hb' := Nat.coprime_mul_iff_right.mp hb
  have hu' := Nat.coprime_mul_iff_right.mp hb'.1
  exact ⟨(Nat.coprime_mul_iff_right.mp hy'.1).2.symm,hu'.2.symm,
    fun _ => ⟨hn,hu'.1.mul_right hb'.2⟩⟩

noncomputable def rawDensity (i : Bool) (q y b : ℕ) : ℂ :=
  if i then 1/((q*y*b:ℕ):ℂ)
  else ((q*y*b).totient:ℂ)/(((q*y).totient:ℂ)*(q*b).totient*((q*y*b:ℕ):ℂ))

theorem density_eq {i : Bool} {q y b n u : ℕ} (hq : 0 < q) (hy : 0 < y)
    (hb : 0 < b) (h : allowed i q n u y b) :
    rawDensity i q y b = (Rotation.density q y b:ℂ)/((den i q).totient:ℂ) := by
  have h₁ : 0 < q.totient := Nat.totient_pos.mpr hq
  have h₂ : 0 < (q*y).totient := Nat.totient_pos.mpr (mul_pos hq hy)
  have h₃ : 0 < b.totient := Nat.totient_pos.mpr hb
  have h₄ : 0 < (q*b).totient := Nat.totient_pos.mpr (mul_pos hq hb)
  have hq' : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hy' : (y:ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hb' : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have ht₁ : (q.totient:ℂ) ≠ 0 := by exact_mod_cast h₁.ne'
  have ht₂ : ((q*y).totient:ℂ) ≠ 0 := by exact_mod_cast h₂.ne'
  have ht₃ : (b.totient:ℂ) ≠ 0 := by exact_mod_cast h₃.ne'
  have ht₄ : ((q*b).totient:ℂ) ≠ 0 := by exact_mod_cast h₄.ne'
  cases i
  · simp only [rawDensity,den,Rotation.density,Bool.false_eq_true,ite_false]
    push_cast
    field_simp [hq',hy',hb',ht₁,ht₂,ht₄]
  have hc := (h.2.2 rfl).2.symm
  have hc' := (Nat.coprime_mul_iff_left.mp hc).1
  simp only [rawDensity,den,Rotation.density,ite_true,Nat.totient_one,Nat.cast_one,div_one,
    Nat.totient_mul hc,Nat.totient_mul hc']
  push_cast
  field_simp [hq',hy',hb',ht₁,ht₂,ht₃]

noncomputable def columnTerm (i full : Bool) (c : ℕ → ℂ) (ℓ : ℕ → ℕ → ℂ)
    (q n u y b : ℕ) : ℂ := by
  classical
  exact (c n*star (c u)) * (ℓ q y*star (ℓ q b)) *
    (if full then (Rotation.density q y b:ℂ)/((den i q).totient:ℂ)
      else if allowed i q n u y b then rawDensity i q y b else 0)

noncomputable def removed (i : Bool) (c : ℕ → ℂ) (ℓ : ℕ → ℕ → ℂ)
    (q n u y b : ℕ) := columnTerm i true c ℓ q n u y b - columnTerm i false c ℓ q n u y b

theorem removed_zero {q n u y b : ℕ} (i : Bool) (c : ℕ → ℂ) (ℓ : ℕ → ℕ → ℂ)
    (hq : 0 < q) (hy : 0 < y) (hb : 0 < b) (h : allowed i q n u y b) :
    removed i c ℓ q n u y b = 0 := by
  simp only [removed,columnTerm,ite_true,Bool.false_eq_true,ite_false,ite_eq_left h,
    density_eq hq hy hb h,sub_self]

theorem removed_bound {q n u y b k : ℕ} {c : ℕ → ℂ} {ℓ : ℕ → ℕ → ℂ}
    (i : Bool) (hq : 0 < q) (hy : 0 < y) (hb : 0 < b) (hn : 0 < n) (hu : 0 < u)
    (hc : ‖c n‖ ≤ tau n^k) (hc' : ‖c u‖ ≤ tau u^k)
    (hℓ : ‖ℓ q y‖ ≤ tau (q*y)^k) (hℓ' : ‖ℓ q b‖ ≤ tau (q*b)^k) :
    ‖removed i c ℓ q n u y b‖ ≤
      scale (k+1) q (den i q)*(tau n^(k+1)*tau u^(k+1)*(wt (k+1) y*wt (k+1) b)) := by
  classical
  by_cases h : allowed i q n u y b
  · rw [removed_zero i c ℓ hq hy hb h,norm_zero]
    unfold scale wt tau
    positivity
  have hs : 0 < den i q := by cases i <;> simp [den,hq]
  have hd : den i q ∣ q := ⟨step i q,by rw [mul_comm,step_mul]⟩
  have hp := Nat.totient_pos.mpr hs
  have hτ : tau (den i q) ≤ tau q :=
    Nat.cast_le.mpr (card_le_card (Nat.divisors_subset_of_dvd hq.ne' hd))
  have hr : 1/((den i q).totient:ℝ) ≤ 2*tau q/den i q := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact (totient_lower hs).trans (mul_le_mul_of_nonneg_right
      (hτ.trans (by linarith only [tau_nonneg q])) (by positivity))
  have hw : ‖ℓ q y*star (ℓ q b)*(Rotation.density q y b:ℂ)‖ ≤
      tau q^(2*(k+1))*(wt (k+1) y*wt (k+1) b)/q := by
    rw [le_div_iff₀ (by positivity : (0:ℝ) < q),mul_comm]
    exact Rotation.coefficient_bound hq hy hb hℓ hℓ'
  have h₁ : ‖c n*star (c u)‖ ≤ tau n^(k+1)*tau u^(k+1) := by
    rw [norm_mul,norm_star]
    apply (mul_le_mul hc hc' (norm_nonneg _) (pow_nonneg (tau_nonneg _) _)).trans
    exact mul_le_mul (pow_le_pow_right₀ (tau_one hn) (by omega))
      (pow_le_pow_right₀ (tau_one hu) (by omega)) (pow_nonneg (tau_nonneg _) _)
      (pow_nonneg (tau_nonneg _) _)
  have he : removed i c ℓ q n u y b = (c n*star (c u)) *
      (ℓ q y*star (ℓ q b)*(Rotation.density q y b:ℂ))*(1/((den i q).totient:ℂ)) := by
    simp only [removed,columnTerm,ite_true,Bool.false_eq_true,ite_false,ite_eq_right h,mul_zero,sub_zero]
    ring
  rw [he,norm_mul,norm_mul (c n*star (c u)),norm_div,norm_one,Complex.norm_natCast]
  apply (mul_le_mul (mul_le_mul h₁ hw (norm_nonneg _) (by unfold tau; positivity))
    hr (by positivity) (by unfold wt tau; positivity)).trans
  unfold scale
  rw [pow_succ _ (2*(k+1))]
  exact le_of_eq (by ring)

def unitBox (I : Finset ℕ) (q : ℕ) := I.filter fun n => n.Coprime q

noncomputable def row (i full : Bool) (I Y : Finset ℕ) (c : ℕ → ℂ) (ℓ : ℕ → ℕ → ℂ)
    (q : ℕ) := ∑ t ∈ pairs (unitBox I q) (step i q),
      ∑ y ∈ Y, ∑ b ∈ Y, columnTerm i full c ℓ q t.1 t.2 y b

noncomputable def block (i full : Bool) (I J Y : Finset ℕ) (c w : ℕ → ℂ)
    (ℓ : ℕ → ℕ → ℂ) := ∑ q ∈ J, w q*row i full I Y c ℓ q

theorem row_budget {D Z : ℝ} {q : ℕ} (hd : 0 < D) (hz : 0 < Z) (hq : D ≤ q)
    (i : Bool) (j R N : ℕ) :
    scale j q (den i q)*(tau q^(j+1)*logs (2*j+1) R^2)*
      (8*((N:ℝ)/(step i q*Z)+1)*N*logs (3*j+2) N) ≤
    16*wt (3*j+2) q*(logs (2*j+1) R)^2*((N:ℝ)/(D*Z)+1)*N*logs (3*j+2) N := by
  have hq₀ := hd.trans_le hq
  have he : ((N:ℝ)/(step i q*Z)+1)/den i q ≤ (N:ℝ)/(D*Z)+1 := by
    have hs : 1 ≤ (den i q:ℝ) := by
      have hq₁ : 0 < q := by exact_mod_cast hq₀
      exact_mod_cast (show 1 ≤ den i q by
        cases i
        · simp only [den,Bool.false_eq_true,ite_false]
          omega
        · simp only [den,ite_true,le_rfl])
    rw [add_div,← div_mul_eq_div_div]
    have ht : (step i q:ℝ)*Z*den i q = (q:ℝ)*Z := by
      rw [mul_right_comm,← Nat.cast_mul,step_mul]
    rw [ht]
    exact add_le_add (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right hq hz.le)) (div_le_self (by norm_num) hs)
  let L := 16*wt (3*j+2) q*(logs (2*j+1) R)^2*((N:ℝ)*logs (3*j+2) N)
  have hl : 0 ≤ L := mul_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) (wt_nonneg _ _)) (sq_nonneg _))
    (mul_nonneg (Nat.cast_nonneg _) (logs_nonneg _ _))
  apply le_trans (b := L*(((N:ℝ)/(step i q*Z)+1)/den i q))
  · unfold L wt scale
    rw [show 3*j+2 = (2*j+1)+(j+1) by omega,pow_add (tau q) (2*j+1) (j+1)]
    exact le_of_eq (by ring)
  exact (mul_le_mul_of_nonneg_left he hl).trans_eq (by unfold L; ring)

theorem recover {I J Y : Finset ℕ} {N Q R k : ℕ} {D Z : ℝ}
    {c w : ℕ → ℂ} {ℓ : ℕ → ℕ → ℂ} (i : Bool)
    (hi : I ⊆ Icc 1 N) (hj : J ⊆ Icc 1 Q) (hy : Y ⊆ Icc 1 R)
    (hn : 0 < N) (hz : 1 ≤ Z) (hd : 0 < D) (hd' : ∀ q ∈ J, D ≤ (q:ℝ))
    (hr : ∀ n ∈ I, roughAt Z n) (hr' : ∀ b ∈ Y, roughAt Z b)
    (hw : ∀ q ∈ J, ‖w q‖ ≤ 1) (hc : ∀ n ∈ I, ‖c n‖ ≤ tau n^k)
    (hℓ : ∀ q ∈ J, ∀ y ∈ Y, ‖ℓ q y‖ ≤ tau (q*y)^k) :
    ‖block i true I J Y c w ℓ-block i false I J Y c w ℓ‖ ≤ cost (k+1) N Q R D Z := by
  let j := k+1
  let L := 16*(logs (2*j+1) R)^2*((N:ℝ)/(D*Z)+1)*N*logs (3*j+2) N
  have hz' := zero_lt_one.trans_le hz
  have hh := logs_nonneg (3*j+2) N
  have hl : 0 ≤ L := by unfold L; positivity
  unfold block
  rw [← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ q ∈ J, wt (3*j+2) q*L)
  · apply sum_le_sum
    intro q hq
    have hq₀ : 0 < q := (mem_Icc.mp (hj hq)).1
    have hg : 0 < step i q := by cases i <;> simp [step,hq₀]
    have h₁ : unitBox I q ⊆ Icc 1 N := (filter_subset _ _).trans hi
    have h₂ : ∀ n ∈ unitBox I q, n.Coprime (step i q) := by
      intro n h
      exact Nat.Coprime.of_dvd_right ⟨den i q,(step_mul i q).symm⟩ (mem_filter.mp h).2
    have h₃ : ∀ n ∈ unitBox I q, roughAt Z n := fun n h => hr n (mem_filter.mp h).1
    rw [← mul_sub,norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) (hw q hq)).trans
    have he : row i true I Y c ℓ q-row i false I Y c ℓ q =
        ∑ t ∈ pairs (unitBox I q) (step i q), ∑ y ∈ Y, ∑ b ∈ Y,
          removed i c ℓ q t.1 t.2 y b := by
      simp only [row,removed,sum_sub_distrib]
    rw [he]
    apply le_trans _ ((row_budget hd hz' (hd' q hq) i j R N).trans_eq (by unfold L; ring))
    apply row_total h₁ hy hn hz hq₀ hg h₃ h₂ hr' j (removed i c ℓ q)
    · intro t ht y hy' b hb
      obtain ⟨h₄,h₅⟩ := mem_product.mp (mem_filter.mp ht).1
      exact removed_bound i hq₀ (mem_Icc.mp (hy hy')).1 (mem_Icc.mp (hy hb)).1
        (mem_Icc.mp (h₁ h₄)).1 (mem_Icc.mp (h₁ h₅)).1 (hc _ (mem_filter.mp h₄).1)
        (hc _ (mem_filter.mp h₅).1) (hℓ _ hq y hy') (hℓ _ hq b hb)
    intro t _ y hy' b hb h'
    exact removed_zero i c ℓ hq₀ (mem_Icc.mp (hy hy')).1 (mem_Icc.mp (hy hb)).1 (gate_allowed i h')
  rw [← sum_mul]
  exact (mul_le_mul_of_nonneg_right (sum_wt hj (3*j+2)) hl).trans_eq (by
    unfold L cost j
    ring)

noncomputable def extend (I : Finset ℕ) (c : ℕ → ℂ) (n : ℕ) :=
  if n ∈ I then c n else 0

theorem pair_main (i : Bool) (q : ℕ) (I Y : Finset ℕ) (c : ℕ → ℂ) (ℓ : ℕ → ℕ → ℂ) :
    row i true I Y c ℓ q =
      Rotation.kernel Y ℓ q*((∑ t ∈ pairs (unitBox I q) (step i q),
        c t.1*star (c t.2))/((den i q).totient:ℂ)) := by
  rw [row,sum_div,mul_sum]
  apply sum_congr rfl
  intro t _
  simp only [Rotation.kernel,sum_mul,columnTerm,ite_true]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro b _
  ring

theorem sum_extend {I : Finset ℕ} {N : ℕ} (hi : I ⊆ range N) (q : ℕ) (c F : ℕ → ℂ) :
    (∑ n ∈ range N, if n.Coprime q then extend I c n*F n else 0) =
      ∑ n ∈ unitBox I q, c n*F n := by
  rw [← sum_filter]
  symm
  calc
    _ = ∑ n ∈ unitBox I q, extend I c n*F n := by
      apply sum_congr rfl
      intro n h
      rw [extend,ite_eq_left (mem_filter.mp h).1]
    _ = _ := by
      apply sum_subset (filter_subset_filter _ hi)
      intro n h h'
      have he : n ∉ I := fun hn => h' (mem_filter.mpr ⟨hn,(mem_filter.mp h).2⟩)
      rw [extend,ite_eq_right he,zero_mul]

theorem agree_extend {I : Finset ℕ} {N : ℕ} (hi : I ⊆ range N) (q : ℕ) (c : ℕ → ℂ) :
    Rotation.agree N (extend I c) q =
      ∑ t ∈ pairs (unitBox I q) q, c t.1*star (c t.2) := by
  let F := fun n : ℕ => star (∑ m ∈ range N,
    if (q:ℤ) ∣ (m:ℤ)-n then extend I c m else 0)
  rw [Rotation.agree,sum_extend hi q c F,pairs,sum_filter,sum_product]
  apply sum_congr rfl
  intro n hn
  have hc : n.Coprime q := (mem_filter.mp hn).2
  have he : ∑ m ∈ range N, (if (q:ℤ) ∣ (m:ℤ)-n then extend I c m else 0) =
      ∑ m ∈ unitBox I q, if Nat.ModEq q n m then c m else 0 := by
    simp only [← Nat.modEq_iff_dvd]
    symm
    calc
      _ = ∑ m ∈ unitBox I q, if Nat.ModEq q n m then extend I c m else 0 := by
        apply sum_congr rfl
        intro m hm
        rw [extend,ite_eq_left (mem_filter.mp hm).1]
      _ = _ := by
        apply sum_subset ((filter_subset _ _).trans hi)
        intro m _ hm
        split_ifs with hmod
        · unfold extend
          apply ite_eq_right
          intro hmi
          have hmc : m.Coprime q := hmod.gcd_eq.symm.trans hc
          exact hm (mem_filter.mpr ⟨hmi,hmc⟩)
        rfl
  unfold F
  rw [he,star_sum,mul_sum]
  apply sum_congr rfl
  intro m _
  split_ifs <;> simp

theorem full_pair {I : Finset ℕ} {N : ℕ} (hi : I ⊆ range N) (q : ℕ) (c : ℕ → ℂ) :
    Rotation.total N (extend I c) q*star (Rotation.total N (extend I c) q) =
      ∑ t ∈ pairs (unitBox I q) 1, c t.1*star (c t.2) := by
  have ht : Rotation.total N (extend I c) q = ∑ n ∈ unitBox I q, c n := by
    simpa only [Rotation.total,mul_one] using sum_extend hi q c (fun _ => 1)
  have he (n m : ℕ) : Nat.ModEq 1 n m := Nat.modEq_one
  rw [ht,star_sum,sum_mul_sum,pairs,sum_filter,sum_product]
  simp only [he,ite_true]

theorem full_difference {I : Finset ℕ} {N : ℕ} (hi : I ⊆ range N)
    (J Y : Finset ℕ) (c w : ℕ → ℂ) (ℓ : ℕ → ℕ → ℂ) :
    block true true I J Y c w ℓ-block false true I J Y c w ℓ =
    Rotation.mainPair J Y w ℓ (Rotation.agree N (extend I c)) -
      Rotation.mainPair J Y w ℓ (fun q => Rotation.total N (extend I c) q*
        star (Rotation.total N (extend I c) q)/(q.totient:ℂ)) := by
  simp only [block,pair_main,Rotation.mainPair,agree_extend hi,full_pair hi,step,den,ite_true,
    Bool.false_eq_true,ite_false,Nat.totient_one,Nat.cast_one,div_one,mul_assoc]

theorem rough_extend {I : Finset ℕ} {N L : ℕ} {Z : ℝ} (hl : (L:ℝ) < Z)
    (hr : ∀ n ∈ I, roughAt Z n) (c : ℕ → ℂ) :
    Rotation.rough N L (extend I c) := by
  intro q hq n _ h
  have hn : n ∈ I := by
    by_contra h'
    exact h (ite_eq_right h')
  have hq' : 0 < q := (mem_Icc.mp hq).1
  have hg := Nat.gcd_pos_of_pos_right n hq'
  by_contra hc
  have hc' : Nat.gcd n q ≠ 1 := hc
  have he := hr n hn _ (by omega : 1 < Nat.gcd n q)
    (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _))
  exact (not_le_of_gt hl) (he.trans (Nat.cast_le.mpr
    ((Nat.le_of_dvd hq' (Nat.gcd_dvd_right n q)).trans (mem_Icc.mp hq).2)))

theorem extend_mass {I : Finset ℕ} {N k : ℕ} {c : ℕ → ℂ}
    (hi : I ⊆ Icc 1 N) (hc : ∀ n ∈ I, ‖c n‖ ≤ tau n^k) :
    ∑ n ∈ range (N+1), ‖extend I c n‖^2 ≤ (N:ℝ)*logs (2*k) N := by
  have hs : I ⊆ range (N+1) :=
    fun n h => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp (hi h)).2)
  have he : ∑ n ∈ I, ‖extend I c n‖^2 = ∑ n ∈ range (N+1), ‖extend I c n‖^2 := by
    apply sum_subset hs
    intro n _ h
    rw [extend,ite_eq_right h,norm_zero]
    norm_num
  rw [← he]
  apply le_trans (b := ∑ n ∈ I, tau n^(2*k))
  · apply sum_le_sum
    intro n h
    rw [extend,ite_eq_left h,mul_comm 2 k,pow_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) (hc n h) _
  exact (sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => pow_nonneg (tau_nonneg _) _)).trans
    (tau_moment _ _)

-- Compare the two actual principal terms before any extra pairs are
-- restored.  The retained coprimality failures have a separate rough
-- divisor saving, including the diagonal and arbitrary coefficient signs.
theorem gated_principal (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {I J Y : Finset ℕ} {N Q R L : ℕ} {D Z E : ℝ}
      {c w : ℕ → ℂ} {ℓ : ℕ → ℕ → ℂ},
      I ⊆ Icc 1 N → J ⊆ Icc 1 Q → Y ⊆ Icc 1 R →
      0 < N → 0 < Q → 0 < L → (L:ℝ) < Z → 0 < D → (∀ q ∈ J, D ≤ (q:ℝ)) →
      (∀ n ∈ I, roughAt Z n) → (∀ b ∈ Y, roughAt Z b) →
      (∀ q ∈ J, ‖w q‖ ≤ 1) → (∀ n ∈ I, ‖c n‖ ≤ tau n^k) →
      (∀ q ∈ J, ∀ y ∈ Y, ‖ℓ q y‖ ≤ tau (q*y)^k) →
      0 ≤ E → Rotation.spread (N+1) L (extend I c) E →
      D*‖block true false I J Y c w ℓ-block false false I J Y c w ℓ‖ ≤
        2*D*cost (k+1) N Q R D Z + (logs (k+1) R)^2 *
        (logs (2*(k+1)+1) Q*((L:ℝ)^3*E^2) +
          C/Real.sqrt L * (((N:ℝ)+1+Rotation.capacity (2*(k+1)) L Q)*(N*logs (2*k) N))*logs (2*(k+1)) Q) := by
  obtain ⟨C,hC,h⟩ := Rotation.principal_compare k
  refine ⟨C,hC,?_⟩
  intro I J Y N Q R L D Z E c w ℓ hi hj hy hn hq hl hz hd hd' hr hr' hw hc hℓ hE hs
  have hz' : 1 ≤ Z := (show (1:ℝ) ≤ L by exact_mod_cast (show 1 ≤ L from hl)).trans hz.le
  have hI : I ⊆ range (N+1) :=
    fun n h' => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp (hi h')).2)
  have h₁ := recover true hi hj hy hn hz' hd hd' hr hr' hw hc hℓ
  have h₂ := recover false hi hj hy hn hz' hd hd' hr hr' hw hc hℓ
  have h₃ := h hq hl hE (rough_extend hz hr c) hs hd.le hj hd' hy hw hℓ
  rw [← full_difference hI] at h₃
  let A := fun i j => block i j I J Y c w ℓ
  let W := cost (k+1) N Q R D Z
  have he : D*‖A true false-A false false‖ ≤ 2*D*W+D*‖A true true-A false true‖ := by
    have he' : (A true false-A false false)-(A true true-A false true) =
        (A false true-A false false)-(A true true-A true false) := by ring
    have hs' := norm_sub_norm_le (A true false-A false false) (A true true-A false true)
    rw [he'] at hs'
    have hg := hs'.trans ((norm_sub_le _ _).trans (add_le_add h₂ h₁))
    change ‖A true false-A false false‖-‖A true true-A false true‖ ≤ W+W at hg
    linarith only [mul_le_mul_of_nonneg_left hg hd.le]
  apply he.trans
  apply add_le_add le_rfl
  apply h₃.trans
  rw [Nat.cast_add,Nat.cast_one]
  have := Rotation.capacity_nonneg (2*(k+1)) L Q
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (extend_mass hi hc) (by positivity))
        (by positivity)) (logs_nonneg _ _))) (sq_nonneg _)

end Recovery
end SmallRow
end FactorRow
end MaynardReduction

namespace MaynardReduction
namespace FactorRow
namespace SmallRow
namespace Physical
open Finset Real

abbrev Shell := ℤ → ℤ → ℤ → ℤ → ℤ → ℂ

noncomputable def test (i : Bool) (a d y n m : ℤ) : ℂ :=
  if IsCoprime n (d*y) then
    if i then if d*y ∣ m*n-a then 1 else 0
    else unitFlag (d*y).natAbs m.natAbs/((d*y).natAbs.totient:ℂ)
  else 0

noncomputable def entry (i j : Bool) (a : ℤ) (M : ℝ) : Shell :=
  fun d y b n u => ∑ m ∈ smoothBox M,
    (bump (m/M):ℂ)*(test i a d y n m*star (test j a d b u m))

theorem entry_hit (a d y b n u : ℤ) (M : ℝ) :
    entry true true a M d y b n u =
      if IsCoprime n (d*y) ∧ IsCoprime u (d*b) then pairedAP M a d y b n u else 0 := by
  by_cases hn : IsCoprime n (d*y)
  · by_cases hu : IsCoprime u (d*b)
    · simp only [entry,test,hn,hu,ite_true,and_self,pairedAP,sum_filter]
      apply sum_congr rfl
      intro m _
      split_ifs <;> simp_all
    simp [entry,test,hu]
  simp [entry,test,hn]

theorem entry_unit (a d y b n u : ℤ) (M : ℝ) :
    entry false false a M d y b n u =
      if IsCoprime n (d*y) ∧ IsCoprime u (d*b) then
        allUnits M ((d*y).natAbs*b.natAbs)/((d*y).natAbs.totient:ℂ)/
          ((d*b).natAbs.totient:ℂ) else 0 := by
  by_cases hn : IsCoprime n (d*y)
  · by_cases hu : IsCoprime u (d*b)
    · simp only [entry,test,hn,hu,ite_true,and_self,Bool.false_eq_true,ite_false,
        allUnits,sum_div,star_div₀,star_natCast]
      apply sum_congr rfl
      intro m _
      have he : unitFlag (d*y).natAbs m.natAbs * star (unitFlag (d*b).natAbs m.natAbs) =
          unitFlag ((d*y).natAbs*b.natAbs) m.natAbs := by
        simp only [unitFlag,Int.natAbs_mul,Nat.coprime_mul_iff_right]
        split_ifs <;> simp_all
      rw [← he]
      ring
    simp [entry,test,hu]
  simp [entry,test,hn]

theorem entry_mixed {a d y : ℤ} (hy : 0 < d*y) (ha : IsCoprime a (d*y))
    (b n u : ℤ) (M : ℝ) :
    entry true false a M d y b n u =
      if IsCoprime n (d*y) ∧ IsCoprime u (d*b) then
        mixedAP M (d*y).natAbs b.natAbs a n/((d*b).natAbs.totient:ℂ) else 0 := by
  by_cases hn : IsCoprime n (d*y)
  · by_cases hu : IsCoprime u (d*b)
    · simp only [entry,test,hn,hu,ite_true,and_self,Bool.false_eq_true,ite_false,
        mixedAP,sum_filter,sum_div,star_div₀,star_natCast,Int.natAbs_of_nonneg hy.le]
      apply sum_congr rfl
      intro m _
      by_cases h : d*y ∣ m*n-a
      · have h₁ := (IsCoprime.mul_right_iff.mp (coprime_ap ha h)).1
        have h₂ := Int.isCoprime_iff_nat_coprime.mp h₁
        simp only [ite_eq_left h,unitFlag,Int.natAbs_mul,Nat.coprime_mul_iff_right,
          and_iff_right h₂,one_mul]
        by_cases hb' : m.natAbs.Coprime b.natAbs
        · have hmb : d*y ∣ m*n-a ∧ m.natAbs.Coprime b.natAbs := ⟨h,hb'⟩
          simp [ite_eq_left hb',ite_eq_left hmb,div_eq_mul_inv]
        · have hmb : ¬ (d*y ∣ m*n-a ∧ m.natAbs.Coprime b.natAbs) := fun hj => hb' hj.2
          simp [ite_eq_right hb',ite_eq_right hmb]
      simp [h]
    simp [entry,test,hu]
  simp [entry,test,hn]

noncomputable def offset (i : Bool) (a : ℤ) (M : ℝ) : Shell := by
  classical
  exact fun d y b n u =>
    if IsCoprime a (d*y) ∧ IsCoprime a (d*b) ∧ IsCoprime n (d*y) ∧ IsCoprime u (d*b)
    then blockResidual i M (d*y).natAbs b.natAbs a n/((d*b).natAbs.totient:ℂ) else 0

noncomputable def main (i : Bool) : Shell := by
  classical
  exact fun d y b n u =>
    if IsCoprime n (d*y) ∧ IsCoprime u (d*b) ∧
      (i = true → n ≠ u ∧ dispersionGate d y b n u) then
      Recovery.rawDensity i d.natAbs y.natAbs b.natAbs else 0

theorem entry_mixed_difference {a d y b : ℤ} (hy : 0 < d*y) (ha : IsCoprime a (d*y))
    (ha' : IsCoprime a (d*b)) (n u : ℤ) (M : ℝ) :
    entry true false a M d y b n u-entry false false a M d y b n u =
      offset true a M d y b n u := by
  classical
  rw [entry_mixed hy ha,entry_unit]
  by_cases h : IsCoprime n (d*y) ∧ IsCoprime u (d*b)
  · simp only [h,offset,ha,ha',and_self,ite_true,blockResidual,sub_div]
  simp [h,offset,ha,ha']

theorem entry_unit_difference {a d y b : ℤ} (ha : IsCoprime a (d*y))
    (ha' : IsCoprime a (d*b)) (n u : ℤ) (M : ℝ) :
    entry false false a M d y b n u-(M:ℂ)*packetHat 0*main false d y b n u =
      offset false a M d y b n u := by
  classical
  rw [entry_unit]
  simp only [offset,ha,ha',true_and,main,Bool.false_eq_true,false_implies,and_true]
  split_ifs
  · simp only [blockResidual,Bool.false_eq_true,ite_false,principalMass,Recovery.rawDensity,
      Int.natAbs_mul]
    push_cast
    ring
  ring

noncomputable def exceptional (a : ℤ) (M : ℝ) : Shell := by
  classical
  exact fun d y b n u =>
    if n = u ∨ ¬ dispersionGate d y b n u then entry true true a M d y b n u else 0

noncomputable def centered (a : ℤ) (M : ℝ) : Shell := by
  classical
  exact fun d y b n u =>
    if n ≠ u ∧ dispersionGate d y b n u then
      pairedAP M a d y b n u-(M:ℂ)/(((d:ℝ):ℂ)*((y:ℝ):ℂ)*((b:ℝ):ℂ))*packetHat 0 else 0

theorem entry_hit_difference {d y b : ℤ} (hd : 0 < d) (hy : 0 < y) (hb : 0 < b)
    (a n u : ℤ) (M : ℝ) :
    entry true true a M d y b n u-(M:ℂ)*packetHat 0*main true d y b n u =
      exceptional a M d y b n u+centered a M d y b n u := by
  classical
  unfold main exceptional centered
  by_cases h : n ≠ u ∧ dispersionGate d y b n u
  · have hc : IsCoprime n (d*y) ∧ IsCoprime u (d*b) := ⟨h.2.2.2.1,h.2.2.2.2.1⟩
    have hm : IsCoprime n (d*y) ∧ IsCoprime u (d*b) ∧
        (true = true → n ≠ u ∧ dispersionGate d y b n u) := ⟨hc.1,hc.2,fun _ => h⟩
    have he : ¬ (n = u ∨ ¬ dispersionGate d y b n u) := by tauto
    rw [entry_hit,ite_eq_left hc,ite_eq_left hm,ite_eq_right he,ite_eq_left h,zero_add]
    simp only [Recovery.rawDensity,ite_true]
    have h₃ (z : ℤ) (hz : 0 < z) : (z.natAbs:ℂ) = ((z:ℝ):ℂ) := by
      rw [← Int.cast_natCast,Int.natAbs_of_nonneg hz.le]
      simp
    rw [Nat.cast_mul,Nat.cast_mul,h₃ d hd,h₃ y hy,h₃ b hb]
    ring
  have h' : n = u ∨ ¬ dispersionGate d y b n u := by tauto
  have h'' : ¬ (IsCoprime n (d*y) ∧ IsCoprime u (d*b) ∧
      (true = true → n ≠ u ∧ dispersionGate d y b n u)) := fun he => h (he.2.2 rfl)
  rw [ite_eq_right h'',ite_eq_left h',ite_eq_right h,mul_zero,sub_zero,add_zero]

noncomputable def combine (J Y X : Finset ℤ) (w α : ℤ → ℂ) (ℓ : ℤ → ℤ → ℂ)
    (F : Shell) := ∑ d ∈ J, w d * ∑ b ∈ Y, ∑ y ∈ Y, ℓ d y*star (ℓ d b)*
      ∑ t ∈ X ×ˢ X, α t.1*star (α t.2)*F d y b t.1 t.2

theorem combine_congr {J Y X : Finset ℤ} {w α : ℤ → ℂ} {ℓ : ℤ → ℤ → ℂ} {F G : Shell}
    (h : ∀ d ∈ J, ∀ y ∈ Y, ∀ b ∈ Y, ℓ d y ≠ 0 → ℓ d b ≠ 0 →
      ∀ n u, F d y b n u = G d y b n u) :
    combine J Y X w α ℓ F = combine J Y X w α ℓ G := by
  unfold combine
  apply sum_congr rfl
  intro d hd
  congr 1
  apply sum_congr rfl
  intro b hb
  apply sum_congr rfl
  intro y hy
  by_cases hz : ℓ d y = 0
  · simp [hz]
  by_cases hz' : ℓ d b = 0
  · simp [hz']
  simp only [h d hd y hy b hb hz hz']

theorem combine_sub (J Y X : Finset ℤ) (w α : ℤ → ℂ) (ℓ : ℤ → ℤ → ℂ) (F G : Shell) :
    combine J Y X w α ℓ (fun d y b n u => F d y b n u-G d y b n u) =
      combine J Y X w α ℓ F-combine J Y X w α ℓ G := by
  simp only [combine,mul_sub,sum_sub_distrib]

theorem combine_add (J Y X : Finset ℤ) (w α : ℤ → ℂ) (ℓ : ℤ → ℤ → ℂ) (F G : Shell) :
    combine J Y X w α ℓ (fun d y b n u => F d y b n u+G d y b n u) =
      combine J Y X w α ℓ F+combine J Y X w α ℓ G := by
  simp only [combine,mul_add,sum_add_distrib]

theorem combine_scale (J Y X : Finset ℤ) (w α : ℤ → ℂ) (ℓ : ℤ → ℤ → ℂ) (F : Shell) (z : ℂ) :
    combine J Y X w α ℓ (fun d y b n u => z*F d y b n u) =
      z*combine J Y X w α ℓ F := by
  simp only [combine,mul_sum]
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro t _
  ring

noncomputable def response (i : Bool) (a d m : ℤ) (Y X : Finset ℤ)
    (α : ℤ → ℂ) (ℓ : ℤ → ℤ → ℂ) :=
  ∑ y ∈ Y, ∑ n ∈ X, (ℓ d y*α n)*test i a d y n m

theorem response_pair (i j : Bool) (a d m : ℤ) (Y X : Finset ℤ)
    (α : ℤ → ℂ) (ℓ : ℤ → ℤ → ℂ) :
    response i a d m Y X α ℓ*star (response j a d m Y X α ℓ) =
      ∑ b ∈ Y, ∑ y ∈ Y, ℓ d y*star (ℓ d b)*
        ∑ t ∈ X ×ˢ X, α t.1*star (α t.2)*
          (test i a d y t.1 m*star (test j a d b t.2 m)) := by
  unfold response
  rw [star_sum,sum_mul_sum,sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro y _
  rw [star_sum,sum_mul_sum,sum_product]
  simp only [mul_sum,star_mul]
  apply sum_congr rfl
  intro n _
  apply sum_congr rfl
  intro u _
  ring

theorem lifted_entry (i j : Bool) (a : ℤ) (M : ℝ) (J Y X : Finset ℤ)
    (w α : ℤ → ℂ) (ℓ : ℤ → ℤ → ℂ) :
    combine J Y X w α ℓ (entry i j a M) =
      ∑ d ∈ J, w d * ∑ m ∈ smoothBox M, (bump (m/M):ℂ)*
        (response i a d m Y X α ℓ*star (response j a d m Y X α ℓ)) := by
  unfold combine
  apply sum_congr rfl
  intro d _
  congr 1
  simp only [entry,response_pair,mul_sum]
  simp_rw [sum_comm (s := smoothBox M) (t := Y),sum_comm (s := smoothBox M) (t := X ×ˢ X)]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro t _
  apply sum_congr rfl
  intro m _
  ring

noncomputable def factors (I V : Finset ℤ) (c : ℤ → ℤ × ℤ → ℂ) (d : ℤ) :=
  convolution I V (c d)

theorem offset_eq (i : Bool) (a : ℤ) (M : ℝ) (J I V X : Finset ℤ)
    (w α : ℤ → ℂ) (c : ℤ → ℤ × ℤ → ℂ) :
    combine J (productSet I V) X w α (factors I V c) (offset i a M) =
      mixedBlock i a M J I V (X ×ˢ X) w c α := by
  classical
  simp only [combine,mixedBlock,mixedColumn,offset,factors]
  apply sum_congr rfl
  intro d _
  congr 1
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro y _
  congr 1
  apply sum_congr rfl
  intro t _
  split_ifs <;> ring

def goodPairs (X : Finset ℤ) :=
  (X ×ˢ X).filter fun t => t.1 ≠ t.2 ∧ IsCoprime t.1 t.2

theorem centered_eq (a : ℤ) (M : ℝ) (J I V X : Finset ℤ)
    (w α : ℤ → ℂ) (c : ℤ → ℤ × ℤ → ℂ) :
    combine J (productSet I V) X w α (factors I V c) (centered a M) =
      centeredBlock a M J I V (goodPairs X) w c α := by
  classical
  simp only [combine,centeredBlock,centeredSlice,centeredColumn,centered,factors,goodPairs,sum_filter]
  apply sum_congr rfl
  intro d _
  congr 1
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro y _
  congr 1
  apply sum_congr rfl
  intro t _
  by_cases h : dispersionGate d y b t.1 t.2
  · by_cases ht : t.1 = t.2
    · simp [ht]
    simp [h,ht,h.2.2.2.2.1]
  simp [h]

noncomputable def failedEntry (a d y b n u m : ℤ) (M : ℝ) : ℂ := by
  classical
  exact if n = u ∨ ¬ dispersionGate d y b n u then
    (bump (m/M):ℂ)*(test true a d y n m*star (test true a d b u m)) else 0

theorem exceptional_sum (a d y b n u : ℤ) (M : ℝ) :
    exceptional a M d y b n u = ∑ m ∈ smoothBox M, failedEntry a d y b n u m M := by
  classical
  by_cases h : n = u ∨ ¬ dispersionGate d y b n u <;> simp [exceptional,entry,failedEntry,h]

theorem flag_sum {α : Type*} (S : Finset α) (P : Prop) [Decidable P] (F : α → ℂ) :
    (if P then ∑ x ∈ S, F x else 0) = ∑ x ∈ S, if P then F x else 0 := by
  by_cases h : P <;> simp [h]

theorem test_eq {a d y : ℤ} (ha : IsCoprime a (d*y)) (n m : ℤ) :
    test true a d y n m =
      if IsCoprime a (d*y) ∧ IsCoprime n (d*y) ∧ d*y ∣ m*n-a then 1 else 0 := by
  by_cases h : IsCoprime n (d*y) <;> simp [test,h,ha]

theorem row_matrix {a d : ℤ} {Y : Finset ℤ} {ℓ : ℤ → ℤ → ℂ}
    (ha : ∀ y ∈ Y, ℓ d y ≠ 0 → IsCoprime a (d*y))
    (w α : ℤ → ℂ) (n u m : ℤ) (M : ℝ) :
    badRow Y a (fun z t => w t.2.2*(bump (z/M):ℂ)) α ℓ m (n,u,d) =
      ∑ b ∈ Y, ∑ y ∈ Y, w d*(ℓ d y*star (ℓ d b)*
        (α n*star (α u)*failedEntry a d y b n u m M)) := by
  classical
  simp only [badRow,rowSupport,sum_filter,flag_sum,mul_sum]
  apply sum_congr rfl
  intro b hb
  apply sum_congr rfl
  intro y hy
  by_cases h₁ : ℓ d y = 0
  · simp [h₁]
  by_cases h₂ : ℓ d b = 0
  · simp [h₂]
  unfold failedEntry
  rw [test_eq (ha y hy h₁),test_eq (ha b hb h₂)]
  split_ifs <;> simp [star_mul]
  ring

noncomputable def failed (a : ℤ) (M : ℝ) (J Y X : Finset ℤ)
    (w α : ℤ → ℂ) (ℓ : ℤ → ℤ → ℂ) :=
  ∑ m ∈ smoothBox M, ∑ t ∈ X ×ˢ X ×ˢ J,
    badRow Y a (fun z v => w v.2.2*(bump (z/M):ℂ)) α ℓ m t

theorem exceptional_eq {a : ℤ} {J Y : Finset ℤ} {ℓ : ℤ → ℤ → ℂ}
    (ha : ∀ d ∈ J, ∀ y ∈ Y, ℓ d y ≠ 0 → IsCoprime a (d*y))
    (M : ℝ) (X : Finset ℤ) (w α : ℤ → ℂ) :
    combine J Y X w α ℓ (exceptional a M) = failed a M J Y X w α ℓ := by
  simp only [combine,exceptional_sum,failed,sum_product,mul_sum]
  simp_rw [sum_comm (s := X) (t := smoothBox M),sum_comm (s := Y) (t := smoothBox M),
    sum_comm (s := J) (t := smoothBox M),sum_comm (s := Y) (t := X),sum_comm (s := J) (t := X)]
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro n _
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro d hd
  exact (row_matrix (ha d hd) w α n u m M).symm

noncomputable def energy (a : ℤ) (M : ℝ) (J Y X : Finset ℤ)
    (w : ℤ → ℝ) (α : ℤ → ℂ) (ℓ : ℤ → ℤ → ℂ) :=
  ∑ d ∈ J, w d*∑ m ∈ smoothBox M, bump (m/M)*
    ‖response true a d m Y X α ℓ-response false a d m Y X α ℓ‖^2

theorem energy_eq (a : ℤ) (M : ℝ) (J Y X : Finset ℤ)
    (w : ℤ → ℝ) (α : ℤ → ℂ) (ℓ : ℤ → ℤ → ℂ) :
    let S := fun i j => combine J Y X (fun d => (w d:ℂ)) α ℓ (entry i j a M)
    (energy a M J Y X w α ℓ:ℂ) =
      (S true true-S false false)-(S true false-S false false)-star (S true false-S false false) := by
  have h (x : ℝ) : star (x:ℂ) = x := by simp
  dsimp only
  simp only [energy,lifted_entry,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,
    ← Complex.mul_conj',← Complex.star_def,star_sub,star_sum,star_mul,h,star_star,
    mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro m _
  ring

theorem energy_nonneg {J : Finset ℤ} {w : ℤ → ℝ} (hw : ∀ d ∈ J, 0 ≤ w d)
    (a : ℤ) (M : ℝ) (Y X : Finset ℤ) (α : ℤ → ℂ) (ℓ : ℤ → ℤ → ℂ) :
    0 ≤ energy a M J Y X w α ℓ :=
  sum_nonneg fun d hd => mul_nonneg (hw d hd)
    (sum_nonneg fun _ _ => mul_nonneg (bump_bounds _).1 (sq_nonneg _))

def origin (i : Bool) (q n u : ℕ) :=
  n.Coprime q ∧ u.Coprime q ∧ Nat.ModEq (Recovery.step i q) n u

theorem pairs_eq (X : Finset ℕ) (i : Bool) (q : ℕ) :
    Recovery.pairs (Recovery.unitBox X q) (Recovery.step i q) =
      (X ×ˢ X).filter (fun t => t.1.Coprime q ∧ t.2.Coprime q ∧
        Nat.ModEq (Recovery.step i q) t.1 t.2) := by
  ext t
  simp only [Recovery.pairs,Recovery.unitBox,mem_filter,mem_product]
  tauto

noncomputable def price (i : Bool) (q n u y b : ℕ) : ℂ := by
  classical
  exact if origin i q n u ∧ Recovery.allowed i q n u y b then Recovery.rawDensity i q y b else 0

theorem natural_row (i : Bool) (X Y : Finset ℕ) (q : ℕ) (c : ℕ → ℂ) (ℓ : ℕ → ℕ → ℂ) :
    Recovery.row i false X Y c ℓ q =
      ∑ y ∈ Y, ∑ b ∈ Y, ℓ q y*star (ℓ q b)*
        ∑ n ∈ X, ∑ u ∈ X, c n*star (c u)*price i q n u y b := by
  classical
  simp only [Recovery.row,pairs_eq,sum_filter,flag_sum,sum_product,mul_sum]
  simp_rw [sum_comm (s := X) (t := Y)]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro n _
  apply sum_congr rfl
  intro u _
  simp only [Recovery.columnTerm,Bool.false_eq_true,ite_false]
  have hp (h : origin i q n u ∧ Recovery.allowed i q n u y b) :
      price i q n u y b = Recovery.rawDensity i q y b := by
    unfold price
    exact ite_eq_left h
  have hz (h : ¬ (origin i q n u ∧ Recovery.allowed i q n u y b)) :
      price i q n u y b = 0 := by
    unfold price
    exact ite_eq_right h
  by_cases h₁ : n.Coprime q ∧ u.Coprime q ∧ Nat.ModEq (Recovery.step i q) n u
  · have h₁' : origin i q n u := h₁
    by_cases h₂ : Recovery.allowed i q n u y b
    · rw [ite_eq_left h₁,ite_eq_left h₂,hp ⟨h₁',h₂⟩]
      ring
    rw [ite_eq_left h₁,ite_eq_right h₂,hz (fun hh => h₂ hh.2)]
    ring
  rw [ite_eq_right h₁,hz (fun hh => h₁ hh.1)]
  ring

theorem main_price {d n u : ℤ} (hd : 0 < d) (hn : 0 < n) (hu : 0 < u)
    (i : Bool) (y b : ℤ) :
    main i d y b n u = price i d.natAbs n.natAbs u.natAbs y.natAbs b.natAbs := by
  classical
  have h₀ : n.natAbs ≠ u.natAbs ↔ n ≠ u := by omega
  have h₁ : Nat.ModEq d.natAbs n.natAbs u.natAbs ↔ d ∣ n-u := by
    rw [Nat.modEq_iff_dvd,Int.natAbs_of_nonneg hd.le,Int.natAbs_of_nonneg hn.le,
      Int.natAbs_of_nonneg hu.le]
    rw [← neg_sub,dvd_neg]
  have h₂ : Nat.ModEq 1 n.natAbs u.natAbs := Nat.modEq_one
  have he : (IsCoprime n (d*y) ∧ IsCoprime u (d*b) ∧
        (i = true → n ≠ u ∧ dispersionGate d y b n u)) ↔
      origin i d.natAbs n.natAbs u.natAbs ∧
        Recovery.allowed i d.natAbs n.natAbs u.natAbs y.natAbs b.natAbs := by
    cases i <;> simp only [origin,Recovery.allowed,Recovery.step,Recovery.pairGate,dispersionGate,
      Int.isCoprime_iff_nat_coprime,Int.natAbs_mul,Nat.coprime_mul_iff_right,
      (show b.natAbs.Coprime y.natAbs ↔ y.natAbs.Coprime b.natAbs from Nat.coprime_comm),
      h₀,h₁,h₂,Bool.false_eq_true,ite_false,ite_true] <;> tauto
  unfold main price
  simp only [he]

def natural (T : Finset ℤ) := T.image Int.natAbs

theorem sum_natural {T : Finset ℤ} (h : ∀ t ∈ T, 0 < t) (F : ℕ → ℂ) :
    ∑ n ∈ natural T, F n = ∑ t ∈ T, F t.natAbs := by
  apply sum_image
  intro t ht u hu he
  have ht' := h t ht
  have hu' := h u hu
  omega

theorem combine_main {J Y X : Finset ℤ}
    (hj : ∀ d ∈ J, 0 < d) (hy : ∀ y ∈ Y, 0 < y) (hx : ∀ n ∈ X, 0 < n)
    (i : Bool) (w α : ℤ → ℂ) (ℓ : ℤ → ℤ → ℂ) :
    combine J Y X w α ℓ (main i) =
      Recovery.block i false (natural X) (natural J) (natural Y) (fun n => α n)
        (fun d => w d) (fun d y => ℓ d y) := by
  rw [combine,Recovery.block,sum_natural hj]
  apply sum_congr rfl
  intro d hd
  rw [Int.natAbs_of_nonneg (hj d hd).le,natural_row,sum_comm (s := Y)]
  congr 1
  simp_rw [sum_natural hy,sum_natural hx]
  apply sum_congr rfl
  intro y h
  apply sum_congr rfl
  intro b h'
  rw [Int.natAbs_of_nonneg (hj d hd).le,Int.natAbs_of_nonneg (hy y h).le,
    Int.natAbs_of_nonneg (hy b h').le,sum_product]
  congr 1
  apply sum_congr rfl
  intro n hn
  apply sum_congr rfl
  intro u hu
  rw [Int.natAbs_of_nonneg (hx n hn).le,Int.natAbs_of_nonneg (hx u hu).le,
    main_price (hj d hd) (hx n hn) (hx u hu)]

noncomputable def principal (i : Bool) (J Y X : Finset ℤ) (w α : ℤ → ℂ) (ℓ : ℤ → ℤ → ℂ) :=
  Recovery.block i false (natural X) (natural J) (natural Y)
    (fun n => α n) (fun d => w d) (fun d y => ℓ d y)

theorem energy_split {a : ℤ} {J Y X : Finset ℤ} {ℓ : ℤ → ℤ → ℂ}
    (hj : ∀ d ∈ J, 0 < d) (hy : ∀ y ∈ Y, 0 < y) (hx : ∀ n ∈ X, 0 < n)
    (ha : ∀ d ∈ J, ∀ y ∈ Y, ℓ d y ≠ 0 → IsCoprime a (d*y))
    (M : ℝ) (w : ℤ → ℝ) (α : ℤ → ℂ) :
    let W := fun d => (w d:ℂ)
    let C := combine J Y X W α ℓ
    (energy a M J Y X w α ℓ:ℂ) =
      failed a M J Y X W α ℓ + C (centered a M) +
        (M:ℂ)*packetHat 0*(principal true J Y X W α ℓ-principal false J Y X W α ℓ) -
        C (offset false a M)-C (offset true a M)-star (C (offset true a M)) := by
  let W := fun d => (w d:ℂ)
  let C := combine J Y X W α ℓ
  have h₁ : C (entry false false a M)-(M:ℂ)*packetHat 0*C (main false) =
      C (offset false a M) := by
    unfold C
    rw [← combine_scale,← combine_sub]
    apply combine_congr
    intro d hd y hy' b hb h' h'' n u
    exact entry_unit_difference (ha d hd y hy' h') (ha d hd b hb h'') n u M
  have h₂ : C (entry true false a M)-C (entry false false a M) = C (offset true a M) := by
    unfold C
    rw [← combine_sub]
    apply combine_congr
    intro d hd y hy' b hb h' h'' n u
    exact entry_mixed_difference (mul_pos (hj d hd) (hy y hy')) (ha d hd y hy' h')
      (ha d hd b hb h'') n u M
  have h₃ : C (entry true true a M)-(M:ℂ)*packetHat 0*C (main true) =
      C (exceptional a M)+C (centered a M) := by
    unfold C
    rw [← combine_scale,← combine_sub,← combine_add]
    apply combine_congr
    intro d hd y hy' b hb _ _ n u
    exact entry_hit_difference (hj d hd) (hy y hy') (hy b hb) a n u M
  have h₄ := energy_eq a M J Y X w α ℓ
  change (energy a M J Y X w α ℓ:ℂ) =
    (C (entry true true a M)-C (entry false false a M))-
      (C (entry true false a M)-C (entry false false a M))-
      star (C (entry true false a M)-C (entry false false a M)) at h₄
  dsimp only
  rw [h₄,h₂]
  unfold principal
  rw [← combine_main hj hy hx true (fun d => (w d:ℂ)) α ℓ,
    ← combine_main hj hy hx false (fun d => (w d:ℂ)) α ℓ,
    ← exceptional_eq ha M X (fun d => (w d:ℂ)) α]
  change _ = C (exceptional a M)+C (centered a M)+(M:ℂ)*packetHat 0*
    (C (main true)-C (main false))-C (offset false a M)-C (offset true a M)-star (C (offset true a M))
  linear_combination h₃-h₁

theorem energy_bound {a : ℤ} {J I V X : Finset ℤ} {c : ℤ → ℤ × ℤ → ℂ} {M : ℝ}
    (hm : 0 < M) (hj : ∀ d ∈ J, 0 < d) (hy : ∀ y ∈ productSet I V, 0 < y)
    (hx : ∀ n ∈ X, 0 < n)
    (ha : ∀ d ∈ J, ∀ y ∈ productSet I V, factors I V c d y ≠ 0 → IsCoprime a (d*y))
    (w : ℤ → ℝ) (α : ℤ → ℂ) :
    let W := fun d => (w d:ℂ)
    let Y := productSet I V
    let ℓ := factors I V c
    let A := X ×ˢ X
    energy a M J Y X w α ℓ ≤
      ‖failed a M J Y X W α ℓ‖ + ‖centeredBlock a M J I V (goodPairs X) W c α‖ +
        3*M*‖principal true J Y X W α ℓ-principal false J Y X W α ℓ‖ +
        ‖mixedBlock false a M J I V A W c α‖ + 2*‖mixedBlock true a M J I V A W c α‖ := by
  have he := energy_split hj hy hx ha M w α
  dsimp only at he ⊢
  rw [centered_eq,offset_eq,offset_eq] at he
  let W := fun d => (w d:ℂ)
  let Y := productSet I V
  let ℓ := factors I V c
  let E := energy a M J Y X w α ℓ
  let A := failed a M J Y X W α ℓ
  let B := centeredBlock a M J I V (goodPairs X) W c α
  let T := principal true J Y X W α ℓ-principal false J Y X W α ℓ
  let U := mixedBlock false a M J I V (X ×ˢ X) W c α
  let V' := mixedBlock true a M J I V (X ×ˢ X) W c α
  have ht : ‖(M:ℂ)*packetHat 0*T‖ ≤ 3*M*‖T‖ := by
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hm,mul_comm 3 M]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (packetHat_norm 0) hm.le) (norm_nonneg _)
  change E ≤ ‖A‖+‖B‖+3*M*‖T‖+‖U‖+2*‖V'‖
  have h₀ : E ≤ ‖(E:ℂ)‖ := by rw [Complex.norm_real,Real.norm_eq_abs]; exact le_abs_self _
  change (E:ℂ) = A+B+(M:ℂ)*packetHat 0*T-U-V'-star V' at he
  apply h₀.trans
  rw [he,two_mul,← add_assoc]
  apply (norm_sub_le _ _).trans
  rw [norm_star]
  apply add_le_add _ le_rfl
  apply (norm_sub_le _ _).trans
  apply add_le_add _ le_rfl
  apply (norm_sub_le _ _).trans
  apply add_le_add _ le_rfl
  exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) ht)

noncomputable def bilinear (a : ℤ) (J T Y X : Finset ℤ) (γ β α : ℤ → ℂ)
    (ℓ : ℤ → ℤ → ℂ) :=
  ∑ d ∈ J, ∑ m ∈ T, γ d*β m*
    (response true a d m Y X α ℓ-response false a d m Y X α ℓ)

theorem bilinear_cauchy {T : Finset ℤ} {M : ℝ} (hm : 0 < M)
    (ht : ∀ m ∈ T, central M m) (a : ℤ) (J Y X : Finset ℤ) (γ β α : ℤ → ℂ)
    (ℓ : ℤ → ℤ → ℂ) :
    ‖bilinear a J T Y X γ β α ℓ‖^2 ≤
      ((∑ d ∈ J, ‖γ d‖^2)*(∑ m ∈ T, ‖β m‖^2))*energy a M J Y X (fun _ => 1) α ℓ := by
  let F := fun z : ℤ × ℤ => γ z.1*β z.2
  let G := fun z : ℤ × ℤ =>
    response true a z.1 z.2 Y X α ℓ-response false a z.1 z.2 Y X α ℓ
  have hs : T ⊆ smoothBox M := fun m h => central_mem hm (ht m h)
  have he : ∑ z ∈ J ×ˢ T, ‖G z‖^2 ≤ energy a M J Y X (fun _ => 1) α ℓ := by
    rw [sum_product,energy]
    apply sum_le_sum
    intro d _
    rw [one_mul]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs
      (f := fun m : ℤ => bump (m/M)*‖G (d,m)‖^2)
      (fun m _ _ => mul_nonneg (bump_bounds _).1 (sq_nonneg _)))
    apply sum_le_sum
    intro m h
    rw [central_one hm (ht m h),one_mul]
  have hf : (∑ z ∈ J ×ˢ T, ‖F z‖^2) =
      (∑ d ∈ J, ‖γ d‖^2)*(∑ m ∈ T, ‖β m‖^2) := by
    simp only [sum_product,sum_mul_sum,F,norm_mul,mul_pow]
  have h := pow_le_pow_left₀ (norm_nonneg _)
    (norm_sum_le (J ×ˢ T) (fun z => F z*G z)) 2
  simp only [norm_mul] at h
  have h' := h.trans (sum_mul_sq_le_sq_mul_sq _ (fun z => ‖F z‖) (fun z => ‖G z‖))
  rw [hf] at h'
  unfold bilinear
  rw [← sum_product']
  exact h'.trans (mul_le_mul_of_nonneg_left he
    (mul_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)))

theorem natural_subset {S : Finset ℤ} {N : ℕ} (hs : ∀ n ∈ S, 0 < n)
    (hn : ∀ n ∈ S, n.natAbs ≤ N) : natural S ⊆ Icc 1 N := by
  intro n h
  obtain ⟨u,hu,rfl⟩ := mem_image.mp h
  exact mem_Icc.mpr ⟨Int.natAbs_pos.mpr (hs _ hu).ne',hn _ hu⟩

theorem natural_forall {S : Finset ℤ} (hs : ∀ n ∈ S, 0 < n) {n : ℕ} (h : n ∈ natural S) :
    (n:ℤ) ∈ S := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp h
  rwa [Int.natAbs_of_nonneg (hs _ hu).le]

noncomputable def principalBudget (k N Q R L : ℕ) (C D Z E : ℝ) :=
  2*D*Recovery.cost (k+1) N Q R D Z + (Recovery.logs (k+1) R)^2 *
    (Recovery.logs (2*(k+1)+1) Q*((L:ℝ)^3*E^2) +
      C/Real.sqrt L * (((N:ℝ)+1+Rotation.capacity (2*(k+1)) L Q)*(N*Recovery.logs (2*k) N))*
        Recovery.logs (2*(k+1)) Q)

noncomputable def failedBudget (k H : ℕ) (N D Z : ℝ) :=
  6*H*(1+Real.log H)^(2^(2*(4*(k+1)+2)+1))*Real.sqrt ((N/(D*Z)+1)*(N/D+1))

theorem principal_bound (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X J Y : Finset ℤ} {N Q R L : ℕ} {D Z E : ℝ}
      {α : ℤ → ℂ} {ℓ : ℤ → ℤ → ℂ},
      (∀ n ∈ X, 0 < n) → (∀ d ∈ J, 0 < d) → (∀ y ∈ Y, 0 < y) →
      (∀ n ∈ X, n.natAbs ≤ N) → (∀ d ∈ J, d.natAbs ≤ Q) → (∀ y ∈ Y, y.natAbs ≤ R) →
      0 < N → 0 < Q → 0 < L → (L:ℝ) < Z → 0 < D → (∀ d ∈ J, D ≤ (d:ℝ)) →
      (∀ n ∈ X, roughAt Z n) → (∀ y ∈ Y, roughAt Z y) →
      (∀ n ∈ X, ‖α n‖ ≤ (n.natAbs.divisors.card:ℝ)^k) →
      (∀ d ∈ J, ∀ y ∈ Y, ‖ℓ d y‖ ≤ ((d*y).natAbs.divisors.card:ℝ)^k) →
      0 ≤ E → Rotation.spread (N+1) L (Recovery.extend (natural X) (fun n => α n)) E →
      D*‖principal true J Y X (fun _ => 1) α ℓ-principal false J Y X (fun _ => 1) α ℓ‖ ≤
        principalBudget k N Q R L C D Z E := by
  obtain ⟨C,hC,h⟩ := Recovery.gated_principal k
  refine ⟨C,hC,?_⟩
  intro X J Y N Q R L D Z E α ℓ hx hj hy hx' hj' hy' hn hq hl hz hd hd' hr hr' hα hℓ he hs
  apply h (N := N) (Q := Q) (R := R) (L := L) (D := D) (Z := Z) (E := E)
    (w := fun _ => 1) (c := fun n => α n) (ℓ := fun d y => ℓ d y)
    (natural_subset hx hx') (natural_subset hj hj') (natural_subset hy hy')
    hn hq hl hz hd _ (fun _ h' => hr _ (natural_forall hx h'))
      (fun _ h' => hr' _ (natural_forall hy h')) (fun _ _ => le_of_eq norm_one) _ _ he hs
  · intro d h'
    simpa only [Int.cast_natCast] using hd' _ (natural_forall hj h')
  · intro n h'
    simpa only [Int.natAbs_natCast,Recovery.tau] using hα _ (natural_forall hx h')
  intro d h' y h''
  simpa only [Int.natAbs_mul,Int.natAbs_natCast,Recovery.tau] using
    hℓ _ (natural_forall hj h') _ (natural_forall hy h'')

theorem failed_bound {a : ℤ} {X J Y : Finset ℤ} {H L k : ℕ} {D N M Z : ℝ}
    {α : ℤ → ℂ} {ℓ : ℤ → ℤ → ℂ}
    (h : ShiftBox a (smoothBox M) X H) (hd : 0 < D) (hl : 0 < L) (hz : (L:ℝ) < Z)
    (hn : 0 < N) (hd' : ∀ d ∈ J, D ≤ (d:ℝ)) (hx : ∀ n ∈ X, central N n)
    (hr : ∀ n ∈ X, roughAt Z n) (hy : ∀ y ∈ Y, 0 < y) (hr' : ∀ y ∈ Y, roughAt Z y)
    (hα : ∀ n ∈ X, ‖α n‖ ≤ (n.natAbs.divisors.card:ℝ)^k)
    (hℓ : ∀ d ∈ J, ∀ y ∈ Y, ‖ℓ d y‖ ≤ ((d*y).natAbs.divisors.card:ℝ)^k) :
    ‖failed a M J Y X (fun _ => 1) α ℓ‖ ≤ failedBudget k H N D Z := by
  have hz' : 0 < Z := lt_trans (by exact_mod_cast hl) hz
  apply badDispersion_bound (w := fun m _ => (1:ℂ)*(bump (m/M):ℂ))
    h hd hz' hn hd' hx hr hy (fun _ _ b hb _ => hr' b hb) _ hα hℓ
  intro m _ _ _
  rw [one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (bump_bounds _).1]
  exact (bump_bounds _).2

theorem shifted_box {x M N : ℝ} {a : ℤ} {X : Finset ℤ}
    (hx : 0 < x) (hm : 0 < M) (hn : 0 < N) (ha : 16*|(a:ℝ)| ≤ x)
    (hmn : x ≤ 8*(M*N)) (hmn' : M*N ≤ 8*x) (hX : ∀ n ∈ X, central N n) :
    ShiftBox a (smoothBox M) X ⌊40*x⌋₊ := by
  refine ⟨fun _ h => (central_natAbs hn (hX _ h)).1,?_⟩
  intro m h n h'
  obtain ⟨hm₁,hm₂⟩ := box_mem.mp h
  obtain ⟨hn₁,hn₂⟩ := hX n h'
  have h₁ := mul_le_mul hm₁ hn₁ hn.le (by linarith)
  have h₂ := mul_le_mul hm₂ hn₂ (by linarith) (by positivity)
  have hp (z : ℤ) (hl : 0 < (z:ℝ)) (hu : (z:ℝ) ≤ 40*x) :
      0 < z ∧ z ≤ (⌊40*x⌋₊:ℤ) := by
    have hz : 0 < z := by exact_mod_cast hl
    have ht : z.toNat ≤ ⌊40*x⌋₊ := by
      apply Nat.le_floor
      rw [← Int.cast_natCast,Int.toNat_of_nonneg hz.le]
      exact hu
    exact ⟨hz,by omega⟩
  have hm' := hp (m*n) (by push_cast; linarith) (by push_cast; linarith)
  exact ⟨hm'.1,hm'.2,hp (m*n-a) (by push_cast; linarith [le_abs_self (a:ℝ)])
    (by push_cast; linarith [neg_le_abs (a:ℝ)])⟩

theorem factors_divisors {I V : Finset ℤ} {c : ℤ → ℤ × ℤ → ℂ} {d y : ℤ} {k : ℕ}
    (hi : ∀ q ∈ I, 0 < q) (hd : 0 < d) (hy : 0 < y) (hk : 1 ≤ k)
    (hc : ∀ z ∈ I ×ˢ V, ‖c d z‖ ≤ 1) :
    ‖factors I V c d y‖ ≤ ((d*y).natAbs.divisors.card:ℝ)^k := by
  let U := (I ×ˢ V).filter (fun z => z.1*z.2 = y)
  have hz := Int.natAbs_ne_zero.mpr (mul_pos hd hy).ne'
  have hcard : U.card ≤ (d*y).natAbs.divisors.card := by
    apply card_le_card_of_injOn (fun z => z.1.natAbs)
    · intro z h
      have h' : z.1 ∣ y := by rw [← (mem_filter.mp h).2]; exact dvd_mul_right _ _
      exact Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr (dvd_mul_of_dvd_right h' d),hz⟩
    intro z h b h' he
    have h₁ := hi _ (mem_product.mp (mem_filter.mp h).1).1
    have h₂ := hi _ (mem_product.mp (mem_filter.mp h').1).1
    change z.1.natAbs = b.1.natAbs at he
    have h₃ : z.1 = b.1 := by omega
    have h₄ := (mem_filter.mp h').2
    rw [← h₃] at h₄
    exact Prod.ext h₃ (mul_left_cancel₀ h₁.ne' ((mem_filter.mp h).2.trans h₄.symm))
  unfold factors convolution
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ _z ∈ U, (1:ℝ))
  · exact sum_le_sum fun z h => hc z (mem_filter.mp h).1
  rw [sum_const,nsmul_eq_mul,mul_one]
  apply (Nat.cast_le.mpr hcard).trans
  exact le_self_pow₀ (Recovery.tau_one (Nat.pos_of_ne_zero hz)) (by omega)

theorem alpha_subpower {t : ℝ} (ht : 0 < t) (k : ℕ) :
    ∀ᶠ x : ℝ in Filter.atTop, ∀ {N : ℝ} {n : ℤ}, 0 < N → N ≤ x → central N n →
      (n.natAbs.divisors.card:ℝ)^k ≤ x^(t/32) := by
  let e := t/(k+1:ℝ)
  have he : 0 < e := by unfold e; positivity
  filter_upwards [Filter.eventually_ge_atTop (2:ℝ),mixed_divisors he] with x hx h
  intro N n hn hn' hc
  have hp := central_natAbs hn hc
  have hx₁ : 1 ≤ x := by linarith
  have h₁ : (n.natAbs:ℝ) ≤ x^8 := by
    apply hp.2.trans
    apply le_trans (b := x^2)
    · nlinarith
    exact pow_le_pow_right₀ hx₁ (by norm_num)
  apply (pow_le_pow_left₀ (by positivity) (h _ (Int.natAbs_pos.mpr hp.1.ne') h₁) k).trans
  rw [← Real.rpow_mul_natCast (by linarith : 0 ≤ x)]
  apply Real.rpow_le_rpow_of_exponent_le hx₁
  unfold e
  field_simp
  linarith

open Filter

-- In the Fouvry range D denotes the main modulus itself times the
-- extracted smooth part. The residual rough factor has no convolution.
def shape (t x N Q R D : ℝ) (I : Finset ℤ) : Prop :=
  (D ≤ x^(t/16) ∧ Q^2*R ≤ x^(1-6*t)*N ∧ N^6*Q^7*R^8 ≤ x^(4-12*t)) ∨
  (50*t ≤ 1/1000 ∧ Q = 1 ∧ I = {1} ∧ FouvryPacket.Band x N D R (50*t))

theorem shape_budget {t x M N Q R D : ℝ} {I : Finset ℤ}
    (ht : 0 < t) (ht' : t ≤ 1) (hx : 1 ≤ x)
    (hn : 1 ≤ N) (hn' : N ≤ x) (hq : 1 ≤ Q) (hr : 1 ≤ R)
    (hd : 0 < D) (hmn : x ≤ 8*(M*N)) (hs : shape t x N Q R D I) :
    D ≤ x ∧ D^2*(Q*R)*(x^(t/32))^6*x^(t/4) ≤ 8*M := by
  have hx₀ : 0 < x := by linarith
  rcases hs with ⟨hd',_,h⟩|⟨_,rfl,_,h⟩
  · exact ⟨hd'.trans ((Real.rpow_le_rpow_of_exponent_le hx (by linarith : t/16 ≤ 1)).trans
      (Real.rpow_one _).le),mixed_budget ht hx hn hq hr hd hd' hmn h⟩
  have hn₀ : 0 < N := by linarith
  have hr₀ : 0 < R := by linarith
  have hdn : D ≤ N := (le_mul_of_one_le_right hd.le
    (Real.one_le_rpow hx (by positivity))).trans h.n
  have h₁ : D^6 ≤ x^(2-14*(50*t)) := by
    apply (pow_le_pow_left₀ hd.le hdn 6).trans
    apply le_trans _ h.first
    exact (le_mul_of_one_le_right (by positivity : 0 ≤ N^6) (one_le_pow₀ (n := 3) h.q)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (n := 2) hr))
  have h₂ : D^2*R*N*x^t ≤ x := by
    apply le_of_pow_le_pow_left₀ (by decide : (6:ℕ) ≠ 0) hx₀.le
    rw [show (D^2*R*N*x^t)^6 = (N^3*D^3*R^3)^2*D^6*(x^t)^6 by ring]
    apply (mul_le_mul_of_nonneg_right
      (mul_le_mul (pow_le_pow_left₀ (by positivity) h.second 2) h₁
        (by positivity) (by positivity)) (by positivity : 0 ≤ (x^t)^6)).trans
    rw [← Real.rpow_mul_natCast hx₀.le,← Real.rpow_mul_natCast hx₀.le,
      ← Real.rpow_add hx₀,← Real.rpow_add hx₀,← Real.rpow_natCast x 6]
    apply Real.rpow_le_rpow_of_exponent_le hx
    push_cast
    linarith
  have h₃ : (x^(t/32))^6*x^(t/4) ≤ x^t := by
    rw [← Real.rpow_mul_natCast hx₀.le,← Real.rpow_add hx₀]
    apply Real.rpow_le_rpow_of_exponent_le hx
    push_cast
    linarith
  refine ⟨hdn.trans hn',?_⟩
  apply le_of_mul_le_mul_right _ hn₀
  linarith only [h₂,hmn,mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ D^2*R*N)]

theorem unit_slice (a : ℤ) (M : ℝ) (J V : Finset ℤ) (A : Finset (ℤ × ℤ))
    (K : Finset ℤ) (c : ℤ → ℤ × ℤ → ℂ) (α : ℤ → ℂ) :
    smallE2 a M J {1} V A K (fun _ => 1) c α =
      FouvryPacket.packet a M J V A K α (fun d y => c d (1,y)) := by
  unfold smallE2 FouvryPacket.packet
  apply sum_congr rfl
  intro d _
  rw [one_mul,e2Slice,convolution_pair]
  simp only [sum_product,sum_singleton,one_mul]

set_option maxHeartbeats 1100000 in
theorem large_center {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) {a : ℤ} (ha : a ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      ∀ {M N R D : ℝ} {J V : Finset ℤ} {A : Finset (ℤ × ℤ)}
        {c : ℤ → ℤ × ℤ → ℂ} {α : ℤ → ℂ},
      50*t ≤ 1/1000 → FouvryPacket.Band x N D R (50*t) →
      1 ≤ N → D ≤ x → R ≤ x → 1 ≤ M → x ≤ 8*(M*N) →
      J ⊆ positives (4*D) → (∀ d ∈ J, D ≤ (d:ℝ)) → (∀ s ∈ V, central R s) →
      (∀ z ∈ A, FouvryPacket.room N z) →
      (∀ d ∈ J, ∀ z ∈ ({1}:Finset ℤ) ×ˢ V, ‖c d z‖ ≤ 1) →
      (∀ z ∈ A, ‖α z.1‖ ≤ x^(t/32) ∧ ‖α z.2‖ ≤ x^(t/32)) →
      D*‖centeredBlock a M J {1} V A (fun _ => 1) c α‖ ≤ C*(M*N^2)/x^(t/4) := by
  let ε := min (50*t) (1/1000)
  obtain ⟨C,hC,h⟩ := FouvryPacket.di_physical_packet
    (show 0 < ε by unfold ε; positivity) (min_le_right _ _) ha
  obtain ⟨F,hF,hf⟩ := centeredBlock_error (by positivity : 0 < t/32) 10
  refine ⟨16384*F+C,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (64:ℝ),
    (tendsto_rpow_atTop (by positivity : 0 < t/32)).eventually (eventually_ge_atTop 64)]
    with x he hx hx'
  intro M N R D J V A c α hsmall hband hn hd' hr' hm hmn hJ hJ' hv hA hc hα
  rw [show ε = 50*t from min_eq_left hsmall] at he
  have hx₀ : 0 < x := by linarith
  have hx₁ : 1 ≤ x := by linarith
  have hr₀ : 0 < R := lt_of_lt_of_le zero_lt_one hband.r
  have hm₀ : 0 < M := by linarith
  have hd : 0 < D := lt_of_lt_of_le zero_lt_one hband.q
  let X := x^(t/32)
  let H := packetLimit D 1 R M X
  let K := (Icc (-(H:ℤ)) (H:ℤ)).erase 0
  have hX : 0 < X := by unfold X; positivity
  have hsc : 64*X ≤ x^(50*t/800) := by
    apply (mul_le_mul_of_nonneg_right hx' hX.le).trans
    unfold X
    rw [← Real.rpow_add hx₀]
    exact le_of_eq (by ring_nf)
  have hX' : X ≤ x^(50*t/800) := (le_mul_of_one_le_left hX.le (by norm_num : (1:ℝ) ≤ 64)).trans hsc
  have hk : ∀ k ∈ K, |(k:ℝ)| * M ≤ D*R^2*x^(50*t/800) := by
    intro k h'
    have h₀ : |k| ≤ (H:ℤ) := abs_le.mpr (mem_Icc.mp (mem_erase.mp h').2)
    have h₁ : |(k:ℝ)| ≤ H := by exact_mod_cast h₀
    apply (mul_le_mul_of_nonneg_right h₁ hm₀.le).trans
    have h₂ : (H:ℝ)*M ≤ 64*D*(1:ℝ)^2*R^2*X :=
      (le_div_iff₀ hm₀).mp (Nat.floor_le (by positivity))
    linarith only [h₂,mul_le_mul_of_nonneg_left hsc (by positivity : 0 ≤ D*R^2)]
  have hj₀ : (J.card:ℝ) ≤ 4*D := by
    apply (Nat.cast_le.mpr (card_le_card hJ)).trans
    rw [pos_card]
    exact Nat.floor_le (by positivity)
  have hmain := he (H := K) (ℓ := fun d y => c d (1,y)) (α := α)
    hband hm₀ hmn hj₀ hJ' hv hA
    (fun z hz => ⟨(hα z hz).1.trans hX',(hα z hz).2.trans hX'⟩)
    (fun d hh y hy => hc d hh _ (mem_product.mpr ⟨mem_singleton_self _,hy⟩))
    (notMem_erase _ _) hk
  let Z := smallE2 a M J {1} V A K (fun _ => 1) c α
  have hnorm : D*‖Z‖ ≤ C*N^2/x^(t/4) := by
    unfold Z
    rw [unit_slice]
    apply (mul_le_mul_of_nonneg_left hmain hd.le).trans
    rw [show 50*t/200 = t/4 by ring]
    exact le_of_eq (by field_simp)
  have hi : ∀ q ∈ ({1}:Finset ℤ), central 1 q := by
    intro q hq
    rw [mem_singleton.mp hq]
    norm_num [central]
  have hpair : ∀ z ∈ ({1}:Finset ℤ) ×ˢ V, central 1 z.1 ∧ central R z.2 := fun z hz =>
    ⟨hi _ (mem_product.mp hz).1,hv _ (mem_product.mp hz).2⟩
  have hb₄ : X^4 ≤ x := by
    unfold X
    rw [← Real.rpow_mul_natCast hx₀.le]
    apply le_trans _ (Real.rpow_one x).le
    apply Real.rpow_le_rpow_of_exponent_le hx₁
    push_cast
    linarith
  have herr := hf (J := J) (I := {1}) (V := V) (H := H) (b := fun _ => 1) (c := c)
    hx₁ hm hX
    (fun d h' => show 0 < d from lt_of_lt_of_le (by norm_num : (0:ℤ) < 1) (mem_Icc.mp (hJ h')).1)
    (fun z h' => mul_pos (central_natAbs zero_lt_one (hpair z h').1).1
      (central_natAbs hr₀ (hpair z h').2).1)
    (fun d h' z hz w hw => packetLimit_scale hx hd zero_lt_one hr₀ hm₀ hX hd' hx₁ hr'
      (hJ h') (hpair z hz) (hpair w hw)) (fun _ _ => le_of_eq norm_one)
    (fun d hh z hz => (hc d hh z hz).trans (by unfold X; linarith)) hα a
  have hcost := (mul_le_mul_of_nonneg_left herr hd.le).trans
    (centeredBlock_budget hx₁ ht' hd hd' le_rfl hx₁ hband.r hr' hm hn hb₄ hF hJ hi hv hA)
  have hnorm' : ‖(M:ℂ)*Z‖ = M*‖Z‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hm₀]
  have htri := mul_le_mul_of_nonneg_left
    (norm_sub_norm_le (centeredBlock a M J {1} V A (fun _ => 1) c α) ((M:ℂ)*Z)) hd.le
  rw [hnorm'] at htri
  change D*‖centeredBlock a M J {1} V A (fun _ => 1) c α - (M:ℂ)*Z‖ ≤ _ at hcost
  calc
    _ = D*(‖centeredBlock a M J {1} V A (fun _ => 1) c α‖ - M*‖Z‖) + M*(D*‖Z‖) := by ring
    _ ≤ _ := add_le_add (htri.trans hcost) (mul_le_mul_of_nonneg_left hnorm hm₀.le)
    _ = _ := by ring

abbrev ScaleGate := ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Finset ℤ → Prop

def twoBranches (t : ℝ) : ScaleGate := fun x _ N Q R D I => shape t x N Q R D I

def PairSaving (a : ℤ) (t : ℝ) (P : ScaleGate) : Prop :=
  ∃ C B : ℝ, 0 < C ∧ 0 < B ∧ ∀ᶠ x : ℝ in atTop,
    ∀ {M N Q R D Z : ℝ} {J I V X : Finset ℤ}
      {c : ℤ → ℤ × ℤ → ℂ} {α : ℤ → ℂ},
      1 ≤ Q → 1 ≤ N → 1 ≤ R → Q ≤ x → N ≤ x → R ≤ x →
      1 ≤ M → x ≤ 8*(M*N) → M*N ≤ 8*x → 1/2 ≤ D →
      J ⊆ positives (4*D) → (∀ d ∈ J, D ≤ (d:ℝ)) →
      (∀ q ∈ I, central Q q) → (∀ r ∈ V, central R r) →
      (∀ n ∈ X, central N n) →
      (∀ d ∈ J, ∀ z ∈ I ×ˢ V, ‖c d z‖ ≤ 1) →
      (∀ d ∈ J, ∀ y ∈ productSet I V, factors I V c d y ≠ 0 → IsCoprime a (d*y)) →
      (∀ n ∈ X, ‖α n‖ ≤ x^(t/32)) →
      P x M N Q R D I → 1 ≤ Z → (∀ n ∈ X, roughAt Z n) → (∀ y ∈ productSet I V, roughAt Z y) →
      D*‖centeredBlock a M J I V (goodPairs X) (fun _ => 1) c α‖ ≤ C*(M*N^2)/x^(t/4) ∧
      ∀ i : Bool, D*‖mixedBlock i a M J I V (X ×ˢ X) (fun _ => 1) c α‖ ≤ B*(M*N^2)/x^(t/4)

set_option maxHeartbeats 900000 in
theorem shape_saving {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) {a : ℤ} (ha : a ≠ 0) :
    PairSaving a t (twoBranches t) := by
  obtain ⟨C,hC,hc⟩ := centeredBlock_bound ht ht' ha
  obtain ⟨B,hB,hb⟩ := mixedBlock_bound ht
  obtain ⟨G,hG,hg⟩ := large_center ht ht' ha
  refine ⟨C+G,B,by positivity,hB,?_⟩
  filter_upwards [hc,hb,hg,eventually_ge_atTop (1:ℝ)] with x hcenter hmix hlarge hx
  intro M N Q R D Z J I V X c α hq hn hr hq' hn' hr' hm hmn hmn'
    hd hj hj' hi hv hX hc' _ hα' hshape _ _ _
  change shape t x N Q R D I at hshape
  let W := fun _ : ℤ => (1:ℂ)
  have hx₀ : 0 < x := by linarith
  have hm₀ : 0 < M := by linarith
  have hd₀ : 0 < D := by linarith
  have hw : ∀ d ∈ J, ‖W d‖ ≤ 1 := fun _ _ => le_of_eq norm_one
  have hw' : ∀ d ∈ J, ∀ z ∈ I ×ˢ V, ‖c d z‖ ≤ x^(t/32) :=
    fun d h z h' => (hc' d h z h').trans (Real.one_le_rpow hx (by positivity))
  have hxy : ∀ z ∈ X ×ˢ X, central N z.1 ∧ central N z.2 :=
    fun z h => ⟨hX _ (mem_product.mp h).1,hX _ (mem_product.mp h).2⟩
  have hwt : ∀ z ∈ X ×ˢ X, ‖α z.1‖ ≤ x^(t/32) ∧ ‖α z.2‖ ≤ x^(t/32) :=
    fun z h => ⟨hα' _ (mem_product.mp h).1,hα' _ (mem_product.mp h).2⟩
  obtain ⟨hdx,hcost⟩ := shape_budget ht ht' hx hn hn' hq hr hd₀ hmn hshape
  have hmixed := hmix hq hn hr hq' hr' hm₀ hd₀ hdx hj hi hv hxy hw hw' hwt hcost a
  have hgood : ∀ z ∈ goodPairs X, central N z.1 ∧ central N z.2 ∧ z.1 ≠ z.2 ∧
      IsCoprime z.1 z.2 := by
    intro z h
    obtain ⟨h₃,h₄⟩ := mem_filter.mp h
    exact ⟨(hxy z h₃).1,(hxy z h₃).2,h₄⟩
  have hpow : (x^(t/32))^4 ≤ x^(t/8) := by
    rw [← Real.rpow_mul_natCast hx₀.le]
    push_cast
    exact le_of_eq (by ring_nf)
  have hct : D*‖centeredBlock a M J I V (goodPairs X) W c α‖ ≤
      (C+G)*(M*N^2)/x^(t/4) := by
    rcases hshape with ⟨hd',h₁,h₂⟩|⟨ht₀',rfl,rfl,hband⟩
    · apply (hcenter hq hn hr hq' hn' hr' hm hmn hmn' hd₀ hd' (by positivity) hpow
        hj (fun d h => by linarith [hj' d h]) hi hv hgood hw hw'
        (fun _ h => hwt _ (mem_filter.mp h).1) h₁ h₂).trans
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right hG.le) (by positivity)) (by positivity)
    apply (hlarge ht₀' hband hn hdx hr' hm hmn hj hj' hv hgood hc'
      (fun _ h => hwt _ (mem_filter.mp h).1)).trans
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hC.le) (by positivity)) (by positivity)
  exact ⟨hct,hmixed⟩

-- A finite signed estimate paying only for the two kernel terms.
-- Keeping L and E free allows all logarithmic savings from the spread.
set_option maxHeartbeats 1500000 in
theorem dispersion_bound {t : ℝ} (ht : 0 < t) {a : ℤ} (_ha : a ≠ 0)
    {P : ScaleGate} (hP : PairSaving a t P)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ C F : ℝ, 0 < C ∧ 0 < F ∧ ∀ᶠ x : ℝ in atTop,
      ∀ {M N Q R D Z E : ℝ} {L : ℕ} {J I V T X : Finset ℤ}
        {c : ℤ → ℤ × ℤ → ℂ} {α : ℤ → ℂ},
      1 ≤ Q → 1 ≤ N → 1 ≤ R → Q ≤ x → N ≤ x → R ≤ x →
      1 ≤ M → x ≤ 8*(M*N) → M*N ≤ 8*x → 1/2 ≤ D →
      J ⊆ positives (4*D) → (∀ d ∈ J, D ≤ (d:ℝ)) →
      (∀ q ∈ I, central Q q) → (∀ r ∈ V, central R r) →
      (∀ n ∈ X, central N n) → (∀ m ∈ T, central M m) →
      (∀ d ∈ J, ∀ z ∈ I ×ˢ V, ‖c d z‖ ≤ 1) →
      (∀ d ∈ J, ∀ y ∈ productSet I V, factors I V c d y ≠ 0 → IsCoprime a (d*y)) →
      (∀ n ∈ X, ‖α n‖ ≤ (n.natAbs.divisors.card:ℝ)^k) →
      P x M N Q R D I →
      0 < L → (L:ℝ) < Z → (∀ n ∈ X, roughAt Z n) → (∀ y ∈ productSet I V, roughAt Z y) →
      0 ≤ E → Rotation.spread (⌊2*N⌋₊+1) L (Recovery.extend (natural X) (fun n => α n)) E →
      ∀ γ β : ℤ → ℂ,
      D*‖bilinear a J T (productSet I V) X γ β α (factors I V c)‖^2 ≤
        ((∑ d ∈ J, ‖γ d‖^2)*(∑ m ∈ T, ‖β m‖^2))*
          (C*(M*N^2)/x^(t/4)+D*failedBudget k ⌊40*x⌋₊ N D Z+
            3*M*principalBudget k ⌊2*N⌋₊ ⌊4*D⌋₊ ⌊4*Q*R⌋₊ L F D Z E) := by
  obtain ⟨C,B,hC,hB,h⟩ := hP
  obtain ⟨F,hF,hf⟩ := principal_bound k
  refine ⟨C+3*B,F,by positivity,hF,?_⟩
  filter_upwards [h,alpha_subpower ht k,eventually_ge_atTop (16*|(a:ℝ)|),
    eventually_ge_atTop (1:ℝ)] with x hpair hsub hxa hx
  intro M N Q R D Z E L J I V T X c α hq hn hr hq' hn' hr' hm hmn hmn'
    hd hj hj' hi hv hX ht₀ hc' hca hα hshape hl hz hrX hrY he hs γ β
  let Y := productSet I V
  let ℓ := factors I V c
  have hx₀ : 0 < x := by linarith
  have hm₀ : 0 < M := by linarith
  have hn₀ : 0 < N := by linarith
  have hq₀ : 0 < Q := by linarith
  have hr₀ : 0 < R := by linarith
  have hd₀ : 0 < D := by linarith
  have hj₀ : ∀ d ∈ J, 0 < d := fun d h => by exact_mod_cast hd₀.trans_le (hj' d h)
  have hX₀ : ∀ n ∈ X, 0 < n := fun _ h => (central_natAbs hn₀ (hX _ h)).1
  have hY : ∀ y ∈ Y, 0 < y ∧ (y.natAbs:ℝ) ≤ 4*Q*R := by
    intro y hy
    obtain ⟨z,hz',rfl⟩ := mem_image.mp hy
    obtain ⟨hz₁,hz₂⟩ := mem_product.mp hz'
    obtain ⟨hq₁,hq₂⟩ := central_natAbs hq₀ (hi _ hz₁)
    obtain ⟨hr₁,hr₂⟩ := central_natAbs hr₀ (hv _ hz₂)
    refine ⟨mul_pos hq₁ hr₁,?_⟩
    rw [Int.natAbs_mul,Nat.cast_mul]
    exact (mul_le_mul hq₂ hr₂ (by positivity) (by positivity)).trans_eq (by ring)
  have hY₀ : ∀ y ∈ Y, 0 < y := fun _ h => (hY _ h).1
  have hℓ : ∀ d ∈ J, ∀ y ∈ Y, ‖ℓ d y‖ ≤ ((d*y).natAbs.divisors.card:ℝ)^k :=
    fun d h y h' => factors_divisors (fun _ h'' => (central_natAbs hq₀ (hi _ h'')).1)
      (hj₀ d h) (hY₀ y h') hk (hc' d h)
  have hp := hf (N := ⌊2*N⌋₊) (Q := ⌊4*D⌋₊) (R := ⌊4*Q*R⌋₊) hX₀ hj₀ hY₀
    (fun n h => Nat.le_floor (central_natAbs hn₀ (hX n h)).2)
    (fun d h => by have := (mem_Icc.mp (hj h)).2; have := hj₀ d h; omega)
    (fun y h => Nat.le_floor (hY y h).2)
    (Nat.le_floor (by push_cast; linarith)) (Nat.le_floor (by push_cast; linarith))
    hl hz hd₀ hj' hrX hrY hα hℓ he hs
  have hbad := failed_bound (shifted_box hx₀ hm₀ hn₀ hxa hmn hmn' hX) hd₀ hl hz
    hn₀ hj' hX hrX hY₀ hrY hα hℓ
  have hα' : ∀ n ∈ X, ‖α n‖ ≤ x^(t/32) :=
    fun n h => (hα n h).trans (hsub hn₀ hn' (hX n h))
  have hz' : 1 ≤ Z := (show (1:ℝ) ≤ L by exact_mod_cast (show 1 ≤ L from hl)).trans hz.le
  obtain ⟨hct,hmixed⟩ := hpair hq hn hr hq' hn' hr' hm hmn hmn' hd hj hj' hi hv hX
    hc' hca hα' hshape hz' hrX hrY
  have hsq := energy_bound hm₀ hj₀ hY₀ hX₀ hca (fun _ => 1) α
  simp only [Complex.ofReal_one] at hsq
  have hcauchy := bilinear_cauchy hm₀ ht₀ a J Y X γ β α ℓ
  apply (mul_le_mul_of_nonneg_left hcauchy hd₀.le).trans
  rw [mul_left_comm D]
  apply mul_le_mul_of_nonneg_left _
    (mul_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _))
  unfold Y ℓ at *
  have hd' := mul_le_mul_of_nonneg_left hsq hd₀.le
  have hb := mul_le_mul_of_nonneg_left hbad hd₀.le
  have ht₁ := hmixed true
  have ht₂ := hmixed false
  have hp' := mul_le_mul_of_nonneg_left hp hm₀.le
  ring_nf at hd' hb ht₁ ht₂ hp' hct ⊢
  linarith only [hd',hb,ht₁,ht₂,hp',hct]

end Physical

namespace Zhang
open Finset Filter

def Kernel (a : ℤ) (ε : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
    ∀ {M N R D : ℝ} {J V X : Finset ℤ} {c : ℤ → ℤ × ℤ → ℂ} {α : ℤ → ℂ},
      M*N = x → 1 ≤ M → 1 ≤ N → 1 ≤ D → 1 ≤ R →
      D*x^(ε/2) ≤ N → N*D ≤ x^(1-5*ε) →
      x^(1/2-3*ε/4) ≤ D*R → D*R ≤ x^(11/21+ε/10) → R^12*D^7 ≤ x^(4-18*ε) →
      J ⊆ positives (4*D) → (∀ d ∈ J, D ≤ (d:ℝ)) → (∀ r ∈ V, central R r) →
      (∀ n ∈ X, central N n) →
      (∀ d ∈ J, ∀ z ∈ ({1}:Finset ℤ) ×ˢ V, ‖c d z‖ ≤ 1) →
      (∀ n ∈ X, ‖α n‖ ≤ x^(ε/100/32)) →
      D*‖centeredBlock a M J {1} V (Physical.goodPairs X) (fun _ => 1) c α‖ ≤
        C*(M*N^2)/x^(ε/100/4) ∧
      ∀ i : Bool, D*‖mixedBlock i a M J {1} V (X ×ˢ X) (fun _ => 1) c α‖ ≤
        C*(M*N^2)/x^(ε/100/4)

end Zhang

end SmallRow
end FactorRow
end MaynardReduction
