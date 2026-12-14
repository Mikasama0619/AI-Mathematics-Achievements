import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PhysicalDispersion

open scoped Classical

namespace MaynardReduction
namespace FactorRow
namespace SmallRow
namespace Physical
open Finset Real Filter

-- Original AP discrepancy. Nonunit residue classes are outside the target.
noncomputable def errorSum (a q : ℤ) (T X : Finset ℤ) (α β : ℤ → ℂ) : ℂ :=
  ∑ m ∈ T, ∑ n ∈ X, α n*β m*
    ((if q ∣ m*n-a then (1:ℂ) else 0) -
      (if IsCoprime (m*n) q then (1:ℂ)/(q.natAbs.totient:ℂ) else 0))

noncomputable def discCost (a : ℤ) (T X : Finset ℤ) (α β : ℤ → ℂ) (q : ℤ) : ℝ :=
  if IsCoprime a q then ‖errorSum a q T X α β‖ else 0

theorem discCost_nonneg (a : ℤ) (T X : Finset ℤ) (α β : ℤ → ℂ) (q : ℤ) :
    0 ≤ discCost a T X α β q := by
  unfold discCost
  split <;> simp

theorem test_diff {a d y : ℤ} (ha : IsCoprime a (d*y)) (n m : ℤ) :
    test true a d y n m - test false a d y n m =
      (if d*y ∣ m*n-a then (1:ℂ) else 0) -
        (if IsCoprime (m*n) (d*y) then (1:ℂ)/((d*y).natAbs.totient:ℂ) else 0) := by
  by_cases hn : IsCoprime n (d*y)
  · simp only [test,hn,ite_true,Bool.false_eq_true,ite_false,IsCoprime.mul_left_iff,and_true]
    by_cases hm : IsCoprime m (d*y)
    · have hm' := Int.isCoprime_iff_nat_coprime.mp hm
      simp only [unitFlag,ite_eq_left hm,ite_eq_left hm']
    have hm' : ¬ m.natAbs.Coprime (d*y).natAbs := fun he =>
      hm (Int.isCoprime_iff_nat_coprime.mpr he)
    simp only [unitFlag,ite_eq_right hm,ite_eq_right hm',zero_div]
  have hh : ¬ d*y ∣ m*n-a := fun h => hn (coprime_ap ha (by rwa [mul_comm n m]))
  simp [test,hn,hh,IsCoprime.mul_left_iff]

noncomputable def align (a : ℤ) (T X : Finset ℤ) (α β : ℤ → ℂ)
    (d : ℤ) (z : ℤ × ℤ) : ℂ :=
  if IsCoprime a (d*(z.1*z.2)) then
    star (errorSum a (d*(z.1*z.2)) T X α β) / (‖errorSum a (d*(z.1*z.2)) T X α β‖:ℂ)
  else 0

theorem align_norm (a : ℤ) (T X : Finset ℤ) (α β : ℤ → ℂ) (d : ℤ) (z : ℤ × ℤ) :
    ‖align a T X α β d z‖ ≤ 1 := by
  unfold align
  split
  · rw [norm_div,norm_star,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
    exact div_self_le_one _
  simp

theorem align_unit (a : ℤ) (I V T X : Finset ℤ) (α β : ℤ → ℂ) (d y : ℤ)
    (h : factors I V (align a T X α β) d y ≠ 0) : IsCoprime a (d*y) := by
  by_contra hc
  apply h
  unfold factors convolution
  apply sum_eq_zero
  intro z hz
  simp only [align,(mem_filter.mp hz).2,hc,ite_false]

theorem aligned_weight (a : ℤ) (T X : Finset ℤ) (α β : ℤ → ℂ) (d : ℤ) (z : ℤ × ℤ) :
    align a T X α β d z *
        (∑ m ∈ T, ∑ n ∈ X, α n*β m*
          (test true a d (z.1*z.2) n m-test false a d (z.1*z.2) n m)) =
      (discCost a T X α β (d*(z.1*z.2)):ℂ) := by
  by_cases h : IsCoprime a (d*(z.1*z.2))
  · simp only [align,discCost,h,ite_true,test_diff h]
    let b := errorSum a (d*(z.1*z.2)) T X α β
    change star b / (‖b‖:ℂ)*b = (‖b‖:ℂ)
    by_cases hb : b = 0
    · simp [hb]
    rw [div_mul_eq_mul_div,Complex.star_def,Complex.conj_mul',div_eq_iff]
    · simp [pow_two]
    simpa using hb
  simp [align,discCost,h]

theorem factor_response (a d : ℤ) (I V T X : Finset ℤ) (α β : ℤ → ℂ)
    (c : ℤ → ℤ × ℤ → ℂ) :
    (∑ m ∈ T, β m*
      (response true a d m (productSet I V) X α (factors I V c) -
       response false a d m (productSet I V) X α (factors I V c))) =
    ∑ z ∈ I ×ˢ V, c d z*
      ∑ m ∈ T, ∑ n ∈ X, α n*β m*
        (test true a d (z.1*z.2) n m-test false a d (z.1*z.2) n m) := by
  have hm : ∀ z ∈ I ×ˢ V, z.1*z.2 ∈ productSet I V := fun _ hz => mem_image_of_mem _ hz
  rw [← sum_fiberwise_of_maps_to (s := I ×ˢ V) (t := productSet I V)
    (g := fun z : ℤ × ℤ => z.1*z.2) hm]
  simp only [response,← sum_sub_distrib,mul_sum]
  rw [sum_comm (s := T)]
  apply sum_congr rfl
  intro y _
  simp only [factors,convolution,sum_mul,← sum_sub_distrib,mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro m _
  rw [sum_comm]
  apply sum_congr rfl
  intro z hz
  rw [(mem_filter.mp hz).2]
  apply sum_congr rfl
  intro n _
  ring

noncomputable def mult (d : ℤ) : ℂ := (d.natAbs.divisors.card:ℂ)

theorem aligned_mass (a : ℤ) (I V J T X : Finset ℤ) (α β : ℤ → ℂ) :
    ‖bilinear a J T (productSet I V) X mult β α (factors I V (align a T X α β))‖ =
      ∑ d ∈ J, (d.natAbs.divisors.card:ℝ)*
        ∑ z ∈ I ×ˢ V, discCost a T X α β (d*(z.1*z.2)) := by
  have h : bilinear a J T (productSet I V) X mult β α (factors I V (align a T X α β)) =
      ((∑ d ∈ J, (d.natAbs.divisors.card:ℝ)*
        ∑ z ∈ I ×ˢ V, discCost a T X α β (d*(z.1*z.2)):ℝ):ℂ) := by
    rw [bilinear,Complex.ofReal_sum]
    apply sum_congr rfl
    intro d _
    simp only [mul_assoc,← mul_sum,Complex.ofReal_mul,Complex.ofReal_natCast,
      Complex.ofReal_sum,mult]
    rw [factor_response]
    simp_rw [aligned_weight]
  rw [h,Complex.norm_real,Real.norm_of_nonneg]
  exact sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _)
    (sum_nonneg fun _ _ => discCost_nonneg _ _ _ _ _ _)

theorem sum_by_cover {A B : Type*} (S : Finset A) (J : Finset B) (f : A → ℝ) (g : B → A)
    (hf : ∀ s, 0 ≤ f s) (hc : ∀ s ∈ S, ∃ j ∈ J, g j = s) :
    ∑ s ∈ S, f s ≤ ∑ j ∈ J, f (g j) := by
  classical
  apply le_trans (b := ∑ s ∈ S, ∑ j ∈ J, if g j = s then f s else 0)
  · apply sum_le_sum
    intro s hs
    obtain ⟨j,hj,rfl⟩ := hc s hs
    have hh : ∀ k ∈ J, 0 ≤ if g k = g j then f (g j) else 0 := by
      intro k _
      split
      · exact hf _
      exact le_rfl
    simpa only [ite_eq_left (show g j = g j from rfl),ite_true] using single_le_sum hh hj
  rw [sum_comm]
  apply sum_le_sum
  intro j _
  rw [sum_ite_eq]
  split
  · exact le_rfl
  exact hf _

-- No requirement of unique extraction. Multiplicities are charged only to
-- the outer d response, before the final Cauchy inequality.
def splitCover (J I V : Finset ℤ) (s : ℤ × ℤ) :=
  ∃ d ∈ J, ∃ u v : ℕ, (u:ℤ)*v = d ∧
    ∃ q ∈ I, ∃ r ∈ V, (u:ℤ)*q = s.1 ∧ (v:ℤ)*r = s.2

theorem split_mass {S : Finset (ℤ × ℤ)} {J I V : Finset ℤ}
    (hj : ∀ d ∈ J, 0 < d) (hc : ∀ s ∈ S, splitCover J I V s)
    (f : ℤ → ℝ) (hf : ∀ q, 0 ≤ f q) :
    ∑ s ∈ S, f (s.1*s.2) ≤
      ∑ d ∈ J, (d.natAbs.divisors.card:ℝ)*∑ z ∈ I ×ˢ V, f (d*(z.1*z.2)) := by
  let U := fun d : ℤ => d.natAbs.divisorsAntidiagonal ×ˢ (I ×ˢ V)
  let g := fun b : Σ _d : ℤ, (ℕ × ℕ) × (ℤ × ℤ) =>
    ((b.2.1.1:ℤ)*b.2.2.1,(b.2.1.2:ℤ)*b.2.2.2)
  have hs : ∀ s ∈ S, ∃ b ∈ J.sigma U, g b = s := by
    intro s h
    obtain ⟨d,hd,u,v,he,q,hq,r,hr,h₁,h₂⟩ := hc s h
    have huv : u*v = d.natAbs := by rw [← he,Int.natAbs_mul]; simp
    refine ⟨⟨d,(u,v),(q,r)⟩,mem_sigma.mpr ⟨hd,mem_product.mpr ⟨?_,mem_product.mpr ⟨hq,hr⟩⟩⟩,
      Prod.ext h₁ h₂⟩
    exact Nat.mem_divisorsAntidiagonal.mpr ⟨huv,Int.natAbs_ne_zero.mpr (hj _ hd).ne'⟩
  apply le_trans (sum_by_cover S (J.sigma U) (fun s => f (s.1*s.2)) g (fun _ => hf _) hs)
  rw [sum_sigma]
  apply sum_le_sum
  intro d hd
  have hcard : d.natAbs.divisorsAntidiagonal.card = d.natAbs.divisors.card := by
    rw [← Nat.map_div_right_divisors,card_map]
  unfold U
  rw [sum_product,← hcard,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro b hb
  have h : (b.1:ℤ)*b.2 = d := by
    rw [← Nat.cast_mul,(Nat.mem_divisorsAntidiagonal.mp hb).1,
      Int.natAbs_of_nonneg (hj _ hd).le]
  apply sum_le_sum
  intro z _
  apply le_of_eq
  change f (((b.1:ℤ)*z.1)*((b.2:ℤ)*z.2)) = f (d*(z.1*z.2))
  rw [mul_mul_mul_comm,h]

theorem weighted_square {S : Finset ℤ} {H : ℕ} (hs : ∀ d ∈ S, 0 < d)
    (hh : ∀ d ∈ S, d.natAbs ≤ H) (k : ℕ) {γ : ℤ → ℂ}
    (hg : ∀ d ∈ S, ‖γ d‖ ≤ (d.natAbs.divisors.card:ℝ)^k) :
    ∑ d ∈ S, ‖γ d‖^2 ≤ H*Recovery.logs (2*k) H := by
  have h := sum_le_sum_of_subset_of_nonneg (natural_subset hs hh)
    (f := fun n => (n.divisors.card:ℝ)^(2*k)) (fun _ _ _ => by positivity)
  unfold natural at h
  rw [sum_image] at h
  · apply le_trans _ (h.trans (tau_moment _ _))
    apply sum_le_sum
    intro d hd
    rw [mul_comm 2 k,pow_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) (hg d hd) _
  intro d hd e he hde
  have := hs d hd
  have := hs e he
  omega

noncomputable def shellCost (k : ℕ) (C F t x M N Q R D Z E : ℝ) (L : ℕ) :=
  C*(M*N^2)/x^(t/4)+D*failedBudget k ⌊40*x⌋₊ N D Z+
    3*M*principalBudget k ⌊2*N⌋₊ ⌊4*D⌋₊ ⌊4*Q*R⌋₊ L F D Z E

-- All absolute values here refer to the original AP sums, not to
-- frequency packets. This is where cancellation in the dispersion proof
-- is used before taking the norm at the actual target modulus.
theorem split_bound {t : ℝ} (ht : 0 < t) {a : ℤ} (ha : a ≠ 0)
    {P : ScaleGate} (hP : PairSaving a t P)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ C F : ℝ, 0 < C ∧ 0 < F ∧ ∀ᶠ x : ℝ in atTop,
      ∀ {M N Q R D Z E : ℝ} {L : ℕ} {J I V T X : Finset ℤ} {S : Finset (ℤ × ℤ)}
        {α β : ℤ → ℂ},
      1 ≤ Q → 1 ≤ N → 1 ≤ R → Q ≤ x → N ≤ x → R ≤ x →
      1 ≤ M → x ≤ 8*(M*N) → M*N ≤ 8*x → 1/2 ≤ D →
      J ⊆ positives (4*D) → (∀ d ∈ J, D ≤ (d:ℝ)) →
      (∀ q ∈ I, central Q q) → (∀ r ∈ V, central R r) →
      (∀ n ∈ X, central N n) → (∀ m ∈ T, central M m) →
      (∀ s ∈ S, splitCover J I V s) →
      (∀ n ∈ X, ‖α n‖ ≤ (n.natAbs.divisors.card:ℝ)^k) →
      P x M N Q R D I →
      0 < L → (L:ℝ) < Z → (∀ n ∈ X, roughAt Z n) → (∀ y ∈ productSet I V, roughAt Z y) →
      0 ≤ E → Rotation.spread (⌊2*N⌋₊+1) L (Recovery.extend (natural X) (fun n => α n)) E →
      D*(∑ s ∈ S, discCost a T X α β (s.1*s.2))^2 ≤
        ((∑ d ∈ J, ‖mult d‖^2)*(∑ m ∈ T, ‖β m‖^2))*shellCost k C F t x M N Q R D Z E L := by
  obtain ⟨C,F,hC,hF,h⟩ := dispersion_bound ht ha hP hk
  refine ⟨C,F,hC,hF,?_⟩
  filter_upwards [h] with x h
  intro M N Q R D Z E L J I V T X S α β hq hn hr hq' hn' hr' hm hmn hmn'
    hd hj hj' hi hv hX hT hc hα hshape hl hz hrX hrY he hs
  have hd₀ : 0 < D := by linarith
  have hj₀ : ∀ d ∈ J, 0 < d := fun d h => by exact_mod_cast hd₀.trans_le (hj' d h)
  apply le_trans _ (h (c := align a T X α β) hq hn hr hq' hn' hr' hm hmn hmn'
    hd hj hj' hi hv hX hT (fun _ _ _ _ => align_norm _ _ _ _ _ _ _)
    (fun _ _ _ _ => align_unit _ _ _ _ _ _ _ _ _) hα hshape hl hz hrX hrY he hs mult β)
  rw [aligned_mass]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (sum_nonneg fun _ _ => discCost_nonneg _ _ _ _ _ _)
    (split_mass hj₀ hc _ (discCost_nonneg a T X α β)) 2) hd₀.le

-- A single savings variable B simultaneously prices the long diagonal,
-- the low denominator classes and the high Farey frequencies.
theorem diag_saving {B D N Z : ℝ} (hb : 1 ≤ B) (hd : 0 < D) (hn : 0 ≤ N)
    (hz : B^2 ≤ Z) (hdb : D*B^2 ≤ N) :
    D*Real.sqrt ((N/(D*Z)+1)*(N/D+1)) ≤ 2*N/B := by
  have hb₀ : 0 < B := by linarith
  have hz₀ : 0 < Z := lt_of_lt_of_le (by positivity) hz
  have hnd : D ≤ N := (le_mul_of_one_le_right hd.le (one_le_pow₀ hb)).trans hdb
  have he : D*(N/(D*Z)+1) ≤ 2*N/B^2 := by
    rw [show D*(N/(D*Z)+1) = N/Z+D by field_simp]
    exact (add_le_add (div_le_div_of_nonneg_left hn (by positivity) hz)
      ((le_div_iff₀ (by positivity : 0 < B^2)).mpr hdb)).trans_eq (by ring)
  have hf : D*(N/D+1) ≤ 2*N := by
    rw [show D*(N/D+1) = N+D by field_simp]
    linarith
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  refine le_trans (le_of_eq ?_) ((mul_le_mul he hf (by positivity) (by positivity)).trans_eq ?_)
  · ring
  ring

theorem spread_saving {B N E : ℝ} {L : ℕ} (hb : 1 ≤ B) (he : 0 ≤ E)
    (hl : B^2 ≤ (L:ℝ)) (hes : (L:ℝ)^2*E*B ≤ N) :
    (L:ℝ)^3*E^2 ≤ N^2/B := by
  have hb₀ : 0 < B := by linarith
  have hl₁ : 1 ≤ (L:ℝ) := (one_le_pow₀ hb).trans hl
  rw [le_div_iff₀ hb₀]
  apply le_trans _ (pow_le_pow_left₀ (by positivity) hes 2)
  apply le_trans (b := ((L:ℝ)^3*E^2*B)*((L:ℝ)*B))
  · exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hl₁ hb)
  exact le_of_eq (by ring)

def logIndex (k : ℕ) := 2*(4*(k+1)+2)+1
noncomputable def major (k : ℕ) (x : ℝ) := (1+Real.log (40*x^2))^(2^logIndex k)

theorem major_one (k : ℕ) {x : ℝ} (hx : 1 ≤ x) : 1 ≤ major k x := by
  have hh : 1 ≤ 40*x^2 := by nlinarith
  exact one_le_pow₀ (le_add_of_nonneg_right (Real.log_nonneg hh))

theorem major_logs {k j n : ℕ} {x : ℝ} (hx : 1 ≤ x) (hj : j ≤ logIndex k)
    (hn : (n:ℝ) ≤ 40*x^2) : Recovery.logs j n ≤ major k x := by
  apply (Recovery.logs_mono n hj).trans
  by_cases h : n = 0
  · rw [h]
    simpa [Recovery.logs] using major_one k hx
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  exact pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_nonneg hp))
    (add_le_add le_rfl (Real.log_le_log (by linarith) hn)) _

theorem principal_saving {k J A R L : ℕ} {B D N Z E F H : ℝ}
    (hb : 1 ≤ B) (hd : 0 < D) (hn : 1 ≤ N) (hf : 0 ≤ F)
    (hz : B^2 ≤ Z) (hdb : D*B^2 ≤ N) (he : 0 ≤ E)
    (hl : B^2 ≤ (L:ℝ)) (hes : (L:ℝ)^2*E*B ≤ N)
    (hj : (J:ℝ) ≤ 2*N) (ha : Rotation.capacity (2*(k+1)) L A ≤ 16*N)
    (hh : 1 ≤ H)
    (hlog : ∀ j, j ≤ logIndex k → ∀ Y ∈ ({J,A,R}:Finset ℕ), Recovery.logs j Y ≤ H) :
    principalBudget k J A R L F D Z E ≤ (193+38*F)*H^4*N^2/B := by
  have hb₀ : 0 < B := by linarith
  have hn₀ : 0 < N := by linarith
  have hh₀ : 0 < H := by linarith
  have hz₀ : 0 < Z := lt_of_lt_of_le (by positivity) hz
  have hl₀ : 0 < (L:ℝ) := lt_of_lt_of_le (by positivity) hl
  have hbs : B ≤ Real.sqrt L := by
    apply le_of_sq_le_sq _ (by positivity)
    rwa [Real.sq_sqrt hl₀.le]
  have hbn : D*((J:ℝ)/(D*Z)+1) ≤ 3*N/B := by
    rw [show D*((J:ℝ)/(D*Z)+1) = J/Z+D by field_simp]
    have hb₂ := le_self_pow₀ hb (by decide : (2:ℕ) ≠ 0)
    apply le_trans (add_le_add (div_le_div₀ (by positivity) hj hb₀ (hb₂.trans hz))
      ((le_div_iff₀ hb₀).mpr ((mul_le_mul_of_nonneg_left hb₂ hd.le).trans hdb)))
    exact le_of_eq (by ring)
  have h₁ := hlog (3*(k+1)+2) (by unfold logIndex; omega) A (by simp)
  have h₂ := hlog (2*(k+1)+1) (by unfold logIndex; omega) R (by simp)
  have h₃ := hlog (3*(k+1)+2) (by unfold logIndex; omega) J (by simp)
  have h₄ := hlog (k+1) (by unfold logIndex; omega) R (by simp)
  have h₅ := hlog (2*(k+1)+1) (by unfold logIndex; omega) A (by simp)
  have h₆ := hlog (2*k) (by unfold logIndex; omega) J (by simp)
  have h₇ := hlog (2*(k+1)) (by unfold logIndex; omega) A (by simp)
  have h₈ : (J:ℝ)+1+Rotation.capacity (2*(k+1)) L A ≤ 19*N := by linarith
  have h₉ := spread_saving hb he hl hes
  have hs : 2*D*Recovery.cost (k+1) J A R D Z ≤ 192*H^4*N^2/B := by
    unfold Recovery.cost
    apply le_trans (b := 32*H*H^2*(3*N/B)*(2*N)*H)
    · apply le_trans (b := 32*Recovery.logs (3*(k+1)+2) A*(Recovery.logs (2*(k+1)+1) R)^2*
          (D*((J:ℝ)/(D*Z)+1))*J*Recovery.logs (3*(k+1)+2) J)
      · exact le_of_eq (by ring)
      have := Recovery.logs_nonneg (3*(k+1)+2) A
      have := Recovery.logs_nonneg (2*(k+1)+1) R
      have := Recovery.logs_nonneg (3*(k+1)+2) J
      gcongr
    exact le_of_eq (by ring)
  have hr : (Recovery.logs (k+1) R)^2 * (Recovery.logs (2*(k+1)+1) A*((L:ℝ)^3*E^2) +
        F/Real.sqrt L * (((J:ℝ)+1+Rotation.capacity (2*(k+1)) L A)*(J*Recovery.logs (2*k) J))*
          Recovery.logs (2*(k+1)) A) ≤ (1+38*F)*H^4*N^2/B := by
    apply le_trans (b := H^2*(H^2*(N^2/B)+F/B*((19*N)*(2*N*H))*H))
    · have := Recovery.logs_nonneg (k+1) R
      have := Recovery.logs_nonneg (2*(k+1)+1) A
      have := Recovery.logs_nonneg (2*k) J
      have := Recovery.logs_nonneg (2*(k+1)) A
      have := Rotation.capacity_nonneg (2*(k+1)) L A
      have hh₂ := h₅.trans (le_self_pow₀ hh (by decide : (2:ℕ) ≠ 0))
      gcongr
    exact le_of_eq (by ring)
  unfold principalBudget
  exact (add_le_add hs hr).trans_eq (by ring)

set_option maxHeartbeats 700000 in
theorem shell_saving {k L : ℕ} {C F t x M N Q R D Z E B : ℝ}
    (hc : 0 ≤ C) (hf : 0 ≤ F) (hx : 1 ≤ x) (hm : 1 ≤ M) (hn : 1 ≤ N) (hn' : N ≤ x)
    (hq : 1 ≤ Q) (hr : 1 ≤ R) (hq' : Q ≤ x) (hr' : R ≤ x)
    (hmn : x ≤ 8*(M*N)) (hd : 0 < D)
    (hdn : Rotation.capacity (2*(k+1)) L ⌊4*D⌋₊ ≤ 16*N)
    (hb : 1 ≤ B) (hbt : B ≤ x^(t/4)) (hdb : D*B^2 ≤ N) (hz : B^2 ≤ Z)
    (he : 0 ≤ E) (hl : B^2 ≤ (L:ℝ)) (hes : (L:ℝ)^2*E*B ≤ N) :
    shellCost k C F t x M N Q R D Z E L ≤ (C+4419+114*F)*(major k x)^4*M*N^2/B := by
  have hn₀ : 0 < N := by linarith
  have hm₀ : 0 < M := by linarith
  have hb₀ : 0 < B := by linarith
  have hh := major_one k hx
  have hh₀ : 0 < major k x := by linarith
  have hh₁ := le_self_pow₀ hh (by decide : (4:ℕ) ≠ 0)
  have h₁ : C*(M*N^2)/x^(t/4) ≤ C*(major k x)^4*M*N^2/B := by
    apply div_le_div₀ (by positivity) _ hb₀ hbt
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hc (one_le_pow₀ hh (n := 4)))
      (show 0 ≤ M*N^2 by positivity)
  have h₂ : D*failedBudget k ⌊40*x⌋₊ N D Z ≤ 3840*(major k x)^4*M*N^2/B := by
    have ha : (⌊40*x⌋₊:ℝ) ≤ 40*x := Nat.floor_le (by positivity)
    have hpow : x ≤ x^2 := le_self_pow₀ hx (by decide)
    have hhx : 40*x ≤ 40*x^2 := mul_le_mul_of_nonneg_left hpow (by norm_num)
    have hlb : Recovery.logs (logIndex k) ⌊40*x⌋₊ ≤ (major k x)^4 :=
      (major_logs (k := k) (j := logIndex k) hx le_rfl (ha.trans hhx)).trans hh₁
    have hc' := diag_saving hb hd hn₀.le hz hdb
    apply le_trans (b := 6*(⌊40*x⌋₊:ℝ)*Recovery.logs (logIndex k) ⌊40*x⌋₊*
        (D*Real.sqrt ((N/(D*Z)+1)*(N/D+1))))
    · unfold failedBudget Recovery.logs logIndex
      exact le_of_eq (by ring)
    apply le_trans (b := 6*(40*(8*(M*N)))*(major k x)^4*(2*N/B))
    · have h₀ := ha.trans (mul_le_mul_of_nonneg_left hmn (by norm_num : (0:ℝ) ≤ 40))
      exact mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_left h₀ (show (0:ℝ) ≤ 6 by norm_num)) hlb
          (Recovery.logs_nonneg _ _) (by positivity))
        hc' (mul_nonneg hd.le (Real.sqrt_nonneg _))
        (mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (pow_nonneg hh₀.le _))
    exact le_of_eq (by ring)
  have hj : (⌊2*N⌋₊:ℝ) ≤ 2*N := Nat.floor_le (by positivity)
  have ha : (⌊4*D⌋₊:ℝ) ≤ 4*D := Nat.floor_le (by positivity)
  have hd' : D ≤ x := (le_mul_of_one_le_right hd.le (one_le_pow₀ hb)).trans (hdb.trans hn')
  have hxx : x ≤ x^2 := le_self_pow₀ hx (by decide)
  have hrep : (⌊4*Q*R⌋₊:ℝ) ≤ 40*x^2 := by
    apply (Nat.floor_le (by positivity : 0 ≤ 4*Q*R)).trans
    apply le_trans (b := 4*x*x)
    · exact mul_le_mul (mul_le_mul_of_nonneg_left hq' (by norm_num)) hr'
        (zero_le_one.trans hr) (by positivity)
    nlinarith only [sq_nonneg x]
  have h₃ := principal_saving (k := k) (R := ⌊4*Q*R⌋₊) hb hd hn hf hz hdb he hl hes hj hdn hh
  have hlog : ∀ j, j ≤ logIndex k → ∀ Y ∈ ({⌊2*N⌋₊,⌊4*D⌋₊,⌊4*Q*R⌋₊}:Finset ℕ),
      Recovery.logs j Y ≤ major k x := by
    intro j hj' Y hy
    apply major_logs hx hj'
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl|rfl
    · nlinarith only [hj,hn',hxx,sq_nonneg x]
    · nlinarith only [ha,hd',hxx,sq_nonneg x]
    exact hrep
  unfold shellCost
  exact (add_le_add (add_le_add h₁ h₂)
    (mul_le_mul_of_nonneg_left (h₃ hlog) (by positivity : 0 ≤ 3*M))).trans_eq (by ring)

theorem square_remove {k L : ℕ} {C F t x M N Q R D Z E B : ℝ} {J T : Finset ℤ}
    {β : ℤ → ℂ} {U : ℝ} (hc : 0 ≤ C) (hf : 0 ≤ F) (hx : 1 ≤ x)
    (hm : 1 ≤ M) (hn : 1 ≤ N) (hn' : N ≤ x) (hq : 1 ≤ Q) (hr : 1 ≤ R)
    (hq' : Q ≤ x) (hr' : R ≤ x) (hmn : x ≤ 8*(M*N)) (hmn' : M*N ≤ 8*x)
    (hd : 0 < D) (hdn : Rotation.capacity (2*(k+1)) L ⌊4*D⌋₊ ≤ 16*N) (hb : 1 ≤ B) (hbt : B ≤ x^(t/4))
    (hdb : D*B^2 ≤ N) (hz : B^2 ≤ Z)
    (he : 0 ≤ E) (hl : B^2 ≤ (L:ℝ)) (hes : (L:ℝ)^2*E*B ≤ N)
    (hj : J ⊆ positives (4*D)) (hT : ∀ m ∈ T, central M m)
    (hβ : ∀ m ∈ T, ‖β m‖ ≤ (m.natAbs.divisors.card:ℝ)^k)
    (hu : D*U^2 ≤ ((∑ d ∈ J, ‖mult d‖^2)*(∑ m ∈ T, ‖β m‖^2))*
        shellCost k C F t x M N Q R D Z E L) :
    U^2 ≤ 8*(C+4419+114*F)*(major k x)^6*(M*N)^2/B := by
  have hm₀ : 0 < M := by linarith
  have hb₀ : 0 < B := by linarith
  have hh := major_one k hx
  have hh₀ : 0 < major k x := by linarith
  have hj₀ : ∀ d ∈ J, 0 < d := fun _ h => (mem_Icc.mp (hj h)).1
  have hhj : ∀ d ∈ J, d.natAbs ≤ ⌊4*D⌋₊ := by
    intro d h
    have := mem_Icc.mp (hj h)
    omega
  have hγ := weighted_square hj₀ hhj 1
    (γ := mult) (fun _ _ => by simp [mult])
  have hβ' := weighted_square (fun _ h => (central_natAbs hm₀ (hT _ h)).1)
    (fun _ h => Nat.le_floor (central_natAbs hm₀ (hT _ h)).2) k hβ
  have hhd : (⌊4*D⌋₊:ℝ) ≤ 4*D := Nat.floor_le (by positivity)
  have hhm : (⌊2*M⌋₊:ℝ) ≤ 2*M := Nat.floor_le (by positivity)
  have hd' : D ≤ x := (le_mul_of_one_le_right hd.le (one_le_pow₀ hb)).trans (hdb.trans hn')
  have hgm : ∑ d ∈ J, ‖mult d‖^2 ≤ 4*D*major k x :=
    hγ.trans (mul_le_mul hhd (major_logs hx (by unfold logIndex; omega) (by nlinarith))
      (Recovery.logs_nonneg _ _) (by positivity))
  have hbm : ∑ m ∈ T, ‖β m‖^2 ≤ 2*M*major k x :=
    hβ'.trans (mul_le_mul hhm (major_logs hx (by unfold logIndex; omega) (by nlinarith))
      (Recovery.logs_nonneg _ _) (by positivity))
  have h₁ := shell_saving (k := k) hc hf hx hm hn hn' hq hr hq' hr' hmn hd hdn
    hb hbt hdb hz he hl hes
  apply (mul_le_mul_iff_right₀ hd).mp
  apply hu.trans
  have hp : 0 ≤ ∑ d ∈ J, ‖mult d‖^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hp' : 0 ≤ ∑ m ∈ T, ‖β m‖^2 := sum_nonneg fun _ _ => sq_nonneg _
  exact ((mul_le_mul_of_nonneg_left h₁ (mul_nonneg hp hp')).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul hgm hbm hp' (by positivity)) (by positivity))).trans_eq
      (by ring)

def smallFactors (x t Z : ℝ) (s : ℤ × ℤ) :=
  ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ (u:ℝ)*v ≤ x^(t/16) ∧
    ∃ q r : ℤ, 0 < q ∧ 0 < r ∧ (u:ℤ)*q = s.1 ∧ (v:ℤ)*r = s.2 ∧
      roughAt Z q ∧ roughAt Z r

theorem rough_mul {q r : ℤ} {Z : ℝ} (hq : roughAt Z q) (hr : roughAt Z r) :
    roughAt Z (q*r) := by
  intro e he hd
  obtain ⟨p,hp,hpe⟩ := Nat.exists_prime_and_dvd (by omega : e ≠ 1)
  have hpr : p ∣ q.natAbs*r.natAbs := by
    rw [← Int.natAbs_mul]
    exact dvd_trans hpe (by simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hd)
  apply le_trans _ (Nat.cast_le.mpr (Nat.le_of_dvd (by omega) hpe))
  rcases hp.dvd_mul.mp hpr with h|h
  · exact hq _ hp.one_lt (by rwa [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast])
  exact hr _ hp.one_lt (by rwa [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast])

noncomputable def roughShell (R Z : ℝ) : Finset ℤ := by
  classical
  exact (positives (2*R)).filter fun q => central R q ∧ roughAt Z q

noncomputable def smallShell (D : ℝ) : Finset ℤ :=
  (positives (4*D)).filter fun d : ℤ => D ≤ (d:ℝ)

abbrev ShellIndex := ℕ × ℕ × ℕ

noncomputable def width (x : ℝ) := Nat.log 2 ⌊x⌋₊+1

noncomputable def windows (x t U W : ℝ) : Finset ShellIndex :=
  let I := range (width x)
  (I ×ˢ (I ×ˢ I)).filter fun w =>
    scale w.1 ≤ x^(t/16) ∧ scale w.2.1 ≤ 2*U ∧ scale w.2.2 ≤ 2*W

theorem width_card (x t U W : ℝ) : (windows x t U W).card ≤ (width x)^3 := by
  unfold windows
  apply (card_filter_le _ _).trans
  simp only [card_product,card_range]
  exact le_of_eq (by ring)

theorem assigned_band {q : ℤ} {x : ℝ} (hq : 0 < q) (hx : (q:ℝ) ≤ x) :
    ∃ i ∈ range (width x), central (scale i) q := by
  refine ⟨Nat.log 2 q.natAbs,mem_range.mpr (Nat.lt_succ_of_le ?_),?_⟩
  · apply Nat.le_log_of_pow_le (by decide : 1 < (2:ℕ))
    apply (Nat.pow_log_le_self 2 (Int.natAbs_ne_zero.mpr hq.ne')).trans
    apply Nat.le_floor
    rwa [← Int.cast_natCast,Int.natAbs_of_nonneg hq.le]
  have h := log_scale hq
  rw [← Int.cast_natCast,Int.natAbs_of_nonneg hq.le] at h
  exact h

theorem roughShell_mem {q : ℤ} {Q Z : ℝ} (hq : 0 < q) (h : central Q q)
    (hr : roughAt Z q) : q ∈ roughShell Q Z := by
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hq,?_⟩,h,hr⟩
  have hw := Nat.le_floor (show (q.natAbs:ℝ) ≤ 2*Q by
    rw [← Int.cast_natCast,Int.natAbs_of_nonneg hq.le]; exact h.2)
  omega

theorem roughShell_range {q : ℤ} {Q Z : ℝ} (h : q ∈ roughShell Q Z) :
    central Q q ∧ roughAt Z q := (mem_filter.mp h).2

theorem assigned_window {x t U W Z : ℝ} {s : ℤ × ℤ} (hx : 1 ≤ x) (ht : t ≤ 1)
    (hu : 2*U ≤ x) (hw : 2*W ≤ x) (hs : (s.1:ℝ) ≤ 2*U ∧ (s.2:ℝ) ≤ 2*W)
    (h : smallFactors x t Z s) :
    ∃ w ∈ windows x t U W, splitCover (smallShell (scale w.1))
      (roughShell (scale w.2.1) Z) (roughShell (scale w.2.2) Z) s := by
  obtain ⟨u,v,hu₀,hv₀,hD,q,r,hq,hr,h₁,h₂,hq',hr'⟩ := h
  have hq₁ : (q:ℝ) ≤ 2*U := by
    apply le_trans _ hs.1
    rw [← h₁,Int.cast_mul,Int.cast_natCast]
    exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast hu₀)
  have hr₁ : (r:ℝ) ≤ 2*W := by
    apply le_trans _ hs.2
    rw [← h₂,Int.cast_mul,Int.cast_natCast]
    exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast hv₀)
  let d := (u:ℤ)*v
  have hd : 0 < d := by unfold d; positivity
  have hd' : (d:ℝ) ≤ x^(t/16) := by simpa [d] using hD
  have hdx : (d:ℝ) ≤ x := hd'.trans
    ((Real.rpow_le_rpow_of_exponent_le hx (show t/16 ≤ 1 by linarith)).trans (Real.rpow_one x).le)
  obtain ⟨i,hi,hdi⟩ := assigned_band hd hdx
  obtain ⟨j,hj,hqj⟩ := assigned_band hq (hq₁.trans hu)
  obtain ⟨l,hl,hrl⟩ := assigned_band hr (hr₁.trans hw)
  refine ⟨(i,j,l),mem_filter.mpr ⟨mem_product.mpr ⟨hi,mem_product.mpr ⟨hj,hl⟩⟩,
    hdi.1.trans hd',hqj.1.trans hq₁,hrl.1.trans hr₁⟩,d,?_,u,v,rfl,
    q,roughShell_mem hq hqj hq',r,roughShell_mem hr hrl hr',h₁,h₂⟩
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hd,?_⟩,hdi.1⟩
  have hh := Nat.le_floor (show (d.natAbs:ℝ) ≤ 4*scale i by
    rw [← Int.cast_natCast,Int.natAbs_of_nonneg hd.le]; linarith [hdi.2,show (0:ℝ) < d by positivity])
  change d ≤ (⌊4*scale i⌋₊:ℤ)
  omega

theorem window_scales {x t U W N B : ℝ} {w : ShellIndex} (hx : 1 ≤ x) (ht : 0 < t)
    (hbig : 32768 ≤ x^t) (hu : 2*U ≤ x) (hw : 2*W ≤ x)
    (hn : x^t ≤ N) (hb : 1 ≤ B) (hbt : B ≤ x^(t/4))
    (h₁ : U^2*W ≤ x^(1-7*t)*N) (h₂ : N^6*U^7*W^8 ≤ x^(4-13*t))
    (h : w ∈ windows x t U W) :
    let D := scale w.1
    let Q := scale w.2.1
    let R := scale w.2.2
    1 ≤ Q ∧ 1 ≤ R ∧ Q ≤ x ∧ R ≤ x ∧ 1 ≤ D ∧ D ≤ x^(t/16) ∧
      D^2 ≤ N ∧ D*B^2 ≤ N ∧ Q^2*R ≤ x^(1-6*t)*N ∧ N^6*Q^7*R^8 ≤ x^(4-12*t) := by
  obtain ⟨hd,hq,hr⟩ := (mem_filter.mp h).2
  have one : ∀ i, 1 ≤ scale i := fun _ => one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have hx₀ : 0 < x := by linarith
  have hn₀ : 0 < N := by linarith
  have hu₀ : 0 < U := by linarith [one w.2.1]
  have hw₀ : 0 < W := by linarith [one w.2.2]
  have hq₀ := (zero_le_one.trans (one w.2.1))
  have hr₀ := (zero_le_one.trans (one w.2.2))
  have hd₀ := (zero_le_one.trans (one w.1))
  refine ⟨one _,one _,hq.trans hu,hr.trans hw,one _,hd,?_,?_,?_,?_⟩
  · apply le_trans (pow_le_pow_left₀ hd₀ hd 2)
    rw [← Real.rpow_mul_natCast hx₀.le]
    exact (Real.rpow_le_rpow_of_exponent_le hx (by norm_num; linarith : t/16*(2:ℕ) ≤ t)).trans hn
  · apply le_trans (mul_le_mul hd (pow_le_pow_left₀ (zero_le_one.trans hb) hbt 2)
      (sq_nonneg _) (by positivity))
    rw [← Real.rpow_mul_natCast hx₀.le,← Real.rpow_add hx₀]
    apply le_trans _ hn
    apply Real.rpow_le_rpow_of_exponent_le hx
    norm_num
    linarith
  · apply le_trans (mul_le_mul (pow_le_pow_left₀ hq₀ hq 2) hr hr₀ (by positivity))
    rw [show (2*U)^2*(2*W) = 8*(U^2*W) by ring]
    apply le_trans (mul_le_mul (show 8 ≤ x^t by linarith) h₁ (by positivity) (by positivity))
    rw [← mul_assoc,← Real.rpow_add hx₀]
    exact le_of_eq (by ring_nf)
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq₀ hq 7)
    (by positivity : 0 ≤ N^6)) (pow_le_pow_left₀ hr₀ hr 8) (by positivity) (by positivity))
  rw [show N^6*(2*U)^7*(2*W)^8 = 32768*(N^6*U^7*W^8) by ring]
  apply le_trans (mul_le_mul hbig h₂ (by positivity) (by positivity))
  rw [← Real.rpow_add hx₀]
  exact le_of_eq (by ring_nf)

theorem sum_by_filters {A B : Type*} (S : Finset A) (J : Finset B)
    (p : B → A → Prop) [∀ j, DecidablePred (p j)] (f : A → ℝ)
    (hf : ∀ s, 0 ≤ f s) (hc : ∀ s ∈ S, ∃ j ∈ J, p j s) :
    ∑ s ∈ S, f s ≤ ∑ j ∈ J, ∑ s ∈ S.filter (p j), f s := by
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro s h
  obtain ⟨j,hj,hp⟩ := hc s h
  have hh : ∀ i ∈ J, 0 ≤ if p i s then f s else 0 := by
    intro i _
    split
    · exact hf _
    exact le_rfl
  simpa only [hp,ite_true] using single_le_sum hh hj

theorem window_product {Q R Z : ℝ} {y : ℤ}
    (h : y ∈ productSet (roughShell Q Z) (roughShell R Z)) : roughAt Z y := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp h
  obtain ⟨hq,hr⟩ := mem_product.mp hz
  exact rough_mul (roughShell_range hq).2 (roughShell_range hr).2

-- Signed dispersion for all small extracted factors at once. Only
-- the undivided sizes U and W occur in the exponent conditions.
set_option maxHeartbeats 1200000 in
theorem small_bound {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) {a : ℤ} (ha : a ≠ 0)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      ∀ {M N U W Z E B : ℝ} {L : ℕ} {T X : Finset ℤ} {S : Finset (ℤ × ℤ)}
        {α β : ℤ → ℂ},
      2*U ≤ x → 2*W ≤ x → x^t ≤ N → N ≤ x → 1 ≤ M → x ≤ 8*(M*N) → M*N ≤ 8*x →
      (∀ n ∈ X, central N n) → (∀ m ∈ T, central M m) →
      (∀ s ∈ S, (s.1:ℝ) ≤ 2*U ∧ (s.2:ℝ) ≤ 2*W) →
      (∀ s ∈ S, smallFactors x t Z s) →
      (∀ n ∈ X, ‖α n‖ ≤ (n.natAbs.divisors.card:ℝ)^k) →
      (∀ m ∈ T, ‖β m‖ ≤ (m.natAbs.divisors.card:ℝ)^k) →
      U^2*W ≤ x^(1-7*t)*N → N^6*U^7*W^8 ≤ x^(4-13*t) →
      1 ≤ B → B ≤ x^(t/4) → B^2 ≤ (L:ℝ) → (L:ℝ) < Z → (∀ n ∈ X, roughAt Z n) →
      0 ≤ E → (L:ℝ)^2*E*B ≤ N →
      Rotation.spread (⌊2*N⌋₊+1) L (Recovery.extend (natural X) (fun n => α n)) E →
      ∑ s ∈ S, discCost a T X α β (s.1*s.2) ≤
        (width x:ℝ)^3*Real.sqrt (C*(major k x)^6*(M*N)^2/B) := by
  classical
  obtain ⟨C,F,hC,hF,h⟩ := split_bound ht ha (shape_saving ht ht' ha) hk
  refine ⟨8*(C+4419+114*F),by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop ht).eventually (eventually_ge_atTop 32768)] with x h hx hbig
  intro M N U W Z E B L T X S α β hu hw hn hn' hm hmn hmn' hX hT hs hfac hα hβ h₁ h₂
    hb hbt hl hz hrX he hes hspread
  have hn₁ : 1 ≤ N := by linarith
  have hl₀ : 0 < L := by
    exact_mod_cast (show (0:ℝ) < L from lt_of_lt_of_le (by positivity) hl)
  let G := fun w : ShellIndex => splitCover (smallShell (scale w.1))
    (roughShell (scale w.2.1) Z) (roughShell (scale w.2.2) Z)
  let K := 8*(C+4419+114*F)*(major k x)^6*(M*N)^2/B
  have hh : ∀ s ∈ S, ∃ w ∈ windows x t U W, G w s :=
    fun _ hs' => assigned_window hx ht' hu hw (hs _ hs') (hfac _ hs')
  apply le_trans (sum_by_filters S (windows x t U W) G
    (fun s => discCost a T X α β (s.1*s.2)) (fun _ => discCost_nonneg _ _ _ _ _ _) hh)
  apply le_trans (b := ∑ _w ∈ windows x t U W, Real.sqrt K)
  · apply sum_le_sum
    intro w hw'
    obtain ⟨hq,hr,hq',hr',hd,hd',hdn,hdb,h₃,h₄⟩ :=
      window_scales hx ht hbig hu hw hn hb hbt h₁ h₂ hw'
    have hj : smallShell (scale w.1) ⊆ positives (4*scale w.1) := filter_subset _ _
    have hj' : ∀ d ∈ smallShell (scale w.1), scale w.1 ≤ (d:ℝ) :=
      fun _ h => (mem_filter.mp h).2
    have hi : ∀ q ∈ roughShell (scale w.2.1) Z, central (scale w.2.1) q :=
      fun _ h => (roughShell_range h).1
    have hv : ∀ r ∈ roughShell (scale w.2.2) Z, central (scale w.2.2) r :=
      fun _ h => (roughShell_range h).1
    have hg := h (S := S.filter (G w)) (β := β) hq hn₁ hr hq' hn' hr' hm hmn hmn'
      (by linarith) hj hj' hi hv hX hT (fun _ h => (mem_filter.mp h).2)
      hα (Or.inl ⟨hd',h₃,h₄⟩) hl₀ hz hrX (fun _ h => window_product h) he hspread
    have hd₀ : 0 < scale w.1 := by linarith
    have hcap : Rotation.capacity (2*(k+1)) L ⌊4*scale w.1⌋₊ ≤ 16*N := by
      apply le_trans (min_le_left _ _)
      apply (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity : 0 ≤ 4*scale w.1)) 2).trans
      nlinarith
    have hk' := square_remove hC.le hF.le hx hm hn₁ hn' hq hr hq' hr' hmn hmn'
      hd₀ hcap hb hbt hdb (hl.trans hz.le) he hl hes hj hT hβ hg
    exact Real.le_sqrt_of_sq_le hk'
  rw [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  exact_mod_cast width_card x t U W

-- The d = 1 case of the usual Siegel-Walfisz input suffices.
def unitErrors (X : Finset ℤ) (α : ℤ → ℂ) (L : ℕ) (E : ℝ) :=
  ∀ q ∈ Icc 1 L, ∀ b : ℤ, Nat.Coprime q b.natAbs →
    ‖∑ n ∈ X, α n*((if (q:ℤ) ∣ n-b then (1:ℂ) else 0)-
      (if IsCoprime n (q:ℤ) then (1:ℂ)/(q.totient:ℂ) else 0))‖ ≤ E

theorem natural_table {X : Finset ℤ} {H : ℕ} (hp : ∀ n ∈ X, 0 < n)
    (hh : ∀ n ∈ X, n.natAbs ≤ H) (α : ℤ → ℂ) {q : ℕ} [NeZero q] (r : (ZMod q)ˣ) :
    Rotation.table (H+1) (Recovery.extend (natural X) (fun n => α n)) r.val =
      ∑ n ∈ X, α n*(if (q:ℤ) ∣ n-(r.val.val:ℤ) then (1:ℂ) else 0) := by
  have hs : natural X ⊆ range (H+1) := fun _ h =>
    mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp (natural_subset hp hh h)).2)
  unfold Rotation.table
  have he : (∑ n ∈ natural X, if (n:ZMod q) = r.val then
      Recovery.extend (natural X) (fun m => α m) n else 0) =
      ∑ n ∈ range (H+1), if (n:ZMod q) = r.val then
        Recovery.extend (natural X) (fun m => α m) n else 0 := by
    apply sum_subset hs
    intro n _ h
    simp [Recovery.extend,h]
  rw [← he,sum_natural hp]
  apply sum_congr rfl
  intro n h
  have heq : (q:ℤ) ∣ n-(r.val.val:ℤ) ↔ (n.natAbs:ZMod q) = r.val := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub,Int.cast_natCast,ZMod.natCast_zmod_val,
      ← Int.cast_natCast n.natAbs,Int.natAbs_of_nonneg (hp n h).le,eq_comm]
  rw [Recovery.extend,ite_eq_left (show n.natAbs ∈ natural X from mem_image_of_mem Int.natAbs h),
    Int.natAbs_of_nonneg (hp n h).le]
  by_cases hd : (q:ℤ) ∣ n-(r.val.val:ℤ)
  · rw [ite_eq_left (heq.mp hd),ite_eq_left hd,mul_one]
  rw [ite_eq_right (fun he => hd (heq.mpr he)),ite_eq_right hd,mul_zero]

theorem unit_spread {X : Finset ℤ} {N E : ℝ} {L : ℕ} {α : ℤ → ℂ}
    (hn : 0 < N) (hx : ∀ n ∈ X, central N n) (hs : unitErrors X α L E) :
    Rotation.spread (⌊2*N⌋₊+1) L (Recovery.extend (natural X) (fun n => α n)) (2*E) := by
  intro q hq r s
  let _ : NeZero q := ⟨(show 0 < q from (mem_Icc.mp hq).1).ne'⟩
  let v := ∑ n ∈ X, α n*(if IsCoprime n (q:ℤ) then (1:ℂ)/(q.totient:ℂ) else 0)
  let f := fun u : (ZMod q)ˣ =>
    Rotation.table (⌊2*N⌋₊+1) (Recovery.extend (natural X) (fun n => α n)) u.val
  have hv : ∀ u, ‖f u-v‖ ≤ E := by
    intro u
    have h := hs q hq ((u.val.val:ℕ):ℤ)
      (by simpa only [Int.natAbs_natCast] using (ZMod.val_coe_unit_coprime u).symm)
    unfold f v
    rw [natural_table (fun _ h => (central_natAbs hn (hx _ h)).1)
      (fun _ h => Nat.le_floor (central_natAbs hn (hx _ h)).2)]
    simpa only [mul_sub,sum_sub_distrib] using h
  change ‖f r-f s‖ ≤ 2*E
  rw [show f r-f s = (f r-v)-(f s-v) by ring]
  exact ((norm_sub_le _ _).trans (add_le_add (hv _) (hv _))).trans_eq (by ring)

end Physical
end SmallRow
end FactorRow
end MaynardReduction

namespace MaynardReduction
namespace FactorRow
namespace SmallRow
namespace Physical
namespace SmoothTail
open Finset Real Filter Recovery

-- A large smooth part forces either many distinct prime factors or
-- one large power of a small prime. Only one power per prime is used.
noncomputable def powerGate (T : ℝ) (p : ℕ) := p^(Nat.clog p ⌈T⌉₊)

def exceptional (Z K : ℝ) (n : ℕ) :=
  K < tau n ∨ ∃ p ∈ Icc 2 ⌊Z⌋₊, powerGate (Z*K) p ∣ n

theorem gate_ge {p : ℕ} (hp : 1 < p) (T : ℝ) : T ≤ (powerGate T p:ℝ) :=
  (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_pow_clog hp _))

theorem rough_power_product {Z : ℝ} {P : Finset ℕ} (h : ∀ p ∈ P, p.Prime ∧ Z ≤ (p:ℝ))
    (f : ℕ → ℕ) : roughAt Z (∏ p ∈ P, (p:ℤ)^f p) := by
  induction P using Finset.induction_on with
  | empty =>
    rw [prod_empty]
    intro e he hed
    have h₁ := Int.natAbs_dvd_natAbs.mpr hed
    simp at h₁
    omega
  | @insert p P hp ih =>
    obtain ⟨hp₁,hp₂⟩ := h p (mem_insert_self _ _)
    have hr : roughAt Z p := by
      intro e he he'
      have hh := Int.natCast_dvd_natCast.mp he'
      rwa [(hp₁.eq_one_or_self_of_dvd _ hh).resolve_left (by omega)]
    have hpow : ∀ k : ℕ, roughAt Z ((p:ℤ)^k) := by
      intro k
      induction k with
      | zero =>
        rw [pow_zero]
        intro e he hed
        have h₁ := Int.natAbs_dvd_natAbs.mpr hed
        simp at h₁
        omega
      | succ k hk =>
        rw [pow_succ]
        exact rough_mul hk hr
    rw [prod_insert hp]
    exact rough_mul (hpow _) (ih (fun _ hq => h _ (mem_insert_of_mem hq)))

theorem split_safe {n : ℕ} {Z K U : ℝ} (hn : 0 < n)
    (hz : 1 ≤ Z) (hk : 1 ≤ K) (hu : (Z*K)^Nat.log 2 ⌊K⌋₊ ≤ U)
    (h : ¬ exceptional Z K n) :
    ∃ d q : ℕ, 0 < d ∧ 0 < q ∧ d*q = n ∧ (d:ℝ) ≤ U ∧ roughAt Z q := by
  have h₀ : tau n ≤ K := le_of_not_gt fun h' => h (.inl h')
  let P := n.primeFactors.filter fun p : ℕ => (p:ℝ) < Z
  let R := n.primeFactors.filter fun p : ℕ => ¬ (p:ℝ) < Z
  let d := ∏ p ∈ P, p^n.factorization p
  let q := ∏ p ∈ R, p^n.factorization p
  have hdq : d*q = n := by
    unfold d q P R
    rw [prod_filter_mul_prod_filter_not,← Nat.prod_primeFactors_pow_factorization hn.ne']
  have hp : ∀ p ∈ P, (p:ℝ)^n.factorization p ≤ Z*K := by
    intro p hpp
    obtain ⟨hpp',hpz⟩ := mem_filter.mp hpp
    have hprime := Nat.prime_of_mem_primeFactors hpp'
    by_contra! hh
    have hexp : Nat.clog p ⌈Z*K⌉₊ ≤ n.factorization p := by
      rw [Nat.clog_le_iff_le_pow hprime.one_lt]
      exact Nat.ceil_le.mpr (by rw [Nat.cast_pow]; exact hh.le)
    exact h (.inr ⟨p,mem_Icc.mpr ⟨hprime.two_le,Nat.le_floor hpz.le⟩,
      (hprime.pow_dvd_iff_le_factorization hn.ne').mpr hexp⟩)
  have hcard : P.card ≤ Nat.log 2 ⌊K⌋₊ := by
    apply Nat.le_log_of_pow_le (by decide : 1 < (2:ℕ))
    exact (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (card_le_card
      (show P ⊆ n.primeFactors from filter_subset _ _))).trans
        ((divisor_lower hn).trans (Nat.le_floor h₀))
  have hd : (d:ℝ) ≤ U := by
    unfold d
    rw [Nat.cast_prod]
    simp only [Nat.cast_pow]
    apply le_trans (b := ∏ _p ∈ P, Z*K)
    · exact Finset.prod_le_prod₀ (fun _ _ => by positivity) hp
    rw [prod_const]
    exact (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hz hk) hcard).trans hu
  have hqr : roughAt Z q := by
    unfold q
    rw [Nat.cast_prod]
    simp only [Nat.cast_pow]
    apply rough_power_product
    intro p hpr
    exact ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp hpr).1,
      le_of_not_gt (mem_filter.mp hpr).2⟩
  exact ⟨d,q,Nat.pos_of_ne_zero (left_ne_zero_of_mul (hdq.trans_ne hn.ne')),
    Nat.pos_of_ne_zero (right_ne_zero_of_mul (hdq.trans_ne hn.ne')),hdq,hd,hqr⟩

theorem safe_pair {s : ℕ × ℕ} {Z K x t : ℝ} (hx : 0 < x)
    (hp : 0 < s.1 ∧ 0 < s.2) (hz : 1 ≤ Z) (hk : 1 ≤ K)
    (hu : (Z*K)^Nat.log 2 ⌊K⌋₊ ≤ x^(t/32))
    (h : ¬ (exceptional Z K s.1 ∨ exceptional Z K s.2)) :
    smallFactors x t Z ((s.1:ℤ),(s.2:ℤ)) := by
  obtain ⟨u,q,hu₁,hq₁,h₁,hu₂,hq₂⟩ := split_safe hp.1 hz hk hu (fun h' => h (.inl h'))
  obtain ⟨v,r,hv₁,hr₁,h₂,hv₂,hr₂⟩ := split_safe hp.2 hz hk hu (fun h' => h (.inr h'))
  refine ⟨u,v,hu₁,hv₁,?_,q,r,by positivity,by positivity,
     by change (u:ℤ)*(q:ℤ) = (s.1:ℤ); exact_mod_cast h₁,
     by change (v:ℤ)*(r:ℤ) = (s.2:ℤ); exact_mod_cast h₂,hq₂,hr₂⟩
  apply (mul_le_mul hu₂ hv₂ (by positivity) (by positivity)).trans
  rw [← Real.rpow_add hx]
  exact le_of_eq (by ring_nf)

noncomputable def rare (Z K : ℝ) (H : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 H).filter (exceptional Z K)

theorem rare_mass {Z K : ℝ} (hz : 1 ≤ Z) (hk : 1 ≤ K) (H : ℕ) :
    ∑ n ∈ rare Z K H, wt 0 n ≤ 2*logs 1 H/K := by
  classical
  let S := rare Z K H
  let V := fun n => ∃ p ∈ Icc 2 ⌊Z⌋₊, powerGate (Z*K) p ∣ n
  have h₀ : S ⊆ Icc 1 H := filter_subset _ _
  have hk₀ : 0 < K := by linarith
  have hz₀ : 0 < Z := by linarith
  have hp := logs_nonneg 1 H
  have hg : ∑ n ∈ S.filter V, wt 0 n ≤ logs 1 H/K := by
    apply le_trans (sum_by_filters (S.filter V) (Icc 2 ⌊Z⌋₊)
      (fun p n => powerGate (Z*K) p ∣ n) (wt 0) (wt_nonneg _) (fun _ h => (mem_filter.mp h).2))
    have hS : S.filter V ⊆ Icc 1 H := (filter_subset _ _).trans h₀
    apply le_trans (b := ∑ _p ∈ Icc 2 ⌊Z⌋₊, (1/(Z*K))*logs 1 H)
    · apply sum_le_sum
      intro p h
      have h₂ : 1 < p := (mem_Icc.mp h).1
      have hge := gate_ge h₂ (Z*K)
      have hp₀ : 0 < powerGate (Z*K) p := by
        exact_mod_cast (show (0:ℝ) < powerGate (Z*K) p from lt_of_lt_of_le (by positivity) hge)
      apply (sum_multiples hS hp₀ 0).trans
      unfold wt
      rw [pow_zero]
      exact mul_le_mul (div_le_div_of_nonneg_left zero_le_one (by positivity) hge)
        (logs_mono _ (by decide)) (logs_nonneg _ _) (by positivity)
    rw [sum_const,nsmul_eq_mul]
    have hcard : ((Icc 2 ⌊Z⌋₊).card:ℝ) ≤ Z := by
      apply le_trans _ (Nat.floor_le hz₀.le)
      rw [Nat.cast_le,Nat.card_Icc]
      omega
    exact (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ 1/(Z*K)*logs 1 H)).trans_eq
      (by field_simp)
  have ht : ∑ n ∈ S.filter (fun n => ¬ V n), wt 0 n ≤ logs 1 H/K := by
    rw [le_div_iff₀ hk₀,sum_mul]
    apply le_trans _ (sum_wt ((filter_subset (fun n => ¬ V n) S).trans h₀) 1)
    apply sum_le_sum
    intro n h
    obtain ⟨hn,hn'⟩ := mem_filter.mp h
    have hτ : K < tau n := ((mem_filter.mp hn).2 : exceptional Z K n).resolve_right hn'
    unfold wt
    rw [pow_zero,pow_one,div_mul_eq_mul_div,one_mul]
    exact div_le_div_of_nonneg_right hτ.le (by positivity)
  rw [← sum_filter_add_sum_filter_not _ V]
  exact (add_le_add hg ht).trans_eq (by ring)

theorem pair_mass {S : Finset (ℕ × ℕ)} {H : ℕ} (h : S ⊆ Icc 1 H ×ˢ Icc 1 H)
    (j : ℕ) : ∑ s ∈ S, wt j (s.1*s.2) ≤ logs j H ^ 2 := by
  apply le_trans (b := ∑ s ∈ Icc 1 H ×ˢ Icc 1 H, wt j s.1*wt j s.2)
  · apply le_trans _ (sum_le_sum_of_subset_of_nonneg h
      (fun _ _ _ => mul_nonneg (wt_nonneg _ _) (wt_nonneg _ _)))
    apply sum_le_sum
    intro s _
    unfold wt
    rw [div_mul_div_comm,Nat.cast_mul,← mul_pow]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (tau_nonneg _) (tau_mul _ _) _) (by positivity)
  rw [sum_product,← sum_mul_sum]
  exact mul_le_mul (sum_wt (Subset.rfl) j) (sum_wt (Subset.rfl) j)
    (sum_nonneg fun _ _ => wt_nonneg _ _) (logs_nonneg _ _) |>.trans_eq (sq _).symm

theorem rare_pairs {Z K : ℝ} {S : Finset (ℕ × ℕ)} {H : ℕ}
    (hz : 1 ≤ Z) (hk : 1 ≤ K) (h : S ⊆ Icc 1 H ×ˢ Icc 1 H)
    (he : ∀ s ∈ S, exceptional Z K s.1 ∨ exceptional Z K s.2) :
    ∑ s ∈ S, 1/((s.1*s.2:ℕ):ℝ) ≤ 4*logs 1 H^2/K := by
  classical
  let P := fun s : ℕ × ℕ => exceptional Z K s.1
  let V := Icc 1 H
  let U := rare Z K H
  have h₁ : S.filter P ⊆ U ×ˢ V := by
    intro s hs
    obtain ⟨hm,he'⟩ := mem_filter.mp hs
    obtain ⟨hu,hv⟩ := mem_product.mp (h hm)
    exact mem_product.mpr ⟨mem_filter.mpr ⟨hu,he'⟩,hv⟩
  have h₂ : S.filter (fun s => ¬ P s) ⊆ V ×ˢ U := by
    intro s hs
    obtain ⟨hm,he'⟩ := mem_filter.mp hs
    obtain ⟨hu,hv⟩ := mem_product.mp (h hm)
    exact mem_product.mpr ⟨hu,mem_filter.mpr ⟨hv,(he s hm).resolve_left he'⟩⟩
  have h₃ := rare_mass hz hk H
  have h₄ : ∑ n ∈ V, wt 0 n ≤ logs 1 H :=
    (sum_wt (Subset.rfl) 0).trans (logs_mono _ (by decide))
  have hp : 0 ≤ ∑ n ∈ V, wt 0 n := sum_nonneg fun _ _ => wt_nonneg _ _
  have hq : 0 ≤ 2*logs 1 H/K := (sum_nonneg fun _ _ => wt_nonneg _ _).trans h₃
  have h₅ := mul_le_mul h₃ h₄ hp hq
  have hcost : ∀ s : ℕ × ℕ, 1/((s.1*s.2:ℕ):ℝ) = wt 0 s.1*wt 0 s.2 := by
    intro s
    simp only [wt,pow_zero,div_mul_div_comm,Nat.cast_mul,one_mul]
  simp_rw [hcost]
  rw [← sum_filter_add_sum_filter_not _ P]
  apply le_trans (b := (∑ s ∈ U ×ˢ V, wt 0 s.1*wt 0 s.2)+
    (∑ s ∈ V ×ˢ U, wt 0 s.1*wt 0 s.2))
  · exact add_le_add (sum_le_sum_of_subset_of_nonneg h₁
      (fun _ _ _ => mul_nonneg (wt_nonneg _ _) (wt_nonneg _ _)))
      (sum_le_sum_of_subset_of_nonneg h₂
        (fun _ _ _ => mul_nonneg (wt_nonneg _ _) (wt_nonneg _ _)))
  rw [sum_product,sum_product,← sum_mul_sum,← sum_mul_sum,mul_comm (∑ n ∈ V, wt 0 n)]
  exact (add_le_add h₅ h₅).trans_eq (by ring)

-- Compressing m,n to v = mn costs one divisor function. Neither
-- the number of moduli sharing a product nor its shifted divisors
-- are bounded pointwise by a power of x.
noncomputable def valid (a : ℤ) (H : ℕ) : Finset ℕ :=
  (Icc 1 H).filter fun v : ℕ => 0 < (v:ℤ)-a ∧ (v:ℤ)-a ≤ (H:ℤ)

def shift (a : ℤ) (v : ℕ) := ((v:ℤ)-a).natAbs

theorem shift_prop {a : ℤ} {H v : ℕ} (h : v ∈ valid a H) :
    0 < v ∧ v ≤ H ∧ 0 < shift a v ∧ shift a v ≤ H := by
  obtain ⟨hv,h₁,h₂⟩ := mem_filter.mp h
  obtain ⟨hv₁,hv₂⟩ := mem_Icc.mp hv
  unfold shift
  omega

theorem shift_injective (a : ℤ) (H : ℕ) : Set.InjOn (shift a) (valid a H) := by
  intro v hv w hw he
  have h₁ := (mem_filter.mp hv).2
  have h₂ := (mem_filter.mp hw).2
  unfold shift at he
  omega

noncomputable def hits (a : ℤ) (H q : ℕ) := (valid a H).filter fun v => q ∣ shift a v
noncomputable def massAt (a : ℤ) (H q j : ℕ) := ∑ v ∈ hits a H q, tau v^j

theorem bound_product {T X : Finset ℤ} {a : ℤ} {H k : ℕ} (h : ShiftBox a T X H)
    {α β : ℤ → ℂ} (hα : ∀ n ∈ X, ‖α n‖ ≤ tau n.natAbs^k)
    (hβ : ∀ m ∈ T, ‖β m‖ ≤ tau m.natAbs^k) (g : ℕ → ℝ) (hg : ∀ v, 0 ≤ g v) :
    ∑ m ∈ T, ∑ n ∈ X, ‖α n‖*‖β m‖*g (m*n).natAbs ≤
      ∑ v ∈ valid a H, tau v^(2*k+1)*g v := by
  let f := fun z : ℤ × ℤ => (z.1*z.2).natAbs
  have hmap : ∀ z ∈ T ×ˢ X, f z ∈ valid a H := by
    intro z hz
    obtain ⟨hm,hn⟩ := mem_product.mp hz
    obtain ⟨hp,hq,hr,hs⟩ := h.range _ hm _ hn
    unfold valid f
    rw [mem_filter,mem_Icc]
    omega
  rw [← sum_product',← sum_fiberwise_of_maps_to (s := T ×ˢ X) (t := valid a H) (g := f) hmap]
  apply sum_le_sum
  intro v hv
  let F := (T ×ˢ X).filter fun z => f z = v
  have hv₀ := (shift_prop hv).1
  have hf : ∀ z ∈ F, 0 < z.2 ∧ z.2.natAbs ∣ v ∧ z.1.natAbs ∣ v ∧
      z.1*z.2 = (v:ℤ) := by
    intro z hz
    obtain ⟨hz',he⟩ := mem_filter.mp hz
    obtain ⟨hm,hn⟩ := mem_product.mp hz'
    have hp := (h.range _ hm _ hn).1
    rw [← he]
    exact ⟨h.pos _ hn,Int.natAbs_dvd_natAbs.mpr (dvd_mul_left _ _),
      Int.natAbs_dvd_natAbs.mpr (dvd_mul_right _ _),(Int.natAbs_of_nonneg hp.le).symm⟩
  have hcard : F.card ≤ v.divisors.card := by
    apply card_le_card_of_injOn (fun z => z.2.natAbs)
    · exact fun z hz => Nat.mem_divisors.mpr ⟨(hf z hz).2.1,hv₀.ne'⟩
    intro z hz w hw he
    obtain ⟨hz₁,_,_,hz₂⟩ := hf z hz
    obtain ⟨hw₁,_,_,hw₂⟩ := hf w hw
    change z.2.natAbs = w.2.natAbs at he
    have h₂ : z.2 = w.2 := by omega
    rw [← h₂] at hw₂
    exact Prod.ext (mul_right_cancel₀ hz₁.ne' (hz₂.trans hw₂.symm)) h₂
  have hτ (b : ℕ) (hb : b ∣ v) : tau b^k ≤ tau v^k := by
    apply pow_le_pow_left₀ (tau_nonneg _)
    exact Nat.cast_le.mpr (card_le_card fun _ h' =>
      Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors h').trans hb,hv₀.ne'⟩)
  have hp := tau_nonneg v
  apply le_trans (b := ∑ _z ∈ F, (tau v^k*tau v^k)*g v)
  · apply sum_le_sum
    intro z hz
    obtain ⟨hm,hn⟩ := mem_product.mp (mem_filter.mp hz).1
    obtain ⟨_,hd,he,_⟩ := hf _ hz
    change ‖α z.2‖*‖β z.1‖*g (f z) ≤ _
    rw [(mem_filter.mp hz).2]
    exact mul_le_mul_of_nonneg_right (mul_le_mul ((hα _ hn).trans (hτ _ hd))
      ((hβ _ hm).trans (hτ _ he)) (norm_nonneg _) (by positivity)) (hg _)
  rw [sum_const,nsmul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_right (show (F.card:ℝ) ≤ tau v from Nat.cast_le.mpr hcard)
    (mul_nonneg (by positivity) (hg _)))
  rw [pow_succ',mul_comm 2 k,pow_mul,sq]
  exact le_of_eq (by ring)

theorem disc_bound {T X : Finset ℤ} {a : ℤ} {H k q : ℕ} (h : ShiftBox a T X H)
    {α β : ℤ → ℂ} (hα : ∀ n ∈ X, ‖α n‖ ≤ tau n.natAbs^k)
    (hβ : ∀ m ∈ T, ‖β m‖ ≤ tau m.natAbs^k) (hq : 0 < q) :
    discCost a T X α β q ≤
      massAt a H q (2*k+1)+H*logs (2*k+1) H*(tau q/q) := by
  let g := fun v : ℕ => (if q ∣ shift a v then (1:ℝ) else 0)+1/(q.totient:ℝ)
  have hg : ∀ v, 0 ≤ g v := by intro v; unfold g; split <;> positivity
  have hpos : 0 ≤ massAt a H q (2*k+1) :=
    sum_nonneg fun _ _ => pow_nonneg (tau_nonneg _) _
  have hp := logs_nonneg (2*k+1) H
  have ht := tau_nonneg q
  unfold discCost
  split
  · apply le_trans (b := ∑ m ∈ T, ∑ n ∈ X, ‖α n‖*‖β m‖*g (m*n).natAbs)
    · apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro m hm
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro n hn
      rw [norm_mul,norm_mul,Int.natAbs_natCast]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (norm_sub_le _ _).trans
      change _ ≤ (if q ∣ ((↑(m*n).natAbs:ℤ)-a).natAbs then (1:ℝ) else 0)+1/(q.totient:ℝ)
      rw [Int.natAbs_of_nonneg (h.range _ hm _ hn).1.le]
      have he : (q:ℤ) ∣ m*n-a ↔ q ∣ (m*n-a).natAbs := by
        rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
      apply add_le_add
      · by_cases hd : (q:ℤ) ∣ m*n-a
        · simp only [ite_eq_left hd,ite_eq_left (he.mp hd),norm_one,le_rfl]
        simp only [ite_eq_right hd,ite_eq_right (fun hh => hd (he.mpr hh)),norm_zero,le_rfl]
      split
      · simp only [norm_div,norm_one,Complex.norm_natCast,le_refl]
      rw [norm_zero]
      positivity
    apply (bound_product h hα hβ g hg).trans
    unfold g
    simp only [mul_add,mul_ite,mul_one,mul_zero,sum_add_distrib,← sum_filter,← sum_mul]
    apply add_le_add le_rfl
    have hsub : valid a H ⊆ Icc 1 H := filter_subset _ _
    have h₁ : ∑ v ∈ valid a H, tau v^(2*k+1) ≤ H*logs (2*k+1) H :=
      (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => pow_nonneg (tau_nonneg _) _)).trans
        (tau_moment _ _)
    have h₂ : 1/(q.totient:ℝ) ≤ tau q/q := by
      have hφ := Nat.totient_pos.mpr hq
      rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
      exact totient_lower hq
    exact mul_le_mul h₁ h₂ (by positivity) (by positivity)
  positivity

theorem hit_card (a : ℤ) (H : ℕ) {q : ℕ} (_hq : 0 < q) :
    (q:ℝ)*(hits a H q).card ≤ H := by
  let f := fun v => shift a v / q
  have hf : ∀ v ∈ hits a H q, q*f v = shift a v :=
    fun _ h => Nat.mul_div_cancel' (mem_filter.mp h).2
  have hc : (hits a H q).card ≤ (Icc 1 (H/q)).card := by
    apply card_le_card_of_injOn f
    · intro v h
      obtain ⟨_,_,hv,hv'⟩ := shift_prop (a := a) (H := H) (v := v) (mem_filter.mp h).1
      have hp : f v ≠ 0 := by
        intro h₀
        have he := hf v h
        rw [h₀,mul_zero] at he
        exact hv.ne' he.symm
      exact mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hp,Nat.div_le_div_right hv'⟩
    intro v hv u hu he
    exact shift_injective _ _ (mem_filter.mp hv).1 (mem_filter.mp hu).1
      ((hf _ hv).symm.trans ((congrArg (q*·) he).trans (hf _ hu)))
  have hc' : (hits a H q).card ≤ H/q := by simpa only [Nat.card_Icc,Nat.add_sub_cancel] using hc
  exact_mod_cast (Nat.mul_le_mul_left q hc').trans (Nat.mul_div_le H q)

theorem mass_square (a : ℤ) (H j : ℕ) {q : ℕ} (hq : 0 < q) :
    (q:ℝ)*(massAt a H q j)^2 ≤ H*∑ v ∈ hits a H q, tau v^(2*j) := by
  have hcs := sum_mul_sq_le_sq_mul_sq (hits a H q) (fun _ => (1:ℝ)) (fun v => tau v^j)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,← pow_mul,mul_comm j 2] at hcs
  apply le_trans (mul_le_mul_of_nonneg_left hcs (by positivity : (0:ℝ) ≤ q))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hit_card a H hq)
    (sum_nonneg fun _ _ => pow_nonneg (tau_nonneg _) _)

theorem pair_energy (a : ℤ) (H : ℕ) {j : ℕ} (hj : 1 ≤ j) (S : Finset (ℕ × ℕ)) :
    ∑ s ∈ S, ∑ v ∈ hits a H (s.1*s.2), tau v^(2*j) ≤ 2*H*logs (4*j) H := by
  have hg : (valid a H).image (shift a) ⊆ Icc 1 H := by
    intro n h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    exact mem_Icc.mpr (shift_prop hv).2.2
  have h₁ : ∑ v ∈ valid a H, tau v^(4*j) ≤ H*logs (4*j) H :=
    (sum_le_sum_of_subset_of_nonneg (show valid a H ⊆ Icc 1 H from filter_subset _ _)
      (fun _ _ _ => pow_nonneg (tau_nonneg _) _)).trans (tau_moment _ _)
  have h₂ : ∑ v ∈ valid a H, tau (shift a v)^(4*j) ≤ H*logs (4*j) H := by
    rw [← sum_image (f := fun v : ℕ => tau v^(4*j)) (shift_injective a H)]
    exact (sum_le_sum_of_subset_of_nonneg hg (fun _ _ _ => pow_nonneg (tau_nonneg _) _)).trans
      (tau_moment _ _)
  simp only [hits,sum_filter]
  rw [sum_comm]
  apply le_trans _ ((add_le_add h₁ h₂).trans_eq (by ring : _ = 2*H*logs (4*j) H))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro v hv
  let r := shift a v
  have hr : 0 < r := (shift_prop hv).2.2.1
  have hsub : S.filter (fun s => s.1*s.2 ∣ r) ⊆ r.divisors ×ˢ r.divisors := by
    intro s hs
    have h := (mem_filter.mp hs).2
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_trans (dvd_mul_right _ _) h,hr.ne'⟩,
      Nat.mem_divisors.mpr ⟨dvd_trans (dvd_mul_left _ _) h,hr.ne'⟩⟩
  have hvr := tau_nonneg v
  have hrr := tau_one hr
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hcard : ((S.filter fun s => s.1*s.2 ∣ r).card:ℝ) ≤ tau r^2 := by
    unfold tau
    rw [sq,← Nat.cast_mul,← card_product]
    exact Nat.cast_le.mpr (card_le_card hsub)
  apply (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ tau v^(2*j))).trans
  apply le_trans (b := tau r^(2*j)*tau v^(2*j))
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hrr (by omega)) (by positivity)
  have h₀ := sq_nonneg (tau r^(2*j)-tau v^(2*j))
  have he : 4*j = 2*j*2 := by omega
  rw [he,pow_mul (tau v) (2*j) 2,pow_mul (tau (shift a v)) (2*j) 2]
  change tau r^(2*j)*tau v^(2*j) ≤ (tau v^(2*j))^2 + (tau r^(2*j))^2
  nlinarith

theorem disc_square {a : ℤ} {T X : Finset ℤ} {H k q : ℕ}
    (h : ShiftBox a T X H) {α β : ℤ → ℂ}
    (hα : ∀ n ∈ X, ‖α n‖ ≤ tau n.natAbs^k)
    (hβ : ∀ m ∈ T, ‖β m‖ ≤ tau m.natAbs^k) (hq : 0 < q) :
    (q:ℝ)*(discCost a T X α β q)^2 ≤
      2*H*(∑ v ∈ hits a H q, tau v^(2*(2*k+1)))+
        2*(H*logs (2*k+1) H)^2 * wt 2 q := by
  let A := massAt a H q (2*k+1)
  let B := H*logs (2*k+1) H*(tau q/q)
  have h₁ : discCost a T X α β q ≤ A+B := disc_bound h hα hβ hq
  have h₂ : (A+B)^2 ≤ 2*A^2+2*B^2 := by nlinarith [sq_nonneg (A-B)]
  apply (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀
    (discCost_nonneg _ _ _ _ _ _) h₁ 2).trans h₂) (Nat.cast_nonneg _)).trans
  rw [mul_add]
  apply add_le_add
  · rw [mul_left_comm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mass_square a H (2*k+1) hq) (by norm_num)
  apply le_of_eq
  unfold B wt
  have hp : (q:ℝ) ≠ 0 := by positivity
  field_simp

theorem aggregate_square {a : ℤ} {T X : Finset ℤ} {H k : ℕ}
    (h : ShiftBox a T X H) {α β : ℤ → ℂ}
    (hα : ∀ n ∈ X, ‖α n‖ ≤ tau n.natAbs^k)
    (hβ : ∀ m ∈ T, ‖β m‖ ≤ tau m.natAbs^k) {S : Finset (ℕ × ℕ)}
    (hs : S ⊆ Icc 1 H ×ˢ Icc 1 H)
    {P : ℝ} (hp : 1 ≤ P) (hp' : logs (4*(2*k+1)) H ≤ P) :
    ∑ s ∈ S, ((s.1*s.2:ℕ):ℝ)*(discCost a T X α β (s.1*s.2:ℕ))^2 ≤
      6*H^2*P^4 := by
  have hp₀ := zero_le_one.trans hp
  have hl := (logs_mono H (show 2*k+1 ≤ 4*(2*k+1) by omega)).trans hp'
  have hl' := (logs_mono H (show 2 ≤ 4*(2*k+1) by omega)).trans hp'
  have hc : ∀ s ∈ S, 0 < s.1*s.2 := by
    intro s h
    obtain ⟨h₁,h₂⟩ := mem_product.mp (hs h)
    exact Nat.mul_pos (mem_Icc.mp h₁).1 (mem_Icc.mp h₂).1
  apply (sum_le_sum fun s h' => disc_square h hα hβ (hc s h')).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  apply le_trans (b := 2*H*(2*H*P^4)+2*(H*P)^2*P^2)
  · apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (pair_energy a H (by omega : 1 ≤ 2*k+1) S).trans
        (mul_le_mul_of_nonneg_left (hp'.trans (le_self_pow₀ hp (by decide : (4:ℕ) ≠ 0)))
          (by positivity))
    apply mul_le_mul _ ((pair_mass hs 2).trans (pow_le_pow_left₀ (logs_nonneg _ _) hl' 2))
      (sum_nonneg fun _ _ => wt_nonneg _ _) (by positivity)
    have := logs_nonneg (2*k+1) H
    gcongr
  exact le_of_eq (by ring)

theorem tail_bound {a : ℤ} {T X : Finset ℤ} {H k : ℕ}
    (h : ShiftBox a T X H) {α β : ℤ → ℂ}
    (hα : ∀ n ∈ X, ‖α n‖ ≤ tau n.natAbs^k)
    (hβ : ∀ m ∈ T, ‖β m‖ ≤ tau m.natAbs^k) {S : Finset (ℕ × ℕ)}
    (hs : S ⊆ Icc 1 H ×ˢ Icc 1 H)
    {P Z K : ℝ} (hp : 1 ≤ P) (hp' : logs (4*(2*k+1)) H ≤ P)
    (hz : 1 ≤ Z) (hk : 1 ≤ K)
    (he : ∀ s ∈ S, exceptional Z K s.1 ∨ exceptional Z K s.2) :
    ∑ s ∈ S, discCost a T X α β (s.1*s.2:ℕ) ≤ Real.sqrt (24*H^2*P^6/K) := by
  apply Real.le_sqrt_of_sq_le
  let f := fun s : ℕ × ℕ => 1/((s.1*s.2:ℕ):ℝ)
  let g := fun s : ℕ × ℕ =>
    ((s.1*s.2:ℕ):ℝ)*(discCost a T X α β (s.1*s.2:ℕ))^2
  have hf : ∀ s ∈ S, 0 ≤ f s := by intro s _; unfold f; positivity
  have hg : ∀ s ∈ S, 0 ≤ g s := by intro s _; unfold g; positivity
  have hfg : ∀ s ∈ S, (discCost a T X α β (s.1*s.2:ℕ))^2 = f s*g s := by
    intro s h
    obtain ⟨h₁,h₂⟩ := mem_product.mp (hs h)
    have hc := Nat.mul_pos (mem_Icc.mp h₁).1 (mem_Icc.mp h₂).1
    unfold f g
    rw [← mul_assoc,one_div,inv_mul_cancel₀ (by positivity),one_mul]
  have hl := (logs_mono H (show 1 ≤ 4*(2*k+1) by omega)).trans hp'
  have hm : ∑ s ∈ S, f s ≤ 4*P^2/K := by
    apply (rare_pairs hz hk hs he).trans
    have := logs_nonneg 1 H
    gcongr
  exact ((sum_sq_le_sum_mul_sum_of_sq_le_mul S hf hg (fun s hs => (hfg s hs).le)).trans
    (mul_le_mul hm (aggregate_square h hα hβ hs hp hp') (sum_nonneg hg)
      (by positivity))).trans_eq (by ring)

def castPair (s : ℕ × ℕ) : ℤ × ℤ := ((s.1:ℤ),(s.2:ℤ))

theorem castPair_inj : Function.Injective castPair := by
  intro s v he
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  exact Prod.ext (Int.ofNat_inj.mp h₁) (Int.ofNat_inj.mp h₂)

def supportBox (U W : ℝ) (S : Finset (ℕ × ℕ)) :=
  ∀ s ∈ S, 0 < s.1 ∧ 0 < s.2 ∧ (s.1:ℝ) ≤ 2*U ∧ (s.2:ℝ) ≤ 2*W

theorem box_subset {U W x : ℝ} {S : Finset (ℕ × ℕ)}
    (hx : 1 ≤ x) (hu : 2*U ≤ x) (hw : 2*W ≤ x) (hs : supportBox U W S) :
    S ⊆ Icc 1 ⌊40*x⌋₊ ×ˢ Icc 1 ⌊40*x⌋₊ := by
  intro s h
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hs s h
  exact mem_product.mpr ⟨mem_Icc.mpr ⟨h₁,Nat.le_floor (by linarith)⟩,
    mem_Icc.mpr ⟨h₂,Nat.le_floor (by linarith)⟩⟩

-- No smooth-divisor hypothesis on the input set of moduli.
set_option maxHeartbeats 1200000 in
theorem full_bound {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) {a : ℤ} (ha : a ≠ 0)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      ∀ {M N U W Z E B : ℝ} {L : ℕ} {T X : Finset ℤ} {S : Finset (ℕ × ℕ)}
        {α β : ℤ → ℂ},
      2*U ≤ x → 2*W ≤ x → x^t ≤ N → N ≤ x → 1 ≤ M → x ≤ 8*(M*N) → M*N ≤ 8*x →
      (∀ n ∈ X, central N n) → (∀ m ∈ T, central M m) → supportBox U W S →
      (∀ n ∈ X, ‖α n‖ ≤ tau n.natAbs^k) → (∀ m ∈ T, ‖β m‖ ≤ tau m.natAbs^k) →
      U^2*W ≤ x^(1-7*t)*N → N^6*U^7*W^8 ≤ x^(4-13*t) →
      1 ≤ B → B ≤ x^(t/4) → (Z*B)^Nat.log 2 ⌊B⌋₊ ≤ x^(t/32) →
      B^2 ≤ (L:ℝ) → (L:ℝ) < Z → (∀ n ∈ X, roughAt Z n) →
      0 ≤ E → (L:ℝ)^2*(2*E)*B ≤ N → unitErrors X α L E →
      ∑ s ∈ S, discCost a T X α β (s.1*s.2:ℕ) ≤
        (width x:ℝ)^3*Real.sqrt (C*(major k x)^6*(M*N)^2/B)+
          Real.sqrt (24*(⌊40*x⌋₊:ℝ)^2*(major k x)^6/B) := by
  classical
  obtain ⟨C,hC,h⟩ := small_bound ht ht' ha hk
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℝ),eventually_ge_atTop (16*|(a:ℝ)|)]
    with x h hx hxa
  intro M N U W Z E B L T X S α β hu hw hn hn' hm hmn hmn' hX hT hs hα hβ h₁ h₂
    hb hbt hsafe hl hz hrX he hes hsw
  have hx₀ : 0 < x := by linarith
  have hn₀ : 0 < N := lt_of_lt_of_le (by positivity) hn
  have hm₀ : 0 < M := by linarith
  have hz₁ : 1 ≤ Z := ((one_le_pow₀ hb).trans hl).trans hz.le
  let p := fun s : ℕ × ℕ => exceptional Z B s.1 ∨ exceptional Z B s.2
  rw [← sum_filter_add_sum_filter_not S p,add_comm]
  apply add_le_add
  · let G := S.filter (fun s => ¬ p s)
    have hbound : ∀ s ∈ G.image castPair, (s.1:ℝ) ≤ 2*U ∧ (s.2:ℝ) ≤ 2*W := by
      intro z h
      obtain ⟨s,h',rfl⟩ := mem_image.mp h
      simpa only [castPair,Int.cast_natCast] using (hs _ (mem_filter.mp h').1).2.2
    have hfactor : ∀ s ∈ G.image castPair, smallFactors x t Z s := by
      intro z h
      obtain ⟨s,h',rfl⟩ := mem_image.mp h
      obtain ⟨hu',hv',_⟩ := hs _ (mem_filter.mp h').1
      exact safe_pair hx₀ ⟨hu',hv'⟩ hz₁ hb hsafe (s := s) (mem_filter.mp h').2
    have hmain := h hu hw hn hn' hm hmn hmn' hX hT hbound hfactor hα hβ h₁ h₂ hb hbt hl hz
      hrX (by positivity) hes (unit_spread hn₀ hX hsw)
    rw [sum_image castPair_inj.injOn] at hmain
    simpa only [castPair,Nat.cast_mul] using hmain
  have hc := shifted_box hx₀ hm₀ hn₀ hxa hmn hmn' hX
  have hc' : ShiftBox a T X ⌊40*x⌋₊ :=
    ⟨hc.pos,fun _ h => hc.range _ (central_mem hm₀ (hT _ h))⟩
  have hlog : logs (4*(2*k+1)) ⌊40*x⌋₊ ≤ major k x :=
    major_logs hx (by unfold logIndex; omega) ((Nat.floor_le (by positivity)).trans (by nlinarith))
  exact tail_bound hc' hα hβ ((filter_subset p S).trans (box_subset hx hu hw hs))
    (major_one k hx) hlog hz₁ hb (fun _ h => (mem_filter.mp h).2)

end SmoothTail
end Physical
end SmallRow
end FactorRow
end MaynardReduction

namespace MaynardReduction
namespace FactorRow
namespace SmallRow
namespace Physical
namespace SmoothTail
open Finset Real Filter Recovery

theorem small_log_power (p : ℕ) {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, (Real.log x)^p ≤ c*x^r := by
  have h := (isLittleO_log_rpow_rpow_atTop (p:ℝ) hr).bound hc
  filter_upwards [h,eventually_gt_atTop (1:ℝ)] with x h hx
  have hx₀ : 0 < x := by linarith
  have hl := Real.log_pos hx
  simp only [Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hl _),
    abs_of_pos (Real.rpow_pos_of_pos hx₀ _)] at h
  rwa [Real.rpow_natCast] at h

theorem log_again (p : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, (Real.log (Real.log x))^p ≤ c*Real.log x := by
  filter_upwards [Real.tendsto_log_atTop.eventually
    (small_log_power p (show (0:ℝ) < 1 by norm_num) hc)] with x h
  simpa only [Real.rpow_one] using h

theorem log2_cap {x : ℝ} (hx : 1 ≤ x) : (Nat.log 2 ⌊x⌋₊:ℝ) ≤ 2*Real.log x := by
  have h₀ : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  have h₁ : (2:ℝ)^Nat.log 2 ⌊x⌋₊ ≤ x := by
    apply le_trans _ (Nat.floor_le (zero_le_one.trans hx))
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : ⌊x⌋₊ ≠ 0)
  have h₂ := Real.log_le_log (by positivity) h₁
  rw [Real.log_pow] at h₂
  nlinarith [Real.log_two_gt_d9,Nat.cast_nonneg (α := ℝ) (Nat.log 2 ⌊x⌋₊)]

theorem log_width_major (k : ℕ) {x : ℝ} (hx : 1 ≤ x) (hl : 8 ≤ Real.log x) :
    (width x:ℝ) ≤ (Real.log x)^2 ∧ major k x ≤ (Real.log x)^(2*2^logIndex k) := by
  constructor
  · rw [width,Nat.cast_add,Nat.cast_one]
    nlinarith [log2_cap hx]
  unfold major
  rw [pow_mul]
  have hh : 1 ≤ 40*x^2 := by nlinarith
  apply pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_nonneg hh))
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
  push_cast
  nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 40)]

theorem extraction_cut {t : ℝ} (ht : 0 < t) {p : ℕ} (hp : 0 < p) :
    ∀ᶠ x : ℝ in atTop,
      let B := (Real.log x)^p
      2 < B ∧ B ≤ x^(t/4) ∧ (B^3*B)^Nat.log 2 ⌊B⌋₊ ≤ x^(t/32) := by
  have cp : 0 < t/(256*(p:ℝ)^2) := by positivity
  filter_upwards [eventually_gt_atTop (1:ℝ),Real.tendsto_log_atTop.eventually
    (eventually_gt_atTop (2:ℝ)),small_log_power p (show 0 < t/4 by positivity) zero_lt_one,
    log_again 2 cp] with x hx hl hb hll
  let B := (Real.log x)^p
  have hx₀ : 0 < x := by linarith
  have hl₀ : 0 < Real.log x := by linarith
  have hb' : 2 < B := hl.trans_le (le_self_pow₀ (by linarith) hp.ne')
  have hb₀ : 0 < B := by linarith
  refine ⟨hb',by simpa only [one_mul] using hb,?_⟩
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [show B^3*B = B^4 by ring,Real.log_pow,Real.log_pow,Real.log_rpow hx₀]
  push_cast
  apply le_trans (mul_le_mul_of_nonneg_right (log2_cap (by linarith : 1 ≤ B))
    (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))))
  rw [show Real.log B = p*Real.log (Real.log x) from Real.log_pow _ _]
  apply le_trans (b := 8*(p:ℝ)^2*(t/(256*(p:ℝ)^2)*Real.log x))
  · apply le_trans _ (mul_le_mul_of_nonneg_left hll (by positivity : 0 ≤ 8*(p:ℝ)^2))
    exact le_of_eq (by ring)
  exact le_of_eq (by field_simp; ring)

theorem support_cut {p : ℕ} (hp : 0 < p) :
    ∀ᶠ x : ℝ in atTop, ((Real.log x)^p)^3 ≤ x^(1/(Real.log (Real.log x))^3) := by
  filter_upwards [eventually_gt_atTop (1:ℝ),Real.tendsto_log_atTop.eventually
    (eventually_gt_atTop (1:ℝ)),log_again 4 (by positivity : 0 < 1/(3*(p:ℝ)))]
    with x hx hl hll
  have hx₀ : 0 < x := by linarith
  have hl₀ : 0 < Real.log x := by linarith
  have hll₀ := Real.log_pos hl
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow,Real.log_pow,Real.log_rpow hx₀]
  push_cast
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)]
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)] at hll
  exact le_trans (le_of_eq (by ring)) hll

theorem sw_input_price {p : ℕ} {t C : ℝ} (ht : 0 < t) (hc : 0 ≤ C) :
    ∀ᶠ x : ℝ in atTop, ∀ N : ℝ, x^t ≤ N →
      0 ≤ C*N/(Real.log N)^(5*p+1) ∧
      (⌈((Real.log x)^p)^2⌉₊:ℝ)^2*(2*(C*N/(Real.log N)^(5*p+1)))*(Real.log x)^p ≤ N := by
  filter_upwards [eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (8*C/t^(5*p+1)))]
    with x hx hl hl'
  intro N hn
  have hx₀ : 0 < x := by linarith
  have hN : 1 < N := (Real.one_lt_rpow hx ht).trans_le hn
  have hN₀ : 0 < N := by linarith
  have hN' := Real.log_pos hN
  have hl₀ : 0 < Real.log x := by linarith
  have hh := Real.log_le_log (by positivity) hn
  rw [Real.log_rpow hx₀] at hh
  let B := (Real.log x)^p
  have hb : 1 ≤ B := one_le_pow₀ hl
  have hlc : (⌈B^2⌉₊:ℝ) ≤ 2*B^2 := (Nat.ceil_lt_add_one (by positivity)).le.trans
    (by nlinarith)
  refine ⟨by positivity,?_⟩
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hlc 2)
      (by positivity : 0 ≤ 2*(C*N/(Real.log N)^(5*p+1)))) (by positivity : 0 ≤ B))
  have hb₁ : 8*C*B^5 ≤ (Real.log N)^(5*p+1) := by
    apply le_trans _ (pow_le_pow_left₀ (by positivity) hh (5*p+1))
    rw [mul_pow,pow_succ (Real.log x),mul_comm 5 p,pow_mul]
    have hc' := (div_le_iff₀ (by positivity : 0 < t^(5*p+1))).mp hl'
    apply le_trans (mul_le_mul_of_nonneg_right hc' (by positivity : 0 ≤ B^5))
    unfold B
    exact le_of_eq (by rw [mul_comm 5 p]; ring)
  rw [show (2*B^2)^2 * (2*(C*N/(Real.log N)^(5*p+1)))*B =
      (8*C*B^5)*N/(Real.log N)^(5*p+1) by ring]
  rw [div_le_iff₀ (by positivity),mul_comm N]
  exact mul_le_mul_of_nonneg_right hb₁ hN₀.le

def logLoss (k : ℕ) := 2*2^logIndex k
def savingIndex (k A : ℕ) := 12 + 6*logLoss k + 2*A

theorem account_shell {x X Y Z C : ℝ} {p m A : ℕ}
    (hp : p = 12+6*m+2*A) (hx : 0 < x) (hl : 1 ≤ Real.log x)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z) (hc : 0 ≤ C)
    (hw : X ≤ (Real.log x)^2) (hy : Y ≤ (Real.log x)^m) (hz : Z ≤ 40*x) :
    X^3*Real.sqrt (C*Y^6*Z^2/(Real.log x)^p) ≤
      40*Real.sqrt C*x/(Real.log x)^A := by
  have hl₀ : 0 < Real.log x := by linarith
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  apply le_trans (b := (((Real.log x)^2)^3)^2*(C*((Real.log x)^m)^6*(40*x)^2/(Real.log x)^p))
  · gcongr
  rw [hp,pow_add,pow_add,mul_comm 6 m,mul_comm 2 A,pow_mul (Real.log x) m 6,
    pow_mul (Real.log x) A 2,div_pow,mul_pow (40*Real.sqrt C) x 2,mul_pow 40 (Real.sqrt C) 2,Real.sq_sqrt hc]
  exact le_of_eq (by field_simp)

theorem account_total {x M N C : ℝ} (k A : ℕ)
    (hx : 1 ≤ x) (hl : 8 ≤ Real.log x) (hmn : 0 < M*N) (hmn' : M*N ≤ 8*x) (hc : 0 ≤ C) :
    (width x:ℝ)^3*Real.sqrt (C*(major k x)^6*(M*N)^2/(Real.log x)^(savingIndex k A))+
        Real.sqrt (24*(⌊40*x⌋₊:ℝ)^2*(major k x)^6/(Real.log x)^(savingIndex k A)) ≤
      (40*Real.sqrt C+40*Real.sqrt 24)*x/(Real.log x)^A := by
  have hx₀ : 0 < x := by linarith
  obtain ⟨hw,hy⟩ := log_width_major k hx hl
  have hy₀ := zero_le_one.trans (major_one k hx)
  have hl' : 1 ≤ Real.log x := by linarith
  have hp : savingIndex k A = 12 + 6*logLoss k + 2*A := rfl
  rw [add_mul,add_div]
  apply add_le_add
  · exact account_shell hp hx₀ hl' (Nat.cast_nonneg _) hy₀ hmn.le hc hw hy (by linarith)
  have hw' : (1:ℝ) ≤ (Real.log x)^2 := one_le_pow₀ hl'
  have h := account_shell hp hx₀ hl' zero_le_one hy₀ (Nat.cast_nonneg ⌊40*x⌋₊)
    (by norm_num : (0:ℝ) ≤ 24) hw' hy (Nat.floor_le (by positivity))
  rw [one_pow,one_mul,mul_right_comm 24] at h
  exact h

-- For a desired saving A one fixed small-modulus estimate is enough.
-- It is weaker than uniform small-modulus distribution with arbitrary
-- extra coprimality conditions. The proof keeps the full AP discrepancy.
set_option maxHeartbeats 900000 in
theorem small_divisor_log {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) {a : ℤ} (ha : a ≠ 0)
    {k : ℕ} (hk : 1 ≤ k) (A : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    let p := savingIndex k A
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      ∀ {M N U W : ℝ} {T X : Finset ℤ} {S : Finset (ℕ × ℕ)} {α β : ℤ → ℂ},
      2*U ≤ x → 2*W ≤ x → x^t ≤ N → N ≤ x → 1 ≤ M → x ≤ 8*(M*N) → M*N ≤ 8*x →
      (∀ n ∈ X, central N n) → (∀ m ∈ T, central M m) → supportBox U W S →
      (∀ n ∈ X, ‖α n‖ ≤ tau n.natAbs^k) → (∀ m ∈ T, ‖β m‖ ≤ tau m.natAbs^k) →
      U^2*W ≤ x^(1-7*t)*N → N^6*U^7*W^8 ≤ x^(4-13*t) →
      (∀ n ∈ X, roughAt (x^(1/(Real.log (Real.log x))^3)) n) →
      unitErrors X α ⌈((Real.log x)^p)^2⌉₊ (K*N/(Real.log N)^(5*p+1)) →
      ∑ s ∈ S, discCost a T X α β (s.1*s.2:ℕ) ≤ C*x/(Real.log x)^A := by
  let p := savingIndex k A
  have hp : 0 < p := by unfold p savingIndex; omega
  obtain ⟨C,hC,h⟩ := full_bound ht ht' ha hk
  refine ⟨40*Real.sqrt C+40*Real.sqrt 24,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (8:ℝ)),
    extraction_cut ht hp,support_cut hp,sw_input_price (p := p) ht hK]
    with x h hx hl hcut hrough hprice
  intro M N U W T X S α β hu hw hn hn' hm hmn hmn' hX hT hs hα hβ h₁ h₂ hr hsw
  let B := (Real.log x)^p
  have hb : 2 < B := hcut.1
  have hb' : (⌈B^2⌉₊:ℝ) < B^3 := by
    apply (Nat.ceil_lt_add_one (by positivity)).trans_le
    have h₀ : 1 ≤ B^2 := one_le_pow₀ (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hb.le (sq_nonneg B)]
  have hr' : ∀ n ∈ X, roughAt (B^3) n :=
    fun n hn e he hd => hrough.trans (hr n hn e he hd)
  obtain ⟨he,hes⟩ := hprice N hn
  exact (h hu hw hn hn' hm hmn hmn' hX hT hs hα hβ h₁ h₂
    (by linarith : 1 ≤ B) hcut.2.1 hcut.2.2 (Nat.le_ceil _) hb' hr' he hes hsw).trans
      (account_total k A hx hl (by linarith) hmn' hC.le)

end SmoothTail
end Physical
end SmallRow
end FactorRow
end MaynardReduction
