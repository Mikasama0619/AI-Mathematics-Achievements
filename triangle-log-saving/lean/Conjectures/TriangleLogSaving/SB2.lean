import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

private theorem sb2_norm_triangle (z w : ℂ) : ‖z‖ ≤ ‖z - w‖ + ‖w‖ := by
  simpa only [sub_add_cancel] using norm_add_le (z - w) w

private theorem sb2_index {n : ℕ} (hn : 0 < n) {x : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ (n : ℝ)) :
    let j := min (n - 1) ⌊x⌋₊
    j < n ∧ (j : ℝ) ≤ x ∧ x ≤ ((j + 1 : ℕ) : ℝ) := by
  intro j
  have hj0 : j ≤ n - 1 := min_le_left _ _
  have hjf : j ≤ ⌊x⌋₊ := min_le_right _ _
  refine ⟨by omega, (Nat.cast_le.mpr hjf).trans (Nat.floor_le hx), ?_⟩
  rcases le_total (n - 1) ⌊x⌋₊ with h | h
  · have hj : j = n - 1 := min_eq_left h
    have he : j + 1 = n := by omega
    rw [he]
    exact hx'
  · have hj : j = ⌊x⌋₊ := min_eq_right h
    rw [hj, Nat.cast_add, Nat.cast_one]
    exact (Nat.lt_floor_add_one x).le

-- This continuous finite sum agrees with the affine interpolant in every cell.
private theorem sb2_hat_sum (Z : ℕ → ℂ) {n j : ℕ} {x : ℝ} (hj : j < n)
    (hx : (j : ℝ) ≤ x) (hx' : x ≤ ((j + 1 : ℕ) : ℝ)) :
    (∑ i ∈ Finset.range (n + 1), ((max 0 (1 - |x - (i : ℝ)|) : ℝ) : ℂ) * Z i) =
      (1 - ((x - (j : ℝ) : ℝ) : ℂ)) * Z j +
        ((x - (j : ℝ) : ℝ) : ℂ) * Z (j + 1) := by
  have hx₁ : x ≤ (j : ℝ) + 1 := by simpa only [Nat.cast_add, Nat.cast_one] using hx'
  have hnsub : ({j, j + 1} : Finset ℕ) ⊆ Finset.range (n + 1) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    apply Finset.mem_range.mpr
    omega
  have hz (i : ℕ) (_hi : i ∈ Finset.range (n + 1))
      (his : i ∉ ({j, j + 1} : Finset ℕ)) :
      ((max 0 (1 - |x - (i : ℝ)|) : ℝ) : ℂ) * Z i = 0 := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at his
    have hi : i + 1 ≤ j ∨ j + 2 ≤ i := by omega
    have hdist : (1 : ℝ) ≤ |x - (i : ℝ)| := by
      rcases hi with hi | hi
      · have h' : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hi
        exact (show 1 ≤ x - (i : ℝ) by linarith only [h', hx]).trans (le_abs_self _)
      · have h' : (j : ℝ) + 2 ≤ (i : ℝ) := by exact_mod_cast hi
        exact (show 1 ≤ -(x - (i : ℝ)) by linarith only [h', hx₁]).trans (neg_le_abs _)
    rw [max_eq_left (sub_nonpos.mpr hdist), Complex.ofReal_zero, zero_mul]
  have hpair : j ≠ j + 1 := by omega
  rw [← Finset.sum_subset hnsub hz, Finset.sum_pair hpair]
  have leftHat : max 0 (1 - |x - (j : ℝ)|) = 1 - (x - (j : ℝ)) := by
    rw [abs_of_nonneg (sub_nonneg.mpr hx), max_eq_right (by linarith only [hx₁])]
  have rightHat : max 0 (1 - |x - ((j + 1 : ℕ) : ℝ)|) = x - (j : ℝ) := by
    rw [abs_of_nonpos (sub_nonpos.mpr hx'), Nat.cast_add, Nat.cast_one, max_eq_right]
    · ring
    · linarith only [hx]
  rw [leftHat, rightHat, Complex.ofReal_sub, Complex.ofReal_one]

-- A nonvanishing loop admits a continuous logarithm with integral endpoint increment.
private theorem sb2_base_lift (f : ℝ → ℂ) (hf : ContinuousOn f (Set.Icc 0 1))
    (hfz : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≠ 0) (hloop : f 0 = f 1) :
    ∃ (u : ℝ → ℂ) (k : ℤ), ContinuousOn u (Set.Icc 0 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, Complex.exp (u t) = f t) ∧
      u 1 - u 0 = 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) := by
  let q : ℝ → ℝ := fun t => max 0 (min 1 t)
  have hqc : Continuous q := by dsimp only [q]; fun_prop
  have hq (t : ℝ) : q t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hqid (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : q t = t := by
    dsimp only [q]
    rw [min_eq_right ht.2, max_eq_right ht.1]
  have hs : IsSimplyConnected (Set.univ : Set ℝ) := by
    change SimplyConnectedSpace (Set.univ : Set ℝ)
    exact @SimplyConnectedSpace.ofContractible _ _
      (convex_univ.contractibleSpace Set.univ_nonempty)
  have hnc : (0 : ℂ) ∉ (f ∘ q) '' Set.univ := by
    rintro ⟨t, _, h⟩
    exact hfz _ (hq t) h
  obtain ⟨u, hu, he⟩ := Complex.exists_continuousOn_eqOn_exp_comp hs isOpen_univ
    (hf.comp_continuous hqc hq).continuousOn hnc
  have he' (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : Complex.exp (u t) = f t := by
    have ht' : Complex.exp (u t) = f (q t) := he (Set.mem_univ t)
    rw [hqid t ht] at ht'
    exact ht'
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hE : Complex.exp (u 1 - u 0) = 1 := by
    rw [Complex.exp_sub, he' 1 h1, he' 0 h0, hloop, div_self (hfz 1 h1)]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hE
  refine ⟨u, k, hu.mono (Set.subset_univ _), he', ?_⟩
  rw [hk]
  ring

-- Ratios in the unit disc about one have a continuous principal logarithm.
private theorem sb2_transfer (f g u : ℝ → ℂ) (r : ℝ) (hr : 0 < r) (k : ℤ)
    (hf : ContinuousOn f (Set.Icc 0 1)) (hg : ContinuousOn g (Set.Icc 0 1))
    (hu : ContinuousOn u (Set.Icc 0 1))
    (hexp : ∀ t ∈ Set.Icc (0 : ℝ) 1, Complex.exp (u t) = f t)
    (hk : u 1 - u 0 = 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ))
    (hfloop : f 0 = f 1) (hgloop : g 0 = g 1)
    (hfsize : ∀ t ∈ Set.Icc (0 : ℝ) 1, 3 * r ≤ ‖f t‖)
    (hnear : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖g t - f t‖ ≤ r) :
    ∃ w : ℝ → ℂ, ContinuousOn w (Set.Icc 0 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, Complex.exp (w t) = g t) ∧
      w 1 - w 0 = 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) := by
  have hfpos (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 < ‖f t‖ := by
    linarith only [hfsize t ht, hr]
  have hfz (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : f t ≠ 0 :=
    norm_pos_iff.mp (hfpos t ht)
  have hslit (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      g t / f t ∈ Complex.slitPlane := by
    have heq : (g t - f t) / f t = g t / f t - 1 := by
      rw [sub_div, div_self (hfz t ht)]
    have hratio : ‖g t / f t - 1‖ < 1 := by
      rw [← heq, norm_div, div_lt_one (hfpos t ht)]
      exact (hnear t ht).trans_lt (by linarith only [hfsize t ht, hr])
    have aux := Complex.mem_slitPlane_of_norm_lt_one hratio
    have hEq : 1 + (g t / f t - 1) = g t / f t := by ring
    rwa [hEq] at aux
  have hdiv : ContinuousOn (fun t => g t / f t) (Set.Icc (0 : ℝ) 1) := hg.div hf hfz
  have hlog : ContinuousOn (fun t => Complex.log (g t / f t)) (Set.Icc (0 : ℝ) 1) := by
    intro t ht
    exact (hdiv t ht).clog (hslit t ht)
  refine ⟨fun t => u t + Complex.log (g t / f t), hu.add hlog, ?_, ?_⟩
  · intro t ht
    rw [Complex.exp_add, hexp t ht, Complex.exp_log (Complex.slitPlane_ne_zero (hslit t ht)),
      mul_div_cancel₀ _ (hfz t ht)]
  · have hE : g 0 / f 0 = g 1 / f 1 := by rw [hgloop, hfloop]
    change u 1 + Complex.log (g 1 / f 1) - (u 0 + Complex.log (g 0 / f 0)) = _
    rw [hE, ← hk]
    ring

theorem Conjectures.TriangleLogSaving.SB2 : (
let wind : (ℝ → ℂ) → ℤ → Prop := fun h k =>
  ∃ u : ℝ → ℂ, ContinuousOn u (Set.Icc 0 1) ∧
    (∀ t ∈ Set.Icc (0:ℝ) 1, Complex.exp (u t) = h t) ∧
    u 1 - u 0 = 2*(Real.pi:ℂ)*Complex.I*(k:ℂ)
∀ (K : Set ℂ) (D : Finset ℂ) (F G Y : ℂ → ℂ) (γ : ℝ → ℂ)
  (n : ℕ) (δ L η r : ℝ), IsCompact K → 0 < n → 0 < r → 0 ≤ L → 0 ≤ δ → 0 ≤ η →
  η+L*δ ≤ r → (∀ x ∈ K, ∃ d ∈ D, d ∈ K ∧ ‖x-d‖ ≤ δ) →
  (∀ x ∈ K, ∀ y ∈ K, ‖F x-F y‖ ≤ L*‖x-y‖) →
  ContinuousOn G K → (∀ x ∈ K, ‖G x-F x‖ ≤ r) →
  let J := Set.Icc (0:ℝ) 1
  let a : ℕ → ℝ := fun j => (j:ℝ)/(n:ℝ)
  ContinuousOn γ J → γ 0 = γ 1 → Set.MapsTo γ J K →
  (∀ j < n, ∀ t ∈ Set.Icc (a j) (a (j+1)), ∀ u ∈ Set.Icc (a j) (a (j+1)), ‖γ t-γ u‖ ≤ δ) →
  (∀ x ∈ (↑D : Set ℂ) ∪ ((γ ∘ a) '' Set.Iic n), ‖Y x-F x‖ ≤ η ∧ 4*r ≤ ‖Y x‖) →
  let H : ℝ → ℂ := fun t =>
    let j := min (n-1) ⌊t*n⌋₊
    let u : ℂ := ((t*(n:ℝ)-(j:ℝ):ℝ):ℂ)
    (1-u)*Y (γ (a j)) + u*Y (γ (a (j+1)))
  (∀ x ∈ K, 3*r ≤ ‖F x‖ ∧ 2*r ≤ ‖G x‖) ∧
    ∃ k : ℤ, wind H k ∧ wind (F ∘ γ) k ∧ wind (G ∘ γ) k
) := by
  classical
  intro wind K D F G Y γ n δ L η r _hK hn hr hL _hδ _hη hbudget hnet hlip hG hGF
    J a hγ hγloop hγK hseg hY H
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hF : ContinuousOn F K := by
    have hL' : LipschitzOnWith L.toNNReal F K := by
      apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      simpa only [dist_eq_norm, Real.coe_toNNReal L hL] using hlip x hx y hy
    exact hL'.continuousOn
  have hsize (x : ℂ) (hx : x ∈ K) : 3 * r ≤ ‖F x‖ ∧ 2 * r ≤ ‖G x‖ := by
    obtain ⟨d, hdD, hdK, hxd⟩ := hnet x hx
    obtain ⟨hdY, hd4⟩ := hY d (Or.inl hdD)
    have hdF : ‖F d - F x‖ ≤ L * δ :=
      (hlip d hdK x hx).trans (mul_le_mul_of_nonneg_left (by rw [norm_sub_rev]; exact hxd) hL)
    have hx3 : 3 * r ≤ ‖F x‖ := by
      linarith only [hdY, hd4, hdF, hbudget, sb2_norm_triangle (Y d) (F d),
        sb2_norm_triangle (F d) (F x)]
    have hxGF : ‖F x - G x‖ ≤ r := by rw [norm_sub_rev]; exact hGF x hx
    exact ⟨hx3, by linarith only [hx3, hxGF, sb2_norm_triangle (F x) (G x)]⟩
  have haJ (i : ℕ) (hi : i ≤ n) : a i ∈ J :=
    ⟨div_nonneg (Nat.cast_nonneg _) hnR.le,
      (div_le_one hnR).mpr (Nat.cast_le.mpr hi)⟩
  have haM : Monotone a := fun _ _ hi => div_le_div_of_nonneg_right (Nat.cast_le.mpr hi) hnR.le
  let Z : ℕ → ℂ := fun i => Y (γ (a i))
  have hctx (t : ℝ) (ht : t ∈ J) :
      let j := min (n - 1) ⌊t * (n : ℝ)⌋₊
      j < n ∧ (j : ℝ) ≤ t * (n : ℝ) ∧ t * (n : ℝ) ≤ ((j + 1 : ℕ) : ℝ) :=
    sb2_index hn (mul_nonneg ht.1 hnR.le) (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right ht.2 hnR.le)
  have hHc : ContinuousOn H J := by
    let S (t : ℝ) : ℂ :=
      ∑ i ∈ Finset.range (n + 1), ((max 0 (1 - |t * (n : ℝ) - (i : ℝ)|) : ℝ) : ℂ) * Z i
    have hSc : Continuous S := by
      apply continuous_finsetSum
      intro i _
      exact (Complex.continuous_ofReal.comp (by fun_prop :
        Continuous (fun t : ℝ => max 0 (1 - |t * (n : ℝ) - (i : ℝ)|)))).mul continuous_const
    refine hSc.continuousOn.congr ?_
    intro t ht
    obtain ⟨hj, hx, hx'⟩ := hctx t ht
    exact (sb2_hat_sum Z hj hx hx').symm
  have hHloop : H 0 = H 1 := by
    have hH0 : H 0 = Y (γ 0) := by simp [H, a]
    have hsub : n - 1 + 1 = n := by omega
    have hc : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      ring
    have hH1 : H 1 = Y (γ 1) := by
      simp only [H, one_mul, Nat.floor_natCast, min_eq_left (Nat.sub_le _ _), hc,
        Complex.ofReal_one, sub_self, zero_mul, zero_add, hsub]
      simp [a, hnR.ne']
    rw [hH0, hH1, hγloop]
  have hHnear (t : ℝ) (ht : t ∈ J) : ‖H t - (F ∘ γ) t‖ ≤ r := by
    let j := min (n - 1) ⌊t * (n : ℝ)⌋₊
    have hji : j < n ∧ (j : ℝ) ≤ t * (n : ℝ) ∧ t * (n : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := hctx t ht
    obtain ⟨hj, hjt, htj⟩ := hji
    have hcellt : t ∈ Set.Icc (a j) (a (j + 1)) :=
      ⟨(div_le_iff₀ hnR).mpr hjt, (le_div_iff₀ hnR).mpr htj⟩
    have hJac : a j ≤ a (j + 1) := haM (by omega)
    have herror (i : ℕ) (hi : i ≤ n) (hic : a i ∈ Set.Icc (a j) (a (j + 1))) :
        ‖Z i - F (γ t)‖ ≤ r := by
      have hγi := hγK (haJ i hi)
      have hγt := hγK ht
      have hγd := hseg j hj (a i) hic t hcellt
      have hLδ : ‖F (γ (a i)) - F (γ t)‖ ≤ L * δ :=
        (hlip _ hγi _ hγt).trans (mul_le_mul_of_nonneg_left hγd hL)
      have hYi : ‖Z i - F (γ (a i))‖ ≤ η :=
        (hY _ (Or.inr ⟨i, hi, rfl⟩)).1
      have hid : Z i - F (γ t) = (Z i - F (γ (a i))) + (F (γ (a i)) - F (γ t)) := by ring
      rw [hid]
      linarith only [norm_add_le (Z i - F (γ (a i))) (F (γ (a i)) - F (γ t)), hYi, hLδ, hbudget]
    have he0 := herror j hj.le ⟨le_rfl, hJac⟩
    have he1 := herror (j + 1) (by omega) ⟨hJac, le_rfl⟩
    let u : ℝ := t * (n : ℝ) - (j : ℝ)
    have hu0 : 0 ≤ u := sub_nonneg.mpr hjt
    have hu1 : u ≤ 1 := by
      simpa only [u, sub_le_iff_le_add, Nat.cast_add, Nat.cast_one, add_comm] using htj
    have hq0 : ‖1 - (u : ℂ)‖ = 1 - u := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
      exact Complex.norm_of_nonneg (sub_nonneg.mpr hu1)
    have hq1 : ‖(u : ℂ)‖ = u := Complex.norm_of_nonneg hu0
    have hdecomp : H t - (F ∘ γ) t =
        (1 - (u : ℂ)) * (Z j - F (γ t)) + (u : ℂ) * (Z (j + 1) - F (γ t)) := by
      change (1 - (u : ℂ)) * Z j + (u : ℂ) * Z (j + 1) - F (γ t) = _
      ring
    rw [hdecomp]
    calc
      _ ≤ ‖(1 - (u : ℂ)) * (Z j - F (γ t))‖ + ‖(u : ℂ) * (Z (j + 1) - F (γ t))‖ :=
        norm_add_le _ _
      _ = (1 - u) * ‖Z j - F (γ t)‖ + u * ‖Z (j + 1) - F (γ t)‖ := by
        rw [norm_mul, norm_mul, hq0, hq1]
      _ ≤ (1 - u) * r + u * r := by
        exact add_le_add (mul_le_mul_of_nonneg_left he0 (sub_nonneg.mpr hu1))
          (mul_le_mul_of_nonneg_left he1 hu0)
      _ = r := by ring
  let f : ℝ → ℂ := F ∘ γ
  let g : ℝ → ℂ := G ∘ γ
  have hfc : ContinuousOn f J := hF.comp hγ hγK
  have hgc : ContinuousOn g J := hG.comp hγ hγK
  have hfloop : f 0 = f 1 := congrArg F hγloop
  have hgloop : g 0 = g 1 := congrArg G hγloop
  have hfsize (t : ℝ) (ht : t ∈ J) : 3 * r ≤ ‖f t‖ := (hsize _ (hγK ht)).1
  have hfz (t : ℝ) (ht : t ∈ J) : f t ≠ 0 := norm_pos_iff.mp (by linarith only [hr, hfsize t ht])
  have hgnear (t : ℝ) (ht : t ∈ J) : ‖g t - f t‖ ≤ r := hGF _ (hγK ht)
  obtain ⟨u, k, hu, hexp, hk⟩ := sb2_base_lift f hfc hfz hfloop
  exact ⟨hsize, k,
    sb2_transfer f H u r hr k hfc hHc hu hexp hk hfloop hHloop hfsize hHnear,
    ⟨u, hu, hexp, hk⟩,
    sb2_transfer f g u r hr k hfc hgc hu hexp hk hfloop hgloop hfsize hgnear⟩
