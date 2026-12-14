import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.E2Rates

/- Section 18. Pay the two physical variations, the original convolution
energy, and all exceptional frequencies before the final exponent test. -/
namespace MaynardReduction.TripleCRT.Pricing
open Finset TripleSpectrum TripleSpectrum.Raised TripleSpectrum.Rate
open TripleSpectrum.Raised.Additive (positiveBudget)
open scoped Classical
noncomputable section

def cap (X : ℝ) : ℝ :=
  ((Icc 0 ⌊X⌋₊).sup (fun d : ℕ => d.divisors.card) : ℕ)

lemma cap_nonneg (X : ℝ) : 0 ≤ cap X := Nat.cast_nonneg _

lemma reaches {X : ℝ} {n : ℕ} (h : (n:ℝ) ≤ X) : (n.divisors.card:ℝ) ≤ cap X :=
  Nat.cast_le.mpr (Finset.le_sup (f:=fun d : ℕ => d.divisors.card)
    (mem_Icc.mpr ⟨Nat.zero_le _,Nat.le_floor h⟩))

lemma cap_mono {X Y : ℝ} (h : X ≤ Y) : cap X ≤ cap Y :=
  Nat.cast_le.mpr (sup_mono (Icc_subset_Icc le_rfl (Nat.floor_mono h)))

lemma card_of_size {F : Finset ℕ} {X : ℝ} (hx : 0 < X)
    (hf : ∀ n ∈ F, 0 < n ∧ (n:ℝ) ≤ X) : (F.card:ℝ) ≤ X := by
  have ht : F ⊆ Icc 1 ⌊X⌋₊ := by
    intro n hn
    exact mem_Icc.mpr ⟨(hf n hn).1,Nat.le_floor (hf n hn).2⟩
  have hc := card_le_card ht
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hc
  exact (Nat.cast_le.mpr hc).trans (Nat.floor_le hx.le)

lemma card_of_window {F : Finset ℕ} {X : ℝ} (hx : 0 < X)
    (hf : ∀ n ∈ F, Cell.interval X n) : (F.card:ℝ) ≤ 2*X :=
  card_of_size (by positivity)
    (fun n hn => ⟨Nat.cast_pos.mp (hx.trans_le (hf n hn).1),(hf n hn).2⟩)

def rep (D N : Finset ℕ) (c : ℕ) := (D ×ˢ N).filter (fun z => z.1*z.2 = c)

lemma rep_count (D N : Finset ℕ) {c : ℕ} (hc : 0 < c) :
    (rep D N c).card ≤ c.divisors.card := by
  refine card_le_card_of_injOn Prod.fst ?_ ?_
  · intro z hz
    exact Nat.mem_divisors.mpr ⟨⟨z.2,(mem_filter.mp hz).2.symm⟩,hc.ne'⟩
  intro z hz y hy he
  have hp : z.1*z.2 = c := (mem_filter.mp hz).2
  have hq : y.1*y.2 = c := (mem_filter.mp hy).2
  have hd : 0 < z.1 := Nat.pos_of_ne_zero fun hd => hc.ne' (hp.symm.trans (by rw [hd,zero_mul]))
  exact Prod.ext he (Nat.eq_of_mul_eq_mul_left hd (hp.trans (by rw [he,hq])))

theorem energy_bound {C D N : Finset ℕ} {η lam : ℕ → ℂ} {C₀ D₀ N₀ U V : ℝ}
    (hC : 0 < C₀) (hD : 0 < D₀) (hN : 0 < N₀) (hU : 0 ≤ U) (_hV : 0 ≤ V)
    (hc : ∀ c ∈ C, C₀ ≤ (c:ℝ) ∧ (c:ℝ) ≤ 4*C₀)
    (hd : ∀ d ∈ D, D₀ ≤ (d:ℝ) ∧ (d:ℝ) ≤ 4*D₀)
    (hn : ∀ n ∈ N, Cell.interval N₀ n) (hz : ∀ d ∈ D, ∀ n ∈ N, d*n ∈ C)
    (hu : ∀ d ∈ D, ‖η d‖ ≤ U) (hv : ∀ n ∈ N, ‖lam n‖ ≤ V) :
    energy C D N η lam ≤ 32*D₀^2*N₀ * cap (4*C₀)*U^4*V^2 := by
  have hτ := cap_nonneg (4*C₀)
  have hs (c : ℕ) (hi : c ∈ C) : ‖convolution D N η lam c‖^2 ≤
      ((rep D N c).card:ℝ) * (cap (4*C₀) * (U*V)^2) := by
    have hcnt : ((rep D N c).card:ℝ) ≤ cap (4*C₀) :=
      (Nat.cast_le.mpr (rep_count D N (Nat.cast_pos.mp (hC.trans_le (hc _ hi).1)))).trans
        (reaches (hc _ hi).2)
    have he : convolution D N η lam c = ∑ z ∈ rep D N c, η z.1 * lam z.2 := by
      rw [rep,sum_filter,sum_product]
      rfl
    have hb : ‖convolution D N η lam c‖ ≤ ((rep D N c).card:ℝ) * (U*V) := by
      rw [he]
      refine (norm_sum_le _ _).trans ?_
      refine le_trans (b:=∑ _z ∈ rep D N c, U*V) (sum_le_sum ?_) ?_
      · intro z h
        obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp h).1
        rw [norm_mul]
        exact mul_le_mul (hu _ h₁) (hv _ h₂) (norm_nonneg _) hU
      rw [sum_const,nsmul_eq_mul]
    apply (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans
    rw [mul_pow,sq ((rep D N c).card:ℝ),mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcnt (sq_nonneg _))
      (Nat.cast_nonneg _)
  have hcount : ∑ c ∈ C, ((rep D N c).card:ℝ) = (D.card:ℝ)*N.card := by
    have hh : ∀ z ∈ D ×ˢ N, z.1*z.2 ∈ C :=
      fun z h => hz z.1 (mem_product.mp h).1 z.2 (mem_product.mp h).2
    have hcnt := card_eq_sum_card_fiberwise (s:=D ×ˢ N) (t:=C) (f:=fun z : ℕ × ℕ => z.1*z.2)
      (fun {_} h => hh _ h)
    rw [card_product] at hcnt
    unfold rep
    exact_mod_cast hcnt.symm
  have he : (∑ d ∈ D, ‖η d‖^2) ≤ (D.card:ℝ)*U^2 := by
    apply le_trans (b:=∑ _d ∈ D, U^2) (sum_le_sum fun d h =>
      pow_le_pow_left₀ (norm_nonneg _) (hu d h) 2)
    rw [sum_const,nsmul_eq_mul]
  have ha := sum_le_sum hs
  rw [← sum_mul,hcount] at ha
  have hlo := card_of_size (show 0 < 4*D₀ by positivity) (F:=D)
    (fun d h => ⟨Nat.cast_pos.mp (hD.trans_le (hd _ h).1),(hd _ h).2⟩)
  have hhi := card_of_window hN hn
  apply (mul_le_mul ha he (by positivity) (by positivity)).trans
  calc
    _ ≤ 4*D₀*(2*N₀)*(cap (4*C₀)*(U*V)^2)*(4*D₀*U^2) := by gcongr
    _ = _ := by ring

def release (T Q C Δ : ℝ) (m : ℕ) :=
  10/Q*((m:ℝ)+1)*(T*(1+4*(60*C/Δ+1))*(1+480*C/Δ))

theorem loss_bound {b : Cell} {Q Δ T : ℝ} {g : ℕ} (hT : 0 ≤ T) (hQ : 0 < Q)
    (hΔ : 0 < Δ) (hg : (g:ℝ)*Δ ≤ 12*b.R*b.E*Q) (m : ℕ) (hc : b.C = b.D*b.N) :
    loss T b Q b.C g m ≤ release T Q b.C Δ m := by
  have hC := b.hc
  have hD := b.hd
  have hN := b.hn
  have hR := b.hr
  have hE := b.he
  have hA : (g:ℝ)/(b.R*b.E*Q) ≤ 12/Δ := by
    rw [div_le_div_iff₀ (by positivity) hΔ]
    exact hg.trans_eq (by ring)
  have h₁ := Nat.floor_le (by positivity : 0 ≤ 4*b.C)
  have h₂ := Nat.floor_le (by positivity : 0 ≤ 4*b.D)
  unfold loss release
  calc
    _ ≤ 10/Q*((m:ℝ)+1) * (T*(1+4*b.C*(5*(12/Δ)+b.C⁻¹)) *
        (1+4*b.D*(5*(12/Δ*(2*b.N))))) := by gcongr
    _ = _ := by
      rw [hc]
      field_simp
      ring


lemma diag_cap {K E N : Finset ℕ} {E₀ N₀ : ℝ} (hE : 0 < E₀) (_hN : 0 < N₀)
    (he : ∀ e ∈ E, Cell.interval E₀ e) (hn : ∀ n ∈ N, Cell.interval N₀ n) (H : ℕ) :
    (diagTau K E N H : ℝ) ≤ cap (8*H*E₀*N₀) := by
  apply Nat.cast_le.mpr
  apply Finset.sup_le
  intro q hq
  obtain ⟨_,hu⟩ := mem_product.mp hq
  obtain ⟨hh,hp⟩ := mem_product.mp hu
  obtain ⟨hei,hni⟩ := mem_product.mp hp
  have hhi : q.2.1.toNat ≤ 2*H := by
    have h₁ := (mem_Icc.mp hh).2
    omega
  have hu' : (q.2.1.toNat:ℝ) ≤ 2*H := by exact_mod_cast hhi
  have h : (diagNumber q:ℝ) ≤ 8*H*E₀*N₀ := by
    rw [diagNumber,Nat.cast_mul,Nat.cast_mul]
    calc
      _ ≤ (2*H:ℝ)*(2*E₀)*(2*N₀) :=
        mul_le_mul (mul_le_mul hu' (he _ hei).2 (by positivity) (by positivity))
          (hn _ hni).2 (by positivity) (by positivity)
      _ = _ := by ring
  exact Nat.cast_le.mp (reaches h)

def diagFactor (b : Cell) (B : ℝ) (H : ℕ) :=
  3840 * B^2 * positiveBudget^2 * cap (8*H*b.E*b.N)^2

lemma diagonal_paid {b : Cell} {K E N : Finset ℕ}
    (hk : ∀ k ∈ K, Cell.interval b.R k) (he : ∀ e ∈ E, Cell.interval b.E e)
    (hn : ∀ n ∈ N, Cell.interval b.N n) (hc : b.C = b.D*b.N) (hr : b.R*b.E ≤ b.C)
    (B : ℝ) (H : ℕ) :
    b.R * diagonalBudget K E N H b.C b.D (b.R*b.E) B ≤
      diagFactor b B H * (b.R*H*b.D^2*b.N^2) := by
  have hE := b.he
  have hR := b.hr
  have hN := b.hn
  have hC := b.hc
  have hD := b.hd
  have h₁ := card_of_window b.hr hk
  have h₂ := card_of_window b.he he
  have h₃ := card_of_window b.hn hn
  have h₄ := diag_cap (K:=K) b.he b.hn he hn H
  have h₅ : 1+5*b.C/(b.R*b.E) ≤ 6*b.C/(b.R*b.E) := by
    field_simp
    linarith
  have hcap := cap_nonneg (8*H*b.E*b.N)
  unfold diagonalBudget
  calc
    _ ≤ b.R * ((2*b.R*(2*H)*(2*b.E)*(2*b.N)*cap (8*H*b.E*b.N)^2) *
         (B^2 * (positiveBudget^2 * (40*b.D*(6*b.C/(b.R*b.E)))))) := by gcongr
    _ = _ := by
      unfold diagFactor
      rw [hc]
      field_simp
      ring

lemma tail_shape {x : CRTLabel} {C D : ℝ} {K j : ℕ} (hB : 0 < x.B) (hD : 0 < D)
    (hj : 2 ≤ j) (R : ℝ) :
    tailBudget x C D K j R =
      200*C^2*R*((5*(x.B:ℝ)*C/D) / ((2^(K+1):ℕ):ℝ))^(j-1) := by
  cases j with
  | zero => omega
  | succ m =>
    let P := ((2^(K+1):ℕ):ℝ)
    have hp : 0 < P := by unfold P; positivity
    have hn : P^(1-((m+1:ℕ):ℝ)) = 1/P^m := by
      rw [Nat.cast_add,Nat.cast_one,show 1-((m:ℝ)+1) = -(m:ℝ) by ring,
        Real.rpow_neg hp.le,Real.rpow_natCast,one_div]
    unfold tailBudget
    rw [hn,Nat.add_sub_cancel,div_pow (5*(x.B:ℝ)*C/D),pow_succ (5*(x.B:ℝ)*C/D)]
    unfold P
    field_simp
    ring

def edgeFactor (b : Cell) (a : ℤ) (H : ℕ) (Y : ℝ) (j : ℕ) (hj : 2 ≤ j) :=
  400*rowDivisors a H (b.E*b.N) +
    200*b.R*b.E*b.C*b.N*edgeRate j hj*(40/Y)^(j-1)

lemma edgeFactor_nonneg (b : Cell) (a : ℤ) (H : ℕ) {Y : ℝ} (hY : 0 < Y) (j : ℕ) (hj : 2 ≤ j) :
    0 ≤ edgeFactor b a H Y j hj := by
  have hR := b.hr
  have hE := b.he
  have hN := b.hn
  have hC := b.hc
  have hrate := edgeRate_pos j hj
  unfold edgeFactor rowDivisors
  positivity

def edgeOne (b : Cell) (a : ℤ) (H : ℕ) (Y : ℝ) (j : ℕ) (hj : 2 ≤ j) :=
  (2*(H:ℝ))^2 * positiveBudget^2 * ((b.D/(b.R*b.E))*edgeFactor b a H Y j hj)

lemma edgeOne_nonneg (b : Cell) (a : ℤ) (H : ℕ) {Y : ℝ} (hY : 0 < Y) (j : ℕ) (hj : 2 ≤ j) :
    0 ≤ edgeOne b a H Y j hj := by
  have hR := b.hr
  have hE := b.he
  have hD := b.hd
  have hF := edgeFactor_nonneg b a H hY j hj
  unfold edgeOne
  positivity

lemma edge_single {b : Cell} {x : CRTLabel} {H K j : ℕ} {a : ℤ} {Y : ℝ} (h : b.Row x)
    (he : 1 ≤ b.E) (hn : 2 ≤ b.N) (he₀ : 1 ≤ b.E₀) (hn₀ : 1 ≤ b.N₀)
    (hc : b.C = b.D*b.N) (hY : 0 < Y)
    (hk : dualWidth b Y < ((2^(K+1):ℕ):ℝ)) (hj : 2 ≤ j) :
    edgeBill x a H K j b.C b.D b.L (edgeRate j hj) ≤ edgeOne b a H Y j hj := by
  have hR := b.hr
  have hE := b.he
  have hD := b.hd
  have hC := b.hc
  have h₀ := b.he₀
  have hN := b.hn
  have hrate := edgeRate_pos j hj
  have hB : b.R*b.E ≤ (x.B:ℝ) := by
    apply le_trans (mul_le_mul h.k.1 h.e₁.1 hE.le (Nat.cast_nonneg _))
    rw [← Nat.cast_mul]
    exact Nat.cast_le.mpr (Nat.mul_le_mul_left _
      (Nat.le_of_dvd (Nat.lcm_pos h.crt.h₁ h.crt.h₂) (Nat.dvd_lcm_left _ _)))
  have hBp := Nat.cast_pos.mp ((mul_pos hR hE).trans_le hB)
  have hL : b.L ≤ b.E*b.N := by
    apply max_le (one_le_mul_of_one_le_of_one_le he (le_trans (by norm_num) hn))
    exact div_le_self (mul_nonneg hE.le hN.le) (one_le_mul_of_one_le_of_one_le he₀ hn₀)
  have ht : rowDivisors a H b.L ≤ rowDivisors a H (b.E*b.N) :=
    cap_mono (mul_le_mul_of_nonneg_left hL (by positivity))
  have hratio : 5*(x.B:ℝ)*b.C/b.D / ((2^(K+1):ℕ):ℝ) ≤ 40/Y := by
    rw [div_le_div_iff₀ (by positivity) hY]
    calc
      _ ≤ 5*(8*b.R*b.E^2/b.E₀)*b.C/b.D*Y := by
        have := h.block_bounds.2
        gcongr
      _ = 40 * dualWidth b Y := by unfold dualWidth; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hk.le (by norm_num)
  unfold edgeBill edgeOne
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [tail_shape hBp hD hj]
  calc
    _ ≤ 400*(b.D/(b.R*b.E))*rowDivisors a H (b.E*b.N) +
        200*b.C^2*edgeRate j hj*(40/Y)^(j-1) := by
      have hτ : 0 ≤ rowDivisors a H (b.E*b.N) := by unfold rowDivisors; positivity
      have hτ' : 0 ≤ rowDivisors a H b.L := by unfold rowDivisors; positivity
      gcongr
    _ = _ := by
      unfold edgeFactor
      rw [hc]
      field_simp


def keys (K E N : Finset ℕ) :=
  (validLabels K (E ×ˢ N)).image baseKey

def subBill (b : Cell) (K E N : Finset ℕ) (a : ℤ) (H : ℕ) (Y ω : ℝ) (t : ℕ × ℕ) :=
  offBill (labelGroup K (E ×ˢ N) t) tag (Cell.route tag) (keyCell b t).sector
    a.natAbs H (dualIndex b Y t) (bandIndex b H t) (keyCell b t).L ω

def edgeCharge (b : Cell) (a : ℤ) (H : ℕ) (Y : ℝ) (j : ℕ) (hj : 2 ≤ j) :=
  128*b.W*positiveBudget^2*edgeFactor b a H Y j hj

lemma cap_keys {b : Cell} {K E N : Finset ℕ}
    (he : ∀ e ∈ E, Cell.interval b.E e) (hn : ∀ n ∈ N, Cell.interval b.N n) :
    (keys K E N).card ≤ (Nat.log 2 ⌊2*b.E⌋₊+1) * (Nat.log 2 ⌊2*b.N⌋₊+1) := by
  have ht : keys K E N ⊆ range (Nat.log 2 ⌊2*b.E⌋₊+1) ×ˢ range (Nat.log 2 ⌊2*b.N⌋₊+1) := by
    intro v hv
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
    have h₁ := (mem_product.mp (mem_product.mp (mem_filter.mp hp).1).2).1
    obtain ⟨he',hn'⟩ := mem_product.mp h₁
    have he₀ : (tag p).e₀ ≤ ⌊2*b.E⌋₊ := (Nat.le_of_dvd
      (Nat.cast_pos.mp (b.he.trans_le (he _ he').1)) (Nat.gcd_dvd_left _ _)).trans
        (Nat.le_floor (he _ he').2)
    have hn₀ : (tag p).n₀ ≤ ⌊2*b.N⌋₊ := (Nat.le_of_dvd
      (Nat.cast_pos.mp (b.hn.trans_le (hn _ hn').1)) (Nat.gcd_dvd_left _ _)).trans
        (Nat.le_floor (hn _ hn').2)
    exact mem_product.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (b:=2) he₀)),
        mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (b:=2) hn₀))⟩
  simpa only [card_product,card_range] using card_le_card ht

lemma count_labels {b : Cell} {K E N : Finset ℕ}
    (hk : ∀ k ∈ K, Cell.interval b.R k) (he : ∀ e ∈ E, Cell.interval b.E e)
    (hn : ∀ n ∈ N, Cell.interval b.N n) :
    ((validLabels K (E ×ˢ N)).card:ℝ) ≤ 32*b.R*b.E^2*b.N^2 := by
  have hR := card_of_window b.hr hk
  have hE := card_of_window b.he he
  have hN := card_of_window b.hn hn
  have hr := b.hr
  have he' := b.he
  have hn' := b.hn
  have hcard : (validLabels K (E ×ˢ N)).card ≤ (K ×ˢ (E ×ˢ N) ×ˢ (E ×ˢ N)).card :=
    card_filter_le _ _
  apply (Nat.cast_le.mpr hcard).trans
  simp only [card_product,Nat.cast_mul]
  calc
    _ ≤ 2*b.R*((2*b.E*(2*b.N))*(2*b.E*(2*b.N))) := by gcongr
    _ = _ := by ring

lemma uniform_edge {b : Cell} {K E N : Finset ℕ} {a : ℤ} {H j : ℕ} {Y : ℝ}
    (hk : ∀ k ∈ K, Cell.interval b.R k)
    (hz : ∀ z ∈ E ×ˢ N, Cell.interval b.E z.1 ∧ Cell.interval b.N z.2 ∧ 1 < z.2)
    (hr : 1 ≤ b.R) (hE : 1 ≤ b.E) (hN : 2 ≤ b.N) (hC : b.C = b.D*b.N)
    (hY : 1 ≤ Y) (hj : 2 ≤ j) (t : ℕ × ℕ) (p : Label) (hp : p ∈ labelGroup K (E ×ˢ N) t) :
    edgeBill (tag p) a H (dualIndex b Y t) j b.C b.D (keyCell b t).L (edgeRate j hj) ≤
      edgeOne b a H Y j hj := by
  have hh := grouped_row (b:=b) hk hz t p hp
  have hd := (dualIndex_bounds (dualWidth_ge hh hY hr hE hN hC)).2
  have h₁ : 1 ≤ (keyCell b t).E₀ := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have h₂ : 1 ≤ (keyCell b t).N₀ := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  exact edge_single hh hE hN h₁ h₂ hC (zero_lt_one.trans_le hY)
    (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using hd) hj

set_option maxHeartbeats 1000000 in
lemma edge_paid {b : Cell} {K E N : Finset ℕ} {Y : ℝ}
    (hk : ∀ k ∈ K, Cell.interval b.R k) (he : ∀ e ∈ E, Cell.interval b.E e)
    (hn : ∀ n ∈ N, Cell.interval b.N n)
    (hr : 1 ≤ b.R) (hE : 1 ≤ b.E) (hN : 2 ≤ b.N) (hC : b.C = b.D*b.N) (hY : 1 ≤ Y)
    (a : ℤ) (H : ℕ) (j : ℕ) (hj : 2 ≤ j) :
    b.R * (∑ t ∈ keys K E N, ∑ p ∈ labelGroup K (E ×ˢ N) t,
      b.W * edgeBill (tag p) a H (dualIndex b Y t) j b.C b.D (keyCell b t).L (edgeRate j hj)) ≤
      edgeCharge b a H Y j hj * (b.R*b.D*b.E*(H:ℝ)^2*b.N^2) := by
  have hz (z : ℕ × ℕ) (h : z ∈ E ×ˢ N) :
      Cell.interval b.E z.1 ∧ Cell.interval b.N z.2 ∧ 1 < z.2 := by
    obtain ⟨hei,hni⟩ := mem_product.mp h
    exact ⟨he _ hei,hn _ hni,by exact_mod_cast (show (1:ℝ) < z.2 from
      (show (1:ℝ) < 2 by norm_num).trans_le (hN.trans (hn _ hni).1))⟩
  have hR := b.hr
  have hE' := b.he
  have hnn := mul_nonneg b.hw (edgeOne_nonneg b a H (zero_lt_one.trans_le hY) j hj)
  have hf : ∀ p ∈ validLabels K (E ×ˢ N), baseKey p ∈ keys K E N :=
    fun _ h => mem_image_of_mem _ h
  calc
    _ ≤ b.R * (∑ t ∈ keys K E N, ∑ _p ∈ labelGroup K (E ×ˢ N) t,
          b.W * edgeOne b a H Y j hj) := by
      apply mul_le_mul_of_nonneg_left _ hR.le
      exact sum_le_sum fun t _ => sum_le_sum fun p hp => mul_le_mul_of_nonneg_left
        (uniform_edge hk hz hr hE hN hC hY hj t p hp) b.hw
    _ = b.R * (((validLabels K (E ×ˢ N)).card:ℝ)*(b.W*edgeOne b a H Y j hj)) := by
      unfold labelGroup
      rw [sum_fiberwise_of_maps_to hf,sum_const,nsmul_eq_mul]
    _ ≤ b.R * ((32*b.R*b.E^2*b.N^2)*(b.W*edgeOne b a H Y j hj)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (count_labels hk he hn) hnn) hR.le
    _ = _ := by
      unfold edgeCharge edgeOne
      field_simp
      ring


structure Scale (b : Cell) (H : ℕ) (x ε q k l e h r : ℝ) : Prop where
  reg : Range ε q k l e h
  large : 1 < x
  eh : (H:ℝ) = x^h
  er : b.R = x^r
  ee : b.E = x^e
  ed : b.D = x^k
  en : b.N = x^l
  ec : b.C = b.D*b.N
  rpos : 0 ≤ r
  rhi : r ≤ k+l-q-e+ε/1000

variable {b : Cell} {H : ℕ} {x ε q k l e h r : ℝ}

def endpoint (ε k l : ℝ) := 2*k + 3*l - 47*ε/100

lemma Scale.short (w : Scale b H x ε q k l e h r) : b.R*b.E ≤ b.C := by
  have hx := zero_lt_one.trans w.large
  rw [w.ec,w.er,w.ee,w.ed,w.en,← Real.rpow_add hx,← Real.rpow_add hx]
  apply Real.rpow_le_rpow_of_exponent_le w.large.le
  linarith only [w.rhi,w.reg.qlo,w.reg.small]

lemma Scale.diagonal (w : Scale b H x ε q k l e h r) :
    b.R*H*b.D^2*b.N^2 ≤ x^(endpoint ε k l) := by
  have hx := zero_lt_one.trans w.large
  rw [w.er,w.eh,w.ed,w.en,sq,sq,← Real.rpow_add hx,← Real.rpow_add hx,← Real.rpow_add hx,
    ← Real.rpow_add hx,← Real.rpow_add hx]
  apply Real.rpow_le_rpow_of_exponent_le w.large.le
  unfold endpoint
  linarith only [w.rhi,w.reg.hhi,w.reg.switch_lower,w.reg.pos]

lemma Scale.edge (w : Scale b H x ε q k l e h r) :
    b.R*b.D*b.E*(H:ℝ)^2*b.N^2 ≤ x^(endpoint ε k l) := by
  have hx := zero_lt_one.trans w.large
  rw [w.er,w.ed,w.ee,w.eh,w.en,sq,sq,← Real.rpow_add hx,← Real.rpow_add hx,
    ← Real.rpow_add hx,← Real.rpow_add hx,← Real.rpow_add hx,← Real.rpow_add hx]
  apply Real.rpow_le_rpow_of_exponent_le w.large.le
  unfold endpoint
  linarith only [w.rhi,w.reg.hhi,w.reg.product_hi,w.reg.qhi,w.reg.small]

def overhead (b : Cell) (a : ℤ) (B : ℝ) (H : ℕ) (Y : ℝ) (j : ℕ) (hj : 2 ≤ j) :=
  diagFactor b B H + edgeCharge b a H Y j hj

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 6000 in
theorem physical_price {K E N : Finset ℕ} {Y : ℝ}
    (w : Scale b H x ε q k l e h r) (hN : 2 ≤ b.N) (hY : 1 ≤ Y)
    (hk : ∀ k ∈ K, Cell.interval b.R k) (he : ∀ e ∈ E, Cell.interval b.E e)
    (hn : ∀ n ∈ N, Cell.interval b.N n) (B : ℝ) (a : ℤ) (ω : ℝ) {j : ℕ} (hj : 2 ≤ j) :
    b.R * price b K E N B a H (dualIndex b Y) (bandIndex b H) ω j hj ≤
      overhead b a B H Y j hj * x^(endpoint ε k l) +
      ∑ t ∈ keys K E N, b.R * subBill b K E N a H Y ω t := by
  have hR : 1 ≤ b.R := by rw [w.er]; exact Real.one_le_rpow w.large.le w.rpos
  have hE : 1 ≤ b.E := by rw [w.ee]; exact Real.one_le_rpow w.large.le w.reg.switch_nonneg
  have hdiag := diagonal_paid hk he hn w.ec w.short B H
  have hedge := edge_paid hk he hn hR hE hN w.ec hY a H j hj
  have hd : 0 ≤ diagFactor b B H := by unfold diagFactor; positivity
  have he' : 0 ≤ edgeCharge b a H Y j hj := by
    have hh := edgeFactor_nonneg b a H (zero_lt_one.trans_le hY) j hj
    have := b.hw
    unfold edgeCharge
    positivity
  unfold price cellCost
  rw [sum_add_distrib,mul_add,mul_add,← add_assoc]
  unfold overhead
  rw [add_mul]
  refine add_le_add (add_le_add (hdiag.trans (mul_le_mul_of_nonneg_left w.diagonal hd))
    (hedge.trans (mul_le_mul_of_nonneg_left w.edge he'))) ?_
  rw [mul_sum]
  exact le_rfl


def slackY (x ε : ℝ) := x^(ε/1000)/2

theorem slackY_one (hs : 32 ≤ x^(ε/1000)) : 1 ≤ slackY x ε := by
  unfold slackY
  linarith

theorem slackY_ratio (hx : 1 < x) (hs : 80 ≤ x^(ε/2000)) :
    40/slackY x ε ≤ x^(-(ε/2000)) := by
  have hx' := zero_lt_one.trans hx
  have hp := Real.rpow_pos_of_pos hx' (ε/2000)
  rw [slackY,show ε/1000 = ε/2000+ε/2000 by ring,Real.rpow_add hx',Real.rpow_neg hx'.le]
  field_simp
  linarith

theorem Scale.tail (w : Scale b H x ε q k l e h r) (hs : 80 ≤ x^(ε/2000))
    {j : ℕ} (hj : 4000 ≤ ε*((j-1:ℕ):ℝ)) :
    b.R*b.E*b.C*b.N*(40/slackY x ε)^(j-1) ≤ 1 := by
  have hx := zero_lt_one.trans w.large
  have hc := b.hc
  have hn := b.hn
  have hE := b.he
  have hR := b.hr
  have hY : 0 < slackY x ε := by unfold slackY; positivity
  have ht := slackY_ratio w.large hs
  calc
    _ ≤ b.C*b.C*b.N*(x^(-(ε/2000)))^(j-1) := by
      have h := w.short
      gcongr
    _ = x^((k+l)+(k+l)+l+(-(ε/2000))*((j-1:ℕ):ℝ)) := by
      rw [w.ec,w.ed,w.en,← Real.rpow_mul_natCast hx.le,← Real.rpow_add hx,
        ← Real.rpow_add hx,← Real.rpow_add hx,← Real.rpow_add hx]
    _ ≤ 1 := by
      rw [← Real.rpow_zero x]
      apply Real.rpow_le_rpow_of_exponent_le w.large.le
      linarith only [w.reg.product_hi,w.reg.order,w.reg.small,hj]

def smallCharge (b : Cell) (a : ℤ) (B : ℝ) (H : ℕ) (j : ℕ) (hj : 2 ≤ j) :=
  diagFactor b B H + 128*b.W*positiveBudget^2*
    (400*rowDivisors a H (b.E*b.N)+200*edgeRate j hj)

lemma Scale.overhead_le (w : Scale b H x ε q k l e h r) (hs : 80 ≤ x^(ε/2000))
    (a : ℤ) (B : ℝ) {j : ℕ} (hj : 2 ≤ j) (hsize : 4000 ≤ ε*((j-1:ℕ):ℝ)) :
    overhead b a B H (slackY x ε) j hj ≤ smallCharge b a B H j hj := by
  have hW := b.hw
  have ht := edgeRate_pos j hj
  unfold overhead edgeCharge smallCharge edgeFactor
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity))
  calc
    _ = 200*edgeRate j hj*(b.R*b.E*b.C*b.N*(40/slackY x ε)^(j-1)) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (w.tail hs hsize)

theorem Scale.grid {a : ℕ} (w : Scale b H x ε q k l e h r) (hs : 32 ≤ x^(ε/1000))
    (ha : 0 < a) (hma : 16*(a:ℝ) ≤ x^(ε/1000)) (hH : 1 ≤ H) (hN : 2 ≤ b.N)
    {t : ℕ × ℕ} {d : CRTLabel} (hd : (keyCell b t).Row d) :
    Rate.Grid (keyCell b t) a H (dualIndex b (slackY x ε) t) x ε q k l e h r := by
  have hr : 1 ≤ b.R := by rw [w.er]; exact Real.one_le_rpow w.large.le w.rpos
  have he : 1 ≤ b.E := by rw [w.ee]; exact Real.one_le_rpow w.large.le w.reg.switch_nonneg
  have h := (dualIndex_bounds (dualWidth_ge hd (slackY_one hs) hr he hN w.ec)).1
  refine ⟨w.reg,w.large,hs,ha,hma,hH,w.eh,w.er,w.ee,w.ed,w.en,w.ec,w.rpos,w.rhi,
    one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2),one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2),?_⟩
  push_cast
  rw [pow_succ']
  apply (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans_eq
  change 2*(slackY x ε*b.R*b.E^2/(keyCell b t).E₀*b.C/b.D) =
    x^(ε/1000)*b.R*b.E^2/(keyCell b t).E₀*b.N
  have hD := b.hd
  have hE₀ := (keyCell b t).he₀
  rw [slackY,w.ec]
  field_simp

def extra (b : Cell) (K E N : Finset ℕ) (a : ℤ) (H : ℕ) (Y ω : ℝ) (t : ℕ × ℕ) :=
  |surcharge (labelGroup K (E ×ˢ N) t) tag (keyCell b t)
    a.natAbs H (dualIndex b Y t) (bandIndex b H t) ω|

def factor (b : Cell) (K E N : Finset ℕ) (a : ℤ) (B : ℝ) (H : ℕ)
    (Y ω : ℝ) (j : ℕ) (hj : 2 ≤ j) :=
  smallCharge b a B H j hj + ∑ t ∈ keys K E N, extra b K E N a H Y ω t

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 6500 in
theorem Scale.price_rate {K E N : Finset ℕ} {a : ℤ}
    (w : Scale b H x ε q k l e h r)
    (hs : 32 ≤ x^(ε/1000)) (hs' : 80 ≤ x^(ε/2000))
    (ha : a ≠ 0) (hma : 16*(a.natAbs:ℝ) ≤ x^(ε/1000)) (hH : 1 ≤ H) (hN : 2 ≤ b.N)
    (hk : ∀ k ∈ K, Cell.interval b.R k) (he : ∀ e ∈ E, Cell.interval b.E e)
    (hn : ∀ n ∈ N, Cell.interval b.N n) (B ω : ℝ)
    {j : ℕ} (hj : 2 ≤ j) (hsize : 4000 ≤ ε*((j-1:ℕ):ℝ)) :
    b.R * price b K E N B a H (dualIndex b (slackY x ε)) (bandIndex b H) ω j hj ≤
      factor b K E N a B H (slackY x ε) ω j hj * x^(endpoint ε k l) := by
  have hx := zero_lt_one.trans w.large
  have hH' := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr ha)
  have hz (z : ℕ × ℕ) (h : z ∈ E ×ˢ N) :
      Cell.interval b.E z.1 ∧ Cell.interval b.N z.2 ∧ 1 < z.2 := by
    obtain ⟨hei,hni⟩ := mem_product.mp h
    exact ⟨he _ hei,hn _ hni,by exact_mod_cast (show (1:ℝ) < z.2 from
      (show (1:ℝ) < 2 by norm_num).trans_le (hN.trans (hn _ hni).1))⟩
  apply (physical_price w hN (slackY_one hs) hk he hn B a ω hj).trans
  rw [factor,add_mul,sum_mul]
  refine add_le_add (mul_le_mul_of_nonneg_right (w.overhead_le hs' a B hj hsize)
    (Real.rpow_pos_of_pos hx _).le) (sum_le_sum ?_)
  intro t ht
  obtain ⟨p,hp,hv⟩ := mem_image.mp ht
  have hr := grouped_row (b:=b) hk hz t
  have hgrid := w.grid hs hH' hma hH hN (hr p (mem_filter.mpr ⟨hp,hv⟩))
  have hrate := hgrid.offBill_rate hr tag_injective.injOn (fun _ _ => rfl) (bandIndex b H t) ω
  have hpow : x^(2*k+3*l-4*ε/5) ≤ x^(endpoint ε k l) := by
    apply Real.rpow_le_rpow_of_exponent_le w.large.le
    unfold endpoint
    linarith only [w.reg.pos]
  exact hrate.trans (mul_le_mul (le_abs_self _) hpow (Real.rpow_pos_of_pos hx _).le
    (abs_nonneg _))


structure Main (b : Cell) (a : ℤ) (m : ℕ) (x ε q k l e Q M : ℝ) : Prop where
  reg : Range ε q k l e (q+k+l-1+ε/50)
  large : 1 < x
  slack : 32 ≤ x^(ε/1000)
  reserve : 80 ≤ x^(ε/2000)
  height : (100*Real.exp 6*(4*Real.pi))^2*6*256 ≤ x^(ε/1000)
  nz : a ≠ 0
  small : 16*(a.natAbs:ℝ) ≤ x^(ε/1000)
  eqQ : Q = x^q
  mpos : 0 < M
  product : x^((1:ℝ)/2) ≤ M*b.D*b.N
  power : (2:ℝ)^m ≤ x^(q+k+l-1+ε/50)
  ed : b.D = x^k
  en : b.N = x^l
  ee : b.E = x^e
  ec : b.C = b.D*b.N
  upper : (2:ℝ)^m ≤ x^(ε/50)*Q/M

variable {a : ℤ} {m : ℕ} {Q M : ℝ}

namespace Main

variable (w : Main b a m x ε q k l e Q M)
include w

theorem xpos : 0 < x := zero_lt_one.trans w.large
theorem qpos : 0 < Q := by rw [w.eqQ]; exact Real.rpow_pos_of_pos w.xpos _

theorem one_E : 1 ≤ b.E := by rw [w.ee]; exact Real.one_le_rpow w.large.le w.reg.switch_nonneg

theorem two_N : 2 ≤ b.N := by
  rw [w.en]
  refine le_trans ((by norm_num : (2:ℝ) ≤ 32).trans w.slack) ?_
  exact Real.rpow_le_rpow_of_exponent_le w.large.le (by linarith only [w.reg.long,w.reg.small])

theorem tiny : (a.natAbs:ℝ) ≤ x^(ε/1000) := by
  linarith only [w.small,Nat.cast_nonneg (α:=ℝ) a.natAbs]

theorem drift : |(a:ℝ)/M| ≤ b.C := by
  rw [abs_div,abs_of_pos w.mpos,div_le_iff₀ w.mpos,w.ec,mul_comm _ M,← mul_assoc]
  apply le_trans _ w.product
  have h : |(a:ℝ)| = (a.natAbs:ℝ) := by rw [← Int.cast_abs,Int.abs_eq_natAbs]; simp
  rw [h]
  apply w.tiny.trans
  exact Real.rpow_le_rpow_of_exponent_le w.large.le (by linarith only [w.reg.small])

theorem room :
    (100*Real.exp 6*(4*Real.pi))^2 * (2*slackY x ε) * 6 * a.natAbs * 256 * x^(ε/50) ≤
      M*b.D*b.N := by
  have hx := w.xpos
  apply le_trans _ w.product
  calc
    _ = ((100*Real.exp 6*(4*Real.pi))^2 * 6 * 256)*x^(ε/1000)*(a.natAbs:ℝ)*x^(ε/50) := by
      unfold slackY
      ring
    _ ≤ x^(ε/1000)*x^(ε/1000)*x^(ε/1000)*x^(ε/50) := by
      have h₁ := w.height
      have h₂ := w.tiny
      gcongr
    _ ≤ x^((1:ℝ)/2) := by
      rw [← Real.rpow_add hx,← Real.rpow_add hx,← Real.rpow_add hx]
      exact Real.rpow_le_rpow_of_exponent_le w.large.le (by linarith only [w.reg.small])

theorem quotient {g : ℕ} (hg : g ∈ a.natAbs.divisors) :
    a/(g:ℤ) ≠ 0 ∧ 16*((a/(g:ℤ)).natAbs:ℝ) ≤ x^(ε/1000) := by
  have he := Int.ediv_mul_cancel (Int.natCast_dvd.mpr (Nat.dvd_of_mem_divisors hg) : (g:ℤ) ∣ a)
  have ha := w.nz
  constructor
  · intro h
    rw [h,zero_mul] at he
    exact ha he.symm
  have hh := congrArg Int.natAbs he
  rw [Int.natAbs_mul,Int.natAbs_natCast] at hh
  have hd : (a/(g:ℤ)).natAbs ≤ a.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr ha) ⟨g,hh.symm⟩
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd) (by norm_num)).trans w.small

theorem scale {g i t : ℕ} (hi : i ≤ m) (hg : g ∈ a.natAbs.divisors)
    (hu : (2:ℝ)^t*b.E*Q ≤ 6*g*b.C) :
    Scale (levelAt b t) (2^i) x ε q k l e (Real.logb x ((2:ℝ)^i))
      (Real.logb x ((2:ℝ)^t)) := by
  have hi' := log_power w.large (show 0 < (2:ℝ)^i by positivity)
  have ht' := log_power w.large (show 0 < (2:ℝ)^t by positivity)
  have hh : Real.logb x ((2:ℝ)^i) ≤ q+k+l-1+ε/50 := by
    apply (Real.rpow_le_rpow_left_iff w.large).mp
    rw [← hi']
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi).trans w.power
  have hs : Range ε q k l e (Real.logb x ((2:ℝ)^i)) :=
    ⟨w.reg.pos,w.reg.small,w.reg.qlo,w.reg.qhi,w.reg.order,w.reg.product,w.reg.switch,
      exponent_lower w.large (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) hi',hh,w.reg.region⟩
  refine ⟨hs,w.large,by simpa only [Nat.cast_pow,Nat.cast_ofNat] using hi',ht',
    w.ee,w.ed,w.en,w.ec,exponent_lower w.large (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) ht',?_⟩
  have hga := Nat.le_of_dvd (Int.natAbs_pos.mpr w.nz) (Nat.dvd_of_mem_divisors hg)
  have hsmall : 6*(g:ℝ) ≤ x^(ε/1000) := (mul_le_mul (by norm_num) (Nat.cast_le.mpr hga)
    (Nat.cast_nonneg _) (by norm_num)).trans w.small
  have hle := hu.trans (mul_le_mul_of_nonneg_right hsmall b.hc.le)
  rw [w.ec,w.ed,w.en,w.ee,w.eqQ,ht',← Real.rpow_add w.xpos,← Real.rpow_add w.xpos,
    ← Real.rpow_add w.xpos,← Real.rpow_add w.xpos] at hle
  linarith only [(Real.rpow_le_rpow_left_iff w.large).mp hle]

theorem twist {i : ℕ} {ω : ℝ} (hi : i ≤ m) (hw : |ω| ≤ 5*M/Q) :
    |ω| * (2:ℝ)^i ≤ 5*x^(ε/50) := by
  have hM := w.mpos
  have hQ := w.qpos
  calc
    _ ≤ 5*M/Q*(x^(ε/50)*Q/M) :=
      mul_le_mul hw ((pow_le_pow_right₀ (by norm_num) hi).trans w.upper)
        (by positivity) (by positivity)
    _ = _ := by field_simp

end Main


def exponent (ε : ℝ) := 47*ε/200

lemma factor_nonneg (b : Cell) (K E N : Finset ℕ) (a : ℤ) (B : ℝ) (H : ℕ)
    (Y ω : ℝ) (j : ℕ) (hj : 2 ≤ j) :
    0 ≤ factor b K E N a B H Y ω j hj := by
  have hW := b.hw
  have ht := edgeRate_pos j hj
  unfold factor smallCharge diagFactor rowDivisors extra
  positivity

lemma Main.square (w : Main b a m x ε q k l e Q M) :
    b.D^2*b.N*x^(endpoint ε k l) = (b.C^2/x^(exponent ε))^2 := by
  have hd (v : ℝ) : (x^v)^2 = x^(v+v) := by rw [sq,Real.rpow_add w.xpos]
  rw [w.ec,w.ed,w.en,← Real.rpow_add w.xpos k l,hd,hd,← Real.rpow_sub w.xpos,
    hd,← Real.rpow_add w.xpos,← Real.rpow_add w.xpos]
  unfold endpoint exponent
  congr 1
  ring

lemma Main.sqrt_bound {g t : ℕ} {F P W U B : ℝ}
    (w : Main b a m x ε q k l e Q M)
    (hW : 0 ≤ W) (hP : 0 ≤ P)
    (he : W ≤ 32*b.D^2*b.N*cap (4*b.C)*U^4*B^2)
    (hp : (2:ℝ)^t*P ≤ F*x^(endpoint ε k l)) :
    Real.sqrt (((shiftBand g t).card:ℝ)*W*P) ≤
      (8*b.C^2/x^(exponent ε))*Real.sqrt (cap (4*b.C)*U^4*B^2*F) := by
  have hc := card_of_window (show 0 < (2:ℝ)^t by positivity)
    (F:=shiftBand g t) (fun _ h => shift_window h)
  have hx := w.xpos
  have hD := b.hd
  have hN := b.hn
  have ht := cap_nonneg (4*b.C)
  have h : ((shiftBand g t).card:ℝ)*W*P ≤
      (8*b.C^2/x^(exponent ε))^2*(cap (4*b.C)*U^4*B^2*F) := by
    calc
      _ ≤ 2*(2:ℝ)^t*(32*b.D^2*b.N*cap (4*b.C)*U^4*B^2)*P :=
        mul_le_mul_of_nonneg_right (mul_le_mul hc he hW (by positivity)) hP
      _ = 64*(b.D^2*b.N)*(cap (4*b.C)*U^4*B^2)*((2:ℝ)^t*P) := by ring
      _ ≤ 64*(b.D^2*b.N)*(cap (4*b.C)*U^4*B^2)*(F*x^(endpoint ε k l)) :=
        mul_le_mul_of_nonneg_left hp (by positivity)
      _ = 64*(b.D^2*b.N*x^(endpoint ε k l))*(cap (4*b.C)*U^4*B^2*F) := by ring
      _ = _ := by rw [w.square]; ring
  exact (Real.sqrt_le_sqrt h).trans_eq (by rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)])

def ticket (b : Cell) (E N : Finset ℕ) (B : ℝ) (a : ℤ) (g t i : ℕ)
    (x ε ω : ℝ) (j : ℕ) (hj : 2 ≤ j) :=
  factor (levelAt b t) (shiftBand g t) E N (a/(g:ℤ)) B (2^i) (slackY x ε) ω j hj

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 6800 in
theorem originalE2_rate :
    ∃ T : ℝ, 0 < T ∧ ∀ {b : Cell} {C D E N : Finset ℕ} {η lam : ℕ → ℂ}
      {x ε q k l e Q M Δ U B : ℝ} {a : ℤ} {m : ℕ},
      Main b a m x ε q k l e Q M →
      (∀ c ∈ C, b.C ≤ (c:ℝ) ∧ (c:ℝ) ≤ 4*b.C) →
      (∀ d ∈ D, b.D ≤ (d:ℝ) ∧ (d:ℝ) ≤ 4*b.D) →
      (∀ e ∈ E, Cell.interval b.E e) → (∀ n ∈ N, Cell.interval b.N n) →
      (∀ d ∈ D, ∀ n ∈ N, d*n ∈ C) → 0 < Δ →
      0 ≤ U → 0 ≤ B → B^2 ≤ b.W → (∀ d ∈ D, ‖η d‖ ≤ U) → (∀ n ∈ N, ‖lam n‖ ≤ B) →
      ∀ {j : ℕ} (hj : 2 ≤ j), 4000 ≤ ε*((j-1:ℕ):ℝ) →
      originalE2 C E (signedBand m) Q M Δ a (convolution D N η lam) (cutoff m) = 0 ∨
      ∃ i ≤ m, ∃ g ∈ a.natAbs.divisors, ∃ t : ℕ,
        (g:ℝ)*Δ ≤ 12*(2:ℝ)^t*b.E*Q ∧ (2:ℝ)^t*b.E*Q ≤ 6*g*b.C ∧
        ∃ ω : ℝ, |ω| * (2:ℝ)^i ≤ 5*x^(ε/50) ∧
        ‖originalE2 C E (signedBand m) Q M Δ a (convolution D N η lam) (cutoff m)‖ ≤
          dyadLoss m a b.C * (release T Q b.C Δ (rowIndex b) *
            ((8*b.C^2/x^(exponent ε)) *
              Real.sqrt (cap (4*b.C)*U^4*B^2*ticket b E N B a g t i x ε ω j hj))) := by
  obtain ⟨T,hT,hprice⟩ := originalE2_price
  refine ⟨T,hT,?_⟩
  intro b C D E N η lam x ε q k l e Q M Δ U B a m w hc hd he hn hz hΔ hU hB hW hu hv j hj hj'
  rcases hprice (b:=b) (η:=η) hc hd he hn hz w.qpos w.mpos hΔ w.nz w.drift hB hW hv
      w.one_E w.two_N w.ec (slackY_one w.slack) (Real.rpow_pos_of_pos w.xpos _)
      w.upper w.room hj with hzero | ⟨i,hi,g,hg,t,hlo,hup,ω,hω,hpos,hbound⟩
  · exact .inl hzero
  have hw := w.scale hi hg hup
  have hfreq : 1 ≤ (2:ℕ)^i := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide))
  obtain ⟨ha,hsmall⟩ := w.quotient hg
  have hk : ∀ k ∈ shiftBand g t, Cell.interval (levelAt b t).R k := fun _ h => shift_window h
  have hp := hw.price_rate w.slack w.reserve ha hsmall hfreq w.two_N hk he hn B ω hj hj'
  have he' := energy_bound b.hc b.hd b.hn hU hB hc hd hn hz hu hv
  have hs := w.sqrt_bound (g:=g) (t:=t) (W:=energy C D N η lam) (by unfold energy; positivity) hpos he' hp
  have hl := loss_bound (b:=levelAt b t) hT.le w.qpos hΔ hlo (rowIndex b) w.ec
  have hr : 0 ≤ release T Q b.C Δ (rowIndex b) := by
    have hC := b.hc
    have hQ := w.qpos
    unfold release
    positivity
  refine .inr ⟨i,hi,g,hg,t,hlo,hup,ω,w.twist hi hω,hbound.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (mul_le_mul hl hs (Real.sqrt_nonneg _) hr)
    (by unfold dyadLoss; positivity)

end
end MaynardReduction.TripleCRT.Pricing


/- Section 18. Uniformly absorb all finite costs at the actual
E₂ parameters. The exponent in the final bound is epsilon over ten. -/
namespace MaynardReduction.TripleCRT.Pricing
open Finset Filter TripleSpectrum TripleSpectrum.Raised TripleSpectrum.Rate
open TripleSpectrum.Raised.Additive (positiveBudget)
open scoped Classical
noncomputable section

variable {b : Cell} {a : ℤ} {x ε q k l e Q M : ℝ} {m : ℕ}

def budget (x ε : ℝ) := x^(ε/1000)

theorem budget_pow {x : ℝ} (hx : 0 < x) (ε : ℝ) (n : ℕ) :
    (budget x ε)^n = x^((ε/1000)*n) := (Real.rpow_mul_natCast hx.le _ _).symm

theorem Main.extent (w : Main b a m x ε q k l e Q M) :
    32 ≤ x ∧ b.C ≤ x ∧ b.E ≤ x ∧ b.N ≤ x ∧ (2:ℝ)^m ≤ x ∧ (a.natAbs:ℝ) ≤ x := by
  have hh {u : ℝ} (hu : u ≤ 1) : x^u ≤ x := by
    conv_rhs => rw [← Real.rpow_one x]
    exact Real.rpow_le_rpow_of_exponent_le w.large.le hu
  have ht := hh (u:=ε/1000) (by linarith only [w.reg.small])
  refine ⟨w.slack.trans ht,?_,?_,?_,?_,w.tiny.trans ht⟩
  · rw [w.ec,w.ed,w.en,← Real.rpow_add w.xpos]
    exact hh (by linarith only [w.reg.product_hi,w.reg.small])
  · rw [w.ee]
    apply hh
    rw [w.reg.switch]
    exact max_le (by norm_num) (by linarith only [w.reg.long,w.reg.product_hi,w.reg.small])
  · rw [w.en]
    exact hh (by linarith only [w.reg.order,w.reg.product_hi,w.reg.small])
  apply w.power.trans
  exact hh (by linarith only [w.reg.qhi,w.reg.product_hi,w.reg.small])

variable {T : ℝ}

private lemma low {x : ℝ} (hx : 32 ≤ x) {y : ℝ} (hy : y ≤ x) (n : ℝ) (hn : 0 ≤ n) (hn' : n ≤ 32) :
    n*y ≤ x^(8:ℕ) := by
  have h1 : 1 ≤ x := le_trans (by norm_num) hx
  calc
    _ ≤ n*x := mul_le_mul_of_nonneg_left hy hn
    _ ≤ x*x := mul_le_mul_of_nonneg_right (hn'.trans hx) (zero_le_one.trans h1)
    _ ≤ _ := by rw [← sq]; exact pow_le_pow_right₀ h1 (by decide)

private lemma eight {x y u v z : ℝ} (hx : 32 ≤ x)
    (hy : y ≤ x) (hu : u ≤ x) (hv : v ≤ x) (hz : z ≤ x)
    (h₁ : 0 ≤ y) (h₂ : 0 ≤ u) (h₃ : 0 ≤ v) (h₄ : 0 ≤ z) :
    16*y*u*v*z ≤ x^(8:ℕ) := by
  have h1 : 1 ≤ x := le_trans (by norm_num) hx
  have h16 : 16 ≤ x := le_trans (by norm_num) hx
  calc
    _ ≤ x*x*x*x*x := by gcongr
    _ = x^5 := by ring
    _ ≤ _ := pow_le_pow_right₀ h1 (by decide)

private lemma cap_small (env : Ledger x T) {X : ℝ} (h : X ≤ x^(8:ℕ)) : cap X ≤ T := by
  have hd := Nat.floor_mono h
  have hc : (Icc 0 ⌊X⌋₊).Nonempty := ⟨0,mem_Icc.mpr ⟨le_rfl,Nat.zero_le _⟩⟩
  obtain ⟨n,hn,he⟩ := Finset.exists_mem_eq_sup _ hc (fun d : ℕ => d.divisors.card)
  unfold cap
  rw [he]
  exact env.divisor8 n ((Nat.cast_le.mpr ((mem_Icc.mp hn).2.trans hd)).trans
    (Nat.floor_le (by positivity)))

private lemma log_small (env : Ledger x T) {X : ℝ} (h : X ≤ x^(8:ℕ)) :
    (Nat.log 2 ⌊X⌋₊:ℝ)+1 ≤ T := by
  have hh := Nat.log_mono_right (b:=2) (Nat.floor_mono h)
  have hh' := env.log8
  push_cast at hh'
  exact (add_le_add (Nat.cast_le.mpr hh) le_rfl).trans hh'

lemma Main.dyads (w : Main b a m x ε q k l e Q M) (env : Ledger x T) :
    dyadLoss m a b.C ≤ 4*T^3 := by
  obtain ⟨hx,hc,_,_,hm,ha⟩ := w.extent
  have hm' : (m:ℝ)+1 ≤ T := by
    have h1 := env.dyads (2^m) (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide)))
      (show ((2^m:ℕ):ℝ) ≤ x^(16:ℕ) by
        push_cast
        exact hm.trans (le_self_pow₀ w.large.le (by decide)))
    rw [Nat.log_pow (by decide) m] at h1
    exact h1
  have ha' := env.divisor8 _ (ha.trans (le_self_pow₀ w.large.le (by decide)))
  have hc' := log_small env (low hx hc 4 (by norm_num) (by norm_num))
  have ht := env.one_le
  unfold dyadLoss
  calc
    _ ≤ 4*T*T*T := by gcongr
    _ = _ := by ring

def releaseCost (R : ℝ) := 20*R*245*481

lemma Main.variation (w : Main b a m x ε q k l e Q M) (env : Ledger x T)
    {R Δ : ℝ} (hr : 0 < R) (hΔ : 0 < Δ) (hd : b.C/Δ ≤ T^10) :
    release R Q b.C Δ (rowIndex b) ≤ releaseCost R * T^21/Q := by
  obtain ⟨hx,_,_,hn,_,_⟩ := w.extent
  have ht := env.one_le
  have ht' := one_le_pow₀ (n:=10) ht
  have hQ := w.qpos
  have hc := b.hc
  have hm : (rowIndex b:ℝ)+1 ≤ 2*T := by
    have h := log_small env (low hx hn 2 (by norm_num) (by norm_num))
    unfold rowIndex
    push_cast
    linarith
  have h₁ : 1+4*(60*b.C/Δ+1) ≤ 245*T^10 := by
    rw [mul_div_assoc]
    linarith
  have h₂ : 1+480*b.C/Δ ≤ 481*T^10 := by
    rw [mul_div_assoc]
    linarith
  unfold release
  calc
    _ ≤ 10/Q*(2*T)*(R*(245*T^10)*(481*T^10)) := by gcongr
    _ = _ := by unfold releaseCost; ring


def minorCost (j : ℕ) (hj : 2 ≤ j) :=
  3840*positiveBudget^2 + 128*positiveBudget^2*(400+200*edgeRate j hj)

lemma minorCost_nonneg (j : ℕ) (hj : 2 ≤ j) : 0 ≤ minorCost j hj := by
  have hr := edgeRate_pos j hj
  unfold minorCost
  positivity

lemma Main.minor (w : Main b a m x ε q k l e Q M) (env : Ledger x T)
    {B : ℝ} {g i t j : ℕ} (hi : i ≤ m) (hg : g ∈ a.natAbs.divisors)
    (hB : B^2 ≤ b.W) (hW : b.W ≤ T^10) (hj : 2 ≤ j) :
    smallCharge (levelAt b t) (a/(g:ℤ)) B (2^i) j hj ≤ minorCost j hj * T^12 := by
  obtain ⟨hx,_,he,hn,hh,_⟩ := w.extent
  have ht := env.one_le
  have hH : ((2^i:ℕ):ℝ) ≤ x := by
    push_cast
    exact (pow_le_pow_right₀ (by norm_num) hi).trans hh
  have hε : x^(ε/1000) ≤ x := by
    conv_rhs => rw [← Real.rpow_one x]
    exact Real.rpow_le_rpow_of_exponent_le w.large.le (by linarith only [w.reg.small])
  have ha : ((a/(g:ℤ)).natAbs:ℝ) ≤ x := by
    linarith only [(w.quotient hg).2,hε,Nat.cast_nonneg (α:=ℝ) (a/(g:ℤ)).natAbs]
  have hd : cap (8*((2^i:ℕ):ℝ)*b.E*b.N) ≤ T := by
    apply cap_small env
    apply le_trans _ (eight hx (show (1:ℝ) ≤ x by linarith) hH he hn
      zero_le_one (by positivity) b.he.le b.hn.le)
    rw [mul_one]
    have hE := b.he
    have hN := b.hn
    gcongr
    norm_num
  have hr : rowDivisors (a/(g:ℤ)) (2^i) (b.E*b.N) ≤ T := by
    apply cap_small env
    rw [← mul_assoc]
    exact eight hx ha hH he hn (by positivity) (by positivity) b.he.le b.hn.le
  have htail : 400*rowDivisors (a/(g:ℤ)) (2^i) (b.E*b.N)+200*edgeRate j hj ≤
      (400+200*edgeRate j hj)*T^2 := by
    have hh' := edgeRate_pos j hj
    rw [add_mul]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (hr.trans (le_self_pow₀ ht (by decide))) (by norm_num))
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ht))
  have hτ := cap_nonneg (8*((2^i:ℕ):ℝ)*b.E*b.N)
  have h₀ : 0 ≤ rowDivisors (a/(g:ℤ)) (2^i) (b.E*b.N) := by unfold rowDivisors; positivity
  have hw := b.hw
  have hb := hB.trans hW
  have hrate := edgeRate_pos j hj
  change 3840 * B^2 * positiveBudget^2 * cap (8*((2^i:ℕ):ℝ)*b.E*b.N)^2 +
    128*b.W*positiveBudget^2*(400*rowDivisors (a/(g:ℤ)) (2^i) (b.E*b.N)+200*edgeRate j hj) ≤ _
  calc
    _ ≤ 3840*T^10*positiveBudget^2*T^2 +
      128*T^10*positiveBudget^2*((400+200*edgeRate j hj)*T^2) := by gcongr
    _ = _ := by unfold minorCost; ring

lemma Main.key_count (w : Main b a m x ε q k l e Q M) (env : Ledger x T)
    {K E N : Finset ℕ} (he : ∀ e ∈ E, Cell.interval b.E e) (hn : ∀ n ∈ N, Cell.interval b.N n) :
    ((keys K E N).card:ℝ) ≤ T^2 := by
  obtain ⟨hx,_,he',hn',_,_⟩ := w.extent
  have h₁ := log_small env (low hx he' 2 (by norm_num) (by norm_num))
  have h₂ := log_small env (low hx hn' 2 (by norm_num) (by norm_num))
  apply (Nat.cast_le.mpr (cap_keys (K:=K) he hn)).trans
  push_cast
  rw [sq]
  exact mul_le_mul h₁ h₂ (by positivity) (zero_le_one.trans env.one_le)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 6000 in
lemma Main.fee (w : Main b a m x ε q k l e Q M) (env : Ledger x (budget x ε))
    {E N : Finset ℕ} (he : ∀ e ∈ E, Cell.interval b.E e) (hn : ∀ n ∈ N, Cell.interval b.N n)
    {g t i : ℕ} {ω : ℝ} (hi : i ≤ m) (hg : g ∈ a.natAbs.divisors)
    (hu : (2:ℝ)^t*b.E*Q ≤ 6*g*b.C) (hω : |ω| * (2:ℝ)^i ≤ 5*x^(ε/50))
    (hW : b.W ≤ (budget x ε)^10) {v : ℕ × ℕ} (hv : v ∈ keys (shiftBand g t) E N) :
    extra (levelAt b t) (shiftBand g t) E N (a/(g:ℤ)) (2^i) (slackY x ε) ω v ≤
      (budget x ε)^200 := by
  have hfreq : (1:ℕ) ≤ 2^i := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide))
  have ha := w.quotient hg
  have hk : ∀ k ∈ shiftBand g t, Cell.interval (levelAt b t).R k := fun _ h => shift_window h
  have hz (z : ℕ × ℕ) (h : z ∈ E ×ˢ N) :
      Cell.interval (levelAt b t).E z.1 ∧ Cell.interval (levelAt b t).N z.2 ∧ 1 < z.2 := by
    obtain ⟨hei,hni⟩ := mem_product.mp h
    exact ⟨he _ hei,hn _ hni,by exact_mod_cast (show (1:ℝ) < z.2 from
      (show (1:ℝ) < 2 by norm_num).trans_le (w.two_N.trans (hn _ hni).1))⟩
  obtain ⟨p,hp,hv'⟩ := mem_image.mp hv
  have hr := grouped_row (b:=levelAt b t) hk hz v
  have hgrid := (w.scale hi hg hu).grid w.slack (Int.natAbs_pos.mpr ha.1) ha.2 hfreq w.two_N
    (hr p (mem_filter.mpr ⟨hp,hv'⟩))
  have hω' : |ω| * ((2^i:ℕ):ℝ) ≤ x^(21*ε/1000) := by
    push_cast
    apply hω.trans
    rw [show 21*ε/1000 = ε/1000+ε/50 by ring,Real.rpow_add w.xpos]
    exact mul_le_mul_of_nonneg_right (le_trans (by norm_num) w.slack)
      (Real.rpow_pos_of_pos w.xpos _).le
  have hW' : b.W ≤ x^(ε/100) := by
    rw [budget_pow w.xpos] at hW
    exact hW.trans_eq (by congr 1; norm_num <;> ring)
  unfold extra
  rw [abs_of_nonneg (surcharge_nonneg _ _ _ _ _ _ _ _),budget_pow w.xpos]
  exact (hgrid.surcharge_save env hr hW' hω' (hgrid.band_small env)).trans_eq
    (by congr 1; norm_num <;> ring)

set_option maxHeartbeats 1000000 in
lemma Main.ticket_le (w : Main b a m x ε q k l e Q M) (env : Ledger x (budget x ε))
    {E N : Finset ℕ} (he : ∀ e ∈ E, Cell.interval b.E e) (hn : ∀ n ∈ N, Cell.interval b.N n)
    {B ω : ℝ} {g i t j : ℕ} (hi : i ≤ m) (hg : g ∈ a.natAbs.divisors)
    (hu : (2:ℝ)^t*b.E*Q ≤ 6*g*b.C) (hω : |ω| * (2:ℝ)^i ≤ 5*x^(ε/50))
    (hB : B^2 ≤ b.W) (hW : b.W ≤ (budget x ε)^10) (hj : 2 ≤ j) :
    ticket b E N B a g t i x ε ω j hj ≤
      (minorCost j hj + 1) * (budget x ε)^202 := by
  let T := budget x ε
  have ht : 1 ≤ T := env.one_le
  have hk := w.key_count (K:=shiftBand g t) env he hn
  have hf : (∑ v ∈ keys (shiftBand g t) E N,
      extra (levelAt b t) (shiftBand g t) E N (a/(g:ℤ)) (2^i) (slackY x ε) ω v) ≤ T^202 := by
    apply le_trans (b:=∑ _v ∈ keys (shiftBand g t) E N, T^200) (sum_le_sum fun v hv =>
      w.fee env he hn hi hg hu hω hW hv)
    rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ T^200)).trans_eq
      (pow_add T 2 200).symm
  have hl := w.minor (t:=t) env hi hg hB hW hj
  unfold ticket factor
  rw [add_mul,one_mul]
  exact add_le_add (hl.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ ht (by decide)) (minorCost_nonneg _ _))) hf


def fullCost (R : ℝ) (j : ℕ) (hj : 2 ≤ j) := 32*releaseCost R*Real.sqrt (minorCost j hj+1)

lemma fullCost_pos {R : ℝ} (hR : 0 < R) (j : ℕ) (hj : 2 ≤ j) : 0 < fullCost R j hj := by
  have hn := minorCost_nonneg j hj
  unfold fullCost releaseCost
  positivity

lemma envelope_root {c B F : ℝ} {j : ℕ} (hj : 2 ≤ j) (ht : 1 ≤ T)
    (hc : 0 ≤ c) (hc' : c ≤ T) (hB : B^2 ≤ T^10) (hf : F ≤ (minorCost j hj+1)*T^202) :
    Real.sqrt (c*(T^2)^4*B^2*F) ≤ Real.sqrt (minorCost j hj+1)*T^111 := by
  have hm := minorCost_nonneg j hj
  have ht' := zero_lt_one.trans_le ht
  have he : c*(T^2)^4*B^2*F ≤ (minorCost j hj+1)*(T^111)^2 := by
    calc
      _ ≤ T*(T^2)^4*T^10*((minorCost j hj+1)*T^202) := by
        apply le_trans (mul_le_mul_of_nonneg_left hf (by positivity))
        gcongr
      _ = (minorCost j hj+1)*T^221 := by ring
      _ ≤ (minorCost j hj+1)*T^222 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by decide)) (by positivity)
      _ = _ := by rw [← pow_mul]
  exact (Real.sqrt_le_sqrt he).trans_eq
    (by rw [Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)])

lemma Main.envelope {j : ℕ} (w : Main b a m x ε q k l e Q M) (env : Ledger x (budget x ε))
    {R B Δ F : ℝ} (hR : 0 < R) (hj : 2 ≤ j) (hΔ : 0 < Δ)
    (hd : b.C/x^(ε/100) ≤ Δ) (hB : B^2 ≤ (budget x ε)^10)
    (hf : F ≤ (minorCost j hj+1)*(budget x ε)^202) :
    dyadLoss m a b.C * (release R Q b.C Δ (rowIndex b) *
      ((8*b.C^2/x^(exponent ε)) * Real.sqrt (cap (4*b.C)*(budget x ε ^ 2)^4*B^2*F))) ≤
        fullCost R j hj * b.C^2/(Q*x^(ε/10)) := by
  let T := budget x ε
  have hT : 0 < T := zero_lt_one.trans_le env.one_le
  have ht10 : x^(ε/100) = T^10 := by
    unfold T
    rw [budget_pow w.xpos]
    congr 1
    norm_num; ring
  have ht100 : x^(ε/10) = T^100 := by
    unfold T
    rw [budget_pow w.xpos]
    congr 1
    norm_num; ring
  have ht235 : x^(exponent ε) = T^235 := by
    unfold T exponent
    rw [budget_pow w.xpos]
    congr 1
    norm_num; ring
  have hx := w.xpos
  have hQ := w.qpos
  have hC := b.hc
  have hΔ' : b.C/Δ ≤ T^10 := by
    rw [ht10] at hd
    exact (div_le_iff₀ hΔ).mpr ((div_le_iff₀ (by positivity)).mp hd |>.trans_eq (mul_comm _ _))
  have h₁ := w.dyads env
  have h₂ := w.variation env hR hΔ hΔ'
  have hcost : 0 < releaseCost R := by unfold releaseCost; positivity
  have h₃ := envelope_root hj env.one_le (cap_nonneg _)
    (cap_small env (low w.extent.1 w.extent.2.1 4 (by norm_num) (by norm_num))) hB hf
  have hrelease : 0 ≤ release R Q b.C Δ (rowIndex b) := by unfold release; positivity
  rw [ht235,ht100]
  calc
    _ ≤ 4*T^3 * (releaseCost R*T^21/Q *
        ((8*b.C^2/T^235) * (Real.sqrt (minorCost j hj+1)*T^111))) := by
      exact mul_le_mul h₁ (mul_le_mul h₂
        (mul_le_mul_of_nonneg_left h₃ (by positivity)) (by positivity) (by positivity))
          (by positivity) (by positivity)
    _ = _ := by unfold fullCost; field_simp; ring

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 6500 in
theorem signed_e2_uniform {ε : ℝ} (hε : 0 < ε) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ᶠ x : ℝ in atTop,
      ∀ {b : Cell} {C D E N : Finset ℕ} {η lam : ℕ → ℂ} {q k l e Q M Δ B : ℝ} {a : ℤ} {m : ℕ},
      Main b a m x ε q k l e Q M →
      (∀ c ∈ C, b.C ≤ (c:ℝ) ∧ (c:ℝ) ≤ 4*b.C) →
      (∀ d ∈ D, b.D ≤ (d:ℝ) ∧ (d:ℝ) ≤ 4*b.D) →
      (∀ e ∈ E, Cell.interval b.E e) → (∀ n ∈ N, Cell.interval b.N n) →
      (∀ d ∈ D, ∀ n ∈ N, d*n ∈ C) → b.C/x^(ε/100) ≤ Δ →
      0 ≤ B → B^2 ≤ b.W → b.W ≤ x^(ε/100) →
      (∀ d ∈ D, ‖η d‖ ≤ x^(ε/500)) → (∀ n ∈ N, ‖lam n‖ ≤ B) →
      ‖originalE2 C E (signedBand m) Q M Δ a (convolution D N η lam) (cutoff m)‖ ≤
        C₀*b.C^2/(Q*x^(ε/10)) := by
  obtain ⟨R,hR,hrate⟩ := originalE2_rate
  let j := ⌈4000/ε⌉₊+2
  have hj : 2 ≤ j := by unfold j; omega
  have hsize : 4000 ≤ ε*((j-1:ℕ):ℝ) := by
    have hle : 4000/ε ≤ ((j-1:ℕ):ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (by unfold j; omega))
    rw [mul_comm]
    exact (div_le_iff₀ hε).mp hle
  refine ⟨fullCost R j hj,fullCost_pos hR j hj,?_⟩
  filter_upwards [ledger_eventually hε] with x env
  intro b C D E N η lam q k l e Q M Δ B a m w hc hd he hn hz hΔ hB hB' hW hu hv
  have hx := w.xpos
  have hQ := w.qpos
  have hC := b.hc
  have hΔ' : 0 < Δ := lt_of_lt_of_le (by positivity) hΔ
  have hU : x^(ε/500) = (budget x ε)^2 := by
    rw [budget_pow hx]
    congr 1
    norm_num <;> ring
  have hW' : b.W ≤ (budget x ε)^10 := by
    rw [budget_pow hx]
    exact hW.trans_eq (by congr 1; norm_num <;> ring)
  rw [hU] at hu
  have hF := fullCost_pos hR j hj
  rcases hrate w hc hd he hn hz hΔ' (sq_nonneg (budget x ε)) hB hB' hu hv hj hsize with
    hzero | ⟨i,hi,g,hg,t,_,hup,ω,hω,hbound⟩
  · rw [hzero,norm_zero]
    positivity
  have ht := w.ticket_le env he hn hi hg hup hω hB' hW' hj
  exact hbound.trans (w.envelope env hR hj hΔ' hΔ (hB'.trans hW') ht)


/- Return to the hard two-sided band used by the physical Poisson
step. This comparison is before squaring, so no unsmoothed edge is
fed into the spectral estimate. -/
def fullBand (H : ℕ) := (Icc (-(H:ℤ)) (H:ℤ)).erase 0

private lemma uniform {ι : Type*} {I : Finset ι} {f : ι → ℂ} {L V : ℝ}
    (hi : (I.card:ℝ) ≤ L) (hv : 0 ≤ V) (hf : ∀ i ∈ I, ‖f i‖ ≤ V) :
    ‖∑ i ∈ I, f i‖ ≤ L*V := by
  refine (norm_sum_le _ _).trans ((sum_le_sum hf).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hi hv

lemma band_embeds {H m : ℕ} (h : H ≤ 2^m) {n : ℤ} (hn : n ∈ fullBand H) :
    n ∈ signedBand m ∧ cutoff m n = 1 := by
  obtain ⟨hz,h₀⟩ := mem_erase.mp hn
  obtain ⟨hl,hr⟩ := mem_Icc.mp h₀
  have hh : n ∈ Icc (-((2^m:ℕ):ℤ)) ((2^m:ℕ):ℤ) :=
    mem_Icc.mpr ⟨by omega,by omega⟩
  obtain ⟨hi,hc⟩ := inner_mem hh
  exact ⟨(mem_insert.mp hi).resolve_left hz,hc⟩

lemma packet_tail {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ {x ξ : ℝ}, 1 < x → x^(ε/100) ≤ 3*|ξ| →
      ‖hat ξ‖ ≤ A/x^12 := by
  let k := ⌈1200/ε⌉₊
  obtain ⟨C,hC,hc⟩ := FactorRow.packetHat_decay k
  refine ⟨3^k*C,by positivity,?_⟩
  intro x ξ hx hξ
  have hx' := zero_lt_one.trans hx
  have hpow : x^(12:ℕ) ≤ 3^k*|ξ|^k := by
    have hs : 1200 ≤ (k:ℝ)*ε := (div_le_iff₀ hε).mp (Nat.le_ceil _)
    calc
      _ = x^(12:ℝ) := by norm_cast
      _ ≤ x^((ε/100)*k) := Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)
      _ = (x^(ε/100))^k := Real.rpow_mul_natCast hx'.le _ _
      _ ≤ _ := by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hξ k
  rw [hat_eq_packetHat,le_div_iff₀ (by positivity),mul_comm]
  apply (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hc ξ) (by positivity)

lemma Main.raw_q_tail {A : ℝ} (w : Main b a m x ε q k l e Q M) (hA : 0 < A)
    (hf : ∀ {x ξ : ℝ}, 1 < x → x^(ε/100) ≤ 3*|ξ| → ‖hat ξ‖ ≤ A/x^12)
    {H : ℕ} (hH : x^(ε/100)*Q/M ≤ (H:ℝ)+1) {n : ℤ} (hn : (H:ℝ)+1 ≤ |(n:ℝ)|)
    (c d f : ℕ) : ‖originalQ Q M a c d f n‖ ≤ 3*x*(A/x^12) := by
  have hx := w.xpos
  have hQ := w.qpos
  have hM := w.mpos
  have hq : Q ≤ x := by
    conv_rhs => rw [← Real.rpow_one x]
    rw [w.eqQ]
    exact Real.rpow_le_rpow_of_exponent_le w.large.le (by linarith only [w.reg.qhi])
  unfold originalQ
  refine uniform ?_ (by positivity) ?_
  swap
  · intro r hr
    obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_filter.mp hr).1
    have h₁ : (1:ℝ) ≤ r := by exact_mod_cast hl
    have h₂ : (r:ℝ) ≤ 3*Q := (Nat.cast_le.mpr hu).trans (Nat.floor_le (by positivity))
    have hξ : x^(ε/100) ≤ 3*|(n:ℝ)*M/r| := by
      rw [abs_div,abs_mul,abs_of_pos hM,abs_of_nonneg (Nat.cast_nonneg r : (0:ℝ) ≤ r),← mul_div_assoc,
        le_div_iff₀ (zero_lt_one.trans_le h₁)]
      calc
        _ ≤ x^(ε/100)*(3*Q) := mul_le_mul_of_nonneg_left h₂ (by positivity)
        _ ≤ _ := by linarith only [(div_le_iff₀ hM).mp (hH.trans hn)]
    have hβ : ‖beta ((r:ℝ)/Q)‖ ≤ 1 := by
      rw [beta,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (FactorRow.bump_bounds _).1]
      exact (FactorRow.bump_bounds _).2
    rw [norm_mul,FactorRow.exponential_norm,mul_one,arch_at_q hQ,norm_div,norm_mul,
      Complex.norm_natCast]
    exact (div_le_self (by positivity) h₁).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hβ).trans (hf w.large hξ))
  apply (Nat.cast_le.mpr (card_filter_le _ _)).trans
  rw [Nat.card_Icc,Nat.add_sub_cancel]
  exact (Nat.floor_le (by positivity)).trans (mul_le_mul_of_nonneg_left hq (by norm_num))

lemma Main.coefficient_tail {A : ℝ} (w : Main b a m x ε q k l e Q M) (hA : 0 < A)
    (hf : ∀ {x ξ : ℝ}, 1 < x → x^(ε/100) ≤ 3*|ξ| → ‖hat ξ‖ ≤ A/x^12)
    {H : ℕ} (hH : x^(ε/100)*Q/M ≤ (H:ℝ)+1) (hm : H ≤ 2^m) (c d f : ℕ) :
    ‖coefficient Q M a (signedBand m) (cutoff m) c d f -
      coefficient Q M a (fullBand H) (fun _ => 1) c d f‖ ≤
        4*x*(3*x*(A/x^12)) := by
  have hx := w.xpos
  have hs : fullBand H ⊆ signedBand m := fun _ hn => (band_embeds hm hn).1
  have he : coefficient Q M a (signedBand m) (cutoff m) c d f =
      (∑ n ∈ signedBand m \ fullBand H, cutoff m n * originalQ Q M a c d f n) +
      coefficient Q M a (fullBand H) (fun _ => 1) c d f := by
    unfold coefficient
    rw [← sum_sdiff hs]
    congr 1
    exact sum_congr rfl (fun n hn => by rw [(band_embeds hm hn).2])
  rw [he,add_sub_cancel_right]
  refine uniform ?_ (by positivity) ?_
  swap
  · intro n hn
    obtain ⟨hi,hno⟩ := mem_sdiff.mp hn
    have hn' : (H:ℝ)+1 ≤ |(n:ℝ)| := by
      have hz : n ≠ 0 := fun hh => zero_not_signedBand m (hh ▸ hi)
      have hh : n ∉ Icc (-(H:ℤ)) (H:ℤ) := fun h => hno (mem_erase.mpr ⟨hz,h⟩)
      rw [mem_Icc] at hh
      have h₁ := le_abs_self n
      have h₂ := neg_le_abs n
      exact_mod_cast (show (H:ℤ)+1 ≤ |n| by omega)
    have hcut : ‖cutoff m n‖ ≤ 1 := by
      rw [cutoff,Complex.norm_real,Real.norm_eq_abs]
      exact abs_freqCutoff_le_one _
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hcut).trans (w.raw_q_tail hA hf hH hn' c d f)
  have hcard : (signedBand m).card ≤ 4*2^m := by
    have hfreq : (positiveFreq (2^m)).card = 2*2^m := by unfold positiveFreq; rw [Int.card_Icc]; omega
    unfold signedBand
    apply (card_union_le _ _).trans
    apply (Nat.add_le_add_left card_image_le _).trans
    rw [hfreq]
    omega
  have hh := (card_le_card (sdiff_subset (s:=signedBand m) (t:=fullBand H))).trans hcard
  apply (Nat.cast_le.mpr hh).trans
  push_cast
  exact mul_le_mul_of_nonneg_left w.extent.2.2.2.2.1 (by norm_num)


lemma Main.conv_bound {D N : Finset ℕ} {η lam : ℕ → ℂ}
    (w : Main b a m x ε q k l e Q M)
    (hd : ∀ d ∈ D, b.D ≤ (d:ℝ) ∧ (d:ℝ) ≤ 4*b.D)
    (hn : ∀ n ∈ N, Cell.interval b.N n)
    (hu : ∀ d ∈ D, ‖η d‖ ≤ x) (hv : ∀ n ∈ N, ‖lam n‖ ≤ x)
    (c : ℕ) : ‖convolution D N η lam c‖ ≤ 8*x^3 := by
  have hx := w.xpos
  have hD := b.hd
  have hN := b.hn
  have hc := card_of_size (show 0 < 4*b.D by positivity) (F:=D)
    (fun d h => ⟨Nat.cast_pos.mp (hD.trans_le (hd _ h).1),(hd _ h).2⟩)
  calc
    _ ≤ 4*b.D*(2*b.N*(x*x)) := by
      unfold convolution
      refine uniform hc (by positivity) fun d h => uniform (card_of_window b.hn hn)
        (by positivity) fun n hi => ?_
      split
      · rw [norm_mul]
        exact mul_le_mul (hu _ h) (hv _ hi) (norm_nonneg _) hx.le
      rw [norm_zero]
      positivity
    _ = 8*b.C*x^2 := by rw [w.ec]; ring
    _ ≤ 8*x*x^2 := by
      have := w.extent.2.1
      gcongr
    _ = _ := by ring

set_option maxHeartbeats 1300000 in
lemma Main.hard_error {C D E N : Finset ℕ} {η lam : ℕ → ℂ} {A : ℝ}
    (w : Main b a m x ε q k l e Q M) (hA : 0 < A)
    (hf : ∀ {x ξ : ℝ}, 1 < x → x^(ε/100) ≤ 3*|ξ| → ‖hat ξ‖ ≤ A/x^12)
    (hc : ∀ c ∈ C, b.C ≤ (c:ℝ) ∧ (c:ℝ) ≤ 4*b.C)
    (hd : ∀ d ∈ D, b.D ≤ (d:ℝ) ∧ (d:ℝ) ≤ 4*b.D)
    (he : ∀ f ∈ E, Cell.interval b.E f) (hn : ∀ n ∈ N, Cell.interval b.N n)
    (hu : ∀ d ∈ D, ‖η d‖ ≤ x) (hv : ∀ n ∈ N, ‖lam n‖ ≤ x)
    {H : ℕ} (hH : x^(ε/100)*Q/M ≤ (H:ℝ)+1) (hm : H ≤ 2^m) (Δ : ℝ) :
    ‖originalE2 C E (signedBand m) Q M Δ a (convolution D N η lam) (cutoff m) -
      originalE2 C E (fullBand H) Q M Δ a (convolution D N η lam) (fun _ => 1)‖ ≤
        (24576*A)*b.C^2/(Q*x^(ε/10)) := by
  have hx := w.xpos
  have hQ := w.qpos
  have hC := b.hc
  have hcc := card_of_size (show 0 < 4*b.C by positivity) (F:=C)
    (fun c h => ⟨Nat.cast_pos.mp (hC.trans_le (hc _ h).1),(hc _ h).2⟩)
  have hec : (E.card:ℝ) ≤ 2*x := (card_of_window b.he he).trans
    (mul_le_mul_of_nonneg_left w.extent.2.2.1 (by norm_num))
  have hco := w.conv_bound hd hn hu hv
  calc
    _ ≤ 4*b.C*(4*b.C*(8*x^3*(2*x*(8*x^3*(4*x*(3*x*(A/x^12))))))) := by
      unfold originalE2
      rw [← sum_sub_distrib]
      refine uniform hcc (by positivity) fun c _ => ?_
      rw [← sum_sub_distrib]
      refine uniform hcc (by positivity) fun d _ => ?_
      rw [← mul_sub,norm_mul,norm_star]
      refine mul_le_mul (hco d) ?_ (norm_nonneg _) (by positivity)
      rw [← sum_sub_distrib]
      refine uniform hec (by positivity) fun f _ => ?_
      by_cases hΔ : Δ ≤ |(c:ℝ)-d|
      · rw [ite_eq_left hΔ,ite_eq_left hΔ,← mul_sub,norm_mul]
        exact mul_le_mul (hco c) (w.coefficient_tail hA hf hH hm c d f) (norm_nonneg _) (by positivity)
      simp only [hΔ,ite_false,sub_zero,norm_zero]
      positivity
    _ = (24576*A)*b.C^2/x^3 := by field_simp; ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      rw [w.eqQ,← Real.rpow_add hx]
      have hq : q+ε/10 ≤ 3 := by linarith only [w.reg.qhi,w.reg.small]
      exact (Real.rpow_le_rpow_of_exponent_le w.large.le hq).trans_eq (by norm_cast)


def terminal (H : ℕ) := Nat.log 2 H + 1

lemma frame {c₁ : ℝ} {H : ℕ} (hc : 0 < c₁) (hx : 1 < x)
    (hr : Range ε q k l e (q+k+l-1+ε/50)) (hQ : Q = x^q) (hM : 0 < M)
    (hd : b.D = x^k) (hn : b.N = x^l)
    (hsize : c₁*x ≤ M*b.D*b.N) (hH : 0 < H) (hh : (H:ℝ) ≤ Q/M*x^(ε/100))
    (h₂ : 2 ≤ x^(ε/100)) (h₁ : 2/c₁ ≤ x^(ε/100)) :
    x^((1:ℝ)/2) ≤ M*b.D*b.N ∧ (2:ℝ)^(terminal H) ≤ x^(q+k+l-1+ε/50) ∧
      (2:ℝ)^(terminal H) ≤ x^(ε/50)*Q/M := by
  have hx' := zero_lt_one.trans hx
  have hQ' : 0 < Q := hQ.symm ▸ Real.rpow_pos_of_pos hx' _
  have hy := Real.rpow_pos_of_pos hx' (ε/100)
  have hmid : 2*x ≤ x^(ε/100)*(M*b.D*b.N) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hsize hy.le)
    exact (mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp h₁) hx'.le).trans_eq (mul_assoc _ _ _)
  have hpow : (2:ℝ)^(terminal H) ≤ 2*(Q/M*x^(ε/100)) := by
    rw [terminal,pow_succ']
    exact mul_le_mul_of_nonneg_left
      ((show (2:ℝ)^Nat.log 2 H ≤ H by exact_mod_cast Nat.pow_log_le_self 2 hH.ne').trans hh)
      (by norm_num)
  constructor
  · apply (mul_le_mul_iff_right₀ hy).mp
    apply le_trans _ hmid
    rw [← Real.rpow_add hx']
    have hb := Real.rpow_le_rpow_of_exponent_le hx.le
      (by linarith only [hr.small] : ε/100+(1:ℝ)/2 ≤ 1)
    rw [Real.rpow_one] at hb
    linarith
  refine ⟨hpow.trans ?_,hpow.trans ?_⟩
  · calc
      _ ≤ Q*x^(ε/100)*x^(ε/100)*(b.D*b.N)/x := by
        rw [div_mul_eq_mul_div,← mul_div_assoc,div_le_div_iff₀ hM hx']
        exact (le_of_eq (by ring : 2*(Q*x^(ε/100))*x = Q*x^(ε/100)*(2*x))).trans
          ((mul_le_mul_of_nonneg_left hmid (by positivity)).trans_eq (by ring))
      _ = _ := by
        rw [hQ,hd,hn,← Real.rpow_add hx',← Real.rpow_add hx',
          ← Real.rpow_add hx',← Real.rpow_add hx']
        conv_lhs =>
          arg 2
          rw [← Real.rpow_one x]
        rw [← Real.rpow_sub hx']
        congr 1
        ring
  calc
    _ ≤ x^(ε/100)*(Q/M*x^(ε/100)) :=
      mul_le_mul_of_nonneg_right h₂ (by positivity)
    _ = _ := by rw [show ε/50 = ε/100+ε/100 by ring,Real.rpow_add hx']; ring

def withWeight (b : Cell) (W : ℝ) : Cell := { b with W := W^2, hw := sq_nonneg _ }

lemma e2_zero (C E : Finset ℕ) (Q M Δ : ℝ) (a : ℤ) (A : ℕ → ℂ) :
    originalE2 C E (fullBand 0) Q M Δ a A (fun _ => 1) = 0 := by
  simp [originalE2,fullBand,coefficient]

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 6900 in
theorem hard_e2_uniform {a : ℤ} {ε c₁ : ℝ} (ha : a ≠ 0) (hε : 0 < ε) (h₁ : 0 < c₁) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ᶠ x : ℝ in atTop,
      ∀ {b : Cell} {C D E N : Finset ℕ} {η lam : ℕ → ℂ} {q k l e Q M Δ : ℝ} {H : ℕ},
      Range ε q k l e (q+k+l-1+ε/50) →
      Q = x^q → b.D = x^k → b.N = x^l → b.E = x^e → b.C = b.D*b.N →
      0 < M → c₁*x ≤ M*b.D*b.N → b.C/x^(ε/100) ≤ Δ →
      Q/M*x^(ε/100)-1 ≤ (H:ℝ) → (H:ℝ) ≤ Q/M*x^(ε/100) →
      (∀ c ∈ C, b.C ≤ (c:ℝ) ∧ (c:ℝ) ≤ 4*b.C) →
      (∀ d ∈ D, b.D ≤ (d:ℝ) ∧ (d:ℝ) ≤ 4*b.D) →
      (∀ e ∈ E, Cell.interval b.E e) → (∀ n ∈ N, Cell.interval b.N n) →
      (∀ d ∈ D, ∀ n ∈ N, d*n ∈ C) →
      (∀ d ∈ D, ‖η d‖ ≤ x^(ε/500)) → (∀ n ∈ N, ‖lam n‖ ≤ x^(ε/500)) →
      ‖originalE2 C E (fullBand H) Q M Δ a (convolution D N η lam) (fun _ => 1)‖ ≤
        C₀*b.C^2/(Q*x^(ε/10)) := by
  obtain ⟨C₀,hC₀,hsmooth⟩ := signed_e2_uniform hε
  obtain ⟨A,hA,hf⟩ := packet_tail hε
  refine ⟨C₀+24576*A,by positivity,?_⟩
  have hT := tendsto_rpow_atTop (by positivity : 0 < ε/1000)
  have hU := tendsto_rpow_atTop (by positivity : 0 < ε/2000)
  have hV := tendsto_rpow_atTop (by positivity : 0 < ε/100)
  filter_upwards [hsmooth,eventually_gt_atTop (1:ℝ),hT.eventually (eventually_ge_atTop 32),
    hU.eventually (eventually_ge_atTop 80),
    hT.eventually (eventually_ge_atTop ((100*Real.exp 6*(4*Real.pi))^2*6*256)),
    hT.eventually (eventually_ge_atTop (16*(a.natAbs:ℝ))),
    hV.eventually (eventually_ge_atTop 2),hV.eventually (eventually_ge_atTop (2/c₁))]
      with x hmain hx hslack hreserve hheight hsmall h₂ hratio
  intro b C D E N η lam q k l e Q M Δ H hreg hQ hD hN hE hc hM hsize hΔ hlo hhi
    hC hd he hn hz hu hv
  have hx' := zero_lt_one.trans hx
  have hQ' : 0 < Q := hQ.symm ▸ Real.rpow_pos_of_pos hx' _
  by_cases h0 : H = 0
  · rw [h0,e2_zero,norm_zero]
    positivity
  obtain ⟨hprod,hpower,hupper⟩ :=
    frame h₁ hx hreg hQ hM hD hN hsize (Nat.pos_of_ne_zero h0) hhi h₂ hratio
  let m := terminal H
  let V := x^(ε/500)
  have hV' := Real.rpow_pos_of_pos hx' (ε/500)
  have w : Main (withWeight b V) a m x ε q k l e Q M :=
    ⟨hreg,hx,hslack,hreserve,hheight,ha,hsmall,hQ,hM,hprod,hpower,hD,hN,hE,hc,hupper⟩
  have hW : V^2 ≤ x^(ε/100) := by
    unfold V
    rw [sq,← Real.rpow_add hx']
    exact Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)
  have hs := hmain w hC hd he hn hz hΔ hV'.le le_rfl hW hu hv
  have hVx : V ≤ x := by
    conv_rhs => rw [← Real.rpow_one x]
    exact Real.rpow_le_rpow_of_exponent_le hx.le (by linarith only [hreg.small])
  have ht : x^(ε/100)*Q/M ≤ (H:ℝ)+1 := by
    rw [show x^(ε/100)*Q/M = Q/M*x^(ε/100) by ring]
    linarith
  have hm : H ≤ 2^m := (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) H).le
  have herr := w.hard_error hA hf hC hd he hn
    (fun d h => (hu d h).trans hVx) (fun n h => (hv n h).trans hVx) ht hm Δ
  let Z := originalE2 C E (signedBand m) Q M Δ a (convolution D N η lam) (cutoff m)
  let L := originalE2 C E (fullBand H) Q M Δ a (convolution D N η lam) (fun _ => 1)
  calc
    ‖L‖ = ‖Z-(Z-L)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖Z‖+‖Z-L‖ := norm_sub_le _ _
    _ ≤ C₀*b.C^2/(Q*x^(ε/10))+(24576*A)*b.C^2/(Q*x^(ε/10)) := add_le_add hs herr
    _ = _ := by ring

end
end MaynardReduction.TripleCRT.Pricing
