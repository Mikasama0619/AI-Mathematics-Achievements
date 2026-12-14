import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.CubicWide

/- Sections 19 and 20. The largest interval goes in the third
frequency. Compare the folded modulus axis and the genuinely split
axes with the same six-variable bound before taking either estimate. -/
namespace MaynardReduction.FactorRow
open Finset Real
open scoped Classical
noncomputable section

def cubicAxisCost (Q R M N X : ℝ) :=
  Q^3*R^2*M*N + Q^2*√Q*R^3*M*X/N + Q^3*√Q*R^3*M^2

def CubicLogTests (q r m n x s : ℝ) : Prop :=
  3*q+2*r+m+n ≤ 2*x-15*s ∧
    5/2*q+3*r+m+x-n ≤ 2*x-15*s ∧
    7/2*q+3*r+2*m ≤ 2*x-15*s

theorem cubic_log_choice {q r m n x s : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (h₁ : 7*q+9*r ≤ 4*x+s) (h₂ : 9*q+r ≤ 32/7*x+s) (h₃ : m+15/8*(q+r)+18*s ≤ x)
    (h₄ : n ≤ 3/7*x+2*s) (h₅ : x ≤ 3*n+m+s) :
    CubicLogTests (q+r) 0 m n x s ∨ CubicLogTests q r m n x s := by
  by_cases h : 3*(q+r)+m+n ≤ 2*x-15*s
  · left
    exact ⟨by linarith only [h],by linarith only [h₃,h₅,hs],
      by linarith only [h₃,hq,hr,hs]⟩
  right
  exact ⟨by linarith only [h₂,h₃,h₄,hs],by linarith only [h,h₁,h₃,hs],
    by linarith only [h₃,hq,hr,hs]⟩

theorem cubic_axis_cost {Q R M N X S : ℝ} (hQ : 0 < Q) (hR : 0 < R)
    (hM : 0 < M) (hN : 0 < N) (hX : 0 < X) (hS : 0 < S)
    (ht : CubicLogTests (log Q) (log R) (log M) (log N) (log X) (log S)) :
    cubicAxisCost Q R M N X ≤ 3*(X^2/S^15) := by
  obtain ⟨h₁,h₂,h₃⟩ := ht
  have h (Y : ℝ) (hy : 0 < Y) (h : log Y ≤ 2*log X-15*log S) : Y ≤ X^2/S^15 := by
    apply (log_le_log_iff hy (by positivity)).mp
    rw [log_div (by positivity) (by positivity),log_pow,log_pow]
    push_cast
    exact h
  rw [cubicAxisCost,show 3*(X^2/S^15) = X^2/S^15+X^2/S^15+X^2/S^15 by ring]
  refine add_le_add (add_le_add (h _ (by positivity) ?_) (h _ (by positivity) ?_))
    (h _ (by positivity) ?_)
  · rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_pow,log_pow]
    push_cast
    exact h₁
  · rw [log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_pow,log_pow,log_sqrt hQ.le]
    push_cast
    linarith only [h₂]
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,log_sqrt hQ.le]
  push_cast
  linarith only [h₃]

theorem cubic_axis_choice {Q R M N X S : ℝ} (hQ : 1 ≤ Q) (hR : 1 ≤ R)
    (hM : 0 < M) (hN : 0 < N) (hX : 0 < X) (hS : 1 ≤ S)
    (h₁ : Q^7*R^9 ≤ X^4*S) (h₂ : Q^9*R ≤ X^((32:ℝ)/7)*S)
    (h₃ : M*(Q*R)^((15:ℝ)/8)*S^18 ≤ X)
    (h₄ : N ≤ X^((3:ℝ)/7)*S^2) (h₅ : X ≤ N^3*M*S) :
    cubicAxisCost (Q*R) 1 M N X ≤ 3*(X^2/S^15) ∨
      cubicAxisCost Q R M N X ≤ 3*(X^2/S^15) := by
  have hq := lt_of_lt_of_le zero_lt_one hQ
  have hr := lt_of_lt_of_le zero_lt_one hR
  have hs := lt_of_lt_of_le zero_lt_one hS
  have ha := log_le_log (by positivity) h₁
  have hb := log_le_log (by positivity) h₂
  have hc := log_le_log (by positivity) h₃
  have hd := log_le_log hN h₄
  have he := log_le_log hX h₅
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) hs.ne',log_pow,log_pow,log_pow] at ha
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) hs.ne',log_pow,log_rpow hX] at hb
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_rpow (by positivity),log_mul hq.ne' hr.ne',log_pow] at hc
  rw [log_mul (by positivity) (by positivity),log_rpow hX,log_pow] at hd
  rw [log_mul (by positivity) hs.ne',log_mul (by positivity) hM.ne',log_pow] at he
  push_cast at ha hb hc hd he
  rcases cubic_log_choice (log_nonneg hQ) (log_nonneg hR) (log_nonneg hS)
    ha hb hc hd he with h | h
  · left
    apply cubic_axis_cost (by positivity) zero_lt_one hM hN hX hs
    rw [log_mul hq.ne' hr.ne',log_one]
    exact h
  exact Or.inr (cubic_axis_cost hq hr hM hN hX hs h)

theorem cubic_axis_identity {Q R A B N : ℝ} (hq : 0 < Q) (hr : 0 < R)
    (ha : 0 < A) (hb : 0 < B) (hn : 0 < N) {L : ℝ} (hl : 0 < L) (M W : ℝ) :
    let P := Q*R
    let X := M*A*B*N
    (P*(A/P*(B/P)*(N/P)))^2*
        cubicEnvelope Q (W*P/A*(W*P/B)) (R*M*(W*P/N)) L (√Q*R) =
      W^5*(Q^3*R^2*M*N) + W^4*(Q^2*√Q*R^3*M*X/N) +
        W^6*(√Q*R/L)*(Q^3*√Q*R^3*M^2) := by
  have hs : W^6*(√Q*R/L)*(Q^3*√Q*R^3*M^2) = W^6*Q^4*R^4*M^2/L := by
    calc
      _ = W^6*(√Q)^2*Q^3*R^4*M^2/L := by ring
      _ = _ := by rw [sq_sqrt hq.le]; ring
  intro P X
  rw [hs]
  unfold P X cubicEnvelope
  field_simp
  ring

theorem cubic_axis_estimate {Q R A B N L M U T W K : ℝ}
    (hq : 0 < Q) (hr : 0 < R) (ha : 0 < A) (hb : 0 < B) (hn : 0 < N)
    (hl : 0 < L) (hm : 0 ≤ M) (hu : 0 ≤ U) (ht : 0 ≤ T) (hw : 1 ≤ W) (hk : 1 ≤ K)
    (hU : U ≤ W*(Q*R)/A*(W*(Q*R)/B)) (hT : T ≤ R*M*(W*(Q*R)/N))
    (hK : √Q*R/L ≤ K) :
    let P := Q*R
    (P*(A/P*(B/P)*(N/P)))^2*cubicEnvelope Q U T L (√Q*R) ≤
      W^6*K*cubicAxisCost Q R M N (M*A*B*N) := by
  intro P
  have hw' : 0 ≤ W := by linarith
  have hk' : 0 ≤ K := by linarith
  have he : cubicEnvelope Q U T L (√Q*R) ≤
      cubicEnvelope Q (W*(Q*R)/A*(W*(Q*R)/B)) (R*M*(W*(Q*R)/N)) L (√Q*R) := by
    unfold cubicEnvelope
    gcongr
  apply (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans
  unfold P
  rw [cubic_axis_identity hq hr ha hb hn hl,cubicAxisCost,mul_add,mul_add]
  have hwk := le_mul_of_one_le_right (by positivity : 0 ≤ W^6) hk
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ hw (by decide : (5:ℕ) ≤ 6)).trans hwk)
      (by positivity))
    (mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ hw (by decide : (4:ℕ) ≤ 6)).trans hwk)
      (by positivity)))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK (by positivity))
      (by positivity))

theorem cubic_dyadic_root {Q₀ Q R₀ R : ℝ} (hq : 0 < Q₀) (hr : 0 < R₀)
    (hQ : Q ≤ 4*Q₀) (hR : 0 ≤ R) (hR' : R ≤ 4*R₀) :
    √Q*R/√(Q₀*R₀*R₀) ≤ 8 := by
  have hs : √Q ≤ 2*√Q₀ := by
    rw [show (2:ℝ) = √4 by norm_num,← sqrt_mul (by norm_num)]
    exact sqrt_le_sqrt hQ
  apply (div_le_iff₀ (by positivity)).mpr
  apply (mul_le_mul hs hR' hR (by positivity)).trans_eq
  rw [mul_assoc Q₀,← sq,sqrt_mul hq.le,sqrt_sq hr.le]
  ring

theorem cubic_budget_price {Q₀ Q R₀ R M H₁ H₂ H : ℕ} {A B N W : ℝ}
    (hq : 0 < Q₀) (hQ : 0 < Q) (hr : 0 < R₀) (hR : 0 < R)
    (hq' : Q ≤ 4*Q₀) (hr' : R ≤ 4*R₀)
    (ha : 0 < A) (hb : 0 < B) (hn : 0 < N) (hw : 1 ≤ W)
    (h₁ : (H₁:ℝ) ≤ W*((Q:ℝ)*R)/A) (h₂ : (H₂:ℝ) ≤ W*((Q:ℝ)*R)/B)
    (h₃ : (H:ℝ) ≤ W*((Q:ℝ)*R)/N) :
    let P := (Q:ℝ)*R
    (P*(A/P*(B/P)*(N/P)))^2*cubicBudget Q₀ Q R₀ R M H₁ H₂ H ≤
      W^6*8*cubicAxisCost Q R M N ((M:ℝ)*A*B*N) := by
  intro P
  have hw' : 0 ≤ W := by linarith
  have he : √((Q:ℝ)*R*R) = √(Q:ℝ)*R := by
    rw [mul_assoc,← sq,sqrt_mul (Nat.cast_nonneg _),sqrt_sq (Nat.cast_nonneg _)]
  simp only [cubicBudget,Nat.cast_mul,he]
  exact cubic_axis_estimate (Nat.cast_pos.mpr hQ) (Nat.cast_pos.mpr hR) ha hb hn
    (by positivity) (Nat.cast_nonneg _) (by positivity) (by positivity) hw (by norm_num)
    (mul_le_mul h₁ h₂ (by positivity) (by positivity))
    (mul_le_mul_of_nonneg_left h₃ (by positivity))
    (cubic_dyadic_root (Nat.cast_pos.mpr hq) (Nat.cast_pos.mpr hr)
      (by exact_mod_cast hq') (Nat.cast_nonneg _) (by exact_mod_cast hr'))

def cubicTax (W : ℝ) := (2*Real.pi*(32*W)+1)*32

theorem cubic_jump_price {X : CubicColumn} {L J : ℕ} {W P : ℝ}
    (hN : 0 < X.N) (hD : J*X.D ≤ X.N) (hL : 0 < L)
    (hP : 0 < P) (hp : P ≤ 16*L) (hw : 1 ≤ W) (hH : (X.H:ℝ) ≤ W*P/X.N) :
    0 ≤ X.cost J L ∧ X.cost J L ≤ cubicTax W*((X.N:ℝ)/P) := by
  constructor
  · exact sum_nonneg fun i _ => by unfold cubicJumpCost; split <;> positivity
  have hx : 0 < (X.N:ℝ) := Nat.cast_pos.mpr hN
  have hw' : 0 ≤ W := by linarith
  let T := ((X.N+J*X.D:ℕ):ℝ)/L
  have ht : T ≤ 32*((X.N:ℝ)/P) := by
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ (Nat.cast_pos.mpr hL) hP).mpr
    have hh : ((X.N+J*X.D:ℕ):ℝ) ≤ 2*X.N := by exact_mod_cast (show X.N+J*X.D ≤ 2*X.N by omega)
    exact (mul_le_mul hh hp hP.le (by positivity)).trans_eq (by ring)
  have hh : (X.H:ℝ)*T ≤ 32*W := by
    have ht' : 0 ≤ T := by unfold T; positivity
    apply (mul_le_mul hH ht ht' (by positivity)).trans_eq
    field_simp
  apply (cubic_jump_total _ _ _).trans
  change (X.H:ℝ)*(2*Real.pi*T^2)+T ≤ _
  rw [show (X.H:ℝ)*(2*Real.pi*T^2)+T = (2*Real.pi*((X.H:ℝ)*T)+1)*T by ring,
    cubicTax,mul_assoc (2*Real.pi*(32*W)+1)]
  exact mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left hh (by positivity)) le_rfl)
    ht (by unfold T; positivity) (by positivity)

theorem cubic_main_price {Q₀ Q R₀ R M d J L : ℕ} {X Y Z : CubicColumn} {C e W : ℝ}
    (hq : 0 < Q₀) (hQ : 0 < Q) (hr : 0 < R₀) (hR : 0 < R)
    (hq' : Q ≤ 4*Q₀) (hr' : R ≤ 4*R₀)
    (hl : 0 < L) (hp : (Q:ℝ)*R ≤ 16*L) (hc : 0 ≤ C) (hw : 1 ≤ W)
    (hx : 0 < X.N) (hy : 0 < Y.N) (hz : 0 < Z.N)
    (hd₁ : J*X.D ≤ X.N) (hd₂ : J*Y.D ≤ Y.N) (hd₃ : J*Z.D ≤ Z.N)
    (h₁ : (X.H:ℝ) ≤ W*((Q:ℝ)*R)/X.N) (h₂ : (Y.H:ℝ) ≤ W*((Q:ℝ)*R)/Y.N)
    (h₃ : (Z.H:ℝ) ≤ W*((Q:ℝ)*R)/Z.N) :
    (cubicAPMain Q₀ Q R₀ R M d J L X Y Z e C)^2 ≤
      64*(d:ℝ)^8*(cubicTax W)^6*(C*(cubicSize Q R M X.H Y.H Z.H:ℝ)^e)*
        (W^6*8*cubicAxisCost Q R M Z.N ((M:ℝ)*X.N*Y.N*Z.N)) := by
  let P := (Q:ℝ)*R
  let F := C*(cubicSize Q R M X.H Y.H Z.H:ℝ)^e
  let G := cubicBudget Q₀ Q R₀ R M X.H Y.H Z.H
  let V := (X.N:ℝ)/P*((Y.N:ℝ)/P)*((Z.N:ℝ)/P)
  have hP : 0 < P := by unfold P; positivity
  have hF : 0 ≤ F := by unfold F; positivity
  have hG : 0 ≤ G := by unfold G cubicBudget cubicEnvelope; positivity
  have hW : 0 < cubicTax W := by
    have : 0 < W := by linarith
    unfold cubicTax
    positivity
  obtain ⟨hx',ha⟩ := cubic_jump_price hx hd₁ hl hP hp hw h₁
  obtain ⟨hy',hb⟩ := cubic_jump_price hy hd₂ hl hP hp hw h₂
  obtain ⟨hz',hn⟩ := cubic_jump_price hz hd₃ hl hP hp hw h₃
  have ht : X.cost J L*Y.cost J L*Z.cost J L ≤ (cubicTax W)^3 * V := by
    apply (mul_le_mul (mul_le_mul ha hb hy' (by positivity)) hn hz' (by positivity)).trans_eq
    unfold V
    ring
  have hmain : cubicAPMain Q₀ Q R₀ R M d J L X Y Z e C ≤
      8*(P*((d:ℝ)^4*((cubicTax W)^3*V*√(F*G)))) := by
    rw [cubicAPMain,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht (sqrt_nonneg _))
        (by positivity)) hP.le) (by norm_num)
  have hbg := cubic_budget_price (M:=M) hq hQ hr hR hq' hr'
    (Nat.cast_pos.mpr hx) (Nat.cast_pos.mpr hy) (Nat.cast_pos.mpr hz) hw h₁ h₂ h₃
  apply (pow_le_pow_left₀ (by unfold cubicAPMain; positivity) hmain 2).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hbg (by positivity))
  change _ ≤ 64*(d:ℝ)^8*cubicTax W^6*F*((P*V)^2*G)
  simp only [mul_pow,Real.sq_sqrt (mul_nonneg hF hG)]
  exact le_of_eq (by ring)

theorem cubic_pair_fold {A I : Finset ℕ} {D : ℝ} (F : ℕ → ℝ) (hf : ∀ n, 0 ≤ F n)
    (hn : ∀ q ∈ A, ∀ r ∈ I, q*r ≠ 0)
    (hd : ∀ n ∈ (A ×ˢ I).image (fun p => p.1*p.2), (n.divisors.card:ℝ) ≤ D) :
    (∑ q ∈ A, ∑ r ∈ I, F (q*r)) ≤ D*∑ n ∈ (A ×ˢ I).image (fun p => p.1*p.2), F n := by
  let g := fun p : ℕ × ℕ => p.1*p.2
  have ht : ∀ p ∈ A ×ˢ I, g p ∈ (A ×ˢ I).image g := fun _ h => mem_image_of_mem _ h
  rw [← sum_product',← sum_fiberwise_of_maps_to ht,mul_sum]
  refine sum_le_sum fun n h => ?_
  have hp : 0 < n := by
    obtain ⟨⟨q,r⟩,hq,rfl⟩ := mem_image.mp h
    exact Nat.pos_of_ne_zero (hn _ (mem_product.mp hq).1 _ (mem_product.mp hq).2)
  have hc := (Nat.cast_le.mpr (cubic_fiber_le (A ×ˢ I) hp)).trans (hd n h)
  apply le_trans _ (mul_le_mul_of_nonneg_right hc (hf n))
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun p hp => (congrArg F (mem_filter.mp hp).2).le

def cubicAlign (z : ℂ) := (‖z‖:ℂ)/z

theorem cubic_align_norm (z : ℂ) : ‖cubicAlign z‖ ≤ 1 := by
  by_cases h : z = 0
  · simp [cubicAlign,h]
  rw [cubicAlign,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr h)]

theorem cubic_align_mul (z : ℂ) : cubicAlign z*z = (‖z‖:ℂ) := by
  by_cases h : z = 0
  · simp [h]
  exact div_mul_cancel₀ _ h

def cubicBundled (d f : ℕ) (B : Finset ℕ) :=
  (B.filter (fun b => (f*b).Coprime d)).image (fun b => f*b)

def cubicScale (f : ℕ) (α : ℕ → ℂ) (b : ℕ) := α (b/f)

def cubicPhysical (a : ℤ) (d f : ℕ) (B : Finset ℕ) (α : ℕ → ℂ)
    (X Y Z : CubicStrip) (n : ℕ) : ℂ :=
  if Squarefree n ∧ (a.natAbs*d).Coprime n then
    ∑ b ∈ B, α b * ∑ p ∈ cubicStripBox X Y Z 0 0 0,
      cubicAtom a (d*n) (f*b*cubicProduct p)
  else 0

theorem cubic_atom_inactive {a : ℤ} {m b : ℕ} (ha : a.natAbs.Coprime m)
    (hb : ¬b.Coprime m) (x : ℕ) : cubicAtom a m (b*x) = 0 := by
  have hu : IsUnit (a:ZMod m) := by
    rw [ZMod.isUnit_intCast_iff_isCoprime,isCoprime_comm,
      Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
    exact ha
  have hne : ¬(m:ℤ) ∣ ((b*x:ℕ):ℤ)-a := by
    intro h
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_natCast,
      Nat.cast_mul,sub_eq_zero] at h
    rw [← h] at hu
    exact hb ((ZMod.isUnit_iff_coprime _ _).mp (isUnit_of_mul_isUnit_left hu))
  have hnc : ¬(b*x).Coprime m := fun h => hb (Nat.coprime_mul_iff_left.mp h).1
  rw [cubicAtom,ite_eq_right hne,ite_eq_right hnc,sub_zero]

theorem cubic_bundle_data {d f M : ℕ} {B : Finset ℕ} {α : ℕ → ℂ}
    (hf : 0 < f) (hB : B ⊆ Icc 1 M) (hα : ∀ b ∈ B, ‖α b‖ ≤ 1) :
    cubicBundled d f B ⊆ Icc 1 (f*M) ∧ (∀ b ∈ cubicBundled d f B, b.Coprime d) ∧
      (∀ b ∈ cubicBundled d f B, ‖cubicScale f α b‖ ≤ 1) := by
  refine ⟨?_,?_,?_⟩
  · intro b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    have hm := mem_Icc.mp (hB (mem_filter.mp hx).1)
    exact mem_Icc.mpr ⟨Nat.mul_pos hf hm.1,Nat.mul_le_mul_left _ hm.2⟩
  · intro b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    exact (mem_filter.mp hx).2
  intro b hb
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
  rw [cubicScale,Nat.mul_div_cancel_left _ hf]
  exact hα _ (mem_filter.mp hx).1

theorem cubic_physical_eq {a : ℤ} {d f : ℕ} (hd : 0 < d) (hf : 0 < f)
    (ha : a.natAbs.Coprime d) (B : Finset ℕ) (α : ℕ → ℂ) (X Y Z : CubicStrip) (n : ℕ) :
    cubicPhysical a d f B α X Y Z n =
      ∑ b ∈ cubicBundled d f B, if Squarefree n ∧ (a.natAbs*d^3*b).Coprime n then
        cubicScale f α b*cubicRowDefect a b (d*n) 0 (X.col 0) (Y.col 0) (Z.col 0)
      else 0 := by
  have hm (b : ℕ) : Squarefree n ∧ (a.natAbs*d^3*b).Coprime n ↔
      (Squarefree n ∧ (a.natAbs*d).Coprime n) ∧ b.Coprime n := by
    simp only [Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (by decide : 0 < 3)]
    tauto
  rw [cubicBundled,sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hf h),sum_filter]
  simp only [cubicPhysical,hm]
  by_cases hs : Squarefree n ∧ (a.natAbs*d).Coprime n
  · rw [ite_eq_left hs]
    have : NeZero (d*n) := ⟨mul_ne_zero hd.ne' hs.1.ne_zero⟩
    have hx := ha.mul_right (Nat.coprime_mul_iff_left.mp hs.2).1
    refine sum_congr rfl fun b _ => ?_
    by_cases hb : (f*b).Coprime (d*n)
    · obtain ⟨h₁,h₂⟩ := Nat.coprime_mul_iff_right.mp hb
      rw [ite_eq_left h₁,ite_eq_left ⟨hs,h₂⟩,cubic_row_sharp hx hb,
        cubicScale,Nat.mul_div_cancel_left _ hf]
      rfl
    have he : ¬((f*b).Coprime d ∧ (f*b).Coprime n) :=
      mt Nat.coprime_mul_iff_right.mpr hb
    simp only [cubic_atom_inactive hx hb,sum_const_zero,mul_zero]
    by_cases h : (f*b).Coprime d
    · rw [ite_eq_left h,ite_eq_right (fun h' => he ⟨h,h'.2⟩)]
    rw [ite_eq_right h]
  simp [hs]

theorem cubic_physical_linear {a : ℤ} {d f : ℕ} (hd : 0 < d) (hf : 0 < f)
    (ha : a.natAbs.Coprime d) (A I B : Finset ℕ) (α : ℕ → ℂ) (X Y Z : CubicStrip)
    (c : ℕ → ℕ → ℂ) :
    cubicAP a d 0 A I (cubicBundled d f B) c (cubicScale f α)
      (X.col 0) (Y.col 0) (Z.col 0) =
      ∑ q ∈ A, ∑ r ∈ I, c q r * cubicPhysical a d f B α X Y Z (q*r) := by
  rw [cubicAP,cubicRows,sum_filter,sum_product]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_product]
  refine sum_congr rfl fun r _ => ?_
  rw [cubic_physical_eq hd hf ha,mul_sum]
  refine sum_congr rfl fun b _ => ?_
  simp only [mul_ite,mul_zero,mul_assoc]

theorem cubic_linearized {a : ℤ} {d f : ℕ} (hd : 0 < d) (hf : 0 < f)
    (ha : a.natAbs.Coprime d) (A I B : Finset ℕ) (α : ℕ → ℂ) (X Y Z : CubicStrip) :
    ∃ c : ℕ → ℕ → ℂ, (∀ q ∈ A, ∀ r ∈ I, ‖c q r‖ ≤ 1) ∧
      (∑ q ∈ A, ∑ r ∈ I, ‖cubicPhysical a d f B α X Y Z (q*r)‖) =
        ‖cubicAP a d 0 A I (cubicBundled d f B) c (cubicScale f α)
          (X.col 0) (Y.col 0) (Z.col 0)‖ := by
  let F := cubicPhysical a d f B α X Y Z
  refine ⟨fun q r => cubicAlign (F (q*r)),fun _ _ _ _ => cubic_align_norm _,?_⟩
  rw [cubic_physical_linear hd hf ha]
  simp only [F,cubic_align_mul,← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs]
  exact (abs_of_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _)).symm

def cubicBill (Q₀ Q R₀ R M d J L U : ℕ) (a : ℤ) (A I B : Finset ℕ)
    (X Y Z : CubicStrip) (η e C D : ℝ) : ℝ :=
  let T := D*(cubicStripMax X Y Z J M U a:ℝ)^e
  2*(cubicEdgeCount X Y Z J:ℝ)*cubicPointCost A I B L T +
    (cubicAPMain Q₀ Q R₀ R M d J L (X.col 0) (Y.col 0) (Z.col 0) e C +
      cubicAPError a d J A I B (X.col 0) (Y.col 0) (Z.col 0) η)

theorem cubic_physical_bound_of_prime (hp : cubicPrimePoint) (hB : cubicPrimeTwist)
    {e : ℝ} (he : 0 < e) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ {Q₀ Q R₀ R M : ℕ},
      0 < Q₀ → Q₀ ≤ Q → 0 < R₀ → R₀ ≤ R → 0 < M →
      ∀ {d f J L U : ℕ} [NeZero d] {a : ℤ} {A I B : Finset ℕ}
        {α : ℕ → ℂ} {X Y Z : CubicStrip} {η : ℝ},
        A ⊆ Icc Q₀ Q → I ⊆ Icc R₀ R → B ⊆ Icc 1 M →
        a.natAbs.Coprime d → 0 < f → a.natAbs < X.lo*Y.lo*Z.lo →
        (∀ b ∈ B, ‖α b‖ ≤ 1) →
        (∀ q ∈ A, ∀ r ∈ I, L ≤ d*(q*r)) → (∀ q ∈ A, ∀ r ∈ I, d*(q*r) ≤ U) →
        0 ≤ η → (X.col 0).Fits L U η → (Y.col 0).Fits L U η → (Z.col 0).Fits L U η →
        (∑ q ∈ A, ∑ r ∈ I, ‖cubicPhysical a d f B α X Y Z (q*r)‖) ≤
          cubicBill Q₀ Q R₀ R (f*M) d J L U a A I (cubicBundled d f B) X Y Z η e C D := by
  obtain ⟨C,D,hC,hD,h⟩ := cubic_sharp_bound_of_prime hp hB he
  refine ⟨C,D,hC,hD,?_⟩
  intro Q₀ Q R₀ R M hQ hq hR hr hM d f J L U _ a A I B α X Y Z η hA hI hB' ha hf hg hα
    hl hu hη hX hY hZ
  obtain ⟨hB'',hb,hα'⟩ := cubic_bundle_data (d:=d) hf hB' hα
  obtain ⟨c,hc,hc'⟩ := cubic_linearized (NeZero.pos d) hf ha A I B α X Y Z
  rw [hc']
  exact h hQ hq hR hr (Nat.mul_pos hf hM) hA hI hB'' ha hb hg hc hα' hl hu hη hX hY hZ

def cubicFold (A I : Finset ℕ) := (A ×ˢ I).image (fun p => p.1*p.2)

theorem cubic_dual_bound_of_prime (hp : cubicPrimePoint) (hB : cubicPrimeTwist)
    {e : ℝ} (he : 0 < e) :
    ∃ C D T : ℝ, 0 < C ∧ 0 < D ∧ 0 < T ∧
      (∀ n : ℕ, 0 < n → (n.divisors.card:ℝ) ≤ T*(n:ℝ)^e) ∧ ∀ {Q₀ Q R₀ R M : ℕ},
      0 < Q₀ → Q₀ ≤ Q → 0 < R₀ → R₀ ≤ R → 0 < M →
      ∀ {d f J L U : ℕ} [NeZero d] {a : ℤ} {A I B : Finset ℕ}
        {α : ℕ → ℂ} {X Y Z : CubicStrip} {η : ℝ},
        A ⊆ Icc Q₀ Q → I ⊆ Icc R₀ R → B ⊆ Icc 1 M →
        a.natAbs.Coprime d → 0 < f → a.natAbs < X.lo*Y.lo*Z.lo →
        (∀ b ∈ B, ‖α b‖ ≤ 1) →
        (∀ q ∈ A, ∀ r ∈ I, L ≤ d*(q*r)) → (∀ q ∈ A, ∀ r ∈ I, d*(q*r) ≤ U) →
        0 ≤ η → (X.col 0).Fits L U η → (Y.col 0).Fits L U η → (Z.col 0).Fits L U η →
        (∑ q ∈ A, ∑ r ∈ I, ‖cubicPhysical a d f B α X Y Z (q*r)‖) ≤
          min (T*((Q*R:ℕ):ℝ)^e*cubicBill (Q₀*R₀) (Q*R) 1 1 (f*M) d J L U a
            (cubicFold A I) {1} (cubicBundled d f B) X Y Z η e C D)
            (cubicBill Q₀ Q R₀ R (f*M) d J L U a A I (cubicBundled d f B) X Y Z η e C D) := by
  obtain ⟨C,D,hC,hD,h⟩ := cubic_physical_bound_of_prime hp hB he
  obtain ⟨T,hT,hτ⟩ := divisor_bound e he
  refine ⟨C,D,T,hC,hD,hT,hτ,?_⟩
  intro Q₀ Q R₀ R M hQ hq hR hr hM d f J L U _ a A I B α X Y Z η hA hI hB' ha hf hg hα
    hl hu hη hX hY hZ
  refine le_min ?_ (h hQ hq hR hr hM hA hI hB' ha hf hg hα hl hu hη hX hY hZ)
  have hm (n : ℕ) (hn : n ∈ cubicFold A I) : n ∈ Icc (Q₀*R₀) (Q*R) ∧
      L ≤ d*n ∧ d*n ≤ U := by
    obtain ⟨⟨q,r⟩,hp,rfl⟩ := mem_image.mp hn
    obtain ⟨hq',hr'⟩ := mem_product.mp hp
    obtain ⟨hx,hx'⟩ := mem_Icc.mp (hA hq')
    obtain ⟨hy,hy'⟩ := mem_Icc.mp (hI hr')
    exact ⟨mem_Icc.mpr ⟨Nat.mul_le_mul hx hy,Nat.mul_le_mul hx' hy'⟩,hl _ hq' _ hr',hu _ hq' _ hr'⟩
  have hL : 0 < Q₀*R₀ := Nat.mul_pos hQ hR
  have hn (q : ℕ) (u : q ∈ A) (r : ℕ) (v : r ∈ I) : q*r ≠ 0 :=
    (Nat.mul_pos (hQ.trans_le (mem_Icc.mp (hA u)).1)
      (hR.trans_le (mem_Icc.mp (hI v)).1)).ne'
  have ht (n : ℕ) (u : n ∈ cubicFold A I) :
      (n.divisors.card:ℝ) ≤ T*((Q*R:ℕ):ℝ)^e := by
    obtain ⟨hn,h'⟩ := mem_Icc.mp (hm _ u).1
    exact (hτ n (hL.trans_le hn)).trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (by positivity) (Nat.cast_le.mpr h') he.le) hT.le)
  apply (cubic_pair_fold (fun n => ‖cubicPhysical a d f B α X Y Z n‖)
    (fun _ => norm_nonneg _) hn ht).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hi : ({1} : Finset ℕ) ⊆ Icc 1 1 := by simp
  have h' := h (J:=J) (L:=L) (U:=U) (R₀:=1) (R:=1) hL (Nat.mul_le_mul hq hr) (by decide) le_rfl hM
    (show cubicFold A I ⊆ _ from fun _ hn => (hm _ hn).1) hi hB' ha hf hg hα
    (by intro q hq r hr; rw [mem_singleton.mp hr,mul_one]; exact (hm _ hq).2.1)
    (by intro q hq r hr; rw [mem_singleton.mp hr,mul_one]; exact (hm _ hq).2.2)
    hη hX hY hZ
  simpa only [cubicFold,sum_singleton,mul_one] using h'

def cubicChoiceCost (Q R M d : ℕ) (X Y Z : CubicColumn) (W S e C : ℝ) :=
  64*(d:ℝ)^8*(cubicTax W)^6*(C*(cubicSize Q R M X.H Y.H Z.H:ℝ)^e)*
    (W^6*8*(3*(((M:ℝ)*X.N*Y.N*Z.N)^2/S^15)))

set_option maxHeartbeats 850000 in
theorem cubic_main_choice {Q₀ Q R₀ R M d J L : ℕ} {X Y Z : CubicColumn} {C e W S : ℝ}
    (hq : 0 < Q₀) (hQ : 0 < Q) (hr : 0 < R₀) (hR : 0 < R) (hm : 0 < M)
    (hq' : Q ≤ 2*Q₀) (hr' : R ≤ 2*R₀)
    (hl : 0 < L) (hp : (Q:ℝ)*R ≤ 16*L) (hc : 0 ≤ C) (hw : 1 ≤ W) (hs : 1 ≤ S)
    (hx : 0 < X.N) (hy : 0 < Y.N) (hz : 0 < Z.N)
    (hd₁ : J*X.D ≤ X.N) (hd₂ : J*Y.D ≤ Y.N) (hd₃ : J*Z.D ≤ Z.N)
    (h₁ : (X.H:ℝ) ≤ W*((Q:ℝ)*R)/X.N) (h₂ : (Y.H:ℝ) ≤ W*((Q:ℝ)*R)/Y.N)
    (h₃ : (Z.H:ℝ) ≤ W*((Q:ℝ)*R)/Z.N) :
    let V := (M:ℝ)*X.N*Y.N*Z.N
    (Q:ℝ)^7*(R:ℝ)^9 ≤ V^4*S → (Q:ℝ)^9*R ≤ V^((32:ℝ)/7)*S →
    (M:ℝ)*((Q:ℝ)*R)^((15:ℝ)/8)*S^18 ≤ V →
    (Z.N:ℝ) ≤ V^((3:ℝ)/7)*S^2 → V ≤ (Z.N:ℝ)^3*M*S →
      (cubicAPMain (Q₀*R₀) (Q*R) 1 1 M d J L X Y Z e C)^2 ≤
        cubicChoiceCost Q R M d X Y Z W S e C ∨
      (cubicAPMain Q₀ Q R₀ R M d J L X Y Z e C)^2 ≤
        cubicChoiceCost Q R M d X Y Z W S e C := by
  intro V ha hb ht hu hv
  have hW : 0 < W := by linarith
  have hQ' : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  have hR' : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hA := cubic_axis_choice hQ' hR' (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hz)
    (by unfold V; positivity : 0 < V) hs ha hb ht hu hv
  rcases hA with h | h
  · left
    have hqr : Q*R ≤ 4*(Q₀*R₀) := (Nat.mul_le_mul hq' hr').trans_eq (by ring)
    have he : ((Q*R:ℕ):ℝ)*(1:ℕ) = (Q:ℝ)*R := by rw [Nat.cast_one,mul_one,Nat.cast_mul]
    have h' := cubic_main_price (M:=M) (e:=e) (d:=d) (X:=X) (Y:=Y) (Z:=Z) (Nat.mul_pos hq hr)
      (Nat.mul_pos hQ hR) (by decide : 0 < 1) (by decide : 0 < 1)
      hqr (by decide) hl (by rw [he]; exact hp) hc hw hx hy hz hd₁ hd₂ hd₃
      (by rw [he]; exact h₁) (by rw [he]; exact h₂) (by rw [he]; exact h₃)
    rw [show cubicSize (Q*R) 1 M X.H Y.H Z.H = cubicSize Q R M X.H Y.H Z.H by
      simp only [cubicSize,Nat.mul_one],Nat.cast_mul,Nat.cast_one] at h'
    exact h'.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity))
  right
  apply (cubic_main_price (M:=M) (e:=e) (d:=d) (X:=X) (Y:=Y) (Z:=Z) hq hQ hr hR (by omega) (by omega) hl hp hc hw
    hx hy hz hd₁ hd₂ hd₃ h₁ h₂ h₃).trans
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity)

theorem cubic_edge_volume {X Y Z : CubicStrip} {J : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hx : X.window 0 ⊆ Icc 1 X.hi) (hy : Y.window 0 ⊆ Icc 1 Y.hi)
    (hz : Z.window 0 ⊆ Icc 1 Z.hi)
    (ht : ((J*X.D:ℕ):ℝ) ≤ δ*X.hi) (hu : ((J*Y.D:ℕ):ℝ) ≤ δ*Y.hi)
    (hv : ((J*Z.D:ℕ):ℝ) ≤ δ*Z.hi) :
    (cubicEdgeCount X Y Z J:ℝ) ≤ 3*δ*((X.hi:ℝ)*Y.hi*Z.hi) := by
  have ha : ((X.window 0).card:ℝ) ≤ X.hi := Nat.cast_le.mpr (cubic_Icc_card (by decide) hx)
  have hb : ((Y.window 0).card:ℝ) ≤ Y.hi := Nat.cast_le.mpr (cubic_Icc_card (by decide) hy)
  have hc : ((Z.window 0).card:ℝ) ≤ Z.hi := Nat.cast_le.mpr (cubic_Icc_card (by decide) hz)
  simp only [cubicEdgeCount,Nat.cast_add,Nat.cast_mul]
  rw [Nat.cast_mul] at ht hu hv
  apply (add_le_add (add_le_add (mul_le_mul ht
    (mul_le_mul hb hc (by positivity) (by positivity)) (by positivity) (by positivity))
    (mul_le_mul ha (mul_le_mul hu hc (by positivity) (by positivity))
      (by positivity) (by positivity))) (mul_le_mul ha (mul_le_mul hb hv
        (by positivity) (by positivity)) (by positivity) (by positivity))).trans_eq
  ring

theorem cubic_point_price {A I B : Finset ℕ} {P M L : ℕ} {T : ℝ}
    (h : A.card*I.card ≤ P) (hb : B.card ≤ M)
    (hl : 0 < L) (hp : (P:ℝ) ≤ 16*L) (ht : 0 ≤ T) :
    cubicPointCost A I B L T ≤ (M:ℝ)*(T^2+16*T) := by
  have hm : (A.card:ℝ)*I.card*B.card ≤ (16*L:ℝ)*M := by
    rw [← Nat.cast_mul]
    exact mul_le_mul ((Nat.cast_le.mpr h).trans hp) (Nat.cast_le.mpr hb)
      (by positivity) (by positivity)
  rw [cubicPointCost,← mul_assoc (A.card:ℝ),mul_add]
  apply add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb) (sq_nonneg _))
  apply (mul_le_mul_of_nonneg_right hm (by positivity)).trans_eq
  have : (L:ℝ) ≠ 0 := by positivity
  field_simp

theorem cubic_loss_price {X Y Z : CubicColumn} {n L U P J : ℕ} {η W T : ℝ}
    (hL : 0 < L) (hl : L ≤ n) (hu : n ≤ U)
    (hT : (n.divisors.card:ℝ) ≤ T) (he : 0 ≤ η) (hw : 0 ≤ W)
    (h₁ : (X.N:ℝ)*X.H ≤ W*P) (h₂ : (Y.N:ℝ)*Y.H ≤ W*P)
    (h₃ : (Z.N:ℝ)*Z.H ≤ W*P) :
    cubicLoss n J X Y Z η ≤
      2*(U:ℝ)^2*η^J*((X.N:ℝ)*Y.N*Z.N) + 8*(W*P)^3*T^4/(L:ℝ)^4 := by
  have hn := hL.trans_le hl
  have ht := (Nat.cast_nonneg _).trans hT
  have hp : 0 < (n.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hn)
  have hphi : (n.totient:ℝ)⁻¹ ≤ T/L := by
    rw [← one_div]
    apply (div_le_div_iff₀ hp (Nat.cast_pos.mpr hL)).mpr
    rw [one_mul]
    exact (Nat.cast_le.mpr hl).trans ((MaynardReduction.phi_bound hn).trans
      (mul_le_mul_of_nonneg_right hT hp.le))
  have hvol : ((X.N:ℝ)/n)*((Y.N:ℝ)/n)*((Z.N:ℝ)/n)*X.H*Y.H*Z.H ≤
      (W*P)^3/(L:ℝ)^3 := by
    calc
      _ = ((X.N:ℝ)*X.H*((Y.N:ℝ)*Y.H)*((Z.N:ℝ)*Z.H))/(n:ℝ)^3 := by ring
      _ ≤ _ := div_le_div₀ (by positivity)
        ((mul_le_mul (mul_le_mul h₁ h₂ (by positivity) (by positivity)) h₃
          (by positivity) (by positivity)).trans_eq (by ring))
        (by positivity) (pow_le_pow_left₀
          (by positivity) (Nat.cast_le.mpr hl) 3)
  unfold cubicLoss
  apply add_le_add
  · apply le_trans (b:=2*(n:ℝ)^2*η^J*((X.N:ℝ)*Y.N*Z.N))
    · apply le_of_eq
      have : (n:ℝ) ≠ 0 := by positivity
      field_simp
    gcongr
  rw [div_eq_mul_inv _ (n.totient:ℝ)]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul
    (mul_le_mul hvol (pow_le_pow_left₀ (by positivity) hT 3) (by positivity) (by positivity))
    hphi (by positivity) (by positivity)) (by norm_num : (0:ℝ) ≤ 8)).trans_eq
  ring

theorem cubic_error_price {a : ℤ} {A I B : Finset ℕ} {X Y Z : CubicColumn}
    {d M P J L U : ℕ} {η W T : ℝ} (h : A.card*I.card ≤ P) (hb : B.card ≤ M)
    (hl : 0 < L) (hp : (P:ℝ) ≤ 16*L) (he : 0 ≤ η) (hw : 0 ≤ W) (_ht : 0 ≤ T)
    (hd : ∀ n : ℕ, 0 < n → n ≤ U → (n.divisors.card:ℝ) ≤ T)
    (h₁ : (X.N:ℝ)*X.H ≤ W*P) (h₂ : (Y.N:ℝ)*Y.H ≤ W*P)
    (h₃ : (Z.N:ℝ)*Z.H ≤ W*P)
    (hl' : ∀ q ∈ A, ∀ r ∈ I, L ≤ d*(q*r)) (hu : ∀ q ∈ A, ∀ r ∈ I, d*(q*r) ≤ U) :
    cubicAPError a d J A I B X Y Z η ≤
      2*(P:ℝ)*(U:ℝ)^2*η^J*((M:ℝ)*X.N*Y.N*Z.N) + 8*(M:ℝ)*W^3*T^4*16^4 := by
  have hc : (cubicRows a d A I B).card ≤ P*M := by
    apply (card_le_card (filter_subset _ _)).trans
    rw [card_product,card_product,← Nat.mul_assoc]
    exact Nat.mul_le_mul h hb
  let V := 2*(U:ℝ)^2*η^J*((X.N:ℝ)*Y.N*Z.N)
  let K := 8*(W*P)^3*T^4/(L:ℝ)^4
  apply le_trans (b:=((P*M:ℕ):ℝ)*(V+K))
  · apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc)
      (by unfold V K; positivity))
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum ?_
    rintro ⟨q,r,b⟩ hz
    simp only [cubicRows,mem_filter,mem_product] at hz
    obtain ⟨⟨hq,hr,_⟩,_⟩ := hz
    have lo := hl' _ hq _ hr
    have hi := hu _ hq _ hr
    exact cubic_loss_price hl lo hi (hd _ (hl.trans_le lo) hi) he hw h₁ h₂ h₃
  rw [Nat.cast_mul,mul_add]
  apply add_le_add (le_of_eq (by unfold V; ring))
  calc
    _ = 8*(M:ℝ)*W^3*T^4*((P:ℝ)/L)^4 := by unfold K; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) ((div_le_iff₀ (Nat.cast_pos.mpr hl)).mpr hp) _)
      (by positivity)

def cubicEdgePrice (M J U : ℕ) (a : ℤ) (X Y Z : CubicStrip) (δ e D : ℝ) :=
  let T := D*(cubicStripMax X Y Z J M U a:ℝ)^e
  6*δ*((M:ℝ)*X.hi*Y.hi*Z.hi)*(T^2+16*T)

def cubicMinorPrice (P M J U : ℕ) (X Y Z : CubicStrip) (W η e T : ℝ) :=
  2*(P:ℝ)*(U:ℝ)^2*η^J*((M:ℝ)*X.hi*Y.hi*Z.hi) + 8*(M:ℝ)*W^3*(T*(U:ℝ)^e)^4*16^4

set_option maxHeartbeats 900000 in
theorem cubic_bill_price {a : ℤ} {A I B : Finset ℕ} {X Y Z : CubicStrip}
    {d Q₀ Q R₀ R M P J L U : ℕ} {δ η W e C D T K : ℝ}
    (h : A.card*I.card ≤ P) (hb : B.card ≤ M)
    (hl : 0 < L) (hp : (P:ℝ) ≤ 16*L) (he : 0 ≤ η) (hw : 0 ≤ W) (ht : 0 ≤ T)
    (hd : ∀ n : ℕ, 0 < n → (n.divisors.card:ℝ) ≤ T*(n:ℝ)^e)
    (h₁ : (X.hi:ℝ)*X.H ≤ W*P) (h₂ : (Y.hi:ℝ)*Y.H ≤ W*P)
    (h₃ : (Z.hi:ℝ)*Z.H ≤ W*P) (hD : 0 ≤ D) (he' : 0 < e)
    (hl' : ∀ q ∈ A, ∀ r ∈ I, L ≤ d*(q*r)) (hu : ∀ q ∈ A, ∀ r ∈ I, d*(q*r) ≤ U)
    (hδ : 0 ≤ δ) (hx : X.window 0 ⊆ Icc 1 X.hi) (hy : Y.window 0 ⊆ Icc 1 Y.hi)
    (hz : Z.window 0 ⊆ Icc 1 Z.hi)
    (ht' : ((J*X.D:ℕ):ℝ) ≤ δ*X.hi) (hu' : ((J*Y.D:ℕ):ℝ) ≤ δ*Y.hi)
    (hv' : ((J*Z.D:ℕ):ℝ) ≤ δ*Z.hi)
    (hK : (cubicAPMain Q₀ Q R₀ R M d J L (X.col 0) (Y.col 0) (Z.col 0) e C)^2 ≤ K) :
    cubicBill Q₀ Q R₀ R M d J L U a A I B X Y Z η e C D ≤
      cubicEdgePrice M J U a X Y Z δ e D + (√K+cubicMinorPrice P M J U X Y Z W η e T) := by
  unfold cubicBill
  apply add_le_add
  · unfold cubicEdgePrice
    let τ := D*(cubicStripMax X Y Z J M U a:ℝ)^e
    have hc := cubic_edge_volume hδ hx hy hz ht' hu' hv'
    apply (mul_le_mul (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 2))
      (cubic_point_price h hb hl hp (by unfold τ; positivity : 0 ≤ τ))
      (by unfold cubicPointCost τ; positivity) (by positivity)).trans_eq
    unfold τ
    ring
  apply add_le_add (le_sqrt_of_sq_le hK)
  have hh : ∀ n : ℕ, 0 < n → n ≤ U → (n.divisors.card:ℝ) ≤ T*(U:ℝ)^e :=
    fun n hn hn' => (hd n hn).trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (by positivity) (Nat.cast_le.mpr hn') he'.le) ht)
  exact cubic_error_price (X:=X.col 0) (Y:=Y.col 0) (Z:=Z.col 0)
    h hb hl hp he hw (by positivity) hh h₁ h₂ h₃ hl' hu

structure CubicCut (X : CubicStrip) (L U P J : ℕ) (δ η W : ℝ) : Prop where
  fits : (X.col 0).Fits L U η
  edge : ((J*X.D:ℕ):ℝ) ≤ δ*X.hi
  freq : (X.hi:ℝ)*X.H ≤ W*P

theorem CubicCut.width {X : CubicStrip} {L U P J : ℕ} {δ η W : ℝ}
    (h : CubicCut X L U P J δ η W) (hδ : δ ≤ 1) : J*X.D ≤ X.hi := by
  exact (Nat.cast_le (α:=ℝ)).mp
    (h.edge.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hδ))

theorem CubicCut.freq' {X : CubicStrip} {L U Q R J : ℕ} {δ η W : ℝ}
    (h : CubicCut X L U (Q*R) J δ η W) :
    (X.H:ℝ) ≤ W*((Q:ℝ)*R)/X.hi := by
  apply (le_div_iff₀ (Nat.cast_pos.mpr (show 0 < X.hi from h.fits.pos))).mpr
  simpa only [Nat.cast_mul,mul_comm (X.hi:ℝ) (X.H:ℝ)] using h.freq

def CubicCase (Q R M : ℕ) (X Y Z : CubicStrip) (S : ℝ) : Prop :=
  let V := (M:ℝ)*X.hi*Y.hi*Z.hi
  (Q:ℝ)^7*(R:ℝ)^9 ≤ V^4*S ∧ (Q:ℝ)^9*R ≤ V^((32:ℝ)/7)*S ∧
    (M:ℝ)*((Q:ℝ)*R)^((15:ℝ)/8)*S^18 ≤ V ∧
    (Z.hi:ℝ) ≤ V^((3:ℝ)/7)*S^2 ∧ V ≤ (Z.hi:ℝ)^3*M*S

def cubicFullPrice (Q R M d J U : ℕ) (a : ℤ) (X Y Z : CubicStrip)
    (δ η W S e C D T : ℝ) :=
  max 1 (T*((Q*R:ℕ):ℝ)^e)*
    (cubicEdgePrice M J U a X Y Z δ e D +
      (√(cubicChoiceCost Q R M d (X.col 0) (Y.col 0) (Z.col 0) W S e C) +
        cubicMinorPrice (Q*R) M J U X Y Z W η e T))

set_option maxHeartbeats 1500000 in
theorem cubic_rate_of_prime (hp : cubicPrimePoint) (hB : cubicPrimeTwist)
    {e : ℝ} (he : 0 < e) :
    ∃ C D T : ℝ, 0 < C ∧ 0 < D ∧ 0 < T ∧ ∀ {Q₀ Q R₀ R M : ℕ},
      0 < Q₀ → Q₀ ≤ Q → Q ≤ 2*Q₀ → 0 < R₀ → R₀ ≤ R → R ≤ 2*R₀ → 0 < M →
      ∀ {d f J L U : ℕ} [NeZero d] {a : ℤ} {A I B : Finset ℕ}
        {α : ℕ → ℂ} {X Y Z : CubicStrip} {δ η W S : ℝ},
        A ⊆ Icc Q₀ Q → I ⊆ Icc R₀ R → B ⊆ Icc 1 M →
        a.natAbs.Coprime d → 0 < f → a.natAbs < X.lo*Y.lo*Z.lo →
        (∀ b ∈ B, ‖α b‖ ≤ 1) →
        (∀ q ∈ A, ∀ r ∈ I, L ≤ d*(q*r)) → (∀ q ∈ A, ∀ r ∈ I, d*(q*r) ≤ U) →
        ((Q*R:ℕ):ℝ) ≤ 16*L → 0 ≤ δ → δ ≤ 1 → 0 ≤ η → 1 ≤ W → 1 ≤ S →
        CubicCut X L U (Q*R) J δ η W → CubicCut Y L U (Q*R) J δ η W →
        CubicCut Z L U (Q*R) J δ η W → CubicCase Q R (f*M) X Y Z S →
        (∑ q ∈ A, ∑ r ∈ I, ‖cubicPhysical a d f B α X Y Z (q*r)‖) ≤
          cubicFullPrice Q R (f*M) d J U a X Y Z δ η W S e C D T := by
  obtain ⟨C,D,T,hC,hD,hT,hτ,h⟩ := cubic_dual_bound_of_prime hp hB he
  refine ⟨C,D,T,hC,hD,hT,?_⟩
  intro Q₀ Q R₀ R M hQ hq hq' hR hr hr' hM d f J L U _ a A I B α X Y Z δ η W S
    hA hI hB' ha hf hg hα hl hu hP hδ hδ' hη hw hs hX hY hZ hh
  have hL : 0 < L := lt_of_le_of_lt (Nat.zero_le _) hX.fits.short
  have hW : 0 ≤ W := by linarith
  have hx := cubic_Icc_card hQ hA
  have hy := cubic_Icc_card hR hI
  have hAI := Nat.mul_le_mul hx hy
  have hB'' := cubic_Icc_card (by decide) (cubic_bundle_data (d:=d) hf hB' hα).1
  have hAI' : (cubicFold A I).card*({1} : Finset ℕ).card ≤ Q*R := by
    rw [card_singleton,mul_one]
    apply card_image_le.trans
    rw [card_product]
    exact hAI
  have hfold (n : ℕ) (hn : n ∈ cubicFold A I) (r : ℕ) (h₁ : r ∈ ({1} : Finset ℕ)) :
      L ≤ d*(n*r) ∧ d*(n*r) ≤ U := by
    rw [mem_singleton.mp h₁,mul_one]
    obtain ⟨⟨q,t⟩,hqt,rfl⟩ := mem_image.mp hn
    obtain ⟨hq,ht⟩ := mem_product.mp hqt
    exact ⟨hl _ hq _ ht,hu _ hq _ ht⟩
  have hp' := hP
  rw [Nat.cast_mul] at hp'
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hh
  have hmain := cubic_main_choice (J:=J) (d:=d) (e:=e) (X:=X.col 0) (Y:=Y.col 0) (Z:=Z.col 0)
    hQ (hQ.trans_le hq) hR (hR.trans_le hr) (Nat.mul_pos hf hM) hq' hr' hL hp' hC.le hw hs
    hX.fits.pos hY.fits.pos hZ.fits.pos (hX.width hδ') (hY.width hδ') (hZ.width hδ')
    hX.freq' hY.freq' hZ.freq' h₁ h₂ h₃ h₄ h₅
  have ht := h (J:=J) hQ hq hR hr hM hA hI hB' ha hf hg hα hl hu hη
    hX.fits hY.fits hZ.fits
  have hv : 0 ≤ cubicEdgePrice (f*M) J U a X Y Z δ e D +
      (√(cubicChoiceCost Q R (f*M) d (X.col 0) (Y.col 0) (Z.col 0) W S e C) +
        cubicMinorPrice (Q*R) (f*M) J U X Y Z W η e T) := by
    unfold cubicEdgePrice cubicMinorPrice
    positivity
  unfold cubicFullPrice
  rcases hmain with h₀ | h₀
  · apply (ht.trans (min_le_left _ _)).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) hv)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact cubic_bill_price (X:=X) (Y:=Y) (Z:=Z) hAI' hB'' hL hP hη hW hT.le hτ
      hX.freq hY.freq hZ.freq hD.le he (fun q hq r hr => (hfold q hq r hr).1)
      (fun q hq r hr => (hfold q hq r hr).2) hδ hX.fits.band hY.fits.band hZ.fits.band
      hX.edge hY.edge hZ.edge h₀
  apply (ht.trans (min_le_right _ _)).trans
  apply le_trans _ (le_mul_of_one_le_left hv (le_max_left _ _))
  exact cubic_bill_price (X:=X) (Y:=Y) (Z:=Z) hAI hB'' hL hP hη hW hT.le hτ
    hX.freq hY.freq hZ.freq hD.le he hl hu hδ hX.fits.band hY.fits.band hZ.fits.band
    hX.edge hY.edge hZ.edge h₀

def cubicTune (P : ℕ) (G : ℝ) (X : CubicStrip) : CubicStrip :=
  ⟨X.lo,X.hi,⌈(X.hi:ℝ)/G^60⌉₊,⌈G^79*P/X.hi⌉₊⟩

theorem cubic_ceil_price {x : ℝ} (hx : 1 ≤ x) :
    x ≤ (⌈x⌉₊:ℝ) ∧ (⌈x⌉₊:ℝ) ≤ 2*x := by
  exact ⟨Nat.le_ceil _,by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ x)]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 950000 in
theorem cubic_tune_cut {P J L U : ℕ} {G : ℝ} {X : CubicStrip}
    (hG : 128 ≤ G) (hJ : (J:ℝ) ≤ G) (hL : 0 < L)
    (hl : (P:ℝ) ≤ 16*L) (hu : (U:ℝ) ≤ G*P)
    (hx : 0 < X.lo) (hn : G^90 ≤ (X.hi:ℝ)) (hp : X.hi ≤ P) :
    CubicCut (cubicTune P G X) L U P J (G^58)⁻¹ (G^18)⁻¹ (G^80) := by
  have h₀ : 0 < G := by linarith
  have h₁ : 1 ≤ G := by linarith
  have h₂ : 2 ≤ G := by linarith
  have hN : 0 < (X.hi:ℝ) := lt_of_lt_of_le (by positivity) hn
  let N := (X.hi:ℝ)
  let D := ⌈N/G^60⌉₊
  let H := ⌈G^79*P/N⌉₊
  have hN' : 0 < N := hN
  have hP : 0 < (P:ℝ) := hN.trans_le (Nat.cast_le.mpr hp)
  have hD : 1 ≤ N/G^60 := (one_le_div (by positivity)).mpr
    ((pow_le_pow_right₀ h₁ (by decide : (60:ℕ) ≤ 90)).trans hn)
  have hH : 1 ≤ G^79*P/N := (one_le_div hN').mpr
    ((Nat.cast_le.mpr hp).trans (le_mul_of_one_le_left hP.le (one_le_pow₀ h₁)))
  obtain ⟨hd,hd'⟩ := cubic_ceil_price hD
  obtain ⟨hh,hh'⟩ := cubic_ceil_price hH
  have hd₀ : 0 < (D:ℝ) := lt_of_lt_of_le zero_lt_one (hD.trans hd)
  have hh₀ : 0 < (H:ℝ) := lt_of_lt_of_le zero_lt_one (hH.trans hh)
  have hf : N*H ≤ G^80*P := by
    rw [mul_comm]
    have hv : (H:ℝ) ≤ G^80*P/N := by
      apply hh'.trans
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right h₂
        (by positivity : 0 ≤ G^79*P)).trans_eq (by ring)) hN'.le
    exact (le_div_iff₀ hN').mp hv
  have hshort : 2*H < L := by
    have hbase : (0:ℝ) < L := Nat.cast_pos.mpr hL
    have h32 : (32:ℝ) < G := lt_of_lt_of_le (by norm_num : (32:ℝ) < 128) hG
    have hleft : (2*(H:ℝ))*N ≤ (L:ℝ)*(G^80*(32:ℝ)) := by
      calc
        (2*(H:ℝ))*N = 2*(N*(H:ℝ)) :=
          (mul_right_comm (2:ℝ) (H:ℝ) N).trans (mul_assoc (2:ℝ) N (H:ℝ))
        _ ≤ 2*(G^80*(16*(L:ℝ))) := mul_le_mul_of_nonneg_left
          (hf.trans (mul_le_mul_of_nonneg_left hl (pow_nonneg h₀.le 80))) (by norm_num)
        _ = (L:ℝ)*(G^80*((2:ℝ)*16)) := by ac_rfl
        _ = _ := by rw [show (2:ℝ)*16=32 by norm_num]
    have hmid : (L:ℝ)*(G^80*(32:ℝ)) < (L:ℝ)*(G^80*G) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left h32 (pow_pos h₀ 80)) hbase
    have hright : (L:ℝ)*(G^80*G) ≤ (L:ℝ)*N := by
      rw [← pow_succ G 80]
      exact mul_le_mul_of_nonneg_left
        ((pow_le_pow_right₀ h₁ (by decide : (81:ℕ) ≤ 90)).trans hn) hbase.le
    have hreal : 2*(H:ℝ) < L :=
      lt_of_mul_lt_mul_right (hleft.trans_lt (hmid.trans_le hright)) hN'.le
    exact_mod_cast hreal
  have htail : (U:ℝ)/(2*(D:ℝ)*H) ≤ (G^18)⁻¹ := by
    rw [← one_div (G^18),div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    calc
      _ ≤ G*P*G^18 := mul_le_mul_of_nonneg_right hu (by positivity)
      _ = N/G^60*(G^79*P/N) := by field_simp
      _ ≤ (D:ℝ)*H := mul_le_mul hd hh (by positivity) hd₀.le
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left hd₀.le (by norm_num)) hh₀.le
  have hedge : ((J*D:ℕ):ℝ) ≤ (G^58)⁻¹*N := by
    rw [Nat.cast_mul]
    apply (mul_le_mul hJ hd' hd₀.le h₀.le).trans
    apply (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ N/G^60)) h₀.le).trans_eq
    field_simp
  refine ⟨⟨Nat.cast_pos.mp hN,Nat.cast_pos.mp hd₀,Nat.cast_pos.mp hh₀,hshort,htail,?_,
    fun _ _ => by simp [cubicTune,CubicStrip.col]⟩,hedge,hf⟩
  intro i hi
  simp only [CubicStrip.col,cubicTune,CubicStrip.window,mem_Icc,add_zero] at hi ⊢
  exact ⟨hx.trans_le hi.1,hi.2⟩

theorem cubic_tiny {G C : ℝ} {J z : ℕ}
    (hg : 0 < G) (hj : 0 < J) (ht : C^2 ≤ G)
    (hz : (z:ℝ) ≤ (G^J)^5) : C*(z:ℝ)^(1/(10*(J:ℝ))) ≤ G := by
  have h : ((G^J)^5)^(1/(10*(J:ℝ))) = √G := by
    rw [← rpow_natCast_mul (by positivity : 0 ≤ G^J),
      ← rpow_natCast_mul hg.le,sqrt_eq_rpow]
    congr 1
    push_cast
    have : (J:ℝ) ≠ 0 := by positivity
    field_simp; ring
  apply (mul_le_mul (le_sqrt_of_sq_le ht)
    (rpow_le_rpow (Nat.cast_nonneg _) hz (by positivity)) (by positivity)
      (sqrt_nonneg _)).trans_eq
  rw [h,← sq,sq_sqrt hg.le]

theorem cubic_strip_max_bound {X Y Z : CubicStrip} {J M U : ℕ} {a : ℤ} {G : ℝ}
    (hg : 10 ≤ G) (hm : (M:ℝ) ≤ G) (hu : (U:ℝ) ≤ G) (ha : (a.natAbs:ℝ) ≤ G)
    (hx : (X.hi:ℝ) ≤ G) (hy : (Y.hi:ℝ) ≤ G) (hz : (Z.hi:ℝ) ≤ G)
    (h₁ : J*X.D ≤ X.hi) (h₂ : J*Y.D ≤ Y.hi) (h₃ : J*Z.D ≤ Z.hi) :
    (cubicStripMax X Y Z J M U a:ℝ) ≤ G^5 := by
  have hG : 1 ≤ G := by linarith
  have h (T : CubicStrip) (ht : (T.hi:ℝ) ≤ G) (hd : J*T.D ≤ T.hi) :
      ((T.hi+J*T.D:ℕ):ℝ) ≤ G+G := by
    rw [Nat.cast_add]
    exact add_le_add ht ((Nat.cast_le.mpr hd).trans ht)
  have hv := add_le_add hu (add_le_add (mul_le_mul hm
    (mul_le_mul (mul_le_mul (h X hx h₁) (h Y hy h₂) (by positivity) (by positivity))
      (h Z hz h₃) (by positivity) (by positivity)) (by positivity) (by positivity)) ha)
  push_cast at hv
  simp only [cubicStripMax,Nat.cast_add,Nat.cast_mul]
  apply hv.trans
  have ht : G ≤ G^4 := le_self_pow₀ hG (by decide)
  have hs : 10*G^4 ≤ G^5 := by
    rw [pow_succ' G 4]
    exact mul_le_mul_of_nonneg_right hg (by positivity)
  calc
    _ = 8*G^4+2*G := by ring
    _ ≤ _ := by linarith only [ht,hs]

theorem cubic_size_bound {X Y Z : CubicStrip} {M Q R U L : ℕ} {η G : ℝ}
    (hu : L ≤ U) (hg : (U:ℝ) ≤ G) (hp : ((Q*R:ℕ):ℝ) ≤ G) (hm : (M:ℝ) ≤ G)
    (hx : (X.col 0).Fits L U η) (hy : (Y.col 0).Fits L U η) (hz : (Z.col 0).Fits L U η) :
    (cubicSize Q R M X.H Y.H Z.H:ℝ) ≤ G^5 := by
  have hG := (Nat.cast_nonneg _).trans hg
  have h (T : CubicStrip) (ht : (T.col 0).Fits L U η) : (T.H:ℝ) ≤ G := by
    have hh : 2*T.H < L := ht.short
    exact (Nat.cast_le.mpr (show T.H ≤ U by omega)).trans hg
  rw [cubicSize,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul (Q*R),Nat.cast_mul X.H]
  apply (mul_le_mul (mul_le_mul (mul_le_mul hp hm (by positivity) hG)
    (mul_le_mul (h X hx) (h Y hy) (by positivity) hG) (by positivity) (by positivity))
    (h Z hz) (by positivity) (by positivity)).trans_eq
  ring

theorem cubic_discount {G V A : ℝ} {k u v : ℕ}
    (hg : 1 ≤ G) (hv : 0 ≤ V) (ha : A ≤ G^u) (he : u+k ≤ v) :
    A*V/G^v ≤ V/G^k := by
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_right_comm,mul_comm V]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right ha (by positivity)).trans
      ((pow_add _ _ _).symm.le.trans (pow_le_pow_right₀ hg he))) hv

theorem cubic_edge_discount {G V T : ℝ}
    (hg : 128 ≤ G) (hv : 0 ≤ V) (ht : 0 ≤ T) (hT : T ≤ G) :
    6*(G^58)⁻¹*V*(T^2+16*T) ≤ V/G^53 := by
  have h₁ : 1 ≤ G := by linarith
  have h₂ : 6*(T^2+16*T) ≤ G^3 := by
    apply (mul_le_mul_of_nonneg_left (add_le_add
      (pow_le_pow_left₀ ht hT 2) (mul_le_mul (by linarith : 16 ≤ G) hT ht (by positivity)))
      (by norm_num : (0:ℝ) ≤ 6)).trans
    have h := mul_le_mul_of_nonneg_right (by linarith : 12 ≤ G) (sq_nonneg G)
    linarith
  apply le_trans _ (cubic_discount h₁ hv h₂ (by decide : 3+53 ≤ 58))
  exact le_of_eq (by ring)

theorem cubic_tail_discount {G V P U : ℝ} {J : ℕ}
    (hg : 128 ≤ G) (hj : 4 ≤ J) (hv : 0 ≤ V) (hp : 0 ≤ P) (hu : 0 ≤ U)
    (hP : P ≤ G^J) (hU : U ≤ G^J) :
    2*P*U^2*((G^18)⁻¹)^J*V ≤ V/G^53 := by
  have h₁ : 1 ≤ G := by linarith
  have ht : 2*P*U^2 ≤ G^(1+J+J*2) := by
    rw [pow_add,pow_add,pow_one,pow_mul]
    exact mul_le_mul (mul_le_mul (by linarith : 2 ≤ G) hP hp (by positivity))
      (pow_le_pow_left₀ hu hU 2) (by positivity) (by positivity)
  rw [inv_pow,← pow_mul,mul_right_comm _ _ V,← div_eq_mul_inv]
  exact cubic_discount h₁ hv ht (by omega)

theorem cubic_principal_discount {G M V T : ℝ}
    (hg : 128 ≤ G) (hm : 0 ≤ M) (hv : M*G^300 ≤ V) (ht : 0 ≤ T) (hT : T ≤ G) :
    8*M*(G^80)^3*T^4*16^4 ≤ V/G^53 := by
  have h₁ : 1 ≤ G := by linarith
  have hc : (8:ℝ)*16^4 ≤ G^3 :=
    (by norm_num : (8:ℝ)*16^4 ≤ 128^3).trans (pow_le_pow_left₀ (by norm_num) hg _)
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ = M*((8*16^4)*(G^80)^3*T^4*G^53) := by ring
    _ ≤ M*(G^3*(G^80)^3*G^4*G^53) := by gcongr
    _ = M*G^300 := by ring
    _ ≤ _ := hv

theorem cubic_tax_discount {G : ℝ} (hg : 128 ≤ G) :
    0 ≤ cubicTax (G^80) ∧ cubicTax (G^80) ≤ G^82 := by
  have h₁ : 1 ≤ G := by linarith
  refine ⟨by unfold cubicTax; positivity,?_⟩
  have hpi := mul_le_mul_of_nonneg_right Real.pi_lt_four.le (by positivity : 0 ≤ G^80)
  have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 128) hg 2
  have ht := mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ G^80)
  unfold cubicTax
  linarith only [hpi,ht,one_le_pow₀ h₁ (n:=80)]

set_option maxHeartbeats 700000 in
theorem cubic_main_discount {G V d F : ℝ} (hg : 128 ≤ G) (hv : 0 ≤ V)
    (hd : 0 ≤ d) (hd' : d ≤ G) (hf : 0 ≤ F) (hf' : F ≤ G) :
    √(64*d^8*(cubicTax (G^80))^6*F*((G^80)^6*8*(3*(V^2/(G^100)^15)))) ≤ V/G^53 := by
  have h₁ : 1 ≤ G := by linarith
  obtain ⟨ht,ht'⟩ := cubic_tax_discount hg
  have hc : (64:ℝ)*8*3 ≤ G^2 :=
    (by norm_num : (64:ℝ)*8*3 ≤ 128^2).trans (pow_le_pow_left₀ (by norm_num) hg _)
  let A := 64*d^8*(cubicTax (G^80))^6*F*(G^80)^6*8*3
  have hA : A ≤ G^983 := by
    calc
      A = (64*8*3)*d^8*(cubicTax (G^80))^6*F*(G^80)^6 := by unfold A; ring
      _ ≤ G^2*G^8*(G^82)^6*G*(G^80)^6 := by gcongr
      _ = G^983 := by ring
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity,?_⟩
  rw [div_pow,← pow_mul G 53,← pow_mul G 100]
  apply le_trans _ (cubic_discount h₁ (sq_nonneg V) hA (by decide : 983+53*2 ≤ 100*15))
  unfold A
  exact le_of_eq (by ring)

theorem cubic_discount_wrap {G V A B D E F : ℝ} (hg : 128 ≤ G) (hv : 0 ≤ V)
    (hf : F ≤ G) (ha : A ≤ V/G^53) (hb : B ≤ V/G^53) (hd : D ≤ V/G^53)
    (he : E ≤ V/G^53) :
    max 1 F*(A+(B+(D+E))) ≤ V/G^50 := by
  have h₁ : 1 ≤ G := by linarith
  apply le_trans (b:=max 1 F*(4*(V/G^53)))
  · exact mul_le_mul_of_nonneg_left (by linarith only [ha,hb,hd,he])
      (le_trans zero_le_one (le_max_left _ _))
  apply (mul_le_mul_of_nonneg_right (max_le h₁ hf) (by positivity : 0 ≤ 4*(V/G^53))).trans
  rw [show G*(4*(V/G^53)) = (4*G)*V/G^53 by ring]
  exact cubic_discount h₁ hv
    ((mul_le_mul_of_nonneg_right (by linarith : 4 ≤ G) (by positivity : 0 ≤ G)).trans_eq
      (sq G).symm) (by decide : 2+50 ≤ 53)

set_option maxHeartbeats 1500000 in
theorem cubic_full_discount {X Y Z : CubicStrip} {Q R M d J L U : ℕ} {a : ℤ}
    {G C D T : ℝ} (hg : 128 ≤ G) (hj : 4 ≤ J)
    (hc : 0 < C) (hd : 0 < D) (ht : 0 < T) (hC : C^2 ≤ G) (hD : D^2 ≤ G) (hT : T^2 ≤ G)
    (hd' : (d:ℝ) ≤ G) (hp : ((Q*R:ℕ):ℝ) ≤ G^J)
    (hm : (M:ℝ) ≤ G^J) (hu : (U:ℝ) ≤ G^J) (ha : (a.natAbs:ℝ) ≤ G^J)
    (hL : L ≤ U)
    (hx : (X.hi:ℝ) ≤ G^J) (hy : (Y.hi:ℝ) ≤ G^J) (hz : (Z.hi:ℝ) ≤ G^J)
    (hv : G^300 ≤ (X.hi:ℝ)*Y.hi*Z.hi)
    (hX : CubicCut X L U (Q*R) J (G^58)⁻¹ (G^18)⁻¹ (G^80))
    (hY : CubicCut Y L U (Q*R) J (G^58)⁻¹ (G^18)⁻¹ (G^80))
    (hZ : CubicCut Z L U (Q*R) J (G^58)⁻¹ (G^18)⁻¹ (G^80)) :
    cubicFullPrice Q R M d J U a X Y Z (G^58)⁻¹ (G^18)⁻¹ (G^80)
      (G^100) (1/(10*(J:ℝ))) C D T ≤ ((M:ℝ)*X.hi*Y.hi*Z.hi)/G^50 := by
  let V := (M:ℝ)*X.hi*Y.hi*Z.hi
  have hV : 0 ≤ V := by unfold V; positivity
  have h₀ : 0 < G := by linarith
  have h₁ : 1 ≤ G := by linarith
  have hJ : 0 < J := by omega
  have hB : 10 ≤ G^J := le_trans (by linarith : 10 ≤ G) (le_self_pow₀ h₁ hJ.ne')
  have h₅ : G^J ≤ (G^J)^5 := le_self_pow₀ (by linarith) (by decide)
  have hδ := inv_le_one_of_one_le₀ (one_le_pow₀ h₁ (n:=58))
  have hK := cubic_tiny h₀ hJ hC (cubic_size_bound hL hu hp hm hX.fits hY.fits hZ.fits)
  have hE := cubic_tiny h₀ hJ hD (cubic_strip_max_bound hB hm hu ha hx hy hz
    (hX.width hδ) (hY.width hδ) (hZ.width hδ))
  have ht' := cubic_tiny h₀ hJ hT (hu.trans h₅)
  have hT' := cubic_tiny h₀ hJ hT (hp.trans h₅)
  have hm' : (M:ℝ)*G^300 ≤ V := by
    apply (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg M)).trans_eq
    unfold V
    ring
  unfold cubicFullPrice cubicEdgePrice cubicChoiceCost cubicMinorPrice
  exact cubic_discount_wrap hg hV hT' (cubic_edge_discount hg hV (by positivity) hE)
    (cubic_main_discount hg hV (Nat.cast_nonneg d) hd' (by positivity) hK)
    (cubic_tail_discount hg hj hV (Nat.cast_nonneg _) (Nat.cast_nonneg _) hp hu)
    (cubic_principal_discount hg (Nat.cast_nonneg M) hm' (by positivity) ht')

def cubicDivisor (a : ℤ) (d f : ℕ) (B : Finset ℕ) (α : ℕ → ℂ)
    (L₁ N₁ L₂ N₂ L₃ N₃ n : ℕ) : ℂ :=
  if Squarefree n ∧ (a.natAbs*d).Coprime n then
    ∑ b ∈ B, α b * ∑ i ∈ Icc L₁ N₁, ∑ j ∈ Icc L₂ N₂, ∑ k ∈ Icc L₃ N₃,
      cubicAtom a (d*n) (f*b*(i*j*k))
  else 0

def CubicDyadicBound : Prop :=
  ∀ J : ℕ, 4 ≤ J → ∃ G₀ : ℝ, 128 ≤ G₀ ∧ ∀ {G : ℝ}, G₀ ≤ G →
    ∀ {Q₀ Q R₀ R M d f L₁ N₁ L₂ N₂ L₃ N₃ : ℕ} {a : ℤ}
      {A I B : Finset ℕ} {α : ℕ → ℂ},
      0 < Q₀ → Q₀ ≤ Q → Q ≤ 2*Q₀ → 0 < R₀ → R₀ ≤ R → R ≤ 2*R₀ → 0 < M →
      A ⊆ Icc Q₀ Q → I ⊆ Icc R₀ R → B ⊆ Icc 1 M → (∀ b ∈ B, ‖α b‖ ≤ 1) →
      a.natAbs.Coprime d → 0 < d → 0 < f → a.natAbs < L₁*L₂*L₃ →
      (d:ℝ) ≤ G → ((d*(Q*R):ℕ):ℝ) ≤ G^J → ((f*M:ℕ):ℝ) ≤ G^J → (a.natAbs:ℝ) ≤ G^J →
      G^90 ≤ (N₁:ℝ) → G^90 ≤ (N₂:ℝ) → G^90 ≤ (N₃:ℝ) →
      N₁ ≤ Q*R → N₂ ≤ Q*R → N₃ ≤ Q*R → G^300 ≤ (N₁:ℝ)*N₂*N₃ →
      let V := ((f*M:ℕ):ℝ)*N₁*N₂*N₃
      let S := G^100
      (Q:ℝ)^7*(R:ℝ)^9 ≤ V^4*S → (Q:ℝ)^9*R ≤ V^((32:ℝ)/7)*S →
      ((f*M:ℕ):ℝ)*((Q:ℝ)*R)^((15:ℝ)/8)*S^18 ≤ V →
      (N₃:ℝ) ≤ V^((3:ℝ)/7)*S^2 → V ≤ (N₃:ℝ)^3*(f*M:ℕ)*S →
      (∑ q ∈ A, ∑ r ∈ I, ‖cubicDivisor a d f B α L₁ N₁ L₂ N₂ L₃ N₃ (q*r)‖) ≤ V/G^50

set_option maxHeartbeats 2100000 in
theorem cubic_dyadic_of_prime (hp : cubicPrimePoint) (hB : cubicPrimeTwist) :
    CubicDyadicBound := by
  intro J hj
  have hj' : 0 < J := by omega
  obtain ⟨C,D,T,hC,hD,hT,h⟩ := cubic_rate_of_prime hp hB
    (by positivity : 0 < 1/(10*(J:ℝ)))
  refine ⟨max 128 (max (J:ℝ) (max (C^2) (max (D^2) (T^2)))),le_max_left _ _,?_⟩
  intro G hg Q₀ Q R₀ R M d f L₁ N₁ L₂ N₂ L₃ N₃ a A I B α hQ hq hq' hR hr hr' hM
    hA hI hB' hα ha hd hf ht hd' hu hm ha' hx hy hz hx' hy' hz' hv V S h₁ h₂ h₃ h₄ h₅
  simp only [max_le_iff] at hg
  obtain ⟨hG,hJ,hC',hD',hT'⟩ := hg
  have hG' : 1 ≤ G := by linarith
  have : NeZero d := ⟨hd.ne'⟩
  let P := Q*R
  let L := Q₀*R₀
  let U := d*P
  have hL : 0 < L := Nat.mul_pos hQ hR
  have hU : L ≤ U := (Nat.mul_le_mul hq hr).trans (Nat.le_mul_of_pos_left _ hd)
  have hP : (P:ℝ) ≤ G^J := (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ hd)).trans hu
  have hp' : (P:ℝ) ≤ 16*L := by
    have hh := (Nat.mul_le_mul hq' hr').trans_eq (show 2*Q₀*(2*R₀) = 4*L by unfold L; ring)
    exact_mod_cast hh.trans (Nat.mul_le_mul_right L (by decide : 4 ≤ 16))
  have hu' : (U:ℝ) ≤ G*P := by
    rw [show U = d*P from rfl,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right hd' (Nat.cast_nonneg _)
  have hl (q : ℕ) (hq : q ∈ A) (r : ℕ) (hr : r ∈ I) : L ≤ d*(q*r) :=
    (Nat.mul_le_mul (mem_Icc.mp (hA hq)).1 (mem_Icc.mp (hI hr)).1).trans
      (Nat.le_mul_of_pos_left _ hd)
  have hi (q : ℕ) (hq : q ∈ A) (r : ℕ) (hr : r ∈ I) : d*(q*r) ≤ U :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul (mem_Icc.mp (hA hq)).2 (mem_Icc.mp (hI hr)).2)
  have hl₁ : 0 < L₁ := Nat.pos_of_ne_zero (by intro h; rw [h,zero_mul,zero_mul] at ht; omega)
  have hl₂ : 0 < L₂ := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero,zero_mul] at ht; omega)
  have hl₃ : 0 < L₃ := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at ht; omega)
  let X := cubicTune P G ⟨L₁,N₁,0,0⟩
  let Y := cubicTune P G ⟨L₂,N₂,0,0⟩
  let Z := cubicTune P G ⟨L₃,N₃,0,0⟩
  have hX := cubic_tune_cut (X:=⟨L₁,N₁,0,0⟩) hG hJ hL hp' hu' hl₁ hx hx'
  have hY := cubic_tune_cut (X:=⟨L₂,N₂,0,0⟩) hG hJ hL hp' hu' hl₂ hy hy'
  have hZ := cubic_tune_cut (X:=⟨L₃,N₃,0,0⟩) hG hJ hL hp' hu' hl₃ hz hz'
  have hcase : CubicCase Q R (f*M) X Y Z S := ⟨h₁,h₂,h₃,h₄,h₅⟩
  have h' := h (X:=X) (Y:=Y) (Z:=Z) (S:=S) (J:=J)
    (δ:=(G^58)⁻¹) (η:=(G^18)⁻¹) (W:=G^80)
    hQ hq hq' hR hr hr' hM hA hI hB' ha hf ht hα hl hi hp'
    (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hG')) (by positivity)
    (one_le_pow₀ hG') (one_le_pow₀ hG') hX hY hZ hcase
  have he (n : ℕ) : cubicDivisor a d f B α L₁ N₁ L₂ N₂ L₃ N₃ n =
      cubicPhysical a d f B α X Y Z n := by
    simp only [cubicDivisor,cubicPhysical,cubicStripBox,cubicProduct,CubicStrip.window,
      X,Y,Z,cubicTune,add_zero,sum_product]
  simp_rw [he]
  apply h'.trans
  exact cubic_full_discount (X:=X) (Y:=Y) (Z:=Z) hG hj hC hD hT hC' hD' hT' hd' hP hm hu ha' hU
    ((Nat.cast_le.mpr hx').trans hP) ((Nat.cast_le.mpr hy').trans hP)
    ((Nat.cast_le.mpr hz').trans hP) hv hX hY hZ

end
end MaynardReduction.FactorRow
