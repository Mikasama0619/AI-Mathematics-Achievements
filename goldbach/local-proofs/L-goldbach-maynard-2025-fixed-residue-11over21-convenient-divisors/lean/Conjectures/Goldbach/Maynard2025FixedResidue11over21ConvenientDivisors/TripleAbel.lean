import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.FourierMass
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue

/- Section 18. Separate the moving cutoff and the two outer coordinates
without a two-dimensional Fourier envelope. The cutoff loses at most one
unit per binary digit. The smooth factor loses two variation factors.
The column index must omit h when a prescribed frequency profile is used:
perform the h sum first and put that sum into A. -/
namespace MaynardReduction.TripleCRT
open Finset
open scoped Classical

variable {α ι : Type*} {X : Finset α} {I : Finset ι}
  {A : α → ι → ℂ} {B : ℝ}

def RectBound (X : Finset α) (I : Finset ι) (A : α → ι → ℂ) (B : ℝ) : Prop :=
  ∀ (p : α → ℂ) (q : ι → ℂ) (r s : ℝ), 0 ≤ r → 0 ≤ s →
    (∀ x ∈ X, ‖p x‖ ≤ r) → (∀ i ∈ I, ‖q i‖ ≤ s) →
    ‖∑ x ∈ X, ∑ i ∈ I, p x * q i * A x i‖ ≤ r * s * B

set_option maxHeartbeats 700000 in
theorem RectBound.label (h : RectBound X I A B) {N : ℕ} [NeZero N]
    (D : α → Prop) [DecidablePred D] (t : α → ℕ) (n : ι → ℕ)
    (ht : ∀ x ∈ X, D x → t x < N) (hn : ∀ i ∈ I, n i < N) :
    ‖∑ x ∈ X, ∑ i ∈ I, if D x ∧ t x = n i then A x i else 0‖ ≤ B := by
  let p (k : ZMod N) (x : α) :=
    if D x then ZMod.stdAddChar (k * (t x:ZMod N)) else 0
  let q (k : ZMod N) (i : ι) := star (ZMod.stdAddChar (k * (n i:ZMod N)))
  have he : (N:ℂ) * (∑ x ∈ X, ∑ i ∈ I, if D x ∧ t x = n i then A x i else 0) =
      ∑ k : ZMod N, ∑ x ∈ X, ∑ i ∈ I, p k x * q k i * A x i := by
    rw [mul_sum,sum_comm]
    apply sum_congr rfl
    intro x hx
    rw [mul_sum,sum_comm]
    apply sum_congr rfl
    intro i hi
    by_cases hd : D x
    · have hc : (t x:ZMod N) = (n i:ZMod N) ↔ t x = n i := by
        refine ⟨fun hc => ?_,fun hc => congrArg (fun a : ℕ => (a:ZMod N)) hc⟩
        simpa only [ZMod.val_natCast_of_lt (ht x hx hd), ZMod.val_natCast_of_lt (hn i hi)]
          using congrArg ZMod.val hc
      rw [← sum_mul]
      simp only [p,q,hd,ite_true,true_and,FactorRow.char_orthogonal,hc,ite_mul,mul_ite,
        zero_mul,mul_zero]
    · simp [p,hd]
  have hh : ‖(N:ℂ) * (∑ x ∈ X, ∑ i ∈ I, if D x ∧ t x = n i then A x i else 0)‖ ≤
      ∑ _k : ZMod N, B := by
    rw [he]
    refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
    have hp : ∀ x ∈ X, ‖p k x‖ ≤ 1 := by
      intro x _
      by_cases hd : D x <;> simp [p,hd,ZMod.stdAddChar_apply]
    have hq : ∀ i ∈ I, ‖q k i‖ ≤ 1 := by
      intro i _
      simp [q,ZMod.stdAddChar_apply]
    simpa only [one_mul] using h (p k) (q k) 1 1 zero_le_one zero_le_one hp hq
  rw [norm_mul,Complex.norm_natCast,sum_const,card_univ,ZMod.card,nsmul_eq_mul] at hh
  exact (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr (NeZero.pos N) : (0:ℝ) < N)).mp hh

set_option maxHeartbeats 900000 in
theorem RectBound.prefix_cut (h : RectBound X I A B) (m : ℕ)
    (n : ι → ℕ) (t : α → ℕ) (hn : ∀ i ∈ I, n i < 2^m) :
    ‖∑ x ∈ X, ∑ i ∈ I, if n i < t x then A x i else 0‖ ≤ ((m:ℝ)+1) * B := by
  induction m generalizing n t with
  | zero =>
    let p : α → ℂ := fun x => if 0 < t x then 1 else 0
    have hp : ∀ x ∈ X, ‖p x‖ ≤ 1 := by
      intro x _
      unfold p
      split <;> simp
    have he : (∑ x ∈ X, ∑ i ∈ I, if n i < t x then A x i else 0) =
        ∑ x ∈ X, ∑ i ∈ I, p x * 1 * A x i := by
      refine sum_congr rfl fun x _ => sum_congr rfl fun i hi => ?_
      have h0 := hn i hi
      rw [pow_zero] at h0
      simp [show n i = 0 by omega,p,ite_mul]
    rw [he]
    simpa using h p (fun _ => 1) 1 1 zero_le_one zero_le_one hp (by simp)
  | succ m ih =>
    have h₁ := ih (fun i => n i / 2) (fun x => t x / 2) (by
      intro i hi
      have hni := hn i hi
      rw [pow_succ] at hni
      omega)
    let D (x : α) := t x % 2 = 1 ∧ t x ≤ 2^(m+1)
    have h₂ := h.label (N:=2^(m+1)) D (fun x => t x - 1) n (by
      intro x _ hx
      dsimp only [D] at hx
      omega) hn
    have he : (∑ x ∈ X, ∑ i ∈ I, if n i < t x then A x i else 0) =
        (∑ x ∈ X, ∑ i ∈ I, if n i / 2 < t x / 2 then A x i else 0) +
        (∑ x ∈ X, ∑ i ∈ I, if D x ∧ t x - 1 = n i then A x i else 0) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i hi => ?_
      have hni := hn i hi
      unfold D
      split_ifs <;> first | omega | simp
    rw [he]
    refine (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans (le_of_eq ?_))
    push_cast
    ring

theorem RectBound.columns (h : RectBound X I A B) {f : ι → ℂ} {K : ℝ}
    (hp : 0 ≤ K) (hf : ∀ i ∈ I, ‖f i‖ ≤ K) :
    RectBound X I (fun x i => f i * A x i) (K * B) := by
  intro p q r s hr hs hu hv
  have hq : ∀ i ∈ I, ‖q i * f i‖ ≤ s*K := by
    intro i hi
    rw [norm_mul]
    exact mul_le_mul (hv i hi) (hf i hi) (norm_nonneg _) hs
  simpa only [mul_assoc] using h p (fun i => q i * f i) r (s*K) hr (mul_nonneg hs hp) hu hq

set_option maxHeartbeats 700000 in
theorem RectBound.steps {F : ℕ → α → ι → ℂ} {B₀ B₁ : ℝ} {U : ℕ} {c : α → ℕ}
    (hc : ∀ x ∈ X, c x ≤ U) (h₀ : RectBound X I (F 0) B₀)
    (h₁ : ∀ u ∈ range U, RectBound X I (fun x i => F (u+1) x i - F u x i) B₁) :
    RectBound X I (fun x i => F (c x) x i) (B₀ + U * B₁) := by
  intro p q r s hr hs hu hv
  let G (u : ℕ) (x : α) := if u < c x then p x else 0
  have he : (∑ x ∈ X, ∑ i ∈ I, p x * q i * F (c x) x i) =
      (∑ x ∈ X, ∑ i ∈ I, p x * q i * F 0 x i) +
      ∑ u ∈ range U, ∑ x ∈ X, ∑ i ∈ I,
        G u x * q i * (F (u+1) x i - F u x i) := by
    rw [sum_comm (s:=range U) (t:=X),← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    rw [sum_comm (s:=range U) (t:=I),← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have hf : (range U).filter (fun u => u < c x) = range (c x) := by
      ext u
      rw [mem_filter,mem_range,mem_range]
      exact ⟨And.right,fun h => ⟨h.trans_le (hc x hx),h⟩⟩
    simp only [G,ite_mul,zero_mul]
    rw [← sum_filter,hf,← mul_sum,sum_range_sub (fun u => F u x i)]
    ring
  rw [he]
  apply (norm_add_le _ _).trans
  have hu' (u : ℕ) : ∀ x ∈ X, ‖G u x‖ ≤ r := by
    intro x hx
    unfold G
    split
    · exact hu x hx
    · rw [norm_zero]; exact hr
  refine (add_le_add (h₀ p q r s hr hs hu hv)
    ((norm_sum_le _ _).trans (sum_le_sum fun u h => h₁ u h (G u) q r s hr hs (hu' u) hv))).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem RectBound.slice (h : RectBound X I A B)
    {v : α → ℕ} {V : ℕ} (hv : ∀ x ∈ X, v x ≤ V)
    (f : ℕ → ι → ℂ) {K L : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hf : ∀ i ∈ I, ‖f 0 i‖ ≤ K)
    (hd : ∀ u ∈ range V, ∀ i ∈ I, ‖f (u+1) i - f u i‖ ≤ L) :
    RectBound X I (fun x i => f (v x) i * A x i) (K * B + V * (L * B)) := by
  apply RectBound.steps (F:=fun u x i => f u i * A x i) hv
  · exact h.columns hK hf
  intro u hu
  simp only [← sub_mul]
  exact h.columns hL (hd u hu)

theorem increment {F G : ℝ → ℂ} {K : ℝ}
    (h : ∀ t, HasDerivAt F (G t) t) (hb : ∀ t, ‖G t‖ ≤ K) (x v : ℝ) :
    ‖F (x+v) - F x‖ ≤ K * ‖v‖ := by
  have ht := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=F) (f':=G) (fun t _ => (h t).hasDerivWithinAt) (fun t _ => hb t)
    (convex_univ : Convex ℝ (Set.univ : Set ℝ)) (Set.mem_univ x) (Set.mem_univ (x+v))
  simpa only [add_sub_cancel_left] using ht

theorem rectangle_increment {F G H : ℝ → ℂ} {K : ℝ}
    (h : ∀ t, HasDerivAt F (G t) t) (h' : ∀ t, HasDerivAt G (H t) t)
    (hb : ∀ t, ‖H t‖ ≤ K) (x u v : ℝ) :
    ‖(F (x+v+u) - F (x+v)) - (F (x+u) - F x)‖ ≤ K * ‖u‖ * ‖v‖ := by
  exact increment (F:=fun z => F (z+u)-F z) (G:=fun z => G (z+u)-G z)
    (fun z => (HasDerivAt.comp_add_const z u (h (z+u))).sub (h z))
    (fun z => increment h' hb z u) x v

set_option maxHeartbeats 900000 in
theorem RectBound.smooth (h : RectBound X I A B)
    {u v : α → ℕ} {U V : ℕ} (hu : ∀ x ∈ X, u x ≤ U) (hv : ∀ x ∈ X, v x ≤ V)
    {F G H : ℝ → ℂ} {K R S : ℝ} (hK : 0 ≤ K) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hF : ∀ z, ‖F z‖ ≤ K) (hG : ∀ z, ‖G z‖ ≤ K) (hH : ∀ z, ‖H z‖ ≤ K)
    (h₁ : ∀ z, HasDerivAt F (G z) z) (h₂ : ∀ z, HasDerivAt G (H z) z)
    {a b : ι → ℝ} (ha : ∀ i ∈ I, ‖a i‖ ≤ R) (hb : ∀ i ∈ I, ‖b i‖ ≤ S) :
    RectBound X I (fun x i => F (a i * u x + b i * v x) * A x i)
      (K * (1 + U * R) * (1 + V * S) * B) := by
  let P (r s : ℕ) (i : ι) := F (a i * r + b i * s)
  have hp (r s : ℕ) (i : ι) :
      P (r+1) s i = F (a i * r + b i * s + a i) := by
    unfold P
    push_cast
    congr 1
    ring
  have hq (r s : ℕ) (i : ι) :
      P r (s+1) i = F (a i * r + b i * s + b i) := by
    unfold P
    push_cast
    congr 1
    ring
  rw [show K * (1 + U * R) * (1 + V * S) * B =
      (K*B + V*(K*S*B)) + U*((K*R)*B + V*(K*R*S*B)) by ring]
  apply RectBound.steps (F:=fun r x i => P r (v x) i * A x i) hu
  · apply h.slice hv (P 0) hK (mul_nonneg hK hS)
    · exact fun i _ => hF _
    intro s _ i hi
    rw [hq]
    exact (increment h₁ hG _ (b i)).trans (mul_le_mul_of_nonneg_left (hb i hi) hK)
  intro r _
  simp only [← sub_mul]
  apply h.slice hv (fun s i => P (r+1) s i - P r s i) (mul_nonneg hK hR)
    (mul_nonneg (mul_nonneg hK hR) hS)
  · intro i hi
    rw [hp]
    exact (increment h₁ hG _ (a i)).trans (mul_le_mul_of_nonneg_left (ha i hi) hK)
  intro s _ i hi
  rw [hp,hq,hp]
  have he : a i * r + b i * ((s+1:ℕ):ℝ) = a i * r + b i * s + b i := by
    push_cast
    ring
  rw [he]
  exact (rectangle_increment h₁ h₂ hH _ (a i) (b i)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (ha i hi) hK) (hb i hi)
      (norm_nonneg _) (mul_nonneg hK hR))

/- In the switched sum use a i = g divided by k e Q.
The outer pair x carries c and d, the column i carries k, e and n.
Equality of the two copies of k can stay inside A. -/
set_option maxHeartbeats 900000 in
theorem RectBound.gap (h : RectBound X I A B)
    {c d : α → ℕ} {C D : ℕ} (hc : ∀ x ∈ X, c x ≤ C)
    (hd : ∀ x ∈ X, d x ≤ D) (hd' : ∀ x ∈ X, 0 < d x)
    {F G H : ℝ → ℂ} {K R S : ℝ} (hK : 0 ≤ K) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hF : ∀ z, ‖F z‖ ≤ K) (hG : ∀ z, ‖G z‖ ≤ K) (hH : ∀ z, ‖H z‖ ≤ K)
    (h₁ : ∀ z, HasDerivAt F (G z) z) (h₂ : ∀ z, HasDerivAt G (H z) z)
    {a : ι → ℝ} {n : ι → ℕ} (ha : ∀ i ∈ I, ‖a i‖ ≤ R)
    (hb : ∀ i ∈ I, ‖a i * n i‖ ≤ S) (m : ℕ) (hn : ∀ i ∈ I, 0 < n i ∧ n i < 2^m)
    (Δ : ℝ) :
    ‖∑ x ∈ X, ∑ i ∈ I, if Δ ≤ (c x:ℝ) - (d x:ℝ) * n i then
        F (a i * ((c x:ℝ) - (d x:ℝ) * n i)) * A x i else 0‖ ≤
      ((m:ℝ)+1) * (K * (1 + C * R) * (1 + D * S) * B) := by
  have hb' : ∀ i ∈ I, ‖-(a i * n i)‖ ≤ S := fun i hi => by rw [norm_neg]; exact hb i hi
  have hs := h.smooth hc hd hK hR hS hF hG hH h₁ h₂ ha hb'
  let t (x : α) := ⌊((c x:ℝ) - Δ) / (d x:ℝ)⌋₊ + 1
  refine le_trans (le_of_eq (congrArg norm ?_))
    (hs.prefix_cut m n t (fun i hi => (hn i hi).2))
  refine sum_congr rfl fun x hx => sum_congr rfl fun i hi => ?_
  have hdx : (0:ℝ) < d x := Nat.cast_pos.mpr (hd' x hx)
  have he : n i < t x ↔ Δ ≤ (c x:ℝ) - (d x:ℝ) * n i := by
    unfold t
    rw [Nat.lt_succ_iff,Nat.le_floor_iff' (hn i hi).1.ne',le_div_iff₀ hdx]
    constructor <;> intro h' <;> linarith
  refine if_congr he.symm ?_ rfl
  rw [show a i * ((c x:ℝ) - (d x:ℝ) * n i) =
    a i * c x + -(a i * n i) * d x by ring]

end MaynardReduction.TripleCRT
