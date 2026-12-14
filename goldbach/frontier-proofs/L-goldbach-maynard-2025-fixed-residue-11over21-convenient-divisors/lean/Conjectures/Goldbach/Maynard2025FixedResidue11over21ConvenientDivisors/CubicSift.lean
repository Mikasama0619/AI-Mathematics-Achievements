import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.CubicPrice
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.ColorCost
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleLifts

/- Section 19. Truncate the exact divisor expansion at z^k. Any
exceptional tuple has at least k small primes in its product and
pays for itself in the next divisor moment. The moment argument
uses only the multiplicative grid, including for shifted totals. -/

namespace MaynardReduction.FactorRow
open Finset Real ArithmeticFunction
open scoped Classical
noncomputable section

def cubicTau (n : ℕ) : ℝ := n.divisors.card

theorem cubic_tau_nn (n : ℕ) : 0 ≤ cubicTau n := Nat.cast_nonneg _

theorem cubic_tau_one {n : ℕ} (hn : 0 < n) : 1 ≤ cubicTau n := by
  unfold cubicTau
  exact_mod_cast (show 1 ≤ n.divisors.card from card_pos.mpr
    ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hn.ne'⟩⟩)

theorem cubic_tau_mono {d n : ℕ} (hd : d ∣ n) (hn : 0 < n) : cubicTau d ≤ cubicTau n := by
  apply Nat.cast_le.mpr
  apply card_le_card
  exact fun t ht => Nat.mem_divisors.mpr
    ⟨(Nat.mem_divisors.mp ht).1.trans hd,hn.ne'⟩

theorem cubic_tau_mul (m n : ℕ) : cubicTau (m*n) ≤ cubicTau m*cubicTau n := by
  unfold cubicTau
  rw [← Nat.cast_mul,Nat.cast_le,← card_product]
  let f := fun p : ℕ × ℕ => p.1*p.2
  apply le_trans _ (card_image_le (f:=f))
  apply card_le_card
  intro d hd
  obtain ⟨h,hne⟩ := Nat.mem_divisors.mp hd
  obtain ⟨u,v,hu,hv,he⟩ := Nat.dvd_mul.mp h
  exact mem_image.mpr ⟨(u,v),mem_product.mpr
    ⟨Nat.mem_divisors.mpr ⟨hu,left_ne_zero_of_mul hne⟩,
      Nat.mem_divisors.mpr ⟨hv,right_ne_zero_of_mul hne⟩⟩,he⟩

def cubicLog (N : ℕ) : ℝ := 1+Real.log N

theorem cubic_log_one {N : ℕ} (hN : 0 < N) : 1 ≤ cubicLog N :=
  le_add_of_nonneg_right (log_nonneg (by exact_mod_cast hN))

def cubicHarm (k n : ℕ) := cubicTau n^k/(n:ℝ)

theorem cubic_harm_nn (k n : ℕ) : 0 ≤ cubicHarm k n := by
  unfold cubicHarm cubicTau
  positivity

theorem cubic_harm_step {n N : ℕ} (hn : n ∈ Icc 1 N) (k : ℕ) :
    cubicHarm (k+1) n ≤
      ∑ p ∈ (Icc 1 N ×ˢ Icc 1 N).filter (fun p => p.1*p.2 = n),
        cubicHarm k p.1*cubicHarm k p.2 := by
  obtain ⟨hpos,hN⟩ := mem_Icc.mp hn
  let T := (Icc 1 N ×ˢ Icc 1 N).filter (fun p => p.1*p.2 = n)
  have ht : n.divisors.card ≤ T.card := by
    apply card_le_card_of_injOn (fun d => (d,n/d))
    · intro d hd
      have hd' := (Nat.mem_divisors.mp hd).1
      have he := Nat.mul_div_cancel' hd'
      exact mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd' hpos,(Nat.le_of_dvd hpos hd').trans hN⟩,
          mem_Icc.mpr ⟨Nat.pos_of_ne_zero (right_ne_zero_of_mul (he.trans_ne (Nat.ne_of_gt hpos))),
            (Nat.div_le_self _ _).trans hN⟩⟩,he⟩
    exact fun _ _ _ _ h => congrArg Prod.fst h
  have he : cubicHarm (k+1) n = cubicTau n*cubicHarm k n := by
    rw [cubicHarm,cubicHarm,pow_succ',mul_div_assoc]
  rw [he]
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) (cubic_harm_nn k n)).trans
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun p hp => ?_
  rw [← (mem_filter.mp hp).2,cubicHarm,cubicHarm,cubicHarm,Nat.cast_mul,
    div_mul_div_comm,← mul_pow]
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (cubic_tau_nn _) (cubic_tau_mul _ _) k) (by positivity)

theorem cubic_harmonic_moment {N : ℕ} (hn : 0 < N) (k : ℕ) :
    ∑ n ∈ Icc 1 N, cubicHarm k n ≤ cubicLog N^(2^k) := by
  induction k with
  | zero =>
    simp only [cubicHarm,pow_zero,one_div,pow_one]
    exact MaynardReduction.harmonic_log _ hn
  | succ k ih =>
    let S := Icc 1 N
    let F := fun p : ℕ × ℕ => p.1*p.2
    have hh : S ⊆ (S ×ˢ S).image F := fun n h =>
      mem_image.mpr ⟨(1,n),mem_product.mpr
        ⟨mem_Icc.mpr ⟨le_rfl,hn⟩,h⟩,one_mul _⟩
    have ht : ∀ p ∈ S ×ˢ S, F p ∈ (S ×ˢ S).image F := fun _ h => mem_image_of_mem _ h
    rw [pow_succ (2:ℕ),pow_mul]
    apply le_trans _ (pow_le_pow_left₀ (sum_nonneg fun n _ => cubic_harm_nn k n) ih 2)
    apply (sum_le_sum fun _ h => cubic_harm_step h k).trans
    apply (sum_le_sum_of_subset_of_nonneg hh (fun _ _ _ =>
      sum_nonneg fun _ _ => mul_nonneg (cubic_harm_nn _ _) (cubic_harm_nn _ _))).trans_eq
    change (∑ n ∈ (S ×ˢ S).image F, ∑ p ∈ (S ×ˢ S).filter (fun p => F p = n),
      cubicHarm k p.1*cubicHarm k p.2) = (∑ n ∈ S, cubicHarm k n)^2
    rw [sum_fiberwise_of_maps_to ht (fun p => cubicHarm k p.1*cubicHarm k p.2),sum_product,sq]
    simp only [← mul_sum,← sum_mul]

theorem cubic_moment {N : ℕ} (hn : 0 < N) (k : ℕ) :
    ∑ n ∈ Icc 1 N, cubicTau n^k ≤ (N:ℝ)*cubicLog N^(2^k) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (cubic_harmonic_moment hn k) (Nat.cast_nonneg _))
  rw [mul_sum]
  refine sum_le_sum fun n h => ?_
  obtain ⟨hp,hl⟩ := mem_Icc.mp h
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) (cubic_harm_nn k n))
  rw [cubicHarm,← mul_div_assoc,mul_comm (n:ℝ),mul_div_cancel_right₀ _
    (Nat.cast_pos.mpr (show 0 < n from hp)).ne']

theorem cubic_pair_hits (A I : Finset ℕ) {D : ℤ} (hd : D ≠ 0) :
    (∑ q ∈ A, ∑ r ∈ I, if ((q*r:ℕ):ℤ) ∣ D then (1:ℝ) else 0) ≤
      cubicTau D.natAbs^2 := by
  rw [← sum_product',← sum_filter,sum_const,nsmul_eq_mul,mul_one,cubicTau,
    ← Nat.cast_pow,Nat.cast_le,sq,← card_product]
  apply card_le_card
  intro p hp
  have ht : p.1*p.2 ∣ D.natAbs := by
    simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr (mem_filter.mp hp).2
  exact mem_product.mpr ⟨Nat.mem_divisors.mpr
    ⟨(dvd_mul_right _ _).trans ht,Int.natAbs_ne_zero.mpr hd⟩,
    Nat.mem_divisors.mpr ⟨(dvd_mul_left _ _).trans ht,Int.natAbs_ne_zero.mpr hd⟩⟩

theorem cubic_pair_phi {A I : Finset ℕ} {N : ℕ}
    (hn : 0 < N) (ha : A ⊆ Icc 1 N) (hi : I ⊆ Icc 1 N) :
    (∑ q ∈ A, ∑ r ∈ I, ((q*r).totient:ℝ)⁻¹) ≤ cubicLog N^4 := by
  have ht (T : Finset ℕ) (h : T ⊆ Icc 1 N) :
      ∑ n ∈ T, cubicHarm 1 n ≤ cubicLog N^2 := by
    exact (sum_le_sum_of_subset_of_nonneg h
      (fun _ _ _ => cubic_harm_nn _ _)).trans (cubic_harmonic_moment hn 1)
  rw [show cubicLog N^4 = cubicLog N^2*cubicLog N^2 by ring]
  apply le_trans _ (mul_le_mul (ht _ ha) (ht _ hi)
    (sum_nonneg fun _ _ => cubic_harm_nn _ _) (sq_nonneg _))
  rw [sum_mul]
  refine sum_le_sum fun q hq => ?_
  rw [mul_sum]
  refine sum_le_sum fun r hr => ?_
  have hp : 0 < q*r := Nat.mul_pos (mem_Icc.mp (ha hq)).1 (mem_Icc.mp (hi hr)).1
  simp only [cubicHarm,pow_one,div_mul_div_comm,← Nat.cast_mul]
  rw [← one_div,div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.totient_pos.mpr hp))
    (Nat.cast_pos.mpr hp),one_mul]
  exact (MaynardReduction.phi_bound hp).trans
    (mul_le_mul_of_nonneg_right (cubic_tau_mul q r) (Nat.cast_nonneg _))

theorem cubic_atom_volume {a : ℤ} {A I : Finset ℕ} {N n : ℕ}
    (hn : 0 < N) (ha : A ⊆ Icc 1 N) (hi : I ⊆ Icc 1 N) (h : a.natAbs < n) :
    (∑ q ∈ A, ∑ r ∈ I, ‖cubicAtom a (q*r) n‖) ≤
      cubicTau ((n:ℤ)-a).natAbs^2+cubicLog N^4 := by
  have hne : (n:ℤ)-a ≠ 0 := by omega
  apply le_trans _ (add_le_add (cubic_pair_hits A I hne) (cubic_pair_phi hn ha hi))
  rw [← sum_add_distrib]
  refine sum_le_sum fun q _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun r _ => ?_
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · split <;> simp
  split
  · rw [norm_inv,Complex.norm_natCast]
  rw [norm_zero]
  positivity

theorem cubic_shift_moment {S : Finset ℕ} {N : ℕ} {a : ℤ}
    (hn : 0 < N) (h : ∀ n ∈ S, a.natAbs < n ∧ n ≤ N) (k : ℕ) :
    (∑ n ∈ S, cubicTau ((n:ℤ)-a).natAbs^k) ≤
      ((2*N:ℕ):ℝ)*cubicLog (2*N)^(2^k) := by
  let f := fun n : ℕ => ((n:ℤ)-a).natAbs
  have hi : Set.InjOn f ↑S := by
    intro m hm n hn hmn
    have h₁ := (h m hm).1
    have h₂ := (h n hn).1
    unfold f at hmn
    omega
  have hs : S.image f ⊆ Icc 1 (2*N) := by
    intro n hn
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
    obtain ⟨hm',hu⟩ := h _ hm
    unfold f
    rw [mem_Icc]
    omega
  apply le_trans _ (cubic_moment (by omega : 0 < 2*N) k)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs
    (fun n _ _ => pow_nonneg (cubic_tau_nn n) k))
  rw [sum_image hi]

theorem cubic_shift_pair {s t L : ℝ} (hs : 1 ≤ s) (ht : 0 ≤ t) (hL : 1 ≤ L) (k : ℕ) :
    s^k*(t^2+L^4) ≤ (2*s^(k+2)+t^(k+2))*L^4 := by
  have hs' : 0 ≤ s := by linarith
  have h₁ : s^k*t^2 ≤ s^(k+2)+t^(k+2) := by
    rcases le_total t s with h | h
    · rw [pow_add s]
      apply le_add_of_le_of_nonneg _ (by positivity)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht h 2) (by positivity)
    rw [pow_add t]
    apply le_add_of_nonneg_of_le (by positivity)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs' h k) (by positivity)
  have h₂ := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hs (Nat.le_add_right k 2)) (by positivity : 0 ≤ L^4)
  have h₃ := le_mul_of_one_le_right
    (by positivity : 0 ≤ s^(k+2)+t^(k+2)) (one_le_pow₀ hL (n:=4))
  linarith only [h₁,h₂,h₃]

theorem cubic_shift_total {S A I : Finset ℕ} {N : ℕ} {a : ℤ}
    (hn : 0 < N) (ha : A ⊆ Icc 1 (2*N)) (hi : I ⊆ Icc 1 (2*N))
    (h : ∀ n ∈ S, a.natAbs < n ∧ n ≤ N) (k : ℕ) :
    (∑ n ∈ S, cubicTau n^k*(∑ q ∈ A, ∑ r ∈ I, ‖cubicAtom a (q*r) n‖)) ≤
      6*(N:ℝ)*cubicLog (2*N)^(2^(k+2)+4) := by
  have hn' : 0 < 2*N := by omega
  have hs : S ⊆ Icc 1 (2*N) := by
    intro n hn
    have hh := h n hn
    rw [mem_Icc]
    omega
  have hu := (sum_le_sum_of_subset_of_nonneg hs
    (fun n _ _ => pow_nonneg (cubic_tau_nn n) (k+2))).trans (cubic_moment hn' (k+2))
  have hv := cubic_shift_moment hn h (k+2)
  let L := cubicLog (2*N)
  apply le_trans (b:=∑ n ∈ S,
    (2*cubicTau n^(k+2)+cubicTau ((n:ℤ)-a).natAbs^(k+2))*L^4)
  · refine sum_le_sum fun n h' => ?_
    exact (mul_le_mul_of_nonneg_left (cubic_atom_volume hn' ha hi (h _ h').1)
      (pow_nonneg (cubic_tau_nn n) k)).trans (cubic_shift_pair
        (cubic_tau_one (mem_Icc.mp (hs h')).1) (cubic_tau_nn _) (cubic_log_one hn') k)
  rw [← sum_mul,sum_add_distrib,← mul_sum]
  apply (mul_le_mul_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2)) hv)
    (by positivity : 0 ≤ L^4)).trans_eq
  unfold L
  rw [pow_add _ (2^(k+2)) 4,Nat.cast_mul,Nat.cast_ofNat]
  ring

abbrev CubicQuad := ℕ × CubicIndex

def cubicQuart (p : CubicQuad) := p.1*cubicProduct p.2

theorem cubic_quart_fiber (S : Finset CubicQuad) {n : ℕ} (hn : 0 < n) :
    (S.filter (fun p => cubicQuart p = n)).card ≤ n.divisors.card^3 := by
  have he : n.divisors.card^3 = (n.divisors ×ˢ (n.divisors ×ˢ n.divisors)).card := by
    rw [card_product,card_product]
    ring
  rw [he]
  apply card_le_card_of_injOn fun p => (p.1,p.2.1,p.2.2.1)
  · rintro ⟨b,i,j,k⟩ hp
    have h : b*(i*j*k) = n := (mem_filter.mp hp).2
    have hx : i*j ∣ n := by
      rw [← h]
      exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr
      ⟨by rw [← h]; exact dvd_mul_right _ _,hn.ne'⟩,mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨(dvd_mul_right _ _).trans hx,hn.ne'⟩,
        Nat.mem_divisors.mpr ⟨(dvd_mul_left _ _).trans hx,hn.ne'⟩⟩⟩
  rintro ⟨b,i,j,k⟩ hp ⟨c,l,m,r⟩ hq h
  obtain ⟨rfl,h'⟩ : b = c ∧ (i,j) = (l,m) := Prod.mk.inj h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h'
  have h₁ : b*(i*j*k) = n := (mem_filter.mp hp).2
  have h₂ : b*(i*j*r) = n := (mem_filter.mp hq).2
  rw [← Nat.mul_assoc b (i*j)] at h₁ h₂
  have h₀ := Nat.pos_of_ne_zero (left_ne_zero_of_mul (h₁.trans_ne hn.ne'))
  rw [Nat.eq_of_mul_eq_mul_left h₀ (h₁.trans h₂.symm)]

def cubicPacket (a : ℤ) (S : Finset CubicQuad) (w : CubicQuad → ℂ) (m : ℕ) :=
  ∑ p ∈ S, w p*cubicAtom a m (cubicQuart p)

theorem cubic_packet_abs (a : ℤ) (S : Finset CubicQuad) (A I : Finset ℕ)
    (w : CubicQuad → ℂ) :
    (∑ q ∈ A, ∑ r ∈ I, ‖cubicPacket a S w (q*r)‖) ≤
      ∑ p ∈ S, ‖w p‖*(∑ q ∈ A, ∑ r ∈ I, ‖cubicAtom a (q*r) (cubicQuart p)‖) := by
  unfold cubicPacket
  apply (sum_le_sum fun q _ => sum_le_sum fun r _ => norm_sum_le _ _).trans_eq
  simp only [norm_mul,mul_sum]
  simp_rw [sum_comm (s:=I) (t:=S)]
  rw [sum_comm]

theorem cubic_packet_charge {a : ℤ} {S : Finset CubicQuad} {A I : Finset ℕ}
    {w : CubicQuad → ℂ} {N k : ℕ} {D : ℝ}
    (hn : 0 < N) (ha : A ⊆ Icc 1 (2*N)) (hi : I ⊆ Icc 1 (2*N))
    (h : ∀ p ∈ S, a.natAbs < cubicQuart p ∧ cubicQuart p ≤ N)
    (hd : 0 ≤ D) (hw : ∀ p ∈ S, D*‖w p‖ ≤ 2*cubicTau (cubicQuart p)^k) :
    D*(∑ q ∈ A, ∑ r ∈ I, ‖cubicPacket a S w (q*r)‖) ≤
      12*(N:ℝ)*cubicLog (2*N)^(2^(k+3+2)+4) := by
  let T := S.image cubicQuart
  have hm : ∀ p ∈ S, cubicQuart p ∈ T := fun _ hp => mem_image_of_mem _ hp
  have ht : ∀ n ∈ T, a.natAbs < n ∧ n ≤ N := by
    intro n h'
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h'
    exact h _ hp
  have hv := cubic_shift_total hn ha hi ht (k+3)
  apply (mul_le_mul_of_nonneg_left (cubic_packet_abs a S A I w) hd).trans
  apply le_trans (b:=2*(∑ n ∈ T, cubicTau n^(k+3)*
    (∑ q ∈ A, ∑ r ∈ I, ‖cubicAtom a (q*r) n‖)))
  · rw [← sum_fiberwise_of_maps_to hm,mul_sum,mul_sum]
    refine sum_le_sum fun n h' => ?_
    have hn' : 0 < n := (Nat.zero_le _).trans_lt (ht _ h').1
    let V := ∑ q ∈ A, ∑ r ∈ I, ‖cubicAtom a (q*r) n‖
    have hV : 0 ≤ V := sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _
    have hτ := cubic_tau_nn n
    have hc : ((S.filter (fun p => cubicQuart p = n)).card:ℝ) ≤ cubicTau n^3 := by
      unfold cubicTau
      rw [← Nat.cast_pow,Nat.cast_le]
      exact cubic_quart_fiber S hn'
    apply le_trans (b:=cubicTau n^3*(2*cubicTau n^k*V))
    · apply le_trans _ (mul_le_mul_of_nonneg_right hc (by positivity))
      rw [mul_sum,← nsmul_eq_mul,← sum_const]
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hp',he⟩ := mem_filter.mp hp
      rw [← mul_assoc,he]
      exact mul_le_mul_of_nonneg_right ((hw p hp').trans_eq (by rw [he])) hV
    rw [pow_add]
    unfold V
    exact le_of_eq (by ring)
  exact (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

def cubicDivSet (g D : ℕ) := g.divisors.filter (fun d => d ≤ D)

def cubicSift (g D n : ℕ) : ℂ :=
  ∑ d ∈ cubicDivSet g D, if d ∣ n then (moebius d:ℂ) else 0

def cubicRough (g n : ℕ) : ℂ := if n.Coprime g then 1 else 0

structure CubicPrimes (g D k : ℕ) (z : ℝ) : Prop where
  sq : Squarefree g
  pos : 1 ≤ z
  small : ∀ p ∈ g.primeFactors, (p:ℝ) ≤ z
  cutoff : z^k ≤ D

theorem cubic_moebius_norm (d : ℕ) : ‖(moebius d:ℂ)‖ ≤ 1 := by
  rw [Complex.norm_intCast,← Int.cast_abs]
  exact_mod_cast (abs_moebius_le_one (n:=d))

theorem cubic_sift_norm (g D : ℕ) {n : ℕ} (hn : 0 < n) :
    ‖cubicSift g D n‖ ≤ cubicTau n := by
  rw [cubicSift,← sum_filter]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum fun d _ => cubic_moebius_norm d).trans
  rw [sum_const,nsmul_eq_mul,mul_one,cubicTau,Nat.cast_le]
  apply card_le_card
  exact fun _ h => Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2,hn.ne'⟩

theorem cubic_sift_exact {g D k n : ℕ} {z : ℝ} (hc : CubicPrimes g D k z)
    (hn : 0 < n) (ht : cubicTau n < (2:ℝ)^k) : cubicSift g D n = cubicRough g n := by
  have : NeZero g := ⟨hc.sq.ne_zero⟩
  let v := n.gcd g
  have hs : Squarefree v := hc.sq.squarefree_of_dvd (Nat.gcd_dvd_right n g)
  have hh : v.primeFactors.card ≤ k := by
    by_contra! he
    have hp := (Nat.pow_le_pow_right (by decide : 0 < 2) he.le).trans
      (divisor_lower (Nat.pos_of_ne_zero hs.ne_zero))
    have hv : (2:ℝ)^k ≤ cubicTau v := by unfold cubicTau; exact_mod_cast hp
    exact ht.not_ge (hv.trans (cubic_tau_mono (Nat.gcd_dvd_left _ _) hn))
  have hvol : v ≤ D := by
    apply (Nat.cast_le (α:=ℝ)).mp
    apply le_trans _ hc.cutoff
    apply le_trans _ (pow_le_pow_right₀ hc.pos hh)
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hs,Nat.cast_prod]
    rw [← prod_const]
    exact prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun p hp => hc.small _
      (Nat.primeFactors_mono (Nat.gcd_dvd_right n g) hc.sq.ne_zero hp)
  rw [cubicSift,cubicRough,unit_expansion]
  apply sum_subset (filter_subset _ _)
  intro d hd hne
  have hh' : ¬d ∣ n := by
    intro h
    have hd' := Nat.dvd_gcd h (Nat.mem_divisors.mp hd).1
    exact hne (mem_filter.mpr ⟨hd,(Nat.le_of_dvd (Nat.pos_of_ne_zero hs.ne_zero) hd').trans hvol⟩)
  exact ite_eq_right hh'

def cubicTri (w : ℕ → ℂ) (p : CubicQuad) := w p.2.1*w p.2.2.1*w p.2.2.2

theorem cubic_tri_divisors (p : CubicQuad) :
    p.1 ∣ cubicQuart p ∧ p.2.1 ∣ cubicQuart p ∧
      p.2.2.1 ∣ cubicQuart p ∧ p.2.2.2 ∣ cubicQuart p :=
  ⟨dvd_mul_right _ _,
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _,
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _,
    dvd_mul_of_dvd_right (dvd_mul_left _ _) _⟩

theorem cubic_sift_cost {g D k : ℕ} {z : ℝ} (hc : CubicPrimes g D k z)
    {p : CubicQuad} (hp : 0 < cubicQuart p) :
    (2:ℝ)^k*‖cubicTri (cubicRough g) p-cubicTri (cubicSift g D) p‖ ≤
      2*cubicTau (cubicQuart p)^4 := by
  obtain ⟨_,hi,hj,hk⟩ := cubic_tri_divisors p
  let T := cubicTau (cubicQuart p)
  have hT : 1 ≤ T := cubic_tau_one hp
  rcases lt_or_ge T ((2:ℝ)^k) with h | h
  · have he {n : ℕ} (hn : n ∣ cubicQuart p) : cubicSift g D n = cubicRough g n :=
      cubic_sift_exact hc (Nat.pos_of_dvd_of_pos hn hp) ((cubic_tau_mono hn hp).trans_lt h)
    rw [cubicTri,cubicTri,he hi,he hj,he hk,sub_self,norm_zero,mul_zero]
    positivity
  have hb {n : ℕ} (hn : n ∣ cubicQuart p) : ‖cubicSift g D n‖ ≤ T :=
    (cubic_sift_norm _ _ (Nat.pos_of_dvd_of_pos hn hp)).trans (cubic_tau_mono hn hp)
  have hr (j : ℕ) : ‖cubicRough g j‖ ≤ T := by
    apply le_trans _ hT
    unfold cubicRough
    split <;> simp
  have ht (w : ℕ → ℂ) (h : ‖w p.2.1‖ ≤ T) (h' : ‖w p.2.2.1‖ ≤ T)
      (h'' : ‖w p.2.2.2‖ ≤ T) : ‖cubicTri w p‖ ≤ T^3 := by
    rw [cubicTri,norm_mul,norm_mul]
    exact (mul_le_mul (mul_le_mul h h' (norm_nonneg _) (by positivity)) h''
      (norm_nonneg _) (by positivity)).trans_eq (by ring)
  apply (mul_le_mul h ((norm_sub_le _ _).trans
    (add_le_add (ht (cubicRough g) (hr _) (hr _) (hr _))
      (ht (cubicSift g D) (hb hi) (hb hj) (hb hk))))
    (norm_nonneg _) (by positivity)).trans_eq
  change T*(T^3+T^3) = 2*T^4
  ring

def cubicAuxWeight (α w : ℕ → ℂ) (p : CubicQuad) := α p.1*cubicTri w p

def cubicRoughLoss (N k b : ℕ) : ℝ :=
  12*(N:ℝ)*cubicLog (2*N)^(2^(b+4+3+2)+4)/(2:ℝ)^k

theorem cubic_sieve_transfer {g D k : ℕ} {z : ℝ} (hc : CubicPrimes g D k z)
    {a : ℤ} {S : Finset CubicQuad} {A I : Finset ℕ}
    {α : ℕ → ℂ} {N b : ℕ}
    (hn : 0 < N) (ha : A ⊆ Icc 1 (2*N)) (hi : I ⊆ Icc 1 (2*N))
    (h : ∀ p ∈ S, a.natAbs < cubicQuart p ∧ cubicQuart p ≤ N)
    (hw : ∀ p ∈ S, ‖α p.1‖ ≤ cubicTau p.1^b) :
    (∑ q ∈ A, ∑ r ∈ I, ‖cubicPacket a S (cubicAuxWeight α (cubicRough g)) (q*r)‖) ≤
      (∑ q ∈ A, ∑ r ∈ I, ‖cubicPacket a S (cubicAuxWeight α (cubicSift g D)) (q*r)‖) +
        cubicRoughLoss N k b := by
  let F := cubicAuxWeight α (cubicRough g)
  let W := cubicAuxWeight α (cubicSift g D)
  have hs (p : CubicQuad) (hp : p ∈ S) :
      (2:ℝ)^k*‖F p-W p‖ ≤ 2*cubicTau (cubicQuart p)^(b+4) := by
    have hn' : 0 < cubicQuart p := (Nat.zero_le _).trans_lt (h p hp).1
    have ht := (hw _ hp).trans (pow_le_pow_left₀ (cubic_tau_nn _)
      (cubic_tau_mono (cubic_tri_divisors p).1 hn') _)
    unfold F W cubicAuxWeight
    rw [← mul_sub,norm_mul,mul_left_comm (2^k:ℝ)]
    apply (mul_le_mul ht (cubic_sift_cost hc hn') (by positivity)
      (pow_nonneg (cubic_tau_nn _) b)).trans_eq
    rw [pow_add]
    ring
  have ht := cubic_packet_charge hn ha hi h (by positivity : (0:ℝ) ≤ 2^k) hs
  rw [mul_comm,← le_div_iff₀ (by positivity : (0:ℝ) < 2^k)] at ht
  apply le_trans _ (add_le_add le_rfl ht)
  rw [← sum_add_distrib]
  refine sum_le_sum fun q _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun r _ => ?_
  rw [add_comm]
  apply (norm_le_norm_sub_add _ (cubicPacket a S W (q*r))).trans
  apply add_le_add _ le_rfl
  unfold cubicPacket
  rw [← sum_sub_distrib]
  simp only [F,W,sub_mul]
  exact le_rfl

def cubicQuadBox (B : Finset ℕ) (L₁ N₁ L₂ N₂ L₃ N₃ : ℕ) : Finset CubicQuad :=
  B ×ˢ (Icc L₁ N₁ ×ˢ (Icc L₂ N₂ ×ˢ Icc L₃ N₃))

def cubicSiftCuts (g D : ℕ) : Finset CubicIndex :=
  cubicDivSet g D ×ˢ (cubicDivSet g D ×ˢ cubicDivSet g D)

def cubicMu (t : CubicIndex) : ℂ := (moebius t.1:ℂ)*moebius t.2.1*moebius t.2.2

def cubicMask (t : CubicIndex) (p : CubicQuad) : Prop :=
  t.1 ∣ p.2.1 ∧ t.2.1 ∣ p.2.2.1 ∧ t.2.2 ∣ p.2.2.2

theorem cubic_cut_bounds {g D : ℕ} {t : CubicIndex} (ht : t ∈ cubicSiftCuts g D) :
    t.1 ∈ Icc 1 D ∧ t.2.1 ∈ Icc 1 D ∧ t.2.2 ∈ Icc 1 D := by
  have hu : cubicDivSet g D ⊆ Icc 1 D := by
    intro d h
    obtain ⟨hd,hd'⟩ := mem_filter.mp h
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,hd'⟩
  obtain ⟨h₁,h₂⟩ := mem_product.mp ht
  exact ⟨hu h₁,hu (mem_product.mp h₂).1,hu (mem_product.mp h₂).2⟩

theorem cubic_cut_size (g D : ℕ) : (cubicSiftCuts g D).card ≤ D^3 := by
  apply le_trans (b:=(Icc 1 D ×ˢ (Icc 1 D ×ˢ Icc 1 D)).card)
  · apply card_le_card
    intro t ht
    obtain ⟨h₁,h₂,h₃⟩ := cubic_cut_bounds ht
    exact mem_product.mpr ⟨h₁,mem_product.mpr ⟨h₂,h₃⟩⟩
  simp only [card_product,Nat.card_Icc,add_tsub_cancel_right]
  exact le_of_eq (by ring)

theorem cubic_cut_norm (t : CubicIndex) : ‖cubicMu t‖ ≤ 1 := by
  rw [cubicMu,norm_mul,norm_mul]
  apply (mul_le_mul (mul_le_mul (cubic_moebius_norm _) (cubic_moebius_norm _)
    (norm_nonneg _) zero_le_one) (cubic_moebius_norm _) (norm_nonneg _) (by norm_num)).trans
  norm_num

theorem cubic_tri_open (g D : ℕ) (p : CubicQuad) :
    cubicTri (cubicSift g D) p =
      ∑ t ∈ cubicSiftCuts g D, if cubicMask t p then cubicMu t else 0 := by
  have hs (f h u : ℕ → ℂ) (T : Finset ℕ) :
      (∑ i ∈ T, f i)*(∑ j ∈ T, h j)*(∑ k ∈ T, u k) =
        ∑ i ∈ T, ∑ j ∈ T, ∑ k ∈ T, f i*h j*u k := by
    simp only [← mul_sum,← sum_mul]
  rw [cubicTri,cubicSift,cubicSift,cubicSift,hs]
  simp only [cubicSiftCuts,sum_product]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  by_cases hi : i ∣ p.2.1 <;> by_cases hj : j ∣ p.2.2.1 <;> by_cases hk : k ∣ p.2.2.2 <;>
    simp [cubicMask,cubicMu,hi,hj,hk]

def cubicSiftScale (t : CubicIndex) (p : CubicQuad) : CubicQuad :=
  (p.1,t.1*p.2.1,t.2.1*p.2.2.1,t.2.2*p.2.2.2)

theorem cubic_scale_mem {L N d i : ℕ} (hd : 0 < d) :
    i ∈ Icc (L ⌈/⌉ d) (N/d) ↔ d*i ∈ Icc L N := by
  rw [mem_Icc,mem_Icc,ceilDiv_le_iff_le_mul hd,Nat.le_div_iff_mul_le hd,Nat.mul_comm i d]

theorem cubic_packet_scale {a : ℤ} {B : Finset ℕ} {α : ℕ → ℂ}
    {d n L₁ N₁ L₂ N₂ L₃ N₃ : ℕ} (hn : Squarefree n ∧ (a.natAbs*d).Coprime n)
    {t : CubicIndex} (hu : 0 < t.1) (hv : 0 < t.2.1) (hw : 0 < t.2.2) :
    cubicDivisor a d (cubicProduct t) B α (L₁ ⌈/⌉ t.1) (N₁/t.1)
      (L₂ ⌈/⌉ t.2.1) (N₂/t.2.1) (L₃ ⌈/⌉ t.2.2) (N₃/t.2.2) n =
    ∑ p ∈ (cubicQuadBox B L₁ N₁ L₂ N₂ L₃ N₃).filter (cubicMask t),
      α p.1*cubicAtom a (d*n) (cubicQuart p) := by
  let S := cubicQuadBox B (L₁ ⌈/⌉ t.1) (N₁/t.1) (L₂ ⌈/⌉ t.2.1) (N₂/t.2.1)
    (L₃ ⌈/⌉ t.2.2) (N₃/t.2.2)
  have he : cubicDivisor a d (cubicProduct t) B α (L₁ ⌈/⌉ t.1) (N₁/t.1)
      (L₂ ⌈/⌉ t.2.1) (N₂/t.2.1) (L₃ ⌈/⌉ t.2.2) (N₃/t.2.2) n =
      ∑ p ∈ S, α p.1*cubicAtom a (d*n) (cubicProduct t*p.1*cubicProduct p.2) := by
    simp only [cubicDivisor,ite_eq_left hn,S,cubicQuadBox,sum_product,cubicProduct,mul_sum]
  rw [he]
  refine sum_bij (fun p _ => cubicSiftScale t p) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [S,cubicQuadBox,mem_product,cubic_scale_mem hu,cubic_scale_mem hv,
      cubic_scale_mem hw] at hp
    exact mem_filter.mpr ⟨by simpa only [cubicSiftScale,cubicQuadBox,mem_product] using hp,
      dvd_mul_right _ _,dvd_mul_right _ _,dvd_mul_right _ _⟩
  · rintro ⟨b,i,j,k⟩ _ ⟨b',i',j',k'⟩ _ h
    simp only [cubicSiftScale,Prod.mk.injEq,mul_right_inj' hu.ne',mul_right_inj' hv.ne',
      mul_right_inj' hw.ne'] at h
    exact Prod.ext h.1 (Prod.ext h.2.1 (Prod.ext h.2.2.1 h.2.2.2))
  · rintro ⟨b,i,j,k⟩ h
    obtain ⟨hp,hi,hj,hk⟩ := mem_filter.mp h
    have ei : t.1*(i/t.1) = i := Nat.mul_div_cancel' hi
    have ej : t.2.1*(j/t.2.1) = j := Nat.mul_div_cancel' hj
    have ek : t.2.2*(k/t.2.2) = k := Nat.mul_div_cancel' hk
    refine ⟨(b,i/t.1,j/t.2.1,k/t.2.2),?_,by simp only [cubicSiftScale,ei,ej,ek]⟩
    simpa only [S,cubicQuadBox,mem_product,cubic_scale_mem hu,cubic_scale_mem hv,
      cubic_scale_mem hw,ei,ej,ek] using hp
  · intro p _
    have hx : cubicProduct t*p.1*cubicProduct p.2 = cubicQuart (cubicSiftScale t p) := by
      unfold cubicQuart cubicSiftScale cubicProduct
      dsimp
      ring
    simp only [hx,cubicSiftScale]

def cubicSubDivisor (a : ℤ) (d : ℕ) (B : Finset ℕ) (α : ℕ → ℂ)
    (L₁ N₁ L₂ N₂ L₃ N₃ : ℕ) (t : CubicIndex) (n : ℕ) :=
  cubicDivisor a d (cubicProduct t) B α (L₁ ⌈/⌉ t.1) (N₁/t.1)
    (L₂ ⌈/⌉ t.2.1) (N₂/t.2.1) (L₃ ⌈/⌉ t.2.2) (N₃/t.2.2) n

theorem cubic_sift_open {a : ℤ} {B : Finset ℕ} {α : ℕ → ℂ}
    {d n L₁ N₁ L₂ N₂ L₃ N₃ : ℕ} (hn : Squarefree n ∧ (a.natAbs*d).Coprime n)
    (g D : ℕ) :
    cubicPacket a (cubicQuadBox B L₁ N₁ L₂ N₂ L₃ N₃)
      (cubicAuxWeight α (cubicSift g D)) (d*n) =
      ∑ t ∈ cubicSiftCuts g D, cubicMu t*cubicSubDivisor a d B α L₁ N₁ L₂ N₂ L₃ N₃ t n := by
  simp only [cubicPacket,cubicAuxWeight,cubic_tri_open,mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨hu,hv,hw⟩ := cubic_cut_bounds ht
  rw [cubicSubDivisor,cubic_packet_scale hn (mem_Icc.mp hu).1 (mem_Icc.mp hv).1
    (mem_Icc.mp hw).1,sum_filter,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  by_cases h : cubicMask t p
  · simp only [ite_eq_left h]
    ring
  simp [h]

def cubicFiltered (a : ℤ) (d : ℕ) (S : Finset CubicQuad) (w : CubicQuad → ℂ) (n : ℕ) :=
  if Squarefree n ∧ (a.natAbs*d).Coprime n then cubicPacket a S w (d*n) else 0

theorem cubic_sift_sum (a : ℤ) (B A I : Finset ℕ) (α : ℕ → ℂ)
    (d L₁ N₁ L₂ N₂ L₃ N₃ g D : ℕ) {W : ℝ} (hW : 0 ≤ W)
    (h : ∀ t ∈ cubicSiftCuts g D, (∑ q ∈ A, ∑ r ∈ I,
        ‖cubicSubDivisor a d B α L₁ N₁ L₂ N₂ L₃ N₃ t (q*r)‖) ≤ W) :
    (∑ q ∈ A, ∑ r ∈ I,
      ‖cubicFiltered a d (cubicQuadBox B L₁ N₁ L₂ N₂ L₃ N₃)
        (cubicAuxWeight α (cubicSift g D)) (q*r)‖) ≤ (D:ℝ)^3*W := by
  have hcard : ((cubicSiftCuts g D).card:ℝ) ≤ (D:ℝ)^3 := by exact_mod_cast cubic_cut_size g D
  apply le_trans _ (mul_le_mul_of_nonneg_right hcard hW)
  rw [← nsmul_eq_mul,← sum_const]
  apply le_trans _ (sum_le_sum h)
  rw [sum_comm (s:=cubicSiftCuts g D)]
  refine sum_le_sum fun q _ => ?_
  rw [sum_comm (s:=cubicSiftCuts g D)]
  refine sum_le_sum fun r _ => ?_
  rw [cubicFiltered]
  split
  next hn =>
    rw [cubic_sift_open hn]
    apply (norm_sum_le _ _).trans
    refine sum_le_sum fun t _ => ?_
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (cubic_cut_norm t)
  rw [norm_zero]
  exact sum_nonneg fun _ _ => norm_nonneg _

theorem cubic_short_axis {G : ℝ} (hg : 128 ≤ G) {N d : ℕ}
    (hn : G^93 ≤ (N:ℝ)) (hd : 0 < d) (hd' : (d:ℝ) ≤ G) :
    G^90 ≤ ((N/d:ℕ):ℝ) ∧ (d:ℝ)*(N/d:ℕ) ≤ N ∧
      (N:ℝ) ≤ 2*d*(N/d:ℕ) ∧ (N:ℝ) ≤ G^2*(N/d:ℕ) := by
  have h₁ : 1 ≤ G := by linarith
  have h₂ : 2*G ≤ G^2 := by rw [sq]; gcongr; linarith
  have h₃ := h₂.trans (pow_le_pow_right₀ h₁ (by decide : 2 ≤ 93))
  have he : d*(N/d)+N % d = N := Nat.div_add_mod N d
  have h' : ((d:ℝ)*(N/d:ℕ)+(N % d:ℕ)) = N := by exact_mod_cast he
  have hu : (N:ℝ) ≤ 2*d*(N/d:ℕ) := by
    have hm : ((N % d:ℕ):ℝ) < d := Nat.cast_lt.mpr (Nat.mod_lt _ hd)
    linarith only [hn,h',hd',h₃,hm]
  have hv := hu.trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hd' (by norm_num : (0:ℝ) ≤ 2)).trans h₂)
    (Nat.cast_nonneg _))
  have hx : G^2*G^90 ≤ G^2*(N/d:ℕ) := by
    rw [← pow_add]
    exact (pow_le_pow_right₀ h₁ (by decide : 2+90 ≤ 93)).trans (hn.trans hv)
  exact ⟨le_of_mul_le_mul_left hx (by positivity),
    by linarith only [h',Nat.cast_nonneg (α:=ℝ) (N % d)],hu,hv⟩

theorem cubic_short_lo {L₁ L₂ L₃ : ℕ} {t : CubicIndex} {G : ℝ} {a : ℤ}
    (hu : 0 < t.1) (hv : 0 < t.2.1) (hw : 0 < t.2.2)
    (ht : (cubicProduct t:ℝ) ≤ G^3)
    (ha : (a.natAbs:ℝ)*G^3 < (L₁:ℝ)*L₂*L₃) :
    a.natAbs < (L₁ ⌈/⌉ t.1)*(L₂ ⌈/⌉ t.2.1)*(L₃ ⌈/⌉ t.2.2) := by
  have he : L₁*L₂*L₃ ≤
      ((L₁ ⌈/⌉ t.1)*(L₂ ⌈/⌉ t.2.1)*(L₃ ⌈/⌉ t.2.2))*cubicProduct t := by
    apply (Nat.mul_le_mul (Nat.mul_le_mul ((ceilDiv_le_iff_le_mul (b:=L₁) hu).mp le_rfl)
      ((ceilDiv_le_iff_le_mul (b:=L₂) hv).mp le_rfl)) ((ceilDiv_le_iff_le_mul (b:=L₃) hw).mp le_rfl)).trans_eq
    unfold cubicProduct
    ring
  by_contra! h
  have h' : (L₁:ℝ)*L₂*L₃ ≤ a.natAbs*(cubicProduct t:ℝ) := by
    exact_mod_cast he.trans (Nat.mul_le_mul_right _ h)
  exact ha.not_ge (h'.trans (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)))

theorem cubic_short_volume {G : ℝ} {M f x y z i j k u v w : ℕ}
    (hg : 128 ≤ G) (hf : f = u*v*w)
    (hx : (u:ℝ)*i ≤ x) (hy : (v:ℝ)*j ≤ y) (hz : (w:ℝ)*k ≤ z)
    (hx' : (x:ℝ) ≤ 2*u*i) (hy' : (y:ℝ) ≤ 2*v*j) (hz' : (z:ℝ) ≤ 2*w*k)
    (hx'' : (x:ℝ) ≤ G^2*i) (hy'' : (y:ℝ) ≤ G^2*j) (hz'' : (z:ℝ) ≤ G^2*k)
    (hvol : G^306 ≤ (x:ℝ)*y*z) :
    G^300 ≤ (i:ℝ)*j*k ∧ ((f*M:ℕ):ℝ)*i*j*k ≤ (M:ℝ)*x*y*z ∧
      (M:ℝ)*x*y*z ≤ ((f*M:ℕ):ℝ)*i*j*k*G := by
  have hG : 0 < G := by linarith
  have he : G^6*G^300 ≤ G^6*((i:ℝ)*j*k) := by
    rw [← pow_add]
    apply hvol.trans
    calc
      _ ≤ (G^2*i)*(G^2*j)*(G^2*k) := by gcongr
      _ = _ := by ring
  refine ⟨le_of_mul_le_mul_left he (by positivity),?_,?_⟩
  · rw [hf]
    push_cast
    calc
      _ = (M:ℝ)*((u:ℝ)*i)*((v:ℝ)*j)*((w:ℝ)*k) := by ring
      _ ≤ _ := by gcongr
  rw [hf]
  push_cast
  calc
    _ ≤ (M:ℝ)*(2*u*i)*(2*v*j)*(2*w*k) := by gcongr
    _ = (u:ℝ)*v*w*M*i*j*k*8 := by ring
    _ ≤ _ := by gcongr; linarith

set_option maxHeartbeats 650000 in
theorem cubic_short_prices {G U X Q R M F H K : ℝ}
    (hg : 128 ≤ G) (hU : 0 ≤ U) (hX : 0 ≤ X) (hM : 0 ≤ M) (hF : 0 ≤ F)
    (hH : 0 ≤ H) (hK : 0 ≤ K) (hP : 0 ≤ Q*R)
    (hx : U ≤ X) (hx' : X ≤ U*G) (hf : M ≤ F) (hf' : F ≤ M*G^3)
    (hk : K ≤ H) (hk' : H ≤ G^2*K)
    (h₁ : Q^7*R^9 ≤ X^4*G^10) (h₂ : Q^9*R ≤ X^((32:ℝ)/7)*G^10)
    (h₃ : M*(Q*R)^((15:ℝ)/8)*G^1804 ≤ X)
    (h₄ : H ≤ X^((3:ℝ)/7)*G^100) (h₅ : X ≤ H^3*M*G^10) :
    Q^7*R^9 ≤ U^4*G^100 ∧ Q^9*R ≤ U^((32:ℝ)/7)*G^100 ∧
      F*(Q*R)^((15:ℝ)/8)*(G^100)^18 ≤ U ∧ K ≤ U^((3:ℝ)/7)*(G^100)^2 ∧
      U ≤ K^3*F*G^100 := by
  have h₀ : 0 < G := by linarith
  have h₀' : 1 ≤ G := by linarith
  have hr {c : ℝ} {a j b : ℕ} (hc : 0 ≤ c) (hc' : c ≤ a) (he : a+j ≤ b) :
      X^c*G^j ≤ U^c*G^b := by
    have hv : G^c ≤ G^a :=
      (Real.rpow_le_rpow_of_exponent_le h₀' hc').trans_eq (Real.rpow_natCast G a)
    calc
      _ ≤ (U*G)^c*G^j := by gcongr
      _ = U^c*(G^c*G^j) := by rw [Real.mul_rpow hU h₀.le,mul_assoc]
      _ ≤ U^c*(G^a*G^j) := by gcongr
      _ ≤ U^c*G^b := by rw [← pow_add]; gcongr
  refine ⟨h₁.trans ?_,h₂.trans (hr (a:=5) (by norm_num) (by norm_num) (by decide)),?_,?_,?_⟩
  · calc
      _ ≤ (U*G)^4*G^10 := by gcongr
      _ = U^4*G^14 := by ring
      _ ≤ U^4*G^100 := by gcongr; norm_num
  · apply le_of_mul_le_mul_right _ h₀
    calc
      _ ≤ M*G^3*(Q*R)^((15:ℝ)/8)*(G^100)^18*G := by gcongr
      _ = M*(Q*R)^((15:ℝ)/8)*G^1804 := by ring
      _ ≤ X := h₃
      _ ≤ _ := hx'
  · rw [← pow_mul]
    exact hk.trans (h₄.trans (hr (a:=1) (by norm_num) (by norm_num) (by decide)))
  apply hx.trans (h₅.trans ?_)
  calc
    _ ≤ (G^2*K)^3*F*G^10 := by gcongr
    _ = K^3*F*G^16 := by ring
    _ ≤ K^3*F*G^100 := by gcongr; norm_num

def CubicSiftBound : Prop :=
  ∀ J : ℕ, 4 ≤ J → ∃ G₀ : ℝ, 128 ≤ G₀ ∧ ∀ {G : ℝ}, G₀ ≤ G →
    ∀ {Q₀ Q R₀ R M d L₁ N₁ L₂ N₂ L₃ N₃ g D : ℕ} {a : ℤ}
      {A I B : Finset ℕ} {α : ℕ → ℂ},
      0 < Q₀ → Q₀ ≤ Q → Q ≤ 2*Q₀ → 0 < R₀ → R₀ ≤ R → R ≤ 2*R₀ → 0 < M →
      A ⊆ Icc Q₀ Q → I ⊆ Icc R₀ R → B ⊆ Icc 1 M → (∀ b ∈ B, ‖α b‖ ≤ G) →
      a.natAbs.Coprime d → 0 < d → (D:ℝ) ≤ G → (a.natAbs:ℝ)*G^3 < (L₁:ℝ)*L₂*L₃ →
      (d:ℝ) ≤ G → ((d*(Q*R):ℕ):ℝ) ≤ G^J → (M:ℝ)*G^3 ≤ G^J → (a.natAbs:ℝ) ≤ G^J →
      G^93 ≤ (N₁:ℝ) → G^93 ≤ (N₂:ℝ) → G^93 ≤ (N₃:ℝ) →
      N₁ ≤ Q*R → N₂ ≤ Q*R → N₃ ≤ Q*R → G^306 ≤ (N₁:ℝ)*N₂*N₃ →
      let X := (M:ℝ)*N₁*N₂*N₃
      (Q:ℝ)^7*(R:ℝ)^9 ≤ X^4*G^10 → (Q:ℝ)^9*R ≤ X^((32:ℝ)/7)*G^10 →
      (M:ℝ)*((Q:ℝ)*R)^((15:ℝ)/8)*G^1804 ≤ X →
      (N₃:ℝ) ≤ X^((3:ℝ)/7)*G^100 → X ≤ (N₃:ℝ)^3*M*G^10 →
      (∑ q ∈ A, ∑ r ∈ I, ‖cubicFiltered a d (cubicQuadBox B L₁ N₁ L₂ N₂ L₃ N₃)
        (cubicAuxWeight α (cubicSift g D)) (q*r)‖) ≤ X/G^46

theorem cubic_sub_scale {G : ℝ} (hG : 0 < G) (a : ℤ) (d : ℕ)
    (B : Finset ℕ) (α : ℕ → ℂ) (L₁ N₁ L₂ N₂ L₃ N₃ : ℕ) (t : CubicIndex) (n : ℕ) :
    ‖cubicSubDivisor a d B α L₁ N₁ L₂ N₂ L₃ N₃ t n‖ =
      G*‖cubicSubDivisor a d B (fun b => α b/(G:ℂ)) L₁ N₁ L₂ N₂ L₃ N₃ t n‖ := by
  conv_rhs => lhs; rw [← Real.norm_of_nonneg hG.le,← Complex.norm_real]
  rw [← norm_mul,cubicSubDivisor,cubicSubDivisor,cubicDivisor,cubicDivisor]
  split
  · rw [mul_sum]
    congr 1
    refine sum_congr rfl fun b _ => ?_
    rw [← mul_assoc,mul_div_cancel₀ _ (by exact_mod_cast hG.ne' : (G:ℂ) ≠ 0)]
  rw [mul_zero]

set_option maxHeartbeats 2200000 in
theorem cubic_sift_of_dyadic (hb : CubicDyadicBound) : CubicSiftBound := by
  intro J hj
  obtain ⟨G₀,h₀,h⟩ := hb J hj
  refine ⟨G₀,h₀,?_⟩
  intro G hg Q₀ Q R₀ R M d L₁ N₁ L₂ N₂ L₃ N₃ g D a A I B α hQ hq hq' hR hr hr' hM
    hA hI hB hα ha hd hD ht hd' hu hm ha' hx hy hz hx' hy' hz' hv X h₁ h₂ h₃ h₄ h₅
  have hG := h₀.trans hg
  have hG' : 1 ≤ G := by linarith
  have hG₀ : 0 < G := by linarith
  have hX : 0 ≤ X := by unfold X; positivity
  apply le_trans _ (cubic_discount hG' hX
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hD 3) (by decide : 3+46 ≤ 49))
  rw [mul_div_assoc]
  refine cubic_sift_sum _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by positivity) fun t ht' => ?_
  obtain ⟨hp₁,hp₂,hp₃⟩ := cubic_cut_bounds ht'
  obtain ⟨hu₁,hu₂⟩ := mem_Icc.mp hp₁
  obtain ⟨hv₁,hv₂⟩ := mem_Icc.mp hp₂
  obtain ⟨hw₁,hw₂⟩ := mem_Icc.mp hp₃
  have h₆ := (Nat.cast_le.mpr hu₂).trans hD
  have h₇ := (Nat.cast_le.mpr hv₂).trans hD
  have h₈ := (Nat.cast_le.mpr hw₂).trans hD
  have hf : 0 < cubicProduct t := Nat.mul_pos (Nat.mul_pos hu₁ hv₁) hw₁
  have hf' : (cubicProduct t:ℝ) ≤ G^3 := by
    rw [cubicProduct,Nat.cast_mul,Nat.cast_mul]
    exact (mul_le_mul (mul_le_mul h₆ h₇ (Nat.cast_nonneg _) hG₀.le)
      h₈ (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)
  have hfM : ((cubicProduct t*M:ℕ):ℝ) ≤ (M:ℝ)*G^3 := by
    rw [Nat.cast_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left hf' (Nat.cast_nonneg _)
  have hlo := cubic_short_lo hu₁ hv₁ hw₁ hf' ht
  obtain ⟨hxi,hi,hi',hi''⟩ := cubic_short_axis hG hx hu₁ h₆
  obtain ⟨hyj,hj',hj'',hj₀⟩ := cubic_short_axis hG hy hv₁ h₇
  obtain ⟨hzk,hk,hk',hk''⟩ := cubic_short_axis hG hz hw₁ h₈
  obtain ⟨hvol,hV,hV'⟩ := cubic_short_volume (M:=M) (f:=cubicProduct t) hG rfl
    hi hj' hk hi' hj'' hk' hi'' hj₀ hk'' hv
  obtain ⟨ha₁,ha₂,ha₃,ha₄,ha₅⟩ := cubic_short_prices hG (by positivity) hX
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (by positivity) hV hV' (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ hf)) hfM
    (Nat.cast_le.mpr (Nat.div_le_self _ _)) hk'' h₁ h₂ h₃ h₄ h₅
  let β := fun b => α b/(G:ℂ)
  have hβ (b : ℕ) (h' : b ∈ B) : ‖β b‖ ≤ 1 := by
    rw [show β b = α b/(G:ℂ) from rfl,norm_div,Complex.norm_real,Real.norm_of_nonneg hG₀.le]
    exact (div_le_one hG₀).mpr (hα b h')
  have he := h hg hQ hq hq' hR hr hr' hM hA hI hB hβ ha hd hf hlo hd' hu
    (hfM.trans hm) ha' hxi hyj hzk ((Nat.div_le_self _ _).trans hx')
    ((Nat.div_le_self _ _).trans hy') ((Nat.div_le_self _ _).trans hz') hvol
    ha₁ ha₂ ha₃ ha₄ ha₅
  simp_rw [cubic_sub_scale hG₀ a d B α,← mul_sum]
  apply (mul_le_mul_of_nonneg_left he hG₀.le).trans
  apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hV (by positivity))
    hG₀.le).trans_eq
  rw [show (50:ℕ) = 49+1 by decide,pow_succ,← div_div,mul_div_cancel₀ _ hG₀.ne']

/- Strip square pairs recursively. A leftover copy of the prime
is moved into the correction at most once per square pair. -/
theorem cubic_strip_square {n : ℕ} (hn : 0 < n) :
    ∃ d m s : ℕ, d*m = n ∧ d.Coprime m ∧ Squarefree m ∧
      0 < s ∧ s^2 ∣ d ∧ d ≤ s^3 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hs : Squarefree n
    · exact ⟨1,n,1,one_mul _,Nat.coprime_one_left _,hs,one_pos,by simp,by simp⟩
    rw [Nat.squarefree_iff_prime_squarefree] at hs
    push Not at hs
    obtain ⟨p,hp,u,hu⟩ := hs
    have hp' : 1 < p*p := one_lt_mul_of_lt_of_le hp.one_lt hp.one_lt.le
    have hu' : 0 < u := Nat.pos_of_ne_zero (right_ne_zero_of_mul (hu.symm.trans_ne hn.ne'))
    have he : u < n := by rw [hu]; simpa using Nat.mul_lt_mul_of_pos_right hp' hu'
    obtain ⟨d,m,s,hd,hc,hf,hS,hb,hl⟩ := ih u he hu'
    have hn' : n = p^2*(d*m) := by rw [hd,sq,← hu]
    by_cases h : p ∣ m
    · obtain ⟨v,rfl⟩ := h
      have hcop := Nat.coprime_of_squarefree_mul hf
      refine ⟨p^3*d,v,p*s,?_,?_,hf.squarefree_of_dvd (dvd_mul_left _ _),
        Nat.mul_pos hp.pos hS,?_,?_⟩
      · rw [hn']
        ring
      · exact (hcop.pow_left 3).mul_left (Nat.coprime_mul_iff_right.mp hc).2
      · rw [mul_pow]
        exact mul_dvd_mul (pow_dvd_pow p (by decide : 2 ≤ 3)) hb
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ hl
    refine ⟨p^2*d,m,p*s,?_,?_,hf,Nat.mul_pos hp.pos hS,?_,?_⟩
    · rw [hn',Nat.mul_assoc]
    · exact ((hp.coprime_iff_not_dvd.mpr h).pow_left 2).mul_left hc
    · rw [mul_pow]
      exact mul_dvd_mul_left _ hb
    rw [mul_pow]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right hp.pos (by decide : 2 ≤ 3)) hl

def cubicLargeSquare (S P n : ℕ) : Prop := ∃ t ∈ Ico S P, (t+1)^2 ∣ n

theorem cubic_square_good {S P n : ℕ} (hn : 0 < n) (hl : n ≤ P)
    (h : ¬cubicLargeSquare S P n) :
    ∃ d m : ℕ, d*m = n ∧ d.Coprime m ∧ Squarefree m ∧ d ≤ S^3 := by
  obtain ⟨d,m,s,he,hc,hf,hs,hd,hw⟩ := cubic_strip_square hn
  refine ⟨d,m,he,hc,hf,hw.trans (Nat.pow_le_pow_left ?_ 3)⟩
  have hd' : s^2 ∣ n := by rw [← he]; exact dvd_mul_of_dvd_left hd _
  have hs' : s ≤ P :=
    (Nat.le_of_dvd hn ((dvd_pow_self s (by decide : 2 ≠ 0)).trans hd')).trans hl
  by_contra! h'
  exact h ⟨s-1,mem_Ico.mpr ⟨by omega,by omega⟩,by rwa [Nat.sub_add_cancel hs]⟩

theorem cubic_inv_square {S : ℕ} (hs : 0 < S) (P : ℕ) :
    (∑ t ∈ Ico S P, 1/((t:ℝ)+1)^2) ≤ 1/(S:ℝ) := by
  by_cases hp : S ≤ P
  · let F := fun t : ℕ => -1/(t:ℝ)
    have ht : (∑ t ∈ Ico S P, (F (t+1)-F t)) = F P-F S := by
      rw [sum_Ico_eq_sub _ hp,sum_range_sub,sum_range_sub]
      ring
    apply le_trans (b:=∑ t ∈ Ico S P, (F (t+1)-F t))
    · refine sum_le_sum fun t h => ?_
      have ht' : 0 < (t:ℝ) := Nat.cast_pos.mpr (hs.trans_le (mem_Ico.mp h).1)
      simp only [F,Nat.cast_add,Nat.cast_one]
      field_simp
      linarith
    rw [ht]
    unfold F
    rw [neg_div,neg_div,sub_neg_eq_add]
    exact add_le_of_nonpos_left (neg_nonpos.mpr (by positivity))
  rw [Ico_eq_empty_of_le (not_le.mp hp).le,sum_empty]
  positivity

theorem cubic_dvd_count {d P : ℕ} (hd : 0 < d) :
    (∑ n ∈ Icc 1 P, if d ∣ n then (1:ℝ) else 0) ≤ P/(d:ℝ) := by
  have he : (Icc 1 P).filter (fun n => d ∣ n) =
      (range P.succ).filter (fun n => n ≠ 0 ∧ d ∣ n) := by
    ext x
    simp only [mem_filter,mem_range,mem_Icc]
    constructor
    · rintro ⟨⟨h₁,h₂⟩,h₃⟩
      exact ⟨by omega,by omega,h₃⟩
    rintro ⟨h₁,h₂,h₃⟩
    exact ⟨⟨by omega,by omega⟩,h₃⟩
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,he,Nat.card_multiples',
    le_div_iff₀ (Nat.cast_pos.mpr hd)]
  exact_mod_cast Nat.div_mul_le_self P d

set_option maxHeartbeats 800000 in
theorem cubic_bad_count {P S : ℕ} (hs : 0 < S) :
    (∑ n ∈ Icc 1 P, if cubicLargeSquare S P n then (1:ℝ) else 0) ≤ (P:ℝ)/S := by
  apply le_trans (b:=∑ n ∈ Icc 1 P, ∑ t ∈ Ico S P, if (t+1)^2 ∣ n then (1:ℝ) else 0)
  · refine sum_le_sum fun n _ => ?_
    have hh (t : ℕ) (_ : t ∈ Ico S P) : 0 ≤ if (t+1)^2 ∣ n then (1:ℝ) else 0 := by
      split <;> norm_num
    split
    next h =>
      obtain ⟨t,ht,hd⟩ := h
      exact le_trans (by rw [ite_eq_left hd]) (single_le_sum hh ht)
    exact sum_nonneg hh
  rw [sum_comm]
  apply le_trans (b:=(P:ℝ)*∑ t ∈ Ico S P, 1/((t:ℝ)+1)^2)
  · rw [mul_sum]
    refine sum_le_sum fun t _ => ?_
    have hd : 0 < (t+1)^2 := pow_pos (Nat.succ_pos t) 2
    calc
      (∑ n ∈ Icc 1 P, if (t+1)^2 ∣ n then (1:ℝ) else 0) ≤
          (P:ℝ)/(((t+1)^2:ℕ):ℝ) := cubic_dvd_count hd
      _ = (P:ℝ)*(1/((t:ℝ)+1)^2) := by rw [mul_one_div,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  simpa only [mul_one_div] using
    mul_le_mul_of_nonneg_left (cubic_inv_square hs P) (Nat.cast_nonneg (α:=ℝ) P)

theorem cubic_pairs_bad {P S : ℕ} {A I : Finset ℕ} {T : ℝ}
    (hs : 0 < S) (hT : 0 ≤ T) (ht : ∀ n ∈ Icc 1 P, cubicTau n ≤ T)
    (h : ∀ q ∈ A, ∀ r ∈ I, q*r ∈ Icc 1 P) :
    (∑ q ∈ A, ∑ r ∈ I, if cubicLargeSquare S P (q*r) then (1:ℝ) else 0) ≤
      T*((P:ℝ)/S) := by
  have hm : ∀ p ∈ A ×ˢ I, p.1*p.2 ∈ Icc 1 P := fun p hp =>
    h p.1 (mem_product.mp hp).1 p.2 (mem_product.mp hp).2
  apply le_trans _ (mul_le_mul_of_nonneg_left (cubic_bad_count hs) hT)
  rw [← sum_product',← sum_fiberwise_of_maps_to (g:=fun p => p.1*p.2) hm,mul_sum]
  refine sum_le_sum fun n hn => ?_
  have hc := (Nat.cast_le.mpr (cubic_fiber_le (A ×ˢ I) (mem_Icc.mp hn).1)).trans (ht n hn)
  apply le_trans _ (mul_le_mul_of_nonneg_right hc (by split <;> norm_num))
  rw [← nsmul_eq_mul,← sum_const]
  exact le_of_eq (sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2])

theorem cubic_fixed_atom {N m : ℕ} {a : ℤ} {U : Finset ℕ} {T : ℝ}
    (hm : 0 < m) (hT : 1 ≤ T) (ht : cubicTau m ≤ T)
    (h : ∀ n ∈ U, a.natAbs < n ∧ n ≤ N) :
    ∑ n ∈ U, ‖cubicAtom a m n‖ ≤ 3*T*N/m := by
  let f := fun n : ℕ => ((n:ℤ)-a).natAbs
  have hi : Set.InjOn f ↑U := by
    intro x hx y hy he
    have h₁ := (h x hx).1
    have h₂ := (h y hy).1
    unfold f at he
    omega
  have hs : U.image f ⊆ Icc 1 (2*N) := by
    intro n hn
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
    obtain ⟨hx',hu⟩ := h _ hx
    unfold f
    rw [mem_Icc]
    omega
  have hv : U ⊆ Icc 1 N := by
    intro x hx
    have hh := h x hx
    rw [mem_Icc]
    omega
  have hr : ((m.totient:ℝ)⁻¹) ≤ T/m := by
    rw [← one_div,div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.totient_pos.mpr hm))
      (Nat.cast_pos.mpr hm),one_mul]
    exact (MaynardReduction.phi_bound hm).trans (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _))
  apply le_trans (b:=(∑ n ∈ U, if m ∣ f n then (1:ℝ) else 0)+∑ _n ∈ U, T/m)
  · rw [← sum_add_distrib]
    refine sum_le_sum fun n _ => ?_
    apply (norm_sub_le _ _).trans
    apply add_le_add
    · have he : m ∣ f n ↔ (m:ℤ) ∣ (n:ℤ)-a := by
        simpa only [Int.natAbs_natCast] using
          (Int.natAbs_dvd_natAbs (a:=(m:ℤ)) (b:=(n:ℤ)-a))
      by_cases hn : m ∣ f n
      · simp only [ite_eq_left hn,ite_eq_left (he.mp hn),norm_one,le_refl]
      · simp only [ite_eq_right hn,ite_eq_right (mt he.mpr hn),norm_zero,le_refl]
    split
    · rw [norm_inv,Complex.norm_natCast]
      exact hr
    rw [norm_zero]
    positivity
  have hh : (∑ n ∈ U, if m ∣ f n then (1:ℝ) else 0) ≤ ((2*N:ℕ):ℝ)/m := by
    apply le_trans _ (cubic_dvd_count hm)
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun n _ _ => by split <;> norm_num))
    rw [sum_image hi]
  have hu : U.card ≤ N := (card_le_card hv).trans_eq (by simp)
  rw [sum_const,nsmul_eq_mul]
  apply (add_le_add hh (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu)
    (by positivity : (0:ℝ) ≤ T/m))).trans
  push_cast
  field_simp
  nlinarith only [hT,Nat.cast_nonneg (α:=ℝ) N]

theorem cubic_fixed_packet {N m k : ℕ} {a : ℤ} {U : Finset CubicQuad} {T : ℝ}
    {w : CubicQuad → ℂ}
    (hm : 0 < m) (hT : 1 ≤ T) (ht : cubicTau m ≤ T)
    (ht' : ∀ n ∈ Icc 1 N, cubicTau n ≤ T)
    (h : ∀ p ∈ U, a.natAbs < cubicQuart p ∧ cubicQuart p ≤ N)
    (hw : ∀ p ∈ U, ‖w p‖ ≤ cubicTau (cubicQuart p)^k) :
    ‖cubicPacket a U w m‖ ≤ 3*T^(k+4)*N/m := by
  let W := U.image cubicQuart
  have hm' : ∀ p ∈ U, cubicQuart p ∈ W := fun _ hp => mem_image_of_mem _ hp
  have hv : ∀ n ∈ W, a.natAbs < n ∧ n ≤ N := by
    intro n hn
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
    exact h p hp
  have hu := cubic_fixed_atom hm hT ht hv
  unfold cubicPacket
  apply (norm_sum_le _ _).trans
  apply le_trans (b:=T^(k+3)*(∑ n ∈ W, ‖cubicAtom a m n‖))
  · rw [← sum_fiberwise_of_maps_to hm',mul_sum]
    refine sum_le_sum fun n hn => ?_
    have hn' : 0 < n := (Nat.zero_le _).trans_lt (hv _ hn).1
    have ht'' := ht' n (mem_Icc.mpr ⟨hn',(hv _ hn).2⟩)
    have hc : ((U.filter (fun p => cubicQuart p = n)).card:ℝ) ≤ T^3 := by
      apply le_trans _ (pow_le_pow_left₀ (cubic_tau_nn n) ht'' 3)
      rw [cubicTau,← Nat.cast_pow,Nat.cast_le]
      exact cubic_quart_fiber U hn'
    rw [pow_add,mul_comm (T^k),mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_right hc (by positivity))
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hp',he⟩ := mem_filter.mp hp
    rw [norm_mul,he]
    have hp'' := hw p hp'
    rw [he] at hp''
    exact mul_le_mul_of_nonneg_right
      (hp''.trans (pow_le_pow_left₀ (cubic_tau_nn n) ht'' _)) (norm_nonneg _)
  apply (mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq
  rw [show k+4 = (k+3)+1 from rfl,pow_succ]
  ring

def cubicBadMass (a : ℤ) (W : Finset CubicQuad) (w : CubicQuad → ℂ)
    (S P m : ℕ) : ℝ := if cubicLargeSquare S P m then ‖cubicPacket a W w m‖ else 0

theorem cubic_bad_mass {N S P k : ℕ} {a : ℤ} {U : Finset CubicQuad} {T : ℝ}
    {w : CubicQuad → ℂ} {A I : Finset ℕ} (hs : 0 < S) (hp : 0 < P)
    (hT : 1 ≤ T) (ht : ∀ n ∈ Icc 1 P, cubicTau n ≤ T)
    (ht' : ∀ n ∈ Icc 1 N, cubicTau n ≤ T)
    (h : ∀ p ∈ U, a.natAbs < cubicQuart p ∧ cubicQuart p ≤ N)
    (hw : ∀ p ∈ U, ‖w p‖ ≤ cubicTau (cubicQuart p)^k)
    (hP : ∀ q ∈ A, ∀ r ∈ I, q*r ∈ Icc 1 P ∧ P ≤ 4*(q*r)) :
    ∑ q ∈ A, ∑ r ∈ I, cubicBadMass a U w S P (q*r) ≤ 12*T^(k+5)*N/S := by
  have hb := cubic_pairs_bad hs (zero_le_one.trans hT) ht
    (fun q hq r hr => (hP q hq r hr).1)
  let C := 12*T^(k+4)*N/P
  have hc : 0 ≤ C := by unfold C; positivity
  apply le_trans (b:=C*(∑ q ∈ A, ∑ r ∈ I,
    if cubicLargeSquare S P (q*r) then (1:ℝ) else 0))
  · simp only [mul_sum]
    refine sum_le_sum fun q hq => sum_le_sum fun r hr => ?_
    unfold cubicBadMass
    split
    · rw [mul_one]
      obtain ⟨hm,hu⟩ := hP q hq r hr
      have hm' : 0 < q*r := (mem_Icc.mp hm).1
      apply (cubic_fixed_packet hm' hT (ht _ hm) ht' h hw).trans
      rw [show C = 12*T^(k+4)*N/P from rfl,
        div_le_div_iff₀ (Nat.cast_pos.mpr hm') (Nat.cast_pos.mpr hp)]
      have hu' : (P:ℝ) ≤ 4*(q*r:ℕ) := by exact_mod_cast hu
      exact (mul_le_mul_of_nonneg_left hu' (by positivity :
        (0:ℝ) ≤ 3*T^(k+4)*N)).trans_eq (by ring)
    rw [mul_zero]
  apply (mul_le_mul_of_nonneg_left hb hc).trans_eq
  unfold C
  have hP₀ : (P:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have he (u t p z : ℝ) (hp' : p ≠ 0) : u/p*(t*(p/z)) = u*t/z := by
    rw [← mul_assoc (u/p) t,div_mul_eq_mul_div,div_mul_div_comm,← div_div,
      mul_div_cancel_right₀ _ hp']
  rw [he _ _ _ _ hP₀,show k+5 = (k+4)+1 from rfl,pow_succ T (k+4)]
  ring

def cubicSmallMods (a : ℤ) (S : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 (S^3)) ×ˢ (Icc 1 (S^3))).filter fun t =>
    t.1*t.2 ≤ S^3 ∧ a.natAbs.Coprime (t.1*t.2)

theorem cubic_small_count (a : ℤ) (S : ℕ) :
    (cubicSmallMods a S).card ≤ (S^3)^2 := by
  apply (card_le_card (filter_subset _ _)).trans
  rw [card_product,Nat.card_Icc,add_tsub_cancel_right,sq]

def cubicSmaller (A : Finset ℕ) (d : ℕ) : Finset ℕ :=
  (A.filter (fun q => d ∣ q)).image (fun q => q/d)

def cubicBranch (a : ℤ) (U : Finset CubicQuad) (w : CubicQuad → ℂ)
    (t : ℕ × ℕ) (q r : ℕ) : ℝ :=
  if t.1 ∣ q ∧ t.2 ∣ r then
    ‖cubicFiltered a (t.1*t.2) U w ((q/t.1)*(r/t.2))‖ else 0

theorem cubic_small_row {a : ℤ} {S P q r : ℕ} (U : Finset CubicQuad) (w : CubicQuad → ℂ)
    (hq : 0 < q*r) (hp : q*r ≤ P) (ha : a.natAbs.Coprime (q*r)) :
    ‖cubicPacket a U w (q*r)‖ ≤ cubicBadMass a U w S P (q*r)+
      ∑ t ∈ cubicSmallMods a S, cubicBranch a U w t q r := by
  have hnn (t : ℕ × ℕ) (_ : t ∈ cubicSmallMods a S) : 0 ≤ cubicBranch a U w t q r := by
    unfold cubicBranch
    split <;> simp
  rw [cubicBadMass]
  split
  next h => exact le_add_of_nonneg_right (sum_nonneg hnn)
  next h =>
    rw [zero_add]
    obtain ⟨d,m,he,hc,hf,hd⟩ := cubic_square_good hq hp h
    have hint : d ∣ q*r := by rw [← he]; exact dvd_mul_right _ _
    obtain ⟨i,j,hi,hj,hij⟩ := Nat.dvd_mul.mp hint
    have hh : 0 < d := Nat.pos_of_dvd_of_pos hint hq
    have hd' : i*j = d := hij
    have hi' : i ∣ d := by rw [← hd']; exact dvd_mul_right _ _
    have hj' : j ∣ d := by rw [← hd']; exact dvd_mul_left _ _
    have ht : (i,j) ∈ cubicSmallMods a S := by
      refine mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hi' hh,(Nat.le_of_dvd hh hi').trans hd⟩,
          mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hj' hh,(Nat.le_of_dvd hh hj').trans hd⟩⟩,?_⟩
      change i*j ≤ S^3 ∧ a.natAbs.Coprime (i*j)
      rw [hd']
      exact ⟨hd,ha.coprime_dvd_right hint⟩
    have hm : (q/i)*(r/j) = m := by
      apply Nat.eq_of_mul_eq_mul_left hh
      rw [he,← hd',mul_mul_mul_comm,Nat.mul_div_cancel' hi,Nat.mul_div_cancel' hj]
    have ha' : a.natAbs.Coprime m := ha.coprime_dvd_right (by rw [← he]; exact dvd_mul_left _ _)
    apply le_trans _ (single_le_sum hnn ht)
    simp only [cubicBranch,hi,hj,and_self,ite_true,hm,hd',cubicFiltered,
      ite_eq_left (show Squarefree m ∧ (a.natAbs*d).Coprime m from ⟨hf,ha'.mul_left hc⟩),he]
    exact le_rfl

theorem cubic_smaller_sum (A : Finset ℕ) (d : ℕ) (F : ℕ → ℝ) :
    ∑ u ∈ cubicSmaller A d, F u = ∑ q ∈ A, if d ∣ q then F (q/d) else 0 := by
  have hi : Set.InjOn (fun q => q/d) ↑(A.filter (fun q => d ∣ q)) := by
    intro x hx y hy he
    exact (Nat.mul_div_cancel' (mem_filter.mp hx).2).symm.trans
      ((congrArg (fun z => d*z) he).trans (Nat.mul_div_cancel' (mem_filter.mp hy).2))
  rw [cubicSmaller,sum_image hi,sum_filter]

theorem cubic_branch_sum (a : ℤ) (U : Finset CubicQuad) (w : CubicQuad → ℂ)
    (t : ℕ × ℕ) (A I : Finset ℕ) :
    (∑ q ∈ A, ∑ r ∈ I, cubicBranch a U w t q r) =
    ∑ q ∈ cubicSmaller A t.1, ∑ r ∈ cubicSmaller I t.2,
      ‖cubicFiltered a (t.1*t.2) U w (q*r)‖ := by
  rw [cubic_smaller_sum]
  refine sum_congr rfl fun q _ => ?_
  by_cases hq : t.1 ∣ q
  · rw [ite_eq_left hq,cubic_smaller_sum]
    simp only [cubicBranch,hq,true_and]
  simp [cubicBranch,hq]

theorem cubic_small_mass {a : ℤ} {P S : ℕ}
    {U : Finset CubicQuad} {w : CubicQuad → ℂ} {W : ℝ}
    {A I : Finset ℕ} (hw : 0 ≤ W)
    (h : ∀ q ∈ A, ∀ r ∈ I, q*r ∈ Icc 1 P ∧ a.natAbs.Coprime (q*r))
    (hW : ∀ t ∈ cubicSmallMods a S,
      (∑ q ∈ cubicSmaller A t.1, ∑ r ∈ cubicSmaller I t.2,
        ‖cubicFiltered a (t.1*t.2) U w (q*r)‖) ≤ W) :
    (∑ q ∈ A, ∑ r ∈ I, ‖cubicPacket a U w (q*r)‖) ≤
      (∑ q ∈ A, ∑ r ∈ I, cubicBadMass a U w S P (q*r)) + ((S:ℝ)^3)^2*W := by
  have hs : ((cubicSmallMods a S).card:ℝ) ≤ ((S:ℝ)^3)^2 := by
    exact_mod_cast cubic_small_count a S
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_right hs hw))
  rw [← nsmul_eq_mul,← sum_const]
  apply le_trans _ (add_le_add le_rfl (sum_le_sum hW))
  simp_rw [← cubic_branch_sum]
  rw [sum_comm (s:=cubicSmallMods a S),← sum_add_distrib]
  refine sum_le_sum fun q hq => ?_
  rw [sum_comm (s:=cubicSmallMods a S),← sum_add_distrib]
  refine sum_le_sum fun r hr => ?_
  obtain ⟨hm,ha⟩ := h q hq r hr
  exact cubic_small_row U w (mem_Icc.mp hm).1 (mem_Icc.mp hm).2 ha

theorem cubic_smaller_axes {Q₀ Q i : ℕ} {A : Finset ℕ}
    (hQ : 0 < Q₀) (hq : Q ≤ 2*Q₀) (hd : 0 < i) (hA : A ⊆ Icc Q₀ Q)
    (hn : (cubicSmaller A i).Nonempty) :
    0 < Q₀ ⌈/⌉ i ∧ Q₀ ⌈/⌉ i ≤ Q/i ∧ Q/i ≤ 2*(Q₀ ⌈/⌉ i) ∧
      cubicSmaller A i ⊆ Icc (Q₀ ⌈/⌉ i) (Q/i) ∧ Q ≤ 2*i*(Q/i) := by
  have hu : cubicSmaller A i ⊆ Icc (Q₀ ⌈/⌉ i) (Q/i) := by
    intro u h
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    rw [cubic_scale_mem hd,Nat.mul_div_cancel' (mem_filter.mp hq).2]
    exact hA (mem_filter.mp hq).1
  obtain ⟨u,hu'⟩ := hn
  have hh := mem_Icc.mp (hu hu')
  have he : Q₀ ≤ i*(Q₀ ⌈/⌉ i) := (ceilDiv_le_iff_le_mul hd).mp le_rfl
  have hz : 0 < Q₀ ⌈/⌉ i := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [h,mul_zero] at he
    omega
  have hsmall : Q/i ≤ 2*(Q₀ ⌈/⌉ i) := by
    apply Nat.le_of_mul_le_mul_left _ hd
    apply (Nat.mul_div_le Q i).trans
    rw [mul_left_comm i 2]
    exact hq.trans (Nat.mul_le_mul_left _ he)
  refine ⟨hz,hh.1.trans hh.2,hsmall,hu,?_⟩
  exact (hq.trans (Nat.mul_le_mul_left _ he)).trans
    (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hh.1.trans hh.2)))

theorem cubic_two_axes {Q R i j N S : ℕ} (hq : Q ≤ 2*i*(Q/i)) (hr : R ≤ 2*j*(R/j))
    (hd : i*j ≤ S^3) (hi : 0 < i) (hj : 0 < j)
    (hn : 4*S^3*N ≤ Q*R) : N ≤ Q/i*(R/j) := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*(i*j) by positivity)
  calc
    _ ≤ 4*S^3*N := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hd)
    _ ≤ Q*R := hn
    _ ≤ 2*i*(Q/i)*(2*j*(R/j)) := Nat.mul_le_mul hq hr
    _ = _ := by ring

theorem cubic_box_data {a : ℤ} {M N₁ N₂ N₃ L₁ L₂ L₃ : ℕ}
    {B : Finset ℕ} (hb : B ⊆ Icc 1 M) (ha : a.natAbs < L₁*L₂*L₃) :
    ∀ p ∈ cubicQuadBox B L₁ N₁ L₂ N₂ L₃ N₃,
      a.natAbs < cubicQuart p ∧ cubicQuart p ≤ M*N₁*N₂*N₃ := by
  rintro ⟨b,i,j,k⟩ h
  simp only [cubicQuadBox,mem_product,mem_Icc] at h
  obtain ⟨hb',hi,hj,hk⟩ := h
  obtain ⟨hb₁,hb₂⟩ := mem_Icc.mp (hb hb')
  change a.natAbs < b*(i*j*k) ∧ b*(i*j*k) ≤ _
  refine ⟨ha.trans_le ((Nat.mul_le_mul (Nat.mul_le_mul hi.1 hj.1) hk.1).trans
    (Nat.le_mul_of_pos_left _ hb₁)),?_⟩
  exact (Nat.mul_le_mul hb₂ (Nat.mul_le_mul (Nat.mul_le_mul hi.2 hj.2) hk.2)).trans_eq
    (by ring)

theorem cubic_aux_size {g D b : ℕ} {p : CubicQuad} {α : ℕ → ℂ}
    (hp : 0 < cubicQuart p) (hw : ‖α p.1‖ ≤ cubicTau p.1^b) :
    ‖cubicAuxWeight α (cubicSift g D) p‖ ≤ cubicTau (cubicQuart p)^(b+3) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := cubic_tri_divisors p
  let T := cubicTau (cubicQuart p)
  have hT : 1 ≤ T := cubic_tau_one hp
  have hb {d : ℕ} (h : d ∣ cubicQuart p) : ‖cubicSift g D d‖ ≤ T :=
    (cubic_sift_norm g D (Nat.pos_of_dvd_of_pos h hp)).trans (cubic_tau_mono h hp)
  rw [cubicAuxWeight,cubicTri,norm_mul,norm_mul,norm_mul]
  apply (mul_le_mul (hw.trans (pow_le_pow_left₀ (cubic_tau_nn _) (cubic_tau_mono h₁ hp) b))
    (mul_le_mul (mul_le_mul (hb h₂) (hb h₃) (norm_nonneg _) (by positivity)) (hb h₄)
      (norm_nonneg _) (by positivity)) (by positivity)
      (pow_nonneg (cubic_tau_nn _) _)).trans_eq
  change T^b*(T*T*T) = T^(b+3)
  rw [pow_add]
  ring

def CubicRoughBound : Prop :=
  ∀ J : ℕ, 4 ≤ J → ∃ G₀ : ℝ, 128 ≤ G₀ ∧ ∀ {G : ℝ}, G₀ ≤ G →
    ∀ {Q₀ Q R₀ R M L₁ N₁ L₂ N₂ L₃ N₃ g D S k b : ℕ} {T z : ℝ} {a : ℤ}
      {A I B : Finset ℕ} {α : ℕ → ℂ},
      0 < Q₀ → Q₀ ≤ Q → Q ≤ 2*Q₀ → 0 < R₀ → R₀ ≤ R → R ≤ 2*R₀ → 0 < M →
      A ⊆ Icc Q₀ Q → I ⊆ Icc R₀ R → B ⊆ Icc 1 M → (∀ b' ∈ B, ‖α b'‖ ≤ cubicTau b'^b) →
      (∀ q ∈ A, ∀ r ∈ I, a.natAbs.Coprime (q*r)) → 0 < S → (S:ℝ)^3 ≤ G →
      CubicPrimes g D k z → (D:ℝ) ≤ G → (a.natAbs:ℝ)*G^3 < (L₁:ℝ)*L₂*L₃ →
      ((Q*R:ℕ):ℝ) ≤ G^J → (M:ℝ)*G^3 ≤ G^J → (a.natAbs:ℝ) ≤ G^J →
      G^93 ≤ (N₁:ℝ) → G^93 ≤ (N₂:ℝ) → G^93 ≤ (N₃:ℝ) →
      4*S^3*N₁ ≤ Q*R → 4*S^3*N₂ ≤ Q*R → 4*S^3*N₃ ≤ Q*R → G^306 ≤ (N₁:ℝ)*N₂*N₃ →
      let N := M*N₁*N₂*N₃
      let X := (M:ℝ)*N₁*N₂*N₃
      Q*R ≤ N → 1 ≤ T → T^b ≤ G → (∀ n ∈ Icc 1 N, cubicTau n ≤ T) →
      (Q:ℝ)^7*(R:ℝ)^9 ≤ X^4*G^10 → (Q:ℝ)^9*R ≤ X^((32:ℝ)/7)*G^10 →
      (M:ℝ)*((Q:ℝ)*R)^((15:ℝ)/8)*G^1804 ≤ X →
      (N₃:ℝ) ≤ X^((3:ℝ)/7)*G^100 → X ≤ (N₃:ℝ)^3*M*G^10 →
      (∑ q ∈ A, ∑ r ∈ I, ‖cubicPacket a (cubicQuadBox B L₁ N₁ L₂ N₂ L₃ N₃)
        (cubicAuxWeight α (cubicRough g)) (q*r)‖) ≤
        12*T^(b+8)*X/S + X/G^44 + cubicRoughLoss N k b

set_option maxHeartbeats 3200000 in
theorem cubic_rough_of_sift (hb : CubicSiftBound) : CubicRoughBound := by
  intro J hj
  obtain ⟨G₀,h₀,h⟩ := hb J hj
  refine ⟨G₀,h₀,?_⟩
  intro G hg Q₀ Q R₀ R M L₁ N₁ L₂ N₂ L₃ N₃ g D S k b T z a A I B α
    hQ hq hq' hR hr hr' hM hA hI hB hα ha hs hs' hc hD ht hu hm ha'
    hx hy hz hx' hy' hz' hv N X hN hT hT' hτ h₁ h₂ h₃ h₄ h₅
  have hG := h₀.trans hg
  have hG' : 1 ≤ G := by linarith
  have hX : 0 ≤ X := by unfold X; positivity
  have hQ' := hQ.trans_le hq
  have hR' := hR.trans_le hr
  have hp := Nat.mul_pos hQ' hR'
  have hn := hp.trans_le hN
  have H : (N:ℝ) = X := by unfold N X; push_cast; rfl
  have ha₀ : a.natAbs < L₁*L₂*L₃ := by
    have hh := (le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) a.natAbs)
      (one_le_pow₀ hG' (n:=3))).trans_lt ht
    exact_mod_cast hh
  have hu' := cubic_box_data hB ha₀ (N₁:=N₁) (N₂:=N₂) (N₃:=N₃)
  have hA' : A ⊆ Icc 1 (2*N) := by
    intro q hq
    obtain ⟨h₀,h₁⟩ := mem_Icc.mp (hA hq)
    have hh := (Nat.le_mul_of_pos_right Q hR').trans hN
    rw [mem_Icc]
    omega
  have hI' : I ⊆ Icc 1 (2*N) := by
    intro r hr
    obtain ⟨h₀,h₁⟩ := mem_Icc.mp (hI hr)
    have hh := (Nat.le_mul_of_pos_left R hQ').trans hN
    rw [mem_Icc]
    omega
  have hw : ∀ p ∈ cubicQuadBox B L₁ N₁ L₂ N₂ L₃ N₃, ‖α p.1‖ ≤ cubicTau p.1^b :=
    fun p hp => hα _ (mem_product.mp hp).1
  apply (cubic_sieve_transfer hc hn hA' hI' hu' hw).trans
  apply add_le_add _ le_rfl
  have hP (q : ℕ) (ht : q ∈ A) (r : ℕ) (ht' : r ∈ I) :
      q*r ∈ Icc 1 (Q*R) ∧ Q*R ≤ 4*(q*r) := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp (hA ht)
    obtain ⟨hl',hu'⟩ := mem_Icc.mp (hI ht')
    refine ⟨mem_Icc.mpr ⟨Nat.mul_pos (hQ.trans_le hl) (hR.trans_le hl'),
      Nat.mul_le_mul hu hu'⟩,?_⟩
    apply (Nat.mul_le_mul (hq'.trans (Nat.mul_le_mul_left 2 hl))
      (hr'.trans (Nat.mul_le_mul_left 2 hl'))).trans_eq
    ring
  have hP' (q : ℕ) (ht : q ∈ A) (r : ℕ) (ht' : r ∈ I) :=
    And.intro (hP q ht r ht').1 (ha q ht r ht')
  have hbad := cubic_bad_mass hs hp hT (fun n hn => hτ n
    (mem_Icc.mpr ⟨(mem_Icc.mp hn).1,(mem_Icc.mp hn).2.trans hN⟩)) hτ hu'
    (fun p hp => cubic_aux_size (g:=g) (D:=D) ((Nat.zero_le _).trans_lt (hu' p hp).1)
      (hw p hp)) hP
  rw [H] at hbad
  have hsmall : ((S:ℝ)^3)^2*(X/G^46) ≤ X/G^44 := by
    rw [← mul_div_assoc]
    exact cubic_discount hG' hX (pow_le_pow_left₀ (by positivity) hs' 2)
      (by decide : 2+44 ≤ 46)
  apply le_trans _ (add_le_add hbad hsmall)
  refine cubic_small_mass (by positivity) hP' ?_
  intro t ht'
  obtain ⟨hmem,hprod,hcop⟩ := mem_filter.mp ht'
  have hi : 0 < t.1 := (mem_Icc.mp (mem_product.mp hmem).1).1
  have hj : 0 < t.2 := (mem_Icc.mp (mem_product.mp hmem).2).1
  rcases (cubicSmaller A t.1).eq_empty_or_nonempty with he|he
  · rw [he,sum_empty]
    positivity
  rcases (cubicSmaller I t.2).eq_empty_or_nonempty with he'|he'
  · simp only [he',sum_empty,sum_const_zero]
    positivity
  obtain ⟨hq₀,hq₁,hq₂,hq₃,hq₄⟩ := cubic_smaller_axes hQ hq' hi hA he
  obtain ⟨hr₀,hr₁,hr₂,hr₃,hr₄⟩ := cubic_smaller_axes hR hr' hj hI he'
  have hM' : M ≤ N := by
    have hnx : 0 < N₁ := Nat.cast_pos.mp ((by positivity : (0:ℝ) < G^93).trans_le hx)
    have hny : 0 < N₂ := Nat.cast_pos.mp ((by positivity : (0:ℝ) < G^93).trans_le hy)
    have hnz : 0 < N₃ := Nat.cast_pos.mp ((by positivity : (0:ℝ) < G^93).trans_le hz)
    exact (Nat.le_mul_of_pos_right _ hnx).trans
      ((Nat.le_mul_of_pos_right _ hny).trans (Nat.le_mul_of_pos_right _ hnz))
  have hα' (b' : ℕ) (hb' : b' ∈ B) : ‖α b'‖ ≤ G := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp (hB hb')
    exact (hα b' hb').trans ((pow_le_pow_left₀ (cubic_tau_nn _)
      (hτ b' (mem_Icc.mpr ⟨hl,hu.trans hM'⟩)) _).trans hT')
  have hprod' : ((t.1*t.2:ℕ):ℝ) ≤ G := by
    apply le_trans _ hs'
    exact_mod_cast hprod
  have hmod : t.1*t.2*(Q/t.1*(R/t.2)) ≤ Q*R := by
    rw [mul_mul_mul_comm]
    exact Nat.mul_le_mul (Nat.mul_div_le _ _) (Nat.mul_div_le _ _)
  apply h hg hq₀ hq₁ hq₂ hr₀ hr₁ hr₂ hM hq₃ hr₃ hB hα' hcop
    (Nat.mul_pos hi hj) hD ht hprod' ((Nat.cast_le.mpr hmod).trans hu) hm ha' hx hy hz
    (cubic_two_axes hq₄ hr₄ hprod hi hj hx') (cubic_two_axes hq₄ hr₄ hprod hi hj hy')
    (cubic_two_axes hq₄ hr₄ hprod hi hj hz') hv
  · apply le_trans _ h₁
    gcongr <;> exact Nat.div_le_self _ _
  · apply le_trans _ h₂
    gcongr <;> exact Nat.div_le_self _ _
  · apply le_trans _ h₃
    gcongr <;> exact Nat.div_le_self _ _
  · exact h₄
  exact h₅

end
end MaynardReduction.FactorRow

/- Section 19. The final interface and AP definition below are adapted
from Interface in Goldbach 10ed3398bc0117481174ea2782e043bb1e15d31a,
Meredith2328, Apache-2.0. The proof uses finite circular averaging,
a prime-by-prime common-frequency collapse and divisor moments. -/

namespace MaynardReduction.TripleDispersion
open Finset Real Filter FactorRow
open scoped Classical
noncomputable section

def cubicRoughGe (z : ℝ) (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → z ≤ (p:ℝ)

def tripleDivisorDisc (a : ℤ) (q : ℕ) (x M : ℝ) (I₁ I₂ I₃ : Finset ℕ) (α : ℕ → ℂ) : ℂ :=
  ∑ m ∈ dyadicIoc M, α m *
    ∑ n₁ ∈ I₁.filter (cubicRoughGe (z0Param x)),
      ∑ n₂ ∈ I₂.filter (cubicRoughGe (z0Param x)),
        ∑ n₃ ∈ I₃.filter (cubicRoughGe (z0Param x)),
          apWeightC a q (m * n₁ * n₂ * n₃)

def PropTripleDivisorHyp : Prop :=
  ∀ (a : ℤ), a ≠ 0 →
    ∀ (ε A B₀ c₁ c₂ : ℝ),
      0 < ε → ε ≤ (1 : ℝ) / 1000 → 0 < A → 0 ≤ B₀ → 0 < c₁ → c₁ ≤ c₂ →
      ∃ C : ℝ, 0 < C ∧
        ∀ (x Q R N₁ N₂ N₃ M : ℝ), 16 ≤ x →
          (1 : ℝ) / 2 ≤ Q → (1 : ℝ) / 2 ≤ R →
          x ^ ((1 : ℝ) / 2 - ε / 2) ≤ Q * R →
          Q ^ 7 * R ^ 9 < x ^ 4 →
          Q ^ 9 * R < x ^ ((32 : ℝ) / 7) →
          Q * R < x ^ ((11 : ℝ) / 21) →
          x ^ ε ≤ N₃ → N₃ ≤ N₂ → N₂ ≤ N₁ → N₁ ≤ x ^ ((3 : ℝ) / 7 + ε) →
          (1 : ℝ) / 2 ≤ M →
          c₁ * x ≤ N₁ * N₂ * N₃ * M → N₁ * N₂ * N₃ * M ≤ c₂ * x →
          M < x ^ (1 - 20 * ε) / (Q * R) ^ ((15 : ℝ) / 8) →
          ∀ (α : ℕ → ℂ),
            DivisorBounded B₀ α →
            ∀ (L₁ U₁ L₂ U₂ L₃ U₃ : ℕ),
              ⌊N₁⌋₊ ≤ L₁ → U₁ ≤ ⌊2 * N₁⌋₊ →
              ⌊N₂⌋₊ ≤ L₂ → U₂ ≤ ⌊2 * N₂⌋₊ →
              ⌊N₃⌋₊ ≤ L₃ → U₃ ≤ ⌊2 * N₃⌋₊ →
              ∑ q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs),
                ∑ r ∈ (dyadicIoc R).filter (fun r => Nat.Coprime r a.natAbs),
                  ‖tripleDivisorDisc a (q * r) x M
                      (Finset.Icc L₁ U₁) (Finset.Icc L₂ U₂) (Finset.Icc L₃ U₃) α‖ ≤
                C * x / (Real.log x) ^ A



/- Use the same proof for strict and closed rough support. -/
def cubicPass (edge : Bool) (z : ℝ) (p : ℕ) : Prop :=
  if edge then z < (p:ℝ) else z ≤ (p:ℝ)

def cubicOpen (edge : Bool) (z : ℝ) (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → cubicPass edge z p

theorem cubic_open_bad {edge : Bool} {z : ℝ} {p : ℕ} (h : ¬cubicPass edge z p) :
    (p:ℝ) ≤ z := by
  cases edge
  · exact (not_le.mp h).le
  exact not_lt.mp h

def tripleOpenDisc (edge : Bool) (a : ℤ) (q : ℕ) (x M : ℝ) (I₁ I₂ I₃ : Finset ℕ) (α : ℕ → ℂ) : ℂ :=
  ∑ m ∈ dyadicIoc M, α m *
    ∑ n₁ ∈ I₁.filter (cubicOpen edge (z0Param x)),
      ∑ n₂ ∈ I₂.filter (cubicOpen edge (z0Param x)),
        ∑ n₃ ∈ I₃.filter (cubicOpen edge (z0Param x)),
          apWeightC a q (m * n₁ * n₂ * n₃)

def PropTripleBy (edge : Bool) : Prop :=
  ∀ (a : ℤ), a ≠ 0 →
    ∀ (ε A B₀ c₁ c₂ : ℝ),
      0 < ε → ε ≤ (1 : ℝ) / 1000 → 0 < A → 0 ≤ B₀ → 0 < c₁ → c₁ ≤ c₂ →
      ∃ C : ℝ, 0 < C ∧
        ∀ (x Q R N₁ N₂ N₃ M : ℝ), 16 ≤ x →
          (1 : ℝ) / 2 ≤ Q → (1 : ℝ) / 2 ≤ R →
          x ^ ((1 : ℝ) / 2 - ε / 2) ≤ Q * R →
          Q ^ 7 * R ^ 9 < x ^ 4 →
          Q ^ 9 * R < x ^ ((32 : ℝ) / 7) →
          Q * R < x ^ ((11 : ℝ) / 21) →
          x ^ ε ≤ N₃ → N₃ ≤ N₂ → N₂ ≤ N₁ → N₁ ≤ x ^ ((3 : ℝ) / 7 + ε) →
          (1 : ℝ) / 2 ≤ M →
          c₁ * x ≤ N₁ * N₂ * N₃ * M → N₁ * N₂ * N₃ * M ≤ c₂ * x →
          M < x ^ (1 - 20 * ε) / (Q * R) ^ ((15 : ℝ) / 8) →
          ∀ (α : ℕ → ℂ),
            DivisorBounded B₀ α →
            ∀ (L₁ U₁ L₂ U₂ L₃ U₃ : ℕ),
              ⌊N₁⌋₊ ≤ L₁ → U₁ ≤ ⌊2 * N₁⌋₊ →
              ⌊N₂⌋₊ ≤ L₂ → U₂ ≤ ⌊2 * N₂⌋₊ →
              ⌊N₃⌋₊ ≤ L₃ → U₃ ≤ ⌊2 * N₃⌋₊ →
              ∑ q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs),
                ∑ r ∈ (dyadicIoc R).filter (fun r => Nat.Coprime r a.natAbs),
                  ‖tripleOpenDisc edge a (q * r) x M
                      (Finset.Icc L₁ U₁) (Finset.Icc L₂ U₂) (Finset.Icc L₃ U₃) α‖ ≤
                C * x / (Real.log x) ^ A


def cubicTiny (edge : Bool) (z : ℝ) := (Icc 1 ⌊z⌋₊).filter fun p => Nat.Prime p ∧ ¬cubicPass edge z p

def cubicPrimorial (edge : Bool) (z : ℝ) := ∏ p ∈ cubicTiny edge z, p

theorem cubic_primorial_primes (edge : Bool) (z : ℝ) :
    (cubicPrimorial edge z).primeFactors = cubicTiny edge z :=
  Nat.primeFactors_prod fun _ h => (mem_filter.mp h).2.1

theorem cubic_primes (edge : Bool) {z : ℝ} {D k : ℕ} (hz : 1 ≤ z) (h : z^k ≤ D) :
    CubicPrimes (cubicPrimorial edge z) D k z := by
  have hs := Nat.squarefree_prod_primeFactors (cubicPrimorial edge z)
  rw [cubic_primorial_primes] at hs
  refine ⟨hs,hz,?_,h⟩
  rw [cubic_primorial_primes]
  exact fun p hp => cubic_open_bad (mem_filter.mp hp).2.2

theorem cubic_rough_ge_iff (edge : Bool) (z : ℝ) (n : ℕ) :
    cubicOpen edge z n ↔ n.Coprime (cubicPrimorial edge z) := by
  constructor
  · intro h
    exact Nat.Coprime.prod_right fun p hp =>
      ((mem_filter.mp hp).2.1.coprime_iff_not_dvd.mpr
        (fun hd => (mem_filter.mp hp).2.2 (h p (mem_filter.mp hp).2.1 hd))).symm
  intro h p hp hd
  by_contra ht
  have hm : p ∈ cubicTiny edge z :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,Nat.le_floor (cubic_open_bad ht)⟩,hp,ht⟩
  have hv : p ∣ cubicPrimorial edge z := dvd_prod_of_mem _ hm
  exact (hp.coprime_iff_not_dvd.mp (h.coprime_dvd_right hv).symm) hd

theorem cubic_rough_filter (edge : Bool) (z : ℝ) (I : Finset ℕ) (F : ℕ → ℂ) :
    ∑ n ∈ I.filter (cubicOpen edge z), F n =
      ∑ n ∈ I, cubicRough (cubicPrimorial edge z) n * F n := by
  simp only [sum_filter,cubicRough,cubic_rough_ge_iff,ite_mul,one_mul,zero_mul]

theorem cubic_atom_interface (a : ℤ) (q n : ℕ) : apWeightC a q n = cubicAtom a q n := by
  by_cases hn : n.Coprime q
  · simp only [apWeightC,apWeightR,cubicAtom,ite_eq_left hn,Complex.ofReal_sub,apply_ite,
      Complex.ofReal_one,Complex.ofReal_zero,one_div,Complex.ofReal_inv,Complex.ofReal_natCast]
  · simp only [apWeightC,apWeightR,cubicAtom,ite_eq_right hn,Complex.ofReal_sub,apply_ite,
      Complex.ofReal_one,Complex.ofReal_zero]

theorem cubic_interface (edge : Bool) (a : ℤ) (q : ℕ) (x M : ℝ) (L₁ U₁ L₂ U₂ L₃ U₃ : ℕ)
    (α : ℕ → ℂ) :
    tripleOpenDisc edge a q x M (Icc L₁ U₁) (Icc L₂ U₂) (Icc L₃ U₃) α =
      cubicPacket a (cubicQuadBox (dyadicIoc M) L₃ U₃ L₂ U₂ L₁ U₁)
        (cubicAuxWeight α (cubicRough (cubicPrimorial edge (z0Param x)))) q := by
  simp only [tripleOpenDisc,cubicPacket,cubicQuadBox,sum_product]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_comm (s:=(Icc L₁ U₁).filter (cubicOpen edge (z0Param x)))]
  simp_rw [sum_comm (s:=(Icc L₁ U₁).filter (cubicOpen edge (z0Param x)))
    (t:=(Icc L₃ U₃).filter (cubicOpen edge (z0Param x)))]
  rw [sum_comm (s:=(Icc L₂ U₂).filter (cubicOpen edge (z0Param x)))]
  simp only [cubic_rough_filter,mul_sum,cubicAuxWeight,cubicTri,cubicQuart,
    cubicProduct,cubic_atom_interface]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [show m*k*j*i = m*(i*j*k) by ring]
  ring

theorem cubic_round {y : ℝ} (hy : 1 ≤ y) : y ≤ 2*(⌊y⌋₊:ℝ) := by
  have hp : (1:ℝ) ≤ ⌊y⌋₊ := by
    exact_mod_cast (show (1:ℕ) ≤ ⌊y⌋₊ from Nat.le_floor (by simpa using hy))
  linarith [Nat.lt_floor_add_one y]

def cubicLogPower (b : ℕ) := 2^(b+4+3+2)+4

structure CubicCalibration (edge : Bool) (x ε A c₁ c₂ G T : ℝ) (a : ℤ) (J b S D k : ℕ) : Prop where
  base : 16 ≤ x
  big : 65536 ≤ G
  abs : (a.natAbs:ℝ) ≤ G
  lo : 8 ≤ c₁*G
  hi : 16*c₂ ≤ G
  price : G = x^(ε/95)
  stable : x^2 ≤ G^J
  sieve : CubicPrimes (cubicPrimorial edge (z0Param x)) D k (z0Param x)
  cut : (D:ℝ) ≤ G
  sp : 0 < S
  sq : (S:ℝ)^3 ≤ G
  one : 1 ≤ T
  coeff : T^b ≤ G
  tau : ∀ n : ℕ, 0 < n → (n:ℝ) ≤ x^2 → cubicTau n ≤ T
  small : T^(b+8)*(Real.log x)^A ≤ 2*S
  large : (Real.log x)^A ≤ G^44
  steps : (Real.log x)^A*(Real.log x)^(cubicLogPower b) ≤ (2:ℝ)^k
  logsize : 1+Real.log 2 ≤ Real.log x

theorem cubic_cut_steps (edge : Bool) {ε A x : ℝ} {B : ℕ} (he : 0 < ε) (ha : 0 < A)
    (hx : 1 < x) (h₀ : 1 ≤ Real.log (Real.log x))
    (h₁ : (((A+B)/Real.log 2)+1)*190/ε ≤ Real.log (Real.log x))
    (h₂ : 2 ≤ x^(ε/190)) :
    ∃ k : ℕ, CubicPrimes (cubicPrimorial edge (z0Param x)) ⌊x^(ε/95)⌋₊ k (z0Param x) ∧
      (Real.log x)^A*(Real.log x)^B ≤ (2:ℝ)^k := by
  let c := (A+B)/Real.log 2
  let Y := Real.log (Real.log x)
  let k := ⌈c*Y⌉₊
  have hL := Real.log_pos hx
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hc : 0 < c := by unfold c; positivity
  have hY : 1 ≤ Y := h₀
  have hx' : 0 < x := by linarith
  have hk : c*Y ≤ k := Nat.le_ceil _
  have hk' : (k:ℝ) ≤ (c+1)*Y := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ c*Y by positivity)
    unfold k
    linarith only [h,hY]
  have hcY : (c+1)*190 ≤ Y*ε := (div_le_iff₀ he).mp h₁
  have hm : (1/Y^3)*(k:ℝ) ≤ ε/190 := by
    have hy : Y^2 ≤ Y^3 := pow_le_pow_right₀ hY (by decide)
    rw [one_div,inv_mul_le_iff₀ (by positivity : 0 < Y^3)]
    calc
      _ ≤ (c+1)*Y := hk'
      _ ≤ Y*ε/190*Y := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact (le_div_iff₀ (by norm_num : (0:ℝ) < 190)).mpr hcY
      _ = Y^2*(ε/190) := by ring
      _ ≤ _ := by gcongr
  have hz : z0Param x ^ k ≤ x^(ε/190) := by
    unfold z0Param
    rw [← Real.rpow_mul_natCast hx'.le]
    exact Real.rpow_le_rpow_of_exponent_le hx.le hm
  have hr : x^(ε/95) = (x^(ε/190))^2 := by
    rw [← Real.rpow_mul_natCast hx'.le]
    congr 1
    norm_num
    ring
  have hd : x^(ε/190) ≤ (⌊x^(ε/95)⌋₊:ℝ) := by
    have hv : (1:ℝ) ≤ x^(ε/95) := Real.one_le_rpow hx.le (by positivity)
    have hu := cubic_round hv
    have h' := mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ x^(ε/190))
    rw [← sq,← hr] at h'
    linarith
  refine ⟨k,cubic_primes edge (Real.one_le_rpow hx.le (by positivity)) (hz.trans hd),?_⟩
  rw [← Real.rpow_natCast (Real.log x) B,← Real.rpow_add hL,
    ← Real.log_le_log_iff (by positivity) (by positivity),Real.log_rpow hL,Real.log_pow]
  calc
    _ = c*Y*Real.log 2 := by unfold c Y; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hk hl.le

set_option maxHeartbeats 1200000 in
theorem cubic_calibrate (edge : Bool) {ε A c₁ c₂ : ℝ} (he : 0 < ε) (ha : 0 < A) (hc : 0 < c₁)
    (a : ℤ) (b : ℕ) :
    ∃ J : ℕ, 4 ≤ J ∧ ∀ G₀ : ℝ, ∀ᶠ x : ℝ in atTop,
      ∃ G T : ℝ, ∃ S D k : ℕ, G₀ ≤ G ∧ CubicCalibration edge x ε A c₁ c₂ G T a J b S D k := by
  let J := max 4 ⌈190/ε⌉₊
  have hJ : 190/ε ≤ (J:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  let δ := ε / (3420*((b:ℝ)+8))
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨C,hC,hτ⟩ := divisor_bound δ hd
  let B := cubicLogPower b
  have ht := (isLittleO_log_rpow_rpow_atTop A
    (show 0 < ε/1140 by positivity)).bound (by norm_num : (0:ℝ) < 1)
  have hu := (tendsto_rpow_atTop (show 0 < ε/95 by positivity))
  have hv := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  refine ⟨J,le_max_left _ _,fun G₀ => ?_⟩
  filter_upwards [eventually_ge_atTop (16:ℝ),hu.eventually (eventually_ge_atTop G₀),
    hu.eventually (eventually_ge_atTop (65536:ℝ)),
    hu.eventually (eventually_ge_atTop (a.natAbs:ℝ)),
    hu.eventually (eventually_ge_atTop (8/c₁)),hu.eventually (eventually_ge_atTop (16*c₂)),
    (tendsto_rpow_atTop hd).eventually (eventually_ge_atTop C),ht,
    hv.eventually (eventually_ge_atTop (1:ℝ)),
    hv.eventually (eventually_ge_atTop ((((A+B)/Real.log 2)+1)*190/ε)),
    (tendsto_rpow_atTop (show 0 < ε/190 by positivity)).eventually (eventually_ge_atTop 2),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1+Real.log 2))]
    with x hx hg₀ hg h₁ h₂ h₃ h₄ h₅ hl hl' hr hlog
  have hx' : 1 < x := by linarith
  have hx₀ : 0 < x := by linarith
  have hL := Real.log_pos hx'
  simp only [Real.norm_eq_abs,abs_of_pos (rpow_pos_of_pos hL _),
    abs_of_pos (rpow_pos_of_pos hx₀ _),one_mul] at h₅
  obtain ⟨k,hk,hk'⟩ := cubic_cut_steps edge (B:=B) he ha hx' hl hl' hr
  let G := x^(ε/95)
  let H := x^(ε/1140)
  let T := (x^δ)^3
  have he₁ : H^12 = G := by
    unfold G H
    rw [← Real.rpow_mul_natCast hx₀.le]
    congr 1
    norm_num
    ring
  have he₂ : T^(b+8) = H := by
    unfold T H
    rw [← pow_mul,← Real.rpow_mul_natCast hx₀.le]
    congr 1
    unfold δ
    push_cast
    field_simp
    ring
  have hH : 1 ≤ H := Real.one_le_rpow hx'.le (by positivity)
  have hT : 1 ≤ T := one_le_pow₀ (Real.one_le_rpow hx'.le hd.le)
  have hG : 1 ≤ G := by rw [← he₁]; exact one_le_pow₀ hH
  have hHG : H ≤ G := by rw [← he₁]; exact le_self_pow₀ hH (by decide)
  have hS := cubic_round (one_le_pow₀ hH (n:=4))
  refine ⟨G,T,⌊H^4⌋₊,⌊G⌋₊,k,hg₀,hx,hg,h₁,?_,h₃,rfl,?_,hk,
    Nat.floor_le (by positivity),?_,?_,hT,?_,?_,?_,?_,hk',hlog⟩
  · rw [mul_comm]
    exact (div_le_iff₀ hc).mp h₂
  · unfold G
    rw [← Real.rpow_mul_natCast hx₀.le,← Real.rpow_natCast x 2]
    apply Real.rpow_le_rpow_of_exponent_le hx'.le
    have he' := (div_le_iff₀ he).mp hJ
    push_cast
    linarith
  · exact Nat.le_floor (by simpa using (one_le_pow₀ hH (n:=4)))
  · apply (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity : 0 ≤ H^4)) 3).trans_eq
    rw [← pow_mul]
    exact he₁
  · exact (pow_le_pow_right₀ hT (Nat.le_add_right b 8)).trans (he₂.le.trans hHG)
  · intro n hn hn'
    apply (hτ n hn).trans
    apply (mul_le_mul h₄ (Real.rpow_le_rpow (Nat.cast_nonneg _) hn' hd.le)
      (by positivity) (by positivity)).trans_eq
    unfold T
    rw [← Real.rpow_natCast_mul hx₀.le,← Real.rpow_add hx₀,
      ← Real.rpow_mul_natCast hx₀.le]
    congr 1
    push_cast
    ring
  · rw [he₂]
    apply (mul_le_mul_of_nonneg_left h₅ (by positivity : 0 ≤ H)).trans
    rw [show x^(ε/1140) = H from rfl,← sq]
    exact (pow_le_pow_right₀ hH (by decide : 2 ≤ 4)).trans hS
  exact (h₅.trans hHG).trans (le_self_pow₀ hG (by decide))

def cubicLossConstant (b : ℕ) (c : ℝ) : ℝ :=
  (25+12*3^(cubicLogPower b))*(16*c)

theorem cubic_apply_loss {edge : Bool} {x ε A c₁ c₂ G T : ℝ} {a : ℤ} {J b S D k : ℕ}
    (hc : CubicCalibration edge x ε A c₁ c₂ G T a J b S D k)
    {N : ℕ} {V : ℝ} (hn : 0 < N) (he : (N:ℝ) = V)
    (hv : V ≤ 16*c₂*x) (hx : V ≤ x^2) :
    12*T^(b+8)*V/S + V/G^44 + cubicRoughLoss N k b ≤
      cubicLossConstant b c₂*x/(Real.log x)^A := by
  have hN : 0 < V := he ▸ (Nat.cast_pos.mpr hn : (0:ℝ) < N)
  have hx' : 1 < x := by linarith [hc.base]
  have hx₀ : 0 < x := by linarith
  have hL := Real.log_pos hx'
  have hG : 0 < G := by linarith [hc.big]
  have hS := hc.sp
  let L := (Real.log x)^A
  let B := cubicLogPower b
  have h₁ : 12*T^(b+8)*V/S*L ≤ 24*V := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have h := mul_le_mul_of_nonneg_left hc.small (by positivity : 0 ≤ 12*V)
    unfold L
    linarith only [h]
  have h₂ : V/G^44*L ≤ V := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left hc.large hN.le
  have hh : cubicLog (2*N) ≤ 3*Real.log x := by
    have ht : ((2*N:ℕ):ℝ) ≤ 2*x^2 := by
      rw [Nat.cast_mul,Nat.cast_ofNat,he]
      gcongr
    have hu := Real.log_le_log (by positivity) ht
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,Nat.cast_ofNat] at hu
    unfold cubicLog
    linarith only [hu,hc.logsize]
  have h₃ : cubicRoughLoss N k b*L ≤ 12*3^B*V := by
    have hpos := cubic_log_one (N:=2*N) (by positivity)
    change 12*(N:ℝ)*cubicLog (2*N)^B/2^k*L ≤ _
    rw [he,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have hL' : 0 < L := by unfold L; positivity
    calc
      _ ≤ 12*V*(3*Real.log x)^B*L := by gcongr
      _ = 12*3^B*V*(L*(Real.log x)^B) := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hc.steps (by positivity)
  apply (le_div_iff₀ (by positivity)).mpr
  rw [add_mul,add_mul]
  apply (add_le_add (add_le_add h₁ h₂) h₃).trans
  calc
    _ = (25+12*3^B)*V := by ring
    _ ≤ (25+12*3^B)*(16*c₂*x) := mul_le_mul_of_nonneg_left hv (by positivity)
    _ = _ := by unfold cubicLossConstant B; ring

structure CubicField (x ε c₁ c₂ Q R N₁ N₂ N₃ M : ℝ) : Prop where
  pos : 0 < ε
  eps : ε ≤ 1/1000
  low : 0 < c₁
  range : c₁ ≤ c₂
  base : 16 ≤ x
  q : 1/2 ≤ Q
  r : 1/2 ≤ R
  qr : x^(1/2-ε/2) ≤ Q*R
  seventh : Q^7*R^9 < x^4
  mix : Q^9*R < x^((32:ℝ)/7)
  top : Q*R < x^((11:ℝ)/21)
  bottom : x^ε ≤ N₃
  mid : N₃ ≤ N₂
  high : N₂ ≤ N₁
  width : N₁ ≤ x^(3/7+ε)
  m : 1/2 ≤ M
  min : c₁*x ≤ N₁*N₂*N₃*M
  max : N₁*N₂*N₃*M ≤ c₂*x
  cap : M < x^(1-20*ε)/(Q*R)^((15:ℝ)/8)

structure CubicWindows (N₁ N₂ N₃ : ℝ) (L₁ U₁ L₂ U₂ L₃ U₃ : ℕ) : Prop where
  l₁ : ⌊N₁⌋₊ ≤ L₁
  u₁ : U₁ ≤ ⌊2*N₁⌋₊
  l₂ : ⌊N₂⌋₊ ≤ L₂
  u₂ : U₂ ≤ ⌊2*N₂⌋₊
  l₃ : ⌊N₃⌋₊ ≤ L₃
  u₃ : U₃ ≤ ⌊2*N₃⌋₊

theorem cubic_dyad {Q : ℝ} (hQ : 1/2 ≤ Q) :
    Q ≤ (⌊2*Q⌋₊:ℝ) ∧ (⌊2*Q⌋₊:ℝ) ≤ 2*Q ∧ 0 < ⌊Q⌋₊+1 ∧
      ⌊Q⌋₊+1 ≤ ⌊2*Q⌋₊ ∧ ⌊2*Q⌋₊ ≤ 2*(⌊Q⌋₊+1) ∧ dyadicIoc Q ⊆ Icc (⌊Q⌋₊+1) ⌊2*Q⌋₊ := by
  have hq : 1 ≤ 2*Q := by linarith
  have hu := Nat.floor_le (show 0 ≤ 2*Q by linarith)
  refine ⟨by linarith [cubic_round hq],hu,by omega,?_,?_,?_⟩
  · by_cases h : 1 ≤ Q
    · apply Nat.le_floor
      push_cast
      linarith [Nat.floor_le (show 0 ≤ Q by linarith)]
    rw [Nat.floor_eq_zero.mpr (not_le.mp h),zero_add]
    exact Nat.le_floor (by simpa using hq)
  · apply (Nat.cast_le (α:=ℝ)).mp
    push_cast
    linarith [Nat.lt_floor_add_one Q]
  exact fun q h => mem_Icc.mpr ⟨(mem_Ioc.mp h).1,(mem_Ioc.mp h).2⟩

set_option maxRecDepth 4096 in
theorem cubic_integer_axis {G N : ℝ} {L U : ℕ}
    (hg : 65536 ≤ G) (hn : G^95 ≤ N) (hl : ⌊N⌋₊ ≤ L) (hu : U ≤ ⌊2*N⌋₊) (h : L ≤ U) :
    G^93 ≤ (L:ℝ) ∧ G^93 ≤ (U:ℝ) ∧ N ≤ 2*U ∧ (U:ℝ) ≤ 2*N := by
  have hg' : 1 ≤ G := by linarith
  have hN := (one_le_pow₀ hg').trans hn
  have hh : N ≤ 2*(L:ℝ) :=
    (cubic_round hN).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hl) (by norm_num))
  have hv : 2*G^93 ≤ G^95 := by
    rw [show (95:ℕ) = 2+93 from rfl,pow_add]
    have h₂ : (2:ℝ) ≤ G := (by norm_num : (2:ℝ) ≤ 65536).trans hg
    have hsq : (2:ℝ) ≤ G^2 := (by norm_num : (2:ℝ) ≤ 2^2).trans
      (pow_le_pow_left₀ (by norm_num) h₂ 2)
    exact mul_le_mul_of_nonneg_right hsq (pow_nonneg (zero_le_one.trans hg') 93)
  have h₁ := le_of_mul_le_mul_left (hv.trans (hn.trans hh)) (by norm_num : (0:ℝ) < 2)
  exact ⟨h₁,h₁.trans (Nat.cast_le.mpr h),
    hh.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (by norm_num)),
    (Nat.cast_le.mpr hu).trans (Nat.floor_le (by positivity))⟩

theorem cubic_integer_volume {G x c₁ c₂ M U V W i j k m : ℝ}
    (hg : 65536 ≤ G) (hx : 0 ≤ x) (hm : 0 ≤ M) (hi : 0 ≤ i) (hj : 0 ≤ j)
    (hk : 0 ≤ k) (_hu : 0 ≤ U) (hv : 0 ≤ V) (hw : 0 ≤ W)
    (ha : 8 ≤ c₁*G) (hm' : M ≤ m) (hu' : U ≤ 2*i) (hv' : V ≤ 2*j) (hw' : W ≤ 2*k)
    (hm'' : m ≤ 2*M) (hu'' : i ≤ 2*U) (hv'' : j ≤ 2*V) (hw'' : k ≤ 2*W)
    (h₀ : c₁*x ≤ U*V*W*M) (h₁ : U*V*W*M ≤ c₂*x) :
    x ≤ m*k*j*i*G ∧ m*k*j*i ≤ 16*c₂*x := by
  have hG : 1 ≤ G := by linarith
  have hm₀ := hm.trans hm'
  constructor
  · apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 8)
    calc
      _ ≤ c₁*G*x := mul_le_mul_of_nonneg_right ha hx
      _ = c₁*x*G := by ring
      _ ≤ (2*i)*(2*j)*(2*k)*m*G := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply h₀.trans
        gcongr
      _ = _ := by ring
  calc
    _ ≤ (2*M)*(2*W)*(2*V)*(2*U) := by gcongr
    _ = 16*(U*V*W*M) := by ring
    _ ≤ 16*(c₂*x) := mul_le_mul_of_nonneg_left h₁ (by norm_num)
    _ = _ := by ring

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4096 in
theorem cubic_integer_prices {G x ε Q R q r M m N i X : ℝ}
    (hg : 65536 ≤ G) (hx : 1 < x) (hG : G = x^(ε/95)) (hX : 0 ≤ X) (h : x ≤ X*G)
    (hQ : 0 ≤ Q) (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hq : 0 ≤ q) (hr : 0 ≤ r) (hm : 0 ≤ m)
    (hq' : q ≤ 2*Q) (hr' : r ≤ 2*R) (hm' : m ≤ 2*M) (hi : i ≤ 2*N)
    (hp : 1 ≤ Q*R)
    (h₁ : Q^7*R^9 < x^4) (h₂ : Q^9*R < x^((32:ℝ)/7))
    (h₃ : M < x^(1-20*ε)/(Q*R)^((15:ℝ)/8))
    (h₄ : N ≤ x^(3/7+ε)) :
    q^7*r^9 ≤ X^4*G^10 ∧ q^9*r ≤ X^((32:ℝ)/7)*G^10 ∧
      m*(q*r)^((15:ℝ)/8)*G^1804 ≤ X ∧ i ≤ X^((3:ℝ)/7)*G^100 := by
  have hg' : 1 ≤ G := by linarith
  have hx' : 0 < x := by linarith
  have hc : M*(Q*R)^((15:ℝ)/8)*G^1900 ≤ x := by
    apply (mul_le_mul_of_nonneg_right
      ((lt_div_iff₀ (by positivity)).mp h₃).le (by positivity : 0 ≤ G^1900)).trans_eq
    rw [hG,← Real.rpow_mul_natCast hx'.le,← Real.rpow_add hx']
    rw [show 1-20*ε+ε/95*(↑(1900:ℕ):ℝ) = 1 by push_cast; ring,Real.rpow_one]
  have hd : (q*r)^((15:ℝ)/8) ≤ 16*(Q*R)^((15:ℝ)/8) := by
    calc
      _ ≤ (4*(Q*R))^((15:ℝ)/8) := by
        apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
        exact (mul_le_mul hq' hr' hr (by positivity)).trans_eq (by ring)
      _ = (4:ℝ)^((15:ℝ)/8)*(Q*R)^((15:ℝ)/8) := Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4)
          (by norm_num : (15:ℝ)/8 ≤ ↑(2:ℕ))).trans_eq (by rw [Real.rpow_natCast]; norm_num))
          (by positivity)
  have hu {c : ℝ} {l : ℕ} (hp : 0 ≤ c) (hf : c ≤ l) : x^c ≤ X^c*G^l := by
    apply (Real.rpow_le_rpow hx'.le h hp).trans
    rw [Real.mul_rpow hX (by positivity)]
    exact mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow_of_exponent_le hg' hf).trans_eq (Real.rpow_natCast _ _))
      (by positivity)
  refine ⟨?_,?_,?_,?_⟩
  · calc
      _ ≤ (2*Q)^7*(2*R)^9 := by gcongr
      _ = 65536*(Q^7*R^9) := by ring
      _ ≤ G*(X*G)^4 := by
        exact mul_le_mul hg (h₁.le.trans (pow_le_pow_left₀ hx'.le h 4)) (by positivity)
          (by positivity)
      _ = X^4*G^5 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hg' (by decide : (5:ℕ) ≤ 10)) (pow_nonneg hX 4)
  · calc
      _ ≤ (2*Q)^9*(2*R) := by gcongr
      _ = 1024*(Q^9*R) := by ring
      _ ≤ G*(X^((32:ℝ)/7)*G^5) := mul_le_mul (by linarith) (h₂.le.trans
        (hu (l:=5) (by norm_num) (by norm_num))) (by positivity) (by positivity)
      _ = X^((32:ℝ)/7)*G^6 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hg' (by decide : (6:ℕ) ≤ 10)) (Real.rpow_nonneg hX _)
  · apply le_of_mul_le_mul_right _ (by positivity : 0 < G)
    calc
      _ ≤ 2*M*(16*(Q*R)^((15:ℝ)/8))*G^1804*G := by gcongr
      _ = M*(Q*R)^((15:ℝ)/8)*(32*G^1805) := by ring
      _ ≤ M*(Q*R)^((15:ℝ)/8)*G^1900 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [show (1900:ℕ) = 95+1805 from rfl,pow_add]
        exact mul_le_mul_of_nonneg_right
          ((by linarith : 32 ≤ G).trans (le_self_pow₀ hg' (by decide))) (by positivity)
      _ ≤ x := hc
      _ ≤ _ := h
  have hv : x^ε = G^95 := by
    rw [hG,← Real.rpow_mul_natCast hx'.le]
    congr 1
    push_cast
    ring
  calc
    i ≤ 2*x^(3/7+ε) := hi.trans (mul_le_mul_of_nonneg_left h₄ (by norm_num))
    _ = 2*(x^((3:ℝ)/7)*G^95) := by rw [Real.rpow_add hx',hv]
    _ ≤ G*(X^((3:ℝ)/7)*G^1*G^95) := by
      apply mul_le_mul (by linarith : 2 ≤ G) _ (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right (hu (l:=1) (by norm_num) (by norm_num)) (by positivity)
    _ = X^((3:ℝ)/7)*G^97 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hg' (by omega : (97:ℕ) ≤ 100)) (Real.rpow_nonneg hX _)

theorem cubic_axis_clearance {x ε G P X : ℝ}
    (hg : 65536 ≤ G) (hx : 1 < x) (hε : ε ≤ 1/1000)
    (hG : G = x^(ε/95)) (hX : x ≤ X*G)
    (hp : x^(1/2-ε/2) ≤ P) (hp' : P ≤ 4*x^((11:ℝ)/21)) :
    1 ≤ P ∧ P ≤ X ∧ 4*G*(2*x^(3/7+ε)) ≤ P := by
  have hg' : 1 ≤ G := by linarith
  have hx' : 0 < x := by linarith
  have h₁ : 1 ≤ P := (Real.one_le_rpow hx.le (by linarith : 0 ≤ 1/2-ε/2)).trans hp
  refine ⟨h₁,?_,?_⟩
  · apply le_of_mul_le_mul_right _ (by positivity : 0 < G)
    calc
      _ ≤ G*x^((11:ℝ)/21)*G := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact hp'.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      _ = x^(ε/95+11/21+ε/95) := by rw [hG,← Real.rpow_add hx',← Real.rpow_add hx']
      _ ≤ x := by
        exact (Real.rpow_le_rpow_of_exponent_le hx.le
          (by linarith : ε/95+11/21+ε/95 ≤ 1)).trans_eq (Real.rpow_one _)
      _ ≤ _ := hX
  calc
    _ = 8*G*x^(3/7+ε) := by ring
    _ ≤ G*G*x^(3/7+ε) := by gcongr; linarith
    _ = x^(ε/95+ε/95+(3/7+ε)) := by rw [hG,← Real.rpow_add hx',← Real.rpow_add hx']
    _ ≤ x^(1/2-ε/2) := Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)
    _ ≤ _ := hp

theorem cubic_integer_side {m i j k G P X : ℝ}
    (hg : 65536 ≤ G) (hm : 0 < m) (hi : 0 ≤ i) (hj : 0 ≤ j) (_hk : 0 ≤ k)
    (hp : 1 ≤ P) (hX : X = m*k*j*i) (h : m*P^((15:ℝ)/8)*G^1804 ≤ X)
    (hj' : j ≤ 4*i) (hk' : k ≤ 4*i) :
    G^306 ≤ k*j*i ∧ m*G^3 ≤ X ∧ X ≤ i^3*m*G^10 := by
  have hG : 1 ≤ G := by linarith
  have hp' : 1 ≤ P^((15:ℝ)/8) := Real.one_le_rpow hp (by norm_num)
  have hb : m*G^1804 ≤ X := (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right hm.le hp') (by positivity : 0 ≤ G^1804)).trans h
  refine ⟨?_,?_,?_⟩
  · apply (pow_le_pow_right₀ hG (by decide : 306 ≤ 1804)).trans
    apply le_of_mul_le_mul_left _ hm
    exact hb.trans_eq (by rw [hX]; ring)
  · exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hG (by decide : 3 ≤ 1804)) hm.le).trans hb
  calc
    X = m*k*j*i := hX
    _ ≤ m*(4*i)*(4*i)*i := by gcongr
    _ = i^3*m*16 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((by linarith : 16 ≤ G).trans (le_self_pow₀ hG (by decide))) (by positivity)

set_option maxRecDepth 4096 in
theorem cubic_axis_bottom {i j k G : ℝ} {a : ℤ}
    (hg : 65536 ≤ G) (ha : (a.natAbs:ℝ) ≤ G)
    (hi : G^93 ≤ i) (hj : G^93 ≤ j) (hk : G^93 ≤ k) :
    (a.natAbs:ℝ)*G^3 < k*j*i := by
  have hG : 1 < G := by linarith
  have h₁ : 0 < i := lt_of_lt_of_le (by positivity) hi
  have h₂ : 0 < j := lt_of_lt_of_le (by positivity) hj
  have h₃ : 0 < k := lt_of_lt_of_le (by positivity) hk
  calc
    _ ≤ G*G^3 := mul_le_mul_of_nonneg_right ha (by positivity)
    _ = G^4 := by ring
    _ < G^279 := pow_lt_pow_right₀ hG (by omega : (4:ℕ) < 279)
    _ = G^93*G^93*G^93 := by ring
    _ ≤ _ := by gcongr

def cubicCopy (edge : Bool) (a : ℤ) (x Q R M : ℝ) (α : ℕ → ℂ) (L₁ U₁ L₂ U₂ L₃ U₃ : ℕ) : ℝ :=
  ∑ q ∈ (dyadicIoc Q).filter (fun q => q.Coprime a.natAbs),
    ∑ r ∈ (dyadicIoc R).filter (fun r => r.Coprime a.natAbs),
      ‖tripleOpenDisc edge a (q*r) x M (Icc L₁ U₁) (Icc L₂ U₂) (Icc L₃ U₃) α‖

theorem cubic_copy_empty (edge : Bool) (a : ℤ) (x Q R M : ℝ) (α : ℕ → ℂ)
    (L₁ U₁ L₂ U₂ L₃ U₃ : ℕ) (h : ¬(L₁ ≤ U₁ ∧ L₂ ≤ U₂ ∧ L₃ ≤ U₃)) :
    cubicCopy edge a x Q R M α L₁ U₁ L₂ U₂ L₃ U₃ = 0 := by
  have he : U₁ < L₁ ∨ U₂ < L₂ ∨ U₃ < L₃ := by omega
  rcases he with h|h|h <;> simp [cubicCopy,tripleOpenDisc,Icc_eq_empty_of_lt h]

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 8192 in
theorem cubic_region_eventually (edge : Bool) (hb : CubicRoughBound)
    (a : ℤ) {ε A B c₁ c₂ : ℝ} (he : 0 < ε) (ha : 0 < A) (hB : 0 ≤ B) (hc : 0 < c₁) :
    ∀ᶠ x : ℝ in atTop, ∀ {Q R N₁ N₂ N₃ M : ℝ},
      CubicField x ε c₁ c₂ Q R N₁ N₂ N₃ M →
      ∀ {α : ℕ → ℂ}, DivisorBounded B α → ∀ {L₁ U₁ L₂ U₂ L₃ U₃ : ℕ},
        CubicWindows N₁ N₂ N₃ L₁ U₁ L₂ U₂ L₃ U₃ →
          cubicCopy edge a x Q R M α L₁ U₁ L₂ U₂ L₃ U₃ ≤
            cubicLossConstant ⌈B⌉₊ c₂*x/(Real.log x)^A := by
  obtain ⟨J,hj,h⟩ := cubic_calibrate edge (c₂:=c₂) he ha hc a ⌈B⌉₊
  obtain ⟨G₀,_,hpay⟩ := hb J hj
  filter_upwards [h G₀] with x hx
  obtain ⟨G,T,S,D,k,hg,c⟩ := hx
  intro Q R N₁ N₂ N₃ M H α hα L₁ U₁ L₂ U₂ L₃ U₃ W
  have hx : 1 < x := by linarith [H.base]
  have hx' : 0 < x := by linarith
  have hG : 1 ≤ G := by linarith [c.big]
  have hc₂ := hc.trans_le H.range
  by_cases h' : L₁ ≤ U₁ ∧ L₂ ≤ U₂ ∧ L₃ ≤ U₃
  swap
  · rw [cubic_copy_empty edge a x Q R M α L₁ U₁ L₂ U₂ L₃ U₃ h']
    have hL := Real.log_pos hx
    unfold cubicLossConstant
    positivity
  obtain ⟨hl₁,hl₂,hl₃⟩ := h'
  have hpow : G^95 = x^ε := by
    rw [c.price,← Real.rpow_mul_natCast hx'.le]
    congr 1
    push_cast
    ring
  have hN := hpow.le.trans H.bottom
  have hN' := hN.trans H.mid
  have hN'' := hN'.trans H.high
  obtain ⟨hL₁,hU₁,hn₁,hu₁⟩ := cubic_integer_axis c.big hN'' W.l₁ W.u₁ hl₁
  obtain ⟨hL₂,hU₂,hn₂,hu₂⟩ := cubic_integer_axis c.big hN' W.l₂ W.u₂ hl₂
  obtain ⟨hL₃,hU₃,hn₃,hu₃⟩ := cubic_integer_axis c.big hN W.l₃ W.u₃ hl₃
  obtain ⟨hq,hq',hq₀,hq₁,hq₂,hq₃⟩ := cubic_dyad H.q
  obtain ⟨hr,hr',hr₀,hr₁,hr₂,hr₃⟩ := cubic_dyad H.r
  obtain ⟨hm,hm',hm₀,hm₁,_,hm₃⟩ := cubic_dyad H.m
  let q := ⌊2*Q⌋₊
  let r := ⌊2*R⌋₊
  let m := ⌊2*M⌋₊
  let N := m*U₃*U₂*U₁
  let X := (m:ℝ)*U₃*U₂*U₁
  have hQ : 0 < Q := by linarith [H.q]
  have hR : 0 < R := by linarith [H.r]
  have hM : 0 < M := by linarith [H.m]
  have hmz : 0 < m := hm₀.trans_le hm₁
  have hp₃ : 0 < N₃ := (by positivity : 0 < G^95).trans_le hN
  have hp₂ := hp₃.trans_le H.mid
  have hp₁ := hp₂.trans_le H.high
  have hX : (N:ℝ) = X := by unfold N X; push_cast; rfl
  have hX' : 0 ≤ X := by unfold X; positivity
  obtain ⟨hx₁,hx₂⟩ := cubic_integer_volume c.big hx'.le hM.le
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hp₁.le hp₂.le hp₃.le
    c.lo hm hn₁ hn₂ hn₃ hm' hu₁ hu₂ hu₃ H.min H.max
  have hmax : X ≤ x^2 := by
    apply hx₂.trans
    rw [sq]
    apply mul_le_mul_of_nonneg_right _ hx'.le
    apply c.hi.trans
    rw [c.price]
    exact (Real.rpow_le_rpow_of_exponent_le hx.le
      (by linarith [H.eps] : ε/95 ≤ 1)).trans_eq (Real.rpow_one _)
  have hp : 1 ≤ Q*R := (Real.one_le_rpow hx.le
    (by linarith [H.eps] : 0 ≤ 1/2-ε/2)).trans H.qr
  have hp' : Q*R ≤ (q:ℝ)*r := mul_le_mul hq hr hR.le (Nat.cast_nonneg _)
  have hp'' : (q:ℝ)*r ≤ 4*x^((11:ℝ)/21) := by
    apply (mul_le_mul hq' hr' (Nat.cast_nonneg _) (by positivity)).trans
    rw [show 2*Q*(2*R) = 4*(Q*R) by ring]
    exact mul_le_mul_of_nonneg_left H.top.le (by norm_num)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := cubic_integer_prices c.big hx c.price hX' hx₁
    hQ.le hR.le hM.le (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    hq' hr' hm' hu₁ hp H.seventh H.mix H.cap H.width
  obtain ⟨hpos,hpn,hpN⟩ := cubic_axis_clearance c.big hx H.eps c.price hx₁
    (H.qr.trans hp') hp''
  obtain ⟨hvol,hms,h₅⟩ := cubic_integer_side c.big (Nat.cast_pos.mpr hmz)
    (Nat.cast_nonneg U₁) (Nat.cast_nonneg U₂) (Nat.cast_nonneg U₃) hpos
    (show X = (m:ℝ)*U₃*U₂*U₁ from rfl) h₃
    (by linarith [H.high]) (by linarith [H.mid,H.high])

  have hclear {i : ℕ} (hi : (i:ℝ) ≤ 2*N₁) : 4*S^3*i ≤ q*r := by
    have hh : 4*(S:ℝ)^3*i ≤ (q:ℝ)*r := by
      apply le_trans _ hpN
      have hi' := hi.trans (mul_le_mul_of_nonneg_left H.width (by norm_num))
      exact mul_le_mul (mul_le_mul_of_nonneg_left c.sq (by norm_num)) hi'
        (Nat.cast_nonneg _) (by positivity)
    exact_mod_cast hh
  have hqp : q*r ≤ N := by
    have hh : (q:ℝ)*r ≤ N := hpn.trans_eq hX.symm
    exact_mod_cast hh
  have hstable : ((q*r:ℕ):ℝ) ≤ G^J := by
    rw [Nat.cast_mul]
    exact hpn.trans (hmax.trans c.stable)
  have ha' : (a.natAbs:ℝ) ≤ G^J :=
    c.abs.trans (le_self_pow₀ hG (by omega))
  have hτ : ∀ n ∈ Icc 1 N, cubicTau n ≤ T := by
    intro n hn
    obtain ⟨hn',hu⟩ := mem_Icc.mp hn
    exact c.tau _ hn' ((Nat.cast_le.mpr hu).trans (hX.le.trans hmax))
  have hlo := cubic_axis_bottom c.big c.abs hL₁ hL₂ hL₃
  let Qs := (dyadicIoc Q).filter fun n => n.Coprime a.natAbs
  let Rs := (dyadicIoc R).filter fun n => n.Coprime a.natAbs
  have hqs : Qs ⊆ Icc (⌊Q⌋₊+1) q := (filter_subset _ _).trans hq₃
  have hrs : Rs ⊆ Icc (⌊R⌋₊+1) r := (filter_subset _ _).trans hr₃
  have hms' : dyadicIoc M ⊆ Icc 1 m := by
    intro n hn
    exact mem_Icc.mpr ⟨(Nat.zero_le _).trans_lt (mem_Ioc.mp hn).1,(mem_Ioc.mp hn).2⟩
  have hα' : ∀ n ∈ dyadicIoc M, ‖α n‖ ≤ cubicTau n^⌈B⌉₊ := by
    intro n hn
    have h₁ := (mem_Icc.mp (hms' hn)).1
    exact (hα n h₁).trans (divisors_rpow_le_pow_ceil h₁ hB)
  have hcop : ∀ u ∈ Qs, ∀ v ∈ Rs, a.natAbs.Coprime (u*v) :=
    fun _ hu _ hv => ((mem_filter.mp hu).2.mul_left (mem_filter.mp hv).2).symm
  have hn : 0 < N := (Nat.mul_pos (hq₀.trans_le hq₁) (hr₀.trans_le hr₁)).trans_le hqp
  have hh := hpay hg hq₀ hq₁ hq₂ hr₀ hr₁ hr₂ hmz hqs hrs hms' hα' hcop
    c.sp c.sq c.sieve c.cut hlo hstable (hms.trans (hmax.trans c.stable)) ha' hU₃ hU₂ hU₁
    (hclear (i:=U₃) (by linarith [H.mid,H.high]))
    (hclear (i:=U₂) (by linarith [H.high])) (hclear hu₁)
    hvol hqp c.one c.coeff hτ h₁ h₂ h₃ h₄ h₅
  unfold cubicCopy
  simp_rw [cubic_interface]
  exact hh.trans (cubic_apply_loss c hn hX hx₂ hmax)

theorem cubic_short_vec {ι : Type} {s : Finset ι} {F : ι → ℂ} {U C : ℝ}
    (hC : 0 ≤ C) (hU : (s.card:ℝ) ≤ U) (h : ∀ i ∈ s, ‖F i‖ ≤ C) :
    ‖∑ i ∈ s, F i‖ ≤ U*C := by
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum h).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hU hC

theorem cubic_atom_two (a : ℤ) {q : ℕ} (hq : 0 < q) (n : ℕ) : ‖apWeightC a q n‖ ≤ 2 := by
  rw [cubic_atom_interface,cubicAtom,show (2:ℝ) = 1+1 by norm_num]
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · split <;> simp
  split
  · rw [norm_inv,Complex.norm_natCast]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ q.totient from
      Nat.totient_pos.mpr hq))
  simp

theorem cubic_short_box (edge : Bool) {Y N : ℝ} {L U : ℕ} (x : ℝ) (hn : 0 < N) (h : N ≤ Y)
    (hu : U ≤ ⌊2*N⌋₊) :
    (((Icc L U).filter (cubicOpen edge (z0Param x))).card:ℝ) ≤ 2*Y+1 := by
  have hh : ((Icc L U).card:ℝ) ≤ ((U+1:ℕ):ℝ) := Nat.cast_le.mpr (by
    rw [Nat.card_Icc]
    omega)
  apply (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans (hh.trans ?_)
  rw [Nat.cast_add,Nat.cast_one]
  have hu' := (Nat.cast_le.mpr hu).trans (Nat.floor_le (by positivity : 0 ≤ 2*N))
  linarith

theorem cubic_short_q {Y Q : ℝ} (hq : 0 ≤ Q) (h : 2*Q ≤ Y) :
    ((dyadicIoc Q).card:ℝ) ≤ Y := by
  have hh : (dyadicIoc Q).card ≤ ⌊2*Q⌋₊ := by
    rw [dyadicIoc,Nat.card_Ioc]
    omega
  exact (Nat.cast_le.mpr hh).trans ((Nat.floor_le (by positivity)).trans h)

def cubicShortPay (Y B : ℝ) : ℝ :=
  (4*Y)*(4*Y*((2*Y)*((2*Y)^B*((2*Y+1)*((2*Y+1)*((2*Y+1)*2))))))

set_option maxHeartbeats 1800000 in
theorem cubic_compact (edge : Bool) {x Y ε B c₁ c₂ Q R N₁ N₂ N₃ M : ℝ}
    (a : ℤ) {α : ℕ → ℂ} {L₁ U₁ L₂ U₂ L₃ U₃ : ℕ}
    (h : CubicField x ε c₁ c₂ Q R N₁ N₂ N₃ M) (hy : x ≤ Y)
    (hB : 0 ≤ B) (hα : DivisorBounded B α) (w : CubicWindows N₁ N₂ N₃ L₁ U₁ L₂ U₂ L₃ U₃) :
    cubicCopy edge a x Q R M α L₁ U₁ L₂ U₂ L₃ U₃ ≤ cubicShortPay Y B := by
  have hx : 1 < x := by linarith [h.base]
  have hx' : 0 < x := by linarith
  have hY := hx'.trans_le hy
  have hQ : 0 < Q := by linarith [h.q]
  have hR : 0 < R := by linarith [h.r]
  have hM : 0 < M := by linarith [h.m]
  have hP : 1 ≤ Q*R := (Real.one_le_rpow hx.le
    (by linarith [h.eps] : 0 ≤ 1/2-ε/2)).trans h.qr
  have he {c : ℝ} (hc : c ≤ 1) : x^c ≤ Y :=
    ((Real.rpow_le_rpow_of_exponent_le hx.le hc).trans_eq (Real.rpow_one _)).trans hy
  have hp := h.top.le.trans (he (by norm_num))
  have hq' : 2*Q ≤ 4*Y := by nlinarith only [hp,hQ,h.r]
  have hr' : 2*R ≤ 4*Y := by nlinarith only [hp,hR,h.q]
  have hm' : M ≤ Y :=
    (le_mul_of_one_le_right hM.le (Real.one_le_rpow hP (by norm_num :
      (0:ℝ) ≤ 15/8))).trans (((lt_div_iff₀ (by positivity)).mp h.cap).le.trans
        (he (by linarith [h.pos])))
  have hn₁ := h.width.trans (he (by linarith [h.eps]))
  have hn₂ := h.high.trans hn₁
  have hn₃ := h.mid.trans hn₂
  have h₃ : 0 < N₃ := (by positivity : 0 < x^ε).trans_le h.bottom
  have h₂ := h₃.trans_le h.mid
  have h₁ := h₂.trans_le h.high
  have hq := (Nat.cast_le.mpr (card_le_card (filter_subset
    (fun q => Nat.Coprime q a.natAbs) (dyadicIoc Q)))).trans (cubic_short_q hQ.le hq')
  have hr := (Nat.cast_le.mpr (card_le_card (filter_subset
    (fun r => Nat.Coprime r a.natAbs) (dyadicIoc R)))).trans (cubic_short_q hR.le hr')
  unfold cubicCopy cubicShortPay
  apply le_trans _ (mul_le_mul_of_nonneg_right hq (by positivity))
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun q hq₁ => ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right hr (by positivity))
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun r hr₁ => ?_
  have hq₀ : 0 < q := (Nat.zero_le _).trans_lt (mem_Ioc.mp (mem_filter.mp hq₁).1).1
  have hr₀ : 0 < r := (Nat.zero_le _).trans_lt (mem_Ioc.mp (mem_filter.mp hr₁).1).1
  unfold tripleOpenDisc
  refine cubic_short_vec (by positivity) (cubic_short_q hM.le (by linarith)) fun m hm => ?_
  have hm'₀ : 0 < m := (Nat.zero_le _).trans_lt (mem_Ioc.mp hm).1
  have hm'₁ := (Nat.cast_le.mpr ((Nat.card_divisors_le_self m).trans
    (mem_Ioc.mp hm).2)).trans (Nat.floor_le (by positivity : 0 ≤ 2*M))
  have hh := (hα m hm'₀).trans
    (Real.rpow_le_rpow (Nat.cast_nonneg _) (hm'₁.trans
      (mul_le_mul_of_nonneg_left hm' (by norm_num))) hB)
  rw [norm_mul]
  apply mul_le_mul hh _ (norm_nonneg _) (by positivity)
  refine cubic_short_vec (by positivity) (cubic_short_box edge x h₁ hn₁ w.u₁) fun _ _ => ?_
  refine cubic_short_vec (by positivity) (cubic_short_box edge x h₂ hn₂ w.u₂) fun _ _ => ?_
  refine cubic_short_vec (by positivity) (cubic_short_box edge x h₃ hn₃ w.u₃) fun _ _ => ?_
  exact cubic_atom_two _ (Nat.mul_pos hq₀ hr₀) _

theorem cubic_triple_any_edge (edge : Bool) (hb : CubicRoughBound) : PropTripleBy edge := by
  intro a _ ε A B c₁ c₂ he he' ha hB hc hc'
  obtain ⟨Y₀,h₀⟩ := eventually_atTop.mp
    (cubic_region_eventually edge (c₂:=c₂) hb a he ha hB hc)
  let Y := max 16 Y₀
  have hY : 1 < Y := lt_of_lt_of_le (by norm_num : (1:ℝ) < 16) (le_max_left _ _)
  have hY' : 0 < Y := by linarith
  have hL := Real.log_pos hY
  have hc₂ := hc.trans_le hc'
  let C := cubicLossConstant ⌈B⌉₊ c₂
  let K := cubicShortPay Y B
  have hK : 0 < K := by unfold K cubicShortPay; positivity
  have hC : 0 < C := by unfold C cubicLossConstant; positivity
  refine ⟨max C (K*(Real.log Y)^A),lt_of_lt_of_le hC (le_max_left _ _),?_⟩
  intro x Q R N₁ N₂ N₃ M hx hq hr hp h₁ h₂ h₃ hn₃ hn₂ hn₁ hN hm hu hv hw
    α hα L₁ U₁ L₂ U₂ L₃ U₃ hl₁ hu₁ hl₂ hu₂ hl₃ hu₃
  have hfield : CubicField x ε c₁ c₂ Q R N₁ N₂ N₃ M :=
    ⟨he,he',hc,hc',hx,hq,hr,hp,h₁,h₂,h₃,hn₃,hn₂,hn₁,hN,hm,hu,hv,hw⟩
  have hwin : CubicWindows N₁ N₂ N₃ L₁ U₁ L₂ U₂ L₃ U₃ :=
    ⟨hl₁,hu₁,hl₂,hu₂,hl₃,hu₃⟩
  have hx' : 1 < x := by linarith
  have hx'' : 0 < x := by linarith
  have hlog := Real.log_pos hx'
  rcases le_total Y x with h|h
  · apply (h₀ x ((le_max_right _ _).trans h) hfield hα hwin).trans
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hx''.le) (by positivity)
  apply (cubic_compact edge a hfield h hB hα hwin).trans
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ K*(Real.log Y)^A := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hlog.le (Real.log_le_log hx'' h) ha.le) hK.le
    _ ≤ max C (K*(Real.log Y)^A) := le_max_right _ _
    _ ≤ _ := le_mul_of_one_le_right (by positivity) hx'.le

theorem cubic_triple_divisor_of_rough (hb : CubicRoughBound) : PropTripleDivisorHyp :=
  cubic_triple_any_edge false hb

theorem cubic_triple_divisor_of_prime (hp : cubicPrimePoint) (ht : cubicPrimeTwist) :
    PropTripleDivisorHyp :=
  cubic_triple_divisor_of_rough
    (cubic_rough_of_sift (cubic_sift_of_dyadic (cubic_dyadic_of_prime hp ht)))

end
end MaynardReduction.TripleDispersion
