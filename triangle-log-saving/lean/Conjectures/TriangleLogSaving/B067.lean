import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Finset Filter

private def bSet : Finset ℕ := {2,3,6}

private def bCount (n : ℕ) : ℕ :=
  (if n = 1 then 1 else 0) + ∑ p ∈ bSet, if p ∣ n then 1 else 0

private theorem bSet_mem {p : ℕ} (hp : p ∈ bSet) : 2 ≤ p ∧ p ≤ 6 := by
  simp only [bSet, mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl | rfl <;> decide

private theorem bCount_one : bCount 1 = 1 := by norm_num [bCount, bSet]

private theorem bCount_fin (n M : ℕ) (hn : 2 ≤ n) (hM : 6 ≤ M) :
    bCount n = (Finset.univ.filter (fun a : Fin (M+1) => a.1 ∈ bSet ∧ a.1 ∣ n)).card := by
  let U := Finset.univ.filter (fun a : Fin (M+1) => a.1 ∈ bSet ∧ a.1 ∣ n)
  have him : U.image Fin.val = bSet.filter (fun p => p ∣ n) := by
    ext p
    simp only [U, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ha
    · intro hp
      exact ⟨⟨p, by have := (bSet_mem hp.1).2; omega⟩, hp, rfl⟩
  change bCount n = U.card
  rw [← card_image_of_injective U Fin.val_injective, him]
  rw [bCount, ite_eq_right (by omega), zero_add, ← sum_filter]
  simp

private theorem bDiv_sum (p n : ℕ) :
    (∑ i ∈ Icc 1 n, if p ∣ i then 1 else (0:ℕ)) = n/p := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one,
    show Icc 1 n = Ioc 0 n by ext i; simp only [mem_Icc, mem_Ioc]; omega]
  exact Nat.Ioc_filter_dvd_card_eq_div _ _

private theorem bCount_sum (n : ℕ) (hn : 1 ≤ n) :
    |((∑ i ∈ Icc 1 n, bCount i : ℕ) : ℝ) - (n : ℝ)| ≤ 1 := by
  have he : (∑ i ∈ Icc 1 n, bCount i) = 1 + (n/2 + (n/3 + n/6)) := by
    unfold bCount
    rw [sum_add_distrib, sum_comm]
    simp only [bDiv_sum, sum_ite_eq', mem_Icc, le_refl, hn, and_self, ite_true]
    norm_num [bSet]
  have hlo : n ≤ 1 + (n/2 + (n/3 + n/6)) + 1 := by omega
  have hhi : 1 + (n/2 + (n/3 + n/6)) ≤ n + 1 := by omega
  rw [abs_le, he]
  constructor
  · exact_mod_cast (show (-1:ℤ) ≤ ((1 + (n/2 + (n/3 + n/6)) : ℕ) : ℤ) - (n:ℤ) by omega)
  · exact_mod_cast (show ((1 + (n/2 + (n/3 + n/6)) : ℕ) : ℤ) - (n:ℤ) ≤ 1 by omega)

private noncomputable def bLam (n : ℕ) : ℝ :=
    ∑ p ∈ bSet, ∑ k ∈ Icc 1 n, if p^k = n then Real.log (p:ℝ) else 0

private theorem bLam_nonneg (n : ℕ) : 0 ≤ bLam n := by
  apply sum_nonneg
  intro p hp
  apply sum_nonneg
  intro k _
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by have := (bSet_mem hp).1; omega)
  split_ifs <;> positivity

private theorem bBase_bound {p n : ℕ} (hp : 2 ≤ p) (hn : 1 ≤ n) :
    (∑ a ∈ Icc 1 n, ∑ k ∈ Icc 1 a, if p^k = a then Real.log (p:ℝ) else 0) ≤ Real.log (n:ℝ) := by
  have hpr : (1:ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hpr
  have hsum :
      (∑ a ∈ Icc 1 n, ∑ k ∈ Icc 1 a, if p^k = a then Real.log (p:ℝ) else 0)
      ≤ ∑ a ∈ Icc 1 n, ∑ k ∈ Icc 1 n, if p^k = a then Real.log (p:ℝ) else 0 := by
    apply sum_le_sum
    intro a ha
    apply sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (mem_Icc.mp ha).2)
    intro k _ _
    split_ifs <;> positivity
  refine hsum.trans ?_
  rw [sum_comm]
  simp_rw [sum_ite_eq]
  rw [← sum_filter]
  have hs : ((Icc 1 n).filter (fun k => p^k ∈ Icc 1 n)) ⊆ Icc 1 (Nat.log p n) := by
    intro k hk
    refine mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hk).1).1, ?_⟩
    exact Nat.le_log_of_pow_le (by omega) (mem_Icc.mp (mem_filter.mp hk).2).2
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => hlog)).trans ?_
  simp only [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self p (by omega : n ≠ 0))

private theorem bLam_sum {n : ℕ} (hn : 1 ≤ n) :
    (∑ a ∈ Icc 1 n, bLam a) ≤ 3*Real.log (n:ℝ) := by
  unfold bLam
  rw [sum_comm]
  exact (sum_le_sum (fun p hp => bBase_bound (bSet_mem hp).1 hn)).trans_eq (by norm_num [bSet])

private noncomputable def bTri (N : ℕ) (f g : ℕ → ℝ) : ℝ :=
  ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N-a), f a * g b

private noncomputable def bW (N : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ a ∈ Icc 1 N, f a * ((N-a : ℕ):ℝ)

private theorem bTri_swap (N : ℕ) (f g : ℕ → ℝ) : bTri N f g = bTri N g f := by
  have h (u v : ℕ → ℝ) :
      bTri N u v = ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, if a+b≤N then u a*v b else 0 := by
    apply sum_congr rfl
    intro a ha
    rw [← sum_filter, show Icc 1 (N-a) = (Icc 1 N).filter (fun b => a+b≤N) by
      ext b
      have := (mem_Icc.mp ha).2
      simp only [mem_filter, mem_Icc]
      omega]
  rw [h, h, sum_comm]
  simp only [add_comm, mul_comm]

private theorem bTri_one (N : ℕ) (f : ℕ → ℝ) : bTri N f (fun _ => 1) = bW N f := by
  simp [bTri, bW, Nat.card_Icc, mul_comm]

private theorem bTri_shift (N : ℕ) (f : ℕ → ℝ) :
    bTri N (fun a => f a-1) (fun a => f a-1)
      = bTri N f f - 2*bW N f + bTri N (fun _=>1) (fun _=>1) := by
  have h (a b : ℕ) : (f a - 1)*(f b - 1) = f a*f b - f a*1 - 1*f b + 1*1 := by ring
  have hh :
      bTri N (fun a => f a-1) (fun a => f a-1) =
        bTri N f f - bTri N f (fun _=>1) - bTri N (fun _=>1) f + bTri N (fun _=>1) (fun _=>1) := by
    unfold bTri
    simp_rw [h, sum_add_distrib, sum_sub_distrib]
  rw [hh, bTri_swap N (fun _=>1) f, bTri_one]
  ring

private theorem bPsi (n : ℕ) :
    (∑ a ∈ Icc 1 n, ArithmeticFunction.vonMangoldt a) = Chebyshev.psi n := by
  rw [Chebyshev.psi]
  simp [show Icc 1 n = Ioc 0 n by ext i; simp only [mem_Icc, mem_Ioc]; omega]

private theorem bLog_four : Real.log (4:ℝ) ≤ 3/2 := by
  rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
  norm_num
  linarith [Real.log_two_lt_d9]

private theorem bPsi_sharp : ∃ D : ℝ, 0 ≤ D ∧ ∀ x : ℝ, 0 ≤ x →
    Chebyshev.psi x ≤ (7/4 : ℝ)*x + D := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨C^2, sq_nonneg _, fun x hx => ?_⟩
  have ht : Chebyshev.theta x ≤ (3/2 : ℝ)*x :=
    (Chebyshev.theta_le_log4_mul_x hx).trans (mul_le_mul_of_nonneg_right bLog_four hx)
  nlinarith [hC x, Real.sq_sqrt hx, sq_nonneg (Real.sqrt x/2-C)]

private theorem bPsi_crude (x : ℝ) (hx : 0 ≤ x) : Chebyshev.psi x ≤ 6*x :=
  (Chebyshev.psi_le_const_mul_self hx).trans
    (mul_le_mul_of_nonneg_right (by linarith [bLog_four]) hx)

private theorem bMangoldt_nonneg (n : ℕ) : 0 ≤ ArithmeticFunction.vonMangoldt n :=
  ArithmeticFunction.vonMangoldt_nonneg

private theorem bW_lower (k : ℕ) (hk : 7 ≤ k) :
    ((2*k : ℕ) : ℝ)^2/8 ≤ bW (2*k) ArithmeticFunction.vonMangoldt := by
  have hp : (1/2 : ℝ) * k ≤ Chebyshev.psi k := by
    rw [mul_comm (1/2 : ℝ)]
    refine (mul_le_mul_of_nonneg_left (show (1/2 : ℝ) ≤ Real.log 2 by linarith [Real.log_two_gt_d9])
       (Nat.cast_nonneg k)).trans ?_
    exact Chebyshev.psi_ge_of_seven_le hk
  have hw₁ :
      (k:ℝ) * Chebyshev.psi k ≤ ∑ a ∈ Icc 1 k, ArithmeticFunction.vonMangoldt a * ((2*k-a : ℕ):ℝ) := by
    rw [← bPsi, Finset.mul_sum]
    apply sum_le_sum
    intro a ha
    rw [mul_comm (k:ℝ)]
    exact mul_le_mul_of_nonneg_left
      (by exact_mod_cast (show k ≤ 2*k-a by have := (mem_Icc.mp ha).2; omega)) (bMangoldt_nonneg a)
  calc
    _ ≤ (k:ℝ)*Chebyshev.psi k := by
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg k)]
    _ ≤ _ := hw₁.trans (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (by omega))
      (fun a _ _ => mul_nonneg (bMangoldt_nonneg a) (Nat.cast_nonneg _)))

private theorem bW_small {N : ℕ} (hN : 1 ≤ N) :
    bW N bLam ≤ 3 * (N:ℝ) * Real.log N := by
  unfold bW
  calc
    _ ≤ ∑ a ∈ Icc 1 N, bLam a * (N:ℝ) :=
      sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le N a) (bLam_nonneg a))
    _ = (N:ℝ) * ∑ a ∈ Icc 1 N, bLam a := by rw [← Finset.sum_mul, mul_comm]
    _ ≤ _ := by
      have := mul_le_mul_of_nonneg_left (bLam_sum hN) (Nat.cast_nonneg N)
      linarith only [this]

private theorem bTri_upper (N : ℕ) (D : ℝ)
    (hD : ∀ x : ℝ, 0 ≤ x → Chebyshev.psi x ≤ (7/4 : ℝ)*x+D) :
    bTri N ArithmeticFunction.vonMangoldt ArithmeticFunction.vonMangoldt
      ≤ (7/4 : ℝ)*bW N ArithmeticFunction.vonMangoldt+D*Chebyshev.psi N := by
  unfold bTri
  simp_rw [← Finset.mul_sum, bPsi]
  calc
    _ ≤ ∑ a ∈ Icc 1 N, ArithmeticFunction.vonMangoldt a * ((7/4 : ℝ)*((N-a : ℕ):ℝ)+D) :=
      sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hD (↑(N-a) : ℝ) (Nat.cast_nonneg _))
        (bMangoldt_nonneg a))
    _ = _ := by
      simp_rw [mul_add, sum_add_distrib, bW, ← bPsi, Finset.mul_sum, mul_left_comm (7/4 : ℝ)]
      simp_rw [mul_comm D]

private theorem bTri_large :
    ∃ K : ℕ, 7 ≤ K ∧ ∀ k : ℕ, K ≤ k →
      (((2*k : ℕ) : ℝ)^2 / 64) ≤
        bTri (2*k) (fun a => bLam a-1) (fun a => bLam a-1) -
        bTri (2*k) (fun a => ArithmeticFunction.vonMangoldt a-1)
          (fun a => ArithmeticFunction.vonMangoldt a-1) := by
  obtain ⟨D, hD0, hD⟩ := bPsi_sharp
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp
    (Real.isLittleO_log_id_atTop.bound (by norm_num : (0:ℝ) < 1/768))
  let K : ℕ := max 7 ⌈max T (768 * D)⌉₊
  refine ⟨K, le_max_left _ _, ?_⟩
  intro k hk
  let N := 2*k
  have hk7 : 7 ≤ k := (le_max_left _ _ : 7 ≤ K).trans hk
  have hN : 1 ≤ N := by dsimp [N]; omega
  have hNr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hNT : max T (768 * D) ≤ N := by
    refine (Nat.le_ceil _).trans ?_
    exact_mod_cast ((le_max_right _ _ : ⌈max T (768 * D)⌉₊ ≤ K).trans (hk.trans (by dsimp [N]; omega)))
  have hN768 : D ≤ (N:ℝ)/768 := by linarith [le_max_right T (768 * D) |>.trans hNT]
  have hl := hT (N:ℝ) ((le_max_left T (768*D)).trans hNT)
  have hlog : Real.log (N:ℝ) ≤ (N:ℝ)/768 := by
    simp only [Real.norm_eq_abs, id_eq, abs_of_nonneg hNr] at hl
    linarith [le_abs_self (Real.log (N:ℝ))]
  have hGL : 0 ≤ bTri N bLam bLam := by
    apply sum_nonneg
    intro a _
    exact sum_nonneg (fun b _ => mul_nonneg (bLam_nonneg a) (bLam_nonneg b))
  have hG0 : bTri N ArithmeticFunction.vonMangoldt ArithmeticFunction.vonMangoldt
      ≤ (7/4 : ℝ)* bW N ArithmeticFunction.vonMangoldt + 6*D*(N:ℝ) := by
    have h := bTri_upper N D hD
    have hh := mul_le_mul_of_nonneg_left (bPsi_crude N hNr) hD0
    linarith
  have hW0 : (N:ℝ)^2/8 ≤ bW N ArithmeticFunction.vonMangoldt := bW_lower k hk7
  have hWL := bW_small hN
  have hlogD : 6*(Real.log (N:ℝ)) + 6*D ≤ (N:ℝ)/64 := by linarith
  have hx := mul_le_mul_of_nonneg_right hlogD hNr
  change (N:ℝ)^2/64 ≤ _
  rw [bTri_shift, bTri_shift]
  nlinarith

private theorem bLog_sq {x : ℝ} (hx : 1 ≤ x) :
    (Real.log x)^2 ≤ 16 * Real.sqrt x := by
  have hlog := Real.log_le_rpow_div (show 0 ≤ x by linarith) (by norm_num : (0:ℝ) < 1/4)
  have hlog0 := Real.log_nonneg hx
  have hs := pow_le_pow_left₀ hlog0 hlog 2
  rw [show x ^ (1/4:ℝ) / (1/4:ℝ) = 4*x^(1/4:ℝ) by ring, mul_pow] at hs
  have hpow : (x^(1/4:ℝ))^2 = Real.sqrt x := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ x)]
    norm_num
  simpa only [hpow, show (4:ℝ)^2 = 16 by norm_num] using hs

-- The frozen finite test counts divisors from a finite set. The bases need
-- not be distinct primes; their reciprocal sum is one in this construction.
theorem Conjectures.TriangleLogSaving.B067 : (∃ (θ C : ℝ) (N : ℕ → ℕ) (T r : ℕ → ℝ),
  0 < θ ∧ θ < 1 / 4 ∧ 1 ≤ C ∧
  StrictMono N ∧ (∀ j, 3 ≤ N j) ∧
  (∀ j : ℕ, 1 ≤ j → (j : ℝ) < T j ∧ T j < (j : ℝ) + 1 ∧ 0 < r j) ∧
  ∀ J : ℕ, 1 ≤ J →
    ∃ (M : ℕ) (P : Finset ℕ) (dP : ℕ → ℕ),
      max J (N J) ≤ M ∧ (∀ p ∈ P, 2 ≤ p ∧ p ≤ M) ∧
      dP 1 = 1 ∧
      (∀ n : ℕ, 2 ≤ n → n ≤ M →
        (dP n : ℝ) = ((Finset.univ.filter (fun m : Fin (M + 1) =>
          m.1 ∈ P ∧ m.1 ∣ n)).card : ℝ)) ∧
      (∀ x : ℕ, 1 ≤ x → x ≤ M →
        |((∑ n ∈ Finset.Icc 1 x, dP n : ℕ) : ℝ) - (x : ℝ)| ≤ C * Real.rpow (x : ℝ) θ) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ J →
        let LamP : ℕ → ℝ := fun n =>
          ∑ p ∈ P, ∑ k ∈ Finset.Icc 1 n, if p ^ k = n then Real.log (p : ℝ) else 0
        let SP : ℕ → ℝ := fun X =>
          ∑ a ∈ Finset.Icc 1 X, ∑ b ∈ Finset.Icc 1 (X - a), (LamP a - 1) * (LamP b - 1)
        let S0 : ℕ → ℝ := fun X =>
          ∑ a ∈ Finset.Icc 1 X, ∑ b ∈ Finset.Icc 1 (X - a),
            (ArithmeticFunction.vonMangoldt a - 1) * (ArithmeticFunction.vonMangoldt b - 1)
        (j : ℝ) * (N j : ℝ) * (Real.log (N j : ℝ)) ^ 2 < |SP (N j) - S0 (N j)|)) := by
  obtain ⟨K,hK,hLarge⟩ := bTri_large
  let L : ℕ → ℕ := fun j => K+2048*(j+1)
  let N : ℕ → ℕ := fun j => 2*(L j)^2
  have hL (j : ℕ) : K ≤ L j := by dsimp only [L]; omega
  have hN (j : ℕ) : 6 ≤ N j := by
    have hL7 := hK.trans (hL j)
    have hs : L j ≤ (L j)^2 := by rw [pow_two]; exact Nat.le_mul_self (L j)
    dsimp only [N]
    omega
  have hmN : StrictMono N := by
    intro i j hij
    have hLij : L i < L j := by dsimp only [L]; omega
    exact Nat.mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hLij (Nat.zero_le _) (by decide)) (by decide)
  have witness (j : ℕ) :
      (j:ℝ)*(N j : ℝ)*(Real.log (N j : ℝ))^2 < (N j : ℝ)^2/64 := by
    have hl0 : (0:ℝ) ≤ L j := Nat.cast_nonneg _
    have hn0 : (0:ℝ) < N j := by exact_mod_cast (show 0 < N j by have := hN j; omega)
    have hn1 : (1:ℝ) ≤ N j := by exact_mod_cast (show 1 ≤ N j by have := hN j; omega)
    have hlR : ((L j : ℕ) : ℝ) ≤ Real.sqrt (N j : ℝ) := by
      apply (Real.le_sqrt hl0 hn0.le).mpr
      dsimp only [N]
      push_cast
      nlinarith [sq_nonneg (L j : ℝ)]
    have hs : (1024:ℝ)*j < Real.sqrt (N j : ℝ) := by
      refine lt_of_lt_of_le ?_ hlR
      exact_mod_cast (show 1024*j < L j by dsimp only [L]; omega)
    have hss := Real.sq_sqrt hn0.le
    have hmul := mul_lt_mul_of_pos_right hs (Real.sqrt_pos.mpr hn0)
    have h1 : (16:ℝ)*j*Real.sqrt (N j : ℝ) < (N j : ℝ)/64 := by nlinarith
    have h2 := mul_lt_mul_of_pos_right h1 hn0
    calc
      _ ≤ (j:ℝ)*(N j:ℝ)*(16*Real.sqrt (N j:ℝ)) :=
        mul_le_mul_of_nonneg_left (bLog_sq hn1) (by positivity)
      _ < _ := by nlinarith only [h2]
  refine ⟨1/8, 1, N, (fun j : ℕ => (j:ℝ)+1/2), (fun _ => 1),
    by norm_num, by norm_num, le_rfl, hmN, fun j => (by have := hN j; omega),
    ?_, ?_⟩
  · intro j _
    constructor
    · linarith
    · constructor <;> linarith
  · intro J _
    let M := max J (N J)
    have hM : 6 ≤ M := (hN J).trans (le_max_right _ _)
    refine ⟨M, bSet, bCount, le_rfl, ?_, bCount_one, ?_, ?_, ?_⟩
    · intro p hp
      exact ⟨(bSet_mem hp).1, (bSet_mem hp).2.trans hM⟩
    · intro n hn _
      exact_mod_cast bCount_fin n M hn hM
    · intro x hx _
      simp only [one_mul]
      exact (bCount_sum x hx).trans (Real.one_le_rpow (by exact_mod_cast hx) (by norm_num))
    · intro j _ _
      change (j:ℝ) * (N j:ℝ) * (Real.log (N j : ℝ))^2 <
        |bTri (N j) (fun a => bLam a-1) (fun a => bLam a-1) -
         bTri (N j) (fun a => ArithmeticFunction.vonMangoldt a-1)
           (fun a => ArithmeticFunction.vonMangoldt a-1)|
      let Δ := bTri (N j) (fun a => bLam a-1) (fun a => bLam a-1) -
         bTri (N j) (fun a => ArithmeticFunction.vonMangoldt a-1)
           (fun a => ArithmeticFunction.vonMangoldt a-1)
      change _ < |Δ|
      have hd : (N j : ℝ)^2/64 ≤ Δ := by
        dsimp only [Δ, N]
        exact hLarge ((L j)^2) ((hL j).trans (by rw [pow_two]; exact Nat.le_mul_self (L j)))
      have hbound : (N j : ℝ)^2/64 ≤ |Δ| := le_trans hd (le_abs_self Δ)
      have hstrict := witness j
      clear_value Δ N L
      exact lt_of_lt_of_le hstrict hbound

