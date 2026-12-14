import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleLifts
import Conjectures.Goldbach.MultiplicativeLargeSieve
import Conjectures.Goldbach.PortHarmonicDivisorMoment

/- Section 18. Keep the full f / phi(f) normalization of the
multiplicative large sieve. The extra exclusion m is inserted directly
in the input sequence, with no divisor expansion or splitting of the
summation interval. An exact Abel step removes the large conductors. -/
namespace MaynardReduction.TripleBDH
open Finset Conjectures.Goldbach.MultiplicativeLargeSieve_aux TripleDispersion
open scoped Classical
noncomputable section

def initial (N : ℕ) := Ico 1 (1+N)

abbrev classWeight := apWeightC

lemma classWeight_eq (a : ℤ) (q n : ℕ) :
    classWeight a q n = (if (q:ℤ) ∣ (n:ℤ)-a then 1 else 0) -
      (if n.Coprime q then (q.totient:ℂ)⁻¹ else 0) := by
  simp only [classWeight,apWeightC,apWeightR,Complex.ofReal_sub,apply_ite Complex.ofReal,
    Complex.ofReal_one,Complex.ofReal_zero,Complex.ofReal_inv,Complex.ofReal_natCast,one_div]

def deviation (I : Finset ℕ) (c : ℕ → ℂ) (q b : ℕ) :=
  ∑ n ∈ I, c n * classWeight b q n

def variance (I : Finset ℕ) (c : ℕ → ℂ) (q : ℕ) :=
  ∑ b ∈ (range q).filter (fun b => b.Coprime q), ‖deviation I c q b‖^2

def transform (I : Finset ℕ) (c : ℕ → ℂ) {q : ℕ} (χ : DirichletCharacter ℂ q) :=
  ∑ n ∈ I, c n * χ (n:ZMod q)

def primitive (I : Finset ℕ) (c : ℕ → ℂ) (f : ℕ) :=
  ∑ ψ : DirichletCharacter ℂ f, if ψ.IsPrimitive then ‖transform I c ψ‖^2 else 0

def exclude (c : ℕ → ℂ) (m n : ℕ) := if n.Coprime m then c n else 0

lemma primitive_nn (I : Finset ℕ) (c : ℕ → ℂ) (f : ℕ) : 0 ≤ primitive I c f :=
  sum_nonneg fun _ _ => by split <;> positivity

lemma cast_weight {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) (n : ℕ) :
    classWeight u.val.val q n =
      (if u.val = (n:ZMod q) then 1 else 0) -
        (if n.Coprime q then (q.totient:ℂ)⁻¹ else 0) := by
  have hd : (q:ℤ) ∣ (n:ℤ) - u.val.val ↔ u.val = (n:ZMod q) := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub,Int.cast_natCast,Int.cast_natCast,
      ZMod.natCast_zmod_val]
  simp only [classWeight_eq,hd]

set_option maxHeartbeats 1000000 in
theorem reduced_parseval (I : Finset ℕ) (c : ℕ → ℂ) (q : ℕ) [NeZero q] :
    variance I c q = 1/(q.totient:ℝ) *
      ∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1), ‖transform I c χ‖^2 := by
  let _ : Fintype (ZMod q)ˣ := Fintype.ofFinite _
  let A (u : (ZMod q)ˣ) := deviation I c q u.val.val
  have hq : 0 < q.totient := Nat.totient_pos.mpr (NeZero.pos q)
  have hproj (χ : DirichletCharacter ℂ q) (n : ℕ) :
      (∑ u : (ZMod q)ˣ, classWeight u.val.val q n * χ u.val) =
        if χ ≠ 1 then χ (n:ZMod q) else 0 := by
    let w : ℂ := if n.Coprime q then (q.totient:ℂ)⁻¹ else 0
    let F (r : ZMod q) : ℂ := (if r = (n:ZMod q) then 1 else 0) - w
    have hm (u : (ZMod q)ˣ) : classWeight u.val.val q n * χ u.val = χ u.val * F u.val := by
      rw [mul_comm,cast_weight]
    rw [sum_congr rfl (fun u _ => hm u),sum_units_eq_sum_residues χ F]
    simp only [F,mul_sub,sum_sub_distrib,← sum_mul,mul_ite,mul_one,mul_zero,
      sum_ite_eq',mem_univ,ite_true]
    by_cases h : χ = 1
    · subst χ
      rw [MulChar.sum_one_eq_card_units,ZMod.card_units_eq_totient]
      by_cases hc : n.Coprime q
      · have hu := (ZMod.isUnit_iff_coprime n q).mpr hc
        have hp : (q.totient:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
        simp [w,ite_eq_left hc,MulChar.one_apply hu,hp]
      · have hu := mt (ZMod.isUnit_iff_coprime n q).mp hc
        simp [w,hc,MulChar.map_nonunit _ hu]
    rw [MulChar.sum_eq_zero_of_ne_one h,zero_mul,sub_zero,ite_eq_left h]
  have htransform (χ : DirichletCharacter ℂ q) :
      ‖unitCharSum A χ‖^2 = if χ ≠ 1 then ‖transform I c χ‖^2 else 0 := by
    unfold unitCharSum A deviation
    simp only [sum_mul,mul_assoc]
    rw [sum_comm]
    simp_rw [← mul_sum,hproj]
    by_cases h : χ ≠ 1
    · simp [h,transform]
    simp [h]
  have h := charParseval_normSq A
  rw [sum_congr rfl (fun χ _ => htransform χ),← sum_filter] at h
  have hvar : variance I c q = ∑ u : (ZMod q)ˣ, ‖A u‖^2 :=
    (sum_units_val q (fun b => ‖deviation I c q b‖^2)).symm
  rw [hvar,h]
  have hp : (q.totient:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  field_simp

def tilted (I : Finset ℕ) (c : ℕ → ℂ) (f : ℕ) :=
  ((f:ℝ)/f.totient)*primitive I c f

lemma tilted_nn (I : Finset ℕ) (c : ℕ → ℂ) (f : ℕ) : 0 ≤ tilted I c f :=
  mul_nonneg (by positivity) (primitive_nn I c f)

def mass (I : Finset ℕ) (c : ℕ → ℂ) := ∑ n ∈ I, ‖c n‖^2

lemma direct_sieve (N F : ℕ) (c : ℕ → ℂ) :
    ∑ f ∈ Icc 1 F, tilted (initial N) c f ≤
      (Real.pi*N+(F:ℝ)^2)*mass (initial N) c := by
  have he : (∑ f ∈ Icc 1 F, tilted (initial N) c f) =
      ∑ j ∈ range F, tilted (initial N) c (j+1) := by
    refine sum_bij (fun f _ => f-1) ?_ ?_ ?_ ?_
    · intro f h
      rw [mem_Icc] at h
      exact mem_range.mpr (by omega)
    · intro f h g hg he
      rw [mem_Icc] at h hg
      omega
    · intro j hj
      exact ⟨j+1,mem_Icc.mpr ⟨by omega,mem_range.mp hj⟩,Nat.add_sub_cancel _ _⟩
    · intro f h
      rw [Nat.sub_add_cancel (mem_Icc.mp h).1]
  rw [he]
  simpa only [tilted,primitive,transform,initial,mass,Nat.cast_add,Nat.cast_one] using
    Conjectures.Goldbach.MultiplicativeLargeSieve 1 N F c

private lemma weighted_remainder {a b : ℝ} {u : ℕ → ℝ} {d : ℕ} (hd : 0 < d)
    (hb : 0 ≤ b) (hp : ∀ F : ℕ, d ≤ F →
      ∑ f ∈ Icc d F, u f ≤ a+b*(F:ℝ)^2) {Q : ℕ} (hq : d ≤ Q) :
    ∑ f ∈ Icc d Q, (1/(f:ℝ)-1/(Q:ℝ))*u f ≤
      a*(1/(d:ℝ)-1/(Q:ℝ))+b*((Q:ℝ)-d) := by
  induction Q, hq using Nat.le_induction with
  | base => simp
  | succ q hq ih =>
    have hq' : (0:ℝ) < q := Nat.cast_pos.mpr (hd.trans_le hq)
    let Δ := 1/(q:ℝ)-1/((q:ℝ)+1)
    have hΔ : Δ = 1/((q:ℝ)*((q:ℝ)+1)) := by unfold Δ; field_simp; ring
    have hn : 0 ≤ Δ := hΔ.symm ▸ (by positivity : (0:ℝ) ≤ 1/((q:ℝ)*((q:ℝ)+1)))
    have hdq : Δ*(q:ℝ)^2 ≤ 1 := by
      rw [hΔ,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      linarith
    have hr : Δ*(∑ f ∈ Icc d q, u f) ≤ Δ*a+b := by
      apply (mul_le_mul_of_nonneg_left (hp q hq) hn).trans
      linarith only [mul_le_mul_of_nonneg_left hdq hb]
    have he (f : ℕ) : (1/(f:ℝ)-1/((q:ℝ)+1))*u f =
        (1/(f:ℝ)-1/(q:ℝ))*u f + Δ*u f := by unfold Δ; ring
    rw [sum_Icc_succ_top (Nat.le_succ_of_le hq),sub_self,zero_mul,add_zero,Nat.cast_add,
      Nat.cast_one]
    simp_rw [he]
    rw [sum_add_distrib,← mul_sum]
    exact (add_le_add ih hr).trans_eq (by unfold Δ; ring)

theorem weighted_abel {a b : ℝ} {u : ℕ → ℝ} {d Q : ℕ} (hd : 0 < d) (hq : d ≤ Q)
    (hb : 0 ≤ b) (hp : ∀ F : ℕ, d ≤ F →
      ∑ f ∈ Icc d F, u f ≤ a+b*(F:ℝ)^2) :
    ∑ f ∈ Icc d Q, 1/(f:ℝ)*u f ≤ a/d+2*b*Q := by
  have hq' : (0:ℝ) < Q := Nat.cast_pos.mpr (hd.trans_le hq)
  have hr := weighted_remainder hd hb hp hq
  have hc := mul_le_mul_of_nonneg_left (hp Q hq) (by positivity : (0:ℝ) ≤ 1/Q)
  have he (f : ℕ) : 1/(f:ℝ)*u f =
      (1/(f:ℝ)-1/(Q:ℝ))*u f + (1/(Q:ℝ))*u f := by ring
  rw [sum_congr rfl (fun f _ => he f),sum_add_distrib,← mul_sum]
  apply (add_le_add hr hc).trans
  have hh : (1/(Q:ℝ))*(a+b*(Q:ℝ)^2) = a*(1/(Q:ℝ))+b*Q := by field_simp
  rw [hh]
  simp only [div_eq_mul_inv,one_mul]
  linarith only [show 0 ≤ b*(d:ℝ) by positivity]

theorem large_sieve_tail {d : ℕ} (hd : 0 < d) (N Q m : ℕ) (c : ℕ → ℂ) :
    ∑ f ∈ Icc d Q, (1/(f.totient:ℝ))*primitive (initial N) (exclude c m) f ≤
      (Real.pi*N/d+2*Q)*mass (initial N) c := by
  have hm : 0 ≤ mass (initial N) c := sum_nonneg (fun _ _ => sq_nonneg _)
  by_cases hq : d ≤ Q
  · let u := tilted (initial N) (exclude c m)
    have hp (F : ℕ) (_ : d ≤ F) :
        ∑ f ∈ Icc d F, u f ≤ Real.pi*N*mass (initial N) c+mass (initial N) c*(F:ℝ)^2 := by
      have ht : Icc d F ⊆ Icc 1 F := Icc_subset_Icc hd le_rfl
      have he : mass (initial N) (exclude c m) ≤ mass (initial N) c := by
        apply sum_le_sum
        intro n _
        unfold exclude
        split
        · exact le_rfl
        rw [norm_zero,zero_pow (by decide)]
        positivity
      apply (sum_le_sum_of_subset_of_nonneg (f:=u) ht
        (fun f _ _ => tilted_nn _ _ _)).trans
      apply (direct_sieve N F (exclude c m)).trans
      exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ Real.pi*N+(F:ℝ)^2)).trans_eq (by ring)
    have hh (f : ℕ) (h : f ∈ Icc d Q) : 1/(f.totient:ℝ)*primitive (initial N) (exclude c m) f =
        1/(f:ℝ)*u f := by
      have hf : (0:ℝ) < f := Nat.cast_pos.mpr (hd.trans_le (mem_Icc.mp h).1)
      unfold u tilted
      rw [← mul_assoc,← mul_div_assoc,div_mul_cancel₀ _ hf.ne']
    rw [sum_congr rfl hh]
    exact (weighted_abel hd hq hm hp).trans_eq (by ring)
  rw [Icc_eq_empty_of_lt (lt_of_not_ge hq),sum_empty]
  positivity

lemma changed {q f : ℕ} [NeZero q] [NeZero f] (hd : f ∣ q) (ψ : DirichletCharacter ℂ f)
    (I : Finset ℕ) (c : ℕ → ℂ) :
    transform I c (DirichletCharacter.changeLevel hd ψ) = transform I (exclude c (q/f)) ψ := by
  unfold transform
  apply sum_congr rfl
  intro n _
  have he : f*(q/f) = q := Nat.mul_div_cancel' hd
  by_cases hu : n.Coprime q
  · have hh : n.Coprime (q/f) := hu.coprime_dvd_right (Nat.div_dvd_of_dvd hd)
    have hr := DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hd (Nat.isCoprime_iff_coprime.mpr hu)
    simpa only [exclude,ite_eq_left hh,Int.cast_natCast] using congrArg (c n * ·) hr
  have hq := mt (ZMod.isUnit_iff_coprime n q).mp hu
  rw [MulChar.map_nonunit _ hq,mul_zero]
  by_cases hm : n.Coprime (q/f)
  · have hn : ¬ n.Coprime f := fun hh => hu (he ▸ hh.mul_right hm)
    rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime n f).mp hn),mul_zero]
  simp [exclude,hm]

def levels (q : ℕ) := q.divisors.filter (fun f => 2 ≤ f)

theorem conductor_bound (I : Finset ℕ) (c : ℕ → ℂ) {q : ℕ} (hq : 0 < q) :
    variance I c q ≤
      ∑ f ∈ levels q, 1/(q.totient:ℝ)*primitive I (exclude c (q/f)) f := by
  let _ : NeZero q := ⟨hq.ne'⟩
  let B := univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1)
  have hmap : ∀ χ ∈ B, χ.conductor ∈ levels q := by
    intro χ hχ
    have h₁ := (mem_filter.mp hχ).2
    have h₂ := mt DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h₁
    have h₃ := Nat.pos_of_dvd_of_pos χ.conductor_dvd_level hq
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level,hq.ne'⟩,by omega⟩
  rw [reduced_parseval,← sum_fiberwise_of_maps_to hmap,mul_sum]
  refine sum_le_sum fun f hf => mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hd := Nat.dvd_of_mem_divisors (mem_filter.mp hf).1
  have hp := Nat.pos_of_mem_divisors (mem_filter.mp hf).1
  let _ : NeZero f := ⟨hp.ne'⟩
  let J := B.filter (fun χ => χ.conductor = f)
  let P := univ.filter (fun ψ : DirichletCharacter ℂ f => ψ.IsPrimitive)
  have hs : J ⊆ P.image (DirichletCharacter.changeLevel hd) := by
    intro χ hχ
    have hcf : χ.conductor = f := (mem_filter.mp hχ).2
    subst f
    exact mem_image.mpr ⟨χ.primitiveCharacter,mem_filter.mpr
      ⟨mem_univ _,χ.primitiveCharacter_isPrimitive⟩,χ.changeLevel_primitiveCharacter⟩
  apply (sum_le_sum_of_subset_of_nonneg (f:=fun χ => ‖transform I c χ‖^2) hs
    (fun _ _ _ => sq_nonneg _)).trans
  rw [sum_image (DirichletCharacter.changeLevel_injective hd).injOn]
  simp only [changed hd,primitive,P,sum_filter,le_refl]

def quot (z : Σ _ : ℕ, ℕ) : ℕ × ℕ := (z.2,z.1/z.2)

lemma quot_info {Q : ℕ} {z : Σ _ : ℕ, ℕ} (h : z ∈ (Icc 1 Q).sigma levels) :
    quot z ∈ Icc 2 Q ×ˢ Icc 1 Q ∧ (quot z).1*(quot z).2 = z.1 := by
  obtain ⟨hq,hf⟩ := mem_sigma.mp h
  obtain ⟨hl,hu⟩ := mem_Icc.mp hq
  obtain ⟨hd,hp⟩ := mem_filter.mp hf
  have he := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
  have hm : 0 < z.1/z.2 := Nat.pos_of_ne_zero (fun hz => by rw [hz,mul_zero] at he; omega)
  exact ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hp,(Nat.le_of_dvd hl (Nat.dvd_of_mem_divisors hd)).trans hu⟩,
    mem_Icc.mpr ⟨hm,(Nat.div_le_self _ _).trans hu⟩⟩,he⟩

lemma totient_inverse {m f : ℕ} (hm : 0 < m) (hf : 0 < f) :
    1/((f*m).totient:ℝ) ≤ 1/(m.totient:ℝ)*(1/(f.totient:ℝ)) := by
  have hu : 0 < (f.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hf)
  have hv : 0 < (m.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hm)
  rw [div_mul_div_comm,one_mul,mul_comm (m.totient:ℝ)]
  exact one_div_le_one_div_of_le (mul_pos hu hv)
    (by exact_mod_cast Nat.totient_super_multiplicative f m)

set_option maxHeartbeats 850000 in
theorem conductor_swap (I : Finset ℕ) (c : ℕ → ℂ) (Q : ℕ) :
    (∑ q ∈ Icc 1 Q, variance I c q) ≤ ∑ m ∈ Icc 1 Q,
      1/(m.totient:ℝ) * ∑ f ∈ Icc 2 Q, 1/(f.totient:ℝ)*primitive I (exclude c m) f := by
  let V := (Icc 1 Q).sigma levels
  let W := Icc 2 Q ×ˢ Icc 1 Q
  let F (p : ℕ × ℕ) := 1/(p.2.totient:ℝ)*(1/(p.1.totient:ℝ)*primitive I (exclude c p.2) p.1)
  have hb : ∀ z ∈ V, quot z ∈ W := fun _ h => (quot_info h).1
  have hi : Set.InjOn quot (V : Set (Σ _ : ℕ, ℕ)) := by
    rintro ⟨q,f⟩ h₁ ⟨q',f'⟩ h₂ he
    have hf : f = f' := congrArg Prod.fst he
    have hq : q = q' := (quot_info h₁).2.symm.trans (by rw [he,(quot_info h₂).2])
    subst q' f'
    rfl
  have hf : ∀ p, 0 ≤ F p := fun p => mul_nonneg (by positivity)
    (mul_nonneg (by positivity) (primitive_nn _ _ _))
  apply (sum_le_sum fun q h => conductor_bound I c (mem_Icc.mp h).1).trans
  rw [sum_sigma' (Icc 1 Q) levels]
  calc
    _ ≤ ∑ z ∈ V, F (quot z) := by
      apply sum_le_sum
      intro z hz
      obtain ⟨hp,he⟩ := quot_info hz
      obtain ⟨hl,hr⟩ := mem_product.mp hp
      have h₁ := (mem_Icc.mp hl).1
      have h₂ := (mem_Icc.mp hr).1
      have hh := totient_inverse (m:=(quot z).2) (f:=(quot z).1) h₂ (by omega)
      rw [he] at hh
      unfold F
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hh (primitive_nn _ _ _)
    _ ≤ ∑ p ∈ W, F p := by
      rw [← sum_image hi]
      exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hb) (fun p _ _ => hf p)
    _ = _ := by
      rw [sum_product,sum_comm]
      simp only [F,mul_sum]

theorem two_modes (Q N d : ℕ) (hd : 2 ≤ d) (c : ℕ → ℂ) :
    (∑ q ∈ Icc 1 Q, variance (initial N) c q) ≤
      (∑ m ∈ Icc 1 Q, 1/(m.totient:ℝ) *
        ∑ f ∈ Ico 2 d, 1/(f.totient:ℝ)*primitive (initial N) (exclude c m) f) +
      (∑ m ∈ Icc 1 Q, 1/(m.totient:ℝ))*((Real.pi*N/d+2*Q)*mass (initial N) c) := by
  apply (conductor_swap (initial N) c Q).trans
  rw [sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro m _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let g (f : ℕ) := 1/(f.totient:ℝ)*primitive (initial N) (exclude c m) f
  have hsub : Icc 2 Q ⊆ Ico 2 d ∪ Icc d Q := by
    intro f hf
    simp only [mem_union,mem_Ico,mem_Icc] at *
    omega
  have hdisj : Disjoint (Ico 2 d) (Icc d Q) :=
    disjoint_left.mpr fun _ h₁ h₂ => (not_lt.mpr (mem_Icc.mp h₂).1) (mem_Ico.mp h₁).2
  apply (sum_le_sum_of_subset_of_nonneg (f:=g) hsub
    (fun _ _ _ => mul_nonneg (by positivity) (primitive_nn _ _ _))).trans
  rw [sum_union hdisj]
  exact add_le_add le_rfl (large_sieve_tail (d:=d) (by omega) N Q m c)

def logarithm (Q : ℕ) := 1 + Real.log (max 1 (Q:ℝ))

lemma log_one (Q : ℕ) : 1 ≤ logarithm Q :=
  le_add_of_nonneg_right (Real.log_nonneg (le_max_left _ _))

lemma inverse_modulus {m : ℕ} (hm : 0 < m) : 1/(m.totient:ℝ) ≤ (m.divisors.card:ℝ)/m := by
  have hφ := Nat.totient_pos.mpr hm
  have hh : m ≤ m.divisors.card*m.totient := by
    calc
      _ = ∑ d ∈ m.divisors, d.totient := (Nat.sum_totient _).symm
      _ ≤ ∑ _d ∈ m.divisors, m.totient := sum_le_sum fun d hd =>
        Nat.le_of_dvd hφ (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
      _ = _ := by rw [sum_const,smul_eq_mul]
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast hh

lemma totient_sum (Q r : ℕ) :
    ∑ m ∈ Icc 1 Q, 1/(m.totient:ℝ)*(m.divisors.card:ℝ)^r ≤
      logarithm Q ^ (2^(r+1):ℕ) := by
  apply le_trans _ (Conjectures.Goldbach.PortHarmonicDivisorMoment (r+1) Q)
  apply sum_le_sum
  intro m h
  exact (mul_le_mul_of_nonneg_right (inverse_modulus (m:=m) (mem_Icc.mp h).1)
    (by positivity : 0 ≤ (m.divisors.card:ℝ)^r)).trans_eq (by ring)

def l1 (I : Finset ℕ) (c : ℕ → ℂ) := ∑ n ∈ I, ‖c n‖

lemma l1_nonneg (I : Finset ℕ) (c : ℕ → ℂ) : 0 ≤ l1 I c :=
  sum_nonneg fun _ _ => norm_nonneg _

lemma l1_est {f : ℕ} [NeZero f] (I : Finset ℕ) (c : ℕ → ℂ) (m : ℕ)
    (ψ : DirichletCharacter ℂ f) : ‖transform I (exclude c m) ψ‖ ≤ l1 I c := by
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun n _ => ?_
  rw [norm_mul]
  apply (mul_le_of_le_one_right (norm_nonneg _) (ψ.norm_le_one _)).trans
  unfold exclude
  split
  · exact le_rfl
  rw [norm_zero]
  exact norm_nonneg _

lemma convolution_transform {D L I : Finset ℕ} (hz : ∀ d ∈ D, ∀ n ∈ L, d*n ∈ I)
    (η lam : ℕ → ℂ) (m : ℕ) {f : ℕ} (ψ : DirichletCharacter ℂ f) :
    transform I (exclude (TripleCRT.convolution D L η lam) m) ψ =
      transform D (exclude η m) ψ * transform L (exclude lam m) ψ := by
  have he (n : ℕ) : exclude (TripleCRT.convolution D L η lam) m n * ψ (n:ZMod f) =
      (∑ d ∈ D, ∑ l ∈ L, if d*l = n then
        (exclude η m d * ψ (d:ZMod f)) * (exclude lam m l * ψ (l:ZMod f)) else 0) := by
    rw [exclude,TripleCRT.convolution,ite_mul,zero_mul]
    simp only [sum_mul,ite_sum_zero]
    apply sum_congr rfl
    intro d _
    apply sum_congr rfl
    intro l _
    by_cases h : d*l = n
    · subst n
      rw [Nat.cast_mul,map_mul]
      simp only [exclude,Nat.coprime_mul_iff_left,ite_true]
      split_ifs <;> first | (exfalso; tauto) | ring
    simp [h]
  unfold transform
  simp_rw [he]
  rw [sum_comm,sum_mul]
  apply sum_congr rfl
  intro d hd
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro l hl
  rw [sum_ite_eq,ite_eq_left (hz d hd l hl)]

lemma primitive_variance (I : Finset ℕ) (c : ℕ → ℂ) {f : ℕ} (hf : 2 ≤ f) :
    (1/(f.totient:ℝ))*primitive I c f ≤ variance I c f := by
  let _ : NeZero f := ⟨by omega⟩
  rw [reduced_parseval,primitive,← sum_filter]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
  intro χ hχ
  have hprim := (mem_filter.mp hχ).2
  exact mem_filter.mpr ⟨mem_univ _,fun he => by
    rw [DirichletCharacter.isPrimitive_def,he,DirichletCharacter.conductor_one] at hprim
    omega⟩

lemma primitive_product {D L I : Finset ℕ} (hz : ∀ d ∈ D, ∀ n ∈ L, d*n ∈ I)
    (η lam : ℕ → ℂ) (m : ℕ) {f : ℕ} (hf : 2 ≤ f) :
    1/(f.totient:ℝ)*primitive I (exclude (TripleCRT.convolution D L η lam) m) f ≤
      variance D (exclude η m) f * (l1 L lam)^2 := by
  let _ : NeZero f := ⟨by omega⟩
  have hp : primitive I (exclude (TripleCRT.convolution D L η lam) m) f ≤
      primitive D (exclude η m) f * (l1 L lam)^2 := by
    rw [primitive,primitive,sum_mul]
    apply sum_le_sum
    intro ψ _
    split_ifs
    · rw [convolution_transform hz,norm_mul,mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        (l1_est L lam m ψ) 2) (sq_nonneg _)
    · simp
  apply (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 1/(f.totient:ℝ))).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (primitive_variance _ _ hf) (sq_nonneg _)

def UniformSW (D : Finset ℕ) (η : ℕ → ℂ) (d r : ℕ) (W : ℝ) : Prop :=
  ∀ m : ℕ, 0 < m → ∀ f ∈ Ico 2 d, ∀ v ∈ (range f).filter (fun v => v.Coprime f),
    ‖deviation D (exclude η m) f v‖ ≤ W*(m.divisors.card:ℝ)^r

lemma low_mode {D L I : Finset ℕ} {η lam : ℕ → ℂ} {d r : ℕ} {W : ℝ}
    (hz : ∀ i ∈ D, ∀ n ∈ L, i*n ∈ I) (hsw : UniformSW D η d r W)
    {m : ℕ} (hm : 0 < m) :
    (∑ f ∈ Ico 2 d, 1/(f.totient:ℝ)*primitive I
      (exclude (TripleCRT.convolution D L η lam) m) f) ≤
      (m.divisors.card:ℝ)^(2*r)*((d:ℝ)*W*l1 L lam)^2 := by
  let X := (W*(m.divisors.card:ℝ)^r)^2
  have hX : 0 ≤ X := sq_nonneg _
  have h (f : ℕ) (hf : f ∈ Ico 2 d) :
      variance D (exclude η m) f ≤ d*X := by
    unfold variance
    apply le_trans (b:=∑ _v ∈ (range f).filter (fun v => v.Coprime f), X)
      (sum_le_sum fun v h => pow_le_pow_left₀ (norm_nonneg _) (hsw _ hm _ hf _ h) 2)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      ((card_filter_le _ _).trans ((card_range _).le.trans (mem_Ico.mp hf).2.le))) hX
  apply le_trans (b:=∑ _f ∈ Ico 2 d, d*X*(l1 L lam)^2)
    (sum_le_sum fun f hf => (primitive_product hz η lam m (mem_Ico.mp hf).1).trans
      (mul_le_mul_of_nonneg_right (h f hf) (sq_nonneg _)))
  rw [sum_const,nsmul_eq_mul]
  have hcard : ((Ico 2 d).card:ℝ) ≤ d := Nat.cast_le.mpr (by rw [Nat.card_Ico]; omega)
  exact (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ d*X*(l1 L lam)^2)).trans_eq
    (by unfold X; rw [mul_comm 2 r,pow_mul]; ring)

theorem convolution_bdh {D L : Finset ℕ} {η : ℕ → ℂ} {d r : ℕ} {W : ℝ} {N : ℕ}
    (hz : ∀ i ∈ D, ∀ n ∈ L, i*n ∈ initial N) (hsw : UniformSW D η d r W)
    (hd : 2 ≤ d) (Q : ℕ) (lam : ℕ → ℂ) :
    ∑ q ∈ Icc 1 Q, variance (initial N) (TripleCRT.convolution D L η lam) q ≤
      logarithm Q ^ (2^(2*r+1):ℕ) * ((d:ℝ)*W*l1 L lam)^2 +
      logarithm Q ^ (2:ℕ) * ((Real.pi*N/d+2*Q)*mass (initial N) (TripleCRT.convolution D L η lam)) := by
  have h₁ := totient_sum Q (2*r)
  have h₂ : ∑ m ∈ Icc 1 Q, 1/(m.totient:ℝ) ≤ logarithm Q ^ (2:ℕ) := by
    simpa only [pow_zero,mul_one,zero_add,pow_one] using totient_sum Q 0
  have hmass : 0 ≤ mass (initial N) (TripleCRT.convolution D L η lam) :=
    sum_nonneg fun _ _ => sq_nonneg _
  apply (two_modes Q N d hd _).trans
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right h₂ (by positivity))
  apply le_trans _ (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _))
  rw [sum_mul]
  apply sum_le_sum
  intro m hm
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (low_mode hz hsw (mem_Icc.mp hm).1) (by positivity)


def fibre (I : Finset ℕ) (q b : ℕ) := I.filter (fun n => n % q = b)

lemma variance_raw (I : Finset ℕ) (c : ℕ → ℂ) {q : ℕ} (hq : 0 < q) :
    variance I c q ≤ ∑ b ∈ range q, ‖∑ n ∈ fibre I q b, c n‖^2 := by
  let _ : NeZero q := ⟨hq.ne'⟩
  let _ : Fintype (ZMod q)ˣ := Fintype.ofFinite _
  let A (u : (ZMod q)ˣ) := ∑ n ∈ fibre I q u.val.val, c n
  have ha (χ : DirichletCharacter ℂ q) : unitCharSum A χ = transform I c χ := by
    let F (r : ZMod q) := ∑ n ∈ I, if r = (n:ZMod q) then c n else 0
    have he (u : (ZMod q)ˣ) : A u * χ u.val = χ u.val * F u.val := by
      rw [mul_comm]
      unfold A fibre F
      rw [sum_filter]
      congr 1
      apply sum_congr rfl
      intro n _
      have h : n % q = u.val.val ↔ u.val = (n:ZMod q) := by
        rw [← ZMod.val_natCast,eq_comm]
        exact (ZMod.val_injective q).eq_iff
      simp only [h]
    rw [unitCharSum,sum_congr rfl (fun u _ => he u),sum_units_eq_sum_residues χ F]
    simp only [F,mul_sum,mul_ite,mul_zero]
    rw [sum_comm]
    simp only [sum_ite_eq',mem_univ,ite_true,transform]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  have ht := charParseval_normSq A
  simp_rw [ha] at ht
  rw [reduced_parseval]
  apply le_trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
    (filter_subset _ _) (fun _ _ _ => sq_nonneg _)) (by positivity : 0 ≤ 1/(q.totient:ℝ)))
  have hp : (q.totient:ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq).ne'
  rw [ht,← mul_assoc,div_mul_cancel₀ _ hp,one_mul]
  unfold A
  rw [sum_units_val q (fun b => ‖∑ n ∈ fibre I q b, c n‖^2)]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)

lemma fibre_card {q N : ℕ} (hq : 0 < q) (hn : q ≤ N) (b : ℕ) :
    ((fibre (initial N) q b).card:ℝ) ≤ 2*N/(q:ℝ) := by
  have h : (fibre (initial N) q b).card ≤ (range (N / q+1)).card := by
    refine card_le_card_of_injOn (fun n => n / q) ?_ ?_
    · intro n hn
      have hc := (mem_Ico.mp (mem_filter.mp hn).1).2
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : n ≤ N)))
    intro n h₁ m h₂ he
    change n/q = m/q at he
    rw [← Nat.mod_add_div n q,(mem_filter.mp h₁).2,he,← (mem_filter.mp h₂).2,
      Nat.mod_add_div]
  rw [card_range] at h
  rw [le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (by positivity : 0 ≤ (q:ℝ))).trans
  exact_mod_cast (show (N/q+1)*q ≤ 2*N by rw [add_mul,one_mul]; have := Nat.div_mul_le_self N q; omega)

lemma fibre_energy {q N : ℕ} (hq : 0 < q) (hn : q ≤ N) (c : ℕ → ℂ) :
    variance (initial N) c q ≤ 2*N/(q:ℝ)*mass (initial N) c := by
  have hmap : ∀ n ∈ initial N, n % q ∈ range q := fun n _ =>
    mem_range.mpr (Nat.mod_lt n hq)
  apply (variance_raw _ _ hq).trans
  unfold mass
  rw [← sum_fiberwise_of_maps_to hmap,mul_sum]
  apply sum_le_sum
  intro b _
  let F := fibre (initial N) q b
  have hc := sum_mul_sq_le_sq_mul_sq F (fun _ => (1:ℝ)) (fun n => ‖c n‖)
  simp only [one_pow,one_mul,sum_const,nsmul_eq_mul,mul_one] at hc
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le F c) 2).trans
  exact hc.trans (mul_le_mul_of_nonneg_right (fibre_card hq hn b)
    (sum_nonneg fun _ _ => sq_nonneg _))

lemma weighted_variance {Q N : ℕ} (h : Q ≤ N) {T : ℝ} (hT : 0 < T)
    (c : ℕ → ℂ) :
    ∑ q ∈ Icc 1 Q, (q.divisors.card:ℝ) * variance (initial N) c q ≤
      T * (∑ q ∈ Icc 1 Q, variance (initial N) c q) +
      2*N*mass (initial N) c/T * logarithm Q ^ (4:ℕ) := by
  have hm : 0 ≤ mass (initial N) c := sum_nonneg fun _ _ => sq_nonneg _
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Conjectures.Goldbach.PortHarmonicDivisorMoment 2 Q) (by positivity)))
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro q hq
  have hp : 0 < q := (mem_Icc.mp hq).1
  have hq' := (mem_Icc.mp hq).2.trans h
  have hv : 0 ≤ variance (initial N) c q := sum_nonneg fun _ _ => sq_nonneg _
  let u := (q.divisors.card:ℝ)
  have hu : u ≤ T + u^2/T := by
    rw [← sub_le_iff_le_add',le_div_iff₀ hT]
    nlinarith [sq_nonneg (u-T),sq_nonneg (u+T)]
  apply (mul_le_mul_of_nonneg_right hu hv).trans
  rw [add_mul]
  refine add_le_add le_rfl ?_
  exact (mul_le_mul_of_nonneg_left (fibre_energy hp hq' c) (by positivity : 0 ≤ u^2/T)).trans_eq
    (by unfold u; ring)

def SiegelWalfiszAt (B₀ : ℝ) (C_SW : ℝ → ℝ) (N : ℝ) (α : ℕ → ℂ) : Prop :=
  ∀ A : ℝ, 1 < A → ∀ d q : ℕ, 1 ≤ d → 1 ≤ q → ∀ b : ℤ, Nat.Coprime q b.natAbs →
    ‖∑ n ∈ (dyadicIoc N).filter (fun n => Nat.Coprime n d),
      α n * apWeightC b q n‖ ≤
    C_SW A * N * ((Nat.divisors d).card : ℝ) ^ (max B₀ 1) / (Real.log N) ^ A

def logCost (R C : ℝ) := R*(4*C*R)^2 + R*(4*Real.pi+2)*(4*R) + 32*R^2

lemma logCost_pos {R : ℝ} (hR : 0 < R) (C : ℝ) : 0 < logCost R C := by
  unfold logCost
  positivity

set_option maxHeartbeats 1000000 in
lemma scalar_cost {K L C R U S₁ S₂ S₃ d Q N V W : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hC : 0 < C) (hR : 0 < R) (hU : 0 < U)
    (hQ₀ : 0 ≤ Q) (hQ : Q ≤ K*L/U^7) (hN₀ : 0 ≤ N) (hN : N ≤ 4*K*L)
    (hd : U^7 ≤ d) (hd' : d ≤ 2*U^7)
    (hV₀ : 0 ≤ V) (hV : V ≤ 2*L*(R*U))
    (hW₀ : 0 ≤ W) (hW : W ≤ 4*K*L*(R*U))
    (hS₁ : S₁ ≤ R*U) (hS₂ : S₂ ≤ R*U) (hS₃ : S₃ ≤ R*U^2) :
    U^4 * (S₁*(d*(C*K/U^11)*V)^2 + S₂*((Real.pi*N/d+2*Q)*W)) +
      2*N*W/U^4 * S₃ ≤ logCost R C*(K*L)^2/U := by
  have hd₀ : 0 < d := (by positivity : 0 < U^7).trans_le hd
  have hpi : Real.pi*N/d ≤ Real.pi*(4*K*L)/U^7 :=
    div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hN Real.pi_pos.le)
      (by positivity) hd
  have h1 : S₁*(d*(C*K/U^11)*V)^2 ≤ R*U*(2*U^7*(C*K/U^11)*(2*L*(R*U)))^2 :=
    mul_le_mul hS₁ (pow_le_pow_left₀ (by positivity)
      (mul_le_mul (mul_le_mul_of_nonneg_right hd' (by positivity)) hV hV₀ (by positivity)) _)
      (sq_nonneg _) (by positivity)
  have h2 : S₂*((Real.pi*N/d+2*Q)*W) ≤ R*U*((Real.pi*(4*K*L)/U^7+2*(K*L/U^7))*
      (4*K*L*(R*U))) :=
    mul_le_mul hS₂ (mul_le_mul (add_le_add hpi (mul_le_mul_of_nonneg_left hQ (by norm_num)))
      hW hW₀ (by positivity)) (by positivity) (by positivity)
  have h3 : 2*N*W/U^4*S₃ ≤ 2*(4*K*L)*(4*K*L*(R*U))/U^4*(R*U^2) :=
    (mul_le_mul_of_nonneg_left hS₃ (by positivity : 0 ≤ 2*N*W/U^4)).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left hN (by norm_num)) hW hW₀ (by positivity))
        (by positivity)) (by positivity))
  apply (add_le_add (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity : 0 ≤ U^4)) h3).trans_eq
  unfold logCost
  field_simp
  ring

lemma log_floor_bound {x : ℝ} (hx : 16 ≤ x) : 1 ≤ Real.log x := by
  rw [← Real.exp_le_exp,Real.exp_log (by linarith : 0 < x)]
  exact Real.exp_one_lt_three.le.trans (by linarith)

lemma small_log {m j n : ℕ} {x J : ℝ} (hx : 16 ≤ x) (hn : 1 ≤ n) (h : (n:ℝ) ≤ 8*x)
    (hm : m ≤ j) (hj : (j:ℝ) ≤ J) :
    (Real.log (n:ℝ)+1)^m ≤ 3^j*(Real.log x)^J := by
  have hx₁ := log_floor_bound hx
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by positivity
  have hlog := Real.log_nonneg hn₁
  have hu := Real.log_le_log hp (h.trans (by nlinarith : 8*x ≤ x^2))
  rw [Real.log_pow] at hu
  have hv : Real.log (n:ℝ)+1 ≤ 3*Real.log x := by push_cast at hu; linarith
  apply (pow_le_pow_right₀ (by linarith : 1 ≤ Real.log (n:ℝ)+1) hm).trans
  apply (pow_le_pow_left₀ (by linarith) hv _).trans
  rw [mul_pow,← Real.rpow_natCast (Real.log x)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx₁ hj) (by positivity)

lemma small_log' {m j n : ℕ} {x J : ℝ} (hx : 16 ≤ x) (hn : 1 ≤ n) (h : (n:ℝ) ≤ 8*x)
    (hm : m ≤ j) (hj : (j:ℝ) ≤ J) :
    logarithm n ^ m ≤ 3^j*(Real.log x)^J := by
  rw [logarithm,max_eq_right (by exact_mod_cast hn : (1:ℝ) ≤ n),add_comm]
  exact small_log hx hn h hm hj

lemma divisor_energy {c : ℕ → ℂ} {n : ℕ} {B : ℝ} (hn : 1 ≤ n) (hB : 0 ≤ B)
    (hc : DivisorBounded B c) :
    mass (initial n) c ≤ (n:ℝ)*(Real.log (n:ℝ)+1)^(2^(2*⌈B⌉₊):ℕ) := by
  apply le_trans _ (sum_divisors_pow_le_log (2*⌈B⌉₊) hn)
  have he : initial n = Icc 1 n := by ext m; simp only [initial,mem_Icc,mem_Ico]; omega
  rw [he]
  apply sum_le_sum
  intro m hm
  have h := (mem_Icc.mp hm).1
  rw [mul_comm 2 ⌈B⌉₊,pow_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) ((hc m h).trans (divisors_rpow_le_pow_ceil h hB)) _

lemma divisor_first {lam : ℕ → ℂ} {L B : ℝ} (hL : 1 ≤ L) (hB : 0 ≤ B)
    (hlam : DivisorBounded B lam) :
    l1 (dyadicIoc L) lam ≤ (⌊2*L⌋₊:ℝ)*(Real.log (⌊2*L⌋₊:ℝ)+1)^(2^⌈B⌉₊:ℕ) := by
  have hl : 1 ≤ ⌊2*L⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hs : dyadicIoc L ⊆ Icc 1 ⌊2*L⌋₊ := by
    intro n hn
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hn
    exact mem_Icc.mpr ⟨by omega,h₂⟩
  apply le_trans _ (sum_divisors_rpow_le hB hl)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity))
  exact sum_le_sum fun n hn => hlam n (mem_Icc.mp (hs hn)).1

lemma restricted_SW {B ε x K J : ℝ} {C_SW : ℝ → ℝ} {η : ℕ → ℂ}
    (hB : 1 ≤ B) (hε : 0 < ε) (hx : 16 ≤ x) (hK : x^ε ≤ K)
    (hJ : 1 ≤ J) (d : ℕ) (hsw : SiegelWalfiszAt B C_SW K η) :
    UniformSW (dyadicIoc K) η d ⌈B⌉₊
      (((|C_SW (11*J)|+1)/ε^(11*J))*K/((Real.log x)^J)^11) := by
  have hx₀ : 0 < x := by linarith
  have hx₁ := log_floor_bound hx
  have hx₂ : 0 < Real.log x := by linarith
  have hK₀ : 0 < K := (Real.rpow_pos_of_pos hx₀ ε).trans_le hK
  have hm := Real.log_le_log (Real.rpow_pos_of_pos hx₀ ε) hK
  rw [Real.log_rpow hx₀] at hm
  have hK₁ := (mul_pos hε hx₂).trans_le hm
  intro m hp f hf b hb
  have hv := (mem_filter.mp hb).2
  have hb' : f.Coprime (b:ℤ).natAbs := by simpa using hv.symm
  have ht := hsw (11*J) (by linarith) m f hp (by have := (mem_Ico.mp hf).1; omega)
    (b:ℤ) hb'
  have he : deviation (dyadicIoc K) (exclude η m) f b =
      ∑ n ∈ (dyadicIoc K).filter (fun n => Nat.Coprime n m), η n * apWeightC b f n := by
    simp only [deviation,exclude,classWeight,ite_mul,zero_mul,sum_filter]
  rw [he]
  apply ht.trans
  rw [max_eq_left hB]
  have hcost : C_SW (11*J)*K*(m.divisors.card:ℝ)^B ≤
      (|C_SW (11*J)|+1)*K*(m.divisors.card:ℝ)^⌈B⌉₊ :=
    mul_le_mul (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (by linarith : |C_SW (11*J)| ≤ |C_SW (11*J)|+1)) hK₀.le)
      (divisors_rpow_le_pow_ceil hp (by linarith)) (by positivity) (by positivity)
  apply (div_le_div₀ (by positivity) hcost (by positivity)
    (Real.rpow_le_rpow (by positivity) hm (by linarith : 0 ≤ 11*J))).trans_eq
  have hpow : (Real.log x)^(11*J) = ((Real.log x)^J)^11 := by
    rw [← Real.rpow_natCast ((Real.log x)^J) 11,← Real.rpow_mul hx₂.le]
    norm_num [mul_comm]
  rw [Real.mul_rpow hε.le hx₂.le,hpow]
  ring

lemma variance_cut {K L : ℝ} (hK : 1 ≤ K) (hL : 1 ≤ L) (η lam : ℕ → ℂ) (q : ℕ) :
    ∑ b ∈ (range q).filter (fun b => Nat.Coprime b q),
      ‖∑ n ∈ Ioc ⌊K*L⌋₊ ⌊4*K*L⌋₊, convSeq K L η lam n * apWeightC b q n‖^2 =
    variance (initial ⌊4*K*L⌋₊) (convSeq K L η lam) q := by
  refine sum_congr rfl fun b _ => ?_
  unfold deviation classWeight
  apply congrArg fun v : ℂ => ‖v‖^2
  refine sum_subset ?_ ?_
  · intro n hn
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hn
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  intro n _ hn
  rw [convSeq_eq_zero_of_not_mem (by linarith : 0 ≤ K) (by linarith : 0 ≤ L) η lam hn,
    zero_mul]

/- A single log budget balances the weighted tail, primitive conductors,
and the restricted Siegel Walfisz input: thresholds U^4, U^7, U^11. -/
set_option maxHeartbeats 2800000 in
set_option maxRecDepth 4096 in
theorem trilinear_conv_bdh
    (ε A B₀ : ℝ) (C_SW : ℝ → ℝ) (hε : 0 < ε) (hA : 0 < A) (hB₀ : 1 ≤ B₀) :
    ∃ C_bdh C_log : ℝ, 0 < C_bdh ∧ 0 < C_log ∧
      ∀ x K L : ℝ, 16 ≤ x → x ^ ε ≤ K → x ^ ε ≤ L → K * L ≤ 2 * x →
        ∀ Q : ℕ, 1 ≤ Q → (Q : ℝ) ≤ K * L / (Real.log x) ^ C_log →
          ∀ η lam : ℕ → ℂ, DivisorBounded B₀ η → DivisorBounded B₀ lam →
            SiegelWalfiszAt B₀ C_SW K η →
            ∑ q ∈ Finset.Icc 1 Q,
              (q.divisors.card : ℝ) *
                ∑ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b q),
                  ‖∑ n ∈ Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊,
                      convSeq K L η lam n * apWeightC (b : ℤ) q n‖ ^ 2 ≤
              C_bdh * (K * L) ^ 2 / (Real.log x) ^ A := by
  let r := ⌈B₀⌉₊
  let t := ⌈2*B₀+1⌉₊
  let j : ℕ := 4+2^(2*r+1)+2^r+2^(2*t)
  let J := A+(j:ℝ)
  let R : ℝ := 3^j
  let C := (|C_SW (11*J)|+1)/ε^(11*J)
  obtain ⟨hj,hja,hjb,hjc⟩ : 4 ≤ j ∧ 2^(2*r+1) ≤ j ∧ 2^r ≤ j ∧ 2^(2*t) ≤ j :=
    (show ∀ a b c : ℕ, 4 ≤ 4+a+b+c ∧ a ≤ 4+a+b+c ∧ b ≤ 4+a+b+c ∧ c ≤ 4+a+b+c by
      intros; omega) _ _ _
  have hJ : (j:ℝ) ≤ J := le_add_of_nonneg_left hA.le
  have hJ₁ : 1 ≤ J := le_trans (by exact_mod_cast (show 1 ≤ j by omega)) hJ
  have hR : 0 < R := by unfold R; positivity
  have hC : 0 < C := by unfold C; positivity
  refine ⟨logCost R C,J*7,logCost_pos hR C,by linarith,?_⟩
  intro x K L hx hk hl hkl Q hq hQ η lam hη hlam hsw
  have hx₁ := log_floor_bound hx
  have hx₂ : 0 < Real.log x := by linarith
  have he : 1 ≤ x^ε := Real.one_le_rpow (by linarith) hε.le
  have hK := he.trans hk
  have hL := he.trans hl
  have hK₀ : 0 < K := by linarith
  have hL₀ : 0 < L := by linarith
  let U := (Real.log x)^J
  have hU : 1 ≤ U := Real.one_le_rpow hx₁ (by linarith)
  have hU₀ : 0 < U := by linarith
  have hU₇ : 1 ≤ U^7 := one_le_pow₀ hU
  have hu : (Real.log x)^(J*7) = U^7 := by
    unfold U
    rw [← Real.rpow_natCast ((Real.log x)^J) 7,← Real.rpow_mul hx₂.le]
    norm_num
  rw [hu] at hQ
  let d := ⌊U^7⌋₊+1
  have hd : 2 ≤ d := Nat.succ_le_succ (Nat.le_floor (by simpa using hU₇))
  have hd₁ : U^7 ≤ (d:ℝ) := by
    unfold d
    push_cast
    exact (Nat.lt_floor_add_one _).le
  have hd₂ : (d:ℝ) ≤ 2*U^7 := by
    unfold d
    push_cast
    linarith [Nat.floor_le (by positivity : 0 ≤ U^7)]
  let N := ⌊4*K*L⌋₊
  have hKL : 1 ≤ K*L := one_le_mul_of_one_le_of_one_le hK hL
  have hQ₁ : (Q:ℝ) ≤ K*L := hQ.trans (div_le_self (by positivity) hU₇)
  have hQN : Q ≤ N := Nat.le_floor (by nlinarith)
  have hN : 1 ≤ N := hq.trans hQN
  have hN₁ : (N:ℝ) ≤ 4*K*L := Nat.floor_le (by positivity)
  have hN₂ : (N:ℝ) ≤ 8*x := hN₁.trans (by linarith)
  have hQ₂ : (Q:ℝ) ≤ 8*x := (Nat.cast_le.mpr hQN).trans hN₂
  have hl₁ : 1 ≤ ⌊2*L⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hl₂ : (⌊2*L⌋₊:ℝ) ≤ 2*L := Nat.floor_le (by positivity)
  have hl₃ : (⌊2*L⌋₊:ℝ) ≤ 8*x := hl₂.trans (by nlinarith)
  have h₁ : logarithm Q ^ (2^(2*r+1):ℕ) ≤ R*U :=
    small_log' hx hq hQ₂ hja hJ
  have h₂ : logarithm Q ^ (2:ℕ) ≤ R*U := small_log' hx hq hQ₂ (by omega) hJ
  have h₃ : logarithm Q ^ (4:ℕ) ≤ R*U^2 :=
    (small_log' hx hq hQ₂ hj hJ).trans
      (mul_le_mul_of_nonneg_left (by nlinarith : U ≤ U^2) hR.le)
  have hv : l1 (dyadicIoc L) lam ≤ 2*L*(R*U) :=
    (divisor_first hL (by linarith) hlam).trans
      (mul_le_mul hl₂ (small_log (m:=2^r) hx hl₁ hl₃ hjb hJ)
        (by have := Real.log_nonneg (by exact_mod_cast hl₁ : 1 ≤ (⌊2*L⌋₊:ℝ)); positivity)
        (by positivity))
  have hw : mass (initial N) (convSeq K L η lam) ≤ 4*K*L*(R*U) :=
    (divisor_energy hN (by linarith : 0 ≤ 2*B₀+1)
      (convSeq_divisorBounded hK hL (by linarith) hη hlam)).trans
      (mul_le_mul hN₁ (small_log (m:=2^(2*t)) hx hN hN₂ hjc hJ)
        (by have := Real.log_nonneg (by exact_mod_cast hN : 1 ≤ (N:ℝ)); positivity)
        (by positivity))
  have hz : ∀ i ∈ dyadicIoc K, ∀ n ∈ dyadicIoc L, i*n ∈ initial N := by
    intro i hi n hn
    obtain ⟨h₀,h₁'⟩ := mem_Ioc.mp (mul_mem_Ioc_four hK₀.le hL₀.le hi hn)
    unfold initial N
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  have hs : UniformSW (dyadicIoc K) η d r (C*K/U^11) :=
    restricted_SW hB₀ hε hx hk hJ₁ d hsw
  have hnn : 0 ≤ mass (initial N) (convSeq K L η lam) := sum_nonneg fun _ _ => sq_nonneg _
  simp_rw [variance_cut hK hL η lam]
  apply (weighted_variance hQN (by positivity : 0 < U^4) (convSeq K L η lam)).trans
  apply (add_le_add (mul_le_mul_of_nonneg_left (convolution_bdh hz hs hd Q lam)
    (by positivity : 0 ≤ U^4)) le_rfl).trans
  apply (scalar_cost hK₀ hL₀ hC hR hU₀ (Nat.cast_nonneg Q) hQ (Nat.cast_nonneg N) hN₁ hd₁ hd₂
    (l1_nonneg _ _) hv hnn hw h₁ h₂ h₃).trans
  exact div_le_div_of_nonneg_left (mul_nonneg (logCost_pos hR C).le (sq_nonneg _))
    (by positivity) (Real.rpow_le_rpow_of_exponent_le hx₁ (le_add_of_nonneg_right (Nat.cast_nonneg j)))

end
end MaynardReduction.TripleBDH
