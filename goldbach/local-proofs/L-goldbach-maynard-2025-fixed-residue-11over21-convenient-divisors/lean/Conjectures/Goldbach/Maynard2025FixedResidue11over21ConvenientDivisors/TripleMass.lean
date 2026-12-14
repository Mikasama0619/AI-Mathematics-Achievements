import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleOuter
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TriplePoisson
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.E2Diagonal
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PacketPoisson
import Mathlib.Data.Nat.Log

/- Section 18. Enlarge the outer support only at the nonnegative
square. Retain the signs and both h variables throughout the CRT split. -/
namespace MaynardReduction.TripleCRT
open Finset Erdos287
open scoped Classical
noncomputable section

def pack (p : (ℕ × ℕ) × ℤ) : Entry := ⟨p.1.1,p.1.2,p.2⟩
def entries (Z : Finset (ℕ × ℕ)) (J : Finset ℤ) := (Z ×ˢ J).image pack

theorem pack_injective : Function.Injective pack := by
  have h : Function.LeftInverse (fun i : Entry => ((i.e,i.n),i.h)) pack := fun _ => rfl
  exact h.injective

def amplitude (q : Column → ℂ) (L : ℕ × ℕ → ℂ) (W : ℤ → ℂ) (k : ℕ) (i : Entry) :=
  (q (k,i.e,i.n) * L (i.e,i.n)) * W i.h

theorem packet_rows (Z : Finset (ℕ × ℕ)) (J : Finset ℤ) (a : ℤ)
    (L : ℕ × ℕ → ℂ) (W : ℤ → ℂ) (Q M u : ℝ) (q : Column → ℂ) (x : Site) :
    packet Z J a L W Q M u q x =
      ∑ i ∈ entries Z J, amplitude q L (fun h => profile Q M u h * W h) x.1.k i *
        @row x.1.c x.1.k x.2 x.1.nz a i := by
  rw [entries,sum_image pack_injective.injOn,sum_product]
  rfl

def averagedTransformed (V : Finset ℕ) (γ : ℕ → ℝ) (k : ℕ) (a : ℤ) (D : ℝ) (i j : Entry) :=
  ∑ c ∈ V, if hc : 0 < c then
    let _ : NeZero c := ⟨hc.ne'⟩
    (γ c:ℂ) * transformed c k a D i j else 0

def directSigned (K V : Finset ℕ) (γ : ℕ → ℝ) (a : ℤ) (D : ℝ) (I : Finset Entry)
    (w : ℕ → Entry → ℂ) :=
  ∑ k ∈ K, ∑ p ∈ I ×ˢ I, (w k p.1 * star (w k p.2)) *
    averagedTransformed V γ k a D p.1 p.2

def pad (γ : ℕ → ℝ) (D : ℝ) (Z : Finset (ℕ × ℕ)) (J : Finset ℤ) (a : ℤ)
    (L : ℕ × ℕ → ℂ) (W : ℤ → ℂ) (Q M u : ℝ) (q : Column → ℂ) (r : ℕ × ℕ × ℕ) :=
  if hc : 0 < r.2.1 then
    γ r.2.1 * (DICutoff.phi DICutoff.order ((r.2.2:ℝ)/D) *
      ‖packet Z J a L W Q M u q (⟨r.1,r.2.1,⟨hc.ne'⟩⟩,r.2.2)‖^2)
  else 0

variable {X : Finset Site} {K V : Finset ℕ} {Z : Finset (ℕ × ℕ)}
  {γ : ℕ → ℝ} {D : ℝ}

set_option maxHeartbeats 900000 in
theorem pad_signed (hk : ∀ k ∈ K, 0 < k) (hc : ∀ c ∈ V, 0 < c)
    (he : ∀ z ∈ Z, 0 < z.1) (hD : 0 < D)
    (J : Finset ℤ) (a : ℤ) (L : ℕ × ℕ → ℂ) (W : ℤ → ℂ) (Q M u : ℝ) (q : Column → ℂ) :
    ((∑ r ∈ K ×ˢ V ×ˢ Icc 1 ⌊5*D⌋₊, pad γ D Z J a L W Q M u q r:ℝ):ℂ) =
      directSigned K V γ a D (entries Z J) (amplitude q L (fun h => profile Q M u h * W h)) := by
  have hi : ∀ i ∈ entries Z J, 0 < i.e := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    exact he p.1 (mem_product.mp hp).1
  rw [sum_product,Complex.ofReal_sum,directSigned]
  apply sum_congr rfl
  intro k hkin
  rw [sum_product,Complex.ofReal_sum]
  simp_rw [averagedTransformed,mul_sum]
  rw [sum_comm (s:=entries Z J ×ˢ entries Z J) (t:=V)]
  apply sum_congr rfl
  intro c hcin
  have hp := hc c hcin
  let _ : NeZero c := ⟨hp.ne'⟩
  simp only [pad,dite_eq_left hp,packet_rows]
  rw [← mul_sum,Complex.ofReal_mul]
  let w := amplitude q L (fun h => profile Q M u h * W h)
  change (γ c:ℂ) * (square c k a D (entries Z J) (w k):ℂ) = _
  rw [square_poisson (hk k hkin) hD a hi,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  unfold w
  ring

set_option maxHeartbeats 1000000 in
theorem packetMass_le_signed (hk : ∀ k ∈ K, 0 < k) (hc : ∀ c ∈ V, 0 < c)
    (he : ∀ z ∈ Z, 0 < z.1) (hD : 0 < D) (hg : ∀ c ∈ V, 0 ≤ γ c)
    (hx : ∀ x ∈ X, x.1.k ∈ K ∧ x.1.c ∈ V ∧ 1 ≤ γ x.1.c ∧ D ≤ (x.2:ℝ) ∧ (x.2:ℝ) ≤ 4*D)
    (J : Finset ℤ) (a : ℤ) (L : ℕ × ℕ → ℂ) (W : ℤ → ℂ) (Q M u : ℝ) (q : Column → ℂ) :
    packetMass X Z J a L W Q M u q ≤
      ‖directSigned K V γ a D (entries Z J) (amplitude q L (fun h => profile Q M u h * W h))‖ := by
  let f (x : Site) := (x.1.k,x.1.c,x.2)
  let T := K ×ˢ V ×ˢ Icc 1 ⌊5*D⌋₊
  have hf : Function.Injective f := by
    rintro ⟨⟨k,c,h⟩,d⟩ ⟨⟨k',c',h'⟩,d'⟩ heq
    simp only [f,Prod.mk.injEq] at heq
    obtain ⟨rfl,rfl,rfl⟩ := heq
    rfl
  have ht : X.image f ⊆ T := by
    intro r hr
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hr
    obtain ⟨h₁,h₂,_,h₃,h₄⟩ := hx x hx'
    exact mem_product.mpr ⟨h₁,mem_product.mpr ⟨h₂,mem_Icc.mpr
      ⟨Nat.cast_pos.mp (hD.trans_le h₃),Nat.le_floor (by linarith)⟩⟩⟩
  rw [← pad_signed hk hc he hD,Complex.norm_real,Real.norm_eq_abs]
  apply le_trans _ (le_abs_self _)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=pad γ D Z J a L W Q M u q) ht ?_)
  · rw [sum_image hf.injOn]
    apply sum_le_sum
    intro x hxin
    obtain ⟨_,h₂,h₃,h₄,h₅⟩ := hx x hxin
    have hp : (x.2:ℝ)/D ∈ Set.Icc (1:ℝ) 4 :=
      ⟨(one_le_div hD).mpr h₄,(div_le_iff₀ hD).mpr h₅⟩
    simp only [f,pad,dite_eq_left (hc _ h₂),DICutoff.phi_eq_one hp,one_mul]
    exact le_mul_of_one_le_left (sq_nonneg _) h₃
  intro r hr _
  have hcin := (mem_product.mp (mem_product.mp hr).2).1
  rw [pad,dite_eq_left (hc _ hcin)]
  exact mul_nonneg (hg _ hcin) (mul_nonneg (DICutoff.phi_bounds _ _).1 (sq_nonneg _))

abbrev Label := ℕ × (ℕ × ℕ) × (ℕ × ℕ)

def validLabels (K : Finset ℕ) (Z : Finset (ℕ × ℕ)) :=
  (K ×ˢ Z ×ˢ Z).filter (fun p => Compatible p.1 p.2.1.1 p.2.2.1 p.2.1.2 p.2.2.2)

def labelWeight (q : Column → ℂ) (L : ℕ × ℕ → ℂ) (p : Label) :=
  (q (p.1,p.2.1)*L p.2.1) * star (q (p.1,p.2.2)*L p.2.2)

def signedPair (V : Finset ℕ) (γ : ℕ → ℝ) (a : ℤ) (D : ℝ) (J : Finset ℤ)
    (W : ℤ → ℂ) (p : Label) :=
  ∑ h ∈ J, ∑ j ∈ J, W h * star (W j) *
    averagedTransformed V γ p.1 a D ⟨p.2.1.1,p.2.1.2,h⟩ ⟨p.2.2.1,p.2.2.2,j⟩

theorem averaged_zero {k : ℕ} {i j : Entry}
    (hi : ¬Compatible k i.e j.e i.n j.n) (V : Finset ℕ) (γ : ℕ → ℝ) (a : ℤ) (D : ℝ) :
    averagedTransformed V γ k a D i j = 0 := by
  apply sum_eq_zero
  intro c _
  have hn : ¬Accepted c k i j := fun h => hi h.cond
  split
  · simp [transformed,hn]
  · rfl

set_option maxHeartbeats 1000000 in
theorem signed_eq_labels (K V : Finset ℕ) (γ : ℕ → ℝ) (a : ℤ) (D : ℝ)
    (Z : Finset (ℕ × ℕ)) (J : Finset ℤ) (q : Column → ℂ) (L : ℕ × ℕ → ℂ) (W : ℤ → ℂ) :
    directSigned K V γ a D (entries Z J) (amplitude q L W) =
      ∑ p ∈ validLabels K Z, labelWeight q L p * signedPair V γ a D J W p := by
  rw [directSigned,validLabels,sum_filter,sum_product]
  apply sum_congr rfl
  intro k _
  rw [sum_product,sum_product (s:=Z)]
  simp_rw [entries,sum_image pack_injective.injOn,sum_product]
  apply sum_congr rfl
  intro z _
  rw [sum_comm (s:=J) (t:=Z)]
  apply sum_congr rfl
  intro w _
  by_cases ht : Compatible k z.1 w.1 z.2 w.2
  · simp only [ht,ite_true,signedPair,labelWeight,amplitude,pack,mul_sum]
    apply sum_congr rfl
    intro h _
    apply sum_congr rfl
    intro j _
    rw [star_mul]
    ring
  · simp only [ht,ite_false]
    apply sum_eq_zero
    intro h _
    apply sum_eq_zero
    intro j _
    rw [averaged_zero (k:=k) (i:=pack (z,h)) (j:=pack (w,j)) ht,mul_zero]

theorem packetMass_le_labels (hk : ∀ k ∈ K, 0 < k) (hc : ∀ c ∈ V, 0 < c)
    (he : ∀ z ∈ Z, 0 < z.1) (hD : 0 < D) (hg : ∀ c ∈ V, 0 ≤ γ c)
    (hx : ∀ x ∈ X, x.1.k ∈ K ∧ x.1.c ∈ V ∧ 1 ≤ γ x.1.c ∧ D ≤ (x.2:ℝ) ∧ (x.2:ℝ) ≤ 4*D)
    (J : Finset ℤ) (a : ℤ) (L : ℕ × ℕ → ℂ) (W : ℤ → ℂ) (Q M u : ℝ) (q : Column → ℂ) :
    packetMass X Z J a L W Q M u q ≤
      ‖∑ p ∈ validLabels K Z, labelWeight q L p *
        signedPair V γ a D J (fun h => profile Q M u h * W h) p‖ := by
  rw [← signed_eq_labels]
  exact packetMass_le_signed hk hc he hD hg hx J a L W Q M u q

end
end MaynardReduction.TripleCRT

/- Section 18. Consume the actual signed mass, with q independent of
the two h variables, in the physical diagonal and off-diagonal theorem. -/
namespace MaynardReduction.TripleCRT
open Finset TripleSpectrum TripleSpectrum.Raised
open scoped Classical
noncomputable section

def tag (p : Label) : CRTLabel :=
  ⟨p.1,p.2.1.1,p.2.2.1,p.2.1.2,p.2.2.2,1⟩

theorem tag_injective : Function.Injective tag := by
  have hi : Function.LeftInverse (fun x : CRTLabel => (x.k,(x.e₁,x.n₁),(x.e₂,x.n₂))) tag :=
    fun _ => rfl
  exact hi.injective

def shell (H : ℕ) (h : ℤ) : ℂ := (dyadPhi ((h:ℝ)/H):ℂ)
def twist (Q M u : ℝ) := -(M*u/Q)

theorem twist_bound {Q M u : ℝ} (hQ : 0 < Q) (hM : 0 ≤ M) (hu : |u| ≤ 5) :
    |twist Q M u| ≤ 5*M/Q := by
  rw [twist,abs_neg,abs_div,abs_mul,abs_of_nonneg hM,abs_of_pos hQ,mul_comm (5:ℝ)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu hM) hQ.le

theorem profile_shell (H : ℕ) (Q M u : ℝ) (h : ℤ) :
    profile Q M u h * shell H h = positiveFreqWeight H (twist Q M u) h := by
  rw [profile,shell,positiveFreqWeight,mul_comm]
  have he : -((h:ℝ)*M/Q*u) = (h:ℝ)*twist Q M u := by unfold twist; ring
  rw [he,FactorRow.circle,Raised.Additive.phase,mul_comm _ Complex.I]

theorem pair_to_spectrum (a : ℤ) (H : ℕ) (Q M u C D : ℝ) (p : Label) :
    signedPair (Icc 1 ⌊5*C⌋₊) (fun c => cWeight ((c:ℝ)/C)) a D
        (positiveFreq H) (fun h => profile Q M u h * shell H h) p =
      physicalDiag (tag p) a H (twist Q M u) C D + physicalOff (tag p) a H (twist Q M u) C D := by
  rw [← physical_row_split]
  unfold signedPair
  simp_rw [profile_shell]
  rfl

def diagonalBudget (K E N : Finset ℕ) (H : ℕ) (C D T B : ℝ) :=
  ((K.card : ℝ) * (2*H) * E.card * N.card * (diagTau K E N H : ℝ)^2) *
    (B^2 * (Raised.Additive.positiveBudget^2 * (40*D*(1+5*C/T))))

def signedOff (K : Finset ℕ) (Z : Finset (ℕ × ℕ)) (q : Column → ℂ) (L : ℕ × ℕ → ℂ)
    (a : ℤ) (H : ℕ) (ω C D : ℝ) :=
  ∑ p ∈ validLabels K Z, labelWeight q L p * physicalOff (tag p) a H ω C D

theorem label_norm_bound {K : Finset ℕ} {Z : Finset (ℕ × ℕ)}
    {B : ℝ} {L : ℕ × ℕ → ℂ} {q : Column → ℂ}
    (hB : 0 ≤ B) (hL : ∀ z ∈ Z, ‖L z‖ ≤ B) (hq : ∀ i, ‖q i‖ ≤ 1)
    (p : Label) (hm : p ∈ validLabels K Z) : ‖labelWeight q L p‖ ≤ B^2 := by
  have hcol (z : ℕ × ℕ) (h : z ∈ Z) : ‖q (p.1,z) * L z‖ ≤ B := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hq _)).trans (hL z h)
  obtain ⟨hz₁,hz₂⟩ := mem_product.mp (mem_product.mp (mem_filter.mp hm).1).2
  rw [labelWeight,norm_mul,norm_star,sq]
  exact mul_le_mul (hcol _ hz₁) (hcol _ hz₂) (norm_nonneg _) hB

set_option maxHeartbeats 1400000 in
theorem packetMass_le_spectrum {K E N : Finset ℕ} {X : Finset Site} {Z : Finset (ℕ × ℕ)}
    {a : ℤ} {C D T B : ℝ} {L : ℕ × ℕ → ℂ} {q : Column → ℂ}
    (ha : a ≠ 0) (hk : ∀ k ∈ K, 0 < k) (hz : Z ⊆ E ×ˢ N)
    (he : ∀ z ∈ Z, 0 < z.1) (hn : ∀ z ∈ Z, 0 < z.2)
    (hC : 0 < C) (hD : 0 < D) (hT : 0 < T)
    (hl : ∀ k ∈ K, ∀ z ∈ Z, T ≤ ((k*z.1:ℕ):ℝ))
    (hx : ∀ x ∈ X, x.1.k ∈ K ∧ C ≤ (x.1.c:ℝ) ∧ (x.1.c:ℝ) ≤ 4*C ∧
      D ≤ (x.2:ℝ) ∧ (x.2:ℝ) ≤ 4*D)
    (hB : 0 ≤ B) (hL : ∀ z ∈ Z, ‖L z‖ ≤ B) (hq : ∀ i, ‖q i‖ ≤ 1)
    (H : ℕ) (Q M u : ℝ) :
    packetMass X Z (positiveFreq H) a L (shell H) Q M u q ≤
      diagonalBudget K E N H C D T B + ‖signedOff K Z q L a H (twist Q M u) C D‖ := by
  let V := Icc 1 ⌊5*C⌋₊
  let γ (c : ℕ) := cWeight ((c:ℝ)/C)
  have hc : ∀ c ∈ V, 0 < c := fun _ hm => (mem_Icc.mp hm).1
  have hx' : ∀ x ∈ X, x.1.k ∈ K ∧ x.1.c ∈ V ∧ 1 ≤ γ x.1.c ∧ D ≤ (x.2:ℝ) ∧ (x.2:ℝ) ≤ 4*D := by
    intro x hi
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hx x hi
    exact ⟨h₁,mem_Icc.mpr ⟨Nat.cast_pos.mp (hC.trans_le h₂),Nat.le_floor (by linarith)⟩,
      cWeight_ge_one_of_Icc ⟨(one_le_div hC).mpr h₂,(div_le_iff₀ hC).mpr h₃⟩,h₄,h₅⟩
  have hp (p : Label) (hm : p ∈ validLabels K Z) :
      p.1 ∈ K ∧ p.2.1 ∈ Z ∧ p.2.2 ∈ Z := by
    have hh := mem_product.mp (mem_filter.mp hm).1
    exact ⟨hh.1,mem_product.mp hh.2⟩
  have hb (p : Label) (hm : p ∈ validLabels K Z) : DiagBox K E N (tag p) := by
    obtain ⟨hk',hz₁,hz₂⟩ := hp p hm
    exact ⟨hk',(mem_product.mp (hz hz₁)).1,(mem_product.mp (hz hz₂)).2,hk _ hk',
      he _ hz₁,he _ hz₂,hn _ hz₁,hn _ hz₂,rfl⟩
  have hd := physicalDiag_bound (validLabels K Z) tag (labelWeight q L) ha H (twist Q M u)
    hb tag_injective.injOn hC hD hT (fun p hm => hl _ (hp p hm).1 _ (hp p hm).2.1)
    (sq_nonneg B) (label_norm_bound hB hL hq)
  have hs := packetMass_le_labels (γ:=γ) hk hc he hD (fun c _ => cWeight_nonneg _) hx'
    (positiveFreq H) a L (shell H) Q M u q
  unfold V γ at hs
  simp_rw [pair_to_spectrum,mul_add,sum_add_distrib] at hs
  exact hs.trans ((norm_add_le _ _).trans (add_le_add hd le_rfl))

end
end MaynardReduction.TripleCRT

/- Section 18. Build spectral windows on actual dyadic arithmetic cells.
Both diagonal and off-diagonal rows obey r₂ = n₀ u v. The only further
dyadic key needed for the first coordinate is S n₀, not the full label. -/
namespace MaynardReduction.TripleSpectrum
open Finset Raised.Double
open scoped Classical
noncomputable section

structure Cell where
  R : ℝ
  E : ℝ
  N : ℝ
  E₀ : ℝ
  N₀ : ℝ
  C : ℝ
  D : ℝ
  W : ℝ
  hr : 0 < R
  he : 0 < E
  hn : 0 < N
  he₀ : 0 < E₀
  hn₀ : 0 < N₀
  hc : 0 < C
  hd : 0 < D
  hw : 0 ≤ W

namespace Cell

def L (b : Cell) := max 1 (b.E*b.N/(b.E₀*b.N₀))

theorem L_ge (b : Cell) : 1 ≤ b.L := le_max_left _ _
theorem L_pos (b : Cell) : 0 < b.L := zero_lt_one.trans_le b.L_ge

def interval (X : ℝ) (n : ℕ) : Prop := X ≤ (n:ℝ) ∧ (n:ℝ) ≤ 2*X

structure Row (b : Cell) (x : CRTLabel) : Prop where
  crt : TripleCRT.Compatible x.k x.e₁ x.e₂ x.n₁ x.n₂
  k : interval b.R x.k
  e₁ : interval b.E x.e₁
  e₂ : interval b.E x.e₂
  n₁ : interval b.N x.n₁
  n₂ : interval b.N x.n₂
  e₀ : interval b.E₀ x.e₀
  n₀ : interval b.N₀ x.n₀
  big : 1 < x.n₁

variable {b : Cell} {x : CRTLabel}

private theorem cross {e n s t u : ℕ} (he : interval b.E e) (hn : interval b.N n)
    (hs : interval b.E₀ s) (ht : interval b.N₀ t) (hu : u * (s*t) = e*n) :
    b.L ≤ 4*(u:ℝ) ∧ (u:ℝ) ≤ 4*b.L := by
  have hE := b.he
  have hN := b.hn
  have hT := mul_pos b.he₀ b.hn₀
  have heq : (u:ℝ)*((s:ℝ)*t) = (e:ℝ)*n := by exact_mod_cast hu
  have hup : 1 ≤ u := Nat.one_le_iff_ne_zero.mpr (fun hz => by
    rw [hz,Nat.cast_zero,zero_mul] at heq
    exact (mul_pos (hE.trans_le he.1) (hN.trans_le hn.1)).ne heq)
  constructor
  · refine max_le ?_ ((div_le_iff₀ hT).mpr ?_)
    · have : (1:ℝ) ≤ u := by exact_mod_cast hup
      linarith
    calc
      _ ≤ (e:ℝ)*n := mul_le_mul he.1 hn.1 hN.le (Nat.cast_nonneg _)
      _ = (u:ℝ)*((s:ℝ)*t) := heq.symm
      _ ≤ (u:ℝ)*(2*b.E₀*(2*b.N₀)) := mul_le_mul_of_nonneg_left
        (mul_le_mul hs.2 ht.2 (Nat.cast_nonneg _) (by linarith [b.he₀])) (Nat.cast_nonneg _)
      _ = _ := by ring
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
  rw [← mul_div_assoc,le_div_iff₀ hT]
  calc
    _ ≤ (u:ℝ)*((s:ℝ)*t) := mul_le_mul_of_nonneg_left
      (mul_le_mul hs.1 ht.1 b.hn₀.le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    _ = (e:ℝ)*n := heq
    _ ≤ 2*b.E*(2*b.N) := mul_le_mul he.2 hn.2 (Nat.cast_nonneg _) (by positivity)
    _ = _ := by ring

theorem Row.axes (h : b.Row x) :
    (b.L ≤ 4*(x.u:ℝ) ∧ (x.u:ℝ) ≤ 4*b.L) ∧
    (b.L ≤ 4*(x.v:ℝ) ∧ (x.v:ℝ) ≤ 4*b.L) := by
  constructor
  · apply cross h.e₁ h.n₂ h.e₀ h.n₀
    unfold CRTLabel.u TripleCRT.leftIndex CRTLabel.e₀ CRTLabel.n₀
    rw [mul_mul_mul_comm,Nat.div_mul_cancel (Nat.gcd_dvd_left _ _),
      Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)]
  · apply cross h.e₂ h.n₁ h.e₀ h.n₀
    unfold CRTLabel.v TripleCRT.rightIndex CRTLabel.e₀ CRTLabel.n₀
    rw [mul_mul_mul_comm,Nat.div_mul_cancel (Nat.gcd_dvd_right _ _),
      Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]

theorem Row.block_bounds (h : b.Row x) :
    b.R*b.E^2/(2*b.E₀) ≤ (x.B:ℝ) ∧ (x.B:ℝ) ≤ 8*b.R*b.E^2/b.E₀ := by
  have hB : x.B*x.e₀ = x.k * (x.e₁*x.e₂) := by
    unfold CRTLabel.B TripleCRT.block CRTLabel.e₀
    rw [mul_assoc,mul_comm (Nat.lcm _ _),Nat.gcd_mul_lcm]
  have heq : (x.B:ℝ)*x.e₀ = (x.k:ℝ)*((x.e₁:ℝ)*x.e₂) := by exact_mod_cast hB
  have hE := b.he
  have hE₀ := b.he₀
  have hR := b.hr
  constructor
  · rw [div_le_iff₀ (by positivity),sq]
    calc
      _ ≤ (x.k:ℝ)*((x.e₁:ℝ)*x.e₂) :=
        mul_le_mul h.k.1 (mul_le_mul h.e₁.1 h.e₂.1 hE.le (Nat.cast_nonneg _))
          (by positivity) (Nat.cast_nonneg _)
      _ = (x.B:ℝ)*x.e₀ := heq.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h.e₀.2 (Nat.cast_nonneg _)
  rw [le_div_iff₀ hE₀]
  calc
    _ ≤ (x.B:ℝ)*x.e₀ := mul_le_mul_of_nonneg_left h.e₀.1 (Nat.cast_nonneg _)
    _ = (x.k:ℝ)*((x.e₁:ℝ)*x.e₂) := heq
    _ ≤ 2*b.R*(2*b.E*(2*b.E)) :=
      mul_le_mul h.k.2 (mul_le_mul h.e₁.2 h.e₂.2 (Nat.cast_nonneg _) (by positivity))
        (by positivity) (by positivity)
    _ = _ := by ring

theorem Row.tower_eq (h : b.Row x) : x.r₂ = x.n₀ * x.u * x.v := by
  have hl : Nat.lcm x.n₁ x.n₂ =
      Nat.gcd x.n₁ x.n₂ * (x.n₁ / Nat.gcd x.n₁ x.n₂) * (x.n₂ / Nat.gcd x.n₁ x.n₂) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left x.n₂ (zero_lt_one.trans h.big))
    rw [Nat.gcd_mul_lcm]
    calc
      _ = (Nat.gcd x.n₁ x.n₂ * (x.n₁ / Nat.gcd x.n₁ x.n₂)) *
          (Nat.gcd x.n₁ x.n₂ * (x.n₂ / Nat.gcd x.n₁ x.n₂)) := by
        rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _), Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
      _ = _ := by ring
  unfold CRTLabel.r₂ CRTLabel.n₀ CRTLabel.u CRTLabel.v TripleCRT.tower
    TripleCRT.leftIndex TripleCRT.rightIndex
  rw [hl]
  ring

def radius (z : Bool × ℕ) : ℝ := 2^z.2
theorem radius_pos (z : Bool × ℕ) : 0 < radius z := by unfold radius; positivity

def key (x : CRTLabel) : Bool × ℕ := (decide (x.n₁ = x.n₂),Nat.log 2 (x.S*x.n₀))

theorem Row.span (h : b.Row x) (hs : 0 < x.S) :
    interval (radius (key x)) (x.S*x.n₀) := by
  have hp : 0 < x.n₀ := Nat.cast_pos.mp (b.hn₀.trans_le h.n₀.1)
  have hpos := Nat.mul_pos hs hp
  have h₁ := Nat.pow_log_le_self 2 hpos.ne'
  have h₂ := (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (x.S*x.n₀)).le
  rw [pow_succ'] at h₂
  change (2:ℝ)^Nat.log 2 (x.S*x.n₀) ≤ ((x.S*x.n₀:ℕ):ℝ) ∧
    ((x.S*x.n₀:ℕ):ℝ) ≤ 2*(2:ℝ)^Nat.log 2 (x.S*x.n₀)
  exact ⟨by exact_mod_cast h₁,by exact_mod_cast h₂⟩

/- In an unequal row the common residue fixes n modulo k e₀.
It combines with divisibility by n₀, so their full product fits
inside the length N of the original n-interval. -/
theorem Row.unequal_gap (h : b.Row x) (hne : x.n₁ ≠ x.n₂) :
    (x.k:ℝ)*x.e₀*x.n₀ ≤ b.N := by
  have hc : (x.k*x.e₀).Coprime x.n₀ := ((h.crt.u₁.coprime_dvd_left
    (Nat.gcd_dvd_left x.n₁ x.n₂)).coprime_dvd_right
      (Nat.mul_dvd_mul_left _ (Nat.gcd_dvd_left x.e₁ x.e₂))).symm
  have hz : x.n₁ ≡ x.n₂ [MOD x.n₀] := (Nat.gcd_dvd_left x.n₁ x.n₂).modEq_zero_nat.trans
    (Nat.gcd_dvd_right x.n₁ x.n₂).modEq_zero_nat.symm
  have ht := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨h.crt.same,hz⟩
  rcases lt_or_gt_of_ne hne with hl | hl
  · have hh := Nat.le_of_dvd (Nat.sub_pos_of_lt hl) ht.dvd'
    have hh' : ((x.k*x.e₀*x.n₀:ℕ):ℝ) ≤ ((x.n₂-x.n₁:ℕ):ℝ) := by exact_mod_cast hh
    rw [Nat.cast_sub hl.le,Nat.cast_mul,Nat.cast_mul] at hh'
    linarith [h.n₁.1,h.n₂.2]
  · have hh := Nat.le_of_dvd (Nat.sub_pos_of_lt hl) ht.symm.dvd'
    have hh' : ((x.k*x.e₀*x.n₀:ℕ):ℝ) ≤ ((x.n₁-x.n₂:ℕ):ℝ) := by exact_mod_cast hh
    rw [Nat.cast_sub hl.le,Nat.cast_mul,Nat.cast_mul] at hh'
    linarith [h.n₂.1,h.n₁.2]

theorem Row.unequal_size (h : b.Row x) (hne : x.n₁ ≠ x.n₂) :
    b.R*b.E₀*b.N₀ ≤ b.N :=
  (mul_le_mul (mul_le_mul h.k.1 h.e₀.1 b.he₀.le (Nat.cast_nonneg _))
    h.n₀.1 b.hn₀.le (by positivity)).trans (h.unequal_gap hne)

theorem Row.unequal_length (h : b.Row x) (hne : x.n₁ ≠ x.n₂) (he : 1 ≤ b.E) :
    b.L = b.E*b.N/(b.E₀*b.N₀) := by
  have hk : (1:ℝ) ≤ x.k := by exact_mod_cast Nat.succ_le_of_lt h.crt.hk
  apply max_eq_right
  apply (one_le_div (mul_pos b.he₀ b.hn₀)).mpr
  calc
    _ = 1*b.E₀*b.N₀ := by rw [one_mul]
    _ ≤ (x.k:ℝ)*x.e₀*x.n₀ :=
      mul_le_mul (mul_le_mul hk h.e₀.1 b.he₀.le (Nat.cast_nonneg _))
        h.n₀.1 b.hn₀.le (by positivity)
    _ ≤ b.N := h.unequal_gap hne
    _ ≤ _ := le_mul_of_one_le_left b.hn.le he

theorem Row.radius_le (h : b.Row x) (hs : 0 < x.S) (hd : x.S ∣ x.B)
    (hc : x.r₂.Coprime x.S) : radius (key x) ≤ 8*b.R*b.E₀*b.N₀ := by
  have hb : x.B = x.k*x.e₀*(x.e₁/x.e₀)*(x.e₂/x.e₀) := by
    unfold CRTLabel.B TripleCRT.block CRTLabel.e₀
    rw [Nat.lcm_eq_mul_div,Nat.mul_div_assoc x.e₁ (Nat.gcd_dvd_right _ _),
      mul_assoc x.k (Nat.gcd _ _) (x.e₁ / _),Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),mul_assoc]
  rw [hb] at hd
  have hc' : x.S.Coprime (Nat.lcm x.n₁ x.n₂ * (x.e₁/x.e₀) * (x.e₂/x.e₀)) := hc.symm
  obtain ⟨hc₁,hc₂⟩ := Nat.coprime_mul_iff_right.mp hc'
  have ht : x.S ∣ x.k*x.e₀ := (Nat.coprime_mul_iff_right.mp hc₁).2.dvd_of_dvd_mul_right
    (hc₂.dvd_of_dvd_mul_right hd)
  have he : 0 < x.e₀ := Nat.cast_pos.mp (b.he₀.trans_le h.e₀.1)
  have hs' : (x.S:ℝ) ≤ (x.k:ℝ)*x.e₀ := by exact_mod_cast Nat.le_of_dvd (Nat.mul_pos h.crt.hk he) ht
  have hr := b.hr
  have he₀ := b.he₀
  have hn := b.hn₀
  have hh := (h.span hs).1
  rw [Nat.cast_mul] at hh
  calc
    _ ≤ (x.S:ℝ)*x.n₀ := hh
    _ ≤ 2*b.R*(2*b.E₀)*(2*b.N₀) :=
      mul_le_mul (hs'.trans (mul_le_mul h.k.2 h.e₀.2 (Nat.cast_nonneg _) (by positivity)))
        h.n₀.2 (Nat.cast_nonneg _) (by positivity)
    _ = _ := by ring

theorem Row.radius_lower (h : b.Row x) (hs : 0 < x.S) :
    b.N₀ ≤ 2 * radius (key x) := by
  have hh := (h.span hs).2
  rw [Nat.cast_mul] at hh
  have hu : (1:ℝ) ≤ x.S := by exact_mod_cast Nat.succ_le_of_lt hs
  exact h.n₀.1.trans ((le_mul_of_one_le_left (Nat.cast_nonneg _) hu).trans hh)

theorem Row.ranges (h : b.Row x) (hs : 0 < x.S) :
    b.N₀*b.L^2/16 ≤ (x.r₂:ℝ) ∧ (x.r₂:ℝ) ≤ 32*b.N₀*b.L^2 ∧
    radius (key x)*b.L^2/16 ≤ ((x.r₂*x.S:ℕ):ℝ) := by
  obtain ⟨⟨hu,hU⟩,⟨hv,hV⟩⟩ := h.axes
  have hL := b.L_pos
  have hN := b.hn₀
  have hlow {m t : ℝ} (ht : 0 < t) (hm : t ≤ m) :
      t*b.L^2/16 ≤ m*x.u*x.v := by
    calc
      _ = t*b.L*b.L/16 := by ring
      _ ≤ m*(4*x.u)*(4*x.v)/16 := by
        have : 0 < m := ht.trans_le hm
        gcongr
      _ = _ := by ring
  rw [h.tower_eq]
  push_cast
  refine ⟨hlow b.hn₀ h.n₀.1,?_,?_⟩
  · calc
      _ ≤ (2*b.N₀)*(4*b.L)*(4*b.L) := by
        have hn := h.n₀.2
        gcongr
      _ = _ := by ring
  · have hspan := (h.span hs).1
    rw [Nat.cast_mul] at hspan
    exact (hlow (radius_pos _) hspan).trans_eq (by ring)

def window (b : Cell) (z : Bool × ℕ) : SpectralWindow where
  C := b.C
  D := b.D
  Bmin := b.R*b.E^2/(2*b.E₀)
  Bmax := 8*b.R*b.E^2/b.E₀
  M := radius z*b.L^2/16
  weight := b.W
  low := Real.sqrt (b.N₀*b.L^2/16)*b.C
  high := Real.sqrt (32*b.N₀*b.L^2)*b.C
  Cpos := b.hc
  Dpos := b.hd
  bpos := div_pos (mul_pos b.hr (pow_pos b.he 2)) (mul_pos (by norm_num) b.he₀)
  Bpos := div_pos (mul_pos (mul_pos (by norm_num) b.hr) (pow_pos b.he 2)) b.he₀
  Mpos := div_pos (mul_pos (radius_pos _) (pow_pos b.L_pos 2)) (by norm_num)
  wnn := b.hw
  low_nn := mul_nonneg (Real.sqrt_nonneg _) b.hc.le
  high_nn := mul_nonneg (Real.sqrt_nonneg _) b.hc.le

def sector (b : Cell) (z : Bool × ℕ) : Sector :=
  ⟨b.window z,z.1,b.N₀,radius z,b.hn₀,radius_pos z⟩

theorem Row.fits (h : b.Row x) (hs : 0 < x.S) (hd : x.S ∣ x.B)
    (hc : x.r₂.Coprime x.S) {w : ℂ} (hw : ‖w‖ ≤ b.W) :
    (b.sector (key x)).Fits b.L x w := by
  obtain ⟨hmin,hmax,hm⟩ := h.ranges hs
  obtain ⟨⟨hu,hU⟩,⟨hv,hV⟩⟩ := h.axes
  have hl := h.block_bounds
  refine ⟨⟨hl.1,hl.2,hm,
    mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hmin) b.hc.le,
    mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hmax) b.hc.le,hw⟩,hd,?_,?_,?_,?_⟩
  · intro f
    change TripleBox b.N₀ b.L (x.band false f)
    cases f
    · simpa only [CRTLabel.band,CRTLabel.dilation,Bool.false_eq_true,ite_false,one_mul]
        using (show TripleBox b.N₀ b.L (x.n₀,x.v,x.u) from ⟨h.n₀.1,h.n₀.2,hv,hV,hu,hU⟩)
    · simpa only [CRTLabel.band,CRTLabel.dilation,Bool.false_eq_true,ite_false,ite_true,one_mul]
        using (show TripleBox b.N₀ b.L (x.n₀,x.u,x.v) from ⟨h.n₀.1,h.n₀.2,hu,hU,hv,hV⟩)
  · intro he
    change decide (x.n₁ = x.n₂) = true at he
    exact ⟨h.crt,h.big,of_decide_eq_true he,hs,hc⟩
  · intro he
    change decide (x.n₁ = x.n₂) = false at he
    exact ⟨h.crt,zero_lt_one.trans h.big,Nat.cast_pos.mp (b.hn.trans_le h.n₂.1),
      of_decide_eq_false he,hs,hc⟩
  · intro _ f
    have hh := h.span hs
    cases f
    · exact ⟨hh.1,hh.2,hv,hV,hu,hU⟩
    · exact ⟨hh.1,hh.2,hu,hU,hv,hV⟩

variable {ι : Type*}

def route (f : ι → CRTLabel) (p : SliceIndex ι) := key (expandedLabel f p)

theorem fit_all {Idx : Finset ι} {f : ι → CRTLabel} {w : ι → ℂ}
    (h : ∀ i ∈ Idx, b.Row (f i)) (hw : ∀ i ∈ Idx, ‖w i‖ ≤ b.W)
    (p : SliceIndex ι) (hp : p ∈ expanded Idx f) :
    (b.sector (route f p)).Fits b.L (expandedLabel f p) (expandedCoeff w p) := by
  obtain ⟨hi,hs⟩ := mem_sigma.mp hp
  obtain ⟨hd,hc⟩ := mem_filter.mp hs
  have h₀ := h p.1 hi
  have h₁ : b.Row (expandedLabel f p) :=
    ⟨h₀.crt,h₀.k,h₀.e₁,h₀.e₂,h₀.n₁,h₀.n₂,h₀.e₀,h₀.n₀,h₀.big⟩
  exact h₁.fits (Nat.pos_of_mem_divisors hd) (Nat.dvd_of_mem_divisors hd)
    hc ((expanded_norm w p).trans (hw p.1 hi))

def Covered (b : Cell) (a H K : ℕ) : Prop :=
  (100 * Real.exp 6 * (4 * Real.pi))^2 * ((2^(K+1):ℕ):ℝ) * a * 256 * H ≤
    b.N₀ * b.L * b.C^2

set_option maxHeartbeats 600000 in
theorem Covered.coverage {a H K : ℕ} (ha : 0 < a) (hH : 1 ≤ H)
    (hw : b.Covered a H K) (z : Bool × ℕ) :
    (b.sector z).Coverage b.C b.D a H K b.L := by
  let P := ((2^(K+1):ℕ):ℝ)
  let Q := (a:ℝ) * (16*H*b.L)
  have hl := b.L_pos
  have hc := b.hc
  have hn := b.hn₀
  have hp : 0 < P := by unfold P; positivity
  have hq : 0 < Q := by unfold Q; positivity
  have hr := Real.sqrt_pos.mpr (mul_pos hp hq)
  refine ⟨rfl,rfl,?_⟩
  change 100 * Real.exp 6 ≤ Real.sqrt (b.N₀*b.L^2/16)*b.C /
    (4 * Real.pi * Real.sqrt (P*Q))
  rw [le_div_iff₀ (by positivity)]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow (4*Real.pi),Real.sq_sqrt (mul_pos hp hq).le,
    mul_pow (Real.sqrt _),Real.sq_sqrt (by positivity)]
  calc
    _ = ((100 * Real.exp 6 * (4*Real.pi))^2 * P * a * 256 * H) * b.L / 16 := by
      unfold Q
      ring
    _ ≤ (b.N₀*b.L*b.C^2)*b.L/16 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hw hl.le) (by norm_num)
    _ = _ := by ring

/- At physical scales the large-height test only consumes the spare
product M D N. Here Y is the factor used to place the dual tail cutoff,
U bounds the arithmetic shift length and V the original h length. -/
set_option maxHeartbeats 1000000 in
theorem covered_of_lengths {a H K : ℕ} {Q M Y U V : ℝ}
    (hQ : 0 < Q) (hM : 0 < M) (hY : 0 < Y) (hU : 0 < U) (hV : 0 < V)
    (hR : b.R ≤ U*b.C/(Q*b.E)) (hH : (H:ℝ) ≤ V*Q/M)
    (hK : ((2^(K+1):ℕ):ℝ) ≤ Y*b.R*b.E^2/b.E₀*b.C/b.D)
    (hroom : (100*Real.exp 6*(4*Real.pi))^2 * Y * U * a * 256 * V ≤ M*b.D*b.N) :
    b.Covered a H K := by
  have hc := b.hc
  have hd := b.hd
  have he := b.he
  have he₀ := b.he₀
  have hn₀ := b.hn₀
  let F := (100*Real.exp 6*(4*Real.pi))^2
  have hF : 0 ≤ F := sq_nonneg _
  have hk : ((2^(K+1):ℕ):ℝ) ≤ Y*(U*b.C/(Q*b.E))*b.E^2/b.E₀*b.C/b.D := by
    apply hK.trans
    gcongr
  change F * ((2^(K+1):ℕ):ℝ) * a * 256 * H ≤ _
  calc
    _ ≤ F * (Y*(U*b.C/(Q*b.E))*b.E^2/b.E₀*b.C/b.D) * a * 256 * (V*Q/M) := by
      gcongr
    _ = (F*Y*U*a*256*V) * (b.C^2*b.E/(b.E₀*b.D*M)) := by field_simp
    _ ≤ (M*b.D*b.N) * (b.C^2*b.E/(b.E₀*b.D*M)) :=
      mul_le_mul_of_nonneg_right hroom (by positivity)
    _ = b.N₀ * (b.E*b.N/(b.E₀*b.N₀)) * b.C^2 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hn₀.le) (sq_nonneg _)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem priced [DecidableEq ι] (Idx : Finset ι) (f : ι → CRTLabel) (w : ι → ℂ)
    (h : ∀ i ∈ Idx, b.Row (f i)) (hw : ∀ i ∈ Idx, ‖w i‖ ≤ b.W)
    (hi : Set.InjOn f (Idx : Set ι)) (hbase : ∀ i ∈ Idx, (f i).S = 1)
    {a : ℤ} (ha : a ≠ 0) {H K J : ℕ} (hH : 1 ≤ H) (ω : ℝ)
    (hJ : 16*(H:ℝ)*b.L ≤ ((3:ℝ)/2)^J) (hc : b.Covered a.natAbs H K)
    {j : ℕ} (hj : 2 ≤ j) :
    ‖∑ i ∈ Idx, w i * physicalOff (f i) a H ω b.C b.D‖ ≤
      (∑ i ∈ Idx, ‖w i‖ * edgeBill (f i) a H K j b.C b.D b.L (edgeRate j hj)) +
      offBill Idx f (route f) b.sector a.natAbs H K J b.L ω :=
  physicalOff_bound Idx f w (route f) b.sector ha hH ω b.hc b.hd b.L_ge hJ hi hbase
    (fun i hi => (h i hi).crt) (fun i hi => (h i hi).axes.1.2)
    (fun i hi => (h i hi).axes.2.2) (fit_all h hw)
    (fun z _ => hc.coverage (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr ha)) hH z) hj

end Cell
end
end MaynardReduction.TripleSpectrum

namespace MaynardReduction.TripleCRT
open Finset TripleSpectrum
open scoped Classical
noncomputable section

def baseKey (p : Label) := (Nat.log 2 (tag p).e₀,Nat.log 2 (tag p).n₀)

def keyCell (b : Cell) (z : ℕ × ℕ) : Cell :=
  { b with E₀ := 2^z.1, N₀ := 2^z.2, he₀ := by positivity, hn₀ := by positivity }

def labelGroup (K : Finset ℕ) (Z : Finset (ℕ × ℕ)) (z : ℕ × ℕ) :=
  (validLabels K Z).filter (fun p => baseKey p = z)

theorem in_window {m : ℕ} (hm : 0 < m) : Cell.interval (2^Nat.log 2 m) m := by
  have hu := (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) m).le
  rw [pow_succ'] at hu
  exact ⟨by exact_mod_cast (Nat.pow_log_le_self 2 hm.ne'),by exact_mod_cast hu⟩

theorem grouped_row {b : Cell} {K : Finset ℕ} {Z : Finset (ℕ × ℕ)}
    (hk : ∀ k ∈ K, Cell.interval b.R k)
    (hz : ∀ z ∈ Z, Cell.interval b.E z.1 ∧ Cell.interval b.N z.2 ∧ 1 < z.2)
    (t : ℕ × ℕ) (p : Label) (hp : p ∈ labelGroup K Z t) :
    (keyCell b t).Row (tag p) := by
  obtain ⟨hv,ht⟩ := mem_filter.mp hp
  subst t
  obtain ⟨hprod,hcrt⟩ := mem_filter.mp hv
  obtain ⟨hk',hr⟩ := mem_product.mp hprod
  obtain ⟨h₁,h₂⟩ := mem_product.mp hr
  obtain ⟨he₁,hn₁,hn⟩ := hz _ h₁
  obtain ⟨he₂,hn₂,_⟩ := hz _ h₂
  have he₀ : 0 < (tag p).e₀ := Nat.gcd_pos_of_pos_left _ hcrt.h₁
  have hn₀ : 0 < (tag p).n₀ := Nat.gcd_pos_of_pos_left _ (zero_lt_one.trans hn)
  exact ⟨hcrt,hk _ hk',he₁,he₂,hn₁,hn₂,in_window he₀,in_window hn₀,hn⟩

def cellCost (b : Cell) (Idx : Finset Label)
    (a : ℤ) (H K J : ℕ) (ω : ℝ) (j : ℕ) (hj : 2 ≤ j) :=
  (∑ i ∈ Idx, b.W * edgeBill (tag i) a H K j b.C b.D b.L (edgeRate j hj)) +
    offBill Idx tag (Cell.route tag) b.sector a.natAbs H K J b.L ω

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
theorem signedOff_le_price {b : Cell} {K : Finset ℕ} {Z : Finset (ℕ × ℕ)}
    (hk : ∀ k ∈ K, Cell.interval b.R k)
    (hz : ∀ z ∈ Z, Cell.interval b.E z.1 ∧ Cell.interval b.N z.2 ∧ 1 < z.2)
    (q : Column → ℂ) (L : ℕ × ℕ → ℂ)
    (hw : ∀ p ∈ validLabels K Z, ‖labelWeight q L p‖ ≤ b.W)
    {a : ℤ} (ha : a ≠ 0) {H : ℕ} (hH : 1 ≤ H) (ω : ℝ) (P J : ℕ × ℕ → ℕ)
    (hJ : ∀ t ∈ (validLabels K Z).image baseKey,
      16*(H:ℝ)*(keyCell b t).L ≤ ((3:ℝ)/2)^(J t))
    (hc : ∀ t ∈ (validLabels K Z).image baseKey, (keyCell b t).Covered a.natAbs H (P t))
    {j : ℕ} (hj : 2 ≤ j) :
    ‖signedOff K Z q L a H ω b.C b.D‖ ≤
      ∑ t ∈ (validLabels K Z).image baseKey,
        cellCost (keyCell b t) (labelGroup K Z t) a H (P t) (J t) ω j hj := by
  have hf : ∀ p ∈ validLabels K Z, baseKey p ∈ (validLabels K Z).image baseKey :=
    fun _ hp => mem_image_of_mem _ hp
  unfold signedOff
  rw [← sum_fiberwise_of_maps_to hf]
  refine (norm_sum_le _ _).trans (sum_le_sum fun t ht => ?_)
  apply (Cell.priced (labelGroup K Z t) tag (labelWeight q L) (grouped_row hk hz t)
    (fun p hp => hw p (mem_filter.mp hp).1) tag_injective.injOn (fun _ _ => rfl)
    ha hH ω (hJ _ ht) (hc _ ht) hj).trans
  unfold cellCost
  refine add_le_add (sum_le_sum ?_) le_rfl
  intro p hp
  apply mul_le_mul_of_nonneg_right (hw p (mem_filter.mp hp).1)
  have hC := (keyCell b t).hc
  have hD := (keyCell b t).hd
  have hR := edgeRate_pos j hj
  unfold edgeBill rowDivisors tailBudget
  positivity

end
end MaynardReduction.TripleCRT

namespace MaynardReduction.TripleSpectrum.Cell
open Finset
open scoped Classical
noncomputable section

variable {ι : Type*} {b : Cell}

def equalRows (Idx : Finset ι) (f : ι → CRTLabel) :=
  Idx.filter (fun i => (f i).n₁ = (f i).n₂)

abbrev Code := ℕ × ℕ × ℕ × ℕ × ℕ

def encode (x : CRTLabel) : Code :=
  (x.k,x.e₀,x.e₁/x.e₀,x.e₂/x.e₀,x.n₁)

def decode (t : Code) : CRTLabel :=
  ⟨t.1,t.2.1*t.2.2.1,t.2.1*t.2.2.2.1,t.2.2.2.2,t.2.2.2.2,1⟩

theorem decode_encode {x : CRTLabel} (he : x.n₁ = x.n₂) (hs : x.S = 1) :
    decode (encode x) = x := by
  change decode (encode x) = ⟨x.k,x.e₁,x.e₂,x.n₁,x.n₂,x.S⟩
  simp only [decode,encode,CRTLabel.e₀,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
    Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _),← he,← hs]

private theorem side_mem {e t : ℕ} (he : 0 < e) (hd : t ∣ e)
    (h : interval b.E e) (ht : interval b.E₀ t) :
    e/t ∈ Icc 1 ⌊2*b.E/b.E₀⌋₊ := by
  have hpos := Nat.cast_pos.mp (b.he₀.trans_le ht.1)
  refine mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd he hd) hpos, Nat.le_floor ?_⟩
  rw [le_div_iff₀ b.he₀]
  calc
    _ ≤ ((e/t:ℕ):ℝ) * t := mul_le_mul_of_nonneg_left ht.1 (Nat.cast_nonneg _)
    _ = (e:ℝ) := by rw [← Nat.cast_mul,Nat.div_mul_cancel hd]
    _ ≤ _ := h.2

def codes (b : Cell) : Finset Code :=
  Icc 1 ⌊2*b.R⌋₊ ×ˢ Icc 1 ⌊2*b.E₀⌋₊ ×ˢ Icc 1 ⌊2*b.E/b.E₀⌋₊ ×ˢ
    Icc 1 ⌊2*b.E/b.E₀⌋₊ ×ˢ Icc 1 ⌊2*b.N⌋₊

theorem Row.mem_codes {x : CRTLabel} (h : b.Row x) : encode x ∈ b.codes := by
  have hp : 0 < x.e₀ := Nat.cast_pos.mp (b.he₀.trans_le h.e₀.1)
  exact mem_product.mpr ⟨mem_Icc.mpr ⟨h.crt.hk,Nat.le_floor h.k.2⟩,mem_product.mpr
    ⟨mem_Icc.mpr ⟨hp,Nat.le_floor h.e₀.2⟩,mem_product.mpr
      ⟨side_mem h.crt.h₁ (Nat.gcd_dvd_left _ _) h.e₁ h.e₀,mem_product.mpr
        ⟨side_mem h.crt.h₂ (Nat.gcd_dvd_right _ _) h.e₂ h.e₀,
          mem_Icc.mpr ⟨zero_lt_one.trans h.big,Nat.le_floor h.n₁.2⟩⟩⟩⟩⟩

set_option maxHeartbeats 600000 in
theorem count_same {Idx : Finset ι} {f : ι → CRTLabel}
    (h : ∀ i ∈ Idx, b.Row (f i)) (hi : Set.InjOn f (Idx : Set ι))
    (hs : ∀ i ∈ Idx, (f i).S = 1) :
    ((equalRows Idx f).card:ℝ) ≤ 32*b.R*b.E^2*b.N/b.E₀ := by
  have hcard : (equalRows Idx f).card ≤ b.codes.card := by
    refine card_le_card_of_injOn (fun i => encode (f i)) ?_ ?_
    · intro i hm
      exact (h i (mem_filter.mp hm).1).mem_codes
    intro i hi' j hj' he
    obtain ⟨hi₀,hi₁⟩ := mem_filter.mp hi'
    obtain ⟨hj₀,hj₁⟩ := mem_filter.mp hj'
    apply hi hi₀ hj₀
    exact (decode_encode hi₁ (hs i hi₀)).symm.trans
      ((congrArg decode he).trans (decode_encode hj₁ (hs j hj₀)))
  have hR := b.hr
  have hE := b.he
  have hN := b.hn
  have hE₀ := b.he₀
  apply (Nat.cast_le.mpr hcard : ((equalRows Idx f).card:ℝ) ≤ b.codes.card).trans
  simp only [codes,card_product,Nat.card_Icc,Nat.add_sub_cancel,Nat.cast_mul]
  calc
    _ ≤ (2*b.R)*(2*b.E₀*((2*b.E/b.E₀)*((2*b.E/b.E₀)*(2*b.N)))) := by
      gcongr <;> exact Nat.floor_le (by positivity)
    _ = _ := by field_simp; ring

theorem count_same_expanded {Idx : Finset ι} {f : ι → CRTLabel}
    (h : ∀ i ∈ Idx, b.Row (f i)) (hi : Set.InjOn f (Idx : Set ι))
    (hs : ∀ i ∈ Idx, (f i).S = 1) :
    ((equalRows (expanded Idx f) (expandedLabel f)).card:ℝ) ≤
      32*b.R*b.E^2*b.N/b.E₀ * ((Idx.sup fun i => (f i).B.divisors.card : ℕ):ℝ) := by
  have he : equalRows (expanded Idx f) (expandedLabel f) = expanded (equalRows Idx f) f := by
    ext p
    rw [equalRows,mem_filter,expanded,mem_sigma,expanded,mem_sigma,equalRows,mem_filter]
    change (p.fst ∈ Idx ∧ p.snd ∈ (f p.fst).slices) ∧ (f p.fst).n₁ = (f p.fst).n₂ ↔ _
    tauto
  let T := Idx.sup fun i => (f i).B.divisors.card
  have hb : (expanded (equalRows Idx f) f).card ≤ (equalRows Idx f).card * T := by
    rw [expanded,card_sigma]
    calc
      _ ≤ ∑ _i ∈ equalRows Idx f, T := by
        refine sum_le_sum fun i hm => ?_
        exact (card_filter_le _ _).trans (Finset.le_sup (f:=fun j => (f j).B.divisors.card)
          (mem_filter.mp hm).1)
      _ = _ := by rw [sum_const,smul_eq_mul]
  rw [he]
  exact (Nat.cast_le.mpr hb).trans (by
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (count_same h hi hs) (Nat.cast_nonneg _))

end
end MaynardReduction.TripleSpectrum.Cell

/- Section 18. Use a smooth terminal truncation at Poisson, not at
the already squared sum. Both signs now decompose into full positive
dyads with no last incomplete interval or nonsmooth endpoint. -/
namespace MaynardReduction.TripleCRT
open Finset TripleSpectrum.Raised
open scoped Classical
noncomputable section

def cutoff (m : ℕ) (h : ℤ) : ℂ := (freqCutoff (|(h:ℝ)|/(2:ℝ)^m) : ℂ)

def signedBand (m : ℕ) :=
  positiveFreq (2^m) ∪ (positiveFreq (2^m)).image (fun h => -h)

theorem cutoff_neg (m : ℕ) (h : ℤ) : cutoff m (-h) = cutoff m h := by
  rw [cutoff,Int.cast_neg,abs_neg]; rfl

theorem signedBand_neg {m : ℕ} {h : ℤ} (hh : h ∈ signedBand m) : -h ∈ signedBand m := by
  rcases mem_union.mp hh with hpos | hneg
  · exact mem_union.mpr (.inr (mem_image.mpr ⟨h,hpos,rfl⟩))
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hneg
  rw [neg_neg]
  exact mem_union.mpr (.inl hj)

theorem zero_not_signedBand (m : ℕ) : 0 ∉ signedBand m := by
  simp [signedBand,positiveFreq]

theorem inner_mem {m : ℕ} {h : ℤ}
    (hh : h ∈ Icc (-((2^m:ℕ):ℤ)) ((2^m:ℕ):ℤ)) :
    h ∈ insert 0 (signedBand m) ∧ cutoff m h = 1 := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hh
  constructor
  · rcases lt_trichotomy h 0 with hn | rfl | hp
    · exact mem_insert_of_mem <| mem_union.mpr <| .inr <| mem_image.mpr
        ⟨-h,mem_Icc.mpr ⟨by omega,by omega⟩,neg_neg h⟩
    · exact mem_insert_self _ _
    exact mem_insert_of_mem <| mem_union.mpr <| .inl <| mem_Icc.mpr ⟨by omega,by omega⟩
  have hb : |(h:ℝ)| ≤ (2:ℝ)^m := by exact_mod_cast abs_le.mpr ⟨hl,hu⟩
  rw [cutoff,freqCutoff_eq_one,Complex.ofReal_one]
  rw [abs_of_nonneg (by positivity),div_le_one (by positivity)]
  exact hb

theorem smooth_poisson (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {s X : ℝ} {m : ℕ}, 0 < s → 0 < X → X ≤ ((2:ℝ)^m+1)*s →
      ∀ y : ℝ, ‖(∑' n : ℤ, (FactorRow.bump ((y+n)/s):ℂ)) -
        (FactorRow.packetMode s y 0 + ∑ n ∈ signedBand m, cutoff m n * FactorRow.packetMode s y n)‖ ≤
          C/(X^k*s) := by
  obtain ⟨C,hC,hc⟩ := FactorRow.packetHat_decay (k+2)
  let F : ℤ → ℝ := fun n => 1/(n:ℝ)^2
  have hf : Summable F := Real.summable_one_div_int_pow.mpr (by decide)
  let S := ∑' n : ℤ, F n
  have hs₀ : 0 ≤ S := tsum_nonneg (fun n => by unfold F; positivity)
  refine ⟨C*(1+S),by positivity,?_⟩
  intro s X m hs hx hh y
  let I := insert 0 (signedBand m)
  let W := FactorRow.packetMode s y
  let P := fun n => if n ∈ I then cutoff m n * W n else 0
  let R := fun n => W n - P n
  have hp : ∀ n ∉ I, P n = 0 := by intro n hn; simp [P,hn]
  have hP : Summable P := summable_of_ne_finset_zero hp
  have hr : ∀ n, ‖R n‖ ≤ C/(X^k*s)*F n := by
    intro n
    by_cases hn : n ∈ Icc (-((2^m:ℕ):ℤ)) ((2^m:ℕ):ℤ)
    · obtain ⟨hi,hv⟩ := inner_mem hn
      rw [show R n = 0 by simp only [R,P,I,if_pos hi,hv,one_mul,sub_self],norm_zero]
      unfold F
      positivity
    apply le_trans _ (FactorRow.packetMode_tail (H:=2^m) (k:=k) (y:=y) hs hx
      (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using hh) hc hn)
    change ‖W n - P n‖ ≤ ‖W n‖
    by_cases hi : n ∈ I
    · rw [show P n = cutoff m n * W n from ite_eq_left hi,← one_sub_mul,norm_mul]
      apply mul_le_of_le_one_left (norm_nonneg _)
      rw [cutoff,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
        Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr freqCutoff.le_one)]
      exact sub_le_self _ freqCutoff.nonneg
    rw [hp n hi,sub_zero]
  have hg := hf.mul_left (C/(X^k*s))
  have hR : Summable R := Summable.of_norm_bounded hg hr
  have he : (∑' n, W n) = (W 0 + ∑ n ∈ signedBand m, cutoff m n * W n) + ∑' n, R n := by
    have hw : ∀ n, W n = P n + R n := fun n => by unfold R; abel
    rw [tsum_congr hw,hP.tsum_add hR,tsum_eq_sum hp]
    congr 1
    rw [show (∑ n ∈ I, P n) = ∑ n ∈ I, cutoff m n * W n from
      sum_congr rfl (fun n hn => ite_eq_left hn),sum_insert (zero_not_signedBand m)]
    have h₀ : cutoff m 0 = 1 := (inner_mem (m:=m) (h:=0) (mem_Icc.mpr
      ⟨by simp,by simp⟩)).2
    rw [h₀,one_mul]
  rw [FactorRow.packet_poisson hs y,he,add_sub_cancel_left]
  apply (norm_tsum_le_tsum_norm hR.norm).trans
  apply (Summable.tsum_le_tsum hr hR.norm hg).trans
  rw [tsum_mul_left]
  change C/(X^k*s)*S ≤ _
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith only [hC]) (by positivity)

theorem positive_dyads (m : ℕ) (F : ℤ → ℂ) :
    (∑ h ∈ positiveFreq (2^m), cutoff m h * F h) =
      ∑ j ∈ range (m+1), ∑ h ∈ positiveFreq (2^j), shell (2^j) h * F h := by
  have hd (h : ℤ) (hh : h ∈ positiveFreq (2^m)) :
      cutoff m h * F h = ∑ j ∈ range (m+1), shell (2^j) h * F h := by
    have hp : (1:ℝ) ≤ h := by exact_mod_cast (mem_Icc.mp hh).1
    rw [← sum_mul,cutoff,abs_of_nonneg (zero_le_one.trans hp),
      ← sum_dyadPhi m (hp.trans (le_abs_self _)),Complex.ofReal_sum]
    simp only [shell,Nat.cast_pow,Nat.cast_ofNat]
  rw [sum_congr rfl hd,sum_comm]
  apply sum_congr rfl
  intro j hj
  have hle : j ≤ m := Nat.le_of_lt_succ (mem_range.mp hj)
  have hpow : ((2^j:ℕ):ℤ) ≤ ((2^m:ℕ):ℤ) := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
  symm
  apply sum_subset (show positiveFreq (2^j) ⊆ positiveFreq (2^m) by
    intro h hh
    obtain ⟨hl,hr⟩ := mem_Icc.mp hh
    exact mem_Icc.mpr ⟨hl,by omega⟩)
  intro h hh hn
  have h₁ := (mem_Icc.mp hh).1
  have h₂ : 2*((2^j:ℕ):ℤ) ≤ h := le_of_not_gt fun ht => hn (mem_Icc.mpr ⟨h₁,ht.le⟩)
  have he : 2 ≤ |(h:ℝ)/((2^j:ℕ):ℝ)| := by
    apply le_trans _ (le_abs_self _)
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast h₂
  rw [shell,dyadPhi_zero_large he,Complex.ofReal_zero,zero_mul]

theorem originalQ_neg (Q M : ℝ) (a : ℤ) (c b e : ℕ) (h : ℤ) :
    originalQ Q M a c b e (-h) = star (originalQ Q M a c b e h) := by
  rw [originalQ,originalQ,star_sum]
  apply sum_congr rfl
  intro q _
  rw [star_mul',arch_star,← FactorRow.exp_neg,mul_neg]

theorem coefficient_dyads (Q M : ℝ) (a : ℤ) (m c b e : ℕ) :
    coefficient Q M a (signedBand m) (cutoff m) c b e =
      ∑ j ∈ range (m+1),
        (coefficient Q M a (positiveFreq (2^j)) (shell (2^j)) c b e +
          star (coefficient Q M a (positiveFreq (2^j)) (shell (2^j)) c b e)) := by
  have hd : Disjoint (positiveFreq (2^m)) ((positiveFreq (2^m)).image (fun h => -h)) := by
    apply disjoint_left.mpr
    intro h hp hn
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hn
    have h₁ := (mem_Icc.mp hu).1
    have h₂ := (mem_Icc.mp hp).1
    omega
  unfold coefficient signedBand
  rw [sum_union hd,sum_image (Function.Injective.injOn (f:=fun h : ℤ => -h) neg_injective),
    positive_dyads m (originalQ Q M a c b e),sum_add_distrib]
  simp_rw [cutoff_neg,originalQ_neg]
  rw [positive_dyads m (fun h => star (originalQ Q M a c b e h))]
  simp only [star_sum,star_mul',shell,Complex.star_def,Complex.conj_ofReal]

set_option maxHeartbeats 1200000 in
theorem positiveE2_dyads (C E : Finset ℕ) (m : ℕ) (Q M Δ : ℝ) (a : ℤ) (A : ℕ → ℂ) :
    positiveE2 C E (signedBand m) Q M Δ a A (cutoff m) =
      ∑ j ∈ range (m+1),
        (positiveE2 C E (positiveFreq (2^j)) Q M Δ a A (shell (2^j)) +
          star (positiveE2 C E (positiveFreq (2^j)) Q M Δ a
            (fun n => star (A n)) (shell (2^j)))) := by
  unfold positiveE2
  simp only [mul_sum,star_sum,star_mul',star_star]
  simp_rw [← sum_add_distrib]
  rw [sum_comm (s:=range (m+1)) (t:=C)]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm (s:=range (m+1)) (t:=C)]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm (s:=range (m+1)) (t:=E)]
  refine sum_congr rfl fun e _ => ?_
  by_cases hd : Δ ≤ (c:ℝ)-b
  · simp only [hd,ite_true,star_mul',star_star,coefficient_dyads,mul_sum,mul_add]
  · simp [hd]

theorem originalE2_dyads (C E : Finset ℕ) (m : ℕ) (Q M : ℝ) {Δ : ℝ} (hΔ : 0 < Δ)
    (a : ℤ) (A : ℕ → ℂ) :
    ‖originalE2 C E (signedBand m) Q M Δ a A (cutoff m)‖ ≤
      2 * ∑ j ∈ range (m+1),
        (‖positiveE2 C E (positiveFreq (2^j)) Q M Δ a A (shell (2^j))‖ +
          ‖positiveE2 C E (positiveFreq (2^j)) Q M Δ a
            (fun n => star (A n)) (shell (2^j))‖) := by
  have hw : ∀ h ∈ signedBand m, star (cutoff m h) = cutoff m (-h) := by
    intro h _
    rw [cutoff_neg,cutoff,Complex.star_def,Complex.conj_ofReal]
  rw [e2_split (fun _ => signedBand_neg) hw hΔ,positiveE2_dyads,two_mul]
  apply (norm_add_le _ _).trans
  rw [norm_star]
  have hn : ∀ (F G : ℕ → ℂ),
      ‖∑ j ∈ range (m+1), (F j + star (G j))‖ ≤ ∑ j ∈ range (m+1), (‖F j‖ + ‖G j‖) := by
    intro F G
    refine (norm_sum_le _ _).trans (sum_le_sum ?_)
    intro j _
    exact (norm_add_le _ _).trans_eq (by rw [norm_star])
  exact add_le_add (hn _ _) (hn _ _)

theorem convolution_star (D N : Finset ℕ) (η lam : ℕ → ℂ) :
    (fun b => star (convolution D N η lam b)) =
      convolution D N (fun d => star (η d)) (fun n => star (lam n)) := by
  funext b
  simp only [convolution,star_sum]
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro n _
  split <;> simp [star_mul']

end
end MaynardReduction.TripleCRT

/- The finite q weight itself confines the switched shift k.
No vanishing claim or rearrangement here uses a pointwise estimate
for an oscillatory sum. -/
namespace MaynardReduction.TripleCRT
open Finset TripleSpectrum TripleSpectrum.Raised
open scoped Classical
noncomputable section

def Active (C E Q Δ : ℝ) (g k : ℕ) : Prop :=
  (g:ℝ)*Δ ≤ 6*k*E*Q ∧ (k:ℝ)*E*Q ≤ 6*g*C

def activeSites (X : Finset Site) (C E Q Δ : ℝ) (g : ℕ) :=
  X.filter (fun x => Active C E Q Δ g x.1.k)

def siteKey (x : Site) := Nat.log 2 x.1.k

def slice (Y : Finset Site) (j : ℕ) := Y.filter (fun x => siteKey x = j)

theorem corrected_active {C E Q M Δ δ : ℝ} {g : ℕ} {x : Site} {z : ℕ × ℕ} {h : ℤ}
    (hQ : 0 < Q) (hE : 0 < E) (hk : 0 < x.1.k) (hc : (x.1.c:ℝ) ≤ 4*C)
    (he : Cell.interval E z.1) (hΔ : Δ ≤ (x.1.c:ℝ) - (x.2:ℝ)*z.2)
    (hn : corrected Q M (slope g Q (x.1.k,z) * ((x.1.c:ℝ) - (x.2:ℝ)*z.2)) δ h ≠ 0) :
    Active C E Q Δ g x.1.k := by
  let v := (x.1.c:ℝ) - (x.2:ℝ)*z.2
  have hv : v ≤ 4*C := (sub_le_self _ (by positivity)).trans hc
  have hβ : beta (slope g Q (x.1.k,z) * v) ≠ 0 := by
    intro h0
    apply hn
    change corrected Q M (slope g Q (x.1.k,z)*v) δ h = 0
    simp [corrected,arch,h0]
  have hz : 0 < (z.1:ℝ) := hE.trans_le he.1
  have hm := beta_support hβ
  change 3/4 < (g:ℝ)/(((x.1.k*z.1:ℕ):ℝ)*Q)*v ∧
    (g:ℝ)/(((x.1.k*z.1:ℕ):ℝ)*Q)*v < 9/4 at hm
  rw [Nat.cast_mul,div_mul_eq_mul_div] at hm
  have hl := (lt_div_iff₀ (by positivity)).mp hm.1
  have hu := (div_lt_iff₀ (by positivity)).mp hm.2
  have hh : 0 ≤ (x.1.k:ℝ)*E*Q := by positivity
  constructor
  · calc
      _ ≤ (g:ℝ)*v := mul_le_mul_of_nonneg_left hΔ (Nat.cast_nonneg _)
      _ ≤ 9/4*((x.1.k:ℝ)*z.1*Q) := hu.le
      _ ≤ 9/4*((x.1.k:ℝ)*(2*E)*Q) := by
        have hz' := he.2
        gcongr
      _ ≤ _ := by linarith
  calc
    _ ≤ (x.1.k:ℝ)*z.1*Q := by
      have hz' := he.1
      gcongr
    _ ≤ 4/3*((g:ℝ)*v) := by linarith
    _ ≤ 4/3*((g:ℝ)*(4*C)) := by gcongr
    _ ≤ _ := by
      have hC : 0 ≤ C := by linarith [Nat.cast_nonneg (α:=ℝ) x.1.c]
      linarith [show 0 ≤ (g:ℝ)*C by positivity]

theorem switched_slices {X : Finset Site} {Z : Finset (ℕ × ℕ)} {C E Q M Δ L₀ : ℝ}
    (hQ : 0 < Q) (hE : 0 < E) (hk : ∀ x ∈ X, 0 < x.1.k ∧ (x.1.c:ℝ) ≤ 4*C)
    (he : ∀ z ∈ Z, Cell.interval E z.1)
    (J : Finset ℤ) (A : Site → ℂ) (a : ℤ) (L : ℕ × ℕ → ℂ) (W : ℤ → ℂ) (g : ℕ) :
    switchedBlock X Z J A a L W g Q M Δ L₀ =
      ∑ j ∈ (activeSites X C E Q Δ g).image siteKey,
        switchedBlock (slice (activeSites X C E Q Δ g) j) Z J A a L W g Q M Δ L₀ := by
  let Y := activeSites X C E Q Δ g
  have hf : ∀ x ∈ Y, siteKey x ∈ Y.image siteKey := fun _ hx => mem_image_of_mem _ hx
  unfold switchedBlock slice
  rw [sum_fiberwise_of_maps_to hf]
  symm
  apply sum_subset (filter_subset _ _)
  intro x hx hn
  apply sum_eq_zero
  intro z hz
  split
  · rename_i hΔ
    apply sum_eq_zero
    intro h _
    apply mul_eq_zero_of_left
    by_contra hne
    exact hn (mem_filter.mpr ⟨hx,corrected_active hQ hE (hk _ hx).1 (hk _ hx).2
      (he _ hz) hΔ hne⟩)
  exact rfl

theorem active_size {X : Finset Site} {C E Q Δ : ℝ} {g j : ℕ}
    (hQ : 0 < Q) (hE : 0 < E) (hk : ∀ x ∈ X, 0 < x.1.k)
    (hj : j ∈ (activeSites X C E Q Δ g).image siteKey) :
    (g:ℝ)*Δ ≤ 12*(2:ℝ)^j*E*Q ∧ (2:ℝ)^j*E*Q ≤ 6*g*C := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
  obtain ⟨hi,hlo,hup⟩ := mem_filter.mp hx
  have hh : Cell.interval ((2:ℝ)^siteKey x) x.1.k := in_window (hk x hi)
  constructor
  · calc
      _ ≤ 6*x.1.k*E*Q := hlo
      _ ≤ 6*(2*(2:ℝ)^siteKey x)*E*Q := by
        have := hh.2
        gcongr
      _ = _ := by ring
  apply le_trans _ hup
  have := hh.1
  gcongr

theorem site_mem {C D : Finset ℕ} {hc : ∀ c ∈ C, 0 < c} {g : ℕ} {x : Site}
    (hx : x ∈ sites hc D g) :
    x.1.c ∈ C ∧ x.2 ∈ D ∧ 0 < x.1.k ∧ x.1.k ≤ x.1.c ∧ g ∣ x.1.k := by
  obtain ⟨⟨⟨c,d⟩,k⟩,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨hp,hk⟩ := mem_sigma.mp hi
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hk
  exact ⟨c.property,(mem_product.mp hp).2,(mem_Icc.mp h₁).1,(mem_Icc.mp h₁).2,h₂⟩

theorem count_slices {Y : Finset Site} {C : ℝ} (hy : ∀ x ∈ Y, (x.1.k:ℝ) ≤ 4*C) :
    (Y.image siteKey).card ≤ Nat.log 2 ⌊4*C⌋₊ + 1 := by
  have ht : Y.image siteKey ⊆ range (Nat.log 2 ⌊4*C⌋₊ + 1) := by
    intro j hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (Nat.le_floor (hy _ hx))))
  exact (card_le_card ht).trans (card_range _).le

def siteCoeff (A η : ℕ → ℂ) (x : Site) := A x.1.c * star (η x.2)

theorem site_energy {X : Finset Site} {K C D : Finset ℕ}
    (hx : ∀ x ∈ X, x.1.k ∈ K ∧ x.1.c ∈ C ∧ x.2 ∈ D) (A η : ℕ → ℂ) :
    (∑ x ∈ X, ‖siteCoeff A η x‖^2) ≤ (K.card:ℝ) * (∑ c ∈ C, ‖A c‖^2) * ∑ d ∈ D, ‖η d‖^2 := by
  let f (x : Site) := (x.1.k,x.1.c,x.2)
  let w (r : ℕ × ℕ × ℕ) := ‖A r.2.1‖^2 * ‖η r.2.2‖^2
  have hi : Function.Injective f := by
    rintro ⟨⟨k,c,h⟩,d⟩ ⟨⟨k',c',h'⟩,d'⟩ heq
    simp only [f,Prod.mk.injEq] at heq
    obtain ⟨rfl,rfl,rfl⟩ := heq
    rfl
  have ht : X.image f ⊆ K ×ˢ C ×ˢ D := by
    intro r hr
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hr
    obtain ⟨hk,hc,hd⟩ := hx x hx'
    exact mem_product.mpr ⟨hk,mem_product.mpr ⟨hc,hd⟩⟩
  have hb := sum_le_sum_of_subset_of_nonneg (f:=w) ht
    (fun r _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [sum_image hi.injOn,sum_product] at hb
  simpa only [w,f,siteCoeff,norm_mul,norm_star,mul_pow,sum_const,nsmul_eq_mul,
    sum_product,← mul_sum,← sum_mul,mul_assoc] using hb


def price (b : Cell) (K E N : Finset ℕ) (B : ℝ) (a : ℤ) (H : ℕ)
    (P J : ℕ × ℕ → ℕ) (ω : ℝ) (j : ℕ) (hj : 2 ≤ j) :=
  diagonalBudget K E N H b.C b.D (b.R*b.E) B +
    ∑ t ∈ (validLabels K (E ×ˢ N)).image baseKey,
      cellCost (keyCell b t) (labelGroup K (E ×ˢ N) t) a H (P t) (J t) ω j hj

def loss (T : ℝ) (b : Cell) (Q L₀ : ℝ) (g m : ℕ) :=
  10/Q * ((m:ℝ)+1) *
    (T * (1 + (⌊4*b.C⌋₊:ℝ)*(5*(g/(b.R*b.E*Q))+L₀⁻¹)) *
      (1 + (⌊4*b.D⌋₊:ℝ)*(5*(g/(b.R*b.E*Q)*(2*b.N)))))

theorem packetMass_price {b : Cell} {K E N : Finset ℕ} {X : Finset Site} {a : ℤ}
    {H : ℕ} {B : ℝ} {L : ℕ × ℕ → ℂ} {q : Column → ℂ}
    (ha : a ≠ 0) (hH : 1 ≤ H) (hk : ∀ k ∈ K, Cell.interval b.R k)
    (hz : ∀ z ∈ E ×ˢ N, Cell.interval b.E z.1 ∧ Cell.interval b.N z.2 ∧ 1 < z.2)
    (hx : ∀ x ∈ X, x.1.k ∈ K ∧ b.C ≤ (x.1.c:ℝ) ∧ (x.1.c:ℝ) ≤ 4*b.C ∧
      b.D ≤ (x.2:ℝ) ∧ (x.2:ℝ) ≤ 4*b.D)
    (hB : 0 ≤ B) (hW : B^2 ≤ b.W) (hL : ∀ z ∈ E ×ˢ N, ‖L z‖ ≤ B) (hq : ∀ i, ‖q i‖ ≤ 1)
    (P J : ℕ × ℕ → ℕ)
    (hJ : ∀ t ∈ (validLabels K (E ×ˢ N)).image baseKey,
      16*(H:ℝ)*(keyCell b t).L ≤ ((3:ℝ)/2)^(J t))
    (hc : ∀ t ∈ (validLabels K (E ×ˢ N)).image baseKey, (keyCell b t).Covered a.natAbs H (P t))
    {j : ℕ} (hj : 2 ≤ j) (Q M u : ℝ) :
    packetMass X (E ×ˢ N) (positiveFreq H) a L (shell H) Q M u q ≤
      price b K E N B a H P J (twist Q M u) j hj := by
  have hk' (k : ℕ) (h : k ∈ K) : 0 < k := Nat.cast_pos.mp (b.hr.trans_le (hk _ h).1)
  have he (z : ℕ × ℕ) (h : z ∈ E ×ˢ N) : 0 < z.1 :=
    Nat.cast_pos.mp (b.he.trans_le (hz _ h).1.1)
  have hn (z : ℕ × ℕ) (h : z ∈ E ×ˢ N) : 0 < z.2 := zero_lt_one.trans (hz _ h).2.2
  have hl (k : ℕ) (h : k ∈ K) (z : ℕ × ℕ) (h' : z ∈ E ×ˢ N) :
      b.R*b.E ≤ ((k*z.1:ℕ):ℝ) := by
    rw [Nat.cast_mul]
    exact mul_le_mul (hk _ h).1 (hz _ h').1.1 b.he.le (Nat.cast_nonneg _)
  have hw (p : Label) (hp : p ∈ validLabels K (E ×ˢ N)) : ‖labelWeight q L p‖ ≤ b.W :=
    (label_norm_bound hB hL hq p hp).trans hW
  refine (packetMass_le_spectrum ha hk' (Subset.refl (E ×ˢ N)) he hn b.hc b.hd
    (mul_pos b.hr b.he) hl hx hB hL hq H Q M u).trans ?_
  exact add_le_add le_rfl (signedOff_le_price hk hz q L hw ha hH _ P J hJ hc hj)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
theorem switched_block_price :
    ∃ T : ℝ, 0 < T ∧ ∀ {b : Cell} {K E N : Finset ℕ} {X : Finset Site}
      {a : ℤ} {H g : ℕ} {B Q M Δ L₀ : ℝ} {A : Site → ℂ} {L : ℕ × ℕ → ℂ},
      a/(g:ℤ) ≠ 0 → 1 ≤ H → 0 < Q → 0 < M → 0 < L₀ → |(a:ℝ)/M| ≤ L₀ →
      (∀ k ∈ K, Cell.interval b.R k) →
      (∀ z ∈ E ×ˢ N, Cell.interval b.E z.1 ∧ Cell.interval b.N z.2 ∧ 1 < z.2) →
      (∀ x ∈ X, x.1.k ∈ K ∧ b.C ≤ (x.1.c:ℝ) ∧ (x.1.c:ℝ) ≤ 4*b.C ∧
        b.D ≤ (x.2:ℝ) ∧ (x.2:ℝ) ≤ 4*b.D) →
      0 ≤ B → B^2 ≤ b.W → (∀ z ∈ E ×ˢ N, ‖L z‖ ≤ B) →
      ∀ (m : ℕ), (∀ z ∈ E ×ˢ N, z.2 < 2^m) → ∀ P J : ℕ × ℕ → ℕ,
      (∀ t ∈ (validLabels K (E ×ˢ N)).image baseKey,
        16*(H:ℝ)*(keyCell b t).L ≤ ((3:ℝ)/2)^(J t)) →
      (∀ t ∈ (validLabels K (E ×ˢ N)).image baseKey,
        (keyCell b t).Covered (a/(g:ℤ)).natAbs H (P t)) →
      ∀ {j : ℕ} (hj : 2 ≤ j), ∃ ω : ℝ, |ω| ≤ 5*M/Q ∧
      0 ≤ price b K E N B (a/(g:ℤ)) H P J ω j hj ∧
      ‖switchedBlock X (E ×ˢ N) (positiveFreq H) A a L (shell H) g Q M Δ L₀‖ ≤
        loss T b Q L₀ g m *
          Real.sqrt ((∑ x ∈ X, ‖A x‖^2) * price b K E N B (a/(g:ℤ)) H P J ω j hj) := by
  obtain ⟨T,hT,hb⟩ := switched_block_bound
  refine ⟨T,hT,?_⟩
  intro b K E N X a H g B Q M Δ L₀ A L ha hH hQ hM hL₀ hv hk hz hx hB hW hL m hm P J hJ hc j hj
  let R := (g:ℝ)/(b.R*b.E*Q)
  let S := R*(2*b.N)
  have hR : 0 ≤ R := div_nonneg (Nat.cast_nonneg _) (mul_pos (mul_pos b.hr b.he) hQ).le
  have hS : 0 ≤ S := mul_nonneg hR (mul_pos (by norm_num) b.hn).le
  have hs (i : Column) (hi : i ∈ K ×ˢ (E ×ˢ N)) : ‖slope g Q i‖ ≤ R := by
    obtain ⟨h₁,h₂⟩ := mem_product.mp hi
    have he := mul_le_mul (hk _ h₁).1 (hz _ h₂).1.1 b.he.le (Nat.cast_nonneg _)
    rw [slope,Real.norm_eq_abs,abs_of_nonneg (by positivity),Nat.cast_mul]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos (mul_pos b.hr b.he) hQ)
      (mul_le_mul_of_nonneg_right he hQ.le)
  have ht (i : Column) (hi : i ∈ K ×ˢ (E ×ˢ N)) : ‖slope g Q i * i.2.2‖ ≤ S := by
    rw [norm_mul,Real.norm_eq_abs (i.2.2:ℝ),abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul (hs i hi) (hz _ (mem_product.mp hi).2).2.1.2 (Nat.cast_nonneg _) hR
  obtain ⟨u,hu,q,hq,hh⟩ := hb X K (E ×ˢ N) (positiveFreq H) A a L (shell H) g
    hQ hL₀ hv (fun x h => (hx x h).1) (fun x h => Nat.le_floor (hx x h).2.2.1)
    (fun x h => Nat.le_floor (hx x h).2.2.2.2)
    (fun x h => Nat.cast_pos.mp (b.hd.trans_le (hx x h).2.2.2.1)) hR hS hs ht m
    (fun z h => ⟨zero_lt_one.trans (hz z h).2.2,hm z h⟩) Δ
  have hp := packetMass_price ha hH hk hz hx hB hW hL hq P J hJ hc hj Q M u
  refine ⟨twist Q M u,twist_bound hQ hM.le (abs_le.mpr hu),
    le_trans (by unfold packetMass; positivity) hp,hh.trans ?_⟩
  unfold loss
  rw [mul_assoc (10 / Q * ((m : ℝ) + 1))]
  change _ ≤ 10/Q * ((m:ℝ)+1) * (T * (1+(⌊4*b.C⌋₊:ℝ)*(5*R+L₀⁻¹)) *
    (1+(⌊4*b.D⌋₊:ℝ)*(5*S)) * _)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hp (by positivity))) (by positivity))
    (by positivity)


private theorem pick {ι : Type*} {s : Finset ι} {u : ι → ℝ} (h : 0 < ∑ i ∈ s, u i) :
    ∃ i ∈ s, 0 < u i ∧ (∑ j ∈ s, u j) ≤ (s.card:ℝ)*u i := by
  have hs : s.Nonempty := nonempty_of_ne_empty fun he => by simp [he] at h
  obtain ⟨i,hi,hm⟩ := exists_max_image s u hs
  have hb : (∑ j ∈ s, u j) ≤ (s.card:ℝ)*u i :=
    (sum_le_sum hm).trans_eq (by rw [sum_const,nsmul_eq_mul])
  exact ⟨i,hi,pos_of_mul_pos_right (h.trans_le hb) (Nat.cast_nonneg _),hb⟩

def mirror (s : Bool) (η : ℕ → ℂ) (d : ℕ) := if s then star (η d) else η d

theorem mirror_norm (s : Bool) (η : ℕ → ℂ) (d : ℕ) : ‖mirror s η d‖ = ‖η d‖ := by
  cases s <;> simp [mirror]

theorem mirror_convolution (s : Bool) (D N : Finset ℕ) (η lam : ℕ → ℂ) :
    mirror s (convolution D N η lam) = convolution D N (mirror s η) (mirror s lam) := by
  cases s
  · rfl
  · exact convolution_star D N η lam

theorem frequency_peak {C E : Finset ℕ} {m : ℕ} {Q M Δ : ℝ} {a : ℤ} {A : ℕ → ℂ}
    (hΔ : 0 < Δ)
    (hn : 0 < ‖originalE2 C E (signedBand m) Q M Δ a A (cutoff m)‖) :
    ∃ i ≤ m, ∃ s : Bool, 0 < ‖positiveE2 C E (positiveFreq (2^i)) Q M Δ a
        (mirror s A) (shell (2^i))‖ ∧
      ‖originalE2 C E (signedBand m) Q M Δ a A (cutoff m)‖ ≤ 4*((m:ℝ)+1) *
        ‖positiveE2 C E (positiveFreq (2^i)) Q M Δ a (mirror s A) (shell (2^i))‖ := by
  let U (i : ℕ) (s : Bool) := ‖positiveE2 C E (positiveFreq (2^i)) Q M Δ a
    (mirror s A) (shell (2^i))‖
  have h : ‖originalE2 C E (signedBand m) Q M Δ a A (cutoff m)‖ ≤
      2 * ∑ i ∈ range (m+1), (U i false + U i true) := originalE2_dyads C E m Q M hΔ a A
  obtain ⟨i,hi,hp,hb⟩ := pick (pos_of_mul_pos_right (hn.trans_le h) (by norm_num))
  rw [card_range,Nat.cast_add,Nat.cast_one] at hb
  have hmax : ∃ s, U i false + U i true ≤ 2 * U i s := by
    rcases le_total (U i false) (U i true) with hle | hle
    · exact ⟨true,by linarith⟩
    · exact ⟨false,by linarith⟩
  obtain ⟨s,hs⟩ := hmax
  refine ⟨i,Nat.le_of_lt_succ (mem_range.mp hi),s,
    pos_of_mul_pos_right (hp.trans_le hs) (by norm_num),h.trans ?_⟩
  calc
    _ ≤ 2*(((m:ℝ)+1)*(2 * U i s)) :=
      mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left hs (by positivity)))
        (by norm_num)
    _ = 4*((m:ℝ)+1)*U i s := by ring

def orb (D N : Finset ℕ) (η lam : ℕ → ℂ) (s : Bool) :=
  siteCoeff (mirror s (convolution D N η lam)) (mirror s η)

def strand (lam : ℕ → ℂ) (s : Bool) (z : ℕ × ℕ) := star (mirror s lam z.2)

def dyadicBlock (X : Finset Site) (D E N : Finset ℕ) (η lam : ℕ → ℂ) (s : Bool)
    (i g : ℕ) (Q M Δ L₀ : ℝ) (a : ℤ) :=
  switchedBlock X (E ×ˢ N) (positiveFreq (2^i)) (orb D N η lam s) a
    (strand lam s) (shell (2^i)) g Q M Δ L₀

theorem divisor_peak {C D E N : Finset ℕ} {Q M Δ L₀ : ℝ} {a : ℤ}
    (hc : ∀ c ∈ C, 0 < c) (he : ∀ e ∈ E, 0 < e)
    (hz : ∀ d ∈ D, ∀ n ∈ N, d*n ∈ C) (hl : ∀ c ∈ C, L₀ ≤ (c:ℝ))
    (hQ : 0 < Q) (hM : 0 < M) (hΔ : 0 < Δ) (ha : a ≠ 0)
    {η lam : ℕ → ℂ} {s : Bool} {i : ℕ}
    (hn : 0 < ‖positiveE2 C E (positiveFreq (2^i)) Q M Δ a
      (mirror s (convolution D N η lam)) (shell (2^i))‖) :
    ∃ g ∈ a.natAbs.divisors, 0 < ‖dyadicBlock (sites hc D g) D E N η lam s i g Q M Δ L₀ a‖ ∧
      ‖positiveE2 C E (positiveFreq (2^i)) Q M Δ a
        (mirror s (convolution D N η lam)) (shell (2^i))‖ ≤
        (a.natAbs.divisors.card:ℝ)*‖dyadicBlock (sites hc D g) D E N η lam s i g Q M Δ L₀ a‖ := by
  let W (g : ℕ) := dyadicBlock (sites hc D g) D E N η lam s i g Q M Δ L₀ a
  have hb : ‖positiveE2 C E (positiveFreq (2^i)) Q M Δ a
      (mirror s (convolution D N η lam)) (shell (2^i))‖ ≤ ∑ g ∈ a.natAbs.divisors, ‖W g‖ := by
    rw [mirror_convolution,positiveE2_switch hc he hz hl hQ hM hΔ ha]
    refine (norm_sum_le _ _).trans (sum_le_sum ?_)
    intro g _
    rw [norm_mul,Complex.norm_intCast]
    unfold W dyadicBlock orb
    rw [mirror_convolution]
    apply mul_le_of_le_one_left (norm_nonneg _)
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=g)
  obtain ⟨g,hg,hp,hu⟩ := pick (hn.trans_le hb)
  exact ⟨g,hg,hp,hb.trans hu⟩

def rowCut (X : Finset Site) (C₀ E₀ Q Δ : ℝ) (g t : ℕ) :=
  slice (activeSites X C₀ E₀ Q Δ g) t

theorem shift_peak {X : Finset Site} {D E N : Finset ℕ} {Q M Δ L₀ C₀ E₀ : ℝ} {a : ℤ}
    {η lam : ℕ → ℂ} {s : Bool} {i g : ℕ} (hQ : 0 < Q) (hE : 0 < E₀)
    (hk : ∀ x ∈ X, 0 < x.1.k ∧ x.1.k ≤ x.1.c ∧ (x.1.c:ℝ) ≤ 4*C₀)
    (he : ∀ e ∈ E, Cell.interval E₀ e)
    (hn : 0 < ‖dyadicBlock X D E N η lam s i g Q M Δ L₀ a‖) :
    ∃ t ∈ (activeSites X C₀ E₀ Q Δ g).image siteKey,
      ‖dyadicBlock X D E N η lam s i g Q M Δ L₀ a‖ ≤
        ((Nat.log 2 ⌊4*C₀⌋₊:ℝ)+1)*
        ‖dyadicBlock (rowCut X C₀ E₀ Q Δ g t) D E N η lam s i g Q M Δ L₀ a‖ := by
  let Y := activeSites X C₀ E₀ Q Δ g
  have hb : ‖dyadicBlock X D E N η lam s i g Q M Δ L₀ a‖ ≤ ∑ t ∈ Y.image siteKey,
      ‖dyadicBlock (slice Y t) D E N η lam s i g Q M Δ L₀ a‖ := by
    unfold dyadicBlock
    rw [switched_slices hQ hE (fun x h => ⟨(hk x h).1,(hk x h).2.2⟩)
      (fun z h => he z.1 (mem_product.mp h).1)]
    exact norm_sum_le _ _
  obtain ⟨t,ht,hp,hu⟩ := pick (hn.trans_le hb)
  have hs : (Y.image siteKey).card ≤ Nat.log 2 ⌊4*C₀⌋₊ + 1 := by
    apply count_slices
    intro x hx
    obtain ⟨_,h₁,h₂⟩ := hk x (mem_filter.mp hx).1
    exact (Nat.cast_le.mpr h₁).trans h₂
  exact ⟨t,ht,(hb.trans hu).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hp.le)⟩

def dyadLoss (m : ℕ) (a : ℤ) (C₀ : ℝ) :=
  4*((m:ℝ)+1)*a.natAbs.divisors.card*((Nat.log 2 ⌊4*C₀⌋₊:ℝ)+1)

set_option maxHeartbeats 1000000 in
theorem originalE2_peak {C D E N : Finset ℕ} {Q M Δ C₀ E₀ : ℝ}
    {a : ℤ} {m : ℕ} {η lam : ℕ → ℂ} (hc : ∀ c ∈ C, 0 < c)
    (hC : ∀ c ∈ C, C₀ ≤ (c:ℝ) ∧ (c:ℝ) ≤ 4*C₀)
    (hE : 0 < E₀) (he : ∀ e ∈ E, Cell.interval E₀ e)
    (hz : ∀ d ∈ D, ∀ n ∈ N, d*n ∈ C)
    (hQ : 0 < Q) (hM : 0 < M) (hΔ : 0 < Δ) (ha : a ≠ 0)
    (hn : 0 < ‖originalE2 C E (signedBand m) Q M Δ a (convolution D N η lam) (cutoff m)‖) :
    ∃ i ≤ m, ∃ s : Bool, ∃ g ∈ a.natAbs.divisors, ∃ t : ℕ,
      ((g:ℝ)*Δ ≤ 12*(2:ℝ)^t*E₀*Q ∧ (2:ℝ)^t*E₀*Q ≤ 6*g*C₀) ∧
      ‖originalE2 C E (signedBand m) Q M Δ a (convolution D N η lam) (cutoff m)‖ ≤
        dyadLoss m a C₀ * ‖dyadicBlock (rowCut (sites hc D g) C₀ E₀ Q Δ g t)
          D E N η lam s i g Q M Δ C₀ a‖ := by
  obtain ⟨i,hi,s,hp,h₁⟩ := frequency_peak hΔ hn
  obtain ⟨g,hg,hg',h₂⟩ := divisor_peak hc (fun e h => Nat.cast_pos.mp (hE.trans_le (he e h).1))
    hz (fun c h => (hC c h).1) hQ hM hΔ ha hp
  have hk (x : Site) (h : x ∈ sites hc D g) :
      0 < x.1.k ∧ x.1.k ≤ x.1.c ∧ (x.1.c:ℝ) ≤ 4*C₀ := by
    obtain ⟨hx,_,h₁',h₂',_⟩ := site_mem h
    exact ⟨h₁',h₂',(hC _ hx).2⟩
  obtain ⟨t,ht,h₃⟩ := shift_peak hQ hE hk he hg'
  refine ⟨i,hi,s,g,hg,t,active_size hQ hE (fun x h => (hk x h).1) ht,h₁.trans ?_⟩
  rw [dyadLoss,mul_assoc (4*((m:ℝ)+1)*a.natAbs.divisors.card),mul_assoc (4*((m:ℝ)+1))]
  exact mul_le_mul_of_nonneg_left (h₂.trans (mul_le_mul_of_nonneg_left h₃
    (Nat.cast_nonneg _))) (by positivity)


def dualWidth (b : Cell) (Y : ℝ) := Y*b.R*b.E^2/b.E₀*b.C/b.D

def dualIndex (b : Cell) (Y : ℝ) (t : ℕ × ℕ) := Nat.log 2 ⌊dualWidth (keyCell b t) Y⌋₊

def bandIndex (b : Cell) (H : ℕ) (t : ℕ × ℕ) :=
  2*(Nat.log 2 ⌊16*(H:ℝ)*(keyCell b t).L⌋₊+1)

def rowIndex (b : Cell) := Nat.log 2 ⌊2*b.N⌋₊+1

private theorem above_floor (x : ℝ) : x < (2:ℝ)^(Nat.log 2 ⌊x⌋₊+1) := by
  have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ⌊x⌋₊
  have hh := (Nat.floor_lt' (pow_ne_zero _ (by norm_num : (2:ℕ) ≠ 0))).mp h
  push_cast at hh
  exact hh

theorem dualIndex_bounds {b : Cell} {Y : ℝ} {t : ℕ × ℕ}
    (hY : 1 ≤ dualWidth (keyCell b t) Y) :
    (2:ℝ)^(dualIndex b Y t) ≤ dualWidth (keyCell b t) Y ∧
      dualWidth (keyCell b t) Y < (2:ℝ)^(dualIndex b Y t + 1) := by
  refine ⟨?_,above_floor _⟩
  apply le_trans _ (Nat.floor_le (zero_le_one.trans hY))
  exact_mod_cast Nat.pow_log_le_self 2 (Nat.floor_pos.mpr hY).ne'

theorem bandIndex_bound (b : Cell) (H : ℕ) (t : ℕ × ℕ) :
    16*(H:ℝ)*(keyCell b t).L ≤ ((3:ℝ)/2)^(bandIndex b H t) := by
  unfold bandIndex
  rw [pow_mul]
  exact (above_floor _).le.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _)

theorem dualWidth_ge {b : Cell} {Y : ℝ} {x : CRTLabel} (h : b.Row x)
    (hY : 1 ≤ Y) (hR : 1 ≤ b.R) (hE : 1 ≤ b.E) (hN : 2 ≤ b.N) (hC : b.C = b.D*b.N) :
    1 ≤ dualWidth b Y := by
  have hD := b.hd
  have hE₀ := b.he₀
  have hE' := b.he
  have hR' := b.hr
  have hY' := zero_lt_one.trans_le hY
  have h₁ : x.e₀ ≤ x.e₁ := Nat.le_of_dvd h.crt.h₁ (Nat.gcd_dvd_left _ _)
  have h₂ : b.E₀ ≤ 2*b.E := h.e₀.1.trans ((Nat.cast_le.mpr h₁).trans h.e₁.2)
  rw [dualWidth,hC]
  rw [show Y*b.R*b.E^2/b.E₀*(b.D*b.N)/b.D = Y*b.R*b.E^2*b.N/b.E₀ by field_simp]
  apply (one_le_div hE₀).mpr
  calc
    _ ≤ 2*b.E := h₂
    _ ≤ 1*1*b.E^2*2 := by nlinarith [mul_le_mul_of_nonneg_left hE hE'.le]
    _ ≤ _ := by gcongr

theorem covered_auto {b : Cell} {Y V Q M : ℝ} {a : ℤ} {H g : ℕ} {t : ℕ × ℕ} {x : CRTLabel}
    (h : (keyCell b t).Row x)
    (hQ : 0 < Q) (hM : 0 < M) (hY : 1 ≤ Y) (hV : 0 < V)
    (hR : 1 ≤ b.R) (hE : 1 ≤ b.E) (hN : 2 ≤ b.N) (hC : b.C = b.D*b.N)
    (hg : g ∈ a.natAbs.divisors) (hr : b.R*b.E*Q ≤ 6*g*b.C) (hH : (H:ℝ) ≤ V*Q/M)
    (hroom : (100*Real.exp 6*(4*Real.pi))^2 * (2*Y) * 6 * a.natAbs * 256 * V ≤ M*b.D*b.N) :
    (keyCell b t).Covered (a/(g:ℤ)).natAbs H (dualIndex b Y t) := by
  have hY' := zero_lt_one.trans_le hY
  have hg' := Nat.pos_of_mem_divisors hg
  have he := b.he
  have hwidth := dualIndex_bounds (dualWidth_ge h hY hR hE hN hC)
  have hK : ((2^(dualIndex b Y t+1):ℕ):ℝ) ≤ dualWidth (keyCell b t) (2*Y) := by
    push_cast
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_left hwidth.1 (by norm_num : (0:ℝ) ≤ 2)).trans_eq
      (by unfold dualWidth; ring)
  have hR' : b.R ≤ 6*g*b.C/(Q*b.E) := by
    rw [le_div_iff₀ (by positivity)]
    exact le_trans (le_of_eq (by ring : b.R*(Q*b.E) = b.R*b.E*Q)) hr
  apply Cell.covered_of_lengths (b:=keyCell b t) (a:=(a/(g:ℤ)).natAbs) (K:=dualIndex b Y t) hQ hM (by positivity : (0:ℝ) < 2*Y)
    (by positivity : (0:ℝ) < 6*g) hV hR' hH hK
  have hdiv : (g:ℝ)*(a/(g:ℤ)).natAbs = (a.natAbs:ℝ) := by
    have heq := congrArg Int.natAbs (Int.ediv_mul_cancel (Int.natCast_dvd.mpr
      (Nat.dvd_of_mem_divisors hg) : (g:ℤ) ∣ a))
    rw [Int.natAbs_mul,Int.natAbs_natCast,mul_comm] at heq
    exact_mod_cast heq
  change _ ≤ M*b.D*b.N
  apply le_trans _ hroom
  rw [← hdiv]
  exact le_of_eq (by ring)

def shiftBand (g t : ℕ) :=
  (Icc (2^t) (2*2^t)).filter (fun k : ℕ => g ∣ k)

def levelAt (b : Cell) (t : ℕ) : Cell := { b with R := 2^t, hr := by positivity }

theorem shift_window {t g k : ℕ} (hk : k ∈ shiftBand g t) : Cell.interval ((2:ℝ)^t) k :=
  ⟨by exact_mod_cast (mem_Icc.mp (mem_filter.mp hk).1).1,
    by exact_mod_cast (mem_Icc.mp (mem_filter.mp hk).1).2⟩

theorem rowCut_mem {C D : Finset ℕ} {hc : ∀ c ∈ C, 0 < c} {g t : ℕ} {x : Site}
    {C₀ E₀ Q Δ : ℝ} (hx : x ∈ rowCut (sites hc D g) C₀ E₀ Q Δ g t) :
    x.1.k ∈ shiftBand g t ∧ x.1.c ∈ C ∧ x.2 ∈ D := by
  obtain ⟨hy,hk⟩ := mem_filter.mp hx
  obtain ⟨hc',hd,hp,_,hg⟩ := site_mem (mem_filter.mp hy).1
  subst t
  have hh := in_window hp
  exact ⟨mem_filter.mpr ⟨mem_Icc.mpr
    ⟨by exact_mod_cast hh.1,by exact_mod_cast hh.2⟩,hg⟩,hc',hd⟩

def energy (C D N : Finset ℕ) (η lam : ℕ → ℂ) :=
  (∑ c ∈ C, ‖convolution D N η lam c‖^2) * ∑ d ∈ D, ‖η d‖^2

theorem rowCut_energy {C D : Finset ℕ} {hc : ∀ c ∈ C, 0 < c} {g t : ℕ}
    {C₀ E₀ Q Δ : ℝ} (N : Finset ℕ) (η lam : ℕ → ℂ) (s : Bool) :
    (∑ x ∈ rowCut (sites hc D g) C₀ E₀ Q Δ g t, ‖orb D N η lam s x‖^2) ≤
      ((shiftBand g t).card:ℝ)*energy C D N η lam := by
  have h := site_energy
    (X:=rowCut (sites hc D g) C₀ E₀ Q Δ g t) (K:=shiftBand g t) (C:=C) (D:=D)
    (fun _ hx => rowCut_mem hx) (mirror s (convolution D N η lam)) (mirror s η)
  simpa only [orb,mirror_norm,energy,mul_assoc] using h


def actualPrice (b : Cell) (E N : Finset ℕ) (B : ℝ) (a : ℤ) (g t i : ℕ)
    (Y ω : ℝ) (j : ℕ) (hj : 2 ≤ j) :=
  price (levelAt b t) (shiftBand g t) E N B (a/(g:ℤ)) (2^i)
    (dualIndex (levelAt b t) Y) (bandIndex (levelAt b t) (2^i)) ω j hj

/- A single spectral price for the original signed E₂. The test on
M D N pays the large-height requirement for every label, including
after the Moebius split. The minimizing mode remains inside each
individual spectral packet. -/
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6800 in
theorem originalE2_price :
    ∃ T : ℝ, 0 < T ∧ ∀ {b : Cell} {C D E N : Finset ℕ} {η lam : ℕ → ℂ}
      {Q M Δ B Y V : ℝ} {m : ℕ} {a : ℤ},
      (∀ c ∈ C, b.C ≤ (c:ℝ) ∧ (c:ℝ) ≤ 4*b.C) →
      (∀ d ∈ D, b.D ≤ (d:ℝ) ∧ (d:ℝ) ≤ 4*b.D) →
      (∀ e ∈ E, Cell.interval b.E e) → (∀ n ∈ N, Cell.interval b.N n) →
      (∀ d ∈ D, ∀ n ∈ N, d*n ∈ C) →
      0 < Q → 0 < M → 0 < Δ → a ≠ 0 → |(a:ℝ)/M| ≤ b.C →
      0 ≤ B → B^2 ≤ b.W → (∀ n ∈ N, ‖lam n‖ ≤ B) →
      1 ≤ b.E → 2 ≤ b.N → b.C = b.D*b.N → 1 ≤ Y → 0 < V → (2:ℝ)^m ≤ V*Q/M →
      (100*Real.exp 6*(4*Real.pi))^2 * (2*Y) * 6 * a.natAbs * 256 * V ≤ M*b.D*b.N →
      ∀ {j : ℕ} (hj : 2 ≤ j),
      originalE2 C E (signedBand m) Q M Δ a (convolution D N η lam) (cutoff m) = 0 ∨
      ∃ i ≤ m, ∃ g ∈ a.natAbs.divisors, ∃ t : ℕ,
        (g:ℝ)*Δ ≤ 12*(2:ℝ)^t*b.E*Q ∧ (2:ℝ)^t*b.E*Q ≤ 6*g*b.C ∧
        ∃ ω : ℝ, |ω| ≤ 5*M/Q ∧ 0 ≤ actualPrice b E N B a g t i Y ω j hj ∧
        ‖originalE2 C E (signedBand m) Q M Δ a (convolution D N η lam) (cutoff m)‖ ≤
          dyadLoss m a b.C * (loss T (levelAt b t) Q b.C g (rowIndex b) *
            Real.sqrt (((shiftBand g t).card:ℝ)*energy C D N η lam *
              actualPrice b E N B a g t i Y ω j hj)) := by
  obtain ⟨T,hT,hp⟩ := switched_block_price
  refine ⟨T,hT,?_⟩
  intro b C D E N η lam Q M Δ B Y V m a hC hD he hn hz hQ hM hΔ ha hv hB hW hL hE hN
    hpC hY hV hH hroom j hj
  by_cases h0 : originalE2 C E (signedBand m) Q M Δ a (convolution D N η lam) (cutoff m) = 0
  · exact .inl h0
  have hc (c : ℕ) (h : c ∈ C) : 0 < c := Nat.cast_pos.mp (b.hc.trans_le (hC c h).1)
  obtain ⟨i,hi,s,g,hg,t,⟨hlo,hup⟩,hb⟩ :=
    originalE2_peak hc hC b.he he hz hQ hM hΔ ha (norm_pos_iff.mpr h0)
  let X := rowCut (sites hc D g) b.C b.E Q Δ g t
  let W := levelAt b t
  let K := shiftBand g t
  have hk (k : ℕ) (h : k ∈ K) : Cell.interval W.R k := shift_window h
  have hZ (z : ℕ × ℕ) (h : z ∈ E ×ˢ N) :
      Cell.interval W.E z.1 ∧ Cell.interval W.N z.2 ∧ 1 < z.2 := by
    obtain ⟨h₁,h₂⟩ := mem_product.mp h
    exact ⟨he _ h₁,hn _ h₂,by exact_mod_cast (show (1:ℝ) < z.2 from
      (show (1:ℝ) < 2 by norm_num).trans_le (hN.trans (hn _ h₂).1))⟩
  have hx (x : Site) (h : x ∈ X) : x.1.k ∈ K ∧ W.C ≤ (x.1.c:ℝ) ∧ (x.1.c:ℝ) ≤ 4*W.C ∧
      W.D ≤ (x.2:ℝ) ∧ (x.2:ℝ) ≤ 4*W.D := by
    obtain ⟨hk',hc',hd'⟩ := rowCut_mem h
    exact ⟨hk',(hC _ hc').1,(hC _ hc').2,hD _ hd'⟩
  have ha' : a/(g:ℤ) ≠ 0 := by
    intro heq
    apply ha
    calc
      _ = a/(g:ℤ)*(g:ℤ) := (Int.ediv_mul_cancel
        (Int.natCast_dvd.mpr (Nat.dvd_of_mem_divisors hg))).symm
      _ = 0 := by rw [heq,zero_mul]
  have hfreq : (1:ℕ) ≤ 2^i := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide))
  have hlen : (((2^i:ℕ):ℝ)) ≤ V*Q/M := by
    push_cast
    exact (pow_le_pow_right₀ (by norm_num) hi).trans hH
  have hw (z : ℕ × ℕ) (h : z ∈ E ×ˢ N) : ‖strand lam s z‖ ≤ B := by
    rw [strand,norm_star,mirror_norm]
    exact hL _ (mem_product.mp h).2
  have hr (z : ℕ × ℕ) (h : z ∈ E ×ˢ N) : z.2 < 2^(rowIndex b) := by
    have hlt := (hn _ (mem_product.mp h).2).2.trans_lt (above_floor _)
    unfold rowIndex
    exact_mod_cast hlt
  have hcover (v : ℕ × ℕ) (h : v ∈ (validLabels K (E ×ˢ N)).image baseKey) :
      (keyCell W v).Covered (a/(g:ℤ)).natAbs (2^i) (dualIndex W Y v) := by
    obtain ⟨p,hp',hv'⟩ := mem_image.mp h
    have hr' := grouped_row (b:=W) hk hZ v p (mem_filter.mpr ⟨hp',hv'⟩)
    exact covered_auto (b:=W) hr' hQ hM hY hV (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
      hE hN hpC hg hup hlen hroom
  obtain ⟨ω,hω,hprice,hu⟩ := hp (b:=W) (A:=orb D N η lam s) (Δ:=Δ) ha' hfreq hQ hM
    b.hc hv hk hZ hx hB hW hw (rowIndex b) hr (dualIndex W Y) (bandIndex W (2^i))
    (fun v _ => bandIndex_bound W (2^i) v) hcover hj
  refine .inr ⟨i,hi,g,hg,t,hlo,hup,ω,hω,hprice,hb.trans ?_⟩
  have hpos : 0 ≤ loss T W Q b.C g (rowIndex b) := by
    have h₁ := W.hr
    have h₂ := W.he
    have h₃ := W.hn
    have h₄ := b.hc
    unfold loss
    positivity
  apply mul_le_mul_of_nonneg_left _ (by unfold dyadLoss; positivity)
  apply hu.trans
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
    (rowCut_energy (hc:=hc) (g:=g) (t:=t) (C₀:=b.C) (E₀:=b.E) (Q:=Q) (Δ:=Δ) N η lam s)
      hprice)) hpos

end
end MaynardReduction.TripleCRT
