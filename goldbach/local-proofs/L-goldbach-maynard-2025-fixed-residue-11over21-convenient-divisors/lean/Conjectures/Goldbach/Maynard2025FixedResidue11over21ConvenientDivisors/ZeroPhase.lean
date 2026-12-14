import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.Energy

namespace MaynardReduction
open Finset

namespace FactorRow
abbrev Point := FactorRow × ℤ × ℤ

def zeroSet (H : Finset ℤ) (S : Finset FactorRow) :=
  (S ×ˢ H ×ˢ H).filter fun p => phase 1 p.1 p.2 = 0

def outerKey (p : Point) := (p.1.q,p.2.1,p.1.k,p.1.m)
def innerKey (p : Point) := (outerKey p,p.1.j)
def initialProd (p : Point) := p.2.1*p.1.k*p.1.m

variable {H N K Q : Finset ℤ} {S : Finset FactorRow} {D : ℕ} {p z : Point}

theorem zero_eq (hp : p ∈ zeroSet H S) :
    initialProd p*p.1.v = p.2.2*p.1.j*p.1.n*p.1.u := by
  have h := (mem_filter.mp hp).2
  simp only [phase,one_mul,sub_eq_zero] at h
  exact h

theorem initialProd_ne (hp : p ∈ zeroSet H S) (hg : ∀ b ∈ S, b.Good) (hh : (0 : ℤ) ∉ H) :
    initialProd p ≠ 0 := by
  obtain ⟨hb,hxy⟩ := mem_product.mp (mem_filter.mp hp).1
  have hx : p.2.1 ≠ 0 := fun he => hh (he ▸ (mem_product.mp hxy).1)
  exact mul_ne_zero (mul_ne_zero hx (hg _ hb).k) (hg _ hb).m.ne'

theorem step_dvd (hp : p ∈ zeroSet H S) (hc : IsCoprime p.1.m p.1.j) :
    p.1.j ∣ initialProd p := by
  apply (hc.add_mul_left_left p.1.q).symm.dvd_of_dvd_mul_right
  change p.1.j ∣ initialProd p * p.1.v
  rw [zero_eq hp]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _

theorem n_dvd (hp : p ∈ zeroSet H S) : p.1.n ∣ initialProd p * p.1.v := by
  rw [zero_eq hp]
  exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

theorem initialProd_eq (he : outerKey p = outerKey z) : initialProd p = initialProd z := by
  simp only [outerKey,Prod.mk.injEq] at he
  simp only [initialProd,he.2.1,he.2.2.1,he.2.2.2]

theorem v_eq (he : innerKey p = innerKey z) : p.1.v = z.1.v := by
  simp only [innerKey,outerKey,Prod.mk.injEq] at he
  simp only [v,he.1.2.2.2,he.2,he.1.1]

theorem point_eq (hp : p ∈ zeroSet H S) (hz : z ∈ zeroSet H S)
    (hg : ∀ b ∈ S, b.Good) (he : innerKey p = innerKey z)
    (hn : p.1.n.natAbs = z.1.n.natAbs) : p = z := by
  have ha := hg _ (mem_product.mp (mem_filter.mp hp).1).1
  have hb := hg _ (mem_product.mp (mem_filter.mp hz).1).1
  have h : p.1.n = z.1.n := by
    have := ha.n
    have := hb.n
    omega
  have ht := zero_eq hp
  rw [initialProd_eq (Prod.mk.inj he).1,v_eq he,zero_eq hz] at ht
  simp only [innerKey,outerKey,Prod.mk.injEq] at he
  have hu : p.1.u = z.1.u := by simp only [u,h,he.1.2.2.1,he.1.1]
  rw [h,hu,he.2] at ht
  have hy := mul_right_cancel₀ hb.j (mul_right_cancel₀ hb.n.ne' (mul_right_cancel₀ hb.u.ne' ht))
  rcases p with ⟨⟨n,k,m,j,q⟩,x,y⟩
  rcases z with ⟨⟨n',k',m',j',q'⟩,x',y'⟩
  dsimp only at he h hy
  obtain ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩ := he
  subst_vars
  rfl


theorem zero_inner (hg : ∀ b ∈ S, b.Good) (hh : (0 : ℤ) ∉ H)
    (ht : ∀ p ∈ zeroSet H S, (initialProd p*p.1.v).natAbs.divisors.card ≤ D) :
    (zeroSet H S).card ≤ ((zeroSet H S).image innerKey).card * D := by
  apply fibre_bound
  intro z hz
  apply le_trans _ (ht z hz)
  apply card_le_card_of_injOn fun p => p.1.n.natAbs
  · intro p hp
    obtain ⟨hs,he⟩ := mem_filter.mp hp
    have hb := hg _ (mem_product.mp (mem_filter.mp hz).1).1
    have hd := n_dvd hs
    rw [initialProd_eq (Prod.mk.inj he).1,v_eq he] at hd
    exact Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr hd,
      Int.natAbs_ne_zero.mpr (mul_ne_zero (initialProd_ne hz hg hh) hb.v.ne')⟩
  intro x hx y hy hn
  obtain ⟨hs,he⟩ := mem_filter.mp hx
  obtain ⟨hs',he'⟩ := mem_filter.mp hy
  exact point_eq hs hs' hg (he.trans he'.symm) hn

theorem zero_outer (hg : ∀ b ∈ S, b.Good) (hh : (0 : ℤ) ∉ H)
    (hc : ∀ b ∈ S, IsCoprime b.m b.j)
    (ht : ∀ p ∈ zeroSet H S, (initialProd p).natAbs.divisors.card ≤ D) :
    ((zeroSet H S).image innerKey).card ≤ ((zeroSet H S).image outerKey).card * (D*2) := by
  have hi : ((zeroSet H S).image innerKey).image Prod.fst = (zeroSet H S).image outerKey := by
    rw [image_image]
    rfl
  rw [← hi]
  apply fibre_bound
  intro key hk
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hk
  let T := (initialProd z).natAbs.divisors ×ˢ (univ : Finset Bool)
  have ht' : T.card ≤ D*2 := by
    simp only [T,card_product,card_univ,Fintype.card_bool]
    exact Nat.mul_le_mul_right _ (ht z hz)
  apply le_trans _ ht'
  apply card_le_card_of_injOn fun p => (p.2.natAbs,decide (0 ≤ p.2))
  · intro key hk
    obtain ⟨hs,he⟩ := mem_filter.mp hk
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hs
    have hd := step_dvd hp (hc _ (mem_product.mp (mem_filter.mp hp).1).1)
    rw [initialProd_eq (p := p) (z := z) he] at hd
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr hd,
      Int.natAbs_ne_zero.mpr (initialProd_ne hz hg hh)⟩,mem_univ _⟩
  intro x hx y hy hn
  apply Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  simp only [Prod.mk.injEq,decide_eq_decide] at hn
  omega

theorem zero_bound (hg : ∀ b ∈ S, b.Good) (hh : (0 : ℤ) ∉ H)
    (hc : ∀ b ∈ S, IsCoprime b.m b.j) (hr : ∀ b ∈ S, b.Ranges N K Q)
    (ht : ∀ p ∈ zeroSet H S, (initialProd p).natAbs.divisors.card ≤ D)
    (hu : ∀ p ∈ zeroSet H S, (initialProd p*p.1.v).natAbs.divisors.card ≤ D) :
    (zeroSet H S).card ≤ 2 * Q.card * H.card * K.card * N.card * D^2 := by
  have hsub : (zeroSet H S).image outerKey ⊆ Q ×ˢ H ×ˢ K ×ˢ N := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨hb,hxy⟩ := mem_product.mp (mem_filter.mp hp).1
    have h := hr _ hb
    exact mem_product.mpr ⟨h.q,mem_product.mpr ⟨(mem_product.mp hxy).1,mem_product.mpr ⟨h.k,h.m⟩⟩⟩
  apply (zero_inner hg hh hu).trans
  apply (Nat.mul_le_mul_right D (zero_outer hg hh hc ht)).trans
  apply (Nat.mul_le_mul_right D (Nat.mul_le_mul_right (D*2) (card_le_card hsub))).trans
  simp only [card_product]
  exact le_of_eq (by ring)

end FactorRow

end MaynardReduction
