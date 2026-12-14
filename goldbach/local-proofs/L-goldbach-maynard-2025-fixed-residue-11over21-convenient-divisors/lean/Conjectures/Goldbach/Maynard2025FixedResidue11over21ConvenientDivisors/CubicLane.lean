import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.CubicK3

/- Section 20. Reindex the entire six-variable trace by the single
degenerate conductor, its share in the first modulus, and the three
frequency gcds. Every new frequency mask is independent of both
remaining moduli except for the unit condition of the cubic form. -/
namespace MaynardReduction.FactorRow
open Finset Real Dwork.Tau
open scoped Classical
noncomputable section

abbrev CubicRow := ℕ × CubicIndex × (ℕ × ℕ)

def cubicLift (t s u v w : ℕ) (z : CubicRow) : CubicRow :=
  (t*z.1,(s*z.2.1.1,z.2.1.2.1,w*z.2.1.2.2),u*z.2.2.1,v*z.2.2.2)

def cubicTag (z : CubicRow) : ℕ × CubicKey :=
  let n := z.1*z.2.1.1
  let d := (z.2.2.1*z.2.2.2*z.2.1.2.2).gcd n
  (d,z.1.gcd d,z.2.2.1.gcd n,z.2.2.2.gcd n,z.2.1.2.2.gcd n)

structure CubicSpec (a : ℤ) (f d t s u v w : ℕ) : Prop where
  sq : Squarefree d
  cop : (a.natAbs*f).Coprime d
  conductor : t*s = d
  fstDvd : u ∣ d
  second : v ∣ d
  third : w ∣ d
  cover : d ∣ u*v*w

theorem cubic_tag_spec {a : ℤ} {f q r b k i j : ℕ}
    (hs : Squarefree (q*r)) (hc : (a.natAbs*f*b).Coprime (q*r)) :
    let d := (i*j*k).gcd (q*r)
    CubicSpec a f d (q.gcd d) (r.gcd d) (i.gcd (q*r)) (j.gcd (q*r)) (k.gcd (q*r)) := by
  intro d
  have hd : d ∣ q*r := Nat.gcd_dvd_right _ _
  have hg (x : ℕ) (hx : x ∣ i*j*k) : x.gcd (q*r) ∣ d :=
    Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans hx) (Nat.gcd_dvd_right _ _)
  refine ⟨hs.squarefree_of_dvd hd,(Nat.coprime_mul_iff_left.mp hc).1.of_dvd_right hd,
    ?_,hg _ (dvd_mul_of_dvd_left (dvd_mul_right _ _) _),
    hg _ (dvd_mul_of_dvd_left (dvd_mul_left _ _) _),hg _ (dvd_mul_left _ _),
    cubic_key_cover _ _ _ _⟩
  rw [Nat.gcd_comm q,Nat.gcd_comm r,← (Nat.coprime_of_squarefree_mul hs).gcd_mul,
    Nat.gcd_eq_left hd]

def cubicPre (A : Finset ℕ) (d t : ℕ) :=
  (A.filter (fun x => x.gcd d = t)).image fun x => x/t

def cubicPrePair (P : Finset (ℕ × ℕ)) (d u v : ℕ) :=
  (P.filter (fun p => p.1.gcd d = u ∧ p.2.gcd d = v)).image fun p => (p.1/u,p.2/v)

theorem cubic_pre_mem {A : Finset ℕ} {d t q : ℕ} (ht : 0 < t) :
    q ∈ cubicPre A d t ↔ t*q ∈ A ∧ (t*q).gcd d = t := by
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    obtain ⟨hm,hg⟩ := mem_filter.mp hx
    have hd : t ∣ x := hg ▸ Nat.gcd_dvd_left x d
    rw [Nat.mul_div_cancel' hd]
    exact ⟨hm,hg⟩
  intro h
  exact mem_image.mpr ⟨t*q,mem_filter.mpr h,Nat.mul_div_cancel_left _ ht⟩

theorem cubic_pre_pair_mem {P : Finset (ℕ × ℕ)} {d u v i j : ℕ}
    (hu : 0 < u) (hv : 0 < v) :
    (i,j) ∈ cubicPrePair P d u v ↔
      (u*i,v*j) ∈ P ∧ (u*i).gcd d = u ∧ (v*j).gcd d = v := by
  constructor
  · intro h
    obtain ⟨⟨x,y⟩,hx,he⟩ := mem_image.mp h
    obtain ⟨h₁,h₂⟩ : x/u = i ∧ y/v = j := Prod.mk.inj he
    subst i j
    obtain ⟨hm,hx',hy'⟩ := mem_filter.mp hx
    have h₃ : x.gcd d = u := hx'
    have h₄ : y.gcd d = v := hy'
    have hd : u ∣ x := h₃ ▸ Nat.gcd_dvd_left x d
    have hd' : v ∣ y := h₄ ▸ Nat.gcd_dvd_left y d
    rw [Nat.mul_div_cancel' hd,Nat.mul_div_cancel' hd']
    exact ⟨hm,h₃,h₄⟩
  intro h
  exact mem_image.mpr ⟨(u*i,v*j),mem_filter.mpr h,
    Prod.ext (Nat.mul_div_cancel_left _ hu) (Nat.mul_div_cancel_left _ hv)⟩

def cubicRawSet (a : ℤ) (f : ℕ) (A I B K : Finset ℕ) (P : Finset (ℕ × ℕ)) :=
  (A ×ˢ ((I ×ˢ (B ×ˢ K)) ×ˢ P)).filter fun z =>
    Squarefree (z.1*z.2.1.1) ∧ (a.natAbs*f*z.2.1.2.1).Coprime (z.1*z.2.1.1)

def cubicGoodSet (a : ℤ) (f : ℕ) (A I B K : Finset ℕ) (P : Finset (ℕ × ℕ)) :=
  (A ×ˢ ((I ×ˢ (B ×ˢ K)) ×ˢ P)).filter fun z =>
    cubicSupport a f z.1 z.2.1 ∧ z.2.2.1.Coprime (z.1*z.2.1.1) ∧
      z.2.2.2.Coprime (z.1*z.2.1.1)

def cubicLane (a : ℤ) (f d t s u v w : ℕ)
    (A I B K : Finset ℕ) (P : Finset (ℕ × ℕ)) :=
  cubicGoodSet (a*((u*v*w:ℕ):ℤ)) (f*d^3) (cubicPre A d t) (cubicPre I d s)
    (B.filter (fun b => b.Coprime d)) (cubicPre K d w) (cubicPrePair P d u v)

theorem cubic_lane_coprime {a : ℤ} {f d t s u v w : ℕ}
    (hs : CubicSpec a f d t s u v w) (m b k i j : ℕ) :
    ((a*((u*v*w:ℕ):ℤ)).natAbs*(f*d^3)*(b*k)).Coprime m ∧
      i.Coprime m ∧ j.Coprime m ↔
      d.Coprime m ∧ (a.natAbs*f*b).Coprime m ∧ (i*j*k).Coprime m := by
  have hu := fun h : d.Coprime m => h.of_dvd_left hs.fstDvd
  have hv := fun h : d.Coprime m => h.of_dvd_left hs.second
  have hw := fun h : d.Coprime m => h.of_dvd_left hs.third
  simp only [Int.natAbs_mul,Int.natAbs_natCast,Nat.coprime_mul_iff_left,
    Nat.coprime_pow_left_iff (by decide : 0 < 3)]
  tauto

theorem cubic_lane_gcd {a : ℤ} {f d t s u v w m : ℕ}
    (hs : CubicSpec a f d t s u v w) (hm : d.Coprime m) (i j k : ℕ) :
    (u*i*(v*j)*(w*k)).gcd (d*m) = d ∧
      (u*i).gcd (d*m) = u ∧ (v*j).gcd (d*m) = v ∧ (w*k).gcd (d*m) = w ↔
    (i*j*k).Coprime m ∧
      (u*i).gcd d = u ∧ (v*j).gcd d = v ∧ (w*k).gcd d = w := by
  have hg {x : ℕ} (hx : x.Coprime m) : x.gcd (d*m) = x.gcd d := by
    rw [hm.gcd_mul,hx.gcd_eq_one,mul_one]
  constructor
  · rintro ⟨h,h₁,h₂,h₃⟩
    obtain ⟨huv,hw⟩ := Nat.coprime_mul_iff_left.mp (cubic_factor_unit hm h)
    obtain ⟨hu,hv⟩ := Nat.coprime_mul_iff_left.mp huv
    rw [hg hu] at h₁
    rw [hg hv] at h₂
    rw [hg hw] at h₃
    exact ⟨((Nat.coprime_mul_iff_left.mp hu).2.mul_left
      (Nat.coprime_mul_iff_left.mp hv).2).mul_left (Nat.coprime_mul_iff_left.mp hw).2,
      h₁,h₂,h₃⟩
  rintro ⟨h,h₁,h₂,h₃⟩
  obtain ⟨hij,hk⟩ := Nat.coprime_mul_iff_left.mp h
  obtain ⟨hi,hj⟩ := Nat.coprime_mul_iff_left.mp hij
  have hu := (hm.of_dvd_left hs.fstDvd).mul_left hi
  have hv := (hm.of_dvd_left hs.second).mul_left hj
  have hw := (hm.of_dvd_left hs.third).mul_left hk
  have hd : d ∣ u*i*(v*j)*(w*k) := hs.cover.trans ⟨i*j*k,by ring⟩
  rw [hg ((hu.mul_left hv).mul_left hw),Nat.gcd_eq_right hd,hg hu,hg hv,hg hw]
  exact ⟨rfl,h₁,h₂,h₃⟩

set_option maxHeartbeats 800000 in
theorem cubic_lane_mask {a : ℤ} {f d t s u v w : ℕ}
    (hs : CubicSpec a f d t s u v w) (q r b k i j : ℕ) :
    (Squarefree (d*(q*r)) ∧ (a.natAbs*f*b).Coprime (d*(q*r))) ∧
      (u*i*(v*j)*(w*k)).gcd (d*(q*r)) = d ∧ (t*q).gcd d = t ∧
      (u*i).gcd (d*(q*r)) = u ∧ (v*j).gcd (d*(q*r)) = v ∧
        (w*k).gcd (d*(q*r)) = w ↔
    ((t*q).gcd d = t ∧ (s*r).gcd d = s ∧ b.Coprime d ∧ (w*k).gcd d = w ∧
        (u*i).gcd d = u ∧ (v*j).gcd d = v) ∧
      (cubicSupport (a*((u*v*w:ℕ):ℤ)) (f*d^3) q (r,b,k) ∧
        i.Coprime (q*r) ∧ j.Coprime (q*r)) := by
  have hc : (a.natAbs*f*b).Coprime d ↔ b.Coprime d := by
    rw [Nat.coprime_mul_iff_left,and_iff_right hs.cop]
  have h := cubic_lane_coprime hs (q*r) b k i j
  have hcop : (a.natAbs*f*b).Coprime (d*(q*r)) ↔
      b.Coprime d ∧ (a.natAbs*f*b).Coprime (q*r) := by
    rw [Nat.coprime_mul_iff_right,hc]
  simp only [cubicSupport,Nat.squarefree_mul_iff,hcop]
  by_cases hm : d.Coprime (q*r)
  · have hv := (Nat.coprime_mul_iff_right.mp hm).2.symm
    have hsr : (s*r).gcd d = s := by
      rw [hv.gcd_mul_right_cancel,Nat.gcd_eq_left (show s ∣ d from ⟨t,by
        rw [mul_comm,hs.conductor]⟩)]
    have he := cubic_lane_gcd hs hm i j k
    have hd := hs.sq
    tauto
  tauto

set_option maxHeartbeats 800000 in
theorem cubic_lift_mem {a : ℤ} {f d t s u v w : ℕ}
    (hs : CubicSpec a f d t s u v w) (A I B K : Finset ℕ) (P : Finset (ℕ × ℕ))
    (z : CubicRow) :
    cubicLift t s u v w z ∈
      (cubicRawSet a f A I B K P).filter (fun x => cubicTag x = (d,t,u,v,w)) ↔
        z ∈ cubicLane a f d t s u v w A I B K P := by
  obtain ⟨q,⟨r,b,k⟩,i,j⟩ := z
  have hd : 0 < d := Nat.pos_of_ne_zero hs.sq.ne_zero
  have ht := Nat.pos_of_ne_zero (left_ne_zero_of_mul (hs.conductor.trans_ne hd.ne'))
  have hs' := Nat.pos_of_ne_zero (right_ne_zero_of_mul (hs.conductor.trans_ne hd.ne'))
  have hu := Nat.pos_of_dvd_of_pos hs.fstDvd hd
  have hv := Nat.pos_of_dvd_of_pos hs.second hd
  have hw := Nat.pos_of_dvd_of_pos hs.third hd
  have htq : t*q*(s*r) = d*(q*r) := by rw [mul_mul_mul_comm,hs.conductor]
  have he := cubic_lane_mask hs q r b k i j
  simp only [cubicLift,cubicRawSet,cubicTag,cubicLane,cubicGoodSet,mem_filter,
    mem_product,Prod.mk.injEq,cubic_pre_mem ht,cubic_pre_mem hs',cubic_pre_mem hw,
    cubic_pre_pair_mem hu hv,htq]
  by_cases h : (u*i*(v*j)*(w*k)).gcd (d*(q*r)) = d
  · rw [h] at he ⊢
    tauto
  tauto

theorem cubic_lift_inj {a : ℤ} {f d t s u v w : ℕ}
    (hs : CubicSpec a f d t s u v w) : Function.Injective (cubicLift t s u v w) := by
  have hd : 0 < d := Nat.pos_of_ne_zero hs.sq.ne_zero
  have ht := Nat.pos_of_ne_zero (left_ne_zero_of_mul (hs.conductor.trans_ne hd.ne'))
  have hs' := Nat.pos_of_ne_zero (right_ne_zero_of_mul (hs.conductor.trans_ne hd.ne'))
  have hu := Nat.pos_of_dvd_of_pos hs.fstDvd hd
  have hv := Nat.pos_of_dvd_of_pos hs.second hd
  have hw := Nat.pos_of_dvd_of_pos hs.third hd
  rintro ⟨q,⟨r,b,k⟩,i,j⟩ ⟨q',⟨r',b',k'⟩,i',j'⟩ h
  simp only [cubicLift,Prod.mk.injEq] at h ⊢
  obtain ⟨h₁,⟨h₂,h₃,h₄⟩,h₅,h₆⟩ := h
  exact ⟨Nat.eq_of_mul_eq_mul_left ht h₁,⟨Nat.eq_of_mul_eq_mul_left hs' h₂,h₃,
    Nat.eq_of_mul_eq_mul_left hw h₄⟩,Nat.eq_of_mul_eq_mul_left hu h₅,
    Nat.eq_of_mul_eq_mul_left hv h₆⟩

theorem cubic_lane_image {a : ℤ} {f d t s u v w : ℕ}
    (hs : CubicSpec a f d t s u v w) (A I B K : Finset ℕ) (P : Finset (ℕ × ℕ)) :
    (cubicLane a f d t s u v w A I B K P).image (cubicLift t s u v w) =
      (cubicRawSet a f A I B K P).filter (fun x => cubicTag x = (d,t,u,v,w)) := by
  ext z
  constructor
  · intro hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact (cubic_lift_mem hs A I B K P x).mpr hx
  obtain ⟨q,⟨r,b,k⟩,i,j⟩ := z
  intro hz
  obtain ⟨hx,hy⟩ := mem_filter.mp hz
  obtain ⟨h₁,h₂⟩ := (mem_filter.mp hx).2
  have hspec := cubic_tag_spec (a:=a) (f:=f) (b:=b) (i:=i) (j:=j) (k:=k)
    (q:=q) (r:=r) h₁ h₂
  dsimp only at hspec
  simp only [cubicTag,Prod.mk.injEq] at hy
  obtain ⟨hd,ht,hu,hv,hw⟩ := hy
  rw [hd] at ht hspec
  rw [ht] at hspec
  have ht' := Nat.pos_of_ne_zero (left_ne_zero_of_mul (hs.conductor.trans_ne hs.sq.ne_zero))
  have hr : r.gcd d = s :=
    Nat.eq_of_mul_eq_mul_left ht' (hspec.conductor.trans hs.conductor.symm)
  have hq : t ∣ q := ht ▸ Nat.gcd_dvd_left q d
  have hr' : s ∣ r := hr ▸ Nat.gcd_dvd_left r d
  have hi : u ∣ i := hu ▸ Nat.gcd_dvd_left i (q*r)
  have hj : v ∣ j := hv ▸ Nat.gcd_dvd_left j (q*r)
  have hk : w ∣ k := hw ▸ Nat.gcd_dvd_left k (q*r)
  let y : CubicRow := (q/t,(r/s,b,k/w),i/u,j/v)
  have he : cubicLift t s u v w y = (q,(r,b,k),i,j) := by
    simp only [cubicLift,y,Nat.mul_div_cancel' hq,Nat.mul_div_cancel' hr',
      Nat.mul_div_cancel' hi,Nat.mul_div_cancel' hj,Nat.mul_div_cancel' hk]
  exact mem_image.mpr ⟨y,(cubic_lift_mem hs A I B K P y).mp (he.symm ▸ hz),he⟩

def cubicRawKernel (a : ℤ) (f n b i j k : ℕ) : ℂ :=
  if hn : n ≠ 0 then
    let _ : NeZero n := ⟨hn⟩
    K (i:ZMod n) (j:ZMod n) (((a:ZMod n)*((b*f:ℕ):ZMod n)⁻¹)*(k:ZMod n))
  else 0

def cubicGoodKernel (a : ℤ) (f n b i j k : ℕ) : ℂ :=
  cubicKl n ((a:ZMod n)*((i*j*k:ℕ):ZMod n)*((b:ZMod n)*(f:ZMod n))⁻¹)

theorem cubic_lane_kernel {a : ℤ} {f d t s u v w m b k i j : ℕ} [NeZero d] [NeZero m]
    (hs : CubicSpec a f d t s u v w)
    (hc : (a.natAbs*f*b).Coprime (d*m)) (hm : d.Coprime m)
    (hg : (u*i*(v*j)*(w*k)).gcd (d*m) = d)
    (hu : (u*i).gcd (d*m) = u) (hv : (v*j).gcd (d*m) = v)
    (hw : (w*k).gcd (d*m) = w) :
    cubicRawKernel a f (d*m) b (u*i) (v*j) (w*k) =
      cubicBad d u v w * (m:ℂ) *
        cubicGoodKernel (a*((u*v*w:ℕ):ℤ)) (f*d^3) m b i j k := by
  have hc' : (a.natAbs*(b*f)).Coprime (d*m) := by
    rw [Nat.mul_comm b f,← Nat.mul_assoc]
    exact hc
  rw [cubicRawKernel,dite_eq_left (NeZero.ne (d*m)),cubic_actual_split hm hs.sq a b f _ _ _ hc' hg,
    hu,hv,hw,cubicGoodKernel,cubicKl,dite_eq_left (NeZero.ne m)]
  have he : (a:ZMod m)*((u*i*(v*j)*(w*k):ℕ):ZMod m)*((b*(f*d^3):ℕ):ZMod m)⁻¹ =
      ((a*((u*v*w:ℕ):ℤ):ℤ):ZMod m)*((i*j*k:ℕ):ZMod m)*
        ((b:ZMod m)*((f*d^3:ℕ):ZMod m))⁻¹ := by
    push_cast
    ring
  rw [he,mul_assoc (cubicBad d u v w),mul_inv_cancel_left₀
    (Nat.cast_ne_zero.mpr (NeZero.ne m) : (m:ℂ) ≠ 0)]

def cubicRawValue (a : ℤ) (f Q R : ℕ) (c : ℕ → ℕ → ℂ) (α : ℕ → ℂ)
    (V : ℕ → ℕ × ℕ → ℂ) (z : CubicRow) : ℂ :=
  ((Q*R:ℕ):ℂ)⁻¹*c z.1 z.2.1.1 * α z.2.1.2.1 * V z.1 z.2.2 *
    cubicRawKernel a f (z.1*z.2.1.1) z.2.1.2.1 z.2.2.1 z.2.2.2 z.2.1.2.2

def cubicGoodValue (a : ℤ) (f : ℕ) (c : ℕ → ℕ → ℂ) (α : ℕ → ℂ)
    (V : ℕ → ℕ × ℕ → ℂ) (z : CubicRow) : ℂ :=
  c z.1 z.2.1.1 * α z.2.1.2.1 *
    (V z.1 z.2.2 * cubicGoodKernel a f (z.1*z.2.1.1) z.2.1.2.1 z.2.2.1 z.2.2.2 z.2.1.2.2)

theorem cubic_good_sum (a : ℤ) (f : ℕ) (A I B K : Finset ℕ) (P : Finset (ℕ × ℕ))
    (c : ℕ → ℕ → ℂ) (α : ℕ → ℂ) (V : ℕ → ℕ × ℕ → ℂ) :
    (∑ z ∈ cubicGoodSet a f A I B K P, cubicGoodValue a f c α V z) =
      cubicK3 a f A I B K P c α V := by
  rw [cubicGoodSet,sum_filter,sum_product,cubicK3]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_product,sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : cubicSupport a f q x
  · rw [ite_eq_left hx,sum_filter,mul_sum]
    refine sum_congr rfl fun p _ => ?_
    simp only [cubicGoodValue,cubicGoodKernel,hx,true_and,mul_ite,mul_zero]
  simp [hx]

def cubicCoeff (d t s Q R : ℕ) (c : ℕ → ℕ → ℂ) (q r : ℕ) : ℂ :=
  ((d*(q*r):ℕ):ℂ) * ((Q*R:ℕ):ℂ)⁻¹ * c (t*q) (s*r)

def cubicOuter (t u v : ℕ) (V : ℕ → ℕ × ℕ → ℂ) (q : ℕ) (p : ℕ × ℕ) : ℂ :=
  V (t*q) (u*p.1,v*p.2)

set_option maxHeartbeats 700000 in
theorem cubic_lane_value {a : ℤ} {f d t s u v w : ℕ} [NeZero d]
    (hs : CubicSpec a f d t s u v w) {A I B K : Finset ℕ} {P : Finset (ℕ × ℕ)}
    (Q R : ℕ) (c : ℕ → ℕ → ℂ) (α : ℕ → ℂ) (V : ℕ → ℕ × ℕ → ℂ)
    (z : CubicRow) (hz : z ∈ cubicLane a f d t s u v w A I B K P) :
    cubicRawValue a f Q R c α V (cubicLift t s u v w z) =
      cubicBad d u v w * (d:ℂ)⁻¹ *
        cubicGoodValue (a*((u*v*w:ℕ):ℤ)) (f*d^3) (cubicCoeff d t s Q R c) α
          (cubicOuter t u v V) z := by
  obtain ⟨q,⟨r,b,k⟩,i,j⟩ := z
  have htq : t*q*(s*r) = d*(q*r) := by rw [mul_mul_mul_comm,hs.conductor]
  have hh := (cubic_lift_mem hs A I B K P _).mpr hz
  simp only [cubicLift,cubicRawSet,mem_filter,cubicTag,Prod.mk.injEq,htq] at hh
  obtain ⟨⟨_,hsq,hc⟩,hg,_,hu,hv,hw⟩ := hh
  have : NeZero (q*r) := ⟨hsq.of_mul_right.ne_zero⟩
  have he := cubic_lane_kernel hs hc (Nat.coprime_of_squarefree_mul hsq) hg hu hv hw
  simp only [cubicRawValue,cubicLift,cubicGoodValue,cubicCoeff,cubicOuter,htq,he]
  rw [Nat.cast_mul d]
  have hd : (d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  calc
    _ = (1:ℂ)*_ := (one_mul _).symm
    _ = _ := by rw [← inv_mul_cancel₀ hd]; ring

theorem cubic_lane_sum {a : ℤ} {f d t s u v w : ℕ} [NeZero d]
    (hs : CubicSpec a f d t s u v w) (A I B K : Finset ℕ) (P : Finset (ℕ × ℕ))
    (Q R : ℕ) (c : ℕ → ℕ → ℂ) (α : ℕ → ℂ) (V : ℕ → ℕ × ℕ → ℂ) :
    (∑ z ∈ (cubicRawSet a f A I B K P).filter (fun x => cubicTag x = (d,t,u,v,w)),
      cubicRawValue a f Q R c α V z) =
      cubicBad d u v w * (d:ℂ)⁻¹ *
        cubicK3 (a*((u*v*w:ℕ):ℤ)) (f*d^3) (cubicPre A d t) (cubicPre I d s)
          (B.filter (fun b => b.Coprime d)) (cubicPre K d w) (cubicPrePair P d u v)
          (cubicCoeff d t s Q R c) α (cubicOuter t u v V) := by
  rw [← cubic_lane_image hs,sum_image (cubic_lift_inj hs).injOn,← cubic_good_sum,mul_sum]
  exact sum_congr rfl fun z hz => cubic_lane_value hs Q R c α V z hz

def cubicLo (L d : ℕ) := (L-1)/d+1

theorem cubic_lo_scale (L d : ℕ) (hd : 0 < d) : L ≤ d*cubicLo L d := by
  have h := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self ((L-1)/d))
  change L-1 < ((L-1)/d+1)*d at h
  unfold cubicLo
  rw [Nat.mul_comm d]
  omega

theorem cubic_interval {t L H x : ℕ} (ht : 0 < t) (hl : 0 < L)
    (h : t*x ∈ Icc L H) : x ∈ Icc (cubicLo L t) (H/t) := by
  obtain ⟨hu,hv⟩ := mem_Icc.mp h
  rw [Nat.mul_comm t] at hu hv
  have hi : (L-1)/t < x := (Nat.div_lt_iff_lt_mul ht).mpr (by omega)
  exact mem_Icc.mpr ⟨hi,(Nat.le_div_iff_mul_le ht).mpr hv⟩

theorem cubic_pre_subset {A : Finset ℕ} {L H t : ℕ} (d : ℕ)
    (ht : 0 < t) (hl : 0 < L) (hA : A ⊆ Icc L H) :
    cubicPre A d t ⊆ Icc (cubicLo L t) (H/t) :=
  fun _ hx => cubic_interval ht hl (hA ((cubic_pre_mem ht).mp hx).1)

theorem cubic_pre_pair_subset {P : Finset (ℕ × ℕ)} {H₁ H₂ u v : ℕ} (d : ℕ)
    (hu : 0 < u) (hv : 0 < v) (hP : P ⊆ Icc 1 H₁ ×ˢ Icc 1 H₂) :
    cubicPrePair P d u v ⊆ Icc 1 (H₁/u) ×ˢ Icc 1 (H₂/v) := by
  rintro ⟨i,j⟩ hp
  obtain ⟨h₁,h₂⟩ := mem_product.mp (hP ((cubic_pre_pair_mem hu hv).mp hp).1)
  refine mem_product.mpr ⟨?_,?_⟩
  · simpa [cubicLo] using cubic_interval hu (by decide) h₁
  simpa [cubicLo] using cubic_interval hv (by decide) h₂

theorem cubic_coeff_bound {d t s Q R : ℕ} {A I : Finset ℕ} {c : ℕ → ℕ → ℂ}
    (he : t*s = d) (ht : 0 < t) (hs : 0 < s) (hQ : 0 < Q) (hR : 0 < R)
    (hA : ∀ q ∈ A, q ≤ Q) (hI : ∀ r ∈ I, r ≤ R)
    (hc : ∀ q ∈ A, ∀ r ∈ I, ‖c q r‖ ≤ 1) :
    ∀ q ∈ cubicPre A d t, ∀ r ∈ cubicPre I d s, ‖cubicCoeff d t s Q R c q r‖ ≤ 1 := by
  intro q hq r hr
  have h₁ := ((cubic_pre_mem ht).mp hq).1
  have h₂ := ((cubic_pre_mem hs).mp hr).1
  have hu := Nat.mul_le_mul (hA _ h₁) (hI _ h₂)
  rw [mul_mul_mul_comm,he] at hu
  rw [cubicCoeff,norm_mul,norm_mul,norm_inv,Complex.norm_natCast,Complex.norm_natCast,
    ← div_eq_mul_inv]
  have hcoef : ((d*(q*r):ℕ):ℝ)/((Q*R:ℕ):ℝ) ≤ 1 :=
    (div_le_one (Nat.cast_pos.mpr (Nat.mul_pos hQ hR))).mpr (Nat.cast_le.mpr hu)
  exact (mul_le_of_le_one_left (norm_nonneg _) hcoef).trans (hc _ h₁ _ h₂)

def cubicBudget (Q₀ Q R₀ R M H₁ H₂ H : ℕ) : ℝ :=
  cubicEnvelope Q ((H₁*H₂:ℕ):ℝ) ((R*M*H:ℕ):ℝ)
    √((Q₀*R₀*R₀:ℕ):ℝ) √((Q*R*R:ℕ):ℝ)

def cubicSize (Q R M H₁ H₂ H : ℕ) := Q*R*M*(H₁*H₂)*H

theorem cubic_pay_scale {a : ℤ} {f d t s u v w Q₀ R₀ : ℕ}
    (hs : CubicSpec a f d t s u v w) (hQ : 0 < Q₀) (hR : 0 < R₀)
    (Q R M H₁ H₂ H : ℕ) :
    ((u*v*w:ℕ):ℝ)^2 *
      cubicBudget (cubicLo Q₀ t) (Q/t) (cubicLo R₀ s) (R/s) M (H₁/u) (H₂/v) (H/w) ≤
      cubicBudget Q₀ Q R₀ R M H₁ H₂ H := by
  have hd := Nat.pos_of_ne_zero hs.sq.ne_zero
  have ht := Nat.pos_of_ne_zero (left_ne_zero_of_mul (hs.conductor.trans_ne hd.ne'))
  have hs' := Nat.pos_of_ne_zero (right_ne_zero_of_mul (hs.conductor.trans_ne hd.ne'))
  have h₁ : w ≤ t*s := by rw [hs.conductor]; exact Nat.le_of_dvd hd hs.third
  have h₂ : u*v ≤ (t*s)^2 := by
    rw [hs.conductor,sq]
    exact Nat.mul_le_mul (Nat.le_of_dvd hd hs.fstDvd) (Nat.le_of_dvd hd hs.second)
  have hdiv (n a : ℕ) : a*(n/a) ≤ n := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _
  have h₄ : u*v*(H₁/u*(H₂/v)) ≤ H₁*H₂ := by
    rw [mul_mul_mul_comm]
    exact Nat.mul_le_mul (hdiv _ _) (hdiv _ _)
  have h₅ : s*(w*(R/s*M*(H/w))) ≤ R*M*H := by
    rw [show s*(w*(R/s*M*(H/w))) = s*(R/s)*M*(w*(H/w)) by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right M (hdiv _ _)) (hdiv _ _)
  unfold cubicBudget
  simp only [Nat.cast_mul]
  exact cubic_contract_axes (a:=(t:ℝ)) (b:=(s:ℝ)) (by exact_mod_cast ht)
    (by exact_mod_cast hs') (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity)
    (Nat.cast_pos.mpr (Nat.succ_pos _)) (Nat.cast_pos.mpr (Nat.succ_pos _))
    (Nat.cast_pos.mpr hQ) (Nat.cast_pos.mpr hR) (by exact_mod_cast h₁)
    (by exact_mod_cast h₂) (by exact_mod_cast hdiv Q t) (by exact_mod_cast h₄)
    (by exact_mod_cast h₅) (by exact_mod_cast cubic_lo_scale Q₀ t ht)
    (by exact_mod_cast cubic_lo_scale R₀ s hs') (by exact_mod_cast hdiv R s)

set_option maxHeartbeats 1250000 in
theorem cubic_lane_bound_of_prime (hp : cubicPrimePoint) (hB : cubicPrimeTwist)
    {e : ℝ} (he : 0 < e) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Q₀ Q R₀ R M H₁ H₂ H : ℕ},
      0 < Q₀ → Q₀ ≤ Q → 0 < R₀ → R₀ ≤ R → 0 < M →
      ∀ {a : ℤ} {f : ℕ} {A I B K : Finset ℕ} {P : Finset (ℕ × ℕ)}
        {c : ℕ → ℕ → ℂ} {α : ℕ → ℂ} {V : ℕ → ℕ × ℕ → ℂ},
        A ⊆ Icc Q₀ Q → I ⊆ Icc R₀ R → B ⊆ Icc 1 M → K ⊆ Icc 1 H →
        P ⊆ Icc 1 H₁ ×ˢ Icc 1 H₂ → (∀ q ∈ A, ∀ p ∈ P, ‖V q p‖ ≤ 1) →
        (∀ q ∈ A, ∀ r ∈ I, ‖c q r‖ ≤ 1) → (∀ b ∈ B, ‖α b‖ ≤ 1) →
        ∀ {d t s u v w : ℕ}, CubicSpec a f d t s u v w →
        (cubicLane a f d t s u v w A I B K P).Nonempty →
        ‖∑ z ∈ (cubicRawSet a f A I B K P).filter (fun x => cubicTag x = (d,t,u,v,w)),
          cubicRawValue a f Q R c α V z‖ ≤
          √(C*(cubicSize Q R M H₁ H₂ H:ℝ)^e*cubicBudget Q₀ Q R₀ R M H₁ H₂ H)/(d:ℝ)^2 := by
  obtain ⟨C,hC,h⟩ := cubic_K3_bound_of_prime hp hB he
  refine ⟨C,hC,?_⟩
  intro Q₀ Q R₀ R M H₁ H₂ H hQ hq hR hr hM a f A I B K P c α V hA hI hB' hK hP hV hc hα
    d t s u v w hs hz
  have hd := Nat.pos_of_ne_zero hs.sq.ne_zero
  have : NeZero d := ⟨hd.ne'⟩
  have ht := Nat.pos_of_ne_zero (left_ne_zero_of_mul (hs.conductor.trans_ne hd.ne'))
  have hs' := Nat.pos_of_ne_zero (right_ne_zero_of_mul (hs.conductor.trans_ne hd.ne'))
  have hu := Nat.pos_of_dvd_of_pos hs.fstDvd hd
  have hv := Nat.pos_of_dvd_of_pos hs.second hd
  have hw := Nat.pos_of_dvd_of_pos hs.third hd
  have h₁ := cubic_pre_subset d ht hQ hA
  have h₂ := cubic_pre_subset d hs' hR hI
  have h₃ : B.filter (fun b => b.Coprime d) ⊆ Icc 1 M := (filter_subset _ _).trans hB'
  have h₄ : cubicPre K d w ⊆ Icc 1 (H/w) := by
    simpa [cubicLo] using cubic_pre_subset d hw (by decide) hK
  have h₅ := cubic_pre_pair_subset d hu hv hP
  obtain ⟨⟨q,⟨r,b,k⟩,i,j⟩,hz⟩ := hz
  obtain ⟨hq',hx⟩ := mem_product.mp (mem_filter.mp hz).1
  obtain ⟨hy,hp'⟩ := mem_product.mp hx
  obtain ⟨hr',hk'⟩ := mem_product.mp hy
  have hQ' := (mem_Icc.mp (h₁ hq')).1.trans (mem_Icc.mp (h₁ hq')).2
  have hR' := (mem_Icc.mp (h₂ hr')).1.trans (mem_Icc.mp (h₂ hr')).2
  have hH' := mem_Icc.mp (h₄ (mem_product.mp hk').2)
  obtain ⟨hi,hj⟩ := mem_product.mp (h₅ hp')
  have hH₁ := mem_Icc.mp hi
  have hH₂ := mem_Icc.mp hj
  have hV' : ∀ q ∈ cubicPre A d t, ∀ p ∈ cubicPrePair P d u v,
      ‖cubicOuter t u v V q p‖ ≤ 1 := by
    rintro x hx ⟨i,j⟩ hy
    exact hV _ ((cubic_pre_mem ht).mp hx).1 _ ((cubic_pre_pair_mem hu hv).mp hy).1
  have hc' := cubic_coeff_bound hs.conductor ht hs' (hQ.trans_le hq) (hR.trans_le hr)
    (fun _ hx => (mem_Icc.mp (hA hx)).2) (fun _ hx => (mem_Icc.mp (hI hx)).2) hc
  have hz' := h (a:=a*((u*v*w:ℕ):ℤ)) (f:=f*d^3) (α:=α)
    (Q₀:=cubicLo Q₀ t) (R₀:=cubicLo R₀ s)
    (Nat.succ_pos _) hQ' (Nat.succ_pos _) hR' hM (hH₁.1.trans hH₁.2)
    (hH₂.1.trans hH₂.2) (hH'.1.trans hH'.2) h₁ h₂ h₃ h₄ h₅ hV' hc'
    (fun _ h₀ => hα _ (mem_filter.mp h₀).1)
  have hscl := cubic_pay_scale hs hQ hR Q R M H₁ H₂ H
  rw [Nat.cast_mul,Nat.cast_mul] at hscl
  have hsize : cubicSize (Q/t) (R/s) M (H₁/u) (H₂/v) (H/w) ≤
      cubicSize Q R M H₁ H₂ H := by
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right M (Nat.mul_le_mul
      (Nat.div_le_self _ _) (Nat.div_le_self _ _))) (Nat.mul_le_mul (Nat.div_le_self _ _)
        (Nat.div_le_self _ _))) (Nat.div_le_self _ _)
  rw [cubic_lane_sum hs]
  apply cubic_bad_payment (Nat.cast_pos.mpr hd)
    (by positivity : 0 ≤ C*(cubicSize Q R M H₁ H₂ H:ℝ)^e)
    (cubic_bad_bound hs.sq hs.fstDvd hs.second hs.third hs.cover) _ hscl
  apply hz'.trans
  have hn : 0 ≤ cubicBudget (cubicLo Q₀ t) (Q/t) (cubicLo R₀ s) (R/s) M
      (H₁/u) (H₂/v) (H/w) := by unfold cubicBudget cubicEnvelope; positivity
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) (Nat.cast_le.mpr hsize)
      he.le) hC.le) hn)
  exact le_of_eq (by unfold cubicSize cubicBudget cubicEnvelope; ring)

def cubicTagSet (T : Finset CubicRow) (d : ℕ) :=
  (T.filter (fun z => (cubicTag z).1 = d)).image fun z => (cubicTag z).2

theorem cubic_tag_sum (T : Finset CubicRow) (F : CubicRow → ℂ) :
    (∑ z ∈ T, F z) = ∑ d ∈ T.image (fun z => (cubicTag z).1),
      ∑ x ∈ cubicTagSet T d, ∑ z ∈ T.filter (fun z => cubicTag z = (d,x)), F z := by
  rw [← sum_fiberwise_of_maps_to (s:=T) (g:=fun z => (cubicTag z).1)
    (t:=T.image (fun z => (cubicTag z).1)) (fun _ => mem_image_of_mem _)]
  refine sum_congr rfl fun d _ => ?_
  rw [← sum_fiberwise_of_maps_to (s:=T.filter (fun z => (cubicTag z).1 = d))
    (g:=fun z => (cubicTag z).2) (t:=cubicTagSet T d) (fun _ => mem_image_of_mem _)]
  refine sum_congr rfl fun x _ => sum_congr ?_ fun _ _ => rfl
  ext z
  simp only [mem_filter,Prod.ext_iff, and_assoc]

theorem cubic_tag_data {a : ℤ} {f d t u v w : ℕ} {A I B K : Finset ℕ} {P : Finset (ℕ × ℕ)}
    (h : (t,u,v,w) ∈ cubicTagSet (cubicRawSet a f A I B K P) d) :
    (t,u,v,w) ∈ cubicKeys d ∧ CubicSpec a f d t (d/t) u v w ∧
      (cubicLane a f d t (d/t) u v w A I B K P).Nonempty := by
  obtain ⟨z,hz,hx⟩ := mem_image.mp h
  obtain ⟨hr,hd⟩ := mem_filter.mp hz
  have he : cubicTag z = (d,t,u,v,w) := Prod.ext hd hx
  obtain ⟨q,⟨r,b,k⟩,i,j⟩ := z
  obtain ⟨h₁,h₂⟩ := (mem_filter.mp hr).2
  have hs := cubic_tag_spec (a:=a) (f:=f) (q:=q) (r:=r) (b:=b) (i:=i) (j:=j) (k:=k)
    h₁ h₂
  have he' := he
  simp only [cubicTag,Prod.mk.injEq] at he'
  obtain ⟨hd',ht,hu,hv,hw⟩ := he'
  dsimp only at hs
  rw [hd'] at ht hs
  rw [ht,hu,hv,hw] at hs
  have hn := hs.sq.ne_zero
  have hp := Nat.pos_of_ne_zero (left_ne_zero_of_mul (hs.conductor.trans_ne hn))
  have heq : d/t = r.gcd d := by
    have e := congrArg (fun n => n/t) hs.conductor
    exact e.symm.trans (Nat.mul_div_cancel_left _ hp)
  have hs' : CubicSpec a f d t (d/t) u v w := by rw [heq]; exact hs
  refine ⟨?_,hs',?_⟩
  · simp only [cubicKeys,mem_product,Nat.mem_divisors]
    exact ⟨⟨⟨r.gcd d,hs.conductor.symm⟩,hn⟩,⟨hs.fstDvd,hn⟩,⟨hs.second,hn⟩,hs.third,hn⟩
  have hy : ((cubicLane a f d t (d/t) u v w A I B K P).image
      (cubicLift t (d/t) u v w)).Nonempty := by
    rw [cubic_lane_image hs']
    exact ⟨_,mem_filter.mpr ⟨hr,he⟩⟩
  exact image_nonempty.mp hy

def cubicRawForm (a : ℤ) (f Q R : ℕ) (A I B K : Finset ℕ) (P : Finset (ℕ × ℕ))
    (c : ℕ → ℕ → ℂ) (α : ℕ → ℂ) (V : ℕ → ℕ × ℕ → ℂ) : ℂ :=
  ∑ z ∈ cubicRawSet a f A I B K P, cubicRawValue a f Q R c α V z

set_option maxHeartbeats 850000 in
theorem cubic_raw_bound_of_prime (hp : cubicPrimePoint) (hB : cubicPrimeTwist)
    {e : ℝ} (he : 0 < e) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Q₀ Q R₀ R M H₁ H₂ H : ℕ},
      0 < Q₀ → Q₀ ≤ Q → 0 < R₀ → R₀ ≤ R → 0 < M →
      ∀ {a : ℤ} {f : ℕ} {A I B K : Finset ℕ} {P : Finset (ℕ × ℕ)}
        {c : ℕ → ℕ → ℂ} {α : ℕ → ℂ} {V : ℕ → ℕ × ℕ → ℂ},
        A ⊆ Icc Q₀ Q → I ⊆ Icc R₀ R → B ⊆ Icc 1 M → K ⊆ Icc 1 H →
        P ⊆ Icc 1 H₁ ×ˢ Icc 1 H₂ → (∀ q ∈ A, ∀ p ∈ P, ‖V q p‖ ≤ 1) →
        (∀ q ∈ A, ∀ r ∈ I, ‖c q r‖ ≤ 1) → (∀ b ∈ B, ‖α b‖ ≤ 1) →
        ‖cubicRawForm a f Q R A I B K P c α V‖^2 ≤
          C*(cubicSize Q R M H₁ H₂ H:ℝ)^e*cubicBudget Q₀ Q R₀ R M H₁ H₂ H := by
  obtain ⟨D,hD,h⟩ := cubic_lane_bound_of_prime hp hB he
  obtain ⟨E,hE,hw⟩ := cubic_key_budget
  refine ⟨E^2*D,by positivity,?_⟩
  intro Q₀ Q R₀ R M H₁ H₂ H hQ hq hR hr hM a f A I B K P c α V hA hI hB' hK hP hV hc hα
  let T := cubicRawSet a f A I B K P
  let Y := D*(cubicSize Q R M H₁ H₂ H:ℝ)^e*cubicBudget Q₀ Q R₀ R M H₁ H₂ H
  have hy : 0 ≤ Y := by unfold Y cubicBudget cubicEnvelope; positivity
  have hd : ∀ d ∈ T.image (fun z => (cubicTag z).1), 0 < d := by
    intro d ht
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
    have hs := (mem_filter.mp hz).2.1
    exact Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hs.ne_zero)
  have hs : ∀ d ∈ T.image (fun z => (cubicTag z).1), cubicTagSet T d ⊆ cubicKeys d := by
    rintro d _ ⟨t,u,v,w⟩ hx
    exact (cubic_tag_data hx).1
  let F := cubicRawValue a f Q R c α V
  let W := fun d x => ∑ z ∈ T.filter (fun z => cubicTag z = (d,x)), F z
  have hb : ∀ d ∈ T.image (fun z => (cubicTag z).1), ∀ x ∈ cubicTagSet T d,
      ‖W d x‖ ≤ √Y/(d:ℝ)^2 := by
    rintro d _ ⟨t,u,v,w⟩ hx
    obtain ⟨_,hspec,hn⟩ := cubic_tag_data hx
    exact h hQ hq hR hr hM hA hI hB' hK hP hV hc hα hspec hn
  rw [cubicRawForm,cubic_tag_sum]
  apply (pow_le_pow_left₀ (norm_nonneg _) (hw (sqrt_nonneg _) hd hs hb) 2).trans_eq
  rw [mul_pow,Real.sq_sqrt hy]
  unfold Y
  ring

end
end MaynardReduction.FactorRow


/- Sections 19 and 20. Subtract the average before doing any truncation.
A vanishing frequency contributes exactly zero for every modulus.
At a squarefree modulus the same holds when the product vanishes. -/
namespace MaynardReduction.FactorRow
open Finset Dwork.Tau Dwork.Tau.ZeroFreq
open scoped Classical
noncomputable section

variable {n : ℕ} [NeZero n]

def cubicTrace (a : ZMod n) (F G H : ZMod n → ℂ) : ℂ :=
  ∑ p : (ZMod n)ˣ × (ZMod n)ˣ,
    F p.1.val*G p.2.val*H (a*((p.1*p.2)⁻¹).val)

def cubicMass (F : ZMod n → ℂ) := ∑ x : (ZMod n)ˣ, F x.val

def cubicDefect (a : ZMod n) (F G H : ZMod n → ℂ) :=
  cubicTrace a F G H - (n.totient:ℂ)⁻¹*(cubicMass F*cubicMass G*cubicMass H)

def cubicWave (F : ZMod n → ℂ) (x : ZMod n) :=
  ∑ i : ZMod n, F i * Dwork.Tau.phase (i*x)

def cubicHat (F : ZMod n → ℂ) (i : ZMod n) :=
  (n:ℂ)⁻¹ * ZMod.dft F i

def cubicCentered (a i j k : ZMod n) :=
  K i j (k*a) - (n.totient:ℂ)⁻¹*(ram i*ram j*ram k)

def cubicDual (a : ZMod n) (F G H : ZMod n → ℂ) (p : ZMod n × ZMod n × ZMod n) :=
  cubicHat F p.1*cubicHat G p.2.1*cubicHat H p.2.2*cubicCentered a p.1 p.2.1 p.2.2

theorem cubic_wave_inverse (F : ZMod n → ℂ) : cubicWave (cubicHat F) = F := by
  funext x
  have hi := ZMod.invDFT_apply (ZMod.dft F) x
  simp only [LinearEquiv.symm_apply_apply,smul_eq_mul] at hi
  rw [cubicWave,hi,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [cubicHat,Dwork.Tau.phase]
  ring

theorem cubic_sum_three {ι κ ν S : Type*} [Semiring S]
    (I : Finset ι) (J : Finset κ) (L : Finset ν) (F : ι → S) (G : κ → S) (H : ν → S) :
    (∑ i ∈ I, F i)*(∑ j ∈ J, G j)*(∑ k ∈ L, H k) =
    ∑ i ∈ I, ∑ j ∈ J, ∑ k ∈ L, F i*G j*H k := by
  rw [sum_mul_sum I J F G,sum_mul]
  exact sum_congr rfl fun i _ => sum_mul_sum _ _ _ _

theorem cubic_wave_product (F G H : ZMod n → ℂ) (x y z : ZMod n) :
    cubicWave F x*cubicWave G y*cubicWave H z =
      ∑ p : ZMod n × ZMod n × ZMod n, F p.1*G p.2.1*H p.2.2 *
        Dwork.Tau.phase (p.1*x+p.2.1*y+p.2.2*z) := by
  simp only [cubicWave,Fintype.sum_prod_type]
  rw [cubic_sum_three]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  rw [phase_add,phase_add]
  ring

theorem cubic_trace_wave (a : ZMod n) (F G H : ZMod n → ℂ) :
    cubicTrace a (cubicWave F) (cubicWave G) (cubicWave H) =
      ∑ p : ZMod n × ZMod n × ZMod n, F p.1*G p.2.1*H p.2.2 * K p.1 p.2.1 (p.2.2*a) := by
  simp only [cubicTrace,cubic_wave_product]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [K,Fintype.sum_prod_type]
  simp only [mul_sum,mul_assoc]

theorem cubic_mass_wave (F : ZMod n → ℂ) :
    cubicMass (cubicWave F) = ∑ i : ZMod n, F i*ram i := by
  unfold cubicMass cubicWave ram
  rw [sum_comm]
  simp only [mul_sum]

theorem cubic_mean_wave (F G H : ZMod n → ℂ) :
    (n.totient:ℂ)⁻¹*(
      cubicMass (cubicWave F)*cubicMass (cubicWave G)*cubicMass (cubicWave H)) =
      ∑ p : ZMod n × ZMod n × ZMod n, F p.1*G p.2.1*H p.2.2 *
        ((n.totient:ℂ)⁻¹*(ram p.1*ram p.2.1*ram p.2.2)) := by
  simp only [cubic_mass_wave,Fintype.sum_prod_type]
  rw [cubic_sum_three]
  simp only [mul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

theorem cubic_defect_fourier (a : ZMod n) (F G H : ZMod n → ℂ) :
    cubicDefect a F G H = ∑ p, cubicDual a F G H p := by
  conv_lhs =>
    rw [← cubic_wave_inverse F,← cubic_wave_inverse G,← cubic_wave_inverse H]
  rw [cubicDefect,cubic_trace_wave,cubic_mean_wave,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => (mul_sub _ _ _).symm

theorem cubic_centered_zero {a : ZMod n} (ha : IsUnit a) (i j k : ZMod n)
    (h : i = 0 ∨ j = 0 ∨ k = 0) : cubicCentered a i j k = 0 := by
  have hz (x y : ZMod n) : K x y 0 = ram x*ram y := K_zero_last x y
  have he : (n.totient:ℂ)*K i j k = ram i*ram j*ram k := by
    rcases h with rfl | rfl | rfl
    · rw [K_swap,K_swap_last j 0,hz,ram_zero]
      ring
    · rw [K_swap_last,hz,ram_zero]
      ring
    rw [hz,ram_zero]
    ring
  have hp : (n.totient:ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos _)).ne'
  rw [cubicCentered,mul_comm k a,K_zero_diff i j k h ha isUnit_one,one_mul,
    ← he,inv_mul_cancel_left₀ hp,sub_self]

theorem cubic_centered_zero_product {a : ZMod n} (ha : IsUnit a) (hs : Squarefree n)
    {i j k : ZMod n} (h : i*j*k = 0) : cubicCentered a i j k = 0 := by
  have ht : i*j*(k*a) = 0 := by rw [← mul_assoc,h,zero_mul]
  have he := (cubic_degenerate n hs _ _ _ ht).1
  rw [show ram (k*a) = ram k from ram_mul k ha.unit] at he
  have hp : (n.totient:ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos _)).ne'
  rw [cubicCentered,← he,inv_mul_cancel_left₀ hp,sub_self]

theorem cubic_defect_nonzero {a : ZMod n} (ha : IsUnit a) (F G H : ZMod n → ℂ) :
    cubicDefect a F G H =
      ∑ p ∈ univ.filter (fun p : ZMod n × ZMod n × ZMod n =>
        p.1 ≠ 0 ∧ p.2.1 ≠ 0 ∧ p.2.2 ≠ 0), cubicDual a F G H p := by
  rw [cubic_defect_fourier,sum_filter]
  refine sum_congr rfl fun p _ => ?_
  split
  · rfl
  next h =>
    have hz : p.1 = 0 ∨ p.2.1 = 0 ∨ p.2.2 = 0 := by tauto
    rw [cubicDual,cubic_centered_zero ha _ _ _ hz,mul_zero]

theorem cubic_defect_strict {a : ZMod n} (ha : IsUnit a) (hs : Squarefree n)
    (F G H : ZMod n → ℂ) :
    cubicDefect a F G H =
      ∑ p ∈ univ.filter (fun p : ZMod n × ZMod n × ZMod n =>
        p.1*p.2.1*p.2.2 ≠ 0), cubicDual a F G H p := by
  rw [cubic_defect_fourier,sum_filter]
  refine sum_congr rfl fun p _ => ?_
  split
  · rfl
  next h =>
    rw [cubicDual,cubic_centered_zero_product ha hs (not_ne_iff.mp h),mul_zero]

def cubicResidue (A : Finset ℕ) (F : ℕ → ℂ) (x : ZMod n) :=
  ∑ i ∈ A, if (i:ZMod n) = x then F i else 0

theorem cubic_residue_hat (A : Finset ℕ) (F : ℕ → ℂ) (i : ZMod n) :
    cubicHat (cubicResidue A F) i =
      (n:ℂ)⁻¹ * ∑ t ∈ A, F t * Dwork.Tau.phase (-(i*(t:ZMod n))) := by
  rw [cubicHat,ZMod.dft_apply]
  apply congrArg ((n:ℂ)⁻¹ * ·)
  simp only [cubicResidue,smul_eq_mul,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_ite_eq (univ : Finset (ZMod n)),ite_eq_left (mem_univ _),
    mul_comm (t:ZMod n) i,mul_comm,Dwork.Tau.phase]

theorem cubic_mass_residue (A : Finset ℕ) (F : ℕ → ℂ) :
    cubicMass (n:=n) (cubicResidue A F) =
      ∑ i ∈ A.filter (fun i => i.Coprime n), F i := by
  rw [cubicMass,sum_filter]
  simp only [cubicResidue]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [← ZMod.isUnit_iff_coprime]
  by_cases hi : IsUnit (i:ZMod n)
  · rw [ite_eq_left hi,sum_eq_single hi.unit]
    · exact ite_eq_left rfl
    · exact fun x _ hx => ite_eq_right fun h => hx (Units.ext h.symm)
    exact fun h => (h (mem_univ _)).elim
  rw [ite_eq_right hi]
  refine sum_eq_zero fun x _ => ?_
  apply ite_eq_right
  intro h
  exact hi (h.symm ▸ x.isUnit)

theorem cubic_trace_indicator {a : ZMod n} (ha : IsUnit a)
    (x y z : ZMod n) (w : ℂ) :
    (∑ p : (ZMod n)ˣ × (ZMod n)ˣ, if x = p.1.val ∧ y = p.2.val ∧
      z = a*((p.1*p.2)⁻¹).val then w else 0) =
      if x*y*z = a then w else 0 := by
  have hv (p : (ZMod n)ˣ × (ZMod n)ˣ) :
      z = a*((p.1*p.2)⁻¹).val ↔ p.1.val*p.2.val*z = a := by
    rw [← Units.val_mul]
    constructor
    · intro h
      rw [h,mul_left_comm,← Units.val_mul,mul_inv_cancel,Units.val_one,mul_one]
    intro h
    rw [← h,mul_right_comm,← Units.val_mul,mul_inv_cancel,Units.val_one,one_mul]
  by_cases he : x*y*z = a
  · have hu : IsUnit (x*y) := isUnit_of_mul_isUnit_left (he.symm ▸ ha : IsUnit (x*y*z))
    let p := ((isUnit_of_mul_isUnit_left hu).unit,(isUnit_of_mul_isUnit_right hu).unit)
    rw [ite_eq_left he,sum_eq_single p]
    · exact ite_eq_left ⟨rfl,rfl,(hv p).mpr he⟩
    · exact fun q _ hq => ite_eq_right fun h =>
        hq (Prod.ext (Units.ext h.1.symm) (Units.ext h.2.1.symm))
    exact fun h => (h (mem_univ _)).elim
  rw [ite_eq_right he]
  refine sum_eq_zero fun p _ => ite_eq_right fun h => he ?_
  rw [h.1,h.2.1]
  exact (hv p).mp h.2.2

omit [NeZero n] in
theorem cubic_residue_product (A B C : Finset ℕ) (F G H : ℕ → ℂ) (x y z : ZMod n) :
    cubicResidue A F x*cubicResidue B G y*cubicResidue C H z =
      ∑ p ∈ A ×ˢ (B ×ˢ C), if (p.1:ZMod n) = x ∧ (p.2.1:ZMod n) = y ∧
        (p.2.2:ZMod n) = z then F p.1*G p.2.1*H p.2.2 else 0 := by
  simp only [cubicResidue,sum_product]
  rw [cubic_sum_three]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  by_cases hi : (i:ZMod n) = x
  · by_cases hj : (j:ZMod n) = y
    · by_cases hk : (k:ZMod n) = z <;> simp [hi,hj,hk]
    simp [hj]
  simp [hi]

theorem cubic_trace_residue {a : ZMod n} (ha : IsUnit a)
    (A B C : Finset ℕ) (F G H : ℕ → ℂ) :
    cubicTrace a (cubicResidue A F) (cubicResidue B G) (cubicResidue C H) =
      ∑ p ∈ A ×ˢ (B ×ˢ C), if ((p.1*p.2.1*p.2.2:ℕ):ZMod n) = a then
        F p.1*G p.2.1*H p.2.2 else 0 := by
  simp only [cubicTrace,cubic_residue_product]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [cubic_trace_indicator ha,Nat.cast_mul,Nat.cast_mul]

theorem cubic_ap_dual {a : ZMod n} (ha : IsUnit a)
    (A B C : Finset ℕ) (F G H : ℕ → ℂ) :
    (∑ p ∈ A ×ˢ (B ×ˢ C), if ((p.1*p.2.1*p.2.2:ℕ):ZMod n) = a then
      F p.1*G p.2.1*H p.2.2 else 0) -
      (n.totient:ℂ)⁻¹*((∑ i ∈ A.filter (fun i => i.Coprime n), F i)*
      (∑ j ∈ B.filter (fun j => j.Coprime n), G j)*
      (∑ k ∈ C.filter (fun k => k.Coprime n), H k)) =
      ∑ p ∈ univ.filter (fun p : ZMod n × ZMod n × ZMod n =>
        p.1 ≠ 0 ∧ p.2.1 ≠ 0 ∧ p.2.2 ≠ 0),
        cubicDual a (cubicResidue A F) (cubicResidue B G) (cubicResidue C H) p := by
  rw [← cubic_defect_nonzero ha,cubicDefect,cubic_trace_residue ha,
    cubic_mass_residue,cubic_mass_residue,cubic_mass_residue]

theorem cubic_ram_general : ∀ (n : ℕ) [NeZero n], ∀ x : ZMod n,
    ‖ram x‖ ≤ (x.val.gcd n:ℝ) := by
  intro n
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero =>
    intro hn
    exact (hn.out rfl).elim
  | one =>
    intro _ x
    rw [Subsingleton.elim x 0,ZMod.val_zero,Nat.gcd_zero_left]
    exact ram_trivial _
  | prime_pow p f hp hf =>
    intro _ x
    have : Fact p.Prime := ⟨hp⟩
    exact Dwork.Tau.ZeroFreq.ram_bound hf x
  | coprime m n hm hn h ih jh =>
    intro _ x
    have : NeZero m := ⟨by omega⟩
    have : NeZero n := ⟨by omega⟩
    obtain ⟨a,b,ha,hb,hr⟩ := Dwork.Tau.CRT.rotation h
    rw [cubic_ram_crt hr,norm_mul]
    apply (mul_le_mul (ih _) (jh _) (norm_nonneg _) (Nat.cast_nonneg _)).trans_eq
    rw [Dwork.Tau.CRT.gcd_unit ha,Dwork.Tau.CRT.gcd_unit hb,Dwork.Tau.CRT.gcd_split h,
      Nat.cast_mul]

theorem cubic_ram_box {u : ZMod n} (hu : IsUnit u)
    {A : Finset ℕ} {H : ℕ} (hA : A ⊆ Icc 1 H) {F : ℕ → ℂ} {B : ℝ}
    (hB : 0 ≤ B) (hF : ∀ i ∈ A, ‖F i‖ ≤ B) :
    ‖∑ i ∈ A, F i*ram (u*(i:ZMod n))‖ ≤ B*((n.divisors.card:ℝ)*H) := by
  have hc := cubic_qcharge (D:=(n:ℤ)) (by exact_mod_cast NeZero.ne n) (by decide) hA
  rw [Int.natAbs_natCast] at hc
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hc hB)
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hr := cubic_ram_general n (u*(i:ZMod n))
  rw [Dwork.Tau.CRT.gcd_unit hu,ZMod.val_natCast,← Nat.gcd_rec] at hr
  rw [norm_mul]
  exact mul_le_mul (hF _ hi) hr (norm_nonneg _) hB

theorem cubic_principal_box {u v w : ZMod n}
    (hu : IsUnit u) (hv : IsUnit v) (hw : IsUnit w)
    {A B C : Finset ℕ} {I J K : ℕ} (hA : A ⊆ Icc 1 I) (hB : B ⊆ Icc 1 J)
    (hC : C ⊆ Icc 1 K) {F G H : ℕ → ℂ} {X Y Z : ℝ}
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z)
    (hF : ∀ i ∈ A, ‖F i‖ ≤ X) (hG : ∀ j ∈ B, ‖G j‖ ≤ Y) (hH : ∀ k ∈ C, ‖H k‖ ≤ Z) :
    ‖∑ i ∈ A, ∑ j ∈ B, ∑ k ∈ C, F i*G j*H k*((n.totient:ℂ)⁻¹*
      (ram (u*(i:ZMod n))*ram (v*(j:ZMod n))*ram (w*(k:ZMod n))))‖ ≤
      X*Y*Z*I*J*K*(n.divisors.card:ℝ)^3/(n.totient:ℝ) := by
  let s := ∑ i ∈ A, F i*ram (u*(i:ZMod n))
  let t := ∑ j ∈ B, G j*ram (v*(j:ZMod n))
  let z := ∑ k ∈ C, H k*ram (w*(k:ZMod n))
  apply le_trans (b:=‖(n.totient:ℂ)⁻¹*(s*t*z)‖)
  · apply le_of_eq
    apply congrArg norm
    simp only [s,t,z]
    rw [cubic_sum_three]
    simp only [mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    ring
  rw [norm_mul,norm_inv,Complex.norm_natCast,norm_mul,norm_mul]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul
    (mul_le_mul (cubic_ram_box hu hA hx hF) (cubic_ram_box hv hB hy hG)
      (norm_nonneg _) (by positivity)) (cubic_ram_box hw hC hz hH)
      (norm_nonneg _) (by positivity)) (by positivity)).trans_eq
  ring

end
end MaynardReduction.FactorRow


/- Section 20. Keep the full dependence of each transform on the
product modulus. Uniform bounds for the jumps let all three initial segment
operations act on the coefficient common to a pair of moduli. -/
namespace MaynardReduction.FactorRow
open Finset Real Dwork.Tau
open scoped Classical
noncomputable section

abbrev CubicWeight := ℕ → ℕ → ℕ → ℂ

def cubicJump (F : ℕ → ℂ) (H j : ℕ) := if j < H then F j-F (j+1) else F j

theorem cubic_abel_one (F : ℕ → ℂ) {i H : ℕ} (hi : i ∈ Icc 1 H) :
    F i = ∑ j ∈ Icc 1 H, if i ≤ j then cubicJump F H j else 0 := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hi
  have he : (Icc 1 H).filter (fun j => i ≤ j) = insert H (Ico i H) := by
    ext j
    simp only [mem_filter,mem_Icc,mem_insert,mem_Ico]
    omega
  have ht : ∑ j ∈ Ico i H, cubicJump F H j = F i-F H := by
    rw [← neg_sub (F H) (F i),← sum_Ico_sub F hu,← sum_neg_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [cubicJump,ite_eq_left (mem_Ico.mp hj).2,neg_sub]
  rw [← sum_filter,he,sum_insert (by simp),ht,cubicJump,ite_eq_right (lt_irrefl H)]
  ring

def cubicCuts (H₁ H₂ H : ℕ) := Icc 1 H₁ ×ˢ (Icc 1 H₂ ×ˢ Icc 1 H)

def cubicFits (i j k : ℕ) (p : CubicIndex) := i ≤ p.1 ∧ j ≤ p.2.1 ∧ k ≤ p.2.2

def cubicStep (F G W : ℕ → ℂ) (H₁ H₂ H : ℕ) (p : CubicIndex) :=
  cubicJump F H₁ p.1 * cubicJump G H₂ p.2.1 * cubicJump W H p.2.2

theorem cubic_abel_three (F G W : ℕ → ℂ) {i j k H₁ H₂ H : ℕ}
    (hi : i ∈ Icc 1 H₁) (hj : j ∈ Icc 1 H₂) (hk : k ∈ Icc 1 H) :
    F i*G j*W k = ∑ p ∈ cubicCuts H₁ H₂ H,
      if cubicFits i j k p then cubicStep F G W H₁ H₂ H p else 0 := by
  rw [cubic_abel_one F hi,cubic_abel_one G hj,cubic_abel_one W hk]
  simp only [cubicCuts,sum_product]
  rw [cubic_sum_three]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  by_cases hx : i ≤ x
  · by_cases hy : j ≤ y
    · by_cases hz : k ≤ z <;> simp [cubicStep,cubicFits,hx,hy,hz]
    simp [cubicFits,hy]
  simp [cubicFits,hx]

def cubicCutK (K : Finset ℕ) (p : CubicIndex) := K.filter (fun k => k ≤ p.2.2)

def cubicCutP (P : Finset (ℕ × ℕ)) (p : CubicIndex) :=
  P.filter (fun x => x.1 ≤ p.1 ∧ x.2 ≤ p.2.1)

def cubicCutCoeff (F G W : CubicWeight) (H₁ H₂ H : ℕ)
    (c : ℕ → ℕ → ℂ) (p : CubicIndex) (q r : ℕ) :=
  c q r * cubicStep (F q r) (G q r) (W q r) H₁ H₂ H p

def cubicWeighted (a : ℤ) (f Q R : ℕ) (A I B K : Finset ℕ) (P : Finset (ℕ × ℕ))
    (c : ℕ → ℕ → ℂ) (α : ℕ → ℂ) (V : ℕ → ℕ × ℕ → ℂ) (F G W : CubicWeight) :=
  ∑ z ∈ cubicRawSet a f A I B K P, cubicRawValue a f Q R c α V z *
    (F z.1 z.2.1.1 z.2.2.1 * G z.1 z.2.1.1 z.2.2.2 * W z.1 z.2.1.1 z.2.1.2.2)

set_option maxHeartbeats 650000 in
theorem cubic_abel_eq (a : ℤ) (f Q R : ℕ) (A I B K : Finset ℕ) (P : Finset (ℕ × ℕ))
    (c : ℕ → ℕ → ℂ) (α : ℕ → ℂ) (V : ℕ → ℕ × ℕ → ℂ) (F G W : CubicWeight)
    {H₁ H₂ H : ℕ} (hK : K ⊆ Icc 1 H) (hP : P ⊆ Icc 1 H₁ ×ˢ Icc 1 H₂) :
    cubicWeighted a f Q R A I B K P c α V F G W =
      ∑ p ∈ cubicCuts H₁ H₂ H,
        cubicRawForm a f Q R A I B (cubicCutK K p) (cubicCutP P p)
          (cubicCutCoeff F G W H₁ H₂ H c p) α V := by
  have hs (p : CubicIndex) :
      cubicRawSet a f A I B (cubicCutK K p) (cubicCutP P p) =
        (cubicRawSet a f A I B K P).filter
          (fun z => cubicFits z.2.2.1 z.2.2.2 z.2.1.2.2 p) := by
    ext z
    refine Iff.trans ?_ (Finset.mem_filter).symm
    simp only [cubicRawSet,cubicCutK,cubicCutP,mem_filter,mem_product,cubicFits]
    tauto
  unfold cubicRawForm cubicWeighted
  simp_rw [hs,sum_filter (s:=cubicRawSet a f A I B K P)]
  rw [sum_comm (s:=cubicCuts H₁ H₂ H)]
  refine sum_congr rfl fun z hz => ?_
  obtain ⟨_,hx⟩ := mem_product.mp (mem_filter.mp hz).1
  obtain ⟨hy,hp⟩ := mem_product.mp hx
  have hk := (mem_product.mp (mem_product.mp hy).2).2
  obtain ⟨hi,hj⟩ := mem_product.mp (hP hp)
  rw [cubic_abel_three _ _ _ hi hj (hK hk),mul_sum]
  refine sum_congr rfl fun p _ => ?_
  split
  · unfold cubicRawValue cubicCutCoeff
    ring
  simp

def CubicVariation (A I : Finset ℕ) (H : ℕ) (F : CubicWeight) (D : ℕ → ℝ) : Prop :=
  ∀ i ∈ Icc 1 H, 0 < D i ∧
    ∀ q ∈ A, ∀ r ∈ I, ‖cubicJump (F q r) H i‖ ≤ D i

theorem cubic_raw_scale (a : ℤ) (f Q R : ℕ) (A I B K : Finset ℕ) (P : Finset (ℕ × ℕ))
    (c : ℕ → ℕ → ℂ) (α : ℕ → ℂ) (V : ℕ → ℕ × ℕ → ℂ) {D X : ℝ} (hd : 0 < D)
    (hc : ∀ q ∈ A, ∀ r ∈ I, ‖c q r‖ ≤ D)
    (hb : ∀ b : ℕ → ℕ → ℂ, (∀ q ∈ A, ∀ r ∈ I, ‖b q r‖ ≤ 1) →
      ‖cubicRawForm a f Q R A I B K P b α V‖^2 ≤ X) :
    ‖cubicRawForm a f Q R A I B K P c α V‖ ≤ D*√X := by
  let b := fun q r => (D:ℂ)⁻¹*c q r
  have h₁ : ∀ q ∈ A, ∀ r ∈ I, ‖b q r‖ ≤ 1 := by
    intro q hq r hr
    unfold b
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hd,inv_mul_le_iff₀ hd,mul_one]
    exact hc _ hq _ hr
  have he : cubicRawForm a f Q R A I B K P c α V =
      (D:ℂ)*cubicRawForm a f Q R A I B K P b α V := by
    rw [cubicRawForm,cubicRawForm,mul_sum]
    refine sum_congr rfl fun z _ => ?_
    unfold cubicRawValue b
    have hD : (D:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
    calc
      _ = (1:ℂ)*_ := (one_mul _).symm
      _ = _ := by rw [← mul_inv_cancel₀ hD]; ring
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
  exact mul_le_mul_of_nonneg_left (le_sqrt_of_sq_le (hb b h₁)) hd.le

set_option maxHeartbeats 900000 in
theorem cubic_weighted_bound_of_prime (hp : cubicPrimePoint) (hB : cubicPrimeTwist)
    {e : ℝ} (he : 0 < e) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Q₀ Q R₀ R M H₁ H₂ H : ℕ},
      0 < Q₀ → Q₀ ≤ Q → 0 < R₀ → R₀ ≤ R → 0 < M →
      ∀ {a : ℤ} {f : ℕ} {A I B K : Finset ℕ} {P : Finset (ℕ × ℕ)}
        {c : ℕ → ℕ → ℂ} {α : ℕ → ℂ} {V : ℕ → ℕ × ℕ → ℂ},
        A ⊆ Icc Q₀ Q → I ⊆ Icc R₀ R → B ⊆ Icc 1 M → K ⊆ Icc 1 H →
        P ⊆ Icc 1 H₁ ×ˢ Icc 1 H₂ → (∀ q ∈ A, ∀ p ∈ P, ‖V q p‖ ≤ 1) →
        (∀ q ∈ A, ∀ r ∈ I, ‖c q r‖ ≤ 1) → (∀ b ∈ B, ‖α b‖ ≤ 1) →
        ∀ {F G W : CubicWeight} {D E L : ℕ → ℝ},
        CubicVariation A I H₁ F D → CubicVariation A I H₂ G E →
        CubicVariation A I H W L →
        ‖cubicWeighted a f Q R A I B K P c α V F G W‖ ≤
          (∑ i ∈ Icc 1 H₁, D i)*(∑ j ∈ Icc 1 H₂, E j)*(∑ k ∈ Icc 1 H, L k) *
            √(C*(cubicSize Q R M H₁ H₂ H:ℝ)^e*cubicBudget Q₀ Q R₀ R M H₁ H₂ H) := by
  obtain ⟨C,hC,h⟩ := cubic_raw_bound_of_prime hp hB he
  refine ⟨C,hC,?_⟩
  intro Q₀ Q R₀ R M H₁ H₂ H hQ hq hR hr hM a f A I B K P c α V hA hI hB' hK hP hV hc hα
    F G W D E L hF hG hW
  have hsum : ∑ p ∈ cubicCuts H₁ H₂ H, D p.1*E p.2.1*L p.2.2 =
      (∑ i ∈ Icc 1 H₁, D i)*(∑ j ∈ Icc 1 H₂, E j)*(∑ k ∈ Icc 1 H, L k) := by
    simp only [cubicCuts,sum_product]
    rw [cubic_sum_three]
  rw [cubic_abel_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hK hP,← hsum,sum_mul]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun p h₀ => ?_
  obtain ⟨hi,hjk⟩ := mem_product.mp h₀
  obtain ⟨hj,hk⟩ := mem_product.mp hjk
  obtain ⟨hD,h₁⟩ := hF _ hi
  obtain ⟨hE,h₂⟩ := hG _ hj
  obtain ⟨hL,h₃⟩ := hW _ hk
  apply cubic_raw_scale _ _ _ _ _ _ _ _ _ _ _ _ (by positivity)
  · intro q uq r ur
    rw [cubicCutCoeff,cubicStep,norm_mul,norm_mul,norm_mul]
    exact (mul_le_of_le_one_left (by positivity) (hc q uq r ur)).trans
      (mul_le_mul (mul_le_mul (h₁ q uq r ur) (h₂ q uq r ur) (norm_nonneg _) hD.le)
        (h₃ q uq r ur) (norm_nonneg _) (by positivity))
  intro b hb
  exact h hQ hq hR hr hM hA hI hB' ((filter_subset _ _).trans hK)
    ((filter_subset _ _).trans hP) (fun q uq p hp => hV q uq p (mem_filter.mp hp).1) hb hα

variable {n : ℕ} [NeZero n]

theorem cubic_phase_close (x : ℤ) :
    ‖Dwork.Tau.phase (x:ZMod n) - 1‖ ≤ 2*Real.pi*|(x:ℝ)|/n := by
  have he : 2*(Real.pi:ℂ)*Complex.I*(x:ℂ)/(n:ℂ) =
      Complex.I*((2*Real.pi*(x:ℝ)/n:ℝ):ℂ) := by push_cast; ring
  rw [Dwork.Tau.phase,ZMod.stdAddChar_coe,he]
  apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq
  rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi),
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n)]

theorem cubic_phase_step (σ : ℤ) (hσ : |(σ:ℝ)| = 1) (i t : ℕ) :
    ‖Dwork.Tau.phase (-((σ:ZMod n)*(i:ZMod n)*(t:ZMod n))) -
      Dwork.Tau.phase (-((σ:ZMod n)*((i+1:ℕ):ZMod n)*(t:ZMod n)))‖ ≤
      2*Real.pi*(t:ℝ)/n := by
  let x := -((σ:ZMod n)*(i:ZMod n)*(t:ZMod n))
  let y : ℤ := -(σ*(t:ℤ))
  have he : -((σ:ZMod n)*((i+1:ℕ):ZMod n)*(t:ZMod n)) = x+(y:ZMod n) := by
    unfold x y
    push_cast
    ring
  have h₁ : |(y:ℝ)| = (t:ℝ) := by
    unfold y
    push_cast
    rw [abs_neg,abs_mul,hσ,one_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  rw [he,phase_add]
  change ‖Dwork.Tau.phase x - Dwork.Tau.phase x*Dwork.Tau.phase (y:ZMod n)‖ ≤ _
  rw [← mul_one_sub,norm_mul,Dwork.Tau.norm_phase,one_mul,norm_sub_rev,← h₁]
  exact cubic_phase_close _

theorem cubic_hat_bound {A : Finset ℕ} {N : ℕ} (hA : A ⊆ Icc 1 N)
    {F : ℕ → ℂ} (hF : ∀ i ∈ A, ‖F i‖ ≤ 1) (i : ZMod n) :
    ‖cubicHat (cubicResidue A F) i‖ ≤ (N:ℝ)/n := by
  rw [cubic_residue_hat,norm_mul,norm_inv,Complex.norm_natCast,div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (norm_sum_le _ _).trans
  simp only [norm_mul,Dwork.Tau.norm_phase,mul_one]
  apply (sum_le_sum fun t ht => hF t ht).trans
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact Nat.cast_le.mpr (cubic_Icc_card (by decide) hA)

theorem cubic_hat_step {A : Finset ℕ} {N : ℕ} (hA : A ⊆ Icc 1 N)
    {F : ℕ → ℂ} (hF : ∀ i ∈ A, ‖F i‖ ≤ 1) (σ : ℤ) (hσ : |(σ:ℝ)| = 1) (i : ℕ) :
    ‖cubicHat (cubicResidue A F) ((σ:ZMod n)*(i:ZMod n)) -
      cubicHat (cubicResidue A F) ((σ:ZMod n)*((i+1:ℕ):ZMod n))‖ ≤
      2*Real.pi*((N:ℝ)/n)^2 := by
  rw [cubic_residue_hat,cubic_residue_hat,← mul_sub,norm_mul,norm_inv,
    Complex.norm_natCast,← sum_sub_distrib]
  apply le_trans (b:=(n:ℝ)⁻¹*((N:ℝ)*(2*Real.pi*N/n)))
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (norm_sum_le _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (cubic_Icc_card (by decide) hA)) (by positivity))
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun t ht => ?_
    rw [← mul_sub,norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) (hF t ht)).trans
    apply (cubic_phase_step σ hσ i t).trans
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (mem_Icc.mp (hA ht)).2) (by positivity)) (by positivity)
  exact le_of_eq (by simp only [div_eq_mul_inv]; ring)

def cubicTransform (A : Finset ℕ) (F : ℕ → ℂ) (σ : ℤ) : CubicWeight :=
  fun q r i => if hn : q*r ≠ 0 then
    let _ : NeZero (q*r) := ⟨hn⟩
    cubicHat (cubicResidue A F) ((σ:ZMod (q*r))*(i:ZMod (q*r)))
  else 0

def cubicJumpCost (N L H i : ℕ) :=
  if i < H then 2*Real.pi*((N:ℝ)/L)^2 else (N:ℝ)/L

theorem cubic_transform_variation {S : Finset ℕ} {N : ℕ} (hN : 0 < N) (hS : S ⊆ Icc 1 N)
    {F : ℕ → ℂ} (hF : ∀ i ∈ S, ‖F i‖ ≤ 1) (σ : ℤ) (hσ : |(σ:ℝ)| = 1)
    {A I : Finset ℕ} {L : ℕ} (hL : 0 < L) (h : ∀ q ∈ A, ∀ r ∈ I, L ≤ q*r) (H : ℕ) :
    CubicVariation A I H (cubicTransform S F σ) (cubicJumpCost N L H) := by
  intro i _
  constructor
  · unfold cubicJumpCost
    split <;> positivity
  intro q hq r hr
  have hn := h _ hq _ hr
  have : NeZero (q*r) := ⟨(hL.trans_le hn).ne'⟩
  have h₁ := div_le_div_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) N)
    (Nat.cast_pos.mpr hL) (Nat.cast_le.mpr hn)
  simp only [cubicJump,cubicJumpCost,cubicTransform,dite_eq_left (NeZero.ne (q*r))]
  split
  · exact (cubic_hat_step hS hF σ hσ i).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₁ _) (by positivity))
  exact (cubic_hat_bound hS hF _).trans h₁

theorem cubic_jump_total (N L H : ℕ) :
    (∑ i ∈ Icc 1 H, cubicJumpCost N L H i) ≤
      (H:ℝ)*(2*Real.pi*((N:ℝ)/L)^2)+(N:ℝ)/L := by
  let B := 2*Real.pi*((N:ℝ)/L)^2
  apply le_trans (b:=∑ i ∈ Icc 1 H, (B+(if i = H then (N:ℝ)/L else 0)))
  · refine sum_le_sum fun i hi => ?_
    by_cases h : i = H
    · subst i
      rw [cubicJumpCost,ite_eq_right (lt_irrefl H),ite_eq_left rfl]
      exact le_add_of_nonneg_left (by unfold B; positivity)
    rw [cubicJumpCost,ite_eq_left (lt_of_le_of_ne (mem_Icc.mp hi).2 h),
      ite_eq_right h,add_zero]
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,sum_ite_eq']
  apply add_le_add le_rfl
  split
  · exact le_rfl
  positivity

theorem cubic_signed_shift {u v : ZMod n} (hu : IsUnit u) (hv : IsUnit v)
    (i j k : ZMod n) : K (u*i) (v*j) k = K i j (u*v*k) := by
  obtain ⟨x,rfl⟩ := hu
  obtain ⟨y,rfl⟩ := hv
  unfold K
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mulLeft x)]
  refine sum_congr rfl fun s _ => ?_
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mulLeft y)]
  refine sum_congr rfl fun t _ => ?_
  have he : (x.val*y.val*k)*((x*s*(y*t))⁻¹).val = k*((s*t)⁻¹).val := by
    rw [show x*s*(y*t) = x*y*(s*t) by ac_rfl,mul_inv_rev,Units.val_mul]
    calc
      _ = ((x*y).val*((x*y)⁻¹).val)*(k*((s*t)⁻¹).val) := by
        rw [Units.val_mul x y]
        ring
      _ = _ := by rw [← Units.val_mul,mul_inv_cancel,Units.val_one,one_mul]
  simp only [Equiv.coe_mulLeft]
  rw [he,Units.val_mul,Units.val_mul]
  apply congrArg Dwork.Tau.phase
  ring

end
end MaynardReduction.FactorRow


/- Section 19. Repeated finite averaging of consecutive translates gives
arbitrary power decay without a passage to a continuous Fourier transform.
In particular the sharp cutoff of the three dual sums has an explicit
error even when the three smoothing widths are different. -/
namespace MaynardReduction.FactorRow
open Finset Real Dwork.Tau Dwork.Tau.ZeroFreq
open scoped Classical
noncomputable section

variable {n : ℕ} [NeZero n]

def cubicMultiplier (D : ℕ) (k : ZMod n) :=
  (D:ℂ)⁻¹ * ∑ j ∈ range D, Dwork.Tau.phase (-((j:ZMod n)*k))

def cubicBlur (D : ℕ) (F : ZMod n → ℂ) : ZMod n → ℂ :=
  (D:ℂ)⁻¹ • ∑ j ∈ range D, fun x : ZMod n => F (x-(j:ZMod n))

theorem cubic_dft_translate (F : ZMod n → ℂ) (c k : ZMod n) :
    ZMod.dft (fun x => F (x-c)) k = Dwork.Tau.phase (-(c*k)) * ZMod.dft F k := by
  rw [ZMod.dft_apply,ZMod.dft_apply,mul_sum]
  conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight c)]
  refine sum_congr rfl fun j _ => ?_
  simp only [Equiv.coe_addRight,add_sub_cancel_right,add_mul,neg_add_rev,
    Dwork.Tau.phase,AddChar.map_add_eq_mul,smul_eq_mul,mul_assoc]

theorem cubic_blur_hat (D : ℕ) (F : ZMod n → ℂ) (k : ZMod n) :
    cubicHat (cubicBlur D F) k = cubicMultiplier D k * cubicHat F k := by
  rw [cubicHat,cubicBlur,map_smul,map_sum,Pi.smul_apply,smul_eq_mul]
  have he :
      ((∑ j ∈ range D, ZMod.dft (fun x : ZMod n => F (x-(j:ZMod n)))) : ZMod n → ℂ) k =
        ∑ j ∈ range D, ZMod.dft (fun x : ZMod n => F (x-(j:ZMod n))) k :=
    Finset.sum_apply (M := fun _ : ZMod n => ℂ) k (range D) (fun j : ℕ =>
      (ZMod.dft (fun x : ZMod n => F (x-(j:ZMod n))) : ZMod n → ℂ))
  rw [he]
  simp_rw [cubic_dft_translate]
  rw [← sum_mul,cubicMultiplier,cubicHat]
  ring

theorem cubic_blur_iterate (D J : ℕ) (F : ZMod n → ℂ) (k : ZMod n) :
    cubicHat ((cubicBlur D)^[J] F) k = (cubicMultiplier D k)^J * cubicHat F k := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Function.iterate_succ_apply',cubic_blur_hat,ih,pow_succ',mul_assoc]

theorem cubic_multiplier_le {D : ℕ} (hD : 0 < D) (k : ZMod n) :
    ‖cubicMultiplier D k‖ ≤ 1 := by
  rw [cubicMultiplier,norm_mul,norm_inv,Complex.norm_natCast,
    inv_mul_le_iff₀ (Nat.cast_pos.mpr hD),mul_one]
  apply (norm_sum_le _ _).trans
  simp [Dwork.Tau.norm_phase]

theorem cubic_multiplier_chord {D : ℕ} (hD : 0 < D) (k : ZMod n) :
    ((D:ℝ)*‖chord k‖)*‖cubicMultiplier D k‖ ≤ 2 := by
  let f := fun j : ℕ => Dwork.Tau.phase (-((j:ZMod n)*k))
  have h₁ : (∑ j ∈ range D, f j)*chord k = f D-f 0 := by
    rw [sum_mul,← sum_range_sub f]
    refine sum_congr rfl fun j _ => ?_
    dsimp only [f,chord,Dwork.Tau.phase]
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,neg_add,
      AddChar.map_add_eq_mul,mul_sub,mul_one]
  have h₂ : (D:ℂ)*chord k*cubicMultiplier D k = f D-f 0 := by
    rw [cubicMultiplier,mul_mul_mul_comm,mul_inv_cancel₀
      (Nat.cast_ne_zero.mpr hD.ne' : (D:ℂ) ≠ 0),one_mul,mul_comm]
    exact h₁
  rw [← Complex.norm_natCast,← norm_mul,← norm_mul,h₂]
  apply (norm_sub_le _ _).trans
  simp only [f,Dwork.Tau.norm_phase]
  norm_num

def cubicLow (H : ℕ) (k : ZMod n) : Prop := |((-k).valMinAbs:ℝ)| ≤ H

theorem cubic_multiplier_tail {D H : ℕ} (hD : 0 < D) (hH : 0 < H)
    {k : ZMod n} (hk : ¬cubicLow H k) :
    ‖cubicMultiplier D k‖ ≤ (n:ℝ)/(2*D*H) := by
  have h₀ : (0:ℝ) < n := Nat.cast_pos.mpr (NeZero.pos _)
  have hx : (H:ℝ) < |((-k).valMinAbs:ℝ)| := lt_of_not_ge hk
  have h₁ : 4*(H:ℝ) ≤ (n:ℝ)*‖chord k‖ :=
    (mul_le_mul_of_nonneg_left hx.le (by norm_num : (0:ℝ) ≤ 4)).trans (char_lower (-k))
  have h₂ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) D))
    (norm_nonneg (cubicMultiplier D k))
  apply (le_div_iff₀ (by positivity)).mpr
  linarith only [h₂,mul_le_mul_of_nonneg_left (cubic_multiplier_chord hD k) h₀.le]

theorem cubic_blur_majorant {D : ℕ} (hd : 0 < D) (J : ℕ) (F : ZMod n → ℂ)
    {A : ℝ} (hF : ∀ k, ‖cubicHat F k‖ ≤ A) (k : ZMod n) :
    ‖cubicHat ((cubicBlur D)^[J] F) k‖ ≤ A := by
  rw [cubic_blur_iterate,norm_mul,norm_pow]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (cubic_multiplier_le hd k))).trans (hF k)

theorem cubic_blur_tail {D H : ℕ} (hd : 0 < D) (hh : 0 < H) (J : ℕ)
    (F : ZMod n → ℂ) {A : ℝ} (hF : ∀ k, ‖cubicHat F k‖ ≤ A)
    {k : ZMod n} (hk : ¬cubicLow H k) :
    ‖cubicHat ((cubicBlur D)^[J] F) k‖ ≤ ((n:ℝ)/(2*D*H))^J*A := by
  rw [cubic_blur_iterate,norm_mul,norm_pow]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (cubic_multiplier_tail hd hh hk) _)
    (hF k) (norm_nonneg _) (by positivity)

theorem cubic_centered_bound (a i j k : ZMod n) :
    ‖cubicCentered a i j k‖ ≤ 2*(n:ℝ)^2 := by
  let t := (n.totient:ℝ)
  have ht : 0 < t := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos _))
  have hr (z : ZMod n) : ‖ram z‖ ≤ t := by
    apply (norm_sum_le _ _).trans
    simp [t,ZMod.card_units_eq_totient]
  have hK : ‖K i j (k*a)‖ ≤ t^2 := by
    apply (norm_sum_le _ _).trans
    apply le_trans (b:=∑ _x : (ZMod n)ˣ, t)
    · refine sum_le_sum fun x _ => ?_
      apply (norm_sum_le _ _).trans
      simp [t,ZMod.card_units_eq_totient]
    simp [t,ZMod.card_units_eq_totient,sq]
  have hm : ‖(n.totient:ℂ)⁻¹*(ram i*ram j*ram k)‖ ≤ t^2 := by
    rw [norm_mul,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀ ht,norm_mul,norm_mul]
    exact (mul_le_mul (mul_le_mul (hr i) (hr j) (norm_nonneg _) ht.le) (hr k)
      (norm_nonneg _) (by positivity)).trans_eq (by ring)
  apply (norm_sub_le _ _).trans
  apply (add_le_add hK hm).trans
  rw [← two_mul]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ht.le (Nat.cast_le.mpr (Nat.totient_le n)) _) (by norm_num)

theorem cubic_three_loss {a b c A B C E : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hE : 0 ≤ E)
    (hA : a ≤ A) (hB : b ≤ B) (hC : c ≤ C)
    (h : a ≤ E*A ∨ b ≤ E*B ∨ c ≤ E*C) : a*b*c ≤ E*(A*B*C) := by
  have ha' := ha.trans hA
  have hb' := hb.trans hB
  rcases h with h | h | h
  · exact (mul_le_mul (mul_le_mul h hB hb (by positivity)) hC hc
      (by positivity)).trans_eq (by ring)
  · exact (mul_le_mul (mul_le_mul hA h hb ha') hC hc (by positivity)).trans_eq (by ring)
  exact (mul_le_mul (mul_le_mul hA hB hb ha') h hc (by positivity)).trans_eq (by ring)

def cubicTruncation (a : ZMod n) (H₁ H₂ H₃ : ℕ) (F G W : ZMod n → ℂ) : ℂ :=
  ∑ p ∈ univ.filter (fun p : ZMod n × ZMod n × ZMod n =>
    p.1 ≠ 0 ∧ p.2.1 ≠ 0 ∧ p.2.2 ≠ 0),
    if cubicLow H₁ p.1 ∧ cubicLow H₂ p.2.1 ∧ cubicLow H₃ p.2.2 then
      cubicDual a F G W p else 0

set_option maxHeartbeats 950000 in
theorem cubic_truncation_bound {a : ZMod n} (ha : IsUnit a)
    {D₁ D₂ D₃ H₁ H₂ H₃ : ℕ} (hd₁ : 0 < D₁) (hd₂ : 0 < D₂) (hd₃ : 0 < D₃)
    (hh₁ : 0 < H₁) (hh₂ : 0 < H₂) (hh₃ : 0 < H₃) {η : ℝ} (he : 0 ≤ η)
    (he₁ : (n:ℝ)/(2*D₁*H₁) ≤ η) (he₂ : (n:ℝ)/(2*D₂*H₂) ≤ η)
    (he₃ : (n:ℝ)/(2*D₃*H₃) ≤ η)
    (J : ℕ) (F G W : ZMod n → ℂ) {X Y Z : ℝ}
    (hF : ∀ k, ‖cubicHat F k‖ ≤ X) (hG : ∀ k, ‖cubicHat G k‖ ≤ Y)
    (hW : ∀ k, ‖cubicHat W k‖ ≤ Z) :
    let U := (cubicBlur D₁)^[J] F
    let V := (cubicBlur D₂)^[J] G
    let T := (cubicBlur D₃)^[J] W
    ‖cubicDefect a U V T-cubicTruncation a H₁ H₂ H₃ U V T‖ ≤
      2*(n:ℝ)^5*η^J*(X*Y*Z) := by
  intro U V T
  have hX := (norm_nonneg _).trans (hF 0)
  have hY := (norm_nonneg _).trans (hG 0)
  have hZ := (norm_nonneg _).trans (hW 0)
  let S := univ.filter (fun p : ZMod n × ZMod n × ZMod n =>
    p.1 ≠ 0 ∧ p.2.1 ≠ 0 ∧ p.2.2 ≠ 0)
  have hs : (S.card:ℝ) ≤ (n:ℝ)^3 := by
    apply (Nat.cast_le.mpr (card_le_univ S)).trans_eq
    simp only [Fintype.card_prod,ZMod.card,Nat.cast_mul]
    ring
  rw [cubic_defect_nonzero ha,cubicTruncation,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply le_trans (b:=∑ _p ∈ S, η^J*(X*Y*Z)*(2*(n:ℝ)^2))
  · refine sum_le_sum fun p _ => ?_
    split
    · rw [sub_self,norm_zero]
      positivity
    next h =>
      rw [sub_zero,cubicDual,norm_mul,norm_mul,norm_mul]
      apply mul_le_mul _ (cubic_centered_bound _ _ _ _) (norm_nonneg _) (by positivity)
      apply cubic_three_loss (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
        (by positivity) (cubic_blur_majorant hd₁ J F hF p.1)
        (cubic_blur_majorant hd₂ J G hG p.2.1) (cubic_blur_majorant hd₃ J W hW p.2.2)
      by_cases hx : cubicLow H₁ p.1
      · by_cases hy : cubicLow H₂ p.2.1
        · have hz : ¬cubicLow H₃ p.2.2 := fun hz => h ⟨hx,hy,hz⟩
          exact Or.inr (Or.inr ((cubic_blur_tail hd₃ hh₃ J W hW hz).trans
            (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he₃ _) hZ)))
        exact Or.inr (Or.inl ((cubic_blur_tail hd₂ hh₂ J G hG hy).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he₂ _) hY)))
      exact Or.inl ((cubic_blur_tail hd₁ hh₁ J F hF hx).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he₁ _) hX))
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hs (by positivity)).trans_eq (by ring)

end
end MaynardReduction.FactorRow
