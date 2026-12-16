import Conjectures.Goldbach.FctCube7.ReductionHeight

/-!
Exact modular sieves for the Halberstadt and Kraus lattice invariants.
The index of a bit is the three base n digits f, g, h in that order.
Every table is certified on representatives of the two scaling actions
and of the integral shift. No assumption about the number of surviving
integral triples is used.
-/

namespace FctCubeSeven.HK.Local

variable {n : ℕ} [NeZero n]

abbrev Param (n : ℕ) := ZMod n × ZMod n × ZMod n × ZMod n

def bit (m : ℕ) (x : ZMod n × ZMod n × ZMod n) : Bool :=
  m / 2 ^ ((x.1.val*n+x.2.1.val)*n+x.2.2.val) % 2 == 1

private def trial (m : ℕ) (p : Param n) (u v w : ZMod n) : Bool :=
  let x := values (p.1.val:ℤ) p.2.1.val p.2.2.1.val p.2.2.2.val u.val v.val w.val
  m / 2 ^ (((x.1 % n).toNat*n+(x.2.1 % n).toNat)*n+(x.2.2 % n).toNat) % 2 == 1

private theorem trial_eq (m : ℕ) (t c p q u v w : ZMod n) :
    trial m (t,c,p,q) u v w = bit m (values t c p q u v w) := by
  dsimp only [trial]
  generalize he : values (t.val:ℤ) c.val p.val q.val u.val v.val w.val = x
  obtain ⟨f,g,h⟩ := x
  have hv := local_values (R:=ZMod n) _ _ _ _ _ _ _ _ _ _ he
  simp only [Int.cast_natCast,ZMod.natCast_zmod_val] at hv
  rw [hv]
  unfold bit
  simp only [← ZMod.val_intCast,Int.toNat_natCast]

def checked (k : ZMod n) (m : ℕ) (p : Param n) : Bool :=
  decide (∀ u v : ZMod n, trial m p 1 u v = true ∧
    (k*u = 0 → trial m p u 1 v = true ∧ (k*v = 0 → trial m p u v 1 = true)))

private theorem chart (k : ZMod n) (m : ℕ) (t c p q u v w : ZMod n)
    (h : checked k m (t,c,p,q) = true)
    (he : u = 1 ∨ k*u=0 ∧ (v=1 ∨ k*v=0 ∧ w=1)) :
    bit m (values t c p q u v w) = true := by
  unfold checked at h
  have hc := of_decide_eq_true h
  rw [← trial_eq]
  rcases he with rfl|⟨hu,rfl|⟨hv,rfl⟩⟩
  · exact (hc v w).1
  · exact ((hc u w).2 hu).1
  · exact ((hc u v).2 hu).2 hv

omit [NeZero n] in
private theorem prim_scale (k u v w r : ZMod n) (hu : prim k u v w) (hr : r^12=1) :
    prim k (r^8*u) (r^7*v) (r^12*w) := by
  unfold prim at *
  by_contra! ha
  obtain ⟨hu',hv',hw'⟩ := ha
  have hx : k*u=0 := by
    calc
      k*u = r^4*(k*(r^8*u)) := by
        rw [show r^4*(k*(r^8*u))=r^12*(k*u) by ring,hr,one_mul]
      _ = 0 := by rw [hu',mul_zero]
  have hy : k*v=0 := by
    calc
      k*v = r^5*(k*(r^7*v)) := by
        rw [show r^5*(k*(r^7*v))=r^12*(k*v) by ring,hr,one_mul]
      _ = 0 := by rw [hv',mul_zero]
  rw [hr,one_mul] at hw'
  exact hu.elim (· hx) (fun h => h.elim (· hy) (· hw'))

def off (k t c p q : ZMod n) :=
  if k*c = 0 then if n=8 then 3*q else ((↑((n-1)/2)):ZMod n)*p*t^11 else -(t*c^5)

omit [NeZero n] in
theorem restrict (k : ZMod n) (ps : List (Param n))
    (hpar : ∀ t c p q : ZMod n, disc t c p q=1 →
      let d := off k t c p q
      ∃ r : ZMod n, r^12=1 ∧
      (r^7*(t+c^7*d),r^6*c,r^8*first t c d p,r^3*second t c d q) ∈ ps) :
    ∀ t c p q : ZMod n, disc t c p q=1 → ∃ d r : ZMod n, r^12=1 ∧
      (r^7*(t+c^7*d),r^6*c,r^8*first t c d p,r^3*second t c d q) ∈ ps :=
  fun t c p q h => ⟨off k t c p q,hpar t c p q h⟩

theorem sieve {a b c : ℤ} (s : Candidate a b c) (hc : c ≠ 0)
    (k : ZMod n) (m : ℕ) (ps : List (Param n)) (hk : k ≠ 0)
    (hpar : ∀ t c p q : ZMod n, disc t c p q=1 → ∃ d r : ZMod n, r^12=1 ∧
      (r^7*(t+c^7*d),r^6*c,r^8*first t c d p,r^3*second t c d q) ∈ ps)
    (hvec : ∀ u v w : ZMod n, (k*u ≠ 0 ∨ k*v ≠ 0 ∨ k*w ≠ 0) →
      ∃ d : ZMod n, d^12=1 ∧
        (d*u=1 ∨ k*(d*u)=0 ∧ (d*v=1 ∨ k*(d*v)=0 ∧ d*w=1)))
    (hpass : ∀ r : ZMod n, r^12=1 → ∀ f g h : ZMod n,
      bit m (action r (f,g,h)) = true → bit m (f,g,h) = true)
    (htab : ps.all (checked k m) = true) :
    bit m ((s.f:ZMod n),(s.g:ZMod n),(s.h:ZMod n)) = true := by
  have hd := local_disc (R:=ZMod n) s.t c s.p s.q s.disc
  obtain ⟨d,r,hr,hp⟩ := hpar _ _ _ _ hd
  obtain ⟨u,v,w,hu,h⟩ := shifted s hc k hk d
  obtain ⟨l,hl,hw⟩ := hvec _ _ _ (prim_scale k u v w r hu hr)
  let P := first (s.t:ZMod n) c d s.p
  let Q := second (s.t:ZMod n) c d s.q
  have hh : (l*r^9)^12=1 := by rw [mul_pow,hl,← pow_mul,mul_comm 9 12,pow_mul,hr,one_pow,one_mul]
  have h1 : r^28*(r^8*P)=P := by
    rw [← mul_assoc,← pow_add,show 28+8=12*3 by decide,pow_mul,hr,one_pow,one_mul]
  have h2 : r^21*(r^3*Q)=Q := by
    rw [← mul_assoc,← pow_add,show 21+3=12*2 by decide,pow_mul,hr,one_pow,one_mul]
  have he := chart _ _ _ _ _ _ _ _ _ (List.all_eq_true.mp htab _ hp) hw
  rw [weigh_values,h1,h2,h] at he
  exact hpass _ hh _ _ _ he

def localMask5 : ℕ :=
  8790236444179598588445972617276308146

private def ps5 : List (Param 5) :=
  [(0,1,0,1),(0,1,1,0),(0,1,3,2),(0,2,1,2),(0,2,3,1),
   (0,2,4,0),(1,0,0,3)]

set_option maxHeartbeats 8700000 in
theorem local5 {a b c : ℤ} (s : Candidate a b c) (hc : c ≠ 0) :
    localMask5 / 2 ^ (((s.f:ZMod 5).val*5+(s.g:ZMod 5).val)*5+(s.h:ZMod 5).val) % 2 = 1 := by
  apply eq_of_beq
  apply sieve s hc (1:ZMod 5) localMask5 ps5 (by decide)
  · apply restrict (1:ZMod 5)
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def localMask7 : ℕ :=
  8283593896981501487949141185768892826311187873644366201613521015418340838593941128800276848927605161879

private def ps7 : List (Param 7) :=
  [(0,1,0,1),(0,1,1,0),(0,1,3,3),(0,2,0,2),(0,2,1,3),
   (0,3,1,3),(0,3,3,1),(0,4,0,3),(0,5,3,1),(0,6,1,0),
   (1,0,0,4)]

set_option maxHeartbeats 8700000 in
theorem local7 {a b c : ℤ} (s : Candidate a b c) (hc : c ≠ 0) :
    localMask7 / 2 ^ (((s.f:ZMod 7).val*7+(s.g:ZMod 7).val)*7+(s.h:ZMod 7).val) % 2 = 1 := by
  apply eq_of_beq
  apply sieve s hc (1:ZMod 7) localMask7 ps7 (by decide)
  · apply restrict (1:ZMod 7)
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end FctCubeSeven.HK.Local
