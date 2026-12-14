import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.E2PolarWaves
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.E2Raised
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TriplePoisson

/-
Section 18. Restricted adaptation of Goldbach 10ed3398bc0117481174ea2782e043bb1e15d31a
(Meredith2328), with Erdos287 vendor arguments from
github.com/Galuisss/erdos-287-lean at 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef,
Apache-2.0, see LICENSE. The polar short double column, under local namespaces.
No project leaf theorem, no unrelated analytic dependency.
-/

-- The fixed-residue part of VendorSwitchDoubleMass, specialized to the H-boosted column.
section PartDoubleParams

namespace MaynardReduction.TripleSpectrum.Raised.Double
open Finset MaynardReduction.TripleSpectrum.Raised.Additive
noncomputable section

structure Params (a : ℕ) (G L H P D T : ℝ) (V : Finset Triple) : Prop where
  a_pos : 0 < a
  g_pos : 0 < G
  long : 1 ≤ L
  short : 1 ≤ H
  p_pos : 0 < P
  d_one : 1 ≤ D
  t_one : 1 ≤ T
  a_small : 8*(a:ℝ) ≤ G*L
  height : (a:ℝ)*H ≤ G*L
  width : P ≤ 16*H*L
  d_bound : 10^8*(a:ℝ)*P/L ≤ D
  tau : ∀ n : ℕ, (n:ℝ) ≤ 2048*G^2*D^2*L^4+16*L*H → (n.divisors.card:ℝ) ≤ T
  box : ∀ t ∈ V, TripleBox G L t
  cop : ∀ t ∈ V, t.2.1.Coprime t.2.2

variable {a : ℕ} {G L H P D T : ℝ} {V : Finset Triple}

namespace Params
variable (b : Params a G L H P D T V)
include b

theorem a_one : (1:ℝ) ≤ a := by exact_mod_cast b.a_pos

theorem short_upper : H ≤ G*L :=
  (le_mul_of_one_le_left (zero_le_one.trans b.short) b.a_one).trans b.height

theorem tau_left (n : ℕ) (hn : (n:ℝ) ≤ 16*L*H) : (n.divisors.card:ℝ) ≤ T :=
  b.tau n (hn.trans (le_add_of_nonneg_left (by positivity)))

theorem tau_right {t : Triple} (ht : t ∈ V) {d : ℕ} (hd : (d:ℝ) ≤ D)
    (n : ℕ) (hn : (n:ℝ) ≤ 512*((t.1*d:ℕ):ℝ)^2*L^4) :
    (n.divisors.card:ℝ) ≤ T := by
  apply b.tau
  have hL := b.long
  have hH := b.short
  refine hn.trans (le_trans ?_ (le_add_of_nonneg_right (by positivity)))
  rw [Nat.cast_mul]
  calc
    _ ≤ 512*((2*G)*D)^2*L^4 := by
      have hG := b.g_pos
      have hD := b.d_one
      gcongr
      exact (b.box t ht).g₂
    _ = _ := by ring

theorem tau_a : (a.divisors.card:ℝ) ≤ T := by
  have hL := b.long
  have hH := b.short
  have hD := b.d_one
  have hG := b.g_pos
  apply b.tau
  have hGL : (a:ℝ) ≤ G*L := by linarith [b.a_small]
  calc
    _ ≤ (a:ℝ)^2 := by nlinarith [b.a_one]
    _ ≤ (G*L)^2 := by gcongr
    _ = G^2*1*L^2 := by ring
    _ ≤ 2048*G^2*D^2*L^4 := by
      have h₂ : G^2 ≤ 2048*G^2 := by nlinarith [sq_nonneg G]
      have h₃ : 1 ≤ D^2 := one_le_pow₀ hD
      have h₄ : L^2 ≤ L^4 := pow_le_pow_right₀ hL (by decide)
      exact mul_le_mul (mul_le_mul h₂ h₃ zero_le_one (by positivity)) h₄
        (by positivity) (by positivity)
    _ ≤ _ := le_add_of_nonneg_right (by positivity)

theorem admissible {t : Triple} (ht : t ∈ V) {d : ℕ} (hd : 0 < d) :
    Admissible a (t.1*d) L (denom t d) t.2 := by
  have h := b.box t ht
  have hg := b.g_pos.trans_le h.g₁
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hL := b.long
  have lo (i : ℕ) (hi : L ≤ 4*i) : a < t.1*d*i := by
    have hle : G*L ≤ 4*((t.1*d*i:ℕ):ℝ) := by
      push_cast
      calc
        _ ≤ ((t.1:ℝ)*d)*(4*i) := mul_le_mul
          (h.g₁.trans (le_mul_of_one_le_right hg.le hd')) hi (by positivity) (by positivity)
        _ = _ := by ring
    have hlt : (a:ℝ) < ((t.1*d*i:ℕ):ℝ) := by linarith [b.a_small,b.a_one]
    exact_mod_cast hlt
  exact ⟨rfl,b.cop _ ht,lo _ h.u₁,lo _ h.v₁,h.u₂,h.v₂⟩

theorem to_box_scale {t : Triple} (ht : t ∈ V) (hact : L ≤ 10^8*P) :
    BoxScale t.2.1 t.2.2 L H P := by
  have h := b.box t ht
  exact ⟨b.long,b.short,b.p_pos,b.width,h.u₁,h.u₂,h.v₂,by linarith [h.u₂,b.p_pos]⟩

theorem modulus_pos {t : Triple} (ht : t ∈ V) : 0 < t.1*t.2.1*t.2.2 := by
  have h := (b.admissible ht (d:=1) Nat.one_pos).ne
  simpa [denom] using Nat.pos_of_ne_zero h

theorem height_cap {t : Triple} (ht : t ∈ V) :
    (a:ℝ)*P / ((t.1*t.2.1*t.2.2:ℕ):ℝ) ≤ 256 := by
  have hm := b.modulus_pos ht
  have h := (b.box _ ht).den_lower b.long 1
  simp only [denom,mul_one,Nat.cast_one] at h
  have hL := b.long
  have hg := (b.box _ ht).g₁
  apply (div_le_iff₀ (Nat.cast_pos.mpr hm)).mpr
  calc
    _ ≤ (a:ℝ)*(16*H*L) := mul_le_mul_of_nonneg_left b.width (by positivity)
    _ = 16*((a:ℝ)*H)*L := by ring
    _ ≤ 16*(t.1*L)*L := by
      have hgl := b.height.trans (mul_le_mul_of_nonneg_right hg (by positivity))
      gcongr
    _ ≤ _ := by linarith

end Params
end
end MaynardReduction.TripleSpectrum.Raised.Double

end PartDoubleParams

section PartDoubleSupport

namespace MaynardReduction.TripleSpectrum.Raised.Double
open MaynardReduction.TripleSpectrum.Raised.Additive Finset
noncomputable section

def level (p : Triple) := p.1*p.2.1*p.2.2
def dsAt (a : ℕ) (P Y : ℝ) (p : Triple) := divisorsAt (level p) (a*P) Y

theorem denom_eq (p : Triple) (d : ℕ) : denom p d = level p*d := by
  unfold denom level
  ring

namespace Params
variable {a : ℕ} {G L H P D T Y : ℝ} {V : Finset Triple} (b : Params a G L H P D T V)
include b

theorem guv {p : Triple} (ht : p ∈ V) : G*L^2 ≤ 16*(level p:ℝ) := by
  have h := (b.box _ ht).den_lower b.long 1
  rw [denom_eq,mul_one,Nat.cast_one,mul_one] at h
  exact (mul_le_mul_of_nonneg_right (b.box _ ht).g₁ (sq_nonneg _)).trans h

end Params
end
end MaynardReduction.TripleSpectrum.Raised.Double

end PartDoubleSupport

section PartDoublePacket

open Finset

namespace MaynardReduction.TripleSpectrum.Raised.Double

private def packetSupport (s t : Finset ℤ) (u v : ℕ) (ℓ : ℤ) : Finset (ℤ × ℤ) :=
  (s ×ˢ t.erase 0).filter fun p => Additive.step u v p.1 p.2 = ℓ

private theorem mem_packetSupport {s t : Finset ℤ} {u v : ℕ} {ℓ : ℤ} {p : ℤ × ℤ} :
    p ∈ packetSupport s t u v ℓ ↔
      p.1 ∈ s ∧ p.2 ≠ 0 ∧ p.2 ∈ t ∧ (u : ℤ)*p.1 - (v : ℤ)*p.2 = ℓ := by
  unfold packetSupport
  rw [mem_filter, mem_product, mem_erase]
  simp only [Additive.step, and_assoc]

private theorem packet_norm_le {s t : Finset ℤ} {u v : ℕ} {H B : ℝ}
    {φ ψ : ℝ → ℂ} (α β : ℝ) (ℓ : ℤ) (hB : 0 ≤ B)
    (hφ : ∀ h ∈ s, ‖φ (h/H)‖ ≤ B) (hψ : ∀ k ∈ t, ‖ψ (k/H)‖ ≤ B)
    (hzero : ψ 0 = 0) :
    ‖Additive.packet s t u v H α β φ ψ ℓ‖ ≤ (packetSupport s t u v ℓ).card * B^2 := by
  let f (p : ℤ × ℤ) :=
    (φ (p.1/H) * Additive.phase (p.1*α)) * (ψ (p.2/H) * Additive.phase (p.2*β))
  have he : Additive.packet s t u v H α β φ ψ ℓ =
      ∑ p ∈ packetSupport s t u v ℓ, f p := by
    simp only [Additive.packet, packetSupport, Finset.sum_filter, Finset.sum_product]
    apply sum_congr rfl
    intro h _
    by_cases h0 : (0 : ℤ) ∈ t
    · simpa only [f, Int.cast_zero, zero_div, hzero, zero_mul, mul_zero, ite_self, add_zero] using
        (sum_erase_add t
          (fun k => if Additive.step u v h k = ℓ then f (h,k) else 0) h0).symm
    · rw [Finset.erase_eq_of_notMem h0]
  rw [he]
  calc
    _ ≤ ∑ p ∈ packetSupport s t u v ℓ, ‖f p‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ packetSupport s t u v ℓ, B^2 := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hh, _, hk, _⟩ := mem_packetSupport.mp hp
      simp only [f, norm_mul, Additive.norm_phase, mul_one, pow_two]
      exact mul_le_mul (hφ _ hh) (hψ _ hk) (norm_nonneg _) hB
    _ = _ := by simp

private theorem packetSupport_card {s t : Finset ℤ} {u v : ℕ} {H L : ℝ} {ℓ : ℤ}
    (hL : 1 ≤ L) (hH : 1 ≤ H) (hv : L ≤ 4*(v : ℝ)) (hc : u.Coprime v)
    (hs : ∀ h ∈ s, |(h : ℝ)| ≤ 4*H) :
    ((packetSupport s t u v ℓ).card : ℝ) ≤ 96*(1+H/L) := by
  let S := packetSupport s t u v ℓ
  have hvpos : 0 < v := Nat.pos_of_ne_zero fun he => by simp only [he, Nat.cast_zero, mul_zero] at hv; linarith
  have hvne : (v : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hvpos.ne'
  by_cases hS : S.Nonempty
  · obtain ⟨p₀, hp₀⟩ := hS
    let f (p : ℤ × ℤ) := p.1 - p₀.1
    have hinj : Set.InjOn f S := by
      intro p hp q hq he
      change p.1 - p₀.1 = q.1 - p₀.1 at he
      have hh : p.1 = q.1 := sub_left_inj.mp he
      have hp' := (mem_packetSupport.mp hp).2.2.2
      have hq' := (mem_packetSupport.mp hq).2.2.2
      rw [hh] at hp'
      exact Prod.ext hh (mul_left_cancel₀ hvne (sub_right_inj.mp (hp'.trans hq'.symm)))
    have hd (p : ℤ × ℤ) (hp : p ∈ S) : (v : ℤ) ∣ f p := by
      have hz : (v : ℤ) ∣ (u : ℤ)*f p := by
        have h := (mem_packetSupport.mp hp).2.2.2
        have h₀ := (mem_packetSupport.mp hp₀).2.2.2
        refine ⟨p.2-p₀.2, ?_⟩
        dsimp only [f]
        linear_combination h - h₀
      have hz' := Int.natAbs_dvd_natAbs.mpr hz
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at hz'
      apply Int.natAbs_dvd_natAbs.mp
      simpa only [Int.natAbs_natCast] using hc.symm.dvd_mul_left.mp hz'
    have hvH : 8*H ≤ (v : ℝ)*(1+32*H/L) := by
      have HH : 0 < H := by positivity
      have HL : 0 < L := by positivity
      have haux : 8*H ≤ (v : ℝ)*(32*H/L) := by
        rw [← mul_div_assoc]
        apply (le_div_iff₀ HL).2
        nlinarith only [mul_le_mul_of_nonneg_left hv (show 0 ≤ 8*H by positivity)]
      linarith only [haux, Nat.cast_nonneg (α := ℝ) v]
    have hsize (p : ℤ × ℤ) (hp : p ∈ S) : |(f p : ℝ)| ≤ (v : ℝ)*(1+32*H/L) := by
      rw [show (f p : ℝ) = (p.1 : ℝ) - (p₀.1 : ℝ) by simp [f]]
      have ht : |(p.1 : ℝ) - (p₀.1 : ℝ)| ≤ |(p.1 : ℝ)| + |(p₀.1 : ℝ)| := by
        simpa only [Real.norm_eq_abs] using norm_sub_le (p.1 : ℝ) (p₀.1 : ℝ)
      exact (show _ ≤ 8*H by
        linarith only [ht, hs _ (mem_packetSupport.mp hp).1, hs _ (mem_packetSupport.mp hp₀).1]).trans hvH
    have hcard := card_steps f hvpos (B := 1+32*H/L)
      (le_add_of_nonneg_right (by positivity)) hd hsize
    rw [card_image_of_injOn hinj] at hcard
    calc
      _ ≤ 3*(1+32*H/L) := hcard
      _ = 3+96*(H/L) := by ring
      _ ≤ 96+96*(H/L) := by gcongr; norm_num
      _ = _ := by ring
  · change (S.card : ℝ) ≤ _
    rw [not_nonempty_iff_eq_empty.mp hS, card_empty, Nat.cast_zero]
    positivity

private theorem card_image_frequency {ι : Type*} (S : Finset ι) (f : ι → ℤ) {H : ℝ}
    (hH : 1 ≤ H) (hf : ∀ i ∈ S, |(f i : ℝ)| ≤ 4*H) : ((S.image f).card : ℝ) ≤ 9*H := by
  let J := S.filter fun i => f i ≠ 0
  have hsub : S.image f ⊆ insert 0 (J.image f) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    by_cases h : f i = 0
    · simp [h]
    · exact mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨hi,h⟩))
  have hcard : ((S.image f).card : ℝ) ≤ ((J.image f).card : ℝ) + 1 := by
    exact_mod_cast (card_le_card hsub).trans (card_insert_le _ _)
  have hj := card_signed_bound (s := J) f (B := 4*H) (by positivity)
    (fun i hi => (mem_filter.mp hi).2) (fun i hi => hf i (mem_filter.mp hi).1)
  linarith only [hcard, hj, hH]

private theorem packetSupport_total {G L H T : ℝ} {V : Finset Triple} {s t : Finset ℤ}
    (ℓ : ℤ) (hG : 0 < G) (hL : 1 ≤ L) (hH : 1 ≤ H) (hT : 1 ≤ T)
    (tau : ∀ n : ℕ, (n : ℝ) ≤ 16*L*H → (n.divisors.card : ℝ) ≤ T)
    (hb : ∀ p ∈ V, TripleBox G L p)
    (hs : ∀ h ∈ s, |(h : ℝ)| ≤ 4*H) (ht : ∀ k ∈ t, |(k : ℝ)| ≤ 4*H) :
    (∑ p ∈ V, ((packetSupport s t p.2.1 p.2.2 ℓ).card : ℝ)) ≤ 72*G*H*L*T := by
  let I := V.sigma fun p => packetSupport s t p.2.1 p.2.2 ℓ
  let g (i : Σ _ : Triple, ℤ × ℤ) := i.1.1
  let u (i : Σ _ : Triple, ℤ × ℤ) := i.1.2.1
  let v (i : Σ _ : Triple, ℤ × ℤ) := i.1.2.2
  let h (i : Σ _ : Triple, ℤ × ℤ) := i.2.1
  let k (i : Σ _ : Triple, ℤ × ℤ) := i.2.2
  have hdata (i) (hi : i ∈ I) := mem_packetSupport.mp (mem_sigma.mp hi).2
  have hbox (i) (hi : i ∈ I) := hb i.1 (mem_sigma.mp hi).1
  have hgpos (i) (hi : i ∈ I) : 0 < g i := Nat.cast_pos.mp (hG.trans_le (hbox i hi).g₁)
  have hupos (i) (hi : i ∈ I) : 0 < u i := Nat.pos_of_ne_zero fun he => by
    have hu := (hbox i hi).u₁
    change i.1.2.1 = 0 at he
    simp only [he, Nat.cast_zero, mul_zero] at hu
    linarith
  have hvpos (i) (hi : i ∈ I) : 0 < v i := Nat.pos_of_ne_zero fun he => by
    have hv := (hbox i hi).v₁
    change i.1.2.2 = 0 at he
    simp only [he, Nat.cast_zero, mul_zero] at hv
    linarith
  calc
    _ = ∑ _i ∈ I, (1 : ℝ) := by simp [I]
    _ ≤ (2*G)*((4*L)*((9*H)*T)) := by
      apply by_image g _ (card_positive g (by positivity)
        (fun i hi => ⟨hgpos i hi, (hbox i hi).g₂⟩)) (by positivity)
      intro J hJI g₀ hg
      apply by_image u _ (card_positive u (by positivity)
        (fun i hi => ⟨hupos i (hJI hi), (hbox i (hJI hi)).u₂⟩)) (by positivity)
      intro K hKJ u₀ hu
      apply by_image h _ (card_image_frequency K h hH
        (fun i hi => hs _ (hdata i (hJI (hKJ hi))).1)) (by positivity)
      intro S hSK h₀ hh
      let D := (u₀ : ℤ)*h₀ - ℓ
      have hprod (i) (hi : i ∈ S) : D = (v i : ℤ)*k i := by
        have he := (hdata i (hJI (hKJ (hSK hi)))).2.2.2
        change (u i : ℤ)*h i - (v i : ℤ)*k i = ℓ at he
        rw [hu i (hSK hi), hh i hi] at he
        dsimp only [D]
        linarith only [he]
      have hCard : S.card = (S.image v).card := by
        symm
        apply card_image_of_injOn
        intro i hi j hj hv
        have hgi := (hg i (hKJ (hSK hi))).trans (hg j (hKJ (hSK hj))).symm
        have hui := (hu i (hSK hi)).trans (hu j (hSK hj)).symm
        have hhi := (hh i hi).trans (hh j hj).symm
        have hk : k i = k j := by
          have he := (hprod i hi).symm.trans (hprod j hj)
          rw [← hv] at he
          exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (hvpos i (hJI (hKJ (hSK hi)))).ne') he
        change i.1.1 = j.1.1 at hgi
        change i.1.2.1 = j.1.2.1 at hui
        change i.1.2.2 = j.1.2.2 at hv
        change i.2.1 = j.2.1 at hhi
        change i.2.2 = j.2.2 at hk
        exact Sigma.ext (Prod.ext hgi (Prod.ext hui hv)) (heq_of_eq (Prod.ext hhi hk))
      simp only [sum_const, nsmul_eq_mul, mul_one, hCard]
      by_cases hS : S.Nonempty
      · obtain ⟨i, hi⟩ := hS
        have hiI := hJI (hKJ (hSK hi))
        have hD : D ≠ 0 := (hprod i hi) ▸ mul_ne_zero
          (Nat.cast_ne_zero.mpr (hvpos i hiI).ne') (hdata i hiI).2.1
        apply (card_factors (s := S) v hD (fun j hj => ⟨k j, hprod j hj⟩)).trans
        apply tau
        rw [natAbs_cast, hprod i hi, Int.cast_mul, abs_mul, Int.cast_natCast, Nat.abs_cast]
        calc
          _ ≤ (4*L)*(4*H) := mul_le_mul (hbox i hiI).v₂ (ht _ (hdata i hiI).2.2.1)
            (abs_nonneg _) (by positivity)
          _ = _ := by ring
      · rw [not_nonempty_iff_eq_empty.mp hS, image_empty, card_empty, Nat.cast_zero]
        positivity
    _ = _ := by ring

theorem packet_square {G L H B T : ℝ} {V : Finset Triple} {s t : Finset ℤ} {φ ψ : ℝ → ℂ}
    (α β : ℝ) (ℓ : ℤ) (hG : 0 < G) (hL : 1 ≤ L) (hH : 1 ≤ H) (hB : 0 ≤ B) (hT : 1 ≤ T)
    (tau : ∀ n : ℕ, (n : ℝ) ≤ 16*L*H → (n.divisors.card : ℝ) ≤ T)
    (hb : ∀ p ∈ V, TripleBox G L p) (hc : ∀ p ∈ V, p.2.1.Coprime p.2.2)
    (hs : ∀ h ∈ s, |(h : ℝ)| ≤ 4*H) (ht : ∀ k ∈ t, |(k : ℝ)| ≤ 4*H)
    (hφ : ∀ h ∈ s, ‖φ (h/H)‖ ≤ B) (hψ : ∀ k ∈ t, ‖ψ (k/H)‖ ≤ B)
    (hzero : ψ 0 = 0) :
    (∑ p ∈ V, ‖Additive.packet s t p.2.1 p.2.2 H α β φ ψ ℓ‖^2) ≤
      100000*T*B^4*(G*H*L*(1+H/L)) := by
  let n (p : Triple) : ℝ := (packetSupport s t p.2.1 p.2.2 ℓ).card
  have hn (p : Triple) (hp : p ∈ V) : n p ≤ 96*(1+H/L) :=
    packetSupport_card hL hH (hb p hp).v₁ (hc p hp) hs
  have htot : (∑ p ∈ V, n p) ≤ 72*G*H*L*T := packetSupport_total ℓ hG hL hH hT tau hb hs ht
  calc
    _ ≤ ∑ p ∈ V, n p * (96*(1+H/L)*B^4) := by
      apply sum_le_sum
      intro p hp
      calc
        _ ≤ (n p * B^2)^2 := pow_le_pow_left₀ (norm_nonneg _) (packet_norm_le α β ℓ hB hφ hψ hzero) _
        _ = (n p)^2 * B^4 := by ring
        _ = n p * n p * B^4 := by rw [pow_two]
        _ ≤ _ := by
          rw [← mul_assoc]
          gcongr
          exact hn p hp
    _ = (∑ p ∈ V, n p) * (96*(1+H/L)*B^4) := by rw [Finset.sum_mul]
    _ ≤ (72*G*H*L*T) * (96*(1+H/L)*B^4) := mul_le_mul_of_nonneg_right htot (by positivity)
    _ = 6912*T*B^4*(G*H*L*(1+H/L)) := by ring
    _ ≤ _ := by gcongr; norm_num

end MaynardReduction.TripleSpectrum.Raised.Double

end PartDoublePacket

section PartDoubleOrdinary

open Finset Erdos287.DIMellin

namespace MaynardReduction.TripleSpectrum.Raised.Double

open MaynardReduction.TripleSpectrum.Raised.Additive

noncomputable def ordinaryBudget (G L H P B T : ℝ) : ℝ :=
  200000*T*B^4*(G*P*H*L*(1+H/L))

theorem ordinary_bound {a : ℕ} {G L H P D T B : ℝ} {V : Finset Triple}
    {s t : Finset ℤ} {φ ψ : ℝ → ℂ}
    (α β : ℝ) (b : Params a G L H P D T V) (hB : 0 ≤ B)
    (hs : ∀ h ∈ s, |(h : ℝ)| ≤ 4*H) (ht : ∀ k ∈ t, |(k : ℝ)| ≤ 4*H)
    (hφ : ∀ h ∈ s, ‖φ (h/H)‖ ≤ B) (hψ : ∀ k ∈ t, ‖ψ (k/H)‖ ≤ B)
    (hzero : ψ 0 = 0) :
    (∑ p ∈ V, ∑ n ∈ frequencyWindow (a*P),
      ‖polarColumn a s t p.2.1 p.2.2 H (a*P) α β φ ψ n‖^2) ≤ ordinaryBudget G L H P B T := by
  let Q := (frequencyWindow ((a : ℝ)*P)).filter fun n => a ∣ n
  let F (p : Triple) (n : ℕ) :=
    ‖polarColumn a s t p.2.1 p.2.2 H (a*P) α β φ ψ n‖^2
  let C := 100000*T*B^4*(G*H*L*(1+H/L))
  have hP := b.p_pos
  have ha : 0 < (a : ℝ) := Nat.cast_pos.mpr b.a_pos
  have hL := b.long
  have hT := b.t_one
  have hH := b.short
  have hG := b.g_pos
  have hQ : (Q.card : ℝ) ≤ 2*P := by
    have hinj : Set.InjOn (fun n : ℕ => n/a) Q := by
      intro n hn n' hn' he
      change n/a = n'/a at he
      have hd := Nat.mul_div_cancel' (mem_filter.mp hn).2
      have hd' := Nat.mul_div_cancel' (mem_filter.mp hn').2
      rw [← hd, ← hd', he]
    rw [← card_image_of_injOn hinj]
    apply card_positive (fun n => n/a) (by positivity)
    intro n hn
    obtain ⟨hw, hd⟩ := mem_filter.mp hn
    have hn' := frequencyWindow_pos hw
    refine ⟨Nat.div_pos (Nat.le_of_dvd hn' hd) b.a_pos, ?_⟩
    have hm : (a : ℝ)*((n/a : ℕ) : ℝ) = n := by exact_mod_cast Nat.mul_div_cancel' hd
    apply le_of_mul_le_mul_left _ ha
    calc
      _ = (n : ℝ) := hm
      _ ≤ 2*((a : ℝ)*P) := (frequencyWindow_bounds (by positivity) hw).2
      _ = _ := by ring
  have hsingle (n : ℕ) (hn : n ∈ Q) : (∑ p ∈ V, F p n) ≤ C := by
    have hd : a ∣ n := (mem_filter.mp hn).2
    calc
      _ ≤ ∑ p ∈ V, ‖packet s t p.2.1 p.2.2 H α β φ ψ ((n/a : ℕ) : ℤ)‖^2 := by
        apply sum_le_sum
        intro p _
        dsimp only [F]
        apply pow_le_pow_left₀ (norm_nonneg _)
        rw [polarColumn_of_dvd hd, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (χ_nonneg _)]
        exact mul_le_of_le_one_left (norm_nonneg _) (χ_le_one _)
      _ ≤ _ := packet_square α β ((n/a : ℕ) : ℤ) hG hL hH hB hT b.tau_left b.box b.cop
        hs ht hφ hψ hzero
  calc
    _ = ∑ p ∈ V, ∑ n ∈ Q, F p n := by
      apply sum_congr rfl
      intro p _
      rw [show Q = (frequencyWindow ((a : ℝ)*P)).filter (fun n => a ∣ n) by rfl, sum_filter]
      apply sum_congr rfl
      intro n _
      by_cases hd : a ∣ n
      · simp only [ite_eq_left hd, F]
      · simp only [ite_eq_right hd, polarColumn_of_not_dvd hd, norm_zero, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    _ = ∑ n ∈ Q, ∑ p ∈ V, F p n := Finset.sum_comm
    _ ≤ ∑ _n ∈ Q, C := Finset.sum_le_sum hsingle
    _ = (Q.card : ℝ)*C := by simp
    _ ≤ (2*P)*C := mul_le_mul_of_nonneg_right hQ (by dsimp only [C]; positivity)
    _ = _ := by dsimp only [C, ordinaryBudget]; ring

end MaynardReduction.TripleSpectrum.Raised.Double

end PartDoubleOrdinary

section PartDoubleGeometric

namespace MaynardReduction.TripleSpectrum.Raised.Double
open MaynardReduction.TripleSpectrum.Raised.Additive Finset
noncomputable section

def geomWeight (a : ℕ) (s t : Finset ℤ) (H P α β : ℝ)
    (φ ψ : ℝ → ℂ) (ξ : ℂ) (r : ℝ) (p : Triple) (d : ℕ) : ℝ :=
  sumWeight (denom p d) a s t p.2.1 p.2.2 H P α β φ ψ ξ r

def geomSum (V : Finset Triple) (a : ℕ) (s t : Finset ℤ) (H P Y α β : ℝ)
    (φ ψ : ℝ → ℂ) (ξ : ℂ) (r : ℝ) : ℝ :=
  ∑ p ∈ V, ∑ d ∈ dsAt a P Y p, geomWeight a s t H P α β φ ψ ξ r p d / denom p d

end
end MaynardReduction.TripleSpectrum.Raised.Double

end PartDoubleGeometric

section PartDoubleIntegral

namespace MaynardReduction.TripleSpectrum.Raised.Double
open MaynardReduction.TripleSpectrum.Raised.Additive Finset Erdos287.ClassicalDI Erdos287.ClassicalDI.Tests MeasureTheory
noncomputable section

def sourceIntegral (a : ℕ) (s t : Finset ℤ) (H P Y α β : ℝ)
    (φ ψ : ℝ → ℂ) (ξ : ℂ) (p : Triple) : ℝ :=
  ∫ r : ℝ, ‖densityFourierDensity r‖ * (∑ d ∈ divisorsAt (level p) (a*P) Y,
    sumWeight (level p*d) a s t p.2.1 p.2.2 H P α β φ ψ ξ r / ((level p*d:ℕ):ℝ))

def geometricBudget (G L H P D B T : ℝ) : ℝ :=
  10^22*T^5*(peakCost B)^2*(1+Real.log D)*(G*P*H*L*(1+H/L))

variable {a : ℕ} {G L H P D T Y α β A B : ℝ} {V : Finset Triple}
  {s t : Finset ℤ} {φ ψ : ℝ → ℂ}

theorem source_integral_bound (ξ : ℂ) (C : ℝ)
    (he : ∀ r : ℝ, geomSum V a s t H P Y α β φ ψ ξ r ≤ C*(scale A ξ r)^6) :
    (∑ p ∈ V, sourceIntegral a s t H P Y α β φ ψ ξ p) ≤
      C*((A+5)^6*polarTwistCost ξ^2*density6Cost) := by
  let f := fun (p : Triple) (r : ℝ) =>
    ‖densityFourierDensity r‖ * (∑ d ∈ dsAt a P Y p,
      geomWeight a s t H P α β φ ψ ξ r p d / denom p d)
  have hint (p : Triple) (_ : p ∈ V) : Integrable (f p) := by
    dsimp only [f]
    simp_rw [mul_sum,← mul_div_assoc]
    apply integrable_finsetSum
    intro d _
    exact (sumWeight_integrable (denom p d) a s t p.2.1 p.2.2 H P α β φ ψ ξ).div_const _
  have heq (p : Triple) : sourceIntegral a s t H P Y α β φ ψ ξ p =
      ∫ r : ℝ, f p r := by simp only [sourceIntegral,f,dsAt,geomWeight,denom_eq]
  simp_rw [heq]
  rw [← integral_finsetSum V hint, ← scaled_density_integral, ← integral_const_mul]
  apply integral_mono (integrable_finsetSum V hint) ((scaled_density_integrable A ξ).const_mul C)
  intro r
  dsimp only [f]
  rw [← mul_sum, mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (he r) (norm_nonneg _)

end
end MaynardReduction.TripleSpectrum.Raised.Double

end PartDoubleIntegral

section PartDoubleBudget

namespace MaynardReduction.TripleSpectrum.Raised.Double

open MaynardReduction.TripleSpectrum.Raised.Additive Erdos287.ClassicalDI

noncomputable section

def ordinaryCost (Y : ℝ) :=
  2*Real.exp 301200*(1+Real.log (2*Y))*10000000000000*257

def columnCost (B : ℝ) :=
  1 + 16*((1 + 2*Real.exp 301200*10000000000000*257) * 200000*B^4 +
    10^22*(peakCost B)^2*density6Cost)

def columnBudget (G L H P D A B T Y : ℝ) :=
  columnCost B * T^5*(1+Real.log (2*Y)+Real.log D)*(A+5)^6*(G*P*H*L*(1+H/L))

theorem columnCost_one (B : ℝ) : 1 ≤ columnCost B := by
  unfold columnCost
  exact le_add_of_nonneg_right (by positivity [density6Cost_nonneg])

theorem ordinaryCost_nonneg {Y : ℝ} (hy : 1 ≤ Y) : 0 ≤ ordinaryCost Y := by
  have hlog : 0 ≤ Real.log (2*Y) := Real.log_nonneg (by linarith)
  unfold ordinaryCost
  positivity

private theorem ordinary_coefficient_le (B : ℝ) : 200000*B^4 ≤ columnCost B := by
  let c := (1 + 2*Real.exp 301200*10000000000000*257)
  have hc : 1 ≤ c := le_add_of_nonneg_right (by positivity)
  have h₁ : 200000*B^4 ≤ c*200000*B^4 := by
    calc
      _ = 1*(200000*B^4) := by ring
      _ ≤ c*(200000*B^4) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := by ring
  have h₂ : 0 ≤ 10^22*(peakCost B)^2*density6Cost := by positivity [density6Cost_nonneg]
  have h₃ : 0 ≤ c*200000*B^4 := by positivity
  change _ ≤ 1 + 16*(c*200000*B^4 + 10^22*(peakCost B)^2*density6Cost)
  linarith only [h₁, h₂, h₃]

variable {a : ℕ} {G L H P D A B T Y : ℝ} {V : Finset Triple}

theorem ordinary_le_column (b : Params a G L H P D T V) (hA : 1 ≤ A) (hy : 1 ≤ Y) :
    ordinaryBudget G L H P B T ≤ columnBudget G L H P D A B T Y := by
  have hlogY : 0 ≤ Real.log (2*Y) := Real.log_nonneg (by linarith)
  have hlogD : 0 ≤ Real.log D := Real.log_nonneg b.d_one
  have hlogs : 1 ≤ 1+Real.log (2*Y)+Real.log D := by linarith
  have hA6 : 1 ≤ (A+5)^6 := one_le_pow₀ (by linarith)
  have hT : T ≤ T^5 := by simpa only [pow_one] using pow_le_pow_right₀ b.t_one (show 1 ≤ 5 by decide)
  have hG := b.g_pos
  have hP := b.p_pos
  have hH := b.short
  have hL := b.long
  have hcoef := ordinary_coefficient_le B
  have hcoef₀ : 0 ≤ columnCost B := zero_le_one.trans (columnCost_one B)
  have hT₀ : 0 ≤ T := zero_le_one.trans b.t_one
  calc
    _ = (200000*B^4)*T*1*1*(G*P*H*L*(1+H/L)) := by unfold ordinaryBudget; ring
    _ ≤ _ := by
      unfold columnBudget
      gcongr

theorem column_payment (b : Params a G L H P D T V) (hA : 1 ≤ A) (hy : 1 ≤ Y)
    (ξ : ℂ) (Z : ℝ) (hZ : 1 ≤ Z) :
    16 * (ordinaryCost Y * ordinaryBudget G L H P B T +
      (geometricBudget G L H P D B T * Z)*((A+5)^6*polarTwistCost ξ^2*density6Cost)) ≤
      polarTwistCost ξ^2 * (columnBudget G L H P D A B T Y * Z) := by
  let c := 2*Real.exp 301200*10000000000000*257
  let O := (1+c)*200000*B^4
  let S := 10^22*(peakCost B)^2*density6Cost
  let J := 1+Real.log (2*Y)+Real.log D
  let U := (A+5)^6
  let X := G*P*H*L*(1+H/L)
  let W := polarTwistCost ξ^2
  have hlogY : 0 ≤ Real.log (2*Y) := Real.log_nonneg (by linarith)
  have hlogD : 0 ≤ Real.log D := Real.log_nonneg b.d_one
  have hJ₁ : 1+Real.log (2*Y) ≤ J := le_add_of_nonneg_right hlogD
  have hJ₂ : 1+Real.log D ≤ J := by dsimp only [J]; linarith
  have hJ : 0 ≤ J := by dsimp only [J]; linarith
  have hU : 1 ≤ U := one_le_pow₀ (by linarith)
  have hW : 1 ≤ W := one_le_pow₀ (MaynardReduction.TripleSpectrum.Raised.one_le_twist ξ)
  have hT₅ : T ≤ T^5 := by simpa only [pow_one] using pow_le_pow_right₀ b.t_one (show 1 ≤ 5 by decide)
  have hT := b.t_one
  have hG := b.g_pos
  have hP := b.p_pos
  have hH := b.short
  have hL := b.long
  have hX : 0 ≤ X := by positivity
  have hS : 0 ≤ S := by positivity [density6Cost_nonneg]
  have hc : c*200000*B^4 ≤ O := by
    dsimp only [O]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by norm_num)) (by positivity)
  have hOrd : ordinaryCost Y * ordinaryBudget G L H P B T ≤ O*T^5*J*U*X*W*Z := by
    calc
      _ = (c*200000*B^4)*T*(1+Real.log (2*Y))*1*X*1*1 := by
        dsimp only [c, X, ordinaryCost, ordinaryBudget]
        ring
      _ ≤ _ := by gcongr
  have hGeo : (geometricBudget G L H P D B T * Z)*((A+5)^6*W*density6Cost) ≤
      S*T^5*J*U*X*W*Z := by
    calc
      _ = S*T^5*(1+Real.log D)*U*X*W*Z := by
        dsimp only [S, U, X, geometricBudget]
        ring
      _ ≤ _ := by gcongr
  calc
    _ ≤ 16*(O*T^5*J*U*X*W*Z + S*T^5*J*U*X*W*Z) :=
      mul_le_mul_of_nonneg_left (add_le_add hOrd hGeo) (by norm_num)
    _ = (16*(O+S))*(T^5*J*U*X*W*Z) := by ring
    _ ≤ (1+16*(O+S))*(T^5*J*U*X*W*Z) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)
    _ = _ := by dsimp only [O, S, c, J, U, X, W, columnBudget, columnCost]; ring

end

end MaynardReduction.TripleSpectrum.Raised.Double

end PartDoubleBudget

section PartDoubleFixed

open Erdos287 Erdos287.ClassicalDI
open Erdos287.ClassicalDI.IntervalMean (physicalBilinear)
open Erdos287.DIBilinear Erdos287.DIAverage Erdos287.DIMellin Erdos287.PairPrimeMoment
open Erdos287.SpectralProbe.ExchangeBudget
open scoped ComplexConjugate

namespace MaynardReduction.TripleSpectrum.Raised.Double
open MaynardReduction.TripleSpectrum.Raised.Additive Finset

noncomputable section

def polarSquare (a : ℕ) (s t : Finset ℤ) (p : Triple) (H P α β : ℝ)
    (φ ψ : ℝ → ℂ) : ℝ :=
  ∑ n ∈ frequencyWindow (a*P), ‖polarColumn a s t p.2.1 p.2.2 H (a*P) α β φ ψ n‖^2

end
end MaynardReduction.TripleSpectrum.Raised.Double
end PartDoubleFixed

-- PolarDoubleH and SingleLevelKloosterman with the short-column support.
namespace MaynardReduction.TripleSpectrum.Raised.PolarDoubleH

open Finset
open MaynardReduction.TripleSpectrum.Raised
open MaynardReduction.TripleSpectrum.Raised.Additive
open MaynardReduction.TripleSpectrum.Raised.Double
open Erdos287 Erdos287.ClassicalDI Erdos287.DIBilinear Erdos287.DIAverage
open Erdos287.DIMellin Erdos287.PairPrimeMoment Erdos287.SpectralProbe.ExchangeBudget
open scoped ComplexConjugate

noncomputable section

private theorem bound_pi_exp_H : 16 * (8 * Real.pi * Real.exp 10) ≤ 10 ^ 8 := by
  have he := pow_le_pow_left₀ (Real.exp_nonneg 1) Real.exp_one_lt_three.le 10
  norm_num [Real.exp_one_pow] at he
  calc
    _ ≤ (16 : ℝ) * (8 * 4 * 59049) := by
      have := Real.pi_lt_four.le
      gcongr
    _ ≤ _ := by norm_num

private theorem middle_ratio_H {a g d L H P : ℝ}
    (hg : 0 < g) (hd : 0 < d) (hL : 1 ≤ L) (hH : 1 ≤ H)
    (hP : 0 < P) (hp : P ≤ 16 * H * L) (ha : 0 ≤ a) (haH : a * H ≤ g * L) :
    a * P ^ 2 / (g * d * L) ≤ 16 * (P * H * L / d) := by
  have hag := (le_mul_of_one_le_right ha hH).trans haH
  have h : a * P ≤ 16 * g * H * L ^ 2 := by
    calc
      _ ≤ (g * L) * (16 * H * L) := by gcongr
      _ = _ := by ring
  field_simp
  linarith only [h]

private theorem last_ratio_H {a g d L H P : ℝ}
    (hg : 0 < g) (hd : 0 < d) (hL : 1 ≤ L) (hH : 1 ≤ H)
    (hP : 0 < P) (hp : P ≤ 16 * H * L) (hHL : H ≤ 8 * L)
    (_ha : 0 ≤ a) (haH : a * H ≤ g * L) :
    a * P ^ 2 * H ^ 2 / (g * d * L ^ 2) ≤ 128 * (P * H * L / d) := by
  have h : a * H * P ≤ 128 * g * L ^ 3 := by
    calc
      _ ≤ (g * L) * (16 * (8 * L) * L) := by
        apply mul_le_mul haH _ hP.le (by positivity)
        exact hp.trans (by gcongr)
      _ = _ := by ring
  field_simp
  linarith only [h]

theorem double_ratio_H {a g d L H P : ℝ}
    (hg : 0 < g) (hd : 0 < d) (hL : 1 ≤ L) (hH : 1 ≤ H)
    (hP : 0 < P) (hp : P ≤ 16 * H * L) (hHL : H ≤ 8 * L)
    (ha : 0 ≤ a) (haH : a * H ≤ g * L) (hdp : d ≤ 10 ^ 8 * P * H / L) :
    16 / (g * d * L ^ 2) * (P * H / L) ^ 2 *
        (g * d * (L ^ 2 / P) ^ 2 * (L / H) ^ 2 + a * L * (L / H) ^ 2 + a * L ^ 2) ≤
      2000000000 * (P * H * L) / d := by
  have hh : 0 < H := by positivity
  have h₁ : L ^ 2 ≤ 10 ^ 8 * (P * H * L / d) := by
    have h := (le_div_iff₀ (by positivity : 0 < L)).mp hdp
    field_simp
    nlinarith only [h, mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ L)]
  have h₂ := middle_ratio_H hg hd hL hH hP hp ha haH
  have h₃ := last_ratio_H hg hd hL hH hP hp hHL ha haH
  calc
    _ = 16 * (L ^ 2 + a * P ^ 2 / (g * d * L) + a * P ^ 2 * H ^ 2 / (g * d * L ^ 2)) := by
      field_simp
    _ ≤ 16 * (10 ^ 8 * (P * H * L / d) + 16 * (P * H * L / d) + 128 * (P * H * L / d)) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₁ h₂) h₃) (by norm_num)
    _ ≤ _ := by
      have h₀ : 0 ≤ P * H * L / d := by positivity
      calc
        _ = (16 * (10 ^ 8 + 16 + 128)) * (P * H * L / d) := by ring
        _ ≤ 2000000000 * (P * H * L / d) := by gcongr; norm_num
        _ = _ := by ring

def doubleBudgetH (G L H P D A K T : ℝ) : ℝ :=
  (10 : ℝ) ^ 22 * T ^ 5 * K * A ^ 4 * (1 + Real.log D) * (G * P * H * L)

theorem sum_double_H {a : ℕ} {G L H P D A K T : ℝ} {V : Finset Triple} {ds : Triple → Finset ℕ}
    (W : Triple → ℕ → ℝ)
    (hG : 0 < G) (hL : 1 ≤ L) (hH : 1 ≤ H) (hP : 0 < P) (hD : 1 ≤ D)
    (hT : 1 ≤ T) (hK : 0 ≤ K) (hHL : H ≤ 8 * L)
    (hp : P ≤ 16 * H * L) (haH : (a : ℝ) * H ≤ G * L)
    (hb : ∀ t ∈ V, TripleBox G L t)
    (hds : ∀ t ∈ V, ∀ d ∈ ds t, 0 < d ∧ (d : ℝ) ≤ D ∧ (d : ℝ) ≤ 10 ^ 8 * P * H / L)
    (hw : ∀ t ∈ V, ∀ d ∈ ds t, 0 ≤ W t d)
    (hs : ∀ g ∈ V.image Prod.fst, ∀ d ∈ dSlice V ds g,
      (∑ p ∈ pSlice V ds g d, W (g, p) d) ≤ doubleSliceBudget a (g * d) L H P A K T) :
    (∑ t ∈ V, ∑ d ∈ ds t, W t d / denom t d) ≤ doubleBudgetH G L H P D A K T := by
  let B := 6400000000 * T ^ 4 * K * A ^ 4 * (2000000000 * (P * H * L))
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hrow (g : ℕ) (hg : g ∈ V.image Prod.fst) (d : ℕ) (hd : d ∈ dSlice V ds g) :
      (∑ p ∈ pSlice V ds g d, W (g, p) d / denom (g, p) d) ≤ B / d := by
    obtain ⟨p, hp', hdp⟩ := mem_dSlice.mp hd
    have hgb : G ≤ (g : ℝ) := (hb _ hp').g₁
    obtain ⟨hd₁, _, hd₂⟩ := hds _ hp' d hdp
    have hgd : (a : ℝ) * H ≤ g * L := haH.trans (mul_le_mul_of_nonneg_right hgb (by positivity))
    have hratio := double_ratio_H (hG.trans_le hgb) (Nat.cast_pos.mpr hd₁)
      hL hH hP hp hHL (Nat.cast_nonneg _) hgd hd₂
    calc
      _ ≤ ∑ p ∈ pSlice V ds g d, 16 / ((g : ℝ) * d * L ^ 2) * W (g, p) d := by
        refine sum_le_sum fun q hq => ?_
        obtain ⟨hq, hqd⟩ := mem_pSlice.mp hq
        exact (hb _ hq).div_upper hG hL hd₁ (hw _ hq d hqd)
      _ ≤ 16 / ((g : ℝ) * d * L ^ 2) * doubleSliceBudget a (g * d) L H P A K T := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (hs g hg d hd) (by positivity)
      _ ≤ B / d := by
        unfold doubleSliceBudget B
        rw [Nat.cast_mul]
        convert mul_le_mul_of_nonneg_left hratio (by positivity : 0 ≤ 6400000000 * T ^ 4 * K * A ^ 4)
          using 1 <;> ring
  have hh := sum_slices (fun t d => W t d / denom t d) hG hD hB hb
    (fun t ht d hd => ⟨(hds t ht d hd).1, (hds t ht d hd).2.1⟩) hrow
  apply hh.trans
  have hlog := Real.log_nonneg hD
  have hT5 : T ^ 4 ≤ T ^ 5 := pow_le_pow_right₀ hT (by decide)
  calc
    _ = 25600000000000000000 * T ^ 4 * K * A ^ 4 * (1 + Real.log D) * (G * P * H * L) := by
      dsimp only [B]
      ring
    _ ≤ doubleBudgetH G L H P D A K T := by
      unfold doubleBudgetH
      gcongr
      norm_num

theorem support_double_H {a : ℕ} {G L H P D T Y : ℝ} {V : Finset Triple}
    (b : Params a G L H P D T V)
    (hy : (a : ℝ) * Y ≤ G * L * H) (hDH : 10 ^ 8 * P * H / L ≤ D)
    (p : Triple) (ht : p ∈ V) (d : ℕ) (hd : d ∈ dsAt a P Y p) :
    0 < d ∧ (d : ℝ) ≤ D ∧ (d : ℝ) ≤ 10 ^ 8 * P * H / L := by
  have hL := b.long
  have hG := b.g_pos
  have hP := b.p_pos
  have hH := b.short
  have hq : 0 < (level p : ℝ) := Nat.cast_pos.mpr (b.modulus_pos ht)
  obtain ⟨hd₁, hd₂⟩ := mem_divisorsAt.mp hd
  have hd_cap : (d : ℝ) ≤ 10 ^ 8 * P * H / L := by
    refine hd₂.trans ?_
    apply (div_le_div_iff₀ hq (by positivity : 0 < L)).mpr
    calc
      _ = (8 * Real.pi * Real.exp 10) * P * ((a : ℝ) * Y) * L := by ring
      _ ≤ (8 * Real.pi * Real.exp 10) * P * (G * L * H) * L := by gcongr
      _ = (8 * Real.pi * Real.exp 10) * P * H * (G * L ^ 2) := by ring
      _ ≤ (8 * Real.pi * Real.exp 10) * P * H * (16 * level p) :=
        mul_le_mul_of_nonneg_left (b.guv ht) (by positivity)
      _ = (16 * (8 * Real.pi * Real.exp 10)) * P * H * level p := by ring
      _ ≤ _ := by gcongr; exact bound_pi_exp_H
  exact ⟨hd₁, hd_cap.trans hDH, hd_cap⟩

theorem geom_double_H {a : ℕ} {G L H P D T Y α β A B : ℝ} {V : Finset Triple}
    {s t : Finset ℤ} {φ ψ : ℝ → ℂ}
    (b : Params a G L H P D T V)
    (hy : (a : ℝ) * Y ≤ G * L * H) (hDH : 10 ^ 8 * P * H / L ≤ D)
    (hHL : H ≤ 8 * L) (hPL : L ≤ 10 ^ 8 * P)
    (hA : 1 ≤ A) (hφ : ShortWeight s H α A B φ) (hψ : ShortWeight t H β A B ψ)
    (ξ : ℂ) (r : ℝ) :
    geomSum V a s t H P Y α β φ ψ ξ r ≤
      doubleBudgetH G L H P D (scale A ξ r) ((peakCost B * scale A ξ r) ^ 2) T := by
  refine sum_double_H (geomWeight a s t H P α β φ ψ ξ r) b.g_pos b.long b.short b.p_pos
    b.d_one b.t_one (sq_nonneg _) hHL b.width b.height b.box (support_double_H b hy hDH)
    (fun p _ d _ => sumWeight_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _ _) ?_
  intro g _ d hd
  obtain ⟨p, ht, hdp⟩ := mem_dSlice.mp hd
  obtain ⟨hd₁, hd₂, _⟩ := support_double_H b hy hDH _ ht d hdp
  have hG : G ≤ (g : ℝ) := (b.box _ ht).g₁
  have hg := b.g_pos.trans_le hG
  have hd₃ : (1 : ℝ) ≤ d := by exact_mod_cast hd₁
  have hgh : (a : ℝ) * H ≤ 8 * (g * d : ℕ) * L := by
    have hL := b.long
    have hgd : (g : ℝ) ≤ (g * d : ℕ) := by
      rw [Nat.cast_mul]
      exact le_mul_of_one_le_right hg.le hd₃
    apply b.height.trans
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  exact weighted_bound (fun p => denom (g, p) d) (pSlice V (dsAt a P Y) g d)
    (fun p => unitRange (denom (g, p) d))
    (fun p => unitWeight a s t p.1 p.2 H P α β φ ψ ξ r)
    b.a_pos (Nat.mul_pos (Nat.cast_pos.mp hg) hd₁) b.long b.short hHL b.p_pos b.width
    (scale_one hA ξ r) (sq_nonneg _) b.t_one hgh (b.tau_right ht hd₂)
    (fun q hq => b.admissible (mem_pSlice.mp hq).1 hd₁)
    (fun q hq z _ => unitWeight_peaks (b.to_box_scale (mem_pSlice.mp hq).1 hPL)
      hA hφ hψ ξ r z)

theorem source_double_H {a : ℕ} {G L H P D T Y α β A B : ℝ} {V : Finset Triple}
    {s t : Finset ℤ} {φ ψ : ℝ → ℂ}
    (b : Params a G L H P D T V)
    (hy : (a : ℝ) * Y ≤ G * L * H) (hDH : 10 ^ 8 * P * H / L ≤ D)
    (hHL : H ≤ 8 * L) (hPL : L ≤ 10 ^ 8 * P)
    (hA : 1 ≤ A) (hφ : ShortWeight s H α A B φ) (hψ : ShortWeight t H β A B ψ)
    (ξ : ℂ) :
    (∑ p ∈ V, sourceIntegral a s t H P Y α β φ ψ ξ p) ≤
      geometricBudget G L H P D B T *
        ((A + 5) ^ 6 * polarTwistCost ξ ^ 2 * density6Cost) := by
  apply source_integral_bound
  intro r
  apply (geom_double_H b hy hDH hHL hPL hA hφ hψ ξ r).trans
  unfold doubleBudgetH geometricBudget
  have hL := b.long
  have hG := b.g_pos
  have hH := b.short
  have hP := b.p_pos
  have hT := b.t_one
  have hl := Real.log_nonneg b.d_one
  have h1HL : (1 : ℝ) ≤ 1 + H / L := le_add_of_nonneg_right (by positivity)
  calc
    _ = (10 : ℝ) ^ 22 * T ^ 5 * (peakCost B) ^ 2 * (1 + Real.log D) * (G * P * H * L * 1) *
        scale A ξ r ^ 6 := by ring
    _ ≤ (10 : ℝ) ^ 22 * T ^ 5 * (peakCost B) ^ 2 * (1 + Real.log D) *
        (G * P * H * L * (1 + H / L)) * scale A ξ r ^ 6 := by gcongr

end
end MaynardReduction.TripleSpectrum.Raised.PolarDoubleH

namespace MaynardReduction.TripleSpectrum.Raised.SingleLevelKloosterman

open Finset MeasureTheory Set Filter
open MaynardReduction.TripleSpectrum.Raised MaynardReduction.TripleSpectrum.Raised.Additive MaynardReduction.TripleSpectrum.Raised.Double
open Erdos287 Erdos287.MaassPoincare Erdos287.KuznetsovRadial Erdos287.BesselTransform
open Erdos287.DoubleHeight
open Erdos287.SpectralResolution Erdos287.SpectralProbe Erdos287.SpectralProbe.ExchangeBudget
open Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound Erdos287.ClassicalDI.IntervalMean
open Erdos287.DIBilinear Erdos287.DIAverage Erdos287.DIMellin Erdos287.PairPrimeMoment
open MaynardReduction.TripleSpectrum.Raised.PolarDoubleH
open MaynardReduction.TripleSpectrum.Raised.RationalPhaseMass

open scoped Topology ComplexConjugate SchwartzMap FourierTransform ContDiff

noncomputable section

theorem polar_double_H_surfaceMass_twist {G L H P D T Y α β A B : ℝ} {a : ℕ} {V : Finset Triple}
    {s t : Finset ℤ} {φ ψ : ℝ → ℂ}
    (b : Params a G L H P D T V)
    (hY : 1 ≤ Y) (hy : (a : ℝ) * Y ≤ G * L * H) (hDH : 10 ^ 8 * P * H / L ≤ D)
    (hHL : H ≤ 8 * L) (hPL : L ≤ 10 ^ 8 * P)
    (hA : 1 ≤ A) (hφ : ShortWeight s H α A B φ) (hψ : ShortWeight t H β A B ψ)
    (hbφ : ∀ h ∈ s, ‖φ (h / H)‖ ≤ B) (hbψ : ∀ k ∈ t, ‖ψ (k / H)‖ ≤ B)
    (hzero : ψ 0 = 0) (ξ : ℂ) :
    (∑ p ∈ V.attach,
      IntervalMean.surfaceMass (b.modulus_pos p.property) Y
        (natCarrier (DIMellin.frequencyWindow ((a : ℝ) * P)))
        (fun n => conj (twistedColumn a s t p.val.2.1 p.val.2.2 H P α β φ ψ ξ 1 n))
        (natCarrier_nonzero _ (fun _ hn => frequencyWindow_pos hn))) ≤
      polarTwistCost ξ ^ 2 * columnBudget G L H P D A B T Y := by
  have hQ : 0 < (a : ℝ) * P := mul_pos (Nat.cast_pos.mpr b.a_pos) b.p_pos
  have hn := natCarrier_positive (DIMellin.frequencyWindow ((a : ℝ) * P))
    (fun _ hn => frequencyWindow_pos hn)
  have hl := natCarrier_length (DIMellin.frequencyWindow ((a : ℝ) * P))
    (fun _ hn => (frequencyWindow_bounds hQ.le hn).2)
  have hfixed (p : V) :
      IntervalMean.surfaceMass (b.modulus_pos p.property) Y
        (natCarrier (DIMellin.frequencyWindow ((a : ℝ) * P)))
        (fun n => conj (twistedColumn a s t p.val.2.1 p.val.2.2 H P α β φ ψ ξ 1 n))
        (natCarrier_nonzero _ (fun _ hn => frequencyWindow_pos hn)) ≤
      16 * (ordinaryCost Y * polarSquare a s t p.val H P α β φ ψ +
        sourceIntegral a s t H P Y α β φ ψ ξ p.val) := by
    let l : ℕ+ := ⟨level p.val, b.modulus_pos p.property⟩
    let tw := twistedColumn a s t p.val.2.1 p.val.2.2 H P α β φ ψ ξ 1
    have hc : coefficientMass (natCarrier (DIMellin.frequencyWindow ((a : ℝ) * P)))
        (fun n => conj (tw n)) = polarSquare a s t p.val H P α β φ ψ := by
      unfold coefficientMass polarSquare natCarrier
      rw [Finset.sum_image (fun _ _ _ _ h => Int.ofNat.inj h)]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [tw]
      unfold twistedColumn natCoefficient
      simp only [RCLike.norm_conj, norm_mul, geometricMellinPhase_norm, mul_one]
      rfl
    have hle := fixed_mass_le_physical hQ hY l
      (natCarrier (DIMellin.frequencyWindow ((a : ℝ) * P)))
      (fun n => conj (tw n)) hn hl
    rw [hc] at hle
    apply hle.trans
    simp only [Complex.conj_conj]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num)
    · have hm : 1 + (a : ℝ) * P / (l : ℕ) ≤ 257 := by
        have hh : (a : ℝ) * P / (l : ℕ) ≤ 256 := b.height_cap p.property
        linarith
      have hlog := Real.log_nonneg (show 1 ≤ 2 * Y by linarith)
      unfold ordinaryCost
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by positivity))
        (sum_nonneg fun _ _ => sq_nonneg _)
    · exact physical_bound b.a_pos s t p.val.2.1 p.val.2.2 H b.p_pos hY α β φ ψ ξ
        (show ‖(1 : ℂ)‖ = 1 by simp) l (natCarrier_nonzero _ (fun _ hn => frequencyWindow_pos hn))
  have ho : (∑ p ∈ V, polarSquare a s t p H P α β φ ψ) ≤ ordinaryBudget G L H P B T :=
    ordinary_bound α β b hφ.cap hφ.radius hψ.radius hbφ hbψ hzero
  have hgeom := source_double_H b hy hDH hHL hPL hA hφ hψ ξ
  apply le_trans (sum_le_sum fun p _ => hfixed p)
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_attach,
    sum_attach V (fun p => polarSquare a s t p H P α β φ ψ)]
  have hpay := column_payment (B := B) b hA hY ξ 1 le_rfl
  rw [mul_one, mul_one] at hpay
  refine le_trans ?_ hpay
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left ho (ordinaryCost_nonneg hY)) hgeom) (by norm_num)

end
end MaynardReduction.TripleSpectrum.Raised.SingleLevelKloosterman

-- Pull the twisted bound through an arbitrary bounded-fiber map to the variable levels.
-- Adapted from TripleRoughBFISpectralPart1.
namespace MaynardReduction.TripleSpectrum

open Finset Filter Complex MeasureTheory
open MaynardReduction.TripleSpectrum.Raised MaynardReduction.TripleSpectrum.Raised.Additive MaynardReduction.TripleSpectrum.Raised.Double
open MaynardReduction.TripleSpectrum.Raised.SingleLevelKloosterman
open Erdos287 Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound Erdos287.ClassicalDI.IntervalMean
open Erdos287.DIBilinear Erdos287.DIAverage Erdos287.DIMellin Erdos287.PairPrimeMoment Erdos287.DoubleHeight
open Erdos287.MaassPoincare Erdos287.KuznetsovRadial
open scoped BigOperators Topology Classical ComplexConjugate SchwartzMap FourierTransform

noncomputable section

lemma polar_surfaceMass_congr_mod_sp {N₁ N₂ : ℕ} (h : N₁ = N₂) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (Y : ℝ) (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) :
    IntervalMean.surfaceMass hN₁ Y I a hn0 = IntervalMean.surfaceMass hN₂ Y I a hn0 := by
  subst h; rfl

lemma polar_surfaceMass_congr_coeff_sp {N : ℕ} (hN : 0 < N) (Y : ℝ) (I : Finset ℤ)
    (a b : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) (hab : ∀ n ∈ I, a n = b n) :
    IntervalMean.surfaceMass hN Y I a hn0 = IntervalMean.surfaceMass hN Y I b hn0 := by
  have hvec : Erdos287.SpectralProbe.bandCoefficientVector hN (1 / 4) I (fun n => star (a n)) hn0 =
      Erdos287.SpectralProbe.bandCoefficientVector hN (1 / 4) I (fun n => star (b n)) hn0 := by
    unfold Erdos287.SpectralProbe.bandCoefficientVector
    exact Finset.sum_congr rfl fun n _ => by simp only [hab n.val n.property]
  unfold IntervalMean.surfaceMass
  rw [hvec]

theorem polar_double_H_m_twist_varS {ι : Type*} [DecidableEq ι]
    (Idx : Finset ι) {a : ℕ} (r₂ S : ι → ℕ)
    (hr₂ : ∀ i ∈ Idx, 0 < r₂ i) (hS : ∀ i ∈ Idx, 0 < S i)
    {G L H P_m D_p T Y_pol α β A_p B_p M_fib : ℝ}
    {V : Finset Triple} {s t : Finset ℤ} {φ ψ : ℝ → ℂ}
    (b : Params a G L H P_m D_p T V)
    (hY : 1 ≤ Y_pol) (hy : (a : ℝ) * Y_pol ≤ G * L * H) (hDH : 10 ^ 8 * P_m * H / L ≤ D_p)
    (hHL : H ≤ 8 * L) (hPL : L ≤ 10 ^ 8 * P_m)
    (hA : 1 ≤ A_p) (hφ : ShortWeight s H α A_p B_p φ) (hψ : ShortWeight t H β A_p B_p ψ)
    (hbφ : ∀ h ∈ s, ‖φ (h / H)‖ ≤ B_p) (hbψ : ∀ k ∈ t, ‖ψ (k / H)‖ ≤ B_p)
    (hzero : ψ 0 = 0)
    (π : ι → Triple) (hπ_mem : ∀ i ∈ Idx, π i ∈ V)
    (hπ_lev : ∀ i ∈ Idx, r₂ i * S i = level (π i))
    (hM_fib : 0 ≤ M_fib)
    (hfib_card : ∀ p ∈ V, ((Idx.filter (fun i => π i = p)).card : ℝ) ≤ M_fib) (τ : ℝ) :
    (∑ i ∈ Idx.attach,
      IntervalMean.surfaceMass (Nat.mul_pos (hr₂ i.val i.property) (hS i.val i.property)) Y_pol
        (natCarrier (DIMellin.frequencyWindow ((a : ℝ) * P_m)))
        (fun n => conj (natCoefficient (fun m =>
          polarColumn a s t (π i.val).2.1 (π i.val).2.2 H ((a : ℝ) * P_m) α β φ ψ m *
            geometricMellinPhase (τ / 2) ((m : ℝ) / ((a : ℝ) * P_m))) n))
        (natCarrier_nonzero _ (fun _ hn => frequencyWindow_pos hn))) ≤
      (1 + |τ|) ^ 6 * (M_fib * columnBudget G L H P_m D_p A_p B_p T Y_pol) := by
  have hpol := polar_double_H_surfaceMass_twist b hY hy hDH hHL hPL hA hφ hψ hbφ hbψ hzero
    (Complex.I * (τ : ℂ))
  have htwist_cost : polarTwistCost (Complex.I * (τ : ℂ)) ^ 2 = (1 + |τ|) ^ 6 := by
    unfold polarTwistCost; simp; ring
  let F : Triple → ℝ := fun p =>
    if hp : p ∈ V then
      IntervalMean.surfaceMass (b.modulus_pos hp) Y_pol
        (natCarrier (DIMellin.frequencyWindow ((a : ℝ) * P_m)))
        (fun n => conj (twistedColumn a s t p.2.1 p.2.2 H P_m α β φ ψ (Complex.I * (τ : ℂ)) 1 n))
        (natCarrier_nonzero _ (fun _ hn => frequencyWindow_pos hn))
    else 0
  have hF_nn : ∀ p : Triple, 0 ≤ F p := fun p => by
    dsimp only [F]; split_ifs with hp
    · exact IntervalMean.surfaceMass_nonneg (b.modulus_pos hp) (zero_le_one.trans hY) _ _ _
    · exact le_rfl
  have hpt : ∀ i : Idx,
      IntervalMean.surfaceMass (Nat.mul_pos (hr₂ i.val i.property) (hS i.val i.property)) Y_pol
        (natCarrier (DIMellin.frequencyWindow ((a : ℝ) * P_m)))
        (fun n => conj (natCoefficient (fun m =>
          polarColumn a s t (π i.val).2.1 (π i.val).2.2 H ((a : ℝ) * P_m) α β φ ψ m *
            geometricMellinPhase (τ / 2) ((m : ℝ) / ((a : ℝ) * P_m))) n))
        (natCarrier_nonzero _ (fun _ hn => frequencyWindow_pos hn)) =
      F (π i.val) := by
    intro i
    have hmem := hπ_mem i.val i.property
    dsimp only [F]; simp only [hmem, ↓reduceDIte]
    rw [polar_surfaceMass_congr_mod_sp (hπ_lev i.val i.property) _ (b.modulus_pos hmem)]
    exact polar_surfaceMass_congr_coeff_sp (b.modulus_pos hmem) Y_pol
      (natCarrier (DIMellin.frequencyWindow ((a : ℝ) * P_m))) _ _
      (natCarrier_nonzero _ (fun _ hn => frequencyWindow_pos hn))
      (fun n _ => by unfold twistedColumn; simp [mul_one])
  have hfib_sum : (∑ i ∈ Idx.attach, F (π i.val)) =
      ∑ p ∈ V, ((Idx.filter (fun i => π i = p)).card : ℝ) * F p := by
    rw [Finset.sum_attach Idx (fun i => F (π i))]
    rw [← Finset.sum_fiberwise_of_maps_to hπ_mem (fun i => F (π i))]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2]),
      Finset.sum_const, nsmul_eq_mul]
  calc (∑ i ∈ Idx.attach, _)
      = ∑ i ∈ Idx.attach, F (π i.val) := Finset.sum_congr rfl fun i _ => hpt i
    _ = ∑ p ∈ V, ((Idx.filter (fun i => π i = p)).card : ℝ) * F p := hfib_sum
    _ ≤ ∑ p ∈ V, M_fib * F p := Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (hfib_card p hp) (hF_nn p)
    _ = M_fib * ∑ p ∈ V.attach,
          IntervalMean.surfaceMass (b.modulus_pos p.property) Y_pol
            (natCarrier (DIMellin.frequencyWindow ((a : ℝ) * P_m)))
            (fun n => conj (twistedColumn a s t p.val.2.1 p.val.2.2 H P_m α β φ ψ (Complex.I * (τ : ℂ)) 1 n))
            (natCarrier_nonzero _ (fun _ hn => frequencyWindow_pos hn)) := by
        rw [← Finset.mul_sum, ← Finset.sum_attach V F]
        congr 1; refine Finset.sum_congr rfl fun p _ => by dsimp only [F]; simp only [p.property, ↓reduceDIte]
    _ ≤ M_fib * (polarTwistCost (Complex.I * (τ : ℂ)) ^ 2 *
          columnBudget G L H P_m D_p A_p B_p T Y_pol) :=
        mul_le_mul_of_nonneg_left hpol hM_fib
    _ = (1 + |τ|) ^ 6 * (M_fib * columnBudget G L H P_m D_p A_p B_p T Y_pol) := by
        rw [htwist_cost]; ring

-- The actual two-sided off-diagonal packet. The central term is deliberately absent.
def poleWeight (a H u v : ℕ) (P ω : ℝ) (n : ℕ) : ℂ :=
  polarColumn a (positiveFreq H) (positiveFreq H) u v H
    ((a : ℝ) * P) ω (-ω) positiveBand positiveBand n

theorem signed_packets {H u v a J : ℕ} {L : ℝ} (ha : 0 < a)
    (hu : (u : ℝ) ≤ 4 * L) (hv : (v : ℝ) ≤ 4 * L)
    (hJ : 16 * (H : ℝ) * L ≤ ((3 : ℝ) / 2) ^ J) (ω : ℝ) (F : ℤ → ℂ) :
    (∑ h ∈ positiveFreq H, ∑ k ∈ positiveFreq H,
      if step u v h k = 0 then 0 else
        positiveFreqWeight H ω h * conj (positiveFreqWeight H ω k) * F ((a : ℤ) * step u v h k)) =
    (∑ j ∈ activeScales H L J, ∑ n ∈ DIMellin.frequencyWindow ((a : ℝ) * bandScale j),
      poleWeight a H u v (bandScale j) ω n * F n) +
    (∑ j ∈ activeScales H L J, ∑ n ∈ DIMellin.frequencyWindow ((a : ℝ) * bandScale j),
      poleWeight a H v u (bandScale j) (-ω) n * F (-(n : ℤ))) := by
  unfold poleWeight
  rw [← positive_to_polar (v := v) ha hu hJ ω F,
    ← positive_to_polar (v := u) ha hv hJ (-ω) (fun m => F (-m))]
  conv_rhs =>
    arg 2
    rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h hh => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  have he : step v u k h = -step u v h k := by unfold step; ring
  have hh' : positiveFreqWeight H (-ω) h = conj (positiveFreqWeight H ω h) := by
    rw [positiveFreqWeight_eq (-ω) hh, conj_positiveFreqWeight_eq ω hh]
  have hk' : positiveFreqWeight H (-ω) k = conj (positiveFreqWeight H ω k) := by
    rw [positiveFreqWeight_eq (-ω) hk, conj_positiveFreqWeight_eq ω hk]
  rw [he, hh', hk', starRingEnd_self_apply]
  have hmul : -((a : ℤ) * -step u v h k) = (a : ℤ) * step u v h k := by ring
  rcases lt_trichotomy (step u v h k) 0 with h₁ | h₁ | h₁
  · rw [ite_eq_right h₁.ne, ite_eq_right (not_lt.mpr h₁.le), ite_eq_left (neg_pos.mpr h₁), zero_add,
      hmul, mul_comm (conj (positiveFreqWeight H ω k)) (positiveFreqWeight H ω h)]
  · simp [h₁]
  · rw [ite_eq_right h₁.ne', ite_eq_left h₁, ite_eq_right (not_lt.mpr (neg_nonpos.mpr h₁.le)), add_zero]

def orient (a m : ℤ) : ℤ := if 0 ≤ a then m else -m

theorem crt_signed_packets {H e₁ e₂ n₁ n₂ J : ℕ} {L : ℝ} {a : ℤ} (ha : a ≠ 0)
    (hu : (TripleCRT.leftIndex e₁ e₂ n₁ n₂ : ℝ) ≤ 4 * L)
    (hv : (TripleCRT.rightIndex e₁ e₂ n₁ n₂ : ℝ) ≤ 4 * L)
    (hJ : 16 * (H : ℝ) * L ≤ ((3 : ℝ) / 2) ^ J) (ω : ℝ) (F : ℤ → ℂ) :
    let u := TripleCRT.leftIndex e₁ e₂ n₁ n₂
    let v := TripleCRT.rightIndex e₁ e₂ n₁ n₂
    (∑ h ∈ positiveFreq H, ∑ k ∈ positiveFreq H,
      if TripleCRT.freq a h k e₁ e₂ n₁ n₂ = 0 then 0 else
        positiveFreqWeight H ω h * conj (positiveFreqWeight H ω k) *
          F (TripleCRT.freq a h k e₁ e₂ n₁ n₂)) =
    (∑ j ∈ activeScales H L J, ∑ n ∈ DIMellin.frequencyWindow ((a.natAbs : ℝ) * bandScale j),
      poleWeight a.natAbs H u v (bandScale j) ω n * F (orient a n)) +
    (∑ j ∈ activeScales H L J, ∑ n ∈ DIMellin.frequencyWindow ((a.natAbs : ℝ) * bandScale j),
      poleWeight a.natAbs H v u (bandScale j) (-ω) n * F (orient a (-(n : ℤ)))) := by
  intro u v
  refine Eq.trans ?_ (signed_packets (Int.natAbs_pos.mpr ha) hu hv hJ ω (fun m => F (orient a m)))
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun k _ => ?_
  have hm : TripleCRT.freq a h k e₁ e₂ n₁ n₂ = a * step u v h k := by
    dsimp only [TripleCRT.freq, step, u, v]
    ring
  have hs : orient a ((a.natAbs : ℤ) * step u v h k) = a * step u v h k := by
    unfold orient
    split_ifs with hsign
    · rw [Int.natAbs_of_nonneg hsign]
    · rw [← Int.natAbs_neg a, Int.natAbs_of_nonneg (by omega : 0 ≤ -a), neg_mul, neg_neg]
  dsimp only [u, v] at hm hs
  simp only [hm, mul_eq_zero, or_iff_right ha, hs]

-- The modulus, shift and two primitive directions are computed from one private CRT label.
structure CRTLabel where
  k : ℕ
  e₁ : ℕ
  e₂ : ℕ
  n₁ : ℕ
  n₂ : ℕ
  S : ℕ

namespace CRTLabel

def B (x : CRTLabel) := TripleCRT.block x.k x.e₁ x.e₂
def μ (x : CRTLabel) := TripleCRT.shiftOf x.k x.e₁ x.e₂ x.n₁ x.n₂
def r₂ (x : CRTLabel) := TripleCRT.tower x.e₁ x.e₂ x.n₁ x.n₂
def u (x : CRTLabel) := TripleCRT.leftIndex x.e₁ x.e₂ x.n₁ x.n₂
def v (x : CRTLabel) := TripleCRT.rightIndex x.e₁ x.e₂ x.n₁ x.n₂

def project (x : CRTLabel) (forward : Bool) : Triple :=
  (x.S * Nat.gcd x.n₁ x.n₂, if forward then x.u else x.v, if forward then x.v else x.u)

structure Valid (x : CRTLabel) : Prop where
  crt : TripleCRT.Compatible x.k x.e₁ x.e₂ x.n₁ x.n₂
  n₁_pos : 0 < x.n₁
  n₂_pos : 0 < x.n₂
  unequal : x.n₁ ≠ x.n₂
  S_pos : 0 < x.S
  cop : x.r₂.Coprime x.S

private lemma lcm_decompose {m : ℕ} (hm : 0 < m) (n : ℕ) :
    Nat.lcm m n = Nat.gcd m n * (m / Nat.gcd m n) * (n / Nat.gcd m n) := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left n hm)
  calc
    _ = m * n := Nat.gcd_mul_lcm m n
    _ = (Nat.gcd m n * (m / Nat.gcd m n)) * (Nat.gcd m n * (n / Nat.gcd m n)) := by
      rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left m n), Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)]
    _ = _ := by ring

theorem Valid.level_eq {x : CRTLabel} (h : x.Valid) (forward : Bool) :
    x.r₂ * x.S = level (x.project forward) := by
  unfold r₂ TripleCRT.tower
  rw [lcm_decompose h.n₁_pos x.n₂]
  cases forward <;> simp only [project, level, u, v, TripleCRT.leftIndex, TripleCRT.rightIndex,
    Bool.false_eq_true, ↓reduceIte] <;> ring

theorem Valid.project_coprime {x : CRTLabel} (h : x.Valid) (forward : Bool) :
    (x.project forward).2.1.Coprime (x.project forward).2.2 := by
  have he := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left x.e₂ h.crt.h₁)
  have hn := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left x.n₂ h.n₁_pos)
  have h₁ := (h.crt.u₁.coprime_mul_left_right.coprime_div_right
    (Nat.gcd_dvd_left x.e₁ x.e₂)).symm.coprime_div_right (Nat.gcd_dvd_left x.n₁ x.n₂)
  have h₂ := (h.crt.u₂.coprime_mul_left_right.coprime_div_right
    (Nat.gcd_dvd_right x.e₁ x.e₂)).symm.coprime_div_right (Nat.gcd_dvd_right x.n₁ x.n₂)
  have hc : x.u.Coprime x.v :=
    ((he.mul_right h₁).symm.mul_right (h₂.symm.mul_right hn.symm).symm).symm
  cases forward
  · exact hc.symm
  · exact hc

theorem Valid.one_lt_and_scale {x : CRTLabel} (h : x.Valid) :
    1 < x.r₂ ∧ x.B ≤ x.r₂ * x.S := by
  have hℓ := Nat.lcm_pos h.n₁_pos h.n₂_pos
  have hn₁ : x.n₁ ≤ Nat.lcm x.n₁ x.n₂ := Nat.le_of_dvd hℓ (Nat.dvd_lcm_left _ _)
  have hn₂ : x.n₂ ≤ Nat.lcm x.n₁ x.n₂ := Nat.le_of_dvd hℓ (Nat.dvd_lcm_right _ _)
  have hle : x.k * Nat.gcd x.e₁ x.e₂ ≤ Nat.lcm x.n₁ x.n₂ := by
    rcases lt_or_gt_of_ne h.unequal with hlt | hlt
    · exact ((Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) h.crt.same.dvd').trans
        (Nat.sub_le _ _)).trans hn₂
    · exact ((Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) h.crt.same.symm.dvd').trans
        (Nat.sub_le _ _)).trans hn₁
  have hleft : 0 < x.e₁ / Nat.gcd x.e₁ x.e₂ := Nat.div_pos
    (Nat.le_of_dvd h.crt.h₁ (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ h.crt.h₁)
  have hright : 0 < x.e₂ / Nat.gcd x.e₁ x.e₂ := Nat.div_pos
    (Nat.le_of_dvd h.crt.h₂ (Nat.gcd_dvd_right _ _)) (Nat.gcd_pos_of_pos_left _ h.crt.h₁)
  have hlgt : 1 < Nat.lcm x.n₁ x.n₂ := by
    have hpos1 := h.n₁_pos
    have hpos2 := h.n₂_pos
    have hne := h.unequal
    omega
  constructor
  · exact (hlgt.trans_le (Nat.le_mul_of_pos_right _ hleft)).trans_le (Nat.le_mul_of_pos_right _ hright)
  · refine le_trans ?_ (Nat.le_mul_of_pos_right x.r₂ h.S_pos)
    unfold B TripleCRT.block r₂ TripleCRT.tower
    rw [lcm_decompose h.crt.h₁ x.e₂, ← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hle)

end CRTLabel

def polarEnvelope (G L H D : ℝ) : ℝ :=
  ((max 1 ((Finset.Icc 0 ⌊2048 * G ^ 2 * D ^ 2 * L ^ 4 + 16 * L * H⌋₊).sup
    (fun m : ℕ => m.divisors.card)) : ℕ) : ℝ)

set_option maxHeartbeats 800000 in
theorem polarEnvelope_one (G L H D : ℝ) : 1 ≤ polarEnvelope G L H D := by
  unfold polarEnvelope
  exact (Nat.cast_one (R := ℝ)).symm.le.trans (Nat.cast_le.mpr (le_max_left _ _))

theorem polarEnvelope_ge (G L H D : ℝ) (n : ℕ)
    (hn : (n : ℝ) ≤ 2048 * G ^ 2 * D ^ 2 * L ^ 4 + 16 * L * H) :
    (n.divisors.card : ℝ) ≤ polarEnvelope G L H D := by
  have hmem : n ∈ Finset.Icc 0 ⌊2048 * G ^ 2 * D ^ 2 * L ^ 4 + 16 * L * H⌋₊ :=
    Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.le_floor hn⟩
  unfold polarEnvelope
  exact Nat.cast_le.mpr ((Finset.le_sup (f := fun m : ℕ => m.divisors.card) hmem).trans
    (le_max_right _ _))

def poleMultiplicity {ι : Type*} (Idx : Finset ι) (π : ι → Triple) : ℝ :=
  (((Idx.image π).sup fun p => (Idx.filter fun i => π i = p).card : ℕ) : ℝ)

theorem poleMultiplicity_nonneg {ι : Type*} (Idx : Finset ι) (π : ι → Triple) :
    0 ≤ poleMultiplicity Idx π := Nat.cast_nonneg _

theorem poleMultiplicity_ge {ι : Type*} (Idx : Finset ι) (π : ι → Triple)
    (p : Triple) (hp : p ∈ Idx.image π) :
    ((Idx.filter fun i => π i = p).card : ℝ) ≤ poleMultiplicity Idx π :=
  Nat.cast_le.mpr (Finset.le_sup (f := fun q => (Idx.filter fun i => π i = q).card) hp)

theorem projected_energy {ι : Type*} [DecidableEq ι] (Idx : Finset ι) (π : ι → Triple)
    {a H : ℕ} {G L P D T Y A ω : ℝ} (b : Params a G L H P D T (Idx.image π))
    (hH : 1 ≤ H) (hY : 1 ≤ Y) (hA : 1 ≤ A) (hω : |ω| * (H : ℝ) ≤ A) :
    (∑ i ∈ Idx, ∑ n ∈ DIMellin.frequencyWindow ((a : ℝ) * P),
      ‖poleWeight a H (π i).2.1 (π i).2.2 P ω n‖ ^ 2) ≤
      poleMultiplicity Idx π * columnBudget G L H P D A positiveBudget T Y := by
  let F := fun p : Triple => polarSquare a (positiveFreq H) (positiveFreq H) p H P ω (-ω)
    positiveBand positiveBand
  have hF (p : Triple) : 0 ≤ F p := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hmem : ∀ i ∈ Idx, π i ∈ Idx.image π := fun i hi => Finset.mem_image_of_mem π hi
  have hf : (∑ i ∈ Idx, F (π i)) =
      ∑ p ∈ Idx.image π, ((Idx.filter (fun i => π i = p)).card : ℝ) * F p := by
    rw [← Finset.sum_fiberwise_of_maps_to hmem (fun i => F (π i))]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2]),
      Finset.sum_const, nsmul_eq_mul]
  obtain ⟨hφ, hψ⟩ := positiveBand_shorts hH hω
  have ho : (∑ p ∈ Idx.image π, F p) ≤ ordinaryBudget G L H P positiveBudget T :=
    ordinary_bound ω (-ω) b hφ.cap hφ.radius hψ.radius (fun _ _ => positiveBand_size _)
      (fun _ _ => positiveBand_size _) positiveBand_zero
  change (∑ i ∈ Idx, F (π i)) ≤ _
  rw [hf]
  calc
    _ ≤ ∑ p ∈ Idx.image π, poleMultiplicity Idx π * F p :=
      Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (poleMultiplicity_ge Idx π p hp) (hF p)
    _ = poleMultiplicity Idx π * ∑ p ∈ Idx.image π, F p := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (ho.trans (ordinary_le_column b hA hY))
      (poleMultiplicity_nonneg Idx π)

-- Simultaneously raise both columns. The three analytic inputs are discharged:
-- the two twisted surface masses and the ordinary energy of the polar packet.
-- The parameters are explicit finite bounds and size inequalities only.
set_option maxHeartbeats 2800000 in
set_option maxRecDepth 8192 in
theorem stageB_crt_polar {ι : Type*} [DecidableEq ι]
    (Idx : Finset ι) (σ_pos ρ_pos forward : Bool) (label : ι → CRTLabel)
    (hvalid : ∀ i ∈ Idx, (label i).Valid) (w_lbl : ι → ℂ)
    {a H : ℕ} {G L P_m D_p Z A ω : ℝ}
    (ha : 0 < a) (hH : 1 ≤ H) (hG : 0 < G) (hL : 1 ≤ L) (hPm : 0 < P_m) (hDp : 1 ≤ D_p)
    (hsmall : 8 * (a : ℝ) ≤ G * L) (hheight : (a : ℝ) * H ≤ G * L)
    (hwidth : P_m ≤ 16 * (H : ℝ) * L) (hdiv : 10 ^ 8 * (a : ℝ) * P_m / L ≤ D_p)
    (hbox : ∀ i ∈ Idx, TripleBox G L ((label i).project forward))
    (hZ : 1 ≤ Z) (hboost : (a : ℝ) * Z ≤ G * L * H)
    (hDH : 10 ^ 8 * P_m * H / L ≤ D_p) (hHL : (H : ℝ) ≤ 8 * L) (hPL : L ≤ 10 ^ 8 * P_m)
    (hA : 1 ≤ A) (hω : |ω| * (H : ℝ) ≤ A)
    {C D P B_min M_w C_scale Y_max cost M_lev : ℝ}
    (hC : 0 < C) (hD : 0 < D) (hP : 1 ≤ P)
    (hB_min : 0 < B_min) (hM_w : 0 ≤ M_w)
    (hC_scale : 0 ≤ C_scale) (hY_max : 1 ≤ Y_max) (hcost : 1 ≤ cost) (hM_lev : 0 < M_lev)
    (hB_lo : ∀ i ∈ Idx, B_min ≤ ((label i).B : ℝ))
    (hw_hi : ∀ i ∈ Idx, ‖w_lbl i‖ ≤ M_w)
    (hY_lo : ∀ i ∈ Idx, 100 * Real.exp 6 ≤ spectralHeight (label i).r₂ (label i).S
      (C / ((label i).S : ℝ)) P ((a : ℝ) * P_m))
    (hY_hi : ∀ i ∈ Idx, spectralHeight (label i).r₂ (label i).S
      (C / ((label i).S : ℝ)) P ((a : ℝ) * P_m) ≤ Y_max)
    (hmod_lo : ∀ i ∈ Idx, M_lev ≤ (((label i).r₂ * (label i).S : ℕ) : ℝ))
    (hC_hi : ∀ i ∈ Idx, Real.sqrt ((label i).r₂ : ℝ) * ((label i).S : ℝ) *
      (C / ((label i).S : ℝ)) ≤ C_scale)
    (hscale : ∀ i ∈ Idx, spectralHeight (label i).r₂ (label i).S
      (C / ((label i).S : ℝ)) P ((a : ℝ) * P_m) ^ 2 ≤
      cost ^ 4 * (((((label i).r₂ * (label i).S : ℕ) : ℝ) / ((label i).B : ℝ)) * Z)) :
    let π := fun i => (label i).project forward
    let Q := (a : ℝ) * P_m
    let T := polarEnvelope G L H D_p
    let E_A := (Idx.card : ℝ) * ((DIMellin.frequencyWindow P).card : ℝ)
    let M_A := ∑ i ∈ Idx, raisedBudget ((label i).r₂ * (label i).S) (label i).B P C D
    let E_B := poleMultiplicity Idx π * columnBudget G L H P_m D_p A positiveBudget T Z
    ‖∑ i ∈ Idx, w_lbl i * stageBSlicedSum σ_pos ρ_pos (label i).S C D P Q
      (label i).B (label i).μ (label i).r₂ (poleWeight a H (π i).2.1 (π i).2.2 P_m ω)‖ ≤
      (40 * M_w * D / (B_min * C)) *
        ((10 ^ 20 * fixedSourceConstant ^ 8 * Real.exp 200) * C_scale * (1 + Real.log (2 * Y_max)) *
          (Real.sqrt ((1 + P / M_lev) * E_A) * Real.sqrt ((1 + Q / M_lev) * E_B) +
           cost * Real.sqrt (Real.exp 301000 * (1 + P / M_lev) * E_A + M_A) *
               Real.sqrt (Real.exp 301000 * (1 + Q / M_lev) * E_B + E_B))) := by
  intro π Q T E_A M_A E_B
  let S := fun i => (label i).S
  let B := fun i => (label i).B
  let μ := fun i => (label i).μ
  let r₂ := fun i => (label i).r₂
  let g_m := fun i => poleWeight a H (π i).2.1 (π i).2.2 P_m ω
  have hπ : ∀ i ∈ Idx, π i ∈ Idx.image π := fun i hi => Finset.mem_image_of_mem π hi
  have hπlev : ∀ i ∈ Idx, r₂ i * S i = level (π i) := fun i hi =>
    (hvalid i hi).level_eq forward
  have hparams : Params a G L H P_m D_p T (Idx.image π) := by
    refine ⟨ha, hG, hL, by exact_mod_cast hH, hPm, hDp, polarEnvelope_one G L H D_p,
      hsmall, hheight, hwidth, hdiv, polarEnvelope_ge G L H D_p, ?_, ?_⟩
    · intro p hp
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
      exact hbox i hi
    · intro p hp
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
      exact (hvalid i hi).project_coprime forward
  have hS : ∀ i ∈ Idx, 0 < S i := fun i hi => (hvalid i hi).S_pos
  have hcop : ∀ i ∈ Idx, (r₂ i).Coprime (S i) := fun i hi => (hvalid i hi).cop
  have hr₂ : ∀ i ∈ Idx, 1 < r₂ i := fun i hi => (hvalid i hi).one_lt_and_scale.1
  have hr : ∀ i ∈ Idx, 0 < r₂ i := fun i hi => zero_lt_one.trans (hr₂ i hi)
  have hBN : ∀ i ∈ Idx, B i ≤ r₂ i * S i := fun i hi => (hvalid i hi).one_lt_and_scale.2
  have hμ : ∀ i ∈ Idx, μ i < B i := fun i hi => (TripleCRT.shift_bounds (hvalid i hi).crt).1
  have hB : ∀ i ∈ Idx, 0 < B i := fun i hi => (Nat.zero_le _).trans_lt (hμ i hi)
  have hμq : ∀ i ∈ Idx, Nat.Coprime (μ i) (B i / Nat.gcd (B i) (r₂ i * S i)) := fun i hi =>
    (TripleCRT.shift_bounds (hvalid i hi).crt).2.coprime_div_right (Nat.gcd_dvd_left _ _)
  have hQ : 0 < Q := mul_pos (Nat.cast_pos.mpr ha) hPm
  have hEB : (∑ i ∈ Idx, ∑ n ∈ DIMellin.frequencyWindow Q, ‖g_m i n‖ ^ 2) ≤ E_B :=
    projected_energy Idx π hparams hH hZ hA hω
  have hB₀ : 0 ≤ E_B :=
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hEB
  have hA₀ : 0 ≤ E_A := by dsimp only [E_A]; positivity
  have hMA₀ : 0 ≤ M_A := by
    dsimp only [M_A]
    refine Finset.sum_nonneg fun i hi => ?_
    have hZ₁ : 1 ≤ (((label i).r₂ * (label i).S : ℕ) : ℝ) / ((label i).B : ℝ) :=
      (one_le_div (Nat.cast_pos.mpr (hB i hi))).mpr (Nat.cast_le.mpr (hBN i hi))
    have hl : 0 ≤ Real.log (2 * ((((label i).r₂ * (label i).S : ℕ) : ℝ) / ((label i).B : ℝ))) :=
      Real.log_nonneg (by linarith only [hZ₁])
    have hd6 := density6Cost_nonneg
    dsimp only [raisedBudget]
    positivity
  obtain ⟨hφ, hψ⟩ := positiveBand_shorts hH hω
  have hright := polar_double_H_m_twist_varS Idx r₂ S hr hS hparams hZ hboost hDH hHL hPL
    hA hφ hψ (fun _ _ => positiveBand_size _) (fun _ _ => positiveBand_size _) positiveBand_zero
    π hπ hπlev (poleMultiplicity_nonneg Idx π) (poleMultiplicity_ge Idx π)
  refine stageB_family_spectral_bound_varS Idx σ_pos ρ_pos S B μ r₂ hS hB hr₂ hcop w_lbl g_m
    hC hD (zero_lt_one.trans_le hP) hQ hB_min hM_w hC_scale hY_max hcost hM_lev hA₀ hB₀ hMA₀ hB₀
    hB_lo hw_hi (fun i => ((r₂ i * S i : ℕ) : ℝ) / (B i : ℝ)) (fun _ => Z)
    (fun i hi => div_pos (Nat.cast_pos.mpr (Nat.mul_pos (hr i hi) (hS i hi)))
      (Nat.cast_pos.mpr (hB i hi)))
    (fun _ _ => zero_lt_one.trans_le hZ)
    hY_lo hY_hi hmod_lo hC_hi hscale ?_ hEB
    (raised_first_mass_varS Idx σ_pos ρ_pos S B μ r₂ hS hB hr hBN hμ hμq hP hC hD)
    hright
  intro y _
  simp [E_A, norm_slicePhase]

end
end MaynardReduction.TripleSpectrum

/-
Section 18. Simultaneous control of the polar and ordinary multiplicities.
There are two projection scales. For the polar spectrum keep S times the common
factor of the two n entries; for the ordinary energy discard S. The same five
divisor choices suffice for both. This is a finite argument on the private CRT
labels and does not appeal to a spectral or an asymptotic hypothesis.
The compressed energy count adapts the frequency-window argument from
VendorSwitchDoubleMass in Goldbach 10ed3398bc0117481174ea2782e043bb1e15d31a
(Meredith2328), based on the Erdos287 project, Apache-2.0, see LICENSE.
-/

namespace MaynardReduction.TripleSpectrum

open Finset
open MaynardReduction.TripleSpectrum.Raised
open MaynardReduction.TripleSpectrum.Raised.Double
open MaynardReduction.TripleSpectrum.Raised.Additive
open Erdos287 Erdos287.DIMellin
open scoped BigOperators ComplexConjugate

noncomputable section

namespace CRTLabel

def n₀ (x : CRTLabel) := Nat.gcd x.n₁ x.n₂
def e₀ (x : CRTLabel) := Nat.gcd x.e₁ x.e₂
def axes (x : CRTLabel) := (x.n₁ / x.n₀, x.n₂ / x.n₀)
def ticket (x : CRTLabel) : Triple := (x.k, x.e₀, x.S)
def dilation (x : CRTLabel) (polar : Bool) : ℕ := if polar then x.S else 1

def band (x : CRTLabel) (polar forward : Bool) : Triple :=
  (x.dilation polar * x.n₀, if forward then x.u else x.v, if forward then x.v else x.u)

theorem band_polar (x : CRTLabel) (forward : Bool) : x.band true forward = x.project forward := rfl

def U (forward : Bool) (p : Triple) : ℕ := if forward then p.2.1 else p.2.2
def V (forward : Bool) (p : Triple) : ℕ := if forward then p.2.2 else p.2.1

theorem band_u (x : CRTLabel) (polar forward : Bool) : U forward (x.band polar forward) = x.u := by
  cases forward <;> rfl

theorem band_v (x : CRTLabel) (polar forward : Bool) : V forward (x.band polar forward) = x.v := by
  cases forward <;> rfl

theorem Valid.dilation_pos {x : CRTLabel} (hx : x.Valid) (polar : Bool) : 0 < x.dilation polar := by
  cases polar
  · exact Nat.one_pos
  · exact hx.S_pos

theorem Valid.axes_pos {x : CRTLabel} (hx : x.Valid) : 0 < x.axes.1 ∧ 0 < x.axes.2 := by
  have hg := Nat.gcd_pos_of_pos_left x.n₂ hx.n₁_pos
  exact ⟨Nat.div_pos (Nat.le_of_dvd hx.n₁_pos (Nat.gcd_dvd_left x.n₁ x.n₂)) hg,
    Nat.div_pos (Nat.le_of_dvd hx.n₂_pos (Nat.gcd_dvd_right x.n₁ x.n₂)) hg⟩

theorem Valid.axes_mem {x : CRTLabel} (hx : x.Valid) (polar forward : Bool) :
    x.axes ∈ (V forward (x.band polar forward)).divisors ×ˢ
      (U forward (x.band polar forward)).divisors := by
  rw [band_u, band_v]
  have hg := Nat.gcd_pos_of_pos_left x.e₂ hx.crt.h₁
  have he₁ := Nat.div_pos (Nat.le_of_dvd hx.crt.h₁ (Nat.gcd_dvd_left x.e₁ x.e₂)) hg
  have he₂ := Nat.div_pos (Nat.le_of_dvd hx.crt.h₂ (Nat.gcd_dvd_right x.e₁ x.e₂)) hg
  exact Finset.mem_product.mpr
    ⟨Nat.mem_divisors.mpr ⟨dvd_mul_left _ _, (Nat.mul_pos he₂ hx.axes_pos.1).ne'⟩,
     Nat.mem_divisors.mpr ⟨dvd_mul_left _ _, (Nat.mul_pos he₁ hx.axes_pos.2).ne'⟩⟩

theorem Valid.trim_divisor {x : CRTLabel} (hx : x.Valid) (hS : x.S ∣ x.B) :
    x.S ∣ x.k * x.e₀ := by
  have hb : x.B = x.k * x.e₀ * (x.e₁ / x.e₀) * (x.e₂ / x.e₀) := by
    calc
      _ = x.k * (x.e₁ * (x.e₂ / x.e₀)) := by
        unfold B TripleCRT.block e₀
        rw [Nat.lcm_eq_mul_div, Nat.mul_div_assoc x.e₁ (Nat.gcd_dvd_right _ _)]
      _ = x.k * ((x.e₀ * (x.e₁ / x.e₀)) * (x.e₂ / x.e₀)) := by
        unfold e₀
        rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
      _ = _ := by ring
  have hc : x.S.Coprime (Nat.lcm x.n₁ x.n₂ * (x.e₁ / x.e₀) * (x.e₂ / x.e₀)) := hx.cop.symm
  rw [hb] at hS
  rcases Nat.coprime_mul_iff_right.mp hc with ⟨h₁, h₂⟩
  exact (Nat.coprime_mul_iff_right.mp h₁).2.dvd_of_dvd_mul_right
    (h₂.dvd_of_dvd_mul_right hS)

-- After fixing both axes the gap is known. It is nonzero by the unequal-row hypothesis.
def gap (g : ℕ) (t : ℕ × ℕ) : ℕ := (g * t.1 - g * t.2) + (g * t.2 - g * t.1)

def cube (m : ℕ) : Finset Triple := m.divisors ×ˢ (m.divisors ×ˢ m.divisors)

theorem Valid.ticket_mem {x : CRTLabel} (hx : x.Valid) (hS : x.S ∣ x.k * x.e₀)
    (polar forward : Bool) : x.ticket ∈ cube (gap (x.band polar forward).1 x.axes) := by
  let r := x.dilation polar
  have h₁ : (x.band polar forward).1 * x.axes.1 = r * x.n₁ := by
    change r * x.n₀ * (x.n₁ / x.n₀) = _
    unfold n₀
    rw [mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left x.n₁ x.n₂)]
  have h₂ : (x.band polar forward).1 * x.axes.2 = r * x.n₂ := by
    change r * x.n₀ * (x.n₂ / x.n₀) = _
    unfold n₀
    rw [mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right x.n₁ x.n₂)]
  have hne : r * x.n₁ ≠ r * x.n₂ := fun h =>
    hx.unequal (Nat.eq_of_mul_eq_mul_left (hx.dilation_pos polar) h)
  have hn : gap (x.band polar forward).1 x.axes ≠ 0 := by
    unfold gap
    rw [h₁, h₂]
    omega
  have hd : x.k * x.e₀ ∣ gap (x.band polar forward).1 x.axes := by
    unfold gap
    rw [h₁, h₂]
    have hmod := hx.crt.same.mul_left r
    exact Nat.dvd_add hmod.symm.dvd' hmod.dvd'
  exact Finset.mem_product.mpr
    ⟨Nat.mem_divisors.mpr ⟨(dvd_mul_right _ _).trans hd, hn⟩, Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨(dvd_mul_left _ _).trans hd, hn⟩,
        Nat.mem_divisors.mpr ⟨hS.trans hd, hn⟩⟩⟩

theorem Valid.reconstruct {x y : CRTLabel} (hx : x.Valid) {polar forward : Bool}
    (hp : x.band polar forward = y.band polar forward)
    (ha : x.axes = y.axes) (ht : x.ticket = y.ticket) : x = y := by
  have hk : x.k = y.k := congrArg Prod.fst ht
  have he₀ : x.e₀ = y.e₀ := congrArg (fun p : Triple => p.2.1) ht
  have hS : x.S = y.S := congrArg (fun p : Triple => p.2.2) ht
  have hr : x.dilation polar = y.dilation polar := by unfold dilation; rw [hS]
  have hbase : x.dilation polar * x.n₀ = y.dilation polar * y.n₀ := congrArg Prod.fst hp
  rw [← hr] at hbase
  have hn₀ := Nat.eq_of_mul_eq_mul_left (hx.dilation_pos polar) hbase
  have hu : x.u = y.u := by simpa only [band_u] using congrArg (U forward) hp
  have hv : x.v = y.v := by simpa only [band_v] using congrArg (V forward) hp
  have hd := congrArg Prod.fst ha
  have hc := congrArg Prod.snd ha
  have hu' : x.e₁ / x.e₀ * x.axes.2 = y.e₁ / y.e₀ * y.axes.2 := hu
  have hv' : x.e₂ / x.e₀ * x.axes.1 = y.e₂ / y.e₀ * y.axes.1 := hv
  rw [← hc] at hu'
  rw [← hd] at hv'
  have he₁' := mul_right_cancel₀ hx.axes_pos.2.ne' hu'
  have he₂' := mul_right_cancel₀ hx.axes_pos.1.ne' hv'
  have hn₁ : x.n₁ = y.n₁ := by
    calc
      _ = x.n₀ * x.axes.1 := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
      _ = y.n₀ * y.axes.1 := by rw [hn₀, hd]
      _ = _ := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hn₂ : x.n₂ = y.n₂ := by
    calc
      _ = x.n₀ * x.axes.2 := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
      _ = y.n₀ * y.axes.2 := by rw [hn₀, hc]
      _ = _ := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have he₁ : x.e₁ = y.e₁ := by
    calc
      _ = x.e₀ * (x.e₁ / x.e₀) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
      _ = y.e₀ * (y.e₁ / y.e₀) := by rw [he₁', he₀]
      _ = _ := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have he₂ : x.e₂ = y.e₂ := by
    calc
      _ = x.e₀ * (x.e₂ / x.e₀) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
      _ = y.e₀ * (y.e₂ / y.e₀) := by rw [he₂', he₀]
      _ = _ := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  cases x
  cases y
  simp only [CRTLabel.mk.injEq]
  exact ⟨hk, he₁, he₂, hn₁, hn₂, hS⟩

def fiberTau (G L : ℝ) : ℕ :=
  (Finset.Icc 0 ⌊8 * G * L + 4 * L⌋₊).sup (fun m : ℕ => m.divisors.card)

lemma le_fiberTau {G L : ℝ} {m : ℕ} (hm : (m : ℝ) ≤ 8 * G * L + 4 * L) :
    m.divisors.card ≤ fiberTau G L :=
  Finset.le_sup (f := fun m : ℕ => m.divisors.card)
    (Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.le_floor hm⟩)

lemma gap_le {G L : ℝ} {g : ℕ} {t : ℕ × ℕ} (hg : (g : ℝ) ≤ 2 * G)
    (h₁ : (t.1 : ℝ) ≤ 4 * L) (h₂ : (t.2 : ℝ) ≤ 4 * L) : (gap g t : ℝ) ≤ 8 * G * L := by
  have hG := (Nat.cast_nonneg g).trans hg
  have h₃ : ((g * t.1 : ℕ) : ℝ) ≤ 8 * G * L := by
    rw [Nat.cast_mul]
    exact (mul_le_mul hg h₁ (Nat.cast_nonneg _) hG).trans_eq (by ring)
  have h₄ : ((g * t.2 : ℕ) : ℝ) ≤ 8 * G * L := by
    rw [Nat.cast_mul]
    exact (mul_le_mul hg h₂ (Nat.cast_nonneg _) hG).trans_eq (by ring)
  rcases le_total (g * t.1) (g * t.2) with h | h
  · exact (Nat.cast_le.mpr (show gap g t ≤ g * t.2 by unfold gap; omega)).trans h₄
  · exact (Nat.cast_le.mpr (show gap g t ≤ g * t.1 by unfold gap; omega)).trans h₃

set_option maxHeartbeats 1100000 in
theorem band_fiber_bound {ι : Type*} (Idx : Finset ι) (f : ι → CRTLabel)
    (hinj : Set.InjOn f (Idx : Set ι)) (hvalid : ∀ i ∈ Idx, (f i).Valid)
    (hS : ∀ i ∈ Idx, (f i).S ∣ (f i).B)
    (polar forward : Bool) {G L : ℝ} (hG : 0 < G) (hL : 1 ≤ L)
    (p : Triple) (hp : TripleBox G L p) :
    (Idx.filter (fun i => (f i).band polar forward = p)).card ≤ fiberTau G L ^ 5 := by
  let F := Idx.filter fun i => (f i).band polar forward = p
  let A := (V forward p).divisors ×ˢ (U forward p).divisors
  let a := fun i => (f i).axes
  have hV : (V forward p : ℝ) ≤ 4 * L := by cases forward; exact hp.u₂; exact hp.v₂
  have hU : (U forward p : ℝ) ≤ 4 * L := by cases forward; exact hp.v₂; exact hp.u₂
  have hA : A.card ≤ fiberTau G L ^ 2 := by
    have h₀ : 0 ≤ 8 * G * L := by positivity
    dsimp only [A]
    rw [Finset.card_product, pow_two]
    exact Nat.mul_le_mul (le_fiberTau (hV.trans (le_add_of_nonneg_left h₀)))
      (le_fiberTau (hU.trans (le_add_of_nonneg_left h₀)))
  have hmap : Set.MapsTo a (F : Set ι) (A : Set (ℕ × ℕ)) := by
    intro i hi
    obtain ⟨hi', hip⟩ := Finset.mem_filter.mp (show i ∈ F from hi)
    have hm := (hvalid i hi').axes_mem polar forward
    rw [hip] at hm
    exact hm
  have hcount (t : ℕ × ℕ) (ht : t ∈ A) : (F.filter fun i => a i = t).card ≤ fiberTau G L ^ 3 := by
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp ht
    obtain ⟨h₁d, h₁n⟩ := Nat.mem_divisors.mp h₁
    obtain ⟨h₂d, h₂n⟩ := Nat.mem_divisors.mp h₂
    have ht₁ := (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero h₁n) h₁d)).trans hV
    have ht₂ := (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero h₂n) h₂d)).trans hU
    have hc : (gap p.1 t).divisors.card ≤ fiberTau G L :=
      le_fiberTau ((gap_le hp.g₂ ht₁ ht₂).trans (le_add_of_nonneg_right (by positivity)))
    have hcube : (cube (gap p.1 t)).card ≤ fiberTau G L ^ 3 := by
      unfold cube
      rw [Finset.card_product, Finset.card_product]
      exact (Nat.mul_le_mul hc (Nat.mul_le_mul hc hc)).trans_eq (by ring)
    refine le_trans (Finset.card_le_card_of_injOn (fun i => (f i).ticket) ?_ ?_) hcube
    · intro i hi
      obtain ⟨hi', hit⟩ := Finset.mem_filter.mp (show i ∈ F.filter fun j => a j = t from hi)
      obtain ⟨hidx, hip⟩ := Finset.mem_filter.mp hi'
      change (f i).axes = t at hit
      have hcode := (hvalid i hidx).ticket_mem ((hvalid i hidx).trim_divisor (hS i hidx)) polar forward
      rw [hip, hit] at hcode
      exact hcode
    · intro i hi j hj h
      obtain ⟨hi', hit⟩ := Finset.mem_filter.mp (show i ∈ F.filter fun k => a k = t from hi)
      obtain ⟨hj', hjt⟩ := Finset.mem_filter.mp (show j ∈ F.filter fun k => a k = t from hj)
      obtain ⟨hii, hip⟩ := Finset.mem_filter.mp hi'
      obtain ⟨hjj, hjp⟩ := Finset.mem_filter.mp hj'
      exact hinj hii hjj ((hvalid i hii).reconstruct (hip.trans hjp.symm) (hit.trans hjt.symm) h)
  calc
    _ = ∑ t ∈ A, (F.filter fun i => a i = t).card := Finset.card_eq_sum_card_fiberwise hmap
    _ ≤ ∑ _t ∈ A, fiberTau G L ^ 3 := Finset.sum_le_sum hcount
    _ = A.card * fiberTau G L ^ 3 := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ _ := (Nat.mul_le_mul_right _ hA).trans_eq (by ring)

theorem multiplicity_bound {ι : Type*} (Idx : Finset ι) (f : ι → CRTLabel)
    (hinj : Set.InjOn f (Idx : Set ι)) (hvalid : ∀ i ∈ Idx, (f i).Valid)
    (hS : ∀ i ∈ Idx, (f i).S ∣ (f i).B)
    (polar forward : Bool) {G L : ℝ} (hG : 0 < G) (hL : 1 ≤ L)
    (hbox : ∀ i ∈ Idx, TripleBox G L ((f i).band polar forward)) :
    poleMultiplicity Idx (fun i => (f i).band polar forward) ≤ (fiberTau G L : ℝ) ^ 5 := by
  unfold poleMultiplicity
  rw [← Nat.cast_pow]
  refine Nat.cast_le.mpr (Finset.sup_le fun p hp => ?_)
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
  exact band_fiber_bound Idx f hinj hvalid hS polar forward hG hL _ (hbox i hi)

end CRTLabel

open CRTLabel

theorem band_sum_bound {ι : Type*} (Idx : Finset ι) (f : ι → CRTLabel)
    (hinj : Set.InjOn f (Idx : Set ι)) (hvalid : ∀ i ∈ Idx, (f i).Valid)
    (hS : ∀ i ∈ Idx, (f i).S ∣ (f i).B)
    (polar forward : Bool) {G L : ℝ} (hG : 0 < G) (hL : 1 ≤ L)
    (hbox : ∀ i ∈ Idx, TripleBox G L ((f i).band polar forward))
    (F : Triple → ℝ) (hF : ∀ p, 0 ≤ F p) :
    (∑ i ∈ Idx, F ((f i).band polar forward)) ≤
      (fiberTau G L : ℝ) ^ 5 * ∑ p ∈ Idx.image (fun i => (f i).band polar forward), F p := by
  let π := fun i => (f i).band polar forward
  have hmem : ∀ i ∈ Idx, π i ∈ Idx.image π := fun i hi => Finset.mem_image_of_mem π hi
  have hf : (∑ i ∈ Idx, F (π i)) =
      ∑ p ∈ Idx.image π, ((Idx.filter (fun i => π i = p)).card : ℝ) * F p := by
    rw [← Finset.sum_fiberwise_of_maps_to hmem (fun i => F (π i))]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2]),
      Finset.sum_const, nsmul_eq_mul]
  have hmult := multiplicity_bound Idx f hinj hvalid hS polar forward hG hL hbox
  change (∑ i ∈ Idx, F (π i)) ≤ _
  rw [hf, Finset.mul_sum]
  exact Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_right
    ((poleMultiplicity_ge Idx π p hp).trans hmult) (hF p)

theorem band_count {ι : Type*} (Idx : Finset ι) (f : ι → CRTLabel)
    (hinj : Set.InjOn f (Idx : Set ι)) (hvalid : ∀ i ∈ Idx, (f i).Valid)
    (hS : ∀ i ∈ Idx, (f i).S ∣ (f i).B)
    (polar forward : Bool) {G L : ℝ} (hG : 0 < G) (hL : 1 ≤ L)
    (hbox : ∀ i ∈ Idx, TripleBox G L ((f i).band polar forward)) :
    (Idx.card : ℝ) ≤ (fiberTau G L : ℝ) ^ 5 * (32 * G * L ^ 2) := by
  let I := Finset.Icc 1 ⌊2 * G⌋₊
  let J := Finset.Icc 1 ⌊4 * L⌋₊
  let V₀ := Idx.image (fun i => (f i).band polar forward)
  have hsub : V₀ ⊆ I ×ˢ (J ×ˢ J) := by
    intro p hp
    have hb : TripleBox G L p := by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
      exact hbox i hi
    have hg := Nat.cast_pos.mp (hG.trans_le hb.g₁)
    have hu : 0 < p.2.1 := Nat.cast_pos.mp (by linarith only [hL, hb.u₁] : (0 : ℝ) < p.2.1)
    have hv : 0 < p.2.2 := Nat.cast_pos.mp (by linarith only [hL, hb.v₁] : (0 : ℝ) < p.2.2)
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hg, Nat.le_floor hb.g₂⟩,
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hu, Nat.le_floor hb.u₂⟩,
        Finset.mem_Icc.mpr ⟨hv, Nat.le_floor hb.v₂⟩⟩⟩
  have hcard : (V₀.card : ℝ) ≤ 32 * G * L ^ 2 := by
    calc
      _ ≤ ((I ×ˢ (J ×ˢ J)).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
      _ = (⌊2 * G⌋₊ : ℝ) * ((⌊4 * L⌋₊ : ℝ) * (⌊4 * L⌋₊ : ℝ)) := by
        simp [I, J, Finset.card_product, Nat.card_Icc]
      _ ≤ 2 * G * (4 * L * (4 * L)) := by
        have hI : (⌊2 * G⌋₊ : ℝ) ≤ 2 * G := Nat.floor_le (by positivity)
        have hJ : (⌊4 * L⌋₊ : ℝ) ≤ 4 * L := Nat.floor_le (by positivity)
        gcongr
      _ = _ := by ring
  have hs := band_sum_bound Idx f hinj hvalid hS polar forward hG hL hbox
    (fun _ => 1) (fun _ => zero_le_one)
  have hi : (Idx.card : ℝ) ≤ (fiberTau G L : ℝ) ^ 5 * V₀.card := by simpa [V₀] using hs
  exact hi.trans (mul_le_mul_of_nonneg_left hcard (by positivity))

-- This argument keeps the genuine S-dependent spectral level in the main term.
-- Only the second-column energy uses the smaller common-factor projection.
set_option maxHeartbeats 1200000 in
theorem compressed_energy {ι : Type*} (Idx : Finset ι) (f : ι → CRTLabel)
    (hinj : Set.InjOn f (Idx : Set ι)) (hvalid : ∀ i ∈ Idx, (f i).Valid)
    (hS : ∀ i ∈ Idx, (f i).S ∣ (f i).B)
    (forward : Bool) {G L : ℝ} (hG : 0 < G) (hL : 1 ≤ L)
    (hbox : ∀ i ∈ Idx, TripleBox G L ((f i).band false forward))
    {H a : ℕ} (ha : 0 < a) (hH : 1 ≤ H) {P : ℝ} (hP : 0 < P) (ω : ℝ) :
    (∑ i ∈ Idx, ∑ n ∈ DIMellin.frequencyWindow ((a : ℝ) * P),
      ‖poleWeight a H ((f i).project forward).2.1 ((f i).project forward).2.2 P ω n‖ ^ 2) ≤
    (fiberTau G L : ℝ) ^ 5 * ordinaryBudget G L H P positiveBudget (polarEnvelope G L H 0) := by
  let W := DIMellin.frequencyWindow ((a : ℝ) * P)
  let Q := W.filter fun n => a ∣ n
  let V₀ := Idx.image (fun i => (f i).band false forward)
  let T := polarEnvelope G L H 0
  let A := 100000 * T * positiveBudget ^ 4 * (G * H * L * (1 + (H : ℝ) / L))
  let F := fun (n : ℕ) (p : Triple) => ‖poleWeight a H p.2.1 p.2.2 P ω n‖ ^ 2
  have hT : 1 ≤ T := polarEnvelope_one G L H 0
  have hHR : 1 ≤ (H : ℝ) := by exact_mod_cast hH
  have hV (p : Triple) (hp : p ∈ V₀) : TripleBox G L p ∧ p.2.1.Coprime p.2.2 := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨hbox i hi, (hvalid i hi).project_coprime forward⟩
  have hcard : (Q.card : ℝ) ≤ 2 * P := by
    have hin : Set.InjOn (fun n : ℕ => n / a) Q := by
      intro n hn n' hn' he
      change n / a = n' / a at he
      have hd := Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2
      have hd' := Nat.mul_div_cancel' (Finset.mem_filter.mp hn').2
      rw [← hd, ← hd', he]
    rw [← Finset.card_image_of_injOn hin]
    apply card_positive (fun n => n / a) (by positivity)
    intro n hn
    obtain ⟨hw, hd⟩ := Finset.mem_filter.mp hn
    have hn' := frequencyWindow_pos hw
    refine ⟨Nat.div_pos (Nat.le_of_dvd hn' hd) ha, ?_⟩
    have hm : (a : ℝ) * ((n / a : ℕ) : ℝ) = n := by exact_mod_cast Nat.mul_div_cancel' hd
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr ha : (0 : ℝ) < a)
    calc
      _ = (n : ℝ) := hm
      _ ≤ 2 * ((a : ℝ) * P) := (frequencyWindow_bounds (by positivity) hw).2
      _ = _ := by ring
  have hsum (n : ℕ) (hn : n ∈ Q) : (∑ p ∈ V₀, F n p) ≤ A := by
    have hd := (Finset.mem_filter.mp hn).2
    have hτ : ∀ m : ℕ, (m : ℝ) ≤ 16 * L * H → (m.divisors.card : ℝ) ≤ T := fun m hm =>
      polarEnvelope_ge G L H 0 m (hm.trans (le_add_of_nonneg_left (by positivity)))
    obtain ⟨hφ, hψ⟩ := positiveBand_shorts (ω := ω) hH le_rfl
    calc
      _ ≤ ∑ p ∈ V₀, ‖packet (positiveFreq H) (positiveFreq H) p.2.1 p.2.2 H ω (-ω)
          positiveBand positiveBand ((n / a : ℕ) : ℤ)‖ ^ 2 := by
        refine Finset.sum_le_sum fun p _ => ?_
        dsimp only [F, poleWeight]
        apply pow_le_pow_left₀ (norm_nonneg _)
        rw [polarColumn_of_dvd hd, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (χ_nonneg _)]
        exact mul_le_of_le_one_left (norm_nonneg _) (χ_le_one _)
      _ ≤ _ := packet_square ω (-ω) _ hG hL hHR positiveBudget_nonneg hT hτ
        (fun p hp => (hV p hp).1) (fun p hp => (hV p hp).2) hφ.radius hψ.radius
        (fun _ _ => positiveBand_size _) (fun _ _ => positiveBand_size _) positiveBand_zero
  have hordinary : (∑ p ∈ V₀, ∑ n ∈ W, F n p) ≤ ordinaryBudget G L H P positiveBudget T := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ n ∈ Q, ∑ p ∈ V₀, F n p := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) ?_
        intro n hn hne
        have hd : ¬a ∣ n := fun hd => hne (Finset.mem_filter.mpr ⟨hn, hd⟩)
        simp [F, poleWeight, polarColumn_of_not_dvd hd]
      _ ≤ ∑ _n ∈ Q, A := Finset.sum_le_sum hsum
      _ = (Q.card : ℝ) * A := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * P) * A := mul_le_mul_of_nonneg_right hcard (by dsimp only [A]; positivity)
      _ = _ := by dsimp only [A, ordinaryBudget]; ring
  have hpull := band_sum_bound Idx f hinj hvalid hS false forward hG hL hbox
    (fun p => ∑ n ∈ W, F n p) (fun p => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  exact hpull.trans (mul_le_mul_of_nonneg_left hordinary (by positivity))

-- The completion from TriplePoisson still contains the actual reciprocal kernel.
-- No absolute value is taken in either frequency or the outer c variable.
open scoped SchwartzMap FourierTransform

def dualPiece (x : CRTLabel) (D : ℝ) (c : ℕ) (ℓ m : ℤ) : ℂ :=
  if hc : 0 < c then
    letI : NeZero c := ⟨hc.ne'⟩
    TripleCRT.smoothDual x.B x.μ D ((m : ZMod c) * (x.r₂ : ZMod c)⁻¹) ℓ
  else 0

theorem dualPiece_eq (x : CRTLabel) (D : ℝ) (c : ℕ) (ℓ m : ℤ) :
    dualPiece x D c ℓ m =
    (Real.fourierChar ((ℓ : ℝ) * ((x.μ : ℝ) / (x.B : ℝ))) •
      (𝓕 (DICutoff.schwartzPhi DICutoff.order)) (((D / (x.B : ℝ)) / (c : ℝ)) * (ℓ : ℝ))) *
      klSum c ℓ m x.r₂ := by
  by_cases hc : 0 < c
  · let _ : NeZero c := ⟨hc.ne'⟩
    rw [dualPiece, dite_eq_left hc, TripleCRT.smoothDual, klSum_eq]
  · simp only [dualPiece, klSum, dite_eq_right hc, mul_zero]

def completionAction (σ : Bool) (x : CRTLabel) (C D P : ℝ) (F : ℕ → ℤ → ℂ) : ℂ :=
  ∑ c' ∈ (Finset.Icc 1 ⌊5 * C / (x.S : ℝ)⌋₊).filter (fun c' => x.r₂.Coprime c'),
    let c := x.S * c'
    (cWeight ((c : ℝ) / C) : ℂ) * ((D / ((x.B : ℝ) * (c : ℝ)) : ℝ) : ℂ) *
    ∑ p ∈ DIMellin.frequencyWindow P, F c (if σ then (p : ℤ) else -(p : ℤ))

theorem completionAction_add (σ : Bool) (x : CRTLabel) (C D P : ℝ) (F G : ℕ → ℤ → ℂ) :
    completionAction σ x C D P (fun c ℓ => F c ℓ + G c ℓ) =
      completionAction σ x C D P F + completionAction σ x C D P G := by
  simp only [completionAction, Finset.sum_add_distrib, mul_add]

theorem completionAction_sum (σ : Bool) (x : CRTLabel) (C D P : ℝ) (I : Finset ℕ)
    (F : ℕ → ℕ → ℤ → ℂ) :
    completionAction σ x C D P (fun c ℓ => ∑ j ∈ I, F j c ℓ) =
      ∑ j ∈ I, completionAction σ x C D P (F j) := by
  unfold completionAction
  rw [Finset.sum_comm (s := I)]
  refine Finset.sum_congr rfl fun c' _ => ?_
  dsimp only
  rw [← Finset.mul_sum]
  congr 1
  exact Finset.sum_comm

def dualLift (ρ : Bool) (x : CRTLabel) (D Q : ℝ) (g : ℕ → ℂ) (c : ℕ) (ℓ : ℤ) : ℂ :=
  ∑ n ∈ DIMellin.frequencyWindow Q, g n * dualPiece x D c ℓ (if ρ then (n : ℤ) else -(n : ℤ))

theorem completionAction_lift (σ ρ : Bool) (x : CRTLabel) (C D P Q : ℝ) (g : ℕ → ℂ) :
    completionAction σ x C D P (dualLift ρ x D Q g) =
      stageBSlicedSum σ ρ x.S C D P Q x.B x.μ x.r₂ g := by
  unfold completionAction stageBSlicedSum
  refine Finset.sum_congr rfl fun c' _ => ?_
  dsimp only
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold dualLift
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [dualPiece_eq]
  ring

def outputSign (a : ℤ) (forward : Bool) : Bool := if 0 ≤ a then forward else !forward

lemma orient_pos (a : ℤ) (n : ℕ) :
    orient a n = if outputSign a true then (n : ℤ) else -(n : ℤ) := by
  by_cases h : 0 ≤ a <;> simp [orient, outputSign, h]

lemma orient_neg (a : ℤ) (n : ℕ) :
    orient a (-(n : ℤ)) = if outputSign a false then (n : ℤ) else -(n : ℤ) := by
  by_cases h : 0 ≤ a <;> simp [orient, outputSign, h]

def pairedKernel (x : CRTLabel) (a : ℤ) (H : ℕ) (ω D : ℝ) (c : ℕ) (ℓ : ℤ) : ℂ :=
  ∑ h ∈ positiveFreq H, ∑ k ∈ positiveFreq H,
    if TripleCRT.freq a h k x.e₁ x.e₂ x.n₁ x.n₂ = 0 then 0 else
      positiveFreqWeight H ω h * conj (positiveFreqWeight H ω k) *
        dualPiece x D c ℓ (TripleCRT.freq a h k x.e₁ x.e₂ x.n₁ x.n₂)

def packetAt (x : CRTLabel) (a : ℤ) (H : ℕ) (ω D : ℝ) (forward : Bool) (j : ℕ) : ℕ → ℤ → ℂ :=
  dualLift (outputSign a forward) x D ((a.natAbs : ℝ) * bandScale j)
    (poleWeight a.natAbs H (x.project forward).2.1 (x.project forward).2.2
      (bandScale j) (if forward then ω else -ω))

theorem pairedKernel_eq {x : CRTLabel} {a : ℤ} {H J : ℕ} {L : ℝ} (ha : a ≠ 0)
    (hu : (x.u : ℝ) ≤ 4 * L) (hv : (x.v : ℝ) ≤ 4 * L)
    (hJ : 16 * (H : ℝ) * L ≤ ((3 : ℝ) / 2) ^ J) (ω D : ℝ) (c : ℕ) (ℓ : ℤ) :
    pairedKernel x a H ω D c ℓ =
      (∑ j ∈ activeScales H L J, packetAt x a H ω D true j c ℓ) +
      (∑ j ∈ activeScales H L J, packetAt x a H ω D false j c ℓ) := by
  have h := crt_signed_packets (e₁ := x.e₁) (e₂ := x.e₂) (n₁ := x.n₁) (n₂ := x.n₂)
    ha hu hv hJ ω (dualPiece x D c ℓ)
  simpa only [pairedKernel, packetAt, dualLift, CRTLabel.project, CRTLabel.u, CRTLabel.v,
    Bool.false_eq_true, ↓reduceIte, orient_pos, orient_neg] using h

def packetSlice (σ : Bool) (x : CRTLabel) (a : ℤ) (H : ℕ) (ω C D P : ℝ)
    (forward : Bool) (j : ℕ) : ℂ :=
  stageBSlicedSum σ (outputSign a forward) x.S C D P ((a.natAbs : ℝ) * bandScale j)
    x.B x.μ x.r₂
    (poleWeight a.natAbs H (x.project forward).2.1 (x.project forward).2.2
      (bandScale j) (if forward then ω else -ω))

theorem completed_pair_eq {x : CRTLabel} {a : ℤ} {H J : ℕ} {L : ℝ} (ha : a ≠ 0)
    (hu : (x.u : ℝ) ≤ 4 * L) (hv : (x.v : ℝ) ≤ 4 * L)
    (hJ : 16 * (H : ℝ) * L ≤ ((3 : ℝ) / 2) ^ J) (σ : Bool) (ω C D P : ℝ) :
    completionAction σ x C D P (pairedKernel x a H ω D) =
      (∑ j ∈ activeScales H L J, packetSlice σ x a H ω C D P true j) +
      (∑ j ∈ activeScales H L J, packetSlice σ x a H ω C D P false j) := by
  have he : pairedKernel x a H ω D = fun c ℓ =>
      (∑ j ∈ activeScales H L J, packetAt x a H ω D true j c ℓ) +
      (∑ j ∈ activeScales H L J, packetAt x a H ω D false j c ℓ) :=
    funext fun c => funext fun ℓ => pairedKernel_eq ha hu hv hJ ω D c ℓ
  rw [he, completionAction_add,
    completionAction_sum σ x C D P _ (packetAt x a H ω D true),
    completionAction_sum σ x C D P _ (packetAt x a H ω D false)]
  simp only [packetAt, completionAction_lift, packetSlice]

-- Keep the signed sum over all labels inside each spectral block.
theorem completed_family_eq {ι : Type*} (Idx : Finset ι) (f : ι → CRTLabel)
    (w : ι → ℂ) {a : ℤ} {H J : ℕ} {L : ℝ} (ha : a ≠ 0)
    (hu : ∀ i ∈ Idx, ((f i).u : ℝ) ≤ 4 * L) (hv : ∀ i ∈ Idx, ((f i).v : ℝ) ≤ 4 * L)
    (hJ : 16 * (H : ℝ) * L ≤ ((3 : ℝ) / 2) ^ J) (σ : Bool) (ω C D P : ℝ) :
    (∑ i ∈ Idx, w i * completionAction σ (f i) C D P (pairedKernel (f i) a H ω D)) =
      (∑ j ∈ activeScales H L J, ∑ i ∈ Idx, w i * packetSlice σ (f i) a H ω C D P true j) +
      (∑ j ∈ activeScales H L J, ∑ i ∈ Idx, w i * packetSlice σ (f i) a H ω C D P false j) := by
  calc
    _ = ∑ i ∈ Idx, w i * ((∑ j ∈ activeScales H L J, packetSlice σ (f i) a H ω C D P true j) +
        (∑ j ∈ activeScales H L J, packetSlice σ (f i) a H ω C D P false j)) :=
      Finset.sum_congr rfl fun i hi =>
        congrArg (w i * ·) (completed_pair_eq ha (hu i hi) (hv i hi) hJ σ ω C D P)
    _ = _ := by
      simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
      congr 1 <;> exact Finset.sum_comm

end

end MaynardReduction.TripleSpectrum
