import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MaynardReduction
namespace FactorRow
open Finset

variable {α : Type*} [DecidableEq α]

def cuts (A B U : Finset ℕ) : Prop := A ⊆ U ∧ Disjoint B U

theorem many_cuts {A B P : Finset ℕ} {k : ℕ} (ha : A ⊆ P) (hb : B ⊆ P)
    (hd : Disjoint A B) (hk : A.card + B.card ≤ k) :
    letI := Classical.propDecidable
    P.powerset.card ≤ 2^k * (P.powerset.filter (cuts A B)).card := by
  classical
  let Q := P \ (A ∪ B)
  have hq : Q.powerset.card ≤ (P.powerset.filter (cuts A B)).card := by
    apply card_le_card_of_injOn fun T => A ∪ T
    · intro T ht
      have h := mem_powerset.mp ht
      refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset ha (h.trans sdiff_subset)),
        subset_union_left,disjoint_union_right.mpr ⟨hd.symm,?_⟩⟩
      exact disjoint_left.mpr fun _ hB hT => (mem_sdiff.mp (h hT)).2 (mem_union_right _ hB)
    intro T ht V hv he
    have aux (D : Finset ℕ) (h : D ∈ Q.powerset) : (A ∪ D) \ A = D := by
      ext n
      have h' : n ∈ D → n ∉ A := fun hn ha' =>
        (mem_sdiff.mp (mem_powerset.mp h hn)).2 (mem_union_left _ ha')
      simp only [mem_sdiff,mem_union]
      grind
    exact (aux T ht).symm.trans ((congrArg (fun s => s \ A) he).trans (aux V hv))
  apply le_trans _ (Nat.mul_le_mul_left _ hq)
  rw [card_powerset,card_powerset,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have he : Q.card = P.card - (A.card+B.card) := by
    rw [← card_union_of_disjoint hd]
    exact card_sdiff_of_subset (union_subset ha hb)
  omega

def compatible (A B : α → Finset ℕ) (T : Finset α) : Prop :=
  ∀ a ∈ T, ∀ b ∈ T, Disjoint (A a) (B b)

omit [DecidableEq α] in
theorem large_piece {S : Finset α} {A B : α → Finset ℕ} {k : ℕ}
    (hd : ∀ a ∈ S, Disjoint (A a) (B a)) (hk : ∀ a ∈ S, (A a).card+(B a).card ≤ k) :
    ∃ T ⊆ S, compatible A B T ∧ S.card ≤ 2^k*T.card := by
  classical
  let P := S.biUnion fun a => A a ∪ B a
  let F := fun U => S.filter fun a => cuts (A a) (B a) U
  obtain ⟨U,hU,hmax⟩ := exists_max_image P.powerset (fun V => (F V).card)
    ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  refine ⟨F U,filter_subset _ _,?_,?_⟩
  · intro a ha b hb
    exact Disjoint.mono_left (mem_filter.mp ha).2.1 (mem_filter.mp hb).2.2.symm
  have he : ∑ a ∈ S, (P.powerset.filter (cuts (A a) (B a))).card =
      ∑ V ∈ P.powerset, (F V).card := by
    simp only [F,card_eq_sum_ones,sum_filter]
    rw [sum_comm]
  have hp : 0 < P.powerset.card := card_pos.mpr ⟨U,hU⟩
  apply Nat.le_of_mul_le_mul_right _ hp
  calc
    _ = ∑ _a ∈ S, P.powerset.card := by simp
    _ ≤ ∑ a ∈ S, 2^k * (P.powerset.filter (cuts (A a) (B a))).card := by
      apply sum_le_sum
      intro a ha
      have h : A a ∪ B a ⊆ P := subset_biUnion_of_mem (fun a => A a ∪ B a) ha
      exact many_cuts (subset_union_left.trans h) (subset_union_right.trans h) (hd a ha) (hk a ha)
    _ = 2^k * ∑ V ∈ P.powerset, (F V).card := by rw [← mul_sum,he]
    _ ≤ 2^k * ∑ _V ∈ P.powerset, (F U).card := Nat.mul_le_mul_left _ (sum_le_sum hmax)
    _ = _ := by simp; ring

theorem partial_split {S : Finset α} {A B : α → Finset ℕ} {k : ℕ}
    (hd : ∀ a ∈ S, Disjoint (A a) (B a)) (hk : ∀ a ∈ S, (A a).card+(B a).card ≤ k)
    (n : ℕ) :
    let M := 2^k
    ∃ f : α → ℕ, (∀ a ∈ S, f a ≤ n) ∧
      (∀ a ∈ S, ∀ b ∈ S, f a = f b → f a < n → Disjoint (A a) (B b)) ∧
      (M+1)^n * (S.filter (fun a => f a = n)).card ≤ M^n*S.card := by
  let M : ℕ := 2^k
  induction n generalizing S with
  | zero => exact ⟨fun _ => 0,by simp,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨T,ht,hc,hm⟩ := large_piece hd hk
    obtain ⟨f,hf,he,hr⟩ := ih (S := S \ T) (fun a h => hd a (mem_sdiff.mp h).1)
      (fun a h => hk a (mem_sdiff.mp h).1)
    let g := fun a => if a ∈ T then 0 else f a + 1
    refine ⟨g,?_,?_,?_⟩
    · intro a ha
      unfold g
      split
      · omega
      · next h => exact Nat.succ_le_succ (hf a (mem_sdiff.mpr ⟨ha,h⟩))
    · intro a ha b hb hab hlt
      by_cases h : a ∈ T
      · have h' : b ∈ T := by
          by_contra hn
          simp [g,h,hn] at hab
        exact hc a h b h'
      have h' : b ∉ T := by
        intro hn
        simp [g,h,hn] at hab
      simp only [g,h,h',ite_false,Nat.add_right_cancel_iff,Nat.succ_lt_succ_iff] at hab hlt
      exact he a (mem_sdiff.mpr ⟨ha,h⟩) b (mem_sdiff.mpr ⟨hb,h'⟩) hab (by omega)
    · have hfilter : (S.filter fun a => g a = n+1) =
          ((S \ T).filter fun a => f a = n) := by
        ext a
        by_cases ha : a ∈ T <;> simp [ha,g]
      have hh : (M+1)*(S \ T).card ≤ M*S.card := by
        have hv : (S \ T).card + T.card = S.card := card_sdiff_add_card_eq_card ht
        change S.card ≤ M*T.card at hm
        nlinarith only [hm,hv,congrArg (fun m => M*m) hv]
      rw [hfilter,pow_succ,pow_succ]
      calc
        _ = (M+1)*((M+1)^n*((S \ T).filter fun a => f a = n).card) := by ring
        _ ≤ (M+1)*(M^n*(S \ T).card) := Nat.mul_le_mul_left _ hr
        _ = M^n*((M+1)*(S \ T).card) := by ring
        _ ≤ M^n*(M*S.card) := Nat.mul_le_mul_left _ hh
        _ = _ := by ring

theorem doubling_power {M : ℕ} (hm : 0 < M) : 2*M^M ≤ (M+1)^M := by
  have h (n : ℕ) : (M+n)*M^n ≤ M*(M+1)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,pow_succ]
      calc
        _ ≤ (M+n)*M^n*(M+1) := by
          have he : 0 ≤ n*M^n := Nat.zero_le _
          nlinarith only [he]
        _ ≤ _ := by rw [← mul_assoc M ((M+1)^n) (M+1)]; exact Nat.mul_le_mul_right _ ih
  apply Nat.le_of_mul_le_mul_left _ hm
  exact (le_of_eq (by ring)).trans (h M)

def colorCount (k n : ℕ) := 2^k*(Nat.log 2 n+1)

theorem split_coprime {S : Finset α} {A B : α → Finset ℕ} {k : ℕ}
    (hd : ∀ a ∈ S, Disjoint (A a) (B a)) (hk : ∀ a ∈ S, (A a).card+(B a).card ≤ k) :
    ∃ f : α → ℕ, (∀ a ∈ S, f a < colorCount k S.card) ∧
      ∀ a ∈ S, ∀ b ∈ S, f a = f b → Disjoint (A a) (B b) := by
  let M : ℕ := 2^k
  let j := Nat.log 2 S.card+1
  let n := M*j
  obtain ⟨f,hf,he,hres⟩ := partial_split hd hk n
  have hp : 0 < M := by unfold M; positivity
  have hlt : M^n*S.card < (M+1)^n := by
    calc
      _ < M^n*2^j := Nat.mul_lt_mul_of_pos_left
        (Nat.lt_pow_succ_log_self (by decide : 1 < 2) S.card) (by positivity)
      _ = (2*M^M)^j := by rw [mul_pow,← pow_mul M M j,mul_comm]
      _ ≤ ((M+1)^M)^j := Nat.pow_le_pow_left (doubling_power hp) _
      _ = _ := by rw [← pow_mul]
  have hfull : ∀ a ∈ S, f a < n := by
    intro a ha
    apply lt_of_le_of_ne (hf a ha)
    intro h
    have hh : 0 < (S.filter fun b => f b = n).card :=
      card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,h⟩⟩
    exact hlt.not_ge ((Nat.le_mul_of_pos_right _ hh).trans hres)
  exact ⟨f,hfull,fun a ha b hb h => he a ha b hb h (hfull a ha)⟩

theorem prime_split {S : Finset α} {a b : α → ℕ} {k : ℕ}
    (ha : ∀ z ∈ S, a z ≠ 0) (hb : ∀ z ∈ S, b z ≠ 0)
    (hc : ∀ z ∈ S, (a z).Coprime (b z))
    (hk : ∀ z ∈ S, (a z).primeFactors.card + (b z).primeFactors.card ≤ k) :
    ∃ f : α → ℕ, (∀ z ∈ S, f z < colorCount k S.card) ∧
      ∀ z ∈ S, ∀ y ∈ S, f z = f y → (a z).Coprime (b y) := by
  obtain ⟨f,hf,h⟩ := split_coprime (S := S) (A := fun z => (a z).primeFactors)
    (B := fun z => (b z).primeFactors) (fun z hz => (hc z hz).disjoint_primeFactors) hk
  exact ⟨f,hf,fun z hz y hy he =>
    (Nat.disjoint_primeFactors (ha z hz) (hb y hy)).mp (h z hz y hy he)⟩

end FactorRow
end MaynardReduction
