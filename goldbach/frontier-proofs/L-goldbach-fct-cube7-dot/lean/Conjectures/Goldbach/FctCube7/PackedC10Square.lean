import Conjectures.Goldbach.FctCube7.PackedC10Coefficients
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

section JoinC10DyadicSquareTableDraft

/-! The square-parity coordinates are the multiplication law of the
actual weighted companion coefficients reduced by four; the extra two
bits in the product are kept before cancelling the two denominators. -/
namespace FctCubeSeven.GridFrames.C10Dyadic

open scoped BigOperators

def weightTable : Fin 7→Fin 7→Fin 7→ZMod 4 :=
  ![![![1,0,0,0,0,0,0],![0,1,0,0,0,0,0],![0,0,1,0,0,0,0],![0,0,0,1,0,0,0],![0,0,0,0,1,0,0],![0,0,0,0,0,1,0],![0,0,0,0,0,0,1]],![![0,1,0,0,0,0,0],![0,0,1,0,0,0,0],![0,0,0,1,0,0,0],![0,0,0,0,2,0,0],![0,0,0,0,0,1,0],![0,0,0,0,0,0,1],![2,2,2,0,0,2,2]],![![0,0,1,0,0,0,0],![0,0,0,1,0,0,0],![0,0,0,0,2,0,0],![0,0,0,0,0,2,0],![0,0,0,0,0,0,1],![2,2,2,0,0,2,2],![0,2,2,2,0,0,2]],![![0,0,0,1,0,0,0],![0,0,0,0,2,0,0],![0,0,0,0,0,2,0],![0,0,0,0,0,0,2],![2,2,2,0,0,2,2],![0,2,2,2,0,0,2],![0,0,2,2,0,0,0]],![![0,0,0,0,1,0,0],![0,0,0,0,0,1,0],![0,0,0,0,0,0,1],![2,2,2,0,0,2,2],![2,3,1,3,0,2,1],![2,0,1,1,2,2,0],![0,2,0,1,2,2,2]],![![0,0,0,0,0,1,0],![0,0,0,0,0,0,1],![2,2,2,0,0,2,2],![0,2,2,2,0,0,2],![2,0,1,1,2,2,0],![0,2,0,1,2,2,2],![0,0,2,0,2,2,2]],![![0,0,0,0,0,0,1],![2,2,2,0,0,2,2],![0,2,2,2,0,0,2],![0,0,2,2,0,0,0],![0,2,0,1,2,2,2],![0,0,2,0,2,2,2],![0,0,0,2,0,2,2]]]

def low16 : Base→+*ZMod 16 :=
  ZMod.castHom (show (16:ℕ)∣M by decide) (ZMod 16)

private abbrev weightCheck (i j k:Fin 7) : Prop :=
    2^(2-div2 i-div2 j+div2 k)*(low16 (smallPowers ⟨i.val+j.val,by omega⟩ k)) =
      4*((weightTable i j k).val:ZMod 16)

private theorem w00 (k:Fin 7) : weightCheck 0 0 k := by
  fin_cases k <;> decide +kernel
private theorem w01 (k:Fin 7) : weightCheck 0 1 k := by
  fin_cases k <;> decide +kernel
private theorem w02 (k:Fin 7) : weightCheck 0 2 k := by
  fin_cases k <;> decide +kernel
private theorem w03 (k:Fin 7) : weightCheck 0 3 k := by
  fin_cases k <;> decide +kernel
private theorem w04 (k:Fin 7) : weightCheck 0 4 k := by
  fin_cases k <;> decide +kernel
private theorem w05 (k:Fin 7) : weightCheck 0 5 k := by
  fin_cases k <;> decide +kernel
private theorem w06 (k:Fin 7) : weightCheck 0 6 k := by
  fin_cases k <;> decide +kernel

private theorem w0 (j k:Fin 7) : weightCheck 0 j k := by
  fin_cases j
  · exact w00 k
  · exact w01 k
  · exact w02 k
  · exact w03 k
  · exact w04 k
  · exact w05 k
  · exact w06 k

private theorem w10 (k:Fin 7) : weightCheck 1 0 k := by
  fin_cases k <;> decide +kernel
private theorem w11 (k:Fin 7) : weightCheck 1 1 k := by
  fin_cases k <;> decide +kernel
private theorem w12 (k:Fin 7) : weightCheck 1 2 k := by
  fin_cases k <;> decide +kernel
private theorem w13 (k:Fin 7) : weightCheck 1 3 k := by
  fin_cases k <;> decide +kernel
private theorem w14 (k:Fin 7) : weightCheck 1 4 k := by
  fin_cases k <;> decide +kernel
private theorem w15 (k:Fin 7) : weightCheck 1 5 k := by
  fin_cases k <;> decide +kernel
private theorem w16 (k:Fin 7) : weightCheck 1 6 k := by
  fin_cases k <;> decide +kernel

private theorem w1 (j k:Fin 7) : weightCheck 1 j k := by
  fin_cases j
  · exact w10 k
  · exact w11 k
  · exact w12 k
  · exact w13 k
  · exact w14 k
  · exact w15 k
  · exact w16 k

private theorem w20 (k:Fin 7) : weightCheck 2 0 k := by
  fin_cases k <;> decide +kernel
private theorem w21 (k:Fin 7) : weightCheck 2 1 k := by
  fin_cases k <;> decide +kernel
private theorem w22 (k:Fin 7) : weightCheck 2 2 k := by
  fin_cases k <;> decide +kernel
private theorem w23 (k:Fin 7) : weightCheck 2 3 k := by
  fin_cases k <;> decide +kernel
private theorem w24 (k:Fin 7) : weightCheck 2 4 k := by
  fin_cases k <;> decide +kernel
private theorem w25 (k:Fin 7) : weightCheck 2 5 k := by
  fin_cases k <;> decide +kernel
private theorem w26 (k:Fin 7) : weightCheck 2 6 k := by
  fin_cases k <;> decide +kernel

private theorem w2 (j k:Fin 7) : weightCheck 2 j k := by
  fin_cases j
  · exact w20 k
  · exact w21 k
  · exact w22 k
  · exact w23 k
  · exact w24 k
  · exact w25 k
  · exact w26 k

private theorem w30 (k:Fin 7) : weightCheck 3 0 k := by
  fin_cases k <;> decide +kernel
private theorem w31 (k:Fin 7) : weightCheck 3 1 k := by
  fin_cases k <;> decide +kernel
private theorem w32 (k:Fin 7) : weightCheck 3 2 k := by
  fin_cases k <;> decide +kernel
private theorem w33 (k:Fin 7) : weightCheck 3 3 k := by
  fin_cases k <;> decide +kernel
private theorem w34 (k:Fin 7) : weightCheck 3 4 k := by
  fin_cases k <;> decide +kernel
private theorem w35 (k:Fin 7) : weightCheck 3 5 k := by
  fin_cases k <;> decide +kernel
private theorem w36 (k:Fin 7) : weightCheck 3 6 k := by
  fin_cases k <;> decide +kernel

private theorem w3 (j k:Fin 7) : weightCheck 3 j k := by
  fin_cases j
  · exact w30 k
  · exact w31 k
  · exact w32 k
  · exact w33 k
  · exact w34 k
  · exact w35 k
  · exact w36 k

private theorem w40 (k:Fin 7) : weightCheck 4 0 k := by
  fin_cases k <;> decide +kernel
private theorem w41 (k:Fin 7) : weightCheck 4 1 k := by
  fin_cases k <;> decide +kernel
private theorem w42 (k:Fin 7) : weightCheck 4 2 k := by
  fin_cases k <;> decide +kernel
private theorem w43 (k:Fin 7) : weightCheck 4 3 k := by
  fin_cases k <;> decide +kernel
private theorem w44 (k:Fin 7) : weightCheck 4 4 k := by
  fin_cases k <;> decide +kernel
private theorem w45 (k:Fin 7) : weightCheck 4 5 k := by
  fin_cases k <;> decide +kernel
private theorem w46 (k:Fin 7) : weightCheck 4 6 k := by
  fin_cases k <;> decide +kernel

private theorem w4 (j k:Fin 7) : weightCheck 4 j k := by
  fin_cases j
  · exact w40 k
  · exact w41 k
  · exact w42 k
  · exact w43 k
  · exact w44 k
  · exact w45 k
  · exact w46 k

private theorem w50 (k:Fin 7) : weightCheck 5 0 k := by
  fin_cases k <;> decide +kernel
private theorem w51 (k:Fin 7) : weightCheck 5 1 k := by
  fin_cases k <;> decide +kernel
private theorem w52 (k:Fin 7) : weightCheck 5 2 k := by
  fin_cases k <;> decide +kernel
private theorem w53 (k:Fin 7) : weightCheck 5 3 k := by
  fin_cases k <;> decide +kernel
private theorem w54 (k:Fin 7) : weightCheck 5 4 k := by
  fin_cases k <;> decide +kernel
private theorem w55 (k:Fin 7) : weightCheck 5 5 k := by
  fin_cases k <;> decide +kernel
private theorem w56 (k:Fin 7) : weightCheck 5 6 k := by
  fin_cases k <;> decide +kernel

private theorem w5 (j k:Fin 7) : weightCheck 5 j k := by
  fin_cases j
  · exact w50 k
  · exact w51 k
  · exact w52 k
  · exact w53 k
  · exact w54 k
  · exact w55 k
  · exact w56 k

private theorem w60 (k:Fin 7) : weightCheck 6 0 k := by
  fin_cases k <;> decide +kernel
private theorem w61 (k:Fin 7) : weightCheck 6 1 k := by
  fin_cases k <;> decide +kernel
private theorem w62 (k:Fin 7) : weightCheck 6 2 k := by
  fin_cases k <;> decide +kernel
private theorem w63 (k:Fin 7) : weightCheck 6 3 k := by
  fin_cases k <;> decide +kernel
private theorem w64 (k:Fin 7) : weightCheck 6 4 k := by
  fin_cases k <;> decide +kernel
private theorem w65 (k:Fin 7) : weightCheck 6 5 k := by
  fin_cases k <;> decide +kernel
private theorem w66 (k:Fin 7) : weightCheck 6 6 k := by
  fin_cases k <;> decide +kernel

private theorem w6 (j k:Fin 7) : weightCheck 6 j k := by
  fin_cases j
  · exact w60 k
  · exact w61 k
  · exact w62 k
  · exact w63 k
  · exact w64 k
  · exact w65 k
  · exact w66 k

theorem checked_weight (i j k:Fin 7) :
    2^(2-div2 i-div2 j+div2 k)*(low16 (smallPowers ⟨i.val+j.val,by omega⟩ k)) =
      4*((weightTable i j k).val:ZMod 16) := by
  change weightCheck i j k
  fin_cases i
  · exact w0 j k
  · exact w1 j k
  · exact w2 j k
  · exact w3 j k
  · exact w4 j k
  · exact w5 j k
  · exact w6 j k

theorem square_table (a:Coeff) (k:Fin 7) :
    (∑ i:Fin 7, ∑ j:Fin 7, a i*a j*weightTable i j k)=square a k := by
  have hz : (4:ZMod 4)=0 := by decide +kernel
  fin_cases k
  · simp [Fin.sum_univ_seven,weightTable,square] <;>
      linear_combination (a 1*a 6 + a 2*a 5 + a 3*a 4 + a 4*a 5) * hz
  · simp [Fin.sum_univ_seven,weightTable,square] <;>
      linear_combination (a 1*a 6 + a 2*a 5 + a 2*a 6 + a 3*a 4 + a 3*a 5 + a 4*a 6) * hz
  · simp [Fin.sum_univ_seven,weightTable,square] <;>
      linear_combination (a 1*a 6 + a 2*a 5 + a 2*a 6 + a 3*a 4 + a 3*a 5 + a 3*a 6 + a 5*a 6) * hz
  · simp [Fin.sum_univ_seven,weightTable,square] <;>
      linear_combination (a 2*a 6 + a 3*a 5 + a 3*a 6) * hz
  · simp [Fin.sum_univ_seven,weightTable,square] <;>
      linear_combination (a 1*a 3 + a 4*a 5 + a 4*a 6 + a 5*a 6) * hz
  · simp [Fin.sum_univ_seven,weightTable,square] <;>
      linear_combination (a 1*a 6 + a 2*a 3 + a 2*a 5 + a 3*a 4 + a 4*a 5 + a 4*a 6 + a 5*a 6) * hz
  · simp [Fin.sum_univ_seven,weightTable,square] <;>
      linear_combination (a 1*a 6 + a 2*a 5 + a 2*a 6 + a 3*a 4 + a 3*a 5 + a 4*a 6 + a 5*a 6) * hz

/-- Multiplying by four in modulus sixteen detects the low two bits. -/
theorem four_cancel_low (a b:ZMod 16) (h:4*a=4*b) :
    ZMod.castHom (show (4:ℕ)∣16 by decide) (ZMod 4) a =
      ZMod.castHom (show (4:ℕ)∣16 by decide) (ZMod 4) b := by
  exact (by decide +kernel :
    ∀ x y:ZMod 16, 4*x=4*y →
      ZMod.castHom (show (4:ℕ)∣16 by decide) (ZMod 4) x =
      ZMod.castHom (show (4:ℕ)∣16 by decide) (ZMod 4) y) a b h

end FctCubeSeven.GridFrames.C10Dyadic

end JoinC10DyadicSquareTableDraft

section JoinC10DyadicProductDraft

/-! Connect the 32 finite exclusion rows to explicit products of the five
    checked generator coordinates in the weighted multiplication table. -/
namespace FctCubeSeven.GridFrames.C10Dyadic

open scoped BigOperators

noncomputable section

def mulFour (a b:Coeff) (k:Fin 7) : ZMod 4 :=
  ∑ i:Fin 7,∑ j:Fin 7,a i*b j*weightTable i j k

def oneFour : Coeff := ![1,0,0,0,0,0,0]

def chooseFactor (b:Bool) (a:Coeff) := if b then a else oneFour

def e0 (u:Fin 8) : Bool := decide (4 ≤ u.val)
def e1 (u:Fin 8) : Bool := decide (u.val / 2 % 2 = 1)
def e2 (u:Fin 8) : Bool := decide (u.val % 2 = 1)
def b0 (b:Fin 4) : Bool := decide (2 ≤ b.val)
def b1 (b:Fin 4) : Bool := decide (b.val % 2 = 1)

def classProd (u:Fin 8) (b:Fin 4) : Coeff :=
  mulFour (mulFour (mulFour (mulFour (chooseFactor (e0 u) (generators 0))
    (chooseFactor (e1 u) (generators 1))) (chooseFactor (e2 u) (generators 2)))
    (chooseFactor (b0 b) (generators 3))) (chooseFactor (b1 b) (generators 4))

private def step0 : Fin 8→Coeff := ![![1,0,0,0,0,0,0],![1,0,0,0,0,0,0],![3,0,0,3,2,1,0],![3,0,0,3,2,1,0],![3,0,3,0,3,2,1],![3,0,3,0,3,2,1],![3,2,2,0,3,3,1],![3,2,2,0,3,3,1]]
private def step1 : Fin 8→Coeff := ![![1,0,0,0,0,0,0],![1,1,2,2,3,2,0],![3,0,0,3,2,1,0],![3,3,1,0,3,1,1],![3,0,3,0,3,2,1],![3,2,0,3,2,1,3],![3,2,2,0,3,3,1],![1,0,0,3,0,2,1]]
private def step2 : Fin 8→Fin 4→Coeff := ![![![1,0,0,0,0,0,0],![1,0,0,0,0,0,0],![1,0,3,0,1,3,2],![1,0,3,0,1,3,2]],![![1,1,2,2,3,2,0],![1,1,2,2,3,2,0],![1,2,3,1,2,2,3],![1,2,3,1,2,2,3]],![![3,0,0,3,2,1,0],![3,0,0,3,2,1,0],![1,2,0,1,1,0,2],![1,2,0,1,1,0,2]],![![3,3,1,0,3,1,1],![3,3,1,0,3,1,1],![1,2,3,0,2,1,1],![1,2,3,0,2,1,1]],![![3,0,3,0,3,2,1],![3,0,3,0,3,2,1],![1,3,0,3,2,1,2],![1,3,0,3,2,1,2]],![![3,2,0,3,2,1,3],![3,2,0,3,2,1,3],![1,0,0,0,1,2,1],![1,0,0,0,1,2,1]],![![3,2,2,0,3,3,1],![3,2,2,0,3,3,1],![3,3,0,1,0,0,1],![3,3,0,1,0,0,1]],![![1,0,0,3,0,2,1],![1,0,0,3,0,2,1],![3,0,1,0,1,1,1],![3,0,1,0,1,1,1]]]

private abbrev stepCheck0 (u:Fin 8) : Prop :=
  mulFour (chooseFactor (e0 u) (generators 0)) (chooseFactor (e1 u) (generators 1))=step0 u

private theorem stepCert00 : stepCheck0 0 := by
  decide +kernel
private theorem stepCert01 : stepCheck0 1 := by
  decide +kernel
private theorem stepCert02 : stepCheck0 2 := by
  decide +kernel
private theorem stepCert03 : stepCheck0 3 := by
  decide +kernel
private theorem stepCert04 : stepCheck0 4 := by
  decide +kernel
private theorem stepCert05 : stepCheck0 5 := by
  decide +kernel
private theorem stepCert06 : stepCheck0 6 := by
  decide +kernel
private theorem stepCert07 : stepCheck0 7 := by
  decide +kernel

private theorem checked_step0 (u:Fin 8) :
    mulFour (chooseFactor (e0 u) (generators 0)) (chooseFactor (e1 u) (generators 1))=step0 u := by
  change stepCheck0 u
  fin_cases u
  · exact stepCert00
  · exact stepCert01
  · exact stepCert02
  · exact stepCert03
  · exact stepCert04
  · exact stepCert05
  · exact stepCert06
  · exact stepCert07

private abbrev stepCheck1 (u:Fin 8) : Prop :=
  mulFour (step0 u) (chooseFactor (e2 u) (generators 2))=step1 u

private theorem stepCert10 : stepCheck1 0 := by
  decide +kernel
private theorem stepCert11 : stepCheck1 1 := by
  decide +kernel
private theorem stepCert12 : stepCheck1 2 := by
  decide +kernel
private theorem stepCert13 : stepCheck1 3 := by
  decide +kernel
private theorem stepCert14 : stepCheck1 4 := by
  decide +kernel
private theorem stepCert15 : stepCheck1 5 := by
  decide +kernel
private theorem stepCert16 : stepCheck1 6 := by
  decide +kernel
private theorem stepCert17 : stepCheck1 7 := by
  decide +kernel

private theorem checked_step1 (u:Fin 8) :
    mulFour (step0 u) (chooseFactor (e2 u) (generators 2))=step1 u := by
  change stepCheck1 u
  fin_cases u
  · exact stepCert10
  · exact stepCert11
  · exact stepCert12
  · exact stepCert13
  · exact stepCert14
  · exact stepCert15
  · exact stepCert16
  · exact stepCert17

private abbrev stepCheck2 (u:Fin 8) (b:Fin 4) : Prop :=
  mulFour (step1 u) (chooseFactor (b0 b) (generators 3))=step2 u b

private theorem stepCert20 (b:Fin 4) : stepCheck2 0 b := by
  fin_cases b <;> decide +kernel
private theorem stepCert21 (b:Fin 4) : stepCheck2 1 b := by
  fin_cases b <;> decide +kernel
private theorem stepCert22 (b:Fin 4) : stepCheck2 2 b := by
  fin_cases b <;> decide +kernel
private theorem stepCert23 (b:Fin 4) : stepCheck2 3 b := by
  fin_cases b <;> decide +kernel
private theorem stepCert24 (b:Fin 4) : stepCheck2 4 b := by
  fin_cases b <;> decide +kernel
private theorem stepCert25 (b:Fin 4) : stepCheck2 5 b := by
  fin_cases b <;> decide +kernel
private theorem stepCert26 (b:Fin 4) : stepCheck2 6 b := by
  fin_cases b <;> decide +kernel
private theorem stepCert27 (b:Fin 4) : stepCheck2 7 b := by
  fin_cases b <;> decide +kernel

private theorem checked_step2 (u:Fin 8) (b:Fin 4) :
    mulFour (step1 u) (chooseFactor (b0 b) (generators 3))=step2 u b := by
  change stepCheck2 u b
  fin_cases u
  · exact stepCert20 b
  · exact stepCert21 b
  · exact stepCert22 b
  · exact stepCert23 b
  · exact stepCert24 b
  · exact stepCert25 b
  · exact stepCert26 b
  · exact stepCert27 b

private abbrev stepCheck3 (u:Fin 8) (b:Fin 4) : Prop :=
  mulFour (step2 u b) (chooseFactor (b1 b) (generators 4))=classCell u b

private theorem stepCert30 (b:Fin 4) : stepCheck3 0 b := by
  fin_cases b <;> decide +kernel
private theorem stepCert31 (b:Fin 4) : stepCheck3 1 b := by
  fin_cases b <;> decide +kernel
private theorem stepCert32 (b:Fin 4) : stepCheck3 2 b := by
  fin_cases b <;> decide +kernel
private theorem stepCert33 (b:Fin 4) : stepCheck3 3 b := by
  fin_cases b <;> decide +kernel
private theorem stepCert34 (b:Fin 4) : stepCheck3 4 b := by
  fin_cases b <;> decide +kernel
private theorem stepCert35 (b:Fin 4) : stepCheck3 5 b := by
  fin_cases b <;> decide +kernel
private theorem stepCert36 (b:Fin 4) : stepCheck3 6 b := by
  fin_cases b <;> decide +kernel
private theorem stepCert37 (b:Fin 4) : stepCheck3 7 b := by
  fin_cases b <;> decide +kernel

private theorem checked_step3 (u:Fin 8) (b:Fin 4) :
    mulFour (step2 u b) (chooseFactor (b1 b) (generators 4))=classCell u b := by
  change stepCheck3 u b
  fin_cases u
  · exact stepCert30 b
  · exact stepCert31 b
  · exact stepCert32 b
  · exact stepCert33 b
  · exact stepCert34 b
  · exact stepCert35 b
  · exact stepCert36 b
  · exact stepCert37 b

theorem verified_product (u:Fin 8) (b:Fin 4) : classProd u b=classCell u b := by
  rw [classProd,checked_step0,checked_step1,checked_step2,checked_step3]

def mask3 (u v w:Bool) : Fin 8 :=
  ⟨(if u then 4 else 0)+(if v then 2 else 0)+(if w then 1 else 0),by
    cases u <;> cases v <;> cases w <;> decide⟩

def mask2 (u v:Bool) : Fin 4 :=
  ⟨(if u then 2 else 0)+(if v then 1 else 0),by cases u <;> cases v <;> decide⟩

theorem mask3_read (u v w:Bool) :
    e0 (mask3 u v w)=u ∧ e1 (mask3 u v w)=v ∧ e2 (mask3 u v w)=w := by
  cases u <;> cases v <;> cases w <;> decide +kernel

theorem mask2_read (u v:Bool) : b0 (mask2 u v)=u ∧ b1 (mask2 u v)=v := by
  cases u <;> cases v <;> decide +kernel

end
end FctCubeSeven.GridFrames.C10Dyadic

end JoinC10DyadicProductDraft
