import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin

section JoinC10DyadicResidueDraft

/-!
A small exact obstruction in the seven coefficient coordinates modulo four.
Only the all-zero combination of the three global-unit masks and the two
local point masks can be a square. This does not assert that an arbitrary
dyadic field element has these coefficients; that requires its separate
normalized octic/lattice comparison theorem.
-/
namespace FctCubeSeven.GridFrames.C10Dyadic

abbrev Coeff := Fin 7 → ZMod 4

/-- Residue coordinates of the three global units followed by the two local divisors. -/
def generators : Fin 5 → Coeff := ![![3,0,3,0,3,2,1],![3,0,0,3,2,1,0],![1,1,2,2,3,2,0],![1,0,3,0,1,3,2],![1,1,3,1,1,2,0]]

/-- Coefficients of the square in the weighted power basis; no square roots are assumed. -/
def square (x:Coeff) : Coeff :=
  ![(x 0)^2+2*(x 4)^2,2*x 0*x 1+3*(x 4)^2+2*(x 5)^2,2*x 0*x 2+(x 1)^2+(x 4)^2+2*x 4*x 5,2*x 0*x 3+2*x 1*x 2+3*(x 4)^2+2*x 4*x 5+2*x 4*x 6+(x 5)^2+2*(x 6)^2,2*x 0*x 4+2*(x 2)^2+2*(x 5)^2,2*x 0*x 5+2*x 1*x 4+2*(x 4)^2+2*(x 5)^2+2*(x 6)^2,2*x 0*x 6+2*x 1*x 5+2*x 2*x 4+2*(x 3)^2+(x 4)^2+2*(x 5)^2+2*(x 6)^2]

/-- Rows enumerate global masks in binary order 000, ..., 111;
    columns enumerate the two local tests in order 00, 01, 10, 11. -/
def classCell : Fin 8 → Fin 4 → Coeff :=
  ![![![1,0,0,0,0,0,0],![1,1,3,1,1,2,0],![1,0,3,0,1,3,2],![1,2,2,2,2,0,2]],
    ![![1,1,2,2,3,2,0],![1,1,3,1,2,0,0],![1,2,3,1,2,2,3],![1,1,0,2,1,2,2]],
    ![![3,0,0,3,2,1,0],![1,3,2,1,1,1,1],![1,2,0,1,1,0,2],![3,2,0,3,0,1,0]],
    ![![3,3,1,0,3,1,1],![1,3,3,2,2,3,1],![1,2,3,0,2,1,1],![3,3,1,2,1,1,3]],
    ![![3,0,3,0,3,2,1],![1,0,3,0,2,1,2],![1,3,0,3,2,1,2],![3,0,3,2,1,0,1]],
    ![![3,2,0,3,2,1,3],![3,3,2,2,3,3,2],![1,0,0,0,1,2,1],![3,0,0,1,0,1,3]],
    ![![3,2,2,0,3,3,1],![1,2,1,2,2,2,2],![3,3,0,1,0,0,1],![3,2,0,2,1,1,1]],
    ![![1,0,0,3,0,2,1],![1,1,1,3,1,0,1],![3,0,1,0,1,1,1],![1,2,2,3,2,2,3]]]

def odd (a:ZMod 4) : Bool := decide (a.val % 2 = 1)

def bit (e:Bool) : ZMod 4 := if e then 1 else 0

private theorem parity_diag : ∀ a:ZMod 4, a^2=(bit (odd a))^2 := by decide +kernel

private theorem parity_cross : ∀ a b:ZMod 4, 2*a*b=2*bit (odd a)*bit (odd b) := by decide +kernel

theorem square_parity (x:Coeff) : square x=square (fun i=>bit (odd (x i))) := by
  have hd (i:Fin 7) := parity_diag (x i)
  have hc (i j:Fin 7) := parity_cross (x i) (x j)
  funext j
  fin_cases j <;> simp only [square,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_succ,hd,hc]

private theorem odd_first : ∀ a b:ZMod 4, odd (a^2+2*b^2)=true → odd a=true := by
  decide +kernel

private theorem odd_cells (u:Fin 8) (b:Fin 4) : odd (classCell u b 0)=true := by
  fin_cases u <;> fin_cases b <;> decide +kernel

set_option maxHeartbeats 3000000 in
theorem binary_square_check (u:Fin 8) (b:Fin 4) :
    ∀ x:Fin 7→Bool, x 0=true → square (fun j=>bit (x j))=classCell u b → u=0 ∧ b=0 := by
  fin_cases u <;> fin_cases b <;> decide +kernel

theorem square_only_zero (u:Fin 8) (b:Fin 4) {x:Coeff}
    (hs:square x=classCell u b) : u=0 ∧ b=0 := by
  have h : odd ((x 0)^2+2*(x 4)^2)=true := by
    have hh := congrArg (fun a:Coeff => odd (a 0)) hs
    exact hh.trans (odd_cells u b)
  exact binary_square_check u b (fun j=>odd (x j)) (odd_first _ _ h)
    ((square_parity x).symm.trans hs)

end FctCubeSeven.GridFrames.C10Dyadic

end JoinC10DyadicResidueDraft

section JoinC10DyadicCoeffsDraft

/-! Large precision data for the five normalized C10 residues.
    All integer divisions are expressed as divisibility of checked
    coefficients, not performed inside the dyadic field by assertion. -/
namespace FctCubeSeven.GridFrames.C10Dyadic

open scoped BigOperators

abbrev M := 2^72
abbrev Base := ZMod M
abbrev Vec := Fin 7 → Base

def alphaSeed : Base := 787897074720419471613

def betaSeed : Fin 2 → Base := ![1577912625616630911426,2864030884970668728015]

def poly : Fin 5 → Fin 8 → Base :=
  ![![138,4722366482869645213528,98,4722366482869645213640,4722366482869645213689,14,7,4722366482869645213692],
    ![30,84,4722366482869645213436,90,50,4722366482869645213685,4722366482869645213690,5],
    ![474,1554,4722366482869645211288,308,385,4722366482869645213640,4722366482869645213626,31],
    ![3671563110634680942592,4208637881042859720704,2109279384926501142528,1226199003579285864448,3633949713029752881152,670928107090420760576,1304055114527986991104,815048480011205787648],
    ![859276072370417581056,2428296075882267198208,2366092288730553154304,4235480771327161648256,4163705819931800781184,807371311247130326528,1834495818654196897344,1949621316649555111872]]

/-- Coefficients below the monic term in the degree-seven factor. -/
def septic : Vec := ![1837964602604939826172,524893870333080443556,1076001040691266970436,719188567584359854456,1188630045973325319384,2911524285033076496146,787897074720419471610]

def originalCoeffs : Fin 9 → Base := ![4722366482869645213684,4722366482869645213672,112,4722366482869645213612,0,14,0,4722366482869645213693,1]

/-- Checked synthetic division of the octic by its simple root. -/
theorem synthetic (i:Fin 7) :
    septic i = originalCoeffs ⟨i.val+1,by omega⟩ +
      alphaSeed*(if h:i.val=6 then 1 else septic ⟨i.val+1,by omega⟩) := by
  fin_cases i <;> decide +kernel

theorem synthetic_const : originalCoeffs 0= -(alphaSeed*septic 0) := by decide +kernel

def mulT (v:Vec) (i:Fin 7) :=
  (if hi : i.val=0 then 0 else v ⟨i.val-1,by omega⟩)-v 6*septic i

def smallPowers : Fin 13 → Vec :=
  ![![1,0,0,0,0,0,0],
    ![0,1,0,0,0,0,0],
    ![0,0,1,0,0,0,0],
    ![0,0,0,1,0,0,0],
    ![0,0,0,0,1,0,0],
    ![0,0,0,0,0,1,0],
    ![0,0,0,0,0,0,1],
    ![2884401880264705387524,4197472612536564770140,3646365442178378243260,4003177915285285359240,3533736436896319894312,1810842197836568717550,3934469408149225742086],
    ![3930839157924470948888,3147684871870403883052,1494363360795844302276,2564800780116565650412,1156476344949669255544,710160110640060938940,2358675258708386798866],
    ![2347784508034122419272,4720688132741566435472,4483090082387532906852,2972035857480051737428,3469429034849007766716,2130480331920182816820,2353659293255515182888],
    ![4440659063353653542048,2621112651409244661416,179085919622465024496,95281587142612319908,3437275333825351702932,4651482640396812473324,3924437477243482510116],
    ![791527324945174264976,1574681610999241331088,3228003122073800910104,2157565702753079563536,3565890137919975958596,4012206372229584274700,2363691224161258414788],
    ![4011231558328672074512,3157754972638876552960,2930021763688518142336,3622051566714836079928,3951734550203848724400,2094377567727899679356,2403818947784231342500]]

theorem small_zero : smallPowers 0=![1,0,0,0,0,0,0] := by decide +kernel

theorem small_succ (i:Fin 12) :
    mulT (smallPowers i.castSucc)=smallPowers i.succ := by
  fin_cases i <;> decide +kernel

def product (v w:Vec) (i:Fin 7) : Base :=
  ∑ a:Fin 7, ∑ b:Fin 7, v a*w b*smallPowers ⟨a.val+b.val,by omega⟩ i

def largePowers : Fin 10 → Vec :=
  ![![0,1,0,0,0,0,0],
    ![0,0,1,0,0,0,0],
    ![0,0,0,0,1,0,0],
    ![3930839157924470948888,3147684871870403883052,1494363360795844302276,2564800780116565650412,1156476344949669255544,710160110640060938940,2358675258708386798866],
    ![475302012948973479616,1533971488169773497280,3948087409077189143056,3311143872750089635264,2805217176336905648176,2373530635308552339120,2977201003889898621344],
    ![1981327419995961421824,1165830096732829658112,4023502660479245212672,2272785491087003230208,999215741034425613568,3205198011094640532480,3575944583732922867712],
    ![837709235439611150336,2290260626219559813120,523429496835674472448,2773792388456567799808,3485125687628093980672,96342508339499106304,2778785269127172456448],
    ![327637551464629403648,3782037261735843332096,4482021978506946150400,4160961558003524304896,2798023359545590415360,3034508647708900720640,1709259116760709201920],
    ![608890694455818977280,3504853593366070296576,1778709786980039786496,2500802380504533827584,127633129426802180096,1884788258629660704768,484049015676579348480],
    ![2624040082302310547456,3638802347029113602048,314603541486119157760,3666647963887168651264,861366849709633699840,1242269930181472813056,47506890967683694592]]

theorem large_one : largePowers 0=smallPowers 1 := by decide +kernel

private abbrev twiceCheck (i:Fin 6) : Prop :=
    product (largePowers ⟨i.val,by omega⟩) (largePowers ⟨i.val,by omega⟩)=
      largePowers ⟨i.val+1,by omega⟩

private theorem twice0 : twiceCheck 0 := by decide +kernel
private theorem twice1 : twiceCheck 1 := by decide +kernel
private theorem twice2 : twiceCheck 2 := by decide +kernel
private theorem twice3 : twiceCheck 3 := by decide +kernel
private theorem twice4 : twiceCheck 4 := by decide +kernel
private theorem twice5 : twiceCheck 5 := by decide +kernel


theorem large_twice (i:Fin 6) :
    product (largePowers ⟨i.val,by omega⟩) (largePowers ⟨i.val,by omega⟩)=
      largePowers ⟨i.val+1,by omega⟩ := by
  change twiceCheck i
  fin_cases i
  · exact twice0
  · exact twice1
  · exact twice2
  · exact twice3
  · exact twice4
  · exact twice5

theorem large_sum₁ : product (largePowers 6) (largePowers 5)=largePowers 7 := by decide +kernel
theorem large_sum₂ : product (largePowers 7) (largePowers 4)=largePowers 8 := by decide +kernel
theorem large_sum₃ : product (largePowers 8) (largePowers 3)=largePowers 9 := by decide +kernel

def atRoot (i:Fin 5) : Base := ∑ j:Fin 8, poly i j*alphaSeed^j.val

def highShift : Fin 5 → ℕ := ![0,0,0,30,2]

def rootVal : Fin 5 → ℕ := ![1,1,1,20,8]

def lowEval (i:Fin 5) (j:Fin 7) : Base :=
  ∑ l:Fin 8, poly i l*smallPowers ⟨l.val,by omega⟩ j

def highEval (i:Fin 5) : Vec :=
  if i=3 then product (largePowers 9) (lowEval i)
  else if i=4 then product (largePowers 3) (lowEval i)
  else lowEval i

def div2 (j:Fin 7) : ℕ := 2*j.val/7

def difference (i:Fin 5) (j:Fin 7) : Base :=
  2*highEval i j-2^highShift i*atRoot i*(generators i j).val*2^(1-div2 j)

theorem atRoot_order (i:Fin 5) : 2^(rootVal i)∣(atRoot i).val ∧
    ¬ 2^(rootVal i+1)∣(atRoot i).val := by
  fin_cases i <;> decide +kernel

private abbrev coeffCheck (i:Fin 5) (j:Fin 7) : Prop :=
  2^(highShift i+rootVal i+3-div2 j)∣(difference i j).val

private theorem coeffRow0 (j:Fin 7) : coeffCheck 0 j := by
  fin_cases j <;> decide +kernel

private theorem coeffRow1 (j:Fin 7) : coeffCheck 1 j := by
  fin_cases j <;> decide +kernel

private theorem coeffRow2 (j:Fin 7) : coeffCheck 2 j := by
  fin_cases j <;> decide +kernel

private theorem coeffRow3 (j:Fin 7) : coeffCheck 3 j := by
  fin_cases j <;> decide +kernel

private theorem coeffRow4 (j:Fin 7) : coeffCheck 4 j := by
  fin_cases j <;> decide +kernel

theorem coeffs_checked (i:Fin 5) (j:Fin 7) :
    2^(highShift i+rootVal i+3-div2 j)∣(difference i j).val := by
  change coeffCheck i j
  fin_cases i
  · exact coeffRow0 j
  · exact coeffRow1 j
  · exact coeffRow2 j
  · exact coeffRow3 j
  · exact coeffRow4 j

end FctCubeSeven.GridFrames.C10Dyadic

end JoinC10DyadicCoeffsDraft
