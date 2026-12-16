import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The three degree-zero dyadic test points for the seventh curve
come from simple Hensel roots, including the replacement third point. -/
namespace FctCubeSeven.C7.Dyadic

open Polynomial

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

def chartX : Fin 3 → ℤ := ![2,2,-3]
def chartY : Fin 3 → ℤ := ![2,-1,1]
def chartZ : Fin 3 → ℤ := ![-1,3,-3]
def stride : Fin 3 → ℤ := ![8,8,4]
def factor : Fin 3 → ℤ := ![32,16,16]

def curve {R : Type} [CommRing R] (x y z : R) : R :=
  -3*x^4-6*x^3*z+6*x^2*y^2-6*x^2*y*z+15*x^2*z^2-4*x*y^3
    -6*x*y*z^2-4*x*z^3+6*y^2*z^2-6*y*z^3

def cubic : Fin 3 → ℤ[X] := ![(C (5 : ℤ) + C (-69 : ℤ)*X^1 + C (240 : ℤ)*X^2 + C (-320 : ℤ)*X^3),(C (35 : ℤ) + C (195 : ℤ)*X^1 + C (240 : ℤ)*X^2 + C (-64 : ℤ)*X^3),(C (48 : ℤ) + C (-171 : ℤ)*X^1 + C (105 : ℤ)*X^2 + C (24 : ℤ)*X^3)]
def centre : Fin 3 → ℤ := ![594312881,648942031,2098080656]
private def shifted : Fin 3 → ℤ[X] := ![(C (-62559826748164418936 : ℤ) + C (-339079488216349171749 : ℤ)*X^1 + C (-612613052739071508480 : ℤ)*X^2 + C (-368934881474191032320 : ℤ)*X^3),(C (-16289127121030393796 : ℤ) + C (-80856145531401577437 : ℤ)*X^1 + C (-133784870149253234688 : ℤ)*X^2 + C (-73786976294838206464 : ℤ)*X^3),(C (206432423729910439914 : ℤ) + C (316939856054457041781 : ℤ)*X^1 + C (162201380546766962688 : ℤ)*X^2 + C (27670116110564327424 : ℤ)*X^3)]
private def constant : Fin 3 → ℤ := ![-62559826748164418936,-16289127121030393796,206432423729910439914]
private def linear : Fin 3 → ℤ := ![-339079488216349171749,-80856145531401577437,316939856054457041781]

theorem chart_equation {R : Type} [CommRing R] (i : Fin 3) (w : R) :
    curve (chartX i : R) (chartY i : R) ((chartZ i : R)+(stride i : R)*w)
      = (factor i : R)*(cubic i).aeval w := by
  fin_cases i <;>
    simp [curve,chartX,chartY,chartZ,stride,factor,cubic,aeval_X,map_ofNat] <;> ring

private theorem scaled (j : Fin 3) :
    (cubic j).comp (C (centre j)+C ((2:ℤ)^30)*X)=C ((2:ℤ)^30)*shifted j := by
  fin_cases j <;> simp [cubic,shifted,centre,add_comp,mul_comp,pow_comp] <;> ring

private theorem atZero (j : Fin 3) : (shifted j).aeval (0:ℤ_[2])=(constant j:ℤ_[2]) := by
  fin_cases j <;> simp [shifted,constant,map_ofNat]

private theorem derivZero (j : Fin 3) :
    (shifted j).derivative.aeval (0:ℤ_[2])=(linear j:ℤ_[2]) := by
  fin_cases j <;> simp [shifted,linear,derivative_mul,derivative_pow,map_ofNat]

private theorem constant_even (j : Fin 3) : (2:ℤ)∣constant j := by
  fin_cases j <;> decide +kernel

private theorem linear_odd (j : Fin 3) : ¬ (2:ℤ)∣linear j := by
  fin_cases j <;> decide +kernel

theorem root_near (j : Fin 3) :
    ∃ w : ℤ_[2], (cubic j).aeval ((centre j:ℤ_[2])+2^30*w)=0 := by
  have hB : ‖(linear j:ℤ_[2])‖=1 := le_antisymm (PadicInt.norm_le_one _)
    (le_of_not_gt (mt (PadicInt.norm_int_lt_one_iff_dvd (linear j)).mp (linear_odd j)))
  have h : ‖(shifted j).aeval (0:ℤ_[2])‖ < ‖(shifted j).derivative.aeval (0:ℤ_[2])‖^2 := by
    rw [atZero,derivZero,hB,one_pow]
    exact (PadicInt.norm_int_lt_one_iff_dvd _).mpr (constant_even j)
  obtain ⟨u,hu,_⟩ := hensels_lemma h
  have he := congrArg (fun p : ℤ[X] => p.aeval u) (scaled j)
  have harg : (C (centre j)+C ((2:ℤ)^30)*X : ℤ[X]).aeval u =
      (centre j:ℤ_[2])+2^30*u := by
    rw [map_add,map_mul,aeval_C,aeval_C,aeval_X]
    change (centre j:ℤ_[2])+(((2:ℤ)^30:ℤ):ℤ_[2])*u=_
    simp only [Int.cast_pow,Int.cast_ofNat]
  rw [aeval_comp,harg,map_mul,hu,mul_zero] at he
  exact ⟨u,he⟩

def seed (i : Fin 3) : ℤ := chartZ i+stride i*centre i

theorem point_near (i : Fin 3) :
    ∃ w : ℤ_[2], curve (chartX i : ℤ_[2]) (chartY i : ℤ_[2])
      ((seed i : ℤ_[2])+((stride i : ℤ_[2])*2^30)*w) = 0 := by
  obtain ⟨w,hw⟩ := root_near i
  refine ⟨w,?_⟩
  have hz : (seed i : ℤ_[2])+((stride i : ℤ_[2])*2^30)*w =
      (chartZ i:ℤ_[2])+(stride i:ℤ_[2])*((centre i:ℤ_[2])+2^30*w) := by
    simp only [seed,Int.cast_add,Int.cast_mul]
    ring
  rw [hz,chart_equation,hw,mul_zero]

end
end FctCubeSeven.C7.Dyadic
