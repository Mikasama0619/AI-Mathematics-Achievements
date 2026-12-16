import Conjectures.Goldbach.FctCube7.Pack0016
import Mathlib.Tactic.Abel
import Conjectures.Goldbach.FctCube7.Pack0037

/-! The same C9 period relation is recentered at its protected mark.
The actual leading-entry comparison is a separate obligation. -/
open scoped BigOperators Classical
noncomputable section

namespace FctCubeSeven.C9.Odd

open Matrix Octic Cyclic Cyclic.Family
open Smooth.OddFrame

variable {K : Type} [Field K] [CharZero K]
variable {V : ValuationSubring K} {ζ : K} {N : Pull.M K} {D : Pull.M ℤ}
variable (M : ActualFrame V ζ N 8 D)

def projectedAt (ζ : K) (N : Pull.M K) (q : Pull.V ℚ) :=
  projection ζ (N *ᵥ Pull.incl q)

def SharedRelation (q : Pull.V ℚ) (a h k : ℤ) : Prop :=
  a • (projectedAt ζ N q - projectedAt ζ N (mark false)) =
    h • (projectedAt ζ N (mark true) - projectedAt ζ N (mark false)) +
    k • (-((4 : ℕ) • projectedAt ζ N (mark false)))

def firstCoeff (s : Bool) (a h : ℤ) : ℤ := if s then h-a else h

def coeffs (s : Bool) (a h k : ℤ) : Fin 3 → ℤ := ![firstCoeff s a h,k,-a]

private theorem at_projection {q : Pull.V ℚ} {a h k : ℤ}
    (hR : SharedRelation (ζ:=ζ) (N:=N) q a h k) (i : Fin 3) :
    a • (M.proj q i-M.proj (mark false) i) =
      h • (M.proj (mark true) i-M.proj (mark false) i) + k • (-((4:ℕ) • M.proj (mark false) i)) := by
  unfold SharedRelation projectedAt at hR
  let d := direction i
  let J := M.J d.1 d.2
  have h := congrFun (congrFun hR J.1) J.2
  simpa only [ActualFrame.proj,d,J,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Pi.neg_apply] using h

theorem recentered {q : Pull.V ℚ} {a h k : ℤ}
    (hR : SharedRelation (ζ:=ζ) (N:=N) q a h k) (s : Bool) (i : Fin 3) :
    a • (M.proj q i-M.proj (mark s) i) = firstCoeff s a h •
      (M.proj (mark true) i-M.proj (mark false) i) + k • (-((4:ℕ) • M.proj (mark false) i)) := by
  have h₀ := at_projection M hR i
  cases s
  · simpa [firstCoeff] using h₀
  · change a • (M.proj q i-M.proj (mark true) i) = (h-a) •
      (M.proj (mark true) i-M.proj (mark false) i) + k • (-((4:ℕ) • M.proj (mark false) i))
    calc
      a • (M.proj q i-M.proj (mark true) i) =
          a • (M.proj q i-M.proj (mark false) i) - a • (M.proj (mark true) i-M.proj (mark false) i) := by
        rw [←smul_sub]
        congr 1
        abel
      _ = _ := by rw [h₀,sub_smul]; abel

def columns (s : Bool) (q : Pull.V ℚ) (i j : Fin 3) : (Cyclic.E K).Point :=
  (252:ℕ) • (![M.proj (mark true) i-M.proj (mark false) i,
    -((4:ℕ) • M.proj (mark false) i),
    M.proj q i-M.proj (mark s) i] : Fin 3 → (Cyclic.E K).Point) j

theorem projected_relation {q : Pull.V ℚ} {a h k : ℤ}
    (hR : SharedRelation (ζ:=ζ) (N:=N) q a h k) (s : Bool) (i : Fin 3) :
    ∑ j, coeffs s a h k j • columns M s q i j = 0 := by
  let f : (Cyclic.E K).Point →+ (Cyclic.E K).Point := nsmulAddMonoidHom (252:ℕ)
  have hh : firstCoeff s a h • (M.proj (mark true) i-M.proj (mark false) i) +
      k • (-((4:ℕ) • M.proj (mark false) i)) + (-a) • (M.proj q i-M.proj (mark s) i) = 0 := by
    rw [←recentered M hR s i,neg_smul,add_neg_cancel]
  have he := congrArg f hh
  rw [Fin.sum_univ_three]
  change firstCoeff s a h • f (M.proj (mark true) i-M.proj (mark false) i) +
    k • f (-((4:ℕ) • M.proj (mark false) i)) + (-a) • f (M.proj q i-M.proj (mark s) i) = 0
  simpa only [map_add,map_zsmul,map_zero] using he

theorem known_of_chart_eq {q : Pull.V ℚ} (s : Bool)
    (hq : M.raw q 0 ≠ 0) (hm : M.raw (mark s) 0 ≠ 0) (he : M.chart q = M.chart (mark s)) :
    KnownPoint 8 (q 0) (q 1) (q 2) := by
  apply known_of_field_scale s q (inv_ne_zero hq) (inv_ne_zero hm)
  intro i
  have h := congrFun (M.chart_eq_projective he) i
  simpa only [Pi.smul_apply,smul_eq_mul,Pull.incl] using h

end FctCubeSeven.C9.Odd
