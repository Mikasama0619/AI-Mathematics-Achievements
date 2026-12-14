import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MaynardReduction

/-- Proposition 12.1 on the logarithmic scale, with N, Q₁, Q₂ of exponents n, u, v. -/
structure FouvryInput (n u v e : ℝ) : Prop where
  pos : 0 < e
  short : u + e < n
  first : 6*n + 3*u + 2*v < 2 - 15*e
  second : 3*n + 3*u + 3*v < 2 - 15*e
  third : 3*n + 3*u + 4*v < 5/2 - 15*e
  level : u + v < 1/2 - 2*e + n/2

/-- The stronger last inequality is used in comparing (15.10) with (15.9). -/
structure FouvryRange (n q r t : ℝ) : Prop where
  pos : 0 < t
  short : q + t < n
  empty : n + q + r + 2*t < 1
  small : n < 1/6
  a : 6*n + 3*q + 2*r < 2 - 14*t
  b : 6*n + 3*q + 4*r < 3 - 14*t
  c : 3*n + 3*q + 3*r < 2 - 14*t
  d : 3*n + 3*q + 4*r < 5/2 - 14*t
  level : q + r < 1/2 - t + n/2
  collision : 2*q + 2*r < 1 - 8*t + n

theorem FouvryInput.split {n u v e q r : ℝ} (h : FouvryInput n u v e)
    (hq : q ≤ u + e/100) (hr : r ≤ v + e/100) :
    q + r < 1/2 - e/4 ∨ FouvryRange n q r (e/4) := by
  rcases lt_or_ge (q+r) (1/2-e/4) with low | high
  · exact Or.inl low
  right
  obtain ⟨he, hs, ha, hc, hd, hl⟩ := h
  have hn : n < 1/6 := by linarith
  constructor <;> linarith

theorem FouvryRange.costs {n q r t : ℝ} (h : FouvryRange n q r t) :
    let target := 2*r + 4*n - q - 4*t
    3*t + q/2 + 3*r + 7*n - 1 < target ∧
    3*t + q/2 + 4*r + 7*n - 3/2 < target ∧
    3*t + q/2 + 7*r/2 + 11*n/2 - 1 < target ∧
    3*t + q/2 + 4*r + 11*n/2 - 5/4 < target := by
  dsimp only
  exact ⟨by linarith only [h.a], by linarith only [h.b],
    by linarith only [h.c], by linarith only [h.d]⟩

theorem FouvryRange.offDiag {n q r t : ℝ} (h : FouvryRange n q r t)
    {l k : ℝ} (hl : l ≤ q + 2*r + n - 1 + t) (hk : k = n-q) :
    3*l + n + k + q < 2*l + 2*n + 2*k + q - 7*t := by
  linarith only [h.collision, hl, hk]

end MaynardReduction
