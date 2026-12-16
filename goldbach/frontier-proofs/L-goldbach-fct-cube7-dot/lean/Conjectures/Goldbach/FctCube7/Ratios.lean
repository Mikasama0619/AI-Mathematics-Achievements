import Conjectures.Goldbach.FctCube7.Transfer

/-!
Poonen, Schaefer and Stoll, Table 3. Reduced fractions for j divided by
1728, in curve order. The rational expression at a cusp evaluates to
zero in this field. The signed equation has nonzero z, so this convention
does not add a primitive solution.
-/
namespace FctCubeSeven

def Ratios : List (ℤ × ℕ) :=
  [(-23769846831649063249, 5636430719914752),
   (-2401, 10368), (-39934705050538129, 4878362724257325312),
   (-30526075007211889, 178846717571712),
   (0, 1), (-64000, 9),
   (2197, 81), (12167, 17496), (912673, 648), (343, 243),
   (1, 1), (794537372728, 235260548044817),
   (-1, 8), (2827145944, 4902227890625), (-443688652450511, 410338673),
   (-8, 1), (47115753283486929654647, 61177882701934324623816),
   (8, 9), (2136119224668486943257, 126521958545506730696),
   (-4913, 128), (-389017, 294912)]

def IsListed (j : ℚ) : Prop :=
  ∃ t ∈ Ratios, j = (1728 : ℚ) * t.1 / t.2

def PrimitiveTable : List (ℕ × ℤ × ℤ) :=
  [(71, -17, 2), (2213459, 1414, 65), (15312283, 9262, 113),
   (21063928, -76271, 17)]

theorem ratio_certificate :
    ∀ t ∈ Ratios, 0 < t.2 ∧ Nat.Coprime t.1.natAbs t.2 ∧
    (t.2 = 1 ∨
     (∃ n ∈ [1, 2, 3, 4, 6, 108, 177, 467, 744, 1799], n^7 < t.2 ∧ t.2 < (n+1)^7) ∨
     (t.1 < (t.2 : ℤ) ∧ ∃ r ∈ PrimitiveTable,
       r.2.1^3 = t.1 ∧ r.2.2^7 = (t.2 : ℤ) ∧ (r.1 : ℤ)^2 + t.1 = (t.2 : ℤ))) := by
  decide +kernel

theorem reduced_denominator {y z a : ℤ} {b : ℕ} (hyz : Nat.Coprime y.natAbs z.natAbs)
    (hab : Nat.Coprime a.natAbs b) (e : y^3 * (b : ℤ) = a * z^7) :
    z.natAbs^7 = b := by
  have h : y.natAbs^3 * b = a.natAbs * z.natAbs^7 := by
    simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using
      congrArg Int.natAbs e
  have hcop : Nat.Coprime (z.natAbs^7) (y.natAbs^3) :=
    (hyz.symm.pow_left 7).pow_right 3
  apply Nat.dvd_antisymm
  · apply hcop.dvd_of_dvd_mul_left
    rw [h]
    exact Nat.dvd_mul_left _ _
  · apply hab.symm.dvd_of_dvd_mul_left
    rw [← h]
    exact Nat.dvd_mul_left _ _

theorem recover_powers {x y z a : ℤ} {b : ℕ} (hb : 0 < b) (hab : a < (b : ℤ))
    (hxyz : x^2 + y^3 = z^7) (e : y^3 * (b : ℤ) = a * z^7) (hd : z.natAbs^7 = b) :
    y^3 = a ∧ z^7 = (b : ℤ) := by
  have hb0 : (b : ℤ) ≠ 0 := by omega
  rw [← Int.natAbs_pow] at hd
  rcases Int.natAbs_eq_iff.mp hd with hz | hz
  · rw [hz] at e
    exact ⟨Int.eq_of_mul_eq_mul_right hb0 e, hz⟩
  · have hy : y^3 = -a := by
      apply Int.eq_of_mul_eq_mul_right hb0
      rw [e, hz, mul_neg, neg_mul]
    linarith only [sq_nonneg x, hy, hz, hxyz, hab]

theorem identify_row {x y z : ℤ} {r : ℕ × ℤ × ℤ}
    (hr : r ∈ PrimitiveTable) (hx : x^2 = (r.1 : ℤ)^2)
    (hy : y^3 = r.2.1^3) (hz : z^7 = r.2.2^7) : Rows x y z := by
  have hx' : x.natAbs = r.1 := by
    apply (Nat.pow_left_inj (n := 2) (by decide)).mp
    simpa only [Int.natAbs_pow, Int.natAbs_natCast] using congrArg Int.natAbs hx
  have hy' : y = r.2.1 := (show Odd 3 from ⟨1, rfl⟩).pow_injective hy
  have hz' : z = r.2.2 := (show Odd 7 from ⟨3, rfl⟩).pow_injective hz
  simp only [PrimitiveTable, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨hx', hy', hz'⟩
  · exact Or.inr (Or.inl ⟨hx', hy', hz'⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hx', hy', hz'⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hx', hy', hz'⟩))

theorem rows_of_listed {x y z : ℤ} (hs : Signed x y z)
    (hj : IsListed (1728 * (y : ℚ)^3 / (z : ℚ)^7)) : Rows x y z := by
  obtain ⟨_, _, hz, _, _, hyz, hxyz⟩ := hs
  obtain ⟨⟨a,b⟩, hm, he⟩ := hj
  obtain ⟨hb, hab, hcases⟩ := ratio_certificate (a, b) hm
  dsimp only at hb hab hcases he
  have hz0 : z ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
  have hzq : (z : ℚ) ≠ 0 := by exact_mod_cast hz0
  have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [div_eq_div_iff (pow_ne_zero 7 hzq) hbq] at he
  have heq : (y : ℚ)^3 * b = a * (z : ℚ)^7 := by linarith only [he]
  have e : y^3 * (b : ℤ) = a * z^7 := by exact_mod_cast heq
  have hd := reduced_denominator hyz hab e
  rcases hcases with hu | ⟨n, _, hlo, hhi⟩ | ⟨hat, r, hr, hya, hzb, hxr⟩
  · have h1 : z.natAbs = 1 := (Nat.pow_left_inj (n := 7) (by decide)).mp
      (by rw [hd, hu, one_pow])
    omega
  · rw [← hd] at hlo hhi
    by_cases h : z.natAbs ≤ n
    · exact False.elim (hlo.not_ge (Nat.pow_le_pow_left h 7))
    · exact False.elim (hhi.not_ge (Nat.pow_le_pow_left (by omega) 7))
  · obtain ⟨hy', hz'⟩ := recover_powers hb hat hxyz e hd
    exact identify_row hr (by linarith only [hxyz, hy', hz', hxr])
      (hy'.trans hya.symm) (hz'.trans hzb.symm)

theorem of_listed
    (h : ∀ x y z : ℤ, Signed x y z → IsListed (1728 * (y : ℚ)^3 / (z : ℚ)^7)) :
    Goal :=
  of_classification fun x y z hs => rows_of_listed hs (h x y z hs)

end FctCubeSeven
