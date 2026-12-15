import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic

/- Arithmetic port of Anon16Fermat5p13 A008 at f3ac09af5d4b to exponent seventeen. -/

/- Adapted from Anon16Fermat5p11.Part008 by bangbangcow. -/
/- Reworked from the verified (5,5,7) Part052. -/
noncomputable section
namespace F517Good
open NumberField IsDedekindDomain Polynomial
open scoped NumberField

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

theorem common_exponent (v : HeightOneSpectrum (𝓞 K)) :
    ∃ m : ℕ, 0 < m ∧ ∀ x : K, v.valuation K x = 1 → v.valuation K (x^m-1) < 1 := by
  let R := (𝓞 K) ⧸ v.asIdeal
  let : Field R := Ideal.Quotient.field _
  let : Fintype R := Fintype.ofFinite R
  let m := Fintype.card R - 1
  have hp : 0 < m := Nat.sub_pos_of_lt Fintype.one_lt_card
  refine ⟨m,hp,?_⟩
  intro x hx
  obtain ⟨a,b,he⟩ := v.exists_primeCompl_mul_eq_of_integer x hx.le
  have hb : v.valuation K (algebraMap (𝓞 K) K b) = 1 :=
    v.valuation_eq_one_iff_notMem.mpr b.property
  have ha : v.valuation K (algebraMap (𝓞 K) K a) = 1 := by
    rw [←he,map_mul,hx,hb,one_mul]
  have pow1 (u : 𝓞 K) (hu : v.valuation K (algebraMap (𝓞 K) K u) = 1) :
      Ideal.Quotient.mk v.asIdeal u ^ m = 1 := by
    apply FiniteField.pow_card_sub_one_eq_one
    exact mt Ideal.Quotient.eq_zero_iff_mem.mp (v.valuation_eq_one_iff_notMem.mp hu)
  have hmem : a^m-(b:𝓞 K)^m ∈ v.asIdeal := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub,map_pow,map_pow,pow1 a ha,pow1 _ hb,sub_self]
  have hd : v.valuation K (algebraMap (𝓞 K) K (a^m-(b:𝓞 K)^m)) < 1 :=
    (v.valuation_lt_one_iff_mem _).mpr hmem
  rw [map_sub,map_pow,map_pow,←he,mul_pow,←sub_one_mul, map_mul,map_pow,hb,one_pow,mul_one] at hd
  exact hd

variable [Algebra K L] (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
  [w.asIdeal.LiesOver v.asIdeal]

theorem extend_lt {x : K} (hx : v.valuation K x < 1) :
    w.valuation L (algebraMap K L x) < 1 := by
  obtain ⟨a,b,he⟩ := v.exists_primeCompl_mul_eq_of_integer x hx.le
  have hb : v.valuation K (algebraMap (𝓞 K) K b) = 1 :=
    v.valuation_eq_one_iff_notMem.mpr b.property
  have ha : v.valuation K (algebraMap (𝓞 K) K a) < 1 := by
    rwa [←he,map_mul,hb,mul_one]
  have hb' : w.valuation L (algebraMap (𝓞 L) L (algebraMap (𝓞 K) (𝓞 L) b)) = 1 :=
    w.valuation_eq_one_iff_notMem.mpr
      (mt (Ideal.mem_of_liesOver w.asIdeal v.asIdeal _).mpr b.property)
  have ha' : w.valuation L (algebraMap (𝓞 L) L (algebraMap (𝓞 K) (𝓞 L) a)) < 1 :=
    (w.valuation_lt_one_iff_mem _).mpr ((Ideal.mem_of_liesOver w.asIdeal v.asIdeal _).mp
      ((v.valuation_lt_one_iff_mem _).mp ha))
  have h := congrArg (algebraMap K L) he
  rw [map_mul,← IsScalarTower.algebraMap_apply (𝓞 K) K L,
    ← IsScalarTower.algebraMap_apply (𝓞 K) K L,
    IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L,
    IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L] at h
  rwa [←h,map_mul,hb',mul_one] at ha'

theorem extend_strict {x y : K} (h : v.valuation K x < v.valuation K y) :
    w.valuation L (algebraMap K L x) < w.valuation L (algebraMap K L y) := by
  have hy := lt_of_le_of_lt zero_le h
  have hn : y ≠ 0 := (v.valuation K).ne_zero_iff.mp hy.ne'
  have hw : 0 < w.valuation L (algebraMap K L y) :=
    pos_iff_ne_zero.mpr ((w.valuation L).ne_zero_iff.mpr ((map_ne_zero_iff _ (algebraMap K L).injective).mpr hn))
  have hv := extend_lt v w (x := x/y)
    (by rw [(v.valuation K).map_div]; exact (div_lt_one₀ hy).mpr h)
  rwa [map_div₀,(w.valuation L).map_div,div_lt_one₀ hw] at hv

theorem restrict_eq {x y : K} (h : w.valuation L (algebraMap K L x) =
    w.valuation L (algebraMap K L y)) : v.valuation K x = v.valuation K y := by
  rcases lt_trichotomy (v.valuation K x) (v.valuation K y) with hx|hx|hx
  · exact False.elim ((extend_strict v w hx).ne h)
  · exact hx
  · exact False.elim ((extend_strict v w hx).ne h.symm)

omit [NumberField K] in
theorem unit_extend {a : 𝓞 K} (ha : a ∉ v.asIdeal) :
    w.valuation L (algebraMap K L (algebraMap (𝓞 K) K a)) = 1 := by
  rw [← IsScalarTower.algebraMap_apply (𝓞 K) K L,IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L]
  exact w.valuation_eq_one_iff_notMem.mpr (mt (Ideal.mem_of_liesOver w.asIdeal v.asIdeal _).mpr ha)

end F517Good
