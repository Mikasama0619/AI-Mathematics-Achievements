import Conjectures.Goldbach.Anon16Fermat5p17.Sel009
import Conjectures.Goldbach.Anon16Fermat5p17.Sel008

/- Arithmetic port of Anon16Fermat5p13 A029 at f3ac09af5d4b to exponent seventeen. -/

/- Adapted from Anon16Fermat5p11.Part029 by bangbangcow. -/
section
/- Reworked from the verified (5,5,7) Part053. -/
noncomputable section
namespace F517Good
open NumberField IsDedekindDomain Polynomial
open scoped NumberField

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {A B : K[X]}

def top (B : K[X]) (t : K) (n : ℕ) :=
  B * (1 - (X-C t)^n)^2 + ((X-C t)^n)^2

def bot (t : K) (n : ℕ) :=
  1 + (X-C t)^n * ((X-C t)^n - 1) * X^8

theorem resultant_prod (hm : A.Monic) (hs : (A.map (algebraMap K L)).Splits)
    (P : K[X]) : algebraMap K L (A.resultant P) =
      ((A.map (algebraMap K L)).roots.map (fun x => aeval x P)).prod := by
  rw [←resultant_map_map,←natDegree_map_eq_of_injective (algebraMap K L).injective A,
    resultant_eq_prod_eval _ _ _ natDegree_map_le hs,(hm.map _).leadingCoeff,one_pow,one_mul]
  simp only [eval_map_algebraMap]

theorem signed_prod (hm : A.Monic) (hs : (A.map (algebraMap K L)).Splits)
    (t : K) :
    algebraMap K L ((-1)^A.natDegree * eval t A) =
    ((A.map (algebraMap K L)).roots.map (fun x => x-algebraMap K L t)).prod := by
  have he := resultant_prod hm hs (X-C t)
  rw [natDegree_X_sub_C,resultant_X_sub_C_right A _ _ le_rfl] at he
  simpa only [map_sub,aeval_X,aeval_C] using he

theorem pick_prod (hm : A.Monic) (hs : (A.map (algebraMap K L)).Splits)
    (t : K) (B : K[X]) (n : ℕ) :
    algebraMap K L (A.resultant (top B t n) / A.resultant (bot t n)) =
      ((A.map (algebraMap K L)).roots.map (fun x =>
        pick x (aeval x B) ((x-algebraMap K L t)^n))).prod := by
  rw [map_div₀,resultant_prod hm hs,resultant_prod hm hs,← Multiset.prod_map_div]
  simp only [pick,top,bot,map_add,map_one,map_mul,map_pow,map_sub,aeval_X,aeval_C]

theorem root_eq {x : L} {t c : K}
    (hdiv : A ∣ C c * (X^17-C (t^17)) - B^2)
    (hx : x ∈ (A.map (algebraMap K L)).roots) :
    aeval x B ^ 2 = algebraMap K L c * (x^17-(algebraMap K L t)^17) := by
  have ha : aeval x A = 0 := by rw [←eval_map_algebraMap]; exact isRoot_of_mem_roots hx
  obtain ⟨g,hg⟩ := hdiv
  have h := congrArg (aeval x) hg
  rw [map_sub,map_mul,aeval_C,map_sub,map_pow,aeval_X,aeval_C,map_pow,map_pow,map_mul,
    ha,zero_mul] at h
  exact (sub_eq_zero.mp h).symm

theorem product_parity {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation L Γ) (s : Multiset L) (f g : L → L)
    (h : ∀ x ∈ s, v (f x) = v (g x)^2) :
    v (s.map f).prod = v (s.map g).prod ^ 2 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
      rw [Multiset.map_cons,Multiset.map_cons,Multiset.prod_cons,Multiset.prod_cons,
        map_mul,map_mul,mul_pow,h a (Multiset.mem_cons_self _ _),
        ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))]

variable [NumberField K] [NumberField L] (v : HeightOneSpectrum (𝓞 K))
  (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal]

theorem extend_unit {x : K} (hx : v.valuation K x = 1) :
    w.valuation L (algebraMap K L x) = 1 := by
  obtain ⟨a,b,he⟩ := v.exists_primeCompl_mul_eq_of_integer x hx.le
  have hb : v.valuation K (algebraMap (𝓞 K) K b) = 1 :=
    v.valuation_eq_one_iff_notMem.mpr b.property
  have ha : v.valuation K (algebraMap (𝓞 K) K a) = 1 := by
    rw [← he,map_mul,hx,hb,one_mul]
  have h := congrArg (algebraMap K L) he
  rw [map_mul] at h
  have hv := congrArg (w.valuation L) h
  rwa [map_mul,unit_extend v w b.property,mul_one,
    unit_extend v w (v.valuation_eq_one_iff_notMem.mp ha)] at hv

include w in
theorem parity_splits {t c : K} (h17 : v.valuation K (17:K) = 1)
    (ht : v.valuation K t = 1) (hc : v.valuation K c = 1)
    (hm : A.Monic) (hs : (A.map (algebraMap K L)).Splits)
    (hdiv : A ∣ C c * (X^17-C (t^17)) - B^2) :
    ∃ z : K, v.valuation K ((-1)^A.natDegree * eval t A) = v.valuation K z ^ 2 := by
  obtain ⟨n,hn,hpow⟩ := common_exponent w
  refine ⟨A.resultant (top B t n) / A.resultant (bot t n), ?_⟩
  rw [←map_pow]
  apply restrict_eq v w
  rw [signed_prod hm hs,map_pow,pick_prod hm hs,map_pow]
  apply product_parity
  intro x hx
  exact pick_parity (w.valuation L) (by simpa only [map_ofNat] using extend_unit v w h17)
    (extend_unit v w ht) (extend_unit v w hc) (root_eq hdiv hx) hn (hpow _)

theorem parity {t c : K} (h17 : v.valuation K (17:K) = 1)
    (ht : v.valuation K t = 1) (hc : v.valuation K c = 1)
    (hm : A.Monic) (hdiv : A ∣ C c * (X^17-C (t^17)) - B^2) :
    ∃ z : K, v.valuation K ((-1)^A.natDegree * eval t A) = v.valuation K z ^ 2 := by
  let M := A.SplittingField
  let _ : NumberField M := NumberField.of_module_finite K M
  obtain ⟨P,hP,hL⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral v.asIdeal (S:=𝓞 M)
  let u : HeightOneSpectrum (𝓞 M) := ⟨P,hP.isPrime,Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩
  let _ : u.asIdeal.LiesOver v.asIdeal := hL
  exact parity_splits v u h17 ht hc hm (SplittingField.splits A) hdiv

end F517Good

end
end

section
/- Adapted from the (5,5,7) Part101 to the monic twisted degree seventeen model. -/
namespace F517Good
open NumberField Polynomial IsDedekindDomain
open scoped NumberField
noncomputable section

variable {F : ℚ[X]} [Fact (Irreducible F)]

theorem twist_equality (hf : F = X^17-C (-(5^17/4))) :
    (AdjoinRoot.root F)^17 = -(5^17/4) := by
  have h := (congrArg (AdjoinRoot.mk F) hf.symm).trans AdjoinRoot.mk_self
  rw [map_sub,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C,map_neg,map_div₀,map_pow,
    map_ofNat,map_ofNat] at h
  exact sub_eq_zero.mp h

theorem c17_good (hf : F = X^17-C (-(5^17/4))) {A V : ℚ[X]} (ha : A.Monic)
    (hp : A ∣ F - V^2) (v : HeightOneSpectrum (𝓞 (AdjoinRoot F)))
    (hv : (170:𝓞 (AdjoinRoot F)) ∉ v.asIdeal) :
    ∃ z : AdjoinRoot F, v.valuation (AdjoinRoot F) (AdjoinRoot.mk F ((-1)^A.natDegree*A)) =
      v.valuation (AdjoinRoot F) z ^ 2 := by
  let K := AdjoinRoot F
  let t : K := AdjoinRoot.root F
  have hu (a : 𝓞 K) (h : a ∣ 170) :
      v.valuation K (algebraMap (𝓞 K) K a) = 1 :=
    v.valuation_eq_one_iff_notMem.mpr (fun h' => hv (v.asIdeal.mem_of_dvd h h'))
  have h2 : v.valuation K 2 = 1 := by simpa only [map_ofNat] using hu 2 ⟨85,by ring⟩
  have h5 : v.valuation K 5 = 1 := by simpa only [map_ofNat] using hu 5 ⟨34,by ring⟩
  have h17 : v.valuation K 17 = 1 := by simpa only [map_ofNat] using hu 17 ⟨10,by ring⟩
  have heq : t^17 = -(5^17/4:K) := twist_equality hf
  have ht : v.valuation K t = 1 := by
    have he : (v.valuation K t)^17 = 1 := by
      rw [←map_pow,heq,(v.valuation K).map_neg,(v.valuation K).map_div,
        show (4:K) = 2^2 by ring,map_pow,map_pow,h5,h2,one_pow,one_pow,div_one]
    rcases lt_trichotomy (v.valuation K t) 1 with h|h|h
    · exact False.elim ((pow_lt_one₀ zero_le h (by decide : 17 ≠ 0)).ne he)
    · exact h
    · exact False.elim ((one_lt_pow₀ h (by decide : 17 ≠ 0)).ne he.symm)
  let ι := algebraMap ℚ K
  have h : A.map ι ∣ C (1:K) * (X^17-C (t^17)) - (V.map ι)^2 := by
    rw [hf] at hp
    have h' := Polynomial.map_dvd ι hp
    rw [Polynomial.map_sub,Polynomial.map_sub,Polynomial.map_pow,
      Polynomial.map_pow,map_X,map_C,map_neg,map_div₀,map_pow,map_ofNat,map_ofNat] at h'
    rw [heq,C_1,one_mul]
    exact h'
  obtain ⟨z,hz⟩ := parity v h17 ht (map_one _) (ha.map ι) h
  rw [natDegree_map_eq_of_injective ι.injective,eval_map_algebraMap] at hz
  refine ⟨z,?_⟩
  rw [map_mul,map_pow,map_neg,map_one,←AdjoinRoot.aeval_eq]
  exact hz
end
end F517Good

end
