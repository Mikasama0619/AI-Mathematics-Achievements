import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.StripAnchor

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

theorem strip_fibres {P : Finset Point} {U K V : Finset ℤ} {M : ℝ}
    (hm : 0 ≤ M) (hr : ∀ p ∈ P, p.1.Ranges U K V)
    (h : ∀ p ∈ P, ((P.filter fun v => stripKey v = stripKey p).card:ℝ) ≤ M) :
    (P.card:ℝ) ≤ (U.card:ℝ)^2*K.card*V.card*M := by
  have hkey : ∀ p ∈ P, stripKey p ∈ U ×ˢ U ×ˢ K ×ˢ V := by
    intro p hh
    obtain ⟨hn,hm,_,hj,hq⟩ := hr p hh
    exact mem_product.mpr ⟨hn,mem_product.mpr ⟨hm,mem_product.mpr ⟨hj,hq⟩⟩⟩
  apply (real_fibre hm hkey h).trans
  simp only [card_product,Nat.cast_mul]
  exact le_of_eq (by ring)

theorem strip_primitive {P : Finset Point} {a : ℤ} {N L Y G B : ℝ}
    {U K V : Finset ℤ} {D : ℕ}
    (ha : a ≠ 0) (hn : 0 < N) (hl : 0 ≤ L) (hy : 0 ≤ Y) (hg : 0 ≤ G) (hb : 0 ≤ B)
    (hp : ∀ p ∈ P, InStrip a N L p) (hr : ∀ p ∈ P, p.1.Ranges U K V)
    (hk : ∀ p ∈ P, |(p.1.k:ℝ)| ≤ B) (hh : ∀ p ∈ P, |(p.2.2:ℝ)| ≤ Y)
    (hc : ∀ p ∈ P, (content p.2:ℝ) ≤ G)
    (hd : ∀ d : ℕ, (d:ℝ) ≤ 6*Y*L/N^2+B*G → d.divisors.card ≤ D) :
    (P.card:ℝ) ≤ (U.card:ℝ)^2*K.card*V.card*(K.card+4*(6*Y*L/N^2+B*G)*D) := by
  obtain ⟨z,hz⟩ := strip_anchor P
  refine strip_fibres (by positivity) hr ?_
  intro p _
  refine product_packing (Y := 6*Y*L/N^2+B*G) (D := D) (K := K) (P := P.filter (fun v => stripKey v = stripKey p)) (fun v : Point => v.1.k) (fun v => stripCode (z v.1) v.2)
    (by positivity) (fun v h => (hr v (mem_filter.mp h).1).k) ?_
      (fun v h => (hp v (mem_filter.mp h).1).good.k) ?_ hd
  · intro v hv y hy he he'
    obtain ⟨hv,hv'⟩ := mem_filter.mp hv
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    exact strip_recover (v := v) (y := y) (z := z) (hp (y.1,z y.1) (hz y hy).1).second (hz v hv).2 (hz y hy).2
      (hv'.trans hy'.symm) he he'
  intro v hv
  have hv' := (mem_filter.mp hv).1
  obtain ⟨hz₀,hz₁⟩ := hz v hv'
  exact strip_weight (b := v.1) (p := v.2) (z := z v.1) ha hn (hp v hv') (hp (v.1,z v.1) hz₀) (hh (v.1,z v.1) hz₀) hz₁ (hk v hv') (hc (v.1,z v.1) hz₀)

end FactorRow
end MaynardReduction
