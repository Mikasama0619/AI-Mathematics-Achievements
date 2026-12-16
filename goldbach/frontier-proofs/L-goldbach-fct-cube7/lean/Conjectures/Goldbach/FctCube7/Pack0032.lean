import Conjectures.Goldbach.FctCube7.GoodModel
import Conjectures.Goldbach.FctCube7.Pack0001
import Conjectures.Goldbach.FctCube7.Pack0030
import Conjectures.Goldbach.FctCube7.Pack0009
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Conjectures.Goldbach.FctCube7.Pack0014
import Conjectures.Goldbach.FctCube7.Pack0027
import Conjectures.Goldbach.FctCube7.Pack0031
import Conjectures.Goldbach.FctCube7.KleinMore8
import Conjectures.Goldbach.FctCube7.Pack0026

section

/-!
High-precision roots and the integral C5 row normalizations at 3.
Only the two simple residual roots are lifted: the root of the
octic congruent to 1 and the root of the monic normalized cubic
also congruent to 1.  All integer certificates are kernel decisions.
-/
namespace FctCubeSeven.C5.Third
open IsLocalRing Matrix Polynomial FctCubeSeven.Octic FctCubeSeven.Octic.Flex FctCubeSeven.C5.Octic KleinTensor
open Good.Seeds
open scoped Classical
noncomputable section

def leading : Pull.M ℤ := !![2,0,2; 1,0,2; 2,1,2]

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
variable {V : ValuationSubring k} [CharP (ResidueField V) 3]

private def modulus (n : ℕ) : Ideal V := Ideal.span { (3:V)^n }

private lemma same_mod (n : ℕ) (x y : V) :
    Ideal.Quotient.mk (modulus (V:=V) n) x = Ideal.Quotient.mk (modulus (V:=V) n) y ↔
      (3:V)^n∣x-y := by
  rw [←sub_eq_zero,←map_sub,Ideal.Quotient.eq_zero_iff_mem,modulus,Ideal.mem_span_singleton]

private lemma small_mod {m n : ℕ} (hm : m≤n) {a : V} (ha : (3:V)^n ∣ a) :
    (3:V)^m∣a := (pow_dvd_pow _ hm).trans ha

private lemma int_dvd {n : ℕ} {a : ℤ} (h : (3:ℤ)^n∣a) :
    (3:V)^n∣(a:V) := by
  simpa only [map_pow,Int.coe_castRingHom,Int.cast_ofNat] using
    map_dvd (Int.castRingHom V) h

private lemma rho3 : residue V (3:V)=0 := by
  rw [map_ofNat]
  exact_mod_cast CharP.cast_eq_zero (ResidueField V) 3

private lemma res_same {n : ℕ} (hn : n≠0) {x y : V} (hx : (3:V)^n∣x-y) :
    residue V x=residue V y := by
  obtain ⟨a,ha⟩ := hx
  have h := congrArg (residue V) ha
  rw [map_sub,map_mul,map_pow,rho3,zero_pow hn,zero_mul] at h
  exact sub_eq_zero.mp h

private lemma root_close (f : V[X]) (hf : f.Monic) (a : V)
    (n : ℕ) (hd : residue V (f.derivative.eval a)≠0) (ha : (3:V)^n∣f.eval a) :
    ∃ x : V, f.eval x=0 ∧ (3:V)^n∣x-a := by
  have hu := isUnit_of_map_unit (residue V) (f.derivative.eval a) (isUnit_iff_ne_zero.mpr hd)
  obtain ⟨q,hq⟩ := ha
  obtain ⟨u,huq⟩ := (hu.dvd : f.derivative.eval a ∣ q)
  have he : (3:V)^n*f.derivative.eval a∣f.eval a :=
    ⟨u,by rw [hq,huq,mul_assoc]⟩
  obtain ⟨x,hx,hx'⟩ := Cyclic.Local.root_mod V f hf a ((3:V)^n) hu.ne_zero he
  exact ⟨x,hx,by simpa only [neg_sub] using dvd_neg.mpr hx'⟩

private lemma row_congr (n : ℕ) (t : V) (s : ℤ) (h : (3:V)^n∣t-(s:V)) (w : Row) :
    (3:V)^n∣Row.value t w-((Row.value s w : ℤ):V) := by
  let Q := Ideal.Quotient.mk (modulus (V:=V) n)
  have hq := (same_mod n _ _).mpr h
  apply (same_mod n _ _).mp
  change Q (Row.value t w) = Q ((Row.value s w : ℤ):V)
  rw [Row.value_map,hq,map_intCast,map_intCast]
  let S := V ⧸ modulus (V:=V) n
  exact (Row.value_map (R:=ℤ) (S:=S) (Int.castRingHom S) s w).symm

set_option maxHeartbeats 800000 in
private lemma tri_congr (n : ℕ) (t r : V) (s u : ℤ)
    (ht : (3:V)^n∣t-(s:V)) (hr : (3:V)^n∣r-(u:V)) (w : Tri) :
    (3:V)^n∣Tri.value t r w-((Tri.value s u w : ℤ):V) := by
  let Q := Ideal.Quotient.mk (modulus (V:=V) n)
  have ht' := (same_mod n _ _).mpr ht
  have hr' := (same_mod n _ _).mpr hr
  apply (same_mod n _ _).mp
  change Q (Tri.value t r w) = Q ((Tri.value s u w : ℤ):V)
  rw [tri_map,ht',hr',map_intCast,map_intCast,map_intCast]
  let S := V ⧸ modulus (V:=V) n
  exact (tri_map (A:=ℤ) (B:=S) (Int.castRingHom S) s u w).symm

set_option maxHeartbeats 800000 in
private lemma model_congr (n : ℕ) (t r : V) (s u : ℤ)
    (ht : (3:V)^n∣t-(s:V)) (hr : (3:V)^n∣r-(u:V)) (i j : Fin 3) :
    (3:V)^n∣record5.model t r i j-((record5.model s u i j : ℤ):V) := by
  let Q := Ideal.Quotient.mk (modulus (V:=V) n)
  have ht' := (same_mod n _ _).mpr ht
  have hr' := (same_mod n _ _).mpr hr
  apply (same_mod n _ _).mp
  change Q (record5.model t r i j)=Q ((record5.model s u i j:ℤ):V)
  rw [model_map,ht',hr',map_intCast,map_intCast,map_intCast]
  let S := V ⧸ modulus (V:=V) n
  exact (model_map (A:=ℤ) (B:=S) (Int.castRingHom S) record5 s u i j).symm

private lemma quotient (n m : ℕ) (x : V) (a : ℤ)
    (hx : (3:V)^(n+m)∣x-(3:V)^n*(a:V)) :
    ∃ u : V, x=(3:V)^n*u ∧ (3:V)^m∣u-a := by
  obtain ⟨b,hb⟩ := hx
  refine ⟨(a:V)+(3:V)^m*b,?_ ,b,by ring⟩
  rw [pow_add] at hb
  linear_combination hb

private lemma quotient_of_int (n m : ℕ) {x : V} {y a : ℤ}
    (hx : (3:V)^(n+m)∣x-(y:V)) (hy : (3:ℤ)^(n+m)∣y-(3:ℤ)^n*a) :
    ∃ u : V, x=(3:V)^n*u ∧ (3:V)^m∣u-a := by
  have he := int_dvd (V:=V) hy
  push_cast at he
  apply quotient n m x a
  have hg := dvd_add hx he
  convert hg using 1 <;> ring

private def t0 : ℤ := 929424787
private def u0 : ℤ := 30236770
private def r0 : ℤ := 90710310
private def a0 : ℤ := 22286556
private def b0 : ℤ := 12897921
private def c0 : ℤ := 32550136

private def cubic3 {S : Type} [CommRing S] (a b c : S) : S[X] :=
  X^3 - (Polynomial.C a + Polynomial.C b * X + Polynomial.C c * X^2)

private theorem cubic3_monic {S : Type} [CommRing S] (a b c : S) : (cubic3 a b c).Monic := by
  unfold cubic3
  monicity!

private theorem eval3 {S : Type} [CommRing S] (a b c r : S) :
    (cubic3 a b c).eval r=r^3-(a+b*r+c*r^2) := by
  simp only [cubic3,eval_sub,eval_add,eval_mul,eval_pow,eval_C,eval_X]

private theorem der3 {S : Type} [CommRing S] (a b c r : S) :
    (cubic3 a b c).derivative.eval r=3*r^2-(b+2*c*r) := by
  simp only [cubic3,derivative_sub,derivative_add,derivative_mul,derivative_C,
    derivative_X_pow,derivative_X,eval_sub,eval_add,eval_mul,eval_pow,eval_C,eval_X,eval_zero,eval_one]
  norm_num <;> ring

set_option maxHeartbeats 6000000 in
private theorem t_precision :
    ∃ t : V, t^8=Row.value t record5.T ∧ (3:V)^19∣t-(t0:V) := by
  let f := Smooth.form V record5.T
  have hc : (3:ℤ)^19 ∣ t0^8-Row.value t0 record5.T := by decide +kernel
  have hd : ¬ (3:ℤ)∣Good.Seeds.slope t0 record5.T := by decide +kernel
  have hc' := int_dvd (V:=V) hc
  push_cast at hc'
  have hval : f.eval (t0:V)=(t0:V)^8-Row.value (t0:V) record5.T := by
    simp only [f,Smooth.form,Row.value,eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_intCast]
  have hh : (3:V)^19∣f.eval (t0:V) := by
    rw [hval,←show ((Row.value t0 record5.T:ℤ):V)=Row.value (t0:V) record5.T from
      Row.value_map (Int.castRingHom V) t0 record5.T]
    exact hc'
  have hd' : residue V (f.derivative.eval (t0:V))≠0 := by
    have hu : ((Good.Seeds.slope t0 record5.T : ℤ):ResidueField V)≠0 :=
      mt (CharP.intCast_eq_zero_iff (ResidueField V) 3 _).mp hd
    rw [show f.derivative.eval (t0:V)=Good.Seeds.slope (t0:V) record5.T from octic_deriv _ _]
    unfold Good.Seeds.slope at hu ⊢
    push_cast at hu
    simpa only [map_sub,map_add,map_mul,map_pow,map_intCast,map_ofNat] using hu
  obtain ⟨t,ht,hn⟩ := root_close f (Smooth.form_monic V record5.T) (t0:V) 19 hd' hh
  exact ⟨t,by simpa only [f,Smooth.form,Row.value,eval_sub,eval_add,eval_mul,eval_pow,
    eval_X,eval_intCast,sub_eq_zero] using ht,hn⟩

set_option maxHeartbeats 8000000 in
private theorem r_precision (t : V) (ht : (3:V)^19∣t-(t0:V)) :
    ∃ r : V, r^3=Tri.value t r record5.A ∧ (3:V)^16∣r-(r0:V) := by
  have hA : (3:ℤ)^(3+16)∣Row.value t0 record5.A.a-3^3*a0 := by decide +kernel
  have hB : (3:ℤ)^(2+16)∣Row.value t0 record5.A.b-3^2*b0 := by decide +kernel
  have hC : (3:ℤ)^(1+16)∣Row.value t0 record5.A.c-3^1*c0 := by decide +kernel
  obtain ⟨a,ha,ha'⟩ := quotient_of_int 3 16 (row_congr _ _ _ ht _) hA
  obtain ⟨b,hb,hb'⟩ := quotient_of_int 2 16 (row_congr _ _ _ (small_mod (by decide) ht) _) hB
  obtain ⟨c,hc,hc'⟩ := quotient_of_int 1 16 (row_congr _ _ _ (small_mod (by decide) ht) _) hC
  let f := cubic3 a b c
  have hu : (3:ℤ)^16∣u0^3-(a0+b0*u0+c0*u0^2) := by decide +kernel
  have hu' := int_dvd (V:=V) hu
  push_cast at hu'
  have he : (3:V)^16∣f.eval (u0:V) := by
    rw [show f.eval (u0:V)=_ from eval3 a b c (u0:V)]
    apply (same_mod 16 ((u0:V)^3) (a+b*(u0:V)+c*(u0:V)^2)).mp
    have H := (same_mod 16 ((u0:V)^3) ((a0:V)+(b0:V)*(u0:V)+(c0:V)*(u0:V)^2)).mpr hu'
    simp only [map_add,map_mul,(same_mod 16 _ _).mpr ha',
      (same_mod 16 _ _).mpr hb',(same_mod 16 _ _).mpr hc']
    simpa only [map_add,map_mul] using H
  have hd : ¬ (3:ℤ)∣3*u0^2-(b0+2*c0*u0) := by decide +kernel
  have hd' : residue V (f.derivative.eval (u0:V))≠0 := by
    rw [show f.derivative.eval (u0:V)=_ from der3 a b c (u0:V)]
    simp only [map_sub,map_mul,map_pow,map_add,map_intCast,map_ofNat,
      res_same (by decide : (16:ℕ)≠0) hb',res_same (by decide : (16:ℕ)≠0) hc'] at *
    have h : ((3*u0^2-(b0+2*c0*u0):ℤ):ResidueField V)≠0 :=
      mt (CharP.intCast_eq_zero_iff (ResidueField V) 3 _).mp hd
    push_cast at h
    exact h
  obtain ⟨u,hu,hu'⟩ := root_close f (cubic3_monic a b c) (u0:V) 16 hd' he
  have hu₀ : u^3=a+b*u+c*u^2 := sub_eq_zero.mp (by simpa only [f,eval3] using hu)
  refine ⟨3*u,?_ ,?_⟩
  · unfold Tri.value
    rw [ha,hb,hc]
    linear_combination 27*hu₀
  · rw [show (r0:V)=3*(u0:V) by norm_num [r0,u0]]
    obtain ⟨v,hv⟩ := hu'
    refine ⟨3*v,?_⟩
    linear_combination 3*hv

private def coef : Fin 3 → Tri := ![record5.a,record5.b,record5.c]
private def depths : Fin 3 → ℕ := ![13,9,9]
private def unitsAt3 : Fin 3 → ℤ := ![2,1,2]
private def depthsM : Fin 3 → ℕ := ![4,5,6]

set_option maxHeartbeats 8000000 in
private theorem coef_certificate (i : Fin 3) :
    (3:ℤ)^(depths i+1)∣Tri.value t0 r0 (coef i)-3^depths i*unitsAt3 i := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 8000000 in
private theorem model_certificate (i j : Fin 3) :
    (3:ℤ)^(depthsM i+1)∣record5.model t0 r0 i j-3^depthsM i*leading i j := by
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem coef_integral (t r : V) (ht : (3:V)^16∣t-(t0:V)) (hr : (3:V)^16∣r-(r0:V))
    (i : Fin 3) :
    ∃ a : V, Tri.value t r (coef i)=(3:V)^depths i*a ∧ (3:V)∣a-(unitsAt3 i:V) := by
  have h : depths i+1≤16 := by fin_cases i <;> decide
  obtain ⟨a,ha,ha'⟩ := quotient_of_int (depths i) 1
    (small_mod h (tri_congr _ _ _ _ _ ht hr _)) (coef_certificate i)
  exact ⟨a,ha,by simpa only [pow_one] using ha'⟩

private theorem model_integral (t r : V) (ht : (3:V)^16∣t-(t0:V)) (hr : (3:V)^16∣r-(r0:V))
    (i j : Fin 3) :
    ∃ a : V, record5.model t r i j=(3:V)^depthsM i*a ∧ (3:V)∣a-(leading i j:V) := by
  have h : depthsM i+1≤16 := by fin_cases i <;> decide
  obtain ⟨a,ha,ha'⟩ := quotient_of_int (depthsM i) 1
    (small_mod h (model_congr _ _ _ _ _ ht hr i j)) (model_certificate i j)
  exact ⟨a,ha,by simpa only [pow_one] using ha'⟩

theorem normalized_entry :
    ∃ t r : V, t^8=Row.value t record5.T ∧ r^3=Tri.value t r record5.A ∧
      ∃ A : Fin 3 → V, ∃ B : Pull.M V,
        (∀ i, Tri.value t r (coef i)=(3:V)^depths i*A i ∧ (3:V)∣A i-(unitsAt3 i:V)) ∧
        (∀ i j, record5.model t r i j=(3:V)^depthsM i*B i j ∧ (3:V)∣B i j-(leading i j:V)) := by
  obtain ⟨t,ht,ht'⟩ := t_precision (V:=V)
  obtain ⟨r,hr,hr'⟩ := r_precision t ht'
  have ht'' : (3:V)^16∣t-(t0:V) := small_mod (by decide) ht'
  choose A hA hA' using coef_integral t r ht'' hr'
  choose B hB hB' using model_integral t r ht'' hr'
  exact ⟨t,r,ht,hr,A,Matrix.of B,fun i => ⟨hA i,hA' i⟩,fun i j => ⟨hB i j,hB' i j⟩⟩

end
end FctCubeSeven.C5.Third

end

section

/-!
Specialization of the actual elliptic period at two.  One pair of
period labels works for every point in the chosen local chart.
-/
namespace FctCubeSeven.C5.First

open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
open Octic.Flex Matrix KleinTensor
open scoped Classical

noncomputable section

variable {k : Type} [Field k] [CharZero k] (V : ValuationSubring k)

private theorem normalized_coordinates {a s y z : k} (ha : a^7 = 1)
    (hs : s ≠ 0) (hyz : y*z ≠ 0) :
    let b := a*s
    let c := a^4*(y*s)
    let d := a^2*(z*s)
    b*c*d = s^3*(y*z) ∧
      Minimal.toX (Cyclic.X b c d) = topX a y z / (y*z) ∧
      Minimal.toY (Cyclic.X b c d) (Cyclic.Y b c d) = topY a y z / (y*z) := by
  intro b c d
  obtain ⟨hy,hz⟩ := mul_ne_zero_iff.mp hyz
  have h : b*c*d=s^3*(y*z) := by
    change a*s*(a^4*(y*s))*(a^2*(z*s))=s^3*(y*z)
    linear_combination (s^3*y*z)*ha
  have hu : Cyclic.U b c d = s^3*(lead a y z+y*z) := by
    dsimp only [b,c,d,Cyclic.U,lead]
    linear_combination (s^3*(a^3*y^2*z+y*z))*ha
  have hv : Cyclic.V b c d = s^3*trail a y z := by
    dsimp only [b,c,d,Cyclic.V,trail]
    linear_combination (s^3*(a^2*y^2+a*y*z^2))*ha
  refine ⟨h, ?_, ?_⟩
  · rw [Minimal.toX,Cyclic.X,hu,h,topX]
    field_simp [hs,hy,hz] <;> ring
  · rw [Minimal.toY,Cyclic.X,Cyclic.Y,Cyclic.W,hu,hv,h,topY]
    field_simp [hs,hy,hz] <;> linear_combination 16*h

private theorem local_coordinates (a : V) (q : Screen V) (hu : IsUnit (q.y*q.z)) :
    ∃ x y : V, Coord a q x y :=
  ⟨fraction (topX a q.y q.z) (q.y*q.z) hu,
    fraction (topY a q.y q.z) (q.y*q.z) hu,
    fraction_mul _ _ _, fraction_mul _ _ _⟩

/-- A normalized screen gives integral affine coordinates on the minimal quotient. -/
theorem projected_coordinates
    {a : V} (ha : IsPrimitiveRoot (a:k) 7) {q : Screen V} {v : Fin 3 → k}
    (hm : Matches V q v) (hu : IsUnit (q.y*q.z)) (hv : Cyclic.Family.Clean v) :
    ∃ x y : V, ∃ p : (Minimal.model k).Nonsingular (x:k) (y:k),
      Coord a q x y ∧
      Minimal.hom (Cyclic.Family.value (diagonalM (a:k) *ᵥ v)) =
        Point.some (x:k) (y:k) p := by
  obtain ⟨x,y,hxy⟩ := local_coordinates V a q hu
  let w := diagonalM (a:k) *ᵥ v
  have hw : Cyclic.Family.Clean w := by
    have h := Cyclic.Family.word_ok ha hv [.d]
    simpa only [TripleTrace.mat,TripleTrace.gen,mul_one,show (1 : ZMod 7).val=1 by decide,
      pow_one] using h
  have huv : (q.y:k)*(q.z:k) ≠ 0 := by
    have h := (hu.map V.subtype).ne_zero
    simpa only [map_mul,ValuationSubring.subtype_apply] using h
  have h₀ : w 0=(a:k)*v 0 := by simp [w,diagonal_vec]
  have h₁ : w 1=(a:k)^4*((q.y:k)*v 0) := by
    change (diagonalM (a:k) *ᵥ v) 1 = _
    rw [diagonal_vec]
    simp [hm.2.1]
  have h₂ : w 2=(a:k)^2*((q.z:k)*v 0) := by
    change (diagonalM (a:k) *ᵥ v) 2 = _
    rw [diagonal_vec]
    simp [hm.2.2]
  have he := normalized_coordinates ha.pow_eq_one hm.1 huv
  dsimp only at he
  rw [←h₀,←h₁,←h₂] at he
  have hp : w 0*w 1*w 2 ≠ 0 := by
    rw [he.1]
    exact mul_ne_zero (pow_ne_zero _ hm.1) huv
  have ex : Minimal.toX (Cyclic.X (w 0) (w 1) (w 2)) = (x:k) := by
    rw [he.2.1,div_eq_iff huv]
    simpa only [Coord,topX,lead,map_sub,map_add,map_mul,map_pow,ValuationSubring.subtype_apply]
      using (congrArg V.subtype hxy.1).symm
  have ey : Minimal.toY (Cyclic.X (w 0) (w 1) (w 2)) (Cyclic.Y (w 0) (w 1) (w 2)) = (y:k) := by
    rw [he.2.2,div_eq_iff huv]
    simpa only [Coord,topY,lead,trail,map_sub,map_add,map_mul,map_pow,ValuationSubring.subtype_apply]
      using (congrArg V.subtype hxy.2).symm
  have hk : FctCubeSeven.Octic.klein (w 0) (w 1) (w 2) = 0 := hw
  have hfin : (Minimal.short k).Nonsingular (Cyclic.X (w 0) (w 1) (w 2))
      (Cyclic.Y (w 0) (w 1) (w 2)) := Cyclic.finite_lift hk hp
  have hmin : (Minimal.model k).Nonsingular (x:k) (y:k) := by
    rw [←ex,←ey]
    exact Minimal.nonsingular hfin
  refine ⟨x,y,hmin,hxy,?_⟩
  change Minimal.hom (Cyclic.Family.value w) = _
  have hvalue : Cyclic.Family.value w =
      (Point.some _ _ hfin : (Cyclic.E k).Point) :=
    (Cyclic.Family.value_eq hw).trans (Cyclic.image_finite hk hp)
  calc
    _ = Minimal.hom (Point.some _ _ hfin) :=
      congrArg (fun p : (Cyclic.E k).Point => Minimal.hom p) hvalue
    _ = Point.some _ _ (Minimal.nonsingular hfin) := Minimal.hom_some hfin
    _ = _ := by rw [Point.some.injEq]; exact ⟨ex,ey⟩

private theorem cut_same {t d : V} {q r : Screen V} (h : Diff t d q r) :
    cut t q.y=cut t r.y ∧ cut t q.z=cut t r.z := by
  have f : ∀ a b : V, pi t^2∣a-b-pi t*d → cut t a=cut t b := by
    intro a b h'
    have he : cut t a=cut t (b+pi t*d) :=
      cut_eq.mpr ((dvd_pow_self _ (by decide : (2:ℕ)≠0)).trans (by
        simpa only [sub_add_eq_sub_sub] using h'))
    simpa only [map_add,map_mul,cut_pi,zero_mul,add_zero] using he
  exact ⟨f _ _ h.1,f _ _ h.2⟩

theorem Diff.small {t d : V} {q r : Screen V} (h : Diff t d q r) (hr : Small t r) :
    Small t q := ⟨(cut_same V h).1.trans hr.1,(cut_same V h).2.trans hr.2⟩

theorem Diff.big {t d : V} {q r : Screen V} (h : Diff t d q r) (hr : Big t r) :
    Big t q := ⟨(cut_same V h).1.trans hr.1,(cut_same V h).2.trans hr.2⟩

variable [CharP (ResidueField V) 2]

private theorem seven_ne_zero : (7 : ResidueField V) ≠ 0 := by
  have h : (7:ResidueField V)=1 := by linear_combination 3*residue_two V
  rw [h]
  exact one_ne_zero

private theorem res_cut {t a b : V} (ht : Octic.Rel t) (h : cut t a=cut t b) :
    residue V a=residue V b :=
  res_congr V (res_pi V ht) (cut_eq.mp h)

variable [IsAlgClosed k]

/-- The actual good reduction homomorphism after the change of Weierstrass variables. -/
def dyadicProjection : (Cyclic.E k).Point →+ (Good.minimal (ResidueField V)).Point :=
  (Good.red2 (residue V) residue_surjective (seven_ne_zero V)).comp Minimal.hom

theorem dyadic_some {x y : V} (p : (Good.minimal k).Nonsingular (x:k) (y:k))
    (P : (Cyclic.E k).Point) (h : Minimal.hom P=Point.some (x:k) (y:k) p) :
    ∃ q, dyadicProjection V P = Point.some (residue V x) (residue V y) q := by
  let A := Good.minimal_good (residue V) (seven_ne_zero V)
  have hx : Good.Maps (residue V) (x:k) (residue V x) := ⟨x,rfl,rfl⟩
  have hy : Good.Maps (residue V) (y:k) (residue V y) := ⟨y,rfl,rfl⟩
  let q := A.equation p.1 hx hy
  refine ⟨q,?_⟩
  change Good.red2 (residue V) residue_surjective (seven_ne_zero V) (Minimal.hom P)=_
  rw [h]
  exact A.hom_some residue_surjective (Good.minimal_smooth (by norm_num)) p hx hy q

theorem small_image {t : V} (g : Configuration V t) {q : Screen V}
    {v : Fin 3 → k} (hm : Matches V q v) (hs : Small t q) (hv : Cyclic.Family.Clean v) :
    ∃ p, dyadicProjection V (Cyclic.Family.value (diagonalM (g.ζ:k) *ᵥ v)) =
      Point.some (residue V t) (residue V t+1) p := by
  obtain ⟨x,y,p,hq,he⟩ :=
    projected_coordinates V g.primitive hm (pair_unit V g.layer.rel (.inl hs)) hv
  obtain ⟨hx,hy,_⟩ := small_coord hs hq (cut_two g.layer.rel (g.layer.etaUnit V))
    (g.cut_seven V)
  have hx' := res_cut V g.layer.rel hx
  have hy0 : cut t y=cut t (t+1) := by simpa only [map_add,map_one] using hy
  have hy' : residue V y=residue V t+1 := by
    simpa only [map_add,map_one] using res_cut V g.layer.rel hy0
  obtain ⟨h,hh⟩ := dyadic_some V p _ he
  have h' : (Good.minimal (ResidueField V)).Nonsingular (residue V t) (residue V t+1) := by
    simpa only [hx',hy'] using h
  refine ⟨h',hh.trans ?_⟩
  rw [Point.some.injEq]
  exact ⟨hx',hy'⟩

theorem big_image {t : V} (g : Configuration V t) {q : Screen V}
    {v : Fin 3 → k} (hm : Matches V q v) (hs : Big t q) (hv : Cyclic.Family.Clean v) :
    ∃ p, dyadicProjection V (Cyclic.Family.value (diagonalM (g.ζ:k) *ᵥ v)) =
      Point.some (residue V t+1) (residue V t) p := by
  obtain ⟨x,y,p,hq,he⟩ :=
    projected_coordinates V g.primitive hm (pair_unit V g.layer.rel (.inr hs)) hv
  obtain ⟨hx,hy⟩ := big_coord hs hq (cut_two g.layer.rel (g.layer.etaUnit V))
    (g.cut_seven V)
  have hx0 : cut t x=cut t (t+1) := by simpa only [map_add,map_one] using hx
  have hx' : residue V x=residue V t+1 := by
    simpa only [map_add,map_one] using res_cut V g.layer.rel hx0
  have hy' := res_cut V g.layer.rel hy
  obtain ⟨h,hh⟩ := dyadic_some V p _ he
  have h' : (Good.minimal (ResidueField V)).Nonsingular (residue V t+1) (residue V t) := by
    simpa only [hx',hy'] using h
  refine ⟨h',hh.trans ?_⟩
  rw [Point.some.injEq]
  exact ⟨hx',hy'⟩

end

section
open FctCubeSeven.Octic FctCubeSeven.Octic.Pull TripleTrace Cyclic Cyclic.Family
open FctCubeSeven.C5.Realization

variable {k : Type} [Field k] [CharZero k]
    {V : ValuationSubring k} [CharP (ResidueField V) 2] {t : V}

/-- Use the same labels on the globally chosen frame for every local screen. -/
theorem Configuration.transport (g : Configuration V t)
    {ζ : k} {N : M k} (hz : IsPrimitiveRoot ζ 7)
    (hN : Compatible 4 N 1) (hv : Above (N *ᵥ incl record5.anchor) (97336/81:k)) :
    ∃ i l : Idx, ∀ q : V0, Two.F (q 0) (q 1) (q 2)=0 →
      projection ζ (N *ᵥ incl q) i l =
        value (diagonalM (g.ζ:k) *ᵥ (g.N *ᵥ incl q)) := by
  obtain ⟨n,hn,hcp,he⟩ := hz.isPrimitiveRoot_iff.mp g.primitive
  let r : ZMod 7 := n
  have hrn : r.val=n := ZMod.val_natCast_of_lt hn
  have hr : r≠0 := by
    intro h
    have h0 : n=0 := hrn.symm.trans (by rw [h,ZMod.val_zero])
    apply g.primitive.ne_one (by decide)
    rw [←he,h0,pow_zero]
  have hpow : ζ^r.val=(g.ζ:k) := by rw [hrn,he]
  have hg : Above (g.N *ᵥ incl record5.anchor) (97336/81:k) := by
    rw [anchor_eq]
    exact above g.model
  obtain ⟨a,d,hd,hm⟩ :=
    Cyclic.Passport.transport_word g.primitive hN (g.model.compatible record5_base.1)
      g.model.unit record5.anchor hv hg
  let w : Word := .d::a
  let b := changeWord r w
  refine ⟨act b none, act b (some 0),?_⟩
  intro q hq
  have hc : Clean (N *ᵥ incl q) := by
    have h := hN q
    have hq' : fi 4 q=0 := by
      unfold fi
      rwa [← Two.original]
    rw [hq',Rat.cast_zero,one_mul] at h
    exact h.symm
  have hword : Clean (TripleTrace.mat (g.ζ:k) w *ᵥ (N *ᵥ incl q)) := word_ok g.primitive hc w
  rw [recorded hz hv hc b, show b=changeWord r w from rfl,change_mat ζ hz r hr,hpow]
  have heq : diagonalM (g.ζ:k) *ᵥ (g.N *ᵥ incl q) =
      d • (TripleTrace.mat (g.ζ:k) w *ᵥ (N *ᵥ incl q)) := by
    rw [hm,smul_mulVec,←mulVec_mulVec,mulVec_smul,show w=.d::a from rfl,TripleTrace.mat,TripleTrace.gen,
      show (1:ZMod 7).val=1 by decide,pow_one,←mulVec_mulVec]
  rw [heq,rescale hword hd]

end

end FctCubeSeven.C5.First

end

section

/-!
Transport a recovered integral frame into actual quotient coordinates, using
the same global Klein model at every local place. Only this specialization
step is asserted here, not a rank bound or exhaustiveness of the rows.
-/

namespace FctCubeSeven.GridFrames
open Matrix Octic Octic.Pull Octic.Flex Cyclic Cyclic.Family Cyclic.Special TripleTrace
open Good
noncomputable section

def vint (R : Type) [Ring R] (a b c : ℤ) : Pull.V R :=
  ![(a:R),(b:R),(c:R)]

private theorem map_vint {R S : Type} [Ring R] [Ring S] (f : R →+* S) (a b c : ℤ) :
    f ∘ vint R a b c = vint S a b c := by
  funext i
  fin_cases i <;> simp [Function.comp_def,vint]

private theorem incl_vint {K : Type} [Field K] [CharZero K] (a b c : ℤ) :
    Pull.incl (vint ℚ a b c) = vint K a b c := by
  funext i
  fin_cases i <;> simp [Pull.incl,vint]

def coordinates (F : Type) [Field F] (D : Pull.M ℤ) (a b c : ℤ) : Pull.V F :=
  (D.map (Int.castRingHom F)) *ᵥ vint F a b c

theorem coordinates_map {F S:Type} [Field F] [Field S] (φ:F→+*S)
    (D:Pull.M ℤ) (a b c:ℤ) :
    φ ∘ coordinates F D a b c=coordinates S D a b c := by
  have hD : (D.map (Int.castRingHom F)).map φ = D.map (Int.castRingHom S) := by
    ext i j
    simp
  funext i
  simpa only [Function.comp_apply,coordinates,hD,map_vint] using
    RingHom.map_mulVec φ (D.map (Int.castRingHom F)) (vint F a b c) i

theorem coordinates_ne {F : Type} [Field F] {p : ℕ} [CharP F p]
    (hp : p.Prime) {D : Pull.M ℤ} (hD : ¬(p:ℤ) ∣ Seeds.vol D)
    {a b c : ℤ} (hprim : PrimitiveRep a b c) :
    coordinates F D a b c ≠ 0 := by
  have hd0 : (D.map (Int.castRingHom F)).det ≠ 0 := by
    change ((Int.castRingHom F).mapMatrix D).det≠0
    rw [← (Int.castRingHom F).map_det D, ← Seeds.vol_eq]
    change (Seeds.vol D:F)≠0
    exact fun h => hD ((CharP.intCast_eq_zero_iff F p (Seeds.vol D)).mp h)
  intro hz
  have hv : vint F a b c = 0 := Matrix.eq_zero_of_mulVec_eq_zero hd0 hz
  have ha : (a:F)=0 := congrFun hv 0
  have hb : (b:F)=0 := congrFun hv 1
  have hc : (c:F)=0 := congrFun hv 2
  have H (x:ℤ) (h : (x:F)=0) : (x:ZMod p)=0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mpr ((CharP.intCast_eq_zero_iff F p x).mp h)
  rcases hprim p hp with h | h | h
  · exact h (H a ha)
  · exact h (H b hb)
  · exact h (H c hc)

theorem lift_coordinates {K : Type} [Field K] {R : ValuationSubring K}
    {p : ℕ} {A : Pull.M R} {D : Pull.M ℤ}
    (hA : ∀ i j, (p:R)^2 ∣ A i j - (D i j:R)) (a b c : ℤ) (i : Fin 3) :
    (p:R)^2 ∣ (A *ᵥ vint R a b c) i - ((D *ᵥ vint ℤ a b c) i : R) := by
  have hD : ((D *ᵥ vint ℤ a b c) i : R) =
      ((D.map (Int.castRingHom R)) *ᵥ vint R a b c) i := by
    have hh := RingHom.map_mulVec (Int.castRingHom R) D (vint ℤ a b c) i
    change (Int.castRingHom R) ((D *ᵥ vint ℤ a b c) i) =
      ((D.map (Int.castRingHom R)) *ᵥ ((Int.castRingHom R) ∘ vint ℤ a b c)) i at hh
    rw [map_vint (Int.castRingHom R) a b c] at hh
    simpa only [Int.coe_castRingHom] using hh
  rw [hD]
  have hE :
      (A *ᵥ vint R a b c) i - ((D.map (Int.castRingHom R)) *ᵥ vint R a b c) i =
      ((A i 0 - (D i 0:R))*(a:R) + (A i 1 - (D i 1:R))*(b:R)) +
        (A i 2 - (D i 2:R))*(c:R) := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.map_apply,
      Int.coe_castRingHom, vint, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [hE]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_left (hA i 0) _) (dvd_mul_of_dvd_left (hA i 1) _))
    (dvd_mul_of_dvd_left (hA i 2) _)

variable {K F : Type} [Field K] [Field F] [CharZero K]
  {R : ValuationSubring K} {p : ℕ} [CharP F p]

private theorem residue_entries (ρ : R →+* F) {A : Pull.M R} {D : Pull.M ℤ}
    (hA : ∀ i j, (p:R)^2 ∣ A i j - (D i j:R)) :
    A.map ρ = D.map (Int.castRingHom F) := by
  ext i j
  obtain ⟨v,hv⟩ := hA i j
  have h := congrArg ρ hv
  rw [map_sub,map_intCast,map_mul,map_pow,map_natCast,CharP.cast_eq_zero F p,
    zero_pow (by decide : (2:ℕ)≠0),zero_mul] at h
  exact sub_eq_zero.mp h

private theorem near_coordinates (ρ : R →+* F) {A : Pull.M R} {D : Pull.M ℤ}
    (hA : A.map ρ = D.map (Int.castRingHom F)) {d : K} (hd:d≠0) (a b c:ℤ) :
    Good.Near ρ (d⁻¹ • ((d • A.map R.subtype) *ᵥ Pull.incl (vint ℚ a b c)))
      (coordinates F D a b c) := by
  rw [incl_vint,smul_mulVec,smul_smul,inv_mul_cancel₀ hd,one_smul]
  intro j
  refine ⟨(A *ᵥ vint R a b c) j, ?_, ?_⟩
  · simpa only [map_vint] using RingHom.map_mulVec R.subtype A (vint R a b c) j
  · simpa only [map_vint,hA,coordinates] using RingHom.map_mulVec ρ A (vint R a b c) j

theorem actual_projection [IsAlgClosed K] (ρ : R →+* F) [IsLocalHom ρ]
    (hρ : Function.Surjective ρ) (hp:p.Prime) (h2:(2:F)≠0) (h7:(7:F)≠0)
    {ζ:K} {η:F} (hz:IsPrimitiveRoot ζ 7) (hh:IsPrimitiveRoot η 7)
    {i:Fin 10} {E:KleinTensor.Entry} (he:E.Checked) (hr:E.Registered i)
    {t₀:K} {N:Pull.M K} (hN:E.Represents t₀ N)
    {t r l b:ℤ} {D:Pull.M ℤ} (hSeed:Seeds.Matches E p t r l b D) :
    ∃ J : Bool → Bool → Idx × Idx, ∀ e s : Bool, ∀ x y z : ℤ,
      PrimitiveRep x y z → Quartic i x y z=0 →
      Good.red ρ hρ h2 h7
        (projection ζ (N *ᵥ Pull.incl (vint ℚ x y z)) (J e s).1 (J e s).2) =
          Good.model (Good.sign η e) (coordinates F D x y z) h2 h7 s := by
  obtain ⟨v,A,d,hd,hM,hAdvd⟩ := Seeds.lift_model ρ hSeed he
  have hDet : ¬ (p:ℤ) ∣ Seeds.vol D := hSeed.2.2.2.2.2.2.2.2.2.2.1
  have hAd : A.map ρ = D.map (Int.castRingHom F) := residue_entries ρ hAdvd
  obtain ⟨J,hJ⟩ := Good.reduce_models (ρ:=ρ) hρ h2 h7 hz hh
    (hN.compatible hr) (hM.compatible hr) hM.unit E.anchor (hN.above hr) (hM.above hr)
  refine ⟨J,?_⟩
  intro e s x y z hprim hquartic
  have hq : Pull.fi i (vint ℚ x y z) = 0 := by
    change Quartic i (x:ℚ) (y:ℚ) (z:ℚ)=0
    exact hquartic
  exact hJ e s (vint ℚ x y z) hq d⁻¹ (inv_ne_zero hd) (coordinates F D x y z)
    (coordinates_ne hp hDet hprim) (near_coordinates ρ hAd hd x y z)

theorem coordinates_clean [IsAlgClosed K] (ρ : R →+* F) [IsLocalHom ρ]
    {i:Fin 10} {E:KleinTensor.Entry} (he:E.Checked) (hr:E.Registered i)
    {t r l b:ℤ} {D:Pull.M ℤ} (hSeed:Seeds.Matches E p t r l b D)
    {x y z:ℤ} (hquartic:Quartic i x y z=0) :
    Clean (coordinates F D x y z) := by
  obtain ⟨v,A,d,hd,hM,hAdvd⟩ := Seeds.lift_model ρ hSeed he
  have hAd : A.map ρ = D.map (Int.castRingHom F) := residue_entries ρ hAdvd
  have hq : Pull.fi i (vint ℚ x y z) = 0 := by
    change Quartic i (x:ℚ) (y:ℚ) (z:ℚ)=0
    exact hquartic
  have hf := hM.compatible hr (vint ℚ x y z)
  rw [hq,Rat.cast_zero,one_mul] at hf
  have hc : Clean ((d • A.map R.subtype) *ᵥ Pull.incl (vint ℚ x y z)) := hf.symm
  exact (near_coordinates ρ hAd hd x y z).clean (scale hc d⁻¹)

end
end FctCubeSeven.GridFrames

end

section

/-! Exact projective transport before reduction, for retaining the full
second-order information at the main prime. The supplied root is arbitrary;
in particular it can be the already prescribed lift modulo 251 squared. -/
namespace FctCubeSeven.GridFrames

open Matrix Octic Octic.Flex Cyclic Cyclic.Family Cyclic.Special TripleTrace
open scoped Classical

noncomputable section

variable {K : Type} [Field K] [CharZero K]

def exactView (ξ:K) (e s:Bool) (v:Pull.V K) : Pull.V K :=
  diagonalM (Good.sign ξ e) *ᵥ (if s then rawM (ξ+ξ^6) *ᵥ v else v)

theorem exactView_smul (ξ d:K) (e s:Bool) (v:Pull.V K) :
    exactView ξ e s (d • v)=d • exactView ξ e s v := by
  cases s <;> simp only [exactView,Bool.false_eq_true,ite_false,ite_true,mulVec_smul]

private theorem selected_value {ξ:K} (hξ:IsPrimitiveRoot ξ 7)
    (e s:Bool) (v:Pull.V K) :
    value (TripleTrace.mat ξ (Good.selected e s) *ᵥ v)=value (exactView ξ e s v) := by
  have hd : gen ξ (if e then Step.e else Step.d)=diagonalM (Good.sign ξ e) := by
    cases e
    · change diagonalM (ξ^1)=diagonalM ξ
      rw [pow_one]
    · rfl
  cases s
  · simp only [Good.selected,Bool.false_eq_true,ite_false,TripleTrace.mat,hd,Matrix.mul_one,exactView]
  simp only [Good.selected,ite_true,TripleTrace.mat,hd,Matrix.mul_one,exactView]
  change value ((diagonalM (Good.sign ξ e)*reflectionM (ξ+ξ^6)) *ᵥ v)=_
  have hn := d_ne _ (row_parameter ξ hξ.pow_eq_one (hξ.ne_one (by decide)))
  rw [←mulVec_mulVec,reflectionM,smul_mulVec,mulVec_smul,value_invariant _ (inv_ne_zero hn)]

theorem transport_exact {ζ ξ:K} (hz:IsPrimitiveRoot ζ 7) (hξ:IsPrimitiveRoot ξ 7)
    {i:Fin 10} {N M:Pull.M K} (hN:Pull.Compatible i N 1) (hM:Pull.Compatible i M 1)
    (hd:M.det≠0) (p:Pull.V ℚ) {j:K}
    (hv:Above (N *ᵥ Pull.incl p) j) (hw:Above (M *ᵥ Pull.incl p) j) :
    ∃ J:Bool → Bool → Idx × Idx, ∀ e s:Bool, ∀ q:Pull.V ℚ, Pull.fi i q=0 →
      projection ζ (N *ᵥ Pull.incl q) (J e s).1 (J e s).2 =
        value (exactView ξ e s (M *ᵥ Pull.incl q)) := by
  obtain ⟨n,hn,hcop,he⟩ := hz.isPrimitiveRoot_iff.mp hξ
  let r : ZMod 7 := n
  have hrn : r.val=n := ZMod.val_natCast_of_lt hn
  have hr : r≠0 := by
    intro h
    have h0 : n=0 := hrn.symm.trans (by rw [h,ZMod.val_zero])
    apply hξ.ne_one (by decide)
    rw [←he,h0,pow_zero]
  have hrξ : ζ^r.val=ξ := by rw [hrn]; exact he
  obtain ⟨a,c,hc,hm⟩ := Passport.transport_word hξ hN hM hd p hv hw
  refine ⟨fun e s=>(act (changeWord r (Good.entry e s a)) none,
    act (changeWord r (Good.entry e s a)) (some 0)),?_⟩
  intro e s q hq
  have hclean : Clean (N *ᵥ Pull.incl q) := by
    have hf := hN q
    rw [hq,Rat.cast_zero,one_mul] at hf
    exact hf.symm
  have hMv : TripleTrace.mat ξ a *ᵥ (N *ᵥ Pull.incl q)=c⁻¹ • (M *ᵥ Pull.incl q) := by
    rw [hm,smul_mulVec,←mulVec_mulVec,smul_smul,inv_mul_cancel₀ hc,one_smul]
  change projection ζ (N *ᵥ Pull.incl q) (act (changeWord r (Good.entry e s a)) none)
    (act (changeWord r (Good.entry e s a)) (some 0)) = _
  rw [recorded hz hv hclean,change_mat ζ hz r hr,hrξ,Good.entry,mat_append,
    ←mulVec_mulVec,hMv,mulVec_smul,value_invariant _ (inv_ne_zero hc)]
  exact selected_value hξ e s _

variable {F:Type} [Field F] {R:ValuationSubring K} {p:ℕ} [CharP F p]

theorem transport_lift [IsAlgClosed K] (ρ:R→+*F) [IsLocalHom ρ]
    {ζ ξ:K} (hz:IsPrimitiveRoot ζ 7) (hξ:IsPrimitiveRoot ξ 7)
    {i:Fin 10} {E:KleinTensor.Entry} (he:E.Checked) (hr:E.Registered i)
    {t₀:K} {N:Pull.M K} (hN:E.Represents t₀ N)
    {t r l b:ℤ} {D:Pull.M ℤ} (hSeed:Good.Seeds.Matches E p t r l b D) :
    ∃ A:Pull.M R,
      (∀ i j, (p:R)^2 ∣ A i j - (D i j:R)) ∧
      ∃ J:Bool → Bool → Idx × Idx, ∀ e s:Bool, ∀ q:Pull.V ℚ, Pull.fi i q=0 →
        projection ζ (N *ᵥ Pull.incl q) (J e s).1 (J e s).2 =
          value (exactView ξ e s (A.map R.subtype *ᵥ Pull.incl q)) := by
  obtain ⟨v,A,c,hc,hm,hd⟩ := Good.Seeds.lift_model ρ hSeed he
  obtain ⟨J,hJ⟩ := transport_exact hz hξ (hN.compatible hr) (hm.compatible hr)
    hm.unit E.anchor (hN.above hr) (hm.above hr)
  refine ⟨A,hd,J,?_⟩
  intro e s q hq
  rw [hJ e s q hq,smul_mulVec,exactView_smul,value_invariant _ hc]

end
end FctCubeSeven.GridFrames

end

section

/-! Integral linear maps and the exact Klein-to-cyclic projection
preserve parallel infinitesimal displacements. This contains no
C10-specific point, chart or numeric parameters. -/
namespace FctCubeSeven.Smooth.ProjectionTransport

open Matrix Octic Octic.Flex Cyclic Cyclic.Family
open ProjectionJet C5.Formal GridFrames
open scoped Classical

noncomputable section

variable {L : Type} [NormedField L] [IsUltrametricDist L] [CharZero L]

def PVec (d e:L) (a b c:Pull.V L) : Prop := ∀ i,Parallel d e (a i) (b i) (c i)

theorem matrix_parallel {d e:L} {a b c:Pull.V L} (M:Pull.M L)
    (hM:∀ i j, ‖M i j‖≤1) (he:e≠0) (hdR:‖d‖<1) (heR:‖e‖<1)
    (h:PVec d e a b c) : PVec d e (M *ᵥ a) (M *ᵥ b) (M *ᵥ c) := by
  intro i
  have ht (j:Fin 3) : Parallel d e (M i j*a j) (M i j*b j) (M i j*c j) :=
    (Parallel.const d e (hM i j)).mul (h j) he hdR heR
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  exact ((ht 0).add (ht 1)).add (ht 2)

private theorem pow_unit {x:L} (h:‖x‖≤1) (n:ℕ) : ‖x^n‖≤1 := by
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) h

private theorem raw_unit (ξ:L) (hξ:‖ξ‖≤1) (i j:Fin 3) :
    ‖rawM (ξ+ξ^6) i j‖≤1 := by
  have hT := sum hξ (pow_unit hξ 6)
  have hJ := diff (norm_one.le : ‖(1:L)‖≤1) (pow_unit hT 2)
  fin_cases i <;> fin_cases j <;>
    simp only [rawM,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] <;> first | exact hT | exact hJ | exact norm_one.le

private theorem diag_unit (ξ:L) (hξ:‖ξ‖≤1) (e:Bool) (i j:Fin 3) :
    ‖diagonalM (Good.sign ξ e) i j‖≤1 := by
  have hh : ‖Good.sign ξ e‖≤1 := by
    cases e
    · exact hξ
    · exact pow_unit hξ 6
  have h₄ := pow_unit hh 4
  have h₂ := pow_unit hh 2
  fin_cases i <;> fin_cases j <;>
    simp only [diagonalM,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] <;>
    first | exact hh | exact h₄ | exact h₂ | exact norm_zero.trans_le zero_le_one

theorem exact_view_parallel {d e:L} {a b c:Pull.V L} (M:Pull.M L)
    (hM:∀ i j, ‖M i j‖≤1) (he:e≠0) (hdR:‖d‖<1) (heR:‖e‖<1)
    (h:PVec d e a b c) (ξ:L) (hξ:‖ξ‖≤1) (j k:Bool) :
    PVec d e (exactView ξ j k (M *ᵥ a)) (exactView ξ j k (M *ᵥ b)) (exactView ξ j k (M *ᵥ c)) := by
  have hbase := matrix_parallel M hM he hdR heR h
  cases k
  · change PVec d e (diagonalM (Good.sign ξ j) *ᵥ M *ᵥ a)
      (diagonalM (Good.sign ξ j) *ᵥ M *ᵥ b) (diagonalM (Good.sign ξ j) *ᵥ M *ᵥ c)
    exact matrix_parallel _ (diag_unit ξ hξ j) he hdR heR hbase
  · change PVec d e (diagonalM (Good.sign ξ j) *ᵥ (rawM (ξ+ξ^6) *ᵥ M *ᵥ a))
      (diagonalM (Good.sign ξ j) *ᵥ (rawM (ξ+ξ^6) *ᵥ M *ᵥ b))
      (diagonalM (Good.sign ξ j) *ᵥ (rawM (ξ+ξ^6) *ᵥ M *ᵥ c))
    exact matrix_parallel _ (diag_unit ξ hξ j) he hdR heR
      (matrix_parallel _ (raw_unit ξ hξ) he hdR heR hbase)

theorem cyclic_y {d e x y z u v w a b c:L}
    (h:Parallel d e x y z) (g:Parallel d e u v w) (k:Parallel d e a b c)
    (hUnit:‖x*u*a‖=1) (he:e≠0) (hdR:‖d‖<1) (heR:‖e‖<1) :
    Parallel d e (Cyclic.Y x u a) (Cyclic.Y y v b) (Cyclic.Y z w c) := by
  let c2 := Parallel.const d e (IsUltrametricDist.norm_natCast_le_one L 2)
  let c3 := (Parallel.const d e (IsUltrametricDist.norm_natCast_le_one L 3)).neg
  let c4 := Parallel.const d e (IsUltrametricDist.norm_natCast_le_one L 4)
  have ht := (h.mul g he hdR heR).mul k he hdR heR
  have hU := (((h.pow he hdR heR 2).mul g he hdR heR).add
    ((g.pow he hdR heR 2).mul k he hdR heR)).add
      ((k.pow he hdR heR 2).mul h he hdR heR)
  have hU' := hU.add ht
  have hV := ((h.mul (g.pow he hdR heR 2) he hdR heR).add
    (g.mul (k.pow he hdR heR 2) he hdR heR)).add (k.mul (h.pow he hdR heR 2) he hdR heR)
  have h4t := ((c4.mul h he hdR heR).mul g he hdR heR).mul k he hdR heR
  have hW := ((c3.mul hU' he hdR heR).add (c2.mul hV he hdR heR)).add h4t
  have hi := ht.inv hUnit he hdR heR
  simpa only [Cyclic.Y,Cyclic.W,Cyclic.U,Cyclic.V,div_eq_mul_inv,Nat.cast_ofNat] using
    (c4.mul hW he hdR heR).mul hi he hdR heR

def ex (v:Pull.V L) : L := Cyclic.X (v 0) (v 1) (v 2)
def ey (v:Pull.V L) : L := Cyclic.Y (v 0) (v 1) (v 2)

theorem root_norm_le_one {ξ:L} (hξ:ξ^7=1) : ‖ξ‖≤1 := by
  by_contra! h
  have hp := one_lt_pow₀ h (by decide : (7:ℕ)≠0)
  rw [←norm_pow,hξ,norm_one] at hp
  exact (lt_irrefl 1) hp

theorem value_of_unit_chart (a:Pull.V L) (ha:Clean a) (hUnit:‖a 0*a 1*a 2‖=1) :
    ∃ p:(Cyclic.E L).Nonsingular (ex a) (ey a), value a=WeierstrassCurve.Affine.Point.some _ _ p := by
  have hn : a 0*a 1*a 2≠0 := by
    intro h
    exact zero_ne_one (by simpa only [h,norm_zero] using hUnit)
  refine ⟨Cyclic.finite_lift ha hn,?_⟩
  unfold ex ey
  exact (value_eq ha).trans (image_finite ha hn)

end
end FctCubeSeven.Smooth.ProjectionTransport

end

section

/-!
A checked integral seed and the additive bridge for the regular C5 reductions.
The statement about marks records the *same* four integers in every specialization.
This module does not assert that any of the finite character tables is realized.
-/
namespace FctCubeSeven.C5.Realization

open Matrix FctCubeSeven.Octic FctCubeSeven.Octic.Flex KleinTensor
open Cyclic Cyclic.Family Cyclic.Special KleinDiv.Fibre
open scoped Classical
noncomputable section

def seed97Matrix : Octic.Pull.M ℤ :=
  !![1819, 1, 6234; 1172, 2639, 2362; 7096, 8514, 813]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem seed97 : Good.Seeds.Matches record5 97 1219 5476 2639 8514 seed97Matrix := by
  decide +kernel

theorem model97 {k F : Type} [Field k] [Field F] [CharZero k] [IsAlgClosed k]
    [CharP F 97] {V : ValuationSubring k} (ρ : V →+* F) [IsLocalHom ρ] :
    ∃ (t : k) (A : Octic.Pull.M V) (d : k), d ≠ 0 ∧
      Entry.Represents record5 t (d • A.map V.subtype) ∧
      ∀ i j, ρ (A i j) = (seed97Matrix i j : F) := by
  obtain ⟨t, A, d, hd, hrep, hA⟩ := Good.Seeds.lift_model ρ seed97 record5_ok
  refine ⟨V.subtype t, A, d, hd, hrep, fun i j => ?_⟩
  obtain ⟨b, hb⟩ := hA i j
  have hp := congrArg ρ hb
  rw [map_sub, map_intCast, map_mul, map_pow, map_natCast,
    CharP.cast_eq_zero F 97, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul] at hp
  exact sub_eq_zero.mp hp

theorem local_map_marks {k J : Type} [Field k] [CharZero k] [AddCommGroup J]
    (ζ : k) (v : V0 → Fin 3 → k) (o p A B C : V0) (m x y z : ℤ)
    (h : periods ζ (push v (marks o p A B C m x y z)) = 0)
    (i j : Idx) (φ : (E k).Point →+ J) :
    let f := fun Q => φ (projection ζ (v Q) i j)
    m • (f p - f o) + x • (f A - f o) + y • (f B - f o) + z • (f C - f o) = 0 := by
  dsimp only
  have hz := congrFun (congrFun h i) j
  change total (fun W => projection ζ W i j) (push v (marks o p A B C m x y z)) = 0 at hz
  rw [total_push] at hz
  change signedSum ((marks o p A B C m x y z).map
    (fun u => (projection ζ (v u.1) i j, u.2))) = 0 at hz
  have H := marks_sum (fun Q : V0 => projection ζ (v Q) i j) o p A B C m x y z
  have he := H.symm.trans hz
  simpa only [map_add, map_zsmul, map_sub, map_zero] using
    congrArg (fun P : (E k).Point => φ P) he

theorem near_integral_matrix {k F : Type} [Field k] [Field F] {V : ValuationSubring k}
    (ρ : V →+* F) (A : Octic.Pull.M V) (D : Octic.Pull.M F)
    (hA : ∀ i j, ρ (A i j) = D i j) (u : Fin 3 → ℤ) :
    Good.Near ρ (A.map V.subtype *ᵥ (fun i => (u i : k)))
      (D *ᵥ (fun i => (u i : F))) := by
  intro i
  refine ⟨(A *ᵥ (fun j => (u j : V))) i, ?_, ?_⟩
  · have hc : (⇑V.subtype ∘ (fun j : Fin 3 => (u j : V))) = (fun j => (u j : k)) := by
      funext j
      exact map_intCast V.subtype (u j)
    simpa only [hc] using V.subtype.map_mulVec A (fun j => (u j : V)) i
  · have hD : A.map ρ = D := by
      ext i₁ j
      exact hA i₁ j
    have hc : (⇑ρ ∘ (fun j : Fin 3 => (u j : V))) = (fun j => (u j : F)) := by
      funext j
      exact map_intCast ρ (u j)
    simpa only [hD,hc] using ρ.map_mulVec A (fun j => (u j : V)) i

end
end FctCubeSeven.C5.Realization

end

section

/-! Finite seed identities for the main and auxiliary reductions. -/

namespace FctCubeSeven.GridSeeds
open Good.Seeds KleinTensor

def frame7_251 : Octic.Pull.M ℤ := !![1812, 6581, 32706; 39339, 7205, 46830; 5861, 17077, 27069]

set_option maxHeartbeats 8000000 in
theorem matches7_251 : Matches record7 251 23673 28632 29272 54923 frame7_251 := by
  decide +kernel

def frame7_13 : Octic.Pull.M ℤ := !![101, 127, 64; 90, 23, 19; 54, 70, 35]

set_option maxHeartbeats 8000000 in
theorem matches7_13 : Matches record7 13 133 137 100 85 frame7_13 := by
  decide +kernel

def frame8_251 : Octic.Pull.M ℤ := !![45295, 55680, 37313; 28832, 43066, 29556; 7942, 2494, 31149]

set_option maxHeartbeats 8000000 in
theorem matches8_251 : Matches record8 251 17349 22111 47002 11188 frame8_251 := by
  decide +kernel

def frame8_503 : Octic.Pull.M ℤ := !![245825, 245701, 45572; 211402, 184594, 30384; 2464, 184258, 168080]

set_option maxHeartbeats 8000000 in
theorem matches8_503 : Matches record8 503 252116 220204 10193 59620 frame8_503 := by
  decide +kernel

def frame9_251 : Octic.Pull.M ℤ := !![12205, 48529, 40952; 61860, 48446, 47559; 5613, 36145, 61193]

set_option maxHeartbeats 8000000 in
theorem matches9_251 : Matches record9 251 17394 60180 21783 48377 frame9_251 := by
  decide +kernel

def frame9_167 : Octic.Pull.M ℤ := !![13894, 2253, 12363; 12669, 21858, 12680; 18053, 22012, 23067]

set_option maxHeartbeats 8000000 in
theorem matches9_167 : Matches record9 167 11451 17309 19032 10135 frame9_167 := by
  decide +kernel

def frame10_251 : Octic.Pull.M ℤ := !![28665, 60186, 2621; 2810, 45776, 61119; 49737, 17248, 57864]

set_option maxHeartbeats 8000000 in
theorem matches10_251 : Matches record10 251 35929 21531 19180 45270 frame10_251 := by
  decide +kernel

def frame10_461 : Octic.Pull.M ℤ := !![158722, 144641, 95292; 65408, 88475, 169120; 109990, 206813, 163342]

set_option maxHeartbeats 8000000 in
theorem matches10_461 : Matches record10 461 135614 121934 100542 94580 frame10_461 := by
  decide +kernel

end FctCubeSeven.GridSeeds

end

section

/-!
Connect the standalone finite arithmetic to the *actual* elliptic
projection used by the recovered good-reduction module.
-/
namespace FctCubeSeven.C5.Third
open Matrix WeierstrassCurve WeierstrassCurve.Affine
open Octic.Flex Cyclic
open scoped Classical
noncomputable section

variable {F : Type} [Field F]

def basis (i : Fin 3) : Fin 3 → F := fun j => if j=i then 1 else 0

private theorem finite_agrees (x y z : F) (h₂ : (2:F)≠0) (h₇ : (7:F)≠0) :
    Good.finite x y z h₂ h₇=Arithmetic.finite x y z h₂ h₇ := by
  by_cases h : Octic.klein x y z=0 ∧ x*y*z≠0
  · have ha : Arithmetic.quartic x y z=0 ∧ x*y*z≠0 := h
    simp only [Good.finite,Arithmetic.finite,dite_eq_left h,dite_eq_left ha]
    with_unfolding_all rfl
  · have ha : ¬(Arithmetic.quartic x y z=0 ∧ x*y*z≠0) := h
    simp only [Good.finite,Arithmetic.finite,dite_eq_right h,dite_eq_right ha]
    with_unfolding_all rfl

theorem model_agrees (ζ : F) (i : Fin 3) (h₂ : (2:F)≠0) (h₇ : (7:F)≠0) :
    Good.model ζ (basis i) h₂ h₇ true=Arithmetic.model ζ i h₂ h₇ := by
  fin_cases i <;>
    simp [Good.model,Good.cross,Octic.Flex.raw_vec,Octic.Flex.row,basis,Arithmetic.model,
      finite_agrees,Fin.ext_iff] <;> with_unfolding_all rfl

variable [CharP F 3]

theorem residue_lines (ζ : F) (hz : IsPrimitiveRoot ζ 7) (h₂ : (2:F)≠0) (h₇ : (7:F)≠0) :
    ∃ T : (E F).Point, addOrderOf T=7 ∧
      Good.model ζ (basis 2) h₂ h₇ true - Good.model ζ (basis 1) h₂ h₇ true = T ∧
      Good.model ζ (basis 0) h₂ h₇ true - Good.model ζ (basis 1) h₂ h₇ true = (3:ℕ) • T := by
  obtain ⟨T, hT, h21, h01⟩ := Arithmetic.residue_lines ζ hz h₂ h₇
  refine ⟨T, ?_, ?_, ?_⟩
  · with_unfolding_all exact hT
  · rw [model_agrees,model_agrees]
    with_unfolding_all exact h21
  · rw [model_agrees,model_agrees]
    with_unfolding_all exact h01

end
end FctCubeSeven.C5.Third

end

section

/-! Choose the actual seventh root with the prescribed sign and two digits. -/
namespace FctCubeSeven.GridFrames

open Polynomial Octic
open scoped Classical

noncomputable section

variable {K F:Type} [Field K] [CharZero K] [IsAlgClosed K] [Field F] [CharP F 251]
    {V:ValuationSubring K} (ρ:V→+*F) [IsLocalHom ρ]

theorem root251_exact :
    ∃ I ξ:V, I^2= -1 ∧ IsPrimitiveRoot (V.subtype ξ) 7 ∧
      ρ ξ=53+63*ρ I ∧ (251:V)^2∣ξ-(32432+52271*I) := by
  obtain ⟨I,hI⟩ := Good.Seeds.quadratic V (-1)
  have hI' : I^2= -1 := by simpa only [Int.cast_neg,Int.cast_one] using hI
  have hρI : (ρ I)^2= -1 := by
    simpa only [map_pow,map_neg,map_one] using congrArg ρ hI'
  have hη := Good.Seeds.root251 hρI
  let f : V[X] := X^7-C 1
  have hfm : f.Monic := by
    apply monic_X_pow_sub
    simp
  have hfr : (f.map ρ).eval (53+63*ρ I)=0 := by
    simp [f,hη.pow_eq_one]
  obtain ⟨ξ,hξ,hξr⟩ := Good.Seeds.lift_any f hfm _ hfr
  have hξ' : ξ^7=1 := by simpa [f,sub_eq_zero] using hξ
  have hx : IsPrimitiveRoot (V.subtype ξ) 7 := by
    apply isPrimitiveRoot_of_mem_nthRootsFinset (by decide)
    · rw [mem_nthRootsFinset (by decide),←map_pow,hξ',map_one]
    intro h
    have hh : ξ=1 := V.subtype_injective (by simpa only [map_one] using h)
    exact hη.ne_one (by decide) (by rw [←hξr,hh,map_one])
  exact ⟨I,ξ,hI',hx,hξr,Good.Seeds.root_lift hI' hx hξr⟩

end
end FctCubeSeven.GridFrames

end
