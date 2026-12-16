import Conjectures.Goldbach.FctCube7.GoodModel
import Conjectures.Goldbach.FctCube7.PackedC5DyadicStack
import Conjectures.Goldbach.FctCube7.PackedC5PrimeStack
import Conjectures.Goldbach.FctCube7.PrimitiveRep

section JoinFiveThreeSeeds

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


end JoinFiveThreeSeeds

section JoinFiveThreeChart

/-!
At three the C5 tensor has a rank-one projective leading term.
The integral model below keeps the three row depths (1, 0, 3)
and the actual divisibility by 3 before taking residues.
-/
namespace FctCubeSeven.C5.Third
open IsLocalRing Matrix FctCubeSeven.Octic FctCubeSeven.Octic.Flex KleinTensor Cyclic.Special C5.Realization
open scoped Classical
noncomputable section

variable {k : Type} [Field k] [CharZero k]

structure Shape (V : ValuationSubring k) where
  π : V
  l : Vˣ
  b : Vˣ
  U : Pull.M V
  powπ : π^7=3
  congr : ∀ i j : Fin 3, (3:V) ∣ U i j - (leading i j : V)

variable {V : ValuationSubring k} [CharP (ResidueField V) 3]

private theorem res3 : (residue V) (3:V)=0 := by
  rw [map_ofNat]
  exact_mod_cast CharP.cast_eq_zero (ResidueField V) 3

theorem Shape.pi_ne (D : Shape V) : D.π≠0 := by
  intro hh
  have he := D.powπ
  rw [hh,zero_pow (by decide : (7:ℕ)≠0)] at he
  exact (by norm_num : (0:V)≠3) he

theorem Shape.res_pi (D : Shape V) : residue V D.π=0 := by
  apply eq_zero_of_pow_eq_zero (n:=7)
  rw [←map_pow,D.powπ,res3]

theorem Shape.res_U (D : Shape V) (i j : Fin 3) :
    residue V (D.U i j)=(leading i j : ResidueField V) := by
  obtain ⟨a,ha⟩ := D.congr i j
  have h := congrArg (residue V) ha
  rw [map_sub,map_intCast,map_mul,res3,zero_mul] at h
  exact sub_eq_zero.mp h

def Shape.matrix (D : Shape V) : Pull.M V :=
  Matrix.diagonal ![D.π,(D.l:V),D.π^3*(D.b:V)] * D.U

theorem Shape.mulVec (D : Shape V) (v : Pull.V V) :
    D.matrix *ᵥ v =
      ![D.π*(D.U *ᵥ v) 0,(D.l:V)*(D.U *ᵥ v) 1,D.π^3*(D.b:V)*(D.U *ᵥ v) 2] := by
  rw [Shape.matrix,←Matrix.mulVec_mulVec]
  funext i
  fin_cases i <;> rw [Matrix.mulVec_diagonal] <;> rfl

private theorem Shape.res_eval (D : Shape V) (v : Pull.V V) (i : Fin 3) :
    residue V ((D.U *ᵥ v) i)=
      (leading i 0 : ResidueField V)*residue V (v 0)+
      (leading i 1 : ResidueField V)*residue V (v 1)+
      (leading i 2 : ResidueField V)*residue V (v 2) := by
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_three,map_add,map_mul,D.res_U]

private theorem Shape.mat3 (D : Shape V) (i : Fin 3) (hi : i=0 ∨ i=1) :
    (3:V)∣D.U i 1 := by
  rcases hi with rfl|rfl
  · simpa [leading] using D.congr 0 1
  · simpa [leading] using D.congr 1 1

private theorem Shape.rowC (D : Shape V) :
    ∃ e : V, D.U 1 0+D.U 1 1+D.U 1 2=3*e := by
  obtain ⟨a,ha⟩ := D.congr 1 0
  obtain ⟨b,hb⟩ := D.congr 1 1
  obtain ⟨c,hc⟩ := D.congr 1 2
  refine ⟨1+a+b+c,?_⟩
  norm_num [leading] at ha hb hc
  linear_combination ha+hb+hc

private theorem scaled_from_axis (M : Pull.M k) (q : V0) (s : k)
    (hs : s≠0) (v : Pull.V V) (hm : ∀ j, V.subtype (v j)=s*((M *ᵥ Pull.incl q) j))
    (i : Fin 3) (hi : residue V (v i)≠0)
    (hz : ∀ j, j≠i → residue V (v j)=0) :
    ∃ a : k, a≠0 ∧ Good.Near (residue V) (a • (M *ᵥ Pull.incl q)) (basis i) := by
  have hv := isUnit_of_map_unit (residue V) (v i) (isUnit_iff_ne_zero.mpr hi)
  obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mp hv
  have hu₀ : u≠0 := fun h => zero_ne_one (by simpa only [h,mul_zero] using hu)
  refine ⟨V.subtype u*s,mul_ne_zero ((map_ne_zero_iff _ V.subtype_injective).mpr hu₀) hs,
    fun j => ⟨u*v j,?_,?_⟩⟩
  · rw [map_mul,hm j,Pi.smul_apply,smul_eq_mul,mul_assoc]
  · rw [map_mul]
    by_cases hej : j=i
    · subst j
      rw [basis,ite_eq_left (rfl : i=i),←map_mul,mul_comm u,hu,map_one]
    · rw [basis,ite_eq_right hej,hz _ hej,mul_zero]

private theorem Shape.axis (D : Shape V) (M : Pull.M k) (s : k)
    (hM : M=s • D.matrix.map V.subtype) (hs : s≠0)
    (q : V0) (u v : Pull.V V) (hq : ∀ i, V.subtype (u i)=Pull.incl q i)
    (d : V) (hd : d≠0) (hvec : D.matrix *ᵥ u=d • v)
    (i : Fin 3) (hi : residue V (v i)≠0) (hz : ∀ j, j≠i → residue V (v j)=0) :
    ∃ a : k, a≠0 ∧ Good.Near (residue V) (a • (M *ᵥ Pull.incl q)) (basis i) := by
  let e : k := s*V.subtype d
  have he : e≠0 := mul_ne_zero hs ((map_ne_zero_iff _ V.subtype_injective).mpr hd)
  apply scaled_from_axis M q e⁻¹ (inv_ne_zero he) v _ i hi hz
  intro j
  have hh := congrArg (fun f : Pull.V V => V.subtype (f j)) hvec
  simp only [Matrix.mulVec,dotProduct,map_sum,map_mul,Pi.smul_apply,smul_eq_mul,hq] at hh
  rw [hM,smul_mulVec,Pi.smul_apply,smul_eq_mul]
  simp only [Matrix.mulVec,dotProduct,map_apply]
  rw [hh,←mul_assoc s,←show e=s*V.subtype d from rfl,←mul_assoc,inv_mul_cancel₀ he,one_mul]

private theorem Shape.special (D : Shape V) (M : Pull.M k) (s : k)
    (hM : M=s • D.matrix.map V.subtype) (hs : s≠0)
    (q : V0) (u : Pull.V V) (hq : ∀ j, V.subtype (u j)=Pull.incl q j)
    (hx : (3:V)∣u 0) (hy : residue V (u 1)≠0) (hz : (3:V)∣u 2) :
    ∃ a : k, a≠0 ∧ Good.Near (residue V) (a • (M *ᵥ Pull.incl q)) (basis 2) := by
  obtain ⟨x,hx⟩ := hx
  obtain ⟨z,hz⟩ := hz
  obtain ⟨a,ha⟩ := D.mat3 0 (Or.inl rfl)
  obtain ⟨b,hb⟩ := D.mat3 1 (Or.inr rfl)
  let v0 := D.U 0 0*x+a*u 1+D.U 0 2*z
  let v1 := D.U 1 0*x+b*u 1+D.U 1 2*z
  have h0 : (D.U *ᵥ u) 0=3*v0 := by
    simp only [v0,Matrix.mulVec,dotProduct,Fin.sum_univ_three,hx,hz,ha]
    ring
  have h1 : (D.U *ᵥ u) 1=3*v1 := by
    simp only [v1,Matrix.mulVec,dotProduct,Fin.sum_univ_three,hx,hz,hb]
    ring
  let v : Pull.V V := ![D.π^5*v0,D.π^4*(D.l:V)*v1,(D.b:V)*(D.U *ᵥ u) 2]
  refine D.axis M s hM hs q u v hq (D.π^3) (pow_ne_zero _ D.pi_ne) ?_ 2 ?_ ?_
  · rw [D.mulVec,h0,h1,←D.powπ]
    funext j
    fin_cases j <;> simp [v,Pi.smul_apply,smul_eq_mul] <;> ring
  · have hxu : residue V (u 0)=0 := by rw [hx,map_mul,res3,zero_mul]
    have hzu : residue V (u 2)=0 := by rw [hz,map_mul,res3,zero_mul]
    have he := D.res_eval u 2
    rw [hxu,hzu] at he
    have he' : residue V ((D.U *ᵥ u) 2)=residue V (u 1) := by
      simpa [leading] using he
    have hu : residue V (D.b:V)≠0 := (D.b.map (residue V).toMonoidHom).ne_zero
    change residue V ((D.b:V)*(D.U *ᵥ u) 2)≠0
    rw [map_mul,he']
    exact mul_ne_zero hu hy
  · intro j hj
    fin_cases j
    · simp [v,D.res_pi]
    · simp [v,D.res_pi]
    · exact (hj rfl).elim

private theorem Shape.nearC (D : Shape V) (M : Pull.M k) (s : k)
    (hM : M=s • D.matrix.map V.subtype) (hs : s≠0) :
    ∃ a : k, a≠0 ∧ Good.Near (residue V) (a • (M *ᵥ Pull.incl markerC)) (basis 0) := by
  let u : Pull.V V := ![1,1,1]
  obtain ⟨b,hb⟩ := D.rowC
  have he : (D.U *ᵥ u) 1=3*b := by simpa [u,Matrix.mulVec,dotProduct,Fin.sum_univ_three] using hb
  let v : Pull.V V := ![(D.U *ᵥ u) 0,D.π^6*(D.l:V)*b,D.π^2*(D.b:V)*(D.U *ᵥ u) 2]
  refine D.axis M s hM hs markerC u v ?_ D.π D.pi_ne ?_ 0 ?_ ?_
  · intro j
    fin_cases j <;> simp [u,markerC,Pull.incl]
  · rw [D.mulVec,he,←D.powπ]
    funext j
    fin_cases j <;> simp [v,Pi.smul_apply,smul_eq_mul] <;> ring
  · have hr : residue V ((D.U *ᵥ u) 0)=2+0+2 := by
      simpa [u,leading] using D.res_eval u 0
    have h₃ : (3:ResidueField V)=0 := by exact_mod_cast CharP.cast_eq_zero (ResidueField V) 3
    have hres : residue V ((D.U *ᵥ u) 0)=1 := by linear_combination hr+h₃
    simpa only [v,Matrix.cons_val_zero,hres] using (one_ne_zero : (1:ResidueField V)≠0)
  · intro j hj
    fin_cases j
    · exact (hj rfl).elim
    · simp [v,D.res_pi]
    · simp [v,D.res_pi]

private theorem Shape.axis_column (D : Shape V) (M : Pull.M k) (s : k)
    (hM : M=s • D.matrix.map V.subtype) (hs : s≠0)
    (j : Fin 3) (hj : j=0 ∨ j=2) (q : V0) (hq : q=basis j) :
    ∃ a : k, a≠0 ∧ Good.Near (residue V) (a • (M *ᵥ Pull.incl q)) (basis 1) := by
  subst q
  let u : Pull.V V := Pi.single j (1:V)
  let v : Pull.V V := D.matrix *ᵥ u
  have hU (i : Fin 3) : (D.U *ᵥ u) i=D.U i j := by
    change (D.U *ᵥ Pi.single j (1:V)) i=D.U i j
    rw [Matrix.mulVec_single_one] <;> rfl
  refine D.axis M s hM hs (basis j) u v ?_ 1 (by simp) (by simp [v]) 1 ?_ ?_
  · intro i
    by_cases hi : i=j
    · subst i
      simp [u,Pull.incl,basis]
    · simp [u,Pull.incl,basis,Pi.single_apply,hi,Ne.symm hi]
  · rw [show v=D.matrix *ᵥ u from rfl,D.mulVec]
    change residue V ((D.l:V)*(D.U *ᵥ u) 1)≠0
    rw [hU,map_mul,D.res_U]
    have hu : residue V (D.l:V)≠0 := (D.l.map (residue V).toMonoidHom).ne_zero
    apply mul_ne_zero hu
    rcases hj with rfl|rfl
    · simpa [leading] using (one_ne_zero : (1:ResidueField V)≠0)
    · have h' : (2:ResidueField V)≠0 := by
        simpa using mt (CharP.cast_eq_zero_iff (ResidueField V) 3 2).mp (by decide : ¬ 3 ∣ (2:ℕ))
      simpa [leading] using h'
  · intro i hi
    rw [show v=D.matrix *ᵥ u from rfl,D.mulVec]
    fin_cases i
    · simp [D.res_pi]
    · exact (hi rfl).elim
    · simp [D.res_pi]

variable [IsAlgClosed k]

theorem chart_of_shape (D : Shape V) (M : Pull.M k) (s t : k) (hs : s≠0)
    (hM : M=s • D.matrix.map V.subtype) (hrep : record5.Represents t M)
    (x y z : ℤ) (hx : (3:ℤ)∣x) (hy : ¬ (3:ℤ)∣y) (hz : (3:ℤ)∣z) :
    Chart V ![(x:ℚ),y,z] := by
  have hbase : Above (M *ᵥ Pull.incl record5.anchor) (97336/81:k) := by
    rw [anchor_eq]
    exact above hrep
  refine ⟨M,hrep.compatible record5_base.1,hrep.unit,hbase,?_⟩
  intro i
  fin_cases i
  · change ∃ a : k, a≠0 ∧ Good.Near (residue V) (a • (M *ᵥ Pull.incl origin)) (basis 1)
    exact D.axis_column M s hM hs 0 (Or.inl rfl) origin (by
      ext j; fin_cases j <;> simp [origin,basis])
  · change ∃ a : k, a≠0 ∧ Good.Near (residue V)
        (a • (M *ᵥ Pull.incl ![(x:ℚ),y,z])) (basis 2)
    apply D.special M s hM hs _ ![(x:V),y,z]
    · intro j
      fin_cases j <;> simp [Pull.incl]
    · obtain ⟨b,hb⟩ := hx
      refine ⟨(b:V),?_⟩
      change (x:V)=3*b
      exact_mod_cast hb
    · change residue V (y:V)≠0
      rw [map_intCast]
      exact mt (CharP.intCast_eq_zero_iff (ResidueField V) 3 y).mp hy
    · obtain ⟨b,hb⟩ := hz
      refine ⟨(b:V),?_⟩
      change (z:V)=3*b
      exact_mod_cast hb
  · change ∃ a : k, a≠0 ∧ Good.Near (residue V) (a • (M *ᵥ Pull.incl markerA)) (basis 2)
    apply D.special M s hM hs _ ![(0:V),1,0]
    · intro j
      fin_cases j <;> simp [markerA,Pull.incl]
    · simp
    · simp
    · simp
  · change ∃ a : k, a≠0 ∧ Good.Near (residue V) (a • (M *ᵥ Pull.incl markerB)) (basis 1)
    exact D.axis_column M s hM hs 2 (Or.inr rfl) markerB (by
      ext j; fin_cases j <;> simp [markerB,basis])
  · exact D.nearC M s hM hs

end
end FctCubeSeven.C5.Third


end JoinFiveThreeChart

section JoinFiveThreeClosed

/-!
Realize the mod-seven C5 character at the prime three by a reduction of
an actual elliptic quotient.  The root and matrix data are used in
characteristic zero before reduction.  No Néron component table,
principal-divisor reciprocity assertion, or group-counting oracle is
needed for this one character.
-/
namespace FctCubeSeven.C5.Third
open IsLocalRing Matrix Polynomial FctCubeSeven.Octic FctCubeSeven.Octic.Flex FctCubeSeven.C5.Octic KleinTensor
open Good.Seeds Cyclic.Special C5.Realization
open scoped Classical
noncomputable section

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
variable {V : ValuationSubring k} [CharP (ResidueField V) 3]

private theorem prime_three_root :
    ∃ π : V, π^7=3 := by
  let f : V[X] := X^7-Polynomial.C (3:V)
  have hm : f.Monic := by unfold f; monicity!
  have hρ : residue V (3:V)=0 := by
    rw [map_ofNat]
    exact_mod_cast CharP.cast_eq_zero (ResidueField V) 3
  obtain ⟨π,hπ,_⟩ := lift_any (ρ:=residue V) f hm 0 (by
    simp [f,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,hρ])
  exact ⟨π,by simpa [f,sub_eq_zero] using hπ⟩

private theorem coeff_unit (x : V) (n : ℤ) (hx : (3:V)∣x-(n:V)) (hn : ¬ (3:ℤ)∣n) :
    IsUnit x := by
  obtain ⟨b,hb⟩ := hx
  have hρ : residue V (3:V)=0 := by
    rw [map_ofNat]
    exact_mod_cast CharP.cast_eq_zero (ResidueField V) 3
  have h := congrArg (residue V) hb
  rw [map_sub,map_intCast,map_mul,hρ,zero_mul] at h
  apply isUnit_of_map_unit (residue V) x
  rw [sub_eq_zero.mp h,isUnit_iff_ne_zero,Ne,CharP.intCast_eq_zero_iff (ResidueField V) 3]
  exact hn

private theorem unit_root (a : Vˣ) :
    ∃ L : Vˣ, L^7=a := by
  letI : IsAlgClosed (ResidueField V) := Good.closed (ρ:=residue V) residue_surjective
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (residue V (a:V)) (by decide : 0<(7:ℕ))
  have ha : residue V (a:V)≠0 := (a.map (residue V).toMonoidHom).ne_zero
  have hu₀ : u≠0 := by
    intro he
    rw [he,zero_pow (by decide : (7:ℕ)≠0)] at hu
    exact ha hu.symm
  let f : V[X] := X^7-Polynomial.C (a:V)
  have hm : f.Monic := by unfold f; monicity!
  obtain ⟨l,hl,hlr⟩ := lift_any (ρ:=residue V) f hm u (by simp [f,hu])
  obtain ⟨L,rfl⟩ := isUnit_of_map_unit (residue V) l (by rw [hlr]; exact isUnit_iff_ne_zero.mpr hu₀)
  refine ⟨L,Units.ext ?_⟩
  simpa [f,sub_eq_zero] using hl

private theorem divide_ratio {p a b c L B : k}
    (hp : p≠0) (ha : a≠0) (hc : c≠0) (hL : L≠0)
    (h : L^7*(a^2*c)=b^3) (h' : B*(a*L^2)=b) :
    (L/p^8)^7=(p^63*b)^3/((p^91*a)^2*(p^63*c)) ∧
      B/p^12=(p^63*b)/((p^91*a)*(L/p^8)^2) := by
  constructor
  · apply (eq_div_iff (mul_ne_zero (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ hp) ha))
      (mul_ne_zero (pow_ne_zero _ hp) hc))).mpr
    calc
      (L/p^8)^7*((p^91*a)^2*(p^63*c)) = (L^7*(a^2*c))*p^189 := by
        rw [div_pow,←pow_mul]
        field_simp [hp] <;> ring
      _ = (p^63*b)^3 := by rw [h]; ring
  · apply (eq_div_iff (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hp) ha)
      (pow_ne_zero _ (div_ne_zero hL (pow_ne_zero _ hp))))).mpr
    calc
      (B/p^12)*((p^91*a)*(L/p^8)^2)=(B*(a*L^2))*p^63 := by
        rw [div_pow,←pow_mul]
        field_simp [hp] <;> ring
      _ = p^63*b := by rw [h']; ring

set_option maxHeartbeats 12000000 in
theorem actual_chart (x y z : ℤ) (hx : (3:ℤ)∣x) (hy : ¬ (3:ℤ)∣y) (hz : (3:ℤ)∣z) :
    Chart V ![(x:ℚ),y,z] := by
  obtain ⟨π,hπ⟩ := prime_three_root (V:=V)
  have π₀ : π≠0 := by
    intro hh
    rw [hh,zero_pow (by decide : (7:ℕ)≠0)] at hπ
    exact (by norm_num : (0:V)≠3) hπ
  obtain ⟨t,r,ht,hr,U,B,hU,hB⟩ := normalized_entry (V:=V)
  have h0 : (3:V)∣U 0-((2:ℤ):V) := by with_unfolding_all exact (hU 0).2
  have h1 : (3:V)∣U 1-((1:ℤ):V) := by with_unfolding_all exact (hU 1).2
  have h2 : (3:V)∣U 2-((2:ℤ):V) := by with_unfolding_all exact (hU 2).2
  have ua := coeff_unit (U 0) 2 h0 (by decide)
  have ub := coeff_unit (U 1) 1 h1 (by decide)
  have uc := coeff_unit (U 2) 2 h2 (by decide)
  let A : Vˣ := ua.unit
  let B₁ : Vˣ := ub.unit
  let C : Vˣ := uc.unit
  obtain ⟨L,hL⟩ := unit_root (B₁^3/(A^2*C))
  let W : Vˣ := B₁/(A*L^2)
  let D : Shape V := ⟨π,L,W,B,hπ,fun i j => (hB i j).2⟩
  let p : k := V.subtype π
  let l : k := (V.subtype (L:V))/p^8
  let b : k := (V.subtype (W:V))/p^12
  have hp : p≠0 := (map_ne_zero_iff _ V.subtype_injective).mpr π₀
  have hA : (A:V)=U 0 := IsUnit.unit_spec ua
  have hB₁ : (B₁:V)=U 1 := IsUnit.unit_spec ub
  have hC : (C:V)=U 2 := IsUnit.unit_spec uc
  have hπK : p^7=(3:k) := by
    change (V.subtype π)^7=(3:k)
    simpa only [map_pow,map_ofNat] using congrArg V.subtype hπ
  have hpows (n : ℕ) : (3:k)^n=p^(7*n) := by rw [pow_mul p 7 n,hπK]
  have ca : Tri.value (V.subtype t) (V.subtype r) record5.a=p^91*(V.subtype (A:V)) := by
    have h := congrArg V.subtype
      (show Tri.value t r record5.a=(3:V)^13*U 0 from (hU 0).1)
    rw [←hA] at h
    simpa only [tri_map,map_mul,map_pow,map_ofNat,hpows 13] using h
  have cb : Tri.value (V.subtype t) (V.subtype r) record5.b=p^63*(V.subtype (B₁:V)) := by
    have h := congrArg V.subtype
      (show Tri.value t r record5.b=(3:V)^9*U 1 from (hU 1).1)
    rw [←hB₁] at h
    simpa only [tri_map,map_mul,map_pow,map_ofNat,hpows 9] using h
  have cc : Tri.value (V.subtype t) (V.subtype r) record5.c=p^63*(V.subtype (C:V)) := by
    have h := congrArg V.subtype
      (show Tri.value t r record5.c=(3:V)^9*U 2 from (hU 2).1)
    rw [←hC] at h
    simpa only [tri_map,map_mul,map_pow,map_ofNat,hpows 9] using h
  let f : Vˣ →* k := V.subtype.toMonoidHom.comp (Units.coeHom V)
  have f_apply (u : Vˣ) : f u=V.subtype (u:V) := rfl
  have neU (u : Vˣ) : V.subtype (u:V)≠0 := (u.map V.subtype.toMonoidHom).ne_zero
  have hL' : (V.subtype (L:V))^7*((V.subtype (A:V))^2*(V.subtype (C:V)))=(V.subtype (B₁:V))^3 := by
    have h := congrArg f (show L^7*(A^2*C)=B₁^3 by rw [hL,div_mul_cancel])
    simp only [map_mul,map_pow] at h
    simpa only [f_apply] using h
  have hW' : (V.subtype (W:V))*((V.subtype (A:V))*(V.subtype (L:V))^2)=(V.subtype (B₁:V)) := by
    have h := congrArg f (show W*(A*L^2)=B₁ by exact div_mul_cancel _ _)
    simp only [map_mul,map_pow] at h
    simpa only [f_apply] using h
  have hlb := divide_ratio hp (neU A) (neU C) (neU L) hL' hW'
  have hl : l^7=(Tri.value (V.subtype t) (V.subtype r) record5.b)^3/
      ((Tri.value (V.subtype t) (V.subtype r) record5.a)^2*Tri.value (V.subtype t) (V.subtype r) record5.c) := by
    rw [ca,cb,cc]
    exact hlb.1
  have hb : b=Tri.value (V.subtype t) (V.subtype r) record5.b/(Tri.value (V.subtype t) (V.subtype r) record5.a*l^2) := by
    rw [ca,cb]
    exact hlb.2
  have htK : (V.subtype t)^8=Row.value (V.subtype t) record5.T := by
    simpa only [map_pow,Row.value_map] using congrArg V.subtype ht
  have hrK : (V.subtype r)^3=Tri.value (V.subtype t) (V.subtype r) record5.A := by
    simpa only [map_pow,tri_map] using congrArg V.subtype hr
  obtain ⟨d,hd,hrep⟩ := record5_ok.rep_scaled htK hrK hl hb
  let G : Pull.M k := Matrix.diagonal ![(1:k),l,b]*record5.model (V.subtype t) (V.subtype r)
  have hG : G=p^27 • D.matrix.map V.subtype := by
    ext i j
    simp only [G,Shape.matrix,diagonal_mul,Matrix.smul_apply,smul_eq_mul,Matrix.map_apply,
      map_mul]
    have hh := congrArg V.subtype (hB i j).1
    simp only [model_map,map_mul,map_pow,map_ofNat] at hh
    fin_cases i
    · with_unfolding_all change (1:k)*record5.model (V.subtype t) (V.subtype r) 0 j=
        p^27*(p*V.subtype (B 0 j))
      with_unfolding_all change record5.model (V.subtype t) (V.subtype r) 0 j=
        (3:k)^4*V.subtype (B 0 j) at hh
      rw [one_mul,hh,hpows 4]
      ring
    · with_unfolding_all change l*record5.model (V.subtype t) (V.subtype r) 1 j=
        p^27*(V.subtype (L:V)*V.subtype (B 1 j))
      with_unfolding_all change record5.model (V.subtype t) (V.subtype r) 1 j=
        (3:k)^5*V.subtype (B 1 j) at hh
      rw [hh,hpows 5]
      unfold l
      field_simp [hp] <;> ring
    · with_unfolding_all change b*record5.model (V.subtype t) (V.subtype r) 2 j=
        p^27*(V.subtype (π^3*(W:V))*V.subtype (B 2 j))
      with_unfolding_all change record5.model (V.subtype t) (V.subtype r) 2 j=
        (3:k)^6*V.subtype (B 2 j) at hh
      rw [hh,hpows 6,map_mul,map_pow,show V.subtype π=p from rfl]
      unfold b
      field_simp [hp] <;> ring
  have hs : d*p^27≠0 := mul_ne_zero hd (pow_ne_zero _ hp)
  exact chart_of_shape D (d • G) (d*p^27) t hs
    (by rw [hG,smul_smul]) hrep x y z hx hy hz

theorem vanishes_at_three {ζ : k} {N : Pull.M k}
    (hζ : IsPrimitiveRoot ζ 7) (hN : Pull.Compatible 4 N 1)
    (hbase : Above (N *ᵥ Pull.incl record5.anchor) (97336/81:k))
    (X Y Z : ℤ) (hx : (3:ℤ)∣X) (hy : ¬ (3:ℤ)∣Y) (hz : (3:ℤ)∣Z)
    (hP : Quartic 4 X Y Z=0) {m x y z : ℤ}
    (hrel : periods ζ (push (fun q => N *ᵥ Pull.incl q)
       (marks origin ![(X:ℚ),Y,Z] markerA markerB markerC m x y z))=0) :
    (⟨m,x,y,z⟩ : C5.RelationCoeffs 7).vanishes 1 1 0 3 := by
  obtain ⟨V,hV⟩ := Good.over_prime k 3 (by decide)
  letI := hV
  exact vanishes_of_chart V (actual_chart (V:=V) X Y Z hx hy hz) hζ hN hbase
    (by simpa [Pull.fi] using hP) hrel

end
end FctCubeSeven.C5.Third


end JoinFiveThreeClosed

section JoinC5ExcludeCore

/-!
The literal expansion of the recovered HK.ExcludeFive interface, kept
separate so that unrelated global reductions are not verification dependencies.
Every local relation is evaluated on the same global signed-divisor tuple.
-/
namespace FctCubeSeven.C5.Realization

open Matrix FctCubeSeven.Octic FctCubeSeven.Octic.Flex KleinTensor Cyclic Cyclic.Special
open scoped Classical
noncomputable section

theorem excludeCore : ∀ x y z : ℤ, PrimitiveRep x y z →
    Quartic 4 x y z = 0 → (x : ZMod 2) = 1 → (y : ZMod 2) = (z : ZMod 2) →
    (x : ZMod 3) = 0 → (y : ZMod 3) ≠ 0 → (z : ZMod 3) = 0 → False := by
  intro X Y Z hprim hP hX hYZ hX3 hY3 hZ3
  have hKnown (q : V0) (h : q = regularOrigin ∨ q = regularA ∨ q = regularB ∨ q = regularC) :
      Two.F (q 0) (q 1) (q 2) = 0 ∧ q ≠ 0 := by
    exact C5.five_mark q h
  have hP₀ : regularP X Y Z ≠ 0 := by
    intro he
    have hx : (X:ℚ) = 0 := congrFun he 0
    have hx' : X = 0 := by exact_mod_cast hx
    rw [hx',Int.cast_zero] at hX
    exact zero_ne_one hX
  have hP' : Two.F ((regularP X Y Z) 0) ((regularP X Y Z) 1) ((regularP X Y Z) 2)=0 := by
    simpa [regularP,Two.original] using hP
  apply primitive_relation regularOrigin (regularP X Y Z) regularA regularB regularC
  · intro q hq
    rcases hq with ho | hp | ha | hb | hc
    · exact hKnown q (.inl ho)
    · rw [hp]; exact ⟨hP',hP₀⟩
    · exact hKnown q (.inr (.inl ha))
    · exact hKnown q (.inr (.inr (.inl hb)))
    · exact hKnown q (.inr (.inr (.inr hc)))
  · intro k _ _ _ ζ N hz hN _ hbase m x y z hn₂ hn₇ hrel
    letI : IsAlgClosed k := IsAlgClosure.isAlgClosed ℚ
    obtain ⟨a₂,b,b₂⟩ := C5.five_dyadic_characters hz hN hbase hP hX hYZ hrel
    have d₇ : (coeff 7 m x y z).vanishes 1 1 0 3 :=
      Third.vanishes_at_three hz hN hbase X Y Z
        ((ZMod.intCast_zmod_eq_zero_iff_dvd X 3).mp hX3)
        (mt (ZMod.intCast_zmod_eq_zero_iff_dvd Y 3).mpr hY3)
        ((ZMod.intCast_zmod_eq_zero_iff_dvd Z 3).mp hZ3) hP hrel
    obtain ⟨i13,h13⟩ := actual_relation13 hz hN hbase hprim hP hrel
    obtain ⟨i97,h97⟩ := actual_relation97 hz hN hbase hprim hP hrel
    exact finite_finish hn₂ hn₇ a₂ b b₂ d₇ i13 h13 i97 h97

end
end FctCubeSeven.C5.Realization

end JoinC5ExcludeCore
