import Conjectures.Goldbach.FctCube7.C8DyadicLift
import Conjectures.Goldbach.FctCube7.Pack0026
import Conjectures.Goldbach.FctCube7.Pack0014
import Conjectures.Goldbach.FctCube7.KleinMore8

section

/-! The original C8 power basis maps into the explicit degree-eight
dyadic field. The induced comparison uses every global embedding. -/
namespace FctCubeSeven.C8.Dyadic

open Polynomial NumberField C5.Octic.Row
noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

variable {K : Type} [Field K] [NumberField K]

theorem global_minpoly (θ : 𝓞 K) (hθ : θ^8=value θ (Smooth.original 1))
    (P : PowerBasis ℚ K) (hp : P.gen=(θ:K)) :
    Smooth.form ℚ (Smooth.original 1)=minpoly ℚ P.gen := by
  apply minpoly.eq_of_irreducible_of_monic (Smooth.irreducible_form 1)
  · have h := congrArg (algebraMap (𝓞 K) K) hθ
    rw [map_pow,value_map] at h
    rw [Smooth.form_eval,hp,sub_eq_zero]
    exact h
  · exact Smooth.form_monic _ _

private theorem local_root (θ : 𝓞 K) (hθ : θ^8=value θ (Smooth.original 1))
    (P : PowerBasis ℚ K) (hp : P.gen=(θ:K)) :
    aeval originalRoot (minpoly ℚ P.gen)=0 := by
  rw [←global_minpoly θ hθ P hp,Smooth.form_eval,sub_eq_zero]
  exact original_eq

def globalEmbedding (θ : 𝓞 K) (hθ : θ^8=value θ (Smooth.original 1))
    (P : PowerBasis ℚ K) (hp : P.gen=(θ:K)) : K →ₐ[ℚ] LocalField :=
  P.lift originalRoot (local_root θ hθ P hp)

theorem globalEmbedding_gen (θ : 𝓞 K) (hθ : θ^8=value θ (Smooth.original 1))
    (P : PowerBasis ℚ K) (hp : P.gen=(θ:K)) :
    globalEmbedding θ hθ P hp (θ:K)=originalRoot := by
  show P.lift originalRoot _ (θ:K)=originalRoot
  rw [←hp,PowerBasis.lift_gen]

theorem all_labels (θ : 𝓞 K) (hθ : θ^8=value θ (Smooth.original 1))
    (P : PowerBasis ℚ K) (hp : P.gen=(θ:K)) (hd : P.dim=8)
    (L : Type) [Field L] [CharZero L] [Algebra ℚ_[2] L] [IsAlgClosure ℚ_[2] L] :
    Function.Bijective (fun σ : LocalField →ₐ[ℚ_[2]] L =>
      (σ.toRingHom.comp (globalEmbedding θ hθ P hp).toRingHom).toRatAlgHom) := by
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed ℚ_[2]
  classical
  let B := dyadicBasis
  let _ : Fintype (LocalField →ₐ[ℚ_[2]] L) := PowerBasis.AlgHom.fintype B
  let _ : Fintype (K →ₐ[ℚ] L) := PowerBasis.AlgHom.fintype P
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,?_⟩
  · intro σ τ h
    have he : σ (globalEmbedding θ hθ P hp (θ:K))=τ (globalEmbedding θ hθ P hp (θ:K)) :=
      DFunLike.congr_fun h (θ:K)
    rw [globalEmbedding_gen] at he
    apply dyadicBasis.algHom_ext
    rw [basis_gen]
    apply mul_left_cancel₀ (by norm_num : (24:L)≠0)
    have ha := congrArg σ inverse_eq
    have hb := congrArg τ inverse_eq
    rw [map_mul,map_ofNat] at ha hb
    change σ.toRingHom (value originalRoot invRoot)=_ at ha
    change τ.toRingHom (value originalRoot invRoot)=_ at hb
    rw [←ha,←hb,value_map,value_map]
    exact congrArg (fun x : L => value x invRoot) he
  · rw [Fintype.card_eq_nat_card,Fintype.card_eq_nat_card,
      AlgHom.natCard_of_powerBasis B (Algebra.IsSeparable.isSeparable _ _) (IsAlgClosed.splits _),
      AlgHom.natCard_of_powerBasis P (Algebra.IsSeparable.isSeparable _ _) (IsAlgClosed.splits _),
      hd,show B.dim=8 from basis_dim]

theorem label_transitive (θ : 𝓞 K) (hθ : θ^8=value θ (Smooth.original 1))
    (P : PowerBasis ℚ K) (hp : P.gen=(θ:K)) (hd : P.dim=8)
    (L : Type) [Field L] [CharZero L] [Algebra ℚ_[2] L] [IsAlgClosure ℚ_[2] L]
    (s t : K →ₐ[ℚ] L) :
    ∃ g : Gal(L/ℚ_[2]), (g.toRingHom.comp s.toRingHom).toRatAlgHom=t := by
  obtain ⟨σ,rfl⟩ := (all_labels θ hθ P hp hd L).2 s
  obtain ⟨τ,rfl⟩ := (all_labels θ hθ P hp hd L).2 t
  obtain ⟨g,rfl⟩ := C5.Octic.conjugate_emb σ τ
  exact ⟨g,rfl⟩

end
end FctCubeSeven.C8.Dyadic

end

section

/-! Exact, integer arithmetic with the original C8 polynomial,
registered contact cubics, and the inherited global marker data. -/
namespace FctCubeSeven.C8.Dyadic

open C5.Octic C5.Octic.Row KleinTensor

structure MarkerDatum where
  num : Row
  den : ℤ

/-- The four C8 marker numerators and denominators. Their identification
with the inherited global unit values is proved separately, after
the number-field unit module is available. -/
def markDatum (i : Fin 4) : MarkerDatum :=
  ![⟨⟨48,231,-646,517,-168,-1,-2,-3⟩,24⟩,
    ⟨⟨-39,-48,89,232,-235,-16,-11,-4⟩,72⟩,
    ⟨⟨-174,492,-505,253,-52,2,1,-1⟩,72⟩,
    ⟨⟨1917,5331,-12194,9024,-2545,13,-12,-46⟩,24⟩] i

def globalNum (i : Fin 4) : Row := scaled (markDatum i).num

def globalDen (i : Fin 4) : ℤ := (markDatum i).den*rootDen^7

def globalOdd (i : Fin 4) : ℤ := globalDen i/8

theorem globalDen_twos (i : Fin 4) : globalDen i=2^3*globalOdd i := by
  fin_cases i <;> decide +kernel

theorem globalOdd_unit (i : Fin 4) : ¬ (2:ℤ)∣globalOdd i := by
  fin_cases i <;> decide +kernel

def globalOrd (i : Fin 4) : ℕ := if i=0 then 1 else 0

def globalRow (i : Fin 4) : Row :=
  ![firstRow,globalTail 0,globalTail 1,globalTail 2] i

def globalRem (i : Fin 4) : ℕ := ![3,0,0,0] i
def globalK (i : Fin 4) : ℕ := ![1,0,0,0] i

theorem local_exponents_global (i : Fin 4) : globalOrd i+globalRem i=4*globalK i := by
  fin_cases i <;> decide

theorem global_rows (i : Fin 4) :
    rem (Smooth.product octic (globalNum i) (rowPower parameterRow (globalRem i)))
      (2^(3+globalK i+2)) =
    rem (scaleRow (globalDen i*2^globalK i)
      (Smooth.product octic (rowPower etaRow (globalK i)) (globalRow i))) (2^(3+globalK i+2)) := by
  apply matched
  fin_cases i <;> decide +kernel

def contactRow (e : Form3 Row) (x y z : ℤ) : Row :=
  ⟨e.val (fun r => r.a) x y z,e.val (fun r => r.b) x y z,e.val (fun r => r.c) x y z,
    e.val (fun r => r.d) x y z,e.val (fun r => r.e) x y z,e.val (fun r => r.f) x y z,
    e.val (fun r => r.g) x y z,e.val (fun r => r.h) x y z⟩

theorem value_contactRow {A : Type} [CommRing A] (t : A) (e : Form3 Row) (x y z : ℤ) :
    value t (contactRow e x y z)=e.val (value t) (x:A) (y:A) (z:A) := by
  simp only [contactRow,value,Form3.val,Int.cast_add,Int.cast_mul,Int.cast_pow]
  ring

def liftedCubic : Form3 Row := Form3.map scaled record8.N
def baseNum : Row := contactRow liftedCubic 2 (-1) 0

def testNum (i : Fin 3) : Row :=
  Smooth.product octic (contactRow liftedCubic (chartX i) (chartY i) (seed i)) baseNum

def testOrd (i : Fin 3) : ℕ := ![127,120,121] i
def testRem (i : Fin 3) : ℕ := ![1,0,3] i
def testK (i : Fin 3) : ℕ := ![32,30,31] i

theorem local_exponents_test (i : Fin 3) : testOrd i+testRem i=4*testK i := by
  fin_cases i <;> decide

theorem test_rows (i : Fin 3) :
    rem (Smooth.product octic (testNum i) (rowPower parameterRow (testRem i))) (2^(testK i+2)) =
    rem (scaleRow (2^testK i)
      (Smooth.product octic (rowPower etaRow (testK i)) (testRows i))) (2^(testK i+2)) := by
  apply matched
  fin_cases i <;> decide +kernel

end FctCubeSeven.C8.Dyadic

end
