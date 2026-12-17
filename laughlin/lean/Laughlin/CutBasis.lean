import Laughlin.CutAllowed

/-! # Existence of an adapted family even at a multiple point -/
noncomputable section
namespace Laughlin.Occupied.Cut
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
open Transport.Orbital Sphere MeasureTheory
variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} {d : X → X → ℝ} {R : Angle ν}
  {x y : X}
variable (B : Axes μ d R) (o : X)
open Polynomial Axis
variable {S : ℝ} {p : ℂ[X]} {r : Pair} {A : Fin m → X}
open Module

theorem normalized (hm : m ≤ q) (hs : 0 < S) (A : Fin m → X) :
    ∃ p : Fin (q-m+1) → ℂ[X], (∀ i, B.Fits q S o A (p i)) ∧ Axis.Ortho q S p := by
  let P := B.divisor S o A
  let L := Axis.residual P (q-m)
  let G := (encode q S).comp L
  have he (v) : B.Fits q S o A (L v) := ⟨small _ v,small_degree v,rfl⟩
  have hi : Function.Injective G := by
    intro v w h
    have hz := encode_unique hs (fits_degree hm (he v)) (fits_degree hm (he w)) h
    exact small_injective _ (mul_left_cancel₀ (nonzero B o S A) hz)
  obtain ⟨u,_,_,_,hu,_⟩ := Jets.normalize hi hi
    (show finrank ℂ (Fin (q-m+1) → ℂ) = q-m+1 by simp)
  refine ⟨fun i ↦ L (u i),fun i ↦ he _,fun v ↦ ?_⟩
  have hf := diagonal_norm (w := fun i ↦ G (u i)) (a := fun _ ↦ 1)
    (by simpa only [Complex.ofReal_one]) id Function.injective_id v
  rw [← encode_norm _ hs.le]
  simp only [mix,LinearMap.coe_mk,AddHom.coe_mk,id_eq,map_sum,← Polynomial.smul_eq_C_mul,
    map_smul]
  simpa only [one_mul,id_eq] using hf

def kept (q m : ℕ) : q-m+1 ≤ q+1 := by omega

def Adapted (A : Fin m → Pair) (P : Columns (q+1)) :=
  ∀ i, Allowed A (P.U (Fin.castLE (kept q m) i))

theorem provision (hm : m ≤ q) (A : Fin m → X) :
    ∃ P : Columns (q+1), Adapted (rays B o A) P := by
  obtain ⟨p,hp,ho⟩ := normalized B o hm one_pos A
  obtain ⟨P,hP⟩ := adapted (kept q m) zero_le_one ho
  exact ⟨P,fun i ↦ by rw [hP]; exact satisfies hm (hp i)⟩

end Laughlin.Occupied.Cut
