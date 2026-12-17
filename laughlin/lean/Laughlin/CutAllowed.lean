import Laughlin.CutDivisor

/-! # Every fitted column obeys the intrinsic multiplicity condition -/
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
variable {B o}

theorem fits_degree (hm : m ≤ q) (hp : B.Fits q S o A p) : p.natDegree ≤ q := by
  obtain ⟨z,hz,rfl⟩ := hp
  exact natDegree_mul_le.trans ((add_le_add (degree B o S A) hz).trans_eq
    (Nat.add_sub_of_le hm))

theorem satisfies (hm : m ≤ q) (hp : B.Fits q S o A p) :
    Allowed (rays B o A) (vector q S p) := by
  have hd := fits_degree hm hp
  obtain ⟨c,hc⟩ := homogenize B o S A
  obtain ⟨z,hz,rfl⟩ := hp
  let w := conj c • vector (q-m) S z
  refine ⟨w,across (continuous_form _) ((continuous_factors _).mul (continuous_form _)) ?_⟩
  intro r hr
  rw [scaled hd S hr,eval_mul,scale_form,scaled hz S hr]
  conv_lhs => arg 1; rw [← Nat.add_sub_of_le hm,pow_add]
  linear_combination r false ^ (q-m) * z.eval (coord S r) * hc r hr

theorem nonzero (B : Axes μ d R) (o : X) (S : ℝ) (A : Fin m → X) :
    B.divisor S o A ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro l _
  unfold Axes.factor
  split
  · exact one_ne_zero
  exact X_sub_C_ne_zero _

end Laughlin.Occupied.Cut
