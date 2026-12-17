import Laughlin.CutPauli

/-! # Two coherent slots restricted to any initial family of a unitary basis -/
noncomputable section
namespace Laughlin.Occupied.Cut
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
open Transport.Orbital Sphere MeasureTheory
variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} {d : X → X → ℝ} {R : Angle ν} {B : Axes μ d R}
  {o x y : X}
variable (B : Axes μ d R) (o : X)
variable (h : n ≤ q+1) (P : Columns (q+1)) (a : Rows q n)

def slot (t : Fin n → ℝ) (r : Bool) (x : X) (i : Fin n) :=
  (t i:ℂ) * Occupied.dot (P.U (Fin.castLE h i)) (spin B o q r x)

def c (t : Fin n → ℝ) (r : Bool) (x : X) : Space n →ₗ[ℝ] Space n :=
  ((lower (slot B o h P t r x)).restrictScalars ℝ).toLinearMap

def weight (r : Bool) (x : X) (i : Fin n) := test B o r (P.U (Fin.castLE h i)) x

theorem empty (r : Bool) (x : X) (w : Space n) : c B o h P 0 r x w = 0 := by
  change lower _ w = _
  simp [lower_apply,slot]

theorem bessel (hq : 2 ≤ q) (r : Bool) (x : X) : ∑ i, weight B o h P r x i ≤ 1 := by
  let v := spin B o q r x
  let f (i) := ‖Occupied.dot (P.U i) v‖^2
  have ht : ∑ i ∈ univ.map (Fin.castLEEmb h), f i ≤ ∑ i, f i :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ ↦ sq_nonneg _)
  rw [sum_map] at ht
  refine ht.trans_eq ((mass_row P v).trans ?_)
  apply Complex.ofReal_injective
  rw [← dot_square,spin_norm B o hq,Complex.ofReal_one]

theorem lip (s t : Fin n → ℝ) (r : Bool) (x : X) (w : Space n) :
    ‖c B o h P s r x w - c B o h P t r x w‖^2 ≤
      (∑ i, (s i - t i)^2 * weight B o h P r x i) * ‖w‖^2 := by
  change ‖lower (slot B o h P s r x) w - lower (slot B o h P t r x) w‖^2 ≤ _
  rw [← line]
  apply (contraction ..).trans_eq
  congr 1
  apply sum_congr rfl
  intro i _
  rw [Pi.sub_apply,slot,slot,← sub_mul,← Complex.ofReal_sub,norm_mul,mul_pow,
    Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rfl

end Laughlin.Occupied.Cut
