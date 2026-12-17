import Laughlin.PolynomialSection

/-! # Recovering the standard Hilbert norms in both realizations -/
noncomputable section
namespace Laughlin.Coordinates
open Rim Chart Finset MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate
variable {n q m k : ℕ}
open Real
variable {w : ℕ → ℝ}
open Split
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {c : ℝ}
  {F : Index n → (Fin n → X) → ℂ}

def sumOf (F : Index n → (Fin n → X) → ℂ) (w : ℕ → ℝ) (v : Space n q)
    (x : Fin n → X) := ∑ e, decode w v e * F (order e) x

theorem norm_sum (P : Parseval μ q c w F) (h : allowed q w) (v : Space n q) :
    (∫ x, ‖sumOf F w v x‖^2 ∂Tracer.configMeasure μ n) = c * ‖v‖^2 := by
  refine (P.sum (s := univ) (fun i _ ↦ cap i) (inj n q).injOn (decode w v)).trans ?_
  rw [EuclideanSpace.norm_sq_eq,mul_sum]
  apply sum_congr rfl
  intro i _
  have hp := dim_pos h i
  rw [decode,norm_div,diag,Complex.norm_of_nonneg (sqrt_nonneg _),div_pow,sq_sqrt hp.le]
  field_simp

theorem allowed_flat (q) : allowed q flat := fun _ _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
theorem allowed_spin (q) : allowed q (sphere q) :=
  fun _ hi ↦ inv_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos hi))

def bargmann (n m) : FlatNorm (sectionOf n m (allowed_flat _)) where
  c := 1
  pos := one_pos
  norm v := by
    rw [one_mul]
    exact ((norm_sum (plane_rule _ _) (allowed_flat _) v.val).trans (one_mul _)).symm

open Sphere
variable {Θ : Type} [MeasurableSpace Θ] {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {C : Affine μ d} {a : X}

theorem specialize (O : AtPole B C a) (v : Space n q) (z) :
    sumOf (basis B a q) w v (C.point ∘ z) =
      expand (decode w v) z * gauge d a q (C.point ∘ z) := by
  rw [sumOf,expand,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [O.tensor z (cap i),mul_assoc]

theorem density (O : AtPole B C a) (v : Space n q) (z) :
    ‖sumOf (basis B a q) w v (C.point ∘ z)‖^2 =
      Complex.normSq (expand (decode w v) z) / metricProd z q := by
  rw [specialize O v z,norm_mul,mul_pow,O.magnitude,Complex.sq_norm,div_eq_mul_inv]

end Laughlin.Coordinates
