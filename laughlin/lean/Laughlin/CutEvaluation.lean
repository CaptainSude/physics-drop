import Laughlin.CutAtlas

/-! # Ordinary evaluation in the one-electron Hilbert space -/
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

def readAt (q : ℕ) (A : Fin m → X) :
    OneBody (q+1) →ₗ[ℂ] (Fin m → ℂ) where
  toFun v i := ∑ j, curve q (rays B o A i) j * v j
  map_add' v w := by
    funext i
    simp [mul_add,sum_add_distrib]
  map_smul' z v := by
    funext i
    simp [mul_sum,mul_left_comm]

def flip (v : Fin n → ℂ) := one fun i ↦ conj (v i)

theorem flip_norm (v : Fin n → ℂ) :
    ‖flip v‖^2 = ∑ i, ‖v i‖^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact sum_congr rfl fun i _ ↦ by simp [flip,one]

theorem reading (v : Fin (q+1) → ℂ) (i) :
    readAt B o q A (flip v) i = form v (rays B o A i) :=
  by simp only [readAt,LinearMap.coe_mk,AddHom.coe_mk,form,Occupied.dot,flip,one,
    PiLp.toLp_apply,mul_comm]

theorem plane_norm (S : ℝ) (hS : 0 ≤ S) (p : ℂ[X]) :
    (∑ i, ‖vector q S p i‖^2) = Jets.sq q S p := by
  rw [Jets.sq,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  rw [vector,dual,RCLike.norm_conj,orbital_sq hS _ (Nat.le_of_lt_succ i.isLt)]

theorem pole_zero (hp : p.natDegree < q) (hr : r false = 0) (S : ℝ) :
    form (vector q S p) r = 0 := by
  rw [form,Occupied.dot]
  apply sum_eq_zero
  intro i _
  by_cases hi : i.val < q
  · rw [curve_value,mono,hr,zero_pow (by omega : q-i.val ≠ 0)]
    simp
  have he : q = i.val := by omega
  simp [vector,dual,orbital,coeff_eq_zero_of_natDegree_lt
    (show p.natDegree < i.val by omega)]

end Laughlin.Occupied.Cut
