import Laughlin.SideFactor

/-! # Matrix entries of the first excited projector -/
noncomputable section
namespace Laughlin.Occupied.Cut
open Finset Real Jets
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
open Transport.Orbital Sphere MeasureTheory
variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} {d : X → X → ℝ} {R : Angle ν} {B : Axes μ d R}
  {o x y : X}
variable (B : Axes μ d R) (o : X)
variable {u v : ℕ}

def diag (q i j : ℕ) (x : X) :=
  Split.field B o q i x * conj (Split.field B o q j x)

theorem side_product (hu : u ≤ q) (hv : v ≤ q) (x) :
    side B o q u x * conj (side B o q v x) =
    (u:ℂ)*v * diag B o q (u-1) (v-1) x +
    (↑(q-u:ℕ):ℂ)*(↑(q-v:ℕ):ℂ) * diag B o q (u+1) (v+1) x -
    ((u:ℂ)*(↑(q-v:ℕ):ℂ) + (↑(q-u:ℕ):ℂ)*v) * diag B o q u v x := by
  have he (A C D F s t : ℂ) : (A * conj s - C * conj t) * conj (D * conj s - F * conj t) =
      A*s * conj (D*s) + C*t * conj (F*t) - (A*t * conj (F*s) + C*s * conj (D*t)) := by
    simp only [map_sub,map_mul,starRingEnd_self_apply]
    ring
  rw [side,side,he,ah _ _ _ _ hu,ah _ _ _ _ hv,bv,bv,av,bh,bh,av]
  simp only [diag,map_mul,map_natCast]
  ring

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure ν] in
theorem side_int (hu : u ≤ q) (hv : v ≤ q) :
    Integrable (fun x ↦ side B o q u x * conj (side B o q v x)) μ := by
  simp_rw [side_product B o hu hv]
  exact (((Split.finite_field B o q _ _).const_mul _).add
    ((Split.finite_field B o q _ _).const_mul _)).sub ((Split.finite_field B o q _ _).const_mul _)

omit [IsProbabilityMeasure ν] in
theorem expand_side (hu : u ≤ q) (hv : v ≤ q) :
    (∫ x, side B o q u x * conj (side B o q v x) ∂μ) =
      (u:ℂ)*v * (∫ x, diag B o q (u-1) (v-1) x ∂μ) +
      (↑(q-u:ℕ):ℂ)*(↑(q-v:ℕ):ℂ) * (∫ x, diag B o q (u+1) (v+1) x ∂μ) -
      ((u:ℂ)*(↑(q-v:ℕ):ℂ) + (↑(q-u:ℕ):ℂ)*v) * (∫ x, diag B o q u v x ∂μ) := by
  simp_rw [side_product B o hu hv,diag]
  rw [integral_sub,integral_add ((Split.finite_field B o q _ _).const_mul _)
      ((Split.finite_field B o q _ _).const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul]
  · exact ((Split.finite_field B o q _ _).const_mul _).add ((Split.finite_field B o q _ _).const_mul _)
  exact (Split.finite_field B o q _ _).const_mul _

theorem side_off (hu : u ≤ q) (hv : v ≤ q) (hne : u ≠ v) :
    (∫ x, side B o q u x * conj (side B o q v x) ∂μ) = 0 := by
  rw [expand_side B o hu hv]
  simp only [diag]
  rw [Split.off_field B o hu hv hne,
    mul_zero,sub_zero]
  refine (congrArg₂ (· + ·) ?_ ?_).trans (zero_add 0)
  · by_cases hx : u-1 = v-1
    · have : u = 0 ∨ v = 0 := by omega
      rcases this with h|h <;> simp [h]
    rw [Split.off_field B o (show u-1 ≤ q by omega) (by omega) hx,mul_zero]
  by_cases ht : q-u = 0 ∨ q-v = 0
  · rcases ht with h|h <;> simp [h]
  rw [Split.off_field B o (show u+1 ≤ q by omega) (show v+1 ≤ q by omega) (by omega),mul_zero]

end Laughlin.Occupied.Cut
