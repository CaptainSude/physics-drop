import Laughlin.DualLab

/-! # A sequence of comparisons at increasing flux on the round sphere -/
noncomputable section
namespace Laughlin.Occupied.Polar
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
open Chart Transport
variable {x y : Space n} {w : Space (q+1)} {r L : ℕ}
open Transport.Orbital Sphere MeasureTheory
variable {X Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} {d : X → X → ℝ} {R : Angle ν}
  {B : Axes μ d R} (o : X) {s t : ℝ} {c z : ℂ}

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
open Cut
open Filter
variable (D : Regular B)
include D o in
theorem family (G : BulkGap) : Split.Family := by
  obtain ⟨r,_,H⟩ := Cut.bundles o D G 2
  refine ⟨common 2,Vacancy.constant,r,?_⟩
  filter_upwards [H,eventually_ge_atTop (G.threshold+3)] with N hN hn
  let k := spinIndex N 2
  have he : k+2 = flux N 2 := flux_value (by unfold flux; omega)
  have ha : Transport.Range N k := flux_range (by omega : 3 ≤ N) (by omega : 2 ≤ N+3)
  obtain ⟨P,hP,hc⟩ := dual_stack o k D ha he
  have ht := (coherent B o k).interaction B.area ha zero_le_one le_rfl
  refine laboratory he (by omega) hN ?_ ht (Rim.orbital_radial R _) P hP hc
  intro x y
  change √N*d x y = √N*d y x
  rw [B.area.symm x y]

end Laughlin.Occupied.Polar
