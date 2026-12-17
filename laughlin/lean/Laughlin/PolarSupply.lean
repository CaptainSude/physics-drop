import Laughlin.PolarSpecimen
import Laughlin.StandardSystem

/-! # Realization of the polar sector data from the unpinned gap -/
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
  {B : Axes μ d R} {s : ℝ} {c z : ℂ}
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
open Assembly
attribute [local instance] Assembly.Sample.normed Assembly.Sample.inner Assembly.Sample.finite
  Assembly.Sample.measX Assembly.Sample.measΘ Assembly.Sample.probX Assembly.Sample.probΘ
variable (D : Regular B) (o : X) {N : ℕ}
  (h : 2 ≤ flux N m) (g : Gap (flux N m))

include D in
theorem supply (G : BulkGap) (Q : Meridian B) (hm : m ≤ 1) : Rim.PolarSystems B m := by
  refine ⟨Vacancy.constant,Vacancy.positive,?_⟩
  filter_upwards [Filter.eventually_ge_atTop (G.threshold+2)] with n hn
  intro a
  have hh : G.threshold+2 ≤ n+2 := by omega
  let S := Occupied.sample D a (n+2) m (G.high hh m) (G.present hh m)
  have H := S.single (adapted D a _ _ (G.high hh m) (G.present hh m) (G.preceding hh m))
  exact polar_lab D a (G.high hh m) (G.present hh m) H Q (by omega) hm

end Laughlin.Occupied.Polar
