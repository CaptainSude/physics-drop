import Laughlin.TurnRotation
import Laughlin.HoleRows
import Laughlin.BareAdjacent

/-! # The standard occupation sample from an unpinned row inequality -/
noncomputable section
namespace Laughlin.Occupied
open Transport Transport.Orbital Chart MeasureTheory Sphere Filter Real
open scoped Topology
variable {X Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {d : X → X → ℝ} {R : Angle ν} {B : Axes μ d R}
  {N m q : ℕ} (D : Regular B) (o : X)

theorem flux_value (h : 2 ≤ flux N m) : spinIndex N m + 2 = flux N m :=
  Nat.sub_add_cancel h

def realization (k q : ℕ) (he : k+2 = q) :
    {L : Encoding (system B o k) q // Exterior L} := by
  subst q
  exact ⟨encoding B o k,exterior B o k⟩

def sample (N m : ℕ) (h : 2 ≤ flux N m) (g : Gap (flux N m)) : Assembly.Sample N m where
  E := Space (spinIndex N m+2+1)
  X := X
  Θ := Θ
  μ := μ
  d := d
  ν := ν
  R := R
  B := B
  a := o
  D := D
  T := system B o _
  square := J_sq
  iso := iso
  L := (realization (B := B) o _ _ (flux_value h)).val
  Z := (realization (B := B) o _ _ (flux_value h)).property
  V := sector _ N
  Q := grading B o _ N
  W := by
    have hv := vac B o (spinIndex N m) N
    exact (congrArg (Vacuum (grading B o _ N)) (flux_value h)) ▸ hv
  occupied := exists_sector (by unfold spinIndex; omega)
  rotate := rotate B o _
  gap := unpinned B o _ (by rwa [flux_value h])


attribute [local instance] Assembly.Sample.normed Assembly.Sample.inner Assembly.Sample.finite
  Assembly.Sample.measX Assembly.Sample.measΘ Assembly.Sample.probX Assembly.Sample.probΘ

def adapted (N m : ℕ) (h : 2 ≤ flux N m) (g : Gap (flux N m))
    (g' : Gap (flux N m - 1)) :
    Vacancy.Rows (sample D o N m h g).T (sample D o N m h g).a :=
  rows B o (spinIndex N m) (by
    rw [show spinIndex N m + 1 = flux N m - 1 from by have := flux_value h; omega]
    exact g')

end Laughlin.Occupied
