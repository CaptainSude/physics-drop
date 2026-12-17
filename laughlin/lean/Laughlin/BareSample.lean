import Laughlin.BareSpectrum

/-! # One static sample shared by the exchange and control experiments -/
noncomputable section
namespace Laughlin.Transport.Assembly
open Chart MeasureTheory Sphere Orbital Finset Dynamics Braid Filter Real
open scoped RealInnerProductSpace Topology

/-- At particle number N and excess flux m, all data refer to the system
without any pins. The unperturbed gap is the only energy estimate here. -/
structure Sample (N m : ℕ) where
  E : Type
  X : Type
  Θ : Type
  [normed : NormedAddCommGroup E]
  [inner : InnerProductSpace ℝ E]
  [finite : FiniteDimensional ℝ E]
  [measX : MeasurableSpace X]
  [measΘ : MeasurableSpace Θ]
  μ : Measure X
  d : X → X → ℝ
  ν : Measure Θ
  [probX : IsProbabilityMeasure μ]
  [probΘ : IsProbabilityMeasure ν]
  R : Angle ν
  B : Axes μ d R
  a : X
  D : Regular B
  T : Orbital.Fields E B a (spinIndex N m)
  square : ∀ x, T.J (T.J x) = -x
  iso : ∀ x y, ⟪T.J x,T.J y⟫ = ⟪x,y⟫
  L : Encoding T (flux N m)
  Z : Exterior L
  V : Submodule ℝ E
  Q : Grading T V N
  W : Vacuum Q (flux N m)
  occupied : V ≠ ⊥
  rotate : ∀ o (s : ℝ) (U : Rotor s), Nonempty (Rotation T o U)
  gap : ∀ x, defect T.null x ^ 2 ≤ 25 * T.energy x

attribute [local instance] Sample.normed Sample.inner Sample.finite
  Sample.measX Sample.measΘ Sample.probX Sample.probΘ

namespace Sample
variable {N m n : ℕ} {r b K T : ℝ} {z v : ℝ → Config 2}

def medium (U : Sample N m) : Medium (Diagonal.labels U.T.interaction) U.B U.a U.V U.T.J N m where
  D := U.D
  T := U.T
  L := U.L
  Z := U.Z
  G := U.T.bulk U.square U.iso U.gap
  Q := U.Q
  W := U.W
  imaginary := rfl
  rotate := U.rotate

variable (U : Sample (n+2) 2) (h : Single U.T K) (track : Track r b z v) (ht : 0 < T)

def record (z : ℝ → Config 2) (T : ℝ) (x : ℂ) : Prop :=
  U.medium.measures U.occupied z T x

include h track ht in
theorem unique : ∃! x, U.record z T x :=
  ⟨_,U.medium.measured U.occupied h track ht,fun _ hx ↦ U.medium.unique U.occupied h track ht hx⟩

def reading (h : Single U.T K) (track : Track r b z v) (ht : 0 < T) :=
  U.medium.amplitude U.occupied h track ht

theorem observes : U.record z T (U.reading h track ht) :=
  U.medium.measured U.occupied h track ht

include h track ht in
theorem run (large : 3 ≤ n+2) {x : ℂ} (hx : U.record z T x) :
    ∃ P : Run n z K T, x = P.amplitude :=
  ⟨U.medium.run U.occupied h track large ht,U.medium.unique U.occupied h track ht hx⟩

end Sample
end Laughlin.Transport.Assembly
