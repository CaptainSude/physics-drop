import Laughlin.TensorLabel

/-! # Field norm and free propagation data from tensor CAR -/
noncomputable section
namespace Laughlin.Transport.Orbital
open MeasureTheory Sphere Finset Real
open scoped ComplexConjugate Topology
variable {k q : ℕ} {z w : ℂ}
  {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ] {μ : Measure X}
  {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν} {B : Axes μ d R} {a x y : X}
open scoped RealInnerProductSpace
variable {E α I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α] {H : E → ℝ} {F : Submodule ℝ E}
  {S : Resolution α H F} {U : Flow S} {A D : Op E}

def Label.star (i : Label X) : Label X := { i with create := !i.create }

def atPoint (b r : Bool) (x : X) : Label X := ⟨x,r,b,1,norm_one⟩

structure Fields (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : Axes μ d R) (a : X) (k : ℕ) where
  J : Op E
  f : Label X → Op E
  measurable : ∀ b r, StronglyMeasurable (fun x ↦ f (atPoint b r x))
  complex : ∀ i, J * f i = f i * J
  adj : ∀ i u v, ⟪f i u,v⟫ = ⟪u,f i.star v⟫
  car : ∀ i j, plus (f i) (f j) = (Label.car B a k i j).re • (1 : Op E) +
    (Label.car B a k i j).im • J

namespace Fields
variable (T : Fields E B a k)

theorem matrix (U : Flow S) (hu : U.J = T.J) (i j : Label X) :
    Spin k (d i.point j.point) ‖plus (T.f i) (T.f j)‖ := by
  rw [T.car,← hu]
  exact i.operator_spin j U B a k

theorem bounded (U : Flow S) (hu : U.J = T.J) (i : Label X) : ‖T.f i‖ ≤ 1 := by
  have hh := (T.matrix U hu i i.star).poly
  have he : d i.point i.star.point = 0 := B.area.self _
  rw [he] at hh
  exact car_bound (T.adj i) (by simpa using hh)

def down (x : X) := T.f (atPoint false false x)
def up (x : X) := T.f (atPoint true false x)
def lower (x : X) := T.f (atPoint false true x)
def raise (x : X) := T.f (atPoint true true x)

def pin (x : X) := T.up x * T.down x
def pair (x : X) := T.up x * T.raise x * (T.lower x * T.down x)

omit [FiniteDimensional ℝ E] in
theorem anti (x y : X) : plus (T.down x) (T.down y) = 0 := by
  rw [down,down,T.car]
  simp [atPoint,Label.car]

omit [FiniteDimensional ℝ E] in
theorem pair_meas : StronglyMeasurable T.pair :=
  ((T.measurable true false).mul (T.measurable true true)).mul
    ((T.measurable false true).mul (T.measurable false false))

end Fields
end Laughlin.Transport.Orbital
