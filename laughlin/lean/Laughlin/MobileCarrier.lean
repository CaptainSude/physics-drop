import Laughlin.Collisions
import Laughlin.RoundThreshold

/-! # The electronic fiber for mobile tracers -/
noncomputable section
namespace Laughlin.Occupied.Mobile
open Real Finset MeasureTheory Sphere Chart
open Transport.Orbital Cut
open scoped ComplexConjugate InnerProductSpace
variable {n q k m N : ℕ} {X Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} {d : X → X → ℝ} {R : Angle ν}
  {B : Axes μ d R} {o : X} {A : Fin m → X}
variable (B : Axes μ d R) (o : X)

def carrier (q n : ℕ) : Submodule ℂ (Space (q+1)) where
  carrier := (sector (q+1) n : Set (Space (q+1)))
  zero_mem' := (sector (q+1) n).zero_mem
  add_mem' := (sector (q+1) n).add_mem
  smul_mem' := fun a _ h ↦ Cut.charge h a

abbrev Fiber (q n : ℕ) := ↥(carrier q n)

theorem number (v : Fiber q n) : v.val ∈ sector _ n := v.property

def cost (q : ℕ) (A : Fin m → X) (v : Fiber q n) :=
  ordinaryCost q (rays B o A) v.val

theorem nonnegative (A : Fin m → X) (v : Fiber q n) : 0 ≤ cost B o q A v :=
  add_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _) (sum_nonneg fun _ _ ↦ sq_nonneg _)

def coefficient (q n : ℕ) : ℂ := (√(Transport.Orbital.units q n) : ℝ)

theorem coefficient_ne (q n) : coefficient q n ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr (units_pos _ _)).ne'

def value (q n : ℕ) : Fiber q n →ₗ[ℂ] ((Fin n → X) → ℂ) :=
  LinearMap.pi fun x ↦ coefficient q n •
    (sampleAt q (rays B o x)).toLinearMap.comp (carrier q n).subtype

theorem value_apply (u : Fiber q n) (x : Fin n → X) :
    value B o q n u x = coefficient q n * sampleAt q (rays B o x) u.val := rfl

end Laughlin.Occupied.Mobile
