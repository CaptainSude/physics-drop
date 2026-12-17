import Laughlin.PairEstimate
import Laughlin.GuestIntegrals

/-!
# A triple zero and a tagged electron

The one-point density with a triple insertion is exactly a conditional
two-point density. The N/(N+1) factor accounts for the change of area.
-/
noncomputable section
namespace Laughlin.Transport
open MeasureTheory Sphere Tracer Tracer.Plasma Real Filter

variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {x y a : X} {n N m : ℕ} {K u : ℝ} {A : Fin m → X}
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem reduced (G : SphereArea μ d) (A : Fin 0 → X) (a : X) (n : ℕ) :
    conditioned d A a (n := n) = Plasma.kernel d (fun _ : Fin 3 ↦ a) := by
  funext x
  rw [conditioned,kernel_cons G]
  simp [insertion,Plasma.kernel]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem unpinned_numerator (G : SphereArea μ d) (A : Fin 0 → X) (x : X) (n : ℕ) :
    marginalize μ (Plasma.kernel d A (N := n+1)) x =
      Z μ d n (fun _ : Fin 3 ↦ x) :=
  congrArg (fun f : (Fin n → X) → ℝ ↦ ∫ y, f y ∂configMeasure μ n) (reduced G A x n)

theorem unpinned_mass (B : Axes μ d R) (A : Fin 0 → X) (a : X) (n : ℕ) :
    Z μ d (n+1) A = Z μ d n (fun _ : Fin 3 ↦ a) := by
  rw [Z,integral_cons (kernel_int B.area _ _)]
  have he (x : X) : (∫ y, Plasma.kernel d A (Fin.cons x y) ∂configMeasure μ n) =
      Z μ d n (fun _ : Fin 3 ↦ a) :=
    (unpinned_numerator B.area A x n).trans (Z_single B n 3 a x)
  simp_rw [he]
  simp

theorem homogeneous (B : Axes μ d R) (A : Fin 0 → X) (n : ℕ) (x : X) :
    rho μ d A n x = 1 := by
  rw [rho,unpinned_numerator B.area,unpinned_mass B A x,div_self (Z_pos B.area _ _).ne']

theorem triple (B : Axes μ d R) (A : Fin 0 → X) (n : ℕ) (a x : X) :
    Guest.density μ d 3 3 a n x =
      (↑(n+2:ℕ):ℝ)/↑(n+1:ℕ) * second μ d A n a x := by
  have he := Guest.physical μ d a n 3
  norm_num at he
  rw [he,rho,second,reduced B.area,unpinned_mass B A a (n+1),← mul_assoc,
    div_mul_div_cancel₀ (by positivity),div_self (by positivity),one_mul]

end Laughlin.Transport
