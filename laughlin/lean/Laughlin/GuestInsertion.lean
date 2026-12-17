import Laughlin.MagneticTail
import Laughlin.AngularInteraction

/-!
# Radial density from the norm of the state with three more zeros

The number n counts the remaining electrons after one is fixed.
The identity includes contact.
-/
noncomputable section
namespace Laughlin.Guest
open MeasureTheory Real Filter Sphere Tracer Tracer.Plasma Tracer.Six
open scoped Topology ENNReal

variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {x y a : X} {n N m : ℕ} {q k t : ℝ}
open Set
variable [IsProbabilityMeasure ν] {s u : ℝ}
variable [IsProbabilityMeasure μ]
open Transport

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem fixed_column (G : SphereArea μ d) (a x : X) (m : ℕ) (y : Fin n → X) :
    Plasma.kernel d (fun _ : Fin m ↦ a) (Fin.cons x y) =
    (d a x ^ 2)^m * Plasma.kernel d (poles m 3 a x) y := by
  rw [kernel_cons G,kernel_poles]
  simp only [Plasma.kernel,show insertion d x (fun _ : Fin m ↦ a) = (d a x ^ 2)^m by
    simp [insertion,G.symm x a],Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  ring

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem fixed_density (G : SphereArea μ d) (a x : X) (n m : ℕ) :
    density μ d 3 m a n x =
      ((d a x ^ 2)^m * Z μ d n (poles m 3 a x)) / Z μ d (n+1) (fun _ : Fin m ↦ a) := by
  rw [physical,rho,marginalize]
  simp_rw [fixed_column G]
  rw [integral_const_mul]
  rfl

theorem insertion_identity (B : Axes μ d R) (a x y : X) (n m : ℕ) :
    profile B 3 m a n (↑(n+1:ℕ)*d x y^2) =
    ((d x y^2)^m * Z μ d n (poles m 3 x y)) / Z μ d (n+1) (fun _ : Fin m ↦ a) := by
  let z := along B a (d x y^2)
  have hz : d a z = d x y := by
    rw [show z = along B a (square d x y) from rfl,level B a,clip_eq (Dilation.range B x y),
      square,sqrt_sq ((B.area.area x).nn y)]
  rw [profile,mul_div_cancel_left₀ _ (by positivity),radial,fixed_density B.area]
  change (d a z ^ 2)^m * Z μ d n (poles m 3 a z) / _ = _
  rw [hz,Z_poles B n m 3 hz.symm]

theorem insertion_log (B : Axes μ d R) (a : X) (n m : ℕ) (hd : 0 < d x y^2) :
    log (profile B 3 m a n (↑(n+1:ℕ)*d x y^2)) =
    m * log (d x y^2) + log (Z μ d n (poles m 3 x y)) -
      log (Z μ d (n+1) (fun _ : Fin m ↦ a)) := by
  rw [insertion_identity B,log_div (mul_pos (pow_pos hd _) (Z_pos B.area _ _)).ne'
    (Z_pos B.area _ _).ne',log_mul (pow_pos hd _).ne' (Z_pos B.area _ _).ne',log_pow]

end Laughlin.Guest
