import Laughlin.Guest

/-!
# Exact change of law under dilation

Write t = exp l.  The transformed density is multiplied by
exp(A l − P ∑ log(1 + (t−1) sᵢ)). Both A and P include the area element.
-/
noncomputable section
namespace Laughlin.Guest
open MeasureTheory Real Filter Sphere Tracer Tracer.Plasma Tracer.Six
open scoped Topology ENNReal

variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {x y a : X} {n N m : ℕ} {q k t : ℝ}
open Dilation

def power (k q : ℝ) (N : ℕ) := k*((N:ℝ)-1)+q+2
def degree (k q : ℝ) (N : ℕ) := (N:ℝ)*(k*((N:ℝ)-1)/2+q+1)
def tilt (d : X → X → ℝ) (k q l : ℝ) (a : X) (x : Fin N → X) :=
  degree k q N*l-power k q N*total d a (exp l) x

theorem shift_law (B : Axes μ d R) (a : X) (k q l : ℝ) (x : Fin N → X) :
    (∏ i, ENNReal.ofReal (Dilation.weight d a (exp l) (x i))) *
    ENNReal.ofReal (W d k q a (move B a (exp l) ∘ x)) =
    ENNReal.ofReal (exp (tilt d k q l a x) * W d k q a x) := by
  have ht := exp_pos l
  rw [product_area B ht,← ENNReal.ofReal_mul (exp_pos _).le,W,W,
    product_pairs B ht,product_one B ht,log_exp,
    mul_rpow (exp_pos _).le (reservoir_nn ..),mul_rpow (exp_pos _).le (insertion_nn ..),
    ← exp_mul,← exp_mul]
  unfold tilt degree power
  rw [show ∀ a b c d e : ℝ, a*(b*c*(d*e)) = a*b*d*(c*e) by intros; ring,
    ← exp_add,← exp_add]
  congr 3
  ring

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
theorem invariant (D : Regular B) (a : X) (hk : 0 ≤ k) (hq : 0 ≤ q)
    (N : ℕ) (l : ℝ) :
    ENNReal.ofReal (mass μ d k q a N) =
    ∫⁻ x, ENNReal.ofReal (exp (tilt d k q l a x) * W d k q a x) ∂configMeasure μ N := by
  rw [mass,ofReal_integral_eq_lintegral_ofReal (integrable_W B.area hk hq a N)
    (Eventually.of_forall (W_nn _ _ _ _))]
  exact (Dilation.product D a (exp_pos l) (measurable_W B.area k q a N).ennreal_ofReal).trans
    (lintegral_congr (shift_law B a k q l))

end Laughlin.Guest
