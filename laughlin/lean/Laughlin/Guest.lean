import Laughlin.DilationPairs

/-!
# One guest charge in the spherical gas

The real parameters k and q multiply the logarithms of the squared
pair distance and the squared distance to the pole, respectively.
The physical system here uses k=3.  The moment identity will not
require the electronic spectral theorem.
-/
noncomputable section
namespace Laughlin.Guest
open MeasureTheory Real Filter Sphere Tracer Tracer.Plasma Tracer.Six
open scoped Topology ENNReal

variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {x y a : X} {n N m : ℕ} {q k t : ℝ}

def W (d : X → X → ℝ) (k q : ℝ) (a : X) (y : Fin N → X) :=
  reservoir d y ^ (k/3) * insertion d a y ^ q

def mass (μ : Measure X) (d : X → X → ℝ) (k q : ℝ) (a : X) (N : ℕ) :=
  ∫ x, W d k q a x ∂configMeasure μ N

def density (μ : Measure X) (d : X → X → ℝ) (k q : ℝ) (a : X) (n : ℕ) (y : X) :=
  marginalize μ (W d k q a (N := n+1)) y / mass μ d k q a (n+1)

omit [MeasurableSpace X] in
theorem W_nn (d : X → X → ℝ) (k q : ℝ) (a : X) (y : Fin N → X) : 0 ≤ W d k q a y :=
  mul_nonneg (rpow_nonneg (reservoir_nn ..) _) (rpow_nonneg (insertion_nn ..) _)

omit [MeasurableSpace X] in
theorem W_physical (d : X → X → ℝ) (a : X) (m : ℕ) (y : Fin N → X) :
    W d 3 m a y = Plasma.kernel d (fun _ : Fin m ↦ a) y := by
  simp [W,Plasma.kernel,rpow_natCast]

theorem physical (μ : Measure X) (d : X → X → ℝ) (a : X) (n m : ℕ) :
    density μ d 3 m a n = rho μ d (fun _ : Fin m ↦ a) n := by
  funext x
  simp only [density,rho,mass,Z,marginalize,W_physical]

variable (G : SphereArea μ d)
include G

theorem measurable_W (k q : ℝ) (a : X) (N : ℕ) : Measurable (W d k q a (N := N)) := by
  have hr : Measurable (reservoir d (N := N)) := by
    rw [show (reservoir d (N := N)) = Plasma.kernel d (fun _ : Fin 0 ↦ a) by funext x; simp [Plasma.kernel]]
    exact measurable_kernel G _ _
  have hi : Measurable (insertion d a (N := N)) :=
    Finset.measurable_prod _ fun i _ ↦ ((G.area a).meas.comp (measurable_pi_apply i)).pow_const 2
  exact (hr.pow_const _).mul (hi.pow_const _)

theorem contraction (hk : 0 ≤ k) (hq : 0 ≤ q) (a : X) (y : Fin N → X) :
    ‖W d k q a y‖ ≤ 1 := by
  have hr : reservoir d y ≤ 1 := by
    simpa [Plasma.kernel] using kernel_le G (fun _ : Fin 0 ↦ a) y
  rw [Real.norm_eq_abs,abs_of_nonneg (W_nn ..)]
  exact mul_le_one₀ (rpow_le_one (reservoir_nn ..) hr (by positivity))
    (rpow_nonneg (insertion_nn ..) _) (rpow_le_one (insertion_nn ..) (insertion_le G _ _) hq)

theorem sym (k q : ℝ) (a : X) (N : ℕ) : Symmetric (W d k q a (N := N)) := by
  intro x e
  rw [W,W,reservoir_symm G N x e]
  exact congrArg (fun t : ℝ ↦ reservoir d x ^ (k/3) * t^q) (Equiv.prod_comp e
    (fun i ↦ d a (x i)^2))

variable [IsProbabilityMeasure μ]

theorem integrable_W (hk : 0 ≤ k) (hq : 0 ≤ q) (a : X) (N : ℕ) :
    Integrable (W d k q a) (configMeasure μ N) :=
  Integrable.of_bound (measurable_W G k q a N).aestronglyMeasurable 1
    (Eventually.of_forall (contraction G hk hq a))

theorem positive (hk : 0 ≤ k) (hq : 0 ≤ q) (a : X) (N : ℕ) : 0 < mass μ d k q a N := by
  apply (integral_pos_iff_support_of_nonneg (W_nn d k q a) (integrable_W G hk hq a N)).mpr
  have he : Function.support (W d k q a) =ᵐ[configMeasure μ N] Set.univ := by
    filter_upwards [kernel_ae G N (fun _ : Fin 1 ↦ a)] with x hx
    simp [Plasma.kernel] at hx
    have hr := pos_of_mul_pos_left hx (insertion_nn ..)
    have hi := pos_of_mul_pos_right hx (reservoir_nn ..)
    exact propext (iff_of_true (mul_pos (rpow_pos_of_pos hr (k/3))
      (rpow_pos_of_pos hi q)).ne' (Set.mem_univ x))
  rw [measure_congr he,measure_univ]
  exact one_pos

end Laughlin.Guest
