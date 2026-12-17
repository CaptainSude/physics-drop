import Laughlin.Family

/-!
# Ground-state distributions for the Laughlin integral

These statements have no unknown cutoff or comparison hypothesis. The
input is restricted to electronic systems at *separated* points. Z is
the explicit insertion integral in Partition. The reference normalization
and the constants used to construct the cutoff have disappeared.
-/
noncomputable section
open MeasureTheory Real Filter
open scoped Topology
namespace Laughlin.Tracer.Plasma

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {d : X → X → ℝ} {m n : ℕ} {N : ℕ → ℕ}

namespace Family
variable (H : Family μ d N m)

omit [IsProbabilityMeasure μ] in
theorem length (k : ℕ) : exp (-H.L k) = 1/√(N k) := by
  rw [exp_neg, H.log_length, one_div, ← Real.log_sqrt (Nat.cast_nonneg _),
    exp_log (sqrt_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero (H.system k).electrons))]

theorem prob_eq (k : ℕ) (E : Set (Fin m → X)) :
    probability (configMeasure μ m) (H.W k) E =
      probability (configMeasure μ m) (Z μ d (N k)) E := by
  unfold probability W anchoredZ
  rw [integral_const_mul,integral_const_mul,mul_div_mul_left _ _
    (div_pos (weight_pos _) (Z_pos (H.system k).geo _ _)).ne']

theorem norm_eq (k : ℕ) (x : Fin m → X) :
    normalized (configMeasure μ m) (H.W k) x =
      normalized (configMeasure μ m) (Z μ d (N k)) x := by
  unfold normalized W anchoredZ
  rw [integral_const_mul,mul_div_mul_left _ _
    (div_pos (weight_pos _) (Z_pos (H.system k).geo _ _)).ne']

include H in
theorem finite_mass (k : ℕ) :
    Integrable (Z μ d (m := m) (N k)) (configMeasure μ m) ∧
    0 < ∫ x, Z μ d (N k) x ∂configMeasure μ m := by
  have G := (H.system k).geo
  have h : Integrable (Z μ d (m := m) (N k)) (configMeasure μ m) := by
    refine Integrable.of_bound (Z_meas G m _).aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs,abs_of_pos (Z_pos G _ _)]
    simpa using integral_mono (kernel_int G (N k) x) (integrable_const (1:ℝ)) (kernel_le G x)
  exact ⟨h,positive_mass h (Z_pos G _)⟩

end Family

/-- Up to five tracers the entire normalized density converges in L¹. -/
theorem below_six (H : Family μ d N (n+1)) (hn : n+1 < 6) :
    Integrable (fun x ↦ weight (matrix d x)) (configMeasure μ (n+1)) ∧
    0 < (∫ x, weight (matrix d x) ∂configMeasure μ (n+1)) ∧
    Tendsto (fun k ↦ ∫ x, |normalized (configMeasure μ (n+1)) (Z μ d (N k)) x -
      normalized (configMeasure μ (n+1)) (fun y ↦ weight (matrix d y)) x|
      ∂configMeasure μ (n+1)) atTop (𝓝 0) := by
  have h := diffuse (H.system 0).geo.toGeometry hn H.magnetic H.measurable
  exact ⟨h.limit_integrable,h.mass_pos,by simpa only [H.norm_eq] using h.tv⟩

/-- The CDF of the negative logarithm of the true half-chord diameter
converges everywhere. The next two limits separate both extreme scales. -/
theorem six {Y : Type*} [MeasurableSpace Y] {σ : Measure Y} [IsProbabilityMeasure σ]
    {e : Y → Y → ℝ} {a b : Y} {C : ℝ}
    (B : Six.Atlas μ d σ e a b C) (rigid : RigidSphere μ d) (H : Family μ d N 6) :
    CriticalLaw μ d (fun k ↦ log (N k)/2) (fun k ↦ Z μ d (N k)) := by
  have h := critical B H.magnetic H.measurable (fun _ ↦ symmetry _ _ _)
    (fun _ ↦ anchoredZ_rigid B.sphere rigid _ _)
  have he : (fun k ↦ log (N k)/2) = H.L := (funext H.log_length).symm
  rw [he]
  constructor
  · intro z; simpa only [H.prob_eq] using h.uniform z
  · intro ε hε; simpa only [H.prob_eq] using h.collapse ε hε
  · intro M; simpa only [H.prob_eq] using h.escape M

/-- For seven or more particles the diameter is of order N^(-1/2)
with both one-sided probability estimates uniform in the system size. -/
theorem above_six (H : Family μ d N (n+1)) (hn : 6 < n+1) :
    ∃ C : ℝ, 0 < C ∧ ∀ k,
      (∀ M : ℝ, 1 ≤ M →
        probability (configMeasure μ (n+1)) (Z μ d (N k)) {x | M/√(N k) < size d x} ≤
          C * M^((2:ℝ)-↑(n+1)/3)) ∧
      (∀ b : ℝ, 0 < b → b ≤ 1 →
        probability (configMeasure μ (n+1)) (Z μ d (N k)) {x | size d x < b/√(N k)} ≤
          C * b^(2*n)) := by
  have h := Concentration.concentrated (H.system 0).geo H.magnetic H.measurable hn
  simpa only [H.prob_eq,H.length, ← mul_div_assoc,mul_one] using h

end Laughlin.Tracer.Plasma

