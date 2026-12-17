import Laughlin.ClusterMotion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-! # Smoothness of the positive radial density inside the range -/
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

def polarAngle (n : ℕ) (u : ℝ) := 2*arcsin (√(u/↑(n+1:ℕ)))

theorem angle_diff (hu : u ∈ Ioo (0:ℝ) ↑(n+1:ℕ)) :
    DifferentiableAt ℝ (polarAngle n) u := by
  have hp := div_pos hu.1 (by positivity : (0:ℝ) < ↑(n+1:ℕ))
  have hs := Regular.range (s := u/↑(n+1:ℕ)) ⟨hp,(div_lt_one (by positivity)).mpr hu.2⟩
  have ht := differentiableAt_arcsin.mpr ⟨(by linarith only [hs.1] : √(u/↑(n+1:ℕ)) ≠ -1),
    hs.2.ne⟩
  exact (ht.comp u ((differentiableAt_fun_id.div_const _).sqrt hp.ne')).const_mul _

omit [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] in
theorem from_meridian {γ : ℝ → X} (h : Meridian B a γ) (hu : u ∈ Icc (0:ℝ) ↑(n+1:ℕ)) :
    d a (γ (polarAngle n u))^2 = u/↑(n+1:ℕ) := by
  have hs := normalized n hu
  rw [h.distance,polarAngle,mul_div_cancel_left₀ _ (by norm_num),
    sin_arcsin (by linarith only [sqrt_nonneg (u/↑(n+1:ℕ))])
      (sqrt_le_one.mpr hs.2),sq_abs,sq_sqrt hs.1]

theorem differentiable (B : Axes μ d R) (a : X) (n m : ℕ)
    (hu : u ∈ Ioo (0:ℝ) ↑(n+1:ℕ)) :
    DifferentiableAt ℝ (profile B 3 m a n) u := by
  obtain ⟨γ,h⟩ := Meridian.exists_path B.full a
  have hz := (moving_column h.unit a n m _).comp u (angle_diff hu)
  have hs : DifferentiableAt ℝ (fun x ↦ x/(↑(n+1:ℕ):ℝ)) u :=
    differentiableAt_fun_id.div_const _
  apply (((hs.pow m).mul hz).div_const (Z μ d (n+1) (fun _ : Fin m ↦ a))).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
  have he := insertion_identity B a a (γ (polarAngle n v)) n m
  rw [from_meridian h ⟨hv.1.le,hv.2.le⟩,mul_div_cancel₀ _ (by positivity)] at he
  exact he

def slope (f : ℝ → ℝ) (u : ℝ) := deriv (fun x ↦ log (f x)) u

theorem slope_eq {f : ℝ → ℝ} (hf : DifferentiableAt ℝ f u) (hp : 0 < f u) :
    slope f u = deriv f u / f u :=
  (hf.hasDerivAt.log hp.ne').deriv

theorem log_diff (B : Axes μ d R) (a : X) (n m : ℕ) (hu : u ∈ Ioo (0:ℝ) ↑(n+1:ℕ)) :
    HasDerivAt (fun v ↦ log (profile B 3 m a n v)) (slope (profile B 3 m a n) u) u :=
  ((differentiable B a n m hu).log
    (pos_profile B (by norm_num) (Nat.cast_nonneg m) a n ⟨hu.1,hu.2.le⟩).ne').hasDerivAt

end Laughlin.Guest
