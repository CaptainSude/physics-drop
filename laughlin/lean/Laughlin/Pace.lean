import Laughlin.Protocol

/-! # Bounded twice continuously differentiable timing functions -/
noncomputable section
namespace Laughlin.Dynamics
open Set Real
open scoped RealInnerProductSpace
variable {f g : ℝ → ℝ} {D B A T t : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Timing (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 2 f
  range : MapsTo f (Icc 0 1) (Icc 0 1)

structure Pace (B : ℝ) (f : ℝ → ℝ) : Prop extends Timing f where
  large : 1 ≤ B
  speed : ∀ t ∈ Icc (0:ℝ) 1, ‖deriv f t‖ ≤ B
  accel : ∀ t ∈ Icc (0:ℝ) 1, ‖deriv (deriv f) t‖ ≤ B

theorem Timing.d₁ (h : Timing f) (s : ℝ) : HasDerivAt f (deriv f s) s :=
  ((h.smooth.differentiable (by norm_num)) s).hasDerivAt

theorem Timing.once (h : Timing f) : ContDiff ℝ 1 (deriv f) :=
  ((contDiff_succ_iff_deriv (n:=1)).mp h.smooth).2.2

theorem Timing.d₂ (h : Timing f) (s : ℝ) : HasDerivAt (deriv f) (deriv (deriv f) s) s :=
  (h.once.differentiable le_rfl s).hasDerivAt

theorem Timing.bounded (h : Timing f) : ∃ B, Pace B f := by
  obtain ⟨b,hb⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    h.once.continuous.continuousOn
  obtain ⟨c,hc⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (h.once.continuous_deriv le_rfl).continuousOn
  exact ⟨max 1 (max b c),h,le_max_left ..,
    fun s hs ↦ (hb s hs).trans ((le_max_left ..).trans (le_max_right ..)),
    fun s hs ↦ (hc s hs).trans ((le_max_right ..).trans (le_max_right ..))⟩

theorem Pace.increase (p : Pace B f) (h : B ≤ A) : Pace A f :=
  ⟨p.toTiming,p.large.trans h,fun s hs ↦ (p.speed s hs).trans h,fun s hs ↦ (p.accel s hs).trans h⟩

theorem Timing.both (hf : Timing f) (hg : Timing g) : ∃ B, 1 ≤ B ∧ Pace B f ∧ Pace B g := by
  obtain ⟨a,ha⟩ := hf.bounded
  obtain ⟨b,hb⟩ := hg.bounded
  exact ⟨max a b,ha.large.trans (le_max_left ..),ha.increase (le_max_left ..),
    hb.increase (le_max_right ..)⟩

end Laughlin.Dynamics
