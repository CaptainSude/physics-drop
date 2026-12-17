import Laughlin.Events

/-!
# Six-particle cluster law

The limit is given as convergence of the distribution function at every
real argument. The other two statements quantify the separation from
macroscopic size and from the magnetic length, respectively.
-/
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology
namespace Laughlin.Tracer.Six

def uniformCDF (z : ℝ) := max 0 (min z 1)

theorem uniform_range (z : ℝ) : 0 ≤ uniformCDF z ∧ uniformCDF z ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

theorem uniform_iff {z t : ℝ} (h : t ∈ Ioo (0:ℝ) 1) :
    t < uniformCDF z ↔ t < z := by
  simp [uniformCDF, h.2, not_lt.mpr h.1.le]

variable {X : Type*} {d : X → X → ℝ} {a b : X}
  {L : ℕ → ℝ} {W : ℕ → Chart X → ℝ} {A : ℝ}

theorem theta_zero (hL : Tendsto L atTop atTop) {p : Chart X} (ht : 0 < p.1) :
    Tendsto (fun n ↦ theta d a b (L n) p) atTop (𝓝 0) := by
  have h := (radius_zero hL ht).mul_const (diameter (anchored d a b p.2))
  rw [zero_mul] at h
  exact squeeze_zero (fun _ ↦ diameter_nn _)
    (fun n ↦ half_bound (radius_pos (L n) p.1) (radii d a p.2) _) h

theorem theta_far (start : ∀ n, 2 ≤ L n) (grows : Tendsto L atTop atTop)
    {p : Chart X} (ht : p.1 ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun n ↦ theta d a b (L n) p / exp (-L n)) atTop atTop := by
  have h := Real.tendsto_exp_atTop.comp (grows.atTop_mul_const (sub_pos.mpr ht.2))
  refine tendsto_atTop_mono (f := fun n ↦ exp (L n * (1-p.1)) * (1/2))
    ?_ (h.atTop_mul_const (by norm_num : (0:ℝ) < 1/2))
  intro n
  rw [le_div_iff₀ (exp_pos _)]
  refine le_trans ?_ (anchor_bound (by linarith [start n] : 0 < L n) ht.1 _ _ _)
  rw [mul_right_comm, ← exp_add, show L n*(1-p.1) + -(L n) = -(L n*p.1) by ring]
  unfold radius; linarith

variable [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {C : ℝ}
  (G : Geometry μ d C) (H : Magnetic L (distances d a b) W A)
  (hab : d a b = 1) (hm : ∀ n, Measurable (W n))
include G H hab hm

theorem uniform (z : ℝ) :
    Tendsto (fun n ↦ probability (base μ) (density d a L W n)
      {p | logSize d a b (L n) p ≤ z}) atTop (𝓝 (uniformCDF z)) := by
  apply event_limit G H hab hm (fun _ ↦ measurableSet_le (meas_log G a b _) measurable_const)
    (uniform_range z).1 (uniform_range z).2
  filter_upwards [ae_time μ z] with p hp hi
  have h := logSize_limit H.start H.grows hi.1 d a b
  simp only [uniform_iff hi]
  rcases lt_or_gt_of_ne hp with ht | ht
  · filter_upwards [h.eventually_lt tendsto_const_nhds ht] with n hn
    exact iff_of_true hn.le ht
  · filter_upwards [tendsto_const_nhds.eventually_lt h ht] with n hn
    exact iff_of_false (not_le.mpr hn) (not_lt.mpr ht.le)

theorem collapse {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ probability (base μ) (density d a L W n)
      {p | ε ≤ theta d a b (L n) p}) atTop (𝓝 0) := by
  apply event_limit G H hab hm (fun _ ↦ measurableSet_le measurable_const (meas_theta G a b _))
    le_rfl zero_le_one
  refine Eventually.of_forall fun p hi ↦ ?_
  have h := theta_zero (d := d) (a := a) (b := b) H.grows hi.1
  filter_upwards [h.eventually_lt tendsto_const_nhds hε] with n hn
  exact iff_of_false (not_le.mpr hn) (not_lt.mpr hi.1.le)

theorem escape (M : ℝ) :
    Tendsto (fun n ↦ probability (base μ) (density d a L W n)
      {p | theta d a b (L n) p / exp (-L n) ≤ M}) atTop (𝓝 0) := by
  apply event_limit G H hab hm (fun _ ↦ measurableSet_le
    ((meas_theta G a b _).div measurable_const) measurable_const) le_rfl zero_le_one
  refine Eventually.of_forall fun p hi ↦ ?_
  have h := theta_far (d := d) (a := a) (b := b) H.start H.grows hi
  filter_upwards [h.eventually (eventually_gt_atTop M)] with n hn
  exact iff_of_false (not_le.mpr hn) (not_lt.mpr hi.1.le)

end Laughlin.Tracer.Six

