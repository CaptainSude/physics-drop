import Laughlin.MagnetTrial

/-! # The exchange experiment with radius shrinking like one over √N -/
noncomputable section
namespace Laughlin.Occupied.Magnet
open Chart MeasureTheory Filter Real Transport Transport.Assembly Braid Finset
open scoped Topology RealInnerProductSpace
variable {X Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {d : X → X → ℝ} {R : Sphere.Angle ν} {B : Sphere.Axes μ d R}
  {N n : ℕ} {z v : ℝ → Config 2} {p : Config 2} {r b T K a t : ℝ}
attribute [local instance] Assembly.Sample.normed Assembly.Sample.inner Assembly.Sample.finite
  Assembly.Sample.measX Assembly.Sample.measΘ Assembly.Sample.probX Assembly.Sample.probΘ
variable (D : Sphere.Regular B) (o : X) (G : BulkGap)
open Split
variable {s : ℝ} {τ : ℕ → ℝ} (hs : 0 < s)
  (clock : Tendsto τ atTop atTop)

def signal (s : ℝ) (τ : ℕ → ℝ) (n : ℕ) := Lab.exchange (radius n s) τ n
def control (s : ℝ) (τ : ℕ → ℝ) (n : ℕ) := Lab.control (radius n s) 1 τ n

include hs G clock in
theorem protocol : ∃ a, Microscopic.Protocol (Orbital.chart D o) s Orbital.Vacancy.constant a
    τ (signal s τ) (control s τ) := by
  obtain ⟨a,_,ha⟩ := Cut.bundles o D G 2
  refine ⟨a,?_⟩
  filter_upwards [ha,eventually_ge_atTop (G.threshold+2),
    (radius_zero s).eventually_lt_const (by norm_num : (0:ℝ) < 1),
    clock.eventually (eventually_gt_atTop 0)] with N h hn hl ht
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ N by omega)
  have hp := radius_pos (show 1 ≤ n+2 by omega) hs
  have H := (G.standard D o 2).stock.single _ hn
  obtain ⟨e,he⟩ := reading D o (G.high hn _) (G.present hn _) H h (exchange_track hp hl) ht
  obtain ⟨c,hc⟩ := reading D o (G.high hn _) (G.present hn _) H h (control_track hp hl) ht
  exact ⟨e,c,he,hc⟩

include D o G hs in
theorem measured :
    ∀ᶠ N in atTop, ∀ t : ℝ, 0 < t →
    (∃! a, Lab.records N (Braid.exchange (radius N s)) t a) ∧
    (∃! a, Lab.records N (Braid.control (radius N s) 1) t a) := by
  filter_upwards [eventually_ge_atTop (G.threshold+2),
    (radius_zero s).eventually_lt_const (by norm_num : (0:ℝ) < 1)] with N hn hl
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ N by omega)
  have hp := radius_pos (show 1 ≤ n+2 by omega) hs
  have H := (G.standard D o 2).stock.single _ hn
  exact fun _ ht ↦ ⟨Lab.unique D o (G.high hn _) (G.present hn _) H (exchange_track hp hl) ht,
    Lab.unique D o (G.high hn _) (G.present hn _) H (control_track hp hl) ht⟩

end Laughlin.Occupied.Magnet
