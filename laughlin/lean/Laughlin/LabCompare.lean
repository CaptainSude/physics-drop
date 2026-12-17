import Laughlin.LabReading

/-! # The two direct readouts on the large-size tail -/
noncomputable section
namespace Laughlin.Occupied.Lab
open Chart MeasureTheory Filter Real
open scoped Topology ComplexConjugate InnerProductSpace
variable {N n m q k : ℕ} {z v : ℝ → Config 2} {r b T : ℝ} {a c : ℂ}
open Transport Transport.Assembly Finset
variable {X Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {d : X → X → ℝ} {R : Sphere.Angle ν} {B : Sphere.Axes μ d R}
  (D : Sphere.Regular B) (o : X)
attribute [local instance] Assembly.Sample.normed Assembly.Sample.inner Assembly.Sample.finite
  Assembly.Sample.measX Assembly.Sample.measΘ Assembly.Sample.probX Assembly.Sample.probΘ
open Braid
variable (g : BulkGap) {τ : ℕ → ℝ}
  (hr : 0 < r) (hb : r < b) (positive : ∀ᶠ N in atTop, 0 < τ N)

include D o g in
theorem eventual_unique (track : Track r b z v) :
    ∀ᶠ N in atTop, ∀ t : ℝ, 0 < t → ∃! a, records N z t a := by
  filter_upwards [eventually_ge_atTop (g.threshold+2)] with N h
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ N by omega)
  exact fun _ ht ↦ unique D o (g.high h _) (g.present h _)
    ((g.standard D o 2).stock.single _ h) track ht

include positive in
theorem comparison : ∀ᶠ N in atTop,
    exchange r τ N = x D o g hr hb τ N ∧ control r b τ N = y D o g hr hb τ N := by
  filter_upwards [positive,eventually_ge_atTop (g.threshold+2)] with N ht h
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ N by omega)
  have hm := measured D o g hr hb (T := τ) n h ht
  have hs := (g.standard D o 2).stock.single _ h
  exact ⟨reading D o (g.high h _) (g.present h _) hs (exchange_track hr hb) ht hm.1,
    reading D o (g.high h _) (g.present h _) hs (control_track hr hb) ht hm.2⟩

end Laughlin.Occupied.Lab
