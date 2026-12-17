import Laughlin.StandardSystem

/-! # Exchange in the concrete occupation representation -/
noncomputable section
namespace Laughlin.Occupied
open Transport Transport.Orbital Chart MeasureTheory Sphere Filter Real
open scoped Topology
variable {X Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {d : X → X → ℝ} {R : Angle ν} {B : Axes μ d R}
  {N m q : ℕ} (D : Regular B) (o : X)
attribute [local instance] Assembly.Sample.normed Assembly.Sample.inner Assembly.Sample.finite
  Assembly.Sample.measX Assembly.Sample.measΘ Assembly.Sample.probX Assembly.Sample.probΘ
open Transport.Assembly
open Braid
variable (g : BulkGap) {r b : ℝ} {T : ℕ → ℝ}
  (hr : 0 < r) (hb : r < b)
  (positive : ∀ᶠ N in atTop, 0 < T N)
  (clock : Tendsto (fun N : ℕ ↦ (N:ℝ)/T N) atTop (𝓝 0))

def x (hr : 0 < r) (hb : r < b) := (g.standard D o 2).x hr hb
def y (hr : 0 < r) (hb : r < b) := (g.standard D o 2).y hr hb

theorem measured (n : ℕ) (h : g.threshold+2 ≤ n+2) (ht : 0 < T (n+2)) :
    let U := sample D o (n+2) 2 (g.high h _) (g.present h _)
    U.record (Braid.exchange r) (T (n+2)) (x D o g hr hb T (n+2)) ∧
    U.record (control r b) (T (n+2)) (y D o g hr hb T (n+2)) :=
  ⟨(g.standard D o 2).stock.records (exchange_track hr hb) (T := T) n h ht,
    (g.standard D o 2).stock.records (control_track hr hb) (T := T) n h ht⟩

include positive clock
theorem accuracy :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ N : ℕ in atTop, 1/2 ≤ ‖y D o g hr hb T N‖ ∧
      ‖x D o g hr hb T N / y D o g hr hb T N - Complex.exp (((π/3:ℝ):ℂ)*Complex.I)‖ ≤
        C * (N/T N + exp (-c * √N)) :=
  (g.standard D o 2).accuracy hr hb positive clock

theorem exchange :
    Tendsto (fun N ↦ x D o g hr hb T N / y D o g hr hb T N) atTop
      (𝓝 (Complex.exp (((π/3:ℝ):ℂ)*Complex.I))) :=
  (g.standard D o 2).exchange hr hb positive clock

end Laughlin.Occupied
