import Laughlin.MobileInsertion

/-! # All electronic inputs for the matched tracer problem, simultaneously -/
noncomputable section
namespace Laughlin.Occupied.Mobile
open Real Finset MeasureTheory Sphere Chart
open Transport.Orbital Cut
open scoped ComplexConjugate InnerProductSpace
variable {n q k m N : ℕ} {X Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} {d : X → X → ℝ} {R : Angle ν}
  {A : Fin m → X}
variable (B : Axes μ d R) (o : X)
open Filter
open scoped Topology

abbrev Bath (n m) := Fiber (flux n m) n
def Ω (n m) : (Fin m → X) → Bath n m := state B o n (flux n m)
def K (n m) : (Fin m → X) → Bath n m → ℝ := cost B o (flux n m)

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {B} (D : Regular B) (g : BulkGap)

include D in
theorem section_at (hn : 2 ≤ flux n m) :
    Nonempty (Motion.Homogeneous B o n (Ω B o n m)) := by
  suffices ∀ q, q = flux n m → Nonempty (Motion.Homogeneous B o n
      (m := m) (state B o n q)) from this _ rfl
  intro q he
  have hq : 2 ≤ q := he.symm ▸ hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hq
  exact have_realization o D he

include D g in
theorem inputs (m : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ N : ℕ in atTop,
      Nonempty (Motion.Homogeneous B o N (Ω B o N m)) ∧
      Nonempty (Motion.Interaction μ d N Vacancy.constant r (1/√N)
        (Ω B o N m) (K B o N m)) := by
  obtain ⟨r,hr,h⟩ := bundles o D g m
  refine ⟨r,hr,?_⟩
  filter_upwards [h,eventually_ge_atTop (m+2),eventually_ge_atTop (g.threshold+2)]
    with N hb hn hg
  have hq : 2*m ≤ flux N m := by unfold flux; omega
  rw [show (1:ℝ)/√N = Cut.length N by rw [Cut.length,sqrt_inv,one_div]]
  refine ⟨section_at o D (g.high hg _),⟨{
    E := Space (flux N m-m+1)
    Y := RowSpace (flux N m) (flux N m-m+1)
    D := Cut.column B o N m
    bundle := hb
    large := by omega
    flux := hq
    nn := nonnegative B o
    point := fun A ha ↦ put o D (g.high hg _) rfl hq ?_
  }⟩⟩
  exact fun i j hij ↦ by simpa only [Tracer.matrix,if_neg hij] using ha i j hij

end Laughlin.Occupied.Mobile
