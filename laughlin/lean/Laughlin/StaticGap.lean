import Laughlin.StaticLine

/-! # A lower bound uniform in the positions of separated pins -/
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

variable {K u : ℝ} (h : 2 ≤ flux (n+2) m) (g : Gap (flux (n+2) m))
  (H : Orbital.Single (sample D o (n+2) m h g).T K) (p : Config m)

def separated (N : ℕ) (u : ℝ) (p : Config m) :=
  ∀ i j, i ≠ j → u ≤ √N * √(Chart.chord (p i) (p j))

theorem distinct (hs : separated N u p) (hu : 0 < u) : Function.Injective p := by
  intro i j h
  by_contra hne
  have he := hu.trans_le (hs i j hne)
  simp [Chart.chord,h] at he

def lowerBound (q : ℕ) (p : Config m) (C : ℝ) : Prop :=
  ∀ w, ∃ v, hamiltonian q p v = 0 ∧
    ‖w-v‖^2 ≤ C * inner ℝ w (hamiltonian q p w)

include H in
theorem static_gap (hn : 3 ≤ n+2) (hm : m ≤ n+2+2) (hu : active K 1 m u)
    (hs : separated (n+2) u p) : lowerBound (flux (n+2) m) p (Dynamics.cost K m) := by
  rw [← flux_value h]
  let U := sample D o (n+2) m h g
  have hx := distinct p hs (by simpa using zero_lt_one.trans_le hu.1)
  have hd : Tracer.Apart (fun a b ↦ √(n+2:ℕ)*d a b) u (U.medium.C.point ∘ p) := by
    intro i j hij
    have he := hs i j hij
    rw [← (Orbital.chart D o).dist,sqrt_sq ((B.area.area _).nn _)] at he
    exact he
  intro w
  obtain ⟨v,hv,he⟩ := U.medium.coercive U.occupied H p hn hm hx hu hd w
  refine ⟨v,?_,?_⟩ <;> rw [← H_all D o h g]
  · exact hv
  exact he

end Laughlin.Occupied.Lab
