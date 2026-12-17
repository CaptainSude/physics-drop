import Laughlin.CutSupply

/-! # Uniform input to the collision induction, for all sufficiently large systems -/
noncomputable section
namespace Laughlin.Occupied.Cut
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
open Transport.Orbital Sphere MeasureTheory
variable {X : Type} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} {d : X → X → ℝ} {R : Angle ν}
  {x y : X}
variable (B : Axes μ d R) (o : X)
open Chart Transport
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {N : ℕ} {K : ℝ} {A : Fin m → X}
open Filter Tracer
open scoped Topology
variable {B} (D₀ : Regular B) (g : BulkGap)

def length (N : ℕ) := √((N:ℝ)⁻¹)

theorem length_units (hn : 0 < N) : Units N (length N) :=
  ⟨by unfold length; positivity,by rw [length,sq_sqrt (by positivity),mul_inv_cancel₀ (by positivity)]⟩

theorem length_small : Tendsto length atTop (𝓝 0) := by
  simpa only [sqrt_zero] using
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).sqrt

def column (B : Axes μ d R) (o : X) (N m : ℕ) :=
  compression (m := m) B o (flux N m) (by unfold flux; omega)

include D₀ g in
theorem bundles (m : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ N in atTop, Bundle μ d N Vacancy.constant r (length N)
      (column B o N m) := by
  obtain ⟨r,hr,ha⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (activation Vacancy.positive zero_lt_one m)).exists
  have ht : Tendsto (fun N ↦ spanFactor (m+1)*(r*length N)) atTop (𝓝 0) := by
    simpa using (length_small.const_mul r).const_mul (spanFactor (m+1))
  refine ⟨r,hr,?_⟩
  filter_upwards [eventually_ge_atTop (g.threshold+4),eventually_ge_atTop (m+2),
    ht.eventually (ge_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with N hn hm ht'
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ N by omega)
  have hu := length_units (show 0 < n+2 by omega)
  exact ⟨⟨atlas (N := n+2) (m := m) B o (by unfold flux; omega) (by unfold flux; omega)⟩,hu.pos,hu.relation,hr,ht',Vacancy.positive,
    inferInstance,ha,fun A hA ↦ reference (A := A) (n := n) o D₀ g (by omega) (by omega)
      (fun i j hij ↦ (mul_pos hr hu.pos).trans_le (hA i j hij))⟩

end Laughlin.Occupied.Cut
