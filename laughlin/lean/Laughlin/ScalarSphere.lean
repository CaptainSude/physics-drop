import Laughlin.CoreResolvent
import Laughlin.Resolvent

/-! # The effective resolvent on a fixed product of spheres -/
noncomputable section
namespace Laughlin.Motion
open MeasureTheory Filter Weighted Tracer Forms
open scoped Topology

variable {X L : Type*} {d : X → X → ℝ} {n m : ℕ}

theorem limit_symmetry (d : X → X → ℝ) (m : ℕ) : Six.Symmetric (Weighted.limit d m) := by
  intro x e
  have he (i j : Fin m) : matrix d (x ∘ e) i j = matrix d x (e i) (e j) := by
    simp only [matrix,Function.comp_apply,e.injective.eq_iff]
  unfold Weighted.limit weight
  have hs (i) := Equiv.sum_comp e (fun j ↦ Real.log (matrix d x i j))
  simp_rw [he,hs]
  rw [Equiv.sum_comp e (fun i ↦ ∑ j, Real.log (matrix d x i j))]

variable [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L]

theorem limit_window (G : SphereArea μ d) (hn : n+1 < 6) :
    Window (configMeasure μ (n+1)) (Weighted.ρ d (n+1)) (2*(n+1)) (Weighted.limit d (n+1))
      (Weighted.floor (n+1) 1) 1 (boxCost n 1) (Weighted.limit d (n+1)) := by
  apply all_windows G hn le_rfl (measurable_weight G.meas _) (G.toGeometry.subcritical hn)
    (le_refl 0) zero_le_one
  all_goals intro x; rw [regularized_zero,one_mul]

/-- Ordinary, unweighted calculus of the product manifold. The isometry
ι fixes a sector of L²(dΣ). The last field says that multiplying a
sector function by a permutation invariant scalar preserves the sector
whenever the result is in L². -/
structure Calculus (μ : Measure X) (d : X → X → ℝ) (m : ℕ) [NeZero m] (L : Type*)
    [NormedAddCommGroup L] [InnerProductSpace ℝ L] where
  geometry : SphereArea μ d
  S : Sobolev (configMeasure μ m) m
  rules : S.Rules
  rellich : S.Rellich
  green : S.Green (Weighted.ρ d m) (2*m)
  smooth : S.Smooth (Weighted.ρ d m) (2*m)
  ι : L →ₗᵢ[ℝ] Lp ℂ 2 (configMeasure μ m)
  sector : ∀ w : Config X m → ℝ, Six.Symmetric w → S.Sector w ι

namespace Calculus
variable (A : Calculus μ d (n+1) L) (hn : n+1 < 6)

/-- This definition is independent of the microscopic Hamiltonians,
electron numbers and coupling constants. -/
def effective : Form L (Config X (n+1) → ℂ) :=
  (A.sector _ (limit_symmetry d _)).effective (sphere A.geometry n)
    (limit_window A.geometry hn) A.green A.rellich A.rules

theorem model :
    Model A.S (Weighted.limit d (n+1)) A.ι (A.effective hn) :=
  (A.sector _ (limit_symmetry d _)).model (sphere A.geometry n)
    (limit_window A.geometry hn) A.green A.rellich A.rules

theorem compact : IsCompact (closure ((A.effective hn).R '' Metric.closedBall 0 1)) :=
  compact_resolvent A.green A.rellich (sphere A.geometry n) (limit_window A.geometry hn) (A.model hn)

theorem domain (u) : (A.effective hn).good u ↔ A.S.Domain (Weighted.limit d (n+1)) u := Iff.rfl

theorem energy (u) : (A.effective hn).energy u =
    lineForm μ (Weighted.limit d (n+1)) (A.S.d u) := rfl

include hn in
theorem core : A.S.Core (Weighted.limit d (n+1)) A.smooth.test :=
  A.smooth.core A.rules (sphere A.geometry n) (limit_window A.geometry hn)

end Calculus
end Laughlin.Motion
