import Laughlin.PolarProfiles

/-! # Concrete sections for the magnetic winding experiments -/
noncomputable section
namespace Laughlin.Occupied.Polar
open Chart Transport Transport.Orbital MeasureTheory Sphere Filter
open scoped Topology RealInnerProductSpace
variable {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
  (R : Angle ν) {n m : ℕ}
open Globe

def size (n m : ℕ) := spinIndex n m + 2 + 1

structure Experiment (R : Angle ν) (n m : ℕ) where
  S : Section (sector (size n m) n) (J _) n m
  metric : Chart.Isometry (Orbital.chart (Globe.round.regular R) Globe.pole) S
  exact : ∀ z, Cut.chart (spinIndex n m+2) n (S.vector z) = wave z

theorem skew {k : ℕ} (x y : Space k) : ⟪J k x,y⟫ = -⟪x,J k y⟫ := by
  rw [← iso x (J k y),J_sq,inner_neg_right,neg_neg]

attribute [local instance] Assembly.Sample.normed Assembly.Sample.inner Assembly.Sample.finite
  Assembly.Sample.measX Assembly.Sample.measΘ Assembly.Sample.probX Assembly.Sample.probΘ

theorem experiments (G : BulkGap) (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, Nonempty (Experiment R n m) := by
  filter_upwards [eventually_ge_atTop (G.threshold+2)] with n hn
  let A := Occupied.sample (Globe.round.regular R) Globe.pole n m (G.high hn m) (G.present hn m)
  exact ⟨⟨A.medium.basis A.occupied,A.medium.metric A.occupied,
    stationary (Globe.round.regular R) Globe.pole (G.high hn m) (G.present hn m)⟩⟩

end Laughlin.Occupied.Polar
