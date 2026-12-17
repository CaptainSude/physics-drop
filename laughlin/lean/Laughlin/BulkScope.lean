import Laughlin.CutCluster

/-! # Spherical readouts of local planar tests -/
noncomputable section
namespace Laughlin.Bulk
open Transport MeasureTheory Real Finset Rim Split Chart Filter
open scoped RealInnerProductSpace Topology
variable {C g η r d M a b c x y : ℝ} {n m N : ℕ}

structure Scope (C g : ℝ) where
  E : Type
  α : Type
  X : Type
  I : Type
  Y : Type
  [normed : NormedAddCommGroup E]
  [inner : InnerProductSpace ℝ E]
  [finite : FiniteDimensional ℝ E]
  [index : Fintype α]
  [zero : Zero α]
  [chart : MeasurableSpace Y]
  H : E → ℝ
  F : Submodule ℝ E
  S : Resolution α H F
  U : Flow S
  O : Orbitals U I X C
  sym : ∀ x y, O.d x y = O.d y x
  ν : Measure Y
  law : FieldEquation O ν
  gap : S.band g
  N : ℕ
  μ : Measure ℂ
  [prob : IsProbabilityMeasure μ]
  A : Op E
  L : Reach O
  observable : Local L A

attribute [local instance] Scope.normed Scope.inner Scope.finite Scope.index Scope.zero
  Scope.chart Scope.prob

structure View (T : Scope C g) (n : ℕ) (η : ℝ) where
  p : T.X
  P : Stack T.O p T.μ 0 T.N
  fits : n ≤ T.N
  r : ℝ
  pos : 0 ≤ r
  deep : r + η*√n ≤ √n
  support : Protects T.L (near T.O p r)

namespace View
variable {T : Scope C g} (V : View T n η)

def read := V.P.mean T.A n
def top := (V.P.band T.N le_rfl).w

theorem estimate (hg : 0 < g) (hs : 0 < η) (hn : 1 ≤ n) :
    |⟪V.top,T.A V.top⟫ - V.read| ≤ edgeFee C g η * exp (-(depth C g η/2) * √n) := by
  have h := expectation T.law V.P T.sym hg T.gap hn V.fits hs V.deep V.pos
    (T.observable.tame T.law V.support)
  rwa [V.P.mean_eq _ le_rfl] at h

end View

/-- Use the same local multiplication operator in two charts on one sphere.
The phases of the two filled sections can be chosen to agree. -/
structure Shift (C g η : ℝ) (n m : ℕ) where
  T : Scope C g
  left : View T n η
  right : View T m η
  aligned : left.top = right.top

structure Joint (C g η d M : ℝ) (n : ℕ) where
  T : Scope C g
  V : View T n η
  Z : Type
  Y : Type
  [cut₁ : MeasurableSpace Z]
  [cut₂ : MeasurableSpace Y]
  ρ : Measure Z
  σ : Measure Y
  B : Op T.E
  R : Reach T.O
  test : Local R B
  regions : Cut T.L R ρ σ T.A d M
  self : Herm T.A
  adj : Herm B
  number : T.F.starProjection (T.A V.top) ∈ (V.P.band T.N le_rfl).space
  commute : T.A*B = B*T.A

end Laughlin.Bulk

