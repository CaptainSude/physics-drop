import Laughlin.BulkScope

/-! # Local estimates survive the flat limit at fixed particle numbers -/
noncomputable section
namespace Laughlin.Bulk
open Transport MeasureTheory Real Finset Rim Split Chart Filter
open scoped RealInnerProductSpace Topology
variable {C g η r d M a b c x y : ℝ} {n m N : ℕ}

attribute [local instance] Scope.normed Scope.inner Scope.finite Scope.index Scope.zero
  Scope.chart Scope.prob

attribute [local instance] Joint.cut₁ Joint.cut₂

def driftCost (C g η : ℝ) (n : ℕ) := edgeFee C g η * exp (-(depth C g η/2) * √n)

/-- Each experiment uses a common filled sphere. The chart radius tends
to infinity. The two finite particle numbers remain fixed. -/
structure Zoom (C g η : ℝ) (n m : ℕ) (x y : ℝ) where
  shots : ℕ → Shift C g η n m
  full : Tendsto (fun j ↦ (shots j).T.N) atTop atTop
  left : Tendsto (fun j ↦ (shots j).left.read) atTop (𝓝 x)
  right : Tendsto (fun j ↦ (shots j).right.read) atTop (𝓝 y)

/-- One shot includes three readouts, with the joint one represented by
the product of the two local observables. -/
structure PairZoom (C g η d M : ℝ) (n : ℕ) (a b c : ℝ) where
  shots : ℕ → Joint C g η d M n
  full : Tendsto (fun j ↦ (shots j).T.N) atTop atTop
  left : Tendsto (fun j ↦ (shots j).V.read) atTop (𝓝 a)
  right : Tendsto (fun j ↦ (shots j).V.P.mean (shots j).B n) atTop (𝓝 b)
  both : Tendsto (fun j ↦ (shots j).V.P.mean ((shots j).T.A*(shots j).B) n) atTop (𝓝 c)

theorem Zoom.move (Z : Zoom C g η n m x y)
    (hg : 0 < g) (hs : 0 < η) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    |x-y| ≤ driftCost C g η n + driftCost C g η m := by
  apply le_of_tendsto' (Z.left.sub Z.right).abs
  intro j
  let T := Z.shots j
  have h := T.left.estimate hg hs hn
  rw [T.aligned,abs_sub_comm] at h
  exact (abs_sub_le _ ⟪T.right.top,T.T.A T.right.top⟫ _).trans
    (add_le_add h (T.right.estimate hg hs hm))

theorem PairZoom.decay (Z : PairZoom C g η d M n a b c)
    (hg : 0 < g) (hs : 0 < η) (hn : 1 ≤ n) (hd : 0 ≤ d) (hm : 1 ≤ M) :
    |c-a*b| ≤ decor C g η (√n) d M := by
  apply le_of_tendsto' (Z.both.sub (Z.left.mul Z.right)).abs
  intro j
  let T := Z.shots j
  exact cluster T.T.law T.V.P T.T.sym hg T.T.gap hn T.V.fits hs T.V.deep
    T.regions T.V.pos hd hm T.T.observable T.V.support T.self T.number T.test T.adj T.commute

end Laughlin.Bulk

