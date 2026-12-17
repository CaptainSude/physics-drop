import Laughlin.Matter

/-!
# Low-energy limit in the microscopic model

The error is an operator norm on the full space, after embedding
the limiting scalar sector by the normalized electronic section.
-/
noncomputable section
namespace Laughlin.Motion
open Sphere Transport MeasureTheory Tracer Tracer.Plasma Forms Filter Real
open scoped Topology

variable {X L : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} [IsProbabilityMeasure μ] {d : X → X → ℝ}
  {ν : Measure Θ} [IsProbabilityMeasure ν] {R : Angle ν} {B : Axes μ d R}
  [NormedAddCommGroup L] [InnerProductSpace ℝ L]
  {n : ℕ} {A : Calculus μ d (n+1) L} {g : ℕ → ℝ}

attribute [local instance] Matter.normed Matter.inner Matter.fiber Matter.electrons
  Matter.real Matter.tower

namespace Matter
variable (D : Matter B A g)

theorem mobile (hm : 2 ≤ n+1) (hn : n+1 < 6)
    (hg : ∀ᶠ N in atTop, 0 < g N) (h : Tendsto (fun N : ℕ ↦ g N / N) atTop atTop) :
    IsCompact (closure ((A.effective hn).R '' Metric.closedBall 0 1)) ∧
    Tendsto (fun N ↦ ‖(D.P N).R - (D.J N).push (A.effective hn).R‖) atTop (𝓝 0) := by
  obtain ⟨j,F,he⟩ := D.prepared hg
  refine ⟨A.compact hn,(tendsto_add_atTop_iff_nat j).mp ?_⟩
  exact (A.mobile F (H := fun k ↦ D.H (k+j)) (α := fun k ↦ D.labels (k+j))
    (P := fun k ↦ D.P (k+j)) (J := fun k ↦ D.J (k+j)) (K := D.K) (R := D.r)
    (g := fun k ↦ g (k+j)) hm hn (fun k ↦ (he k).1) (h.comp (tendsto_add_atTop_nat j))
    (fun k ↦ (he k).2)).2

/-- Complex levels in increasing order, counted with multiplicity,
starting at index zero. -/
theorem spectrum (hm : 2 ≤ n+1) (hn : n+1 < 6)
    (hg : ∀ᶠ N in atTop, 0 < g N) (h : Tendsto (fun N : ℕ ↦ g N / N) atTop atTop)
    (j : ℕ) {E : ℝ} {e : ℕ → ℝ}
    (a : Eigenvalue (A.effective hn).R (2*j) E)
    (b : ∀ᶠ N in atTop, Eigenvalue (D.P N).R (2*j) (e N)) : Tendsto e atTop (𝓝 E) := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp b
  apply (tendsto_add_atTop_iff_nat k).mp
  exact eigenvalue_limit (X := fun i ↦ D.H (i+k)) (Q := fun i ↦ (D.P (i+k)).R)
    (fun i ↦ D.J (i+k)) ((D.mobile hm hn hg h).2.comp (tendsto_add_atTop_nat k)) a
    (fun i ↦ hk _ (Nat.le_add_left k i))

theorem boson (C : Contact.Charts A) (hb : A.smooth.test 1)
    (hg : ∀ᶠ N in atTop, 0 < g N) : ∀ᶠ N in atTop, ∃ x, D.ground N x := by
  obtain ⟨j,F,he⟩ := D.prepared hg
  filter_upwards [eventually_ge_atTop j] with N hN
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hN
  exact (he k).2.unit_ground C hb

theorem fermion (e : Equiv.Perm (Fin (n+1)))
    (hs : ∀ z : L, ∀ᵐ y ∂configMeasure μ (n+1), A.ι z (y ∘ e) = - A.ι z y)
    (hg : ∀ᶠ N in atTop, 0 < g N) :
    ∀ᶠ N in atTop, ∀ x : D.H N, (D.P N).R x = x → x = 0 := by
  obtain ⟨j,F,he⟩ := D.prepared hg
  filter_upwards [eventually_ge_atTop j] with N hN
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hN
  exact fun _ hx ↦ (he k).2.odd (he k).1 hx e hs

end Matter
end Laughlin.Motion
