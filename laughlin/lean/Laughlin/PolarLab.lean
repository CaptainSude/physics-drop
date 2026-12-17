import Laughlin.Series
import Laughlin.TriplePin
import Laughlin.SphereFamily

/-!
# The same physical systems with angular coordinates

For this part we only use the unpinned and singly pinned Hamiltonians.
A polar chart chooses the monomial basis and the real meridian gauge.
The state at the top of the stack is the state of the apparatus.
-/
noncomputable section
namespace Laughlin.Rim
open Transport MeasureTheory Real Filter Sphere Finset
open scoped RealInnerProductSpace Topology

variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {a : X} {n k m j : ℕ} {K : ℝ}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

attribute [local instance] Specimen.normed Specimen.inner Specimen.finite
  Specimen.finA Specimen.finB Specimen.zeroA Specimen.zeroB

structure PolarLab (B : Axes μ d R) (a : X) (m n : ℕ) (K : ℝ) where
  F : Specimen B (fun _ : Fin m ↦ a) n K
  disk : Measure ℂ
  prob : IsProbabilityMeasure disk
  radial : Radial disk
  layers : Stack F.P.fields a disk m (n+2)
  top : (layers.band (n+2) le_rfl).w = F.P.sector.w
  pole : F.P.down a = layers.modes.c 0 1
  meridian : ∀ x ∈ Set.Icc (0:ℝ) 1, F.P.down (Guest.along B a x) =
    ∑ j ∈ range (Chart.flux (n+2) m+1), √(bin (Chart.flux (n+2) m) x j) • layers.modes.c j 1

namespace PolarLab
variable (L : PolarLab B a m n K)

omit [IsProbabilityMeasure μ] in
theorem gap (hm : m ≤ 1) : L.F.P.pinned.band (Electronic.threshold K m) := by
  have he : L.F.P.M.Mixed univ (Electronic.tolerance K (univ : Finset (Fin m)).card) := by
    intro i _ j _ hne
    exact False.elim (hne (Fin.ext (by omega)))
  simpa using L.F.P.M.pinned_band L.F.P.pinned he

include L in
theorem sample (hm : m ≤ 1) (p : Bool) (hj : j ≤ Chart.flux (n+2) m) (hk : k ≤ n) :
    occupation m p k (Chart.flux (n+2) m) j ∈ Set.Icc (0:ℝ) 1 ∧
    (16*(j+1) ≤ k+2 → |filled m p n j - occupation m p k (Chart.flux (n+2) m) j| ≤
      losses (common m) (Electronic.threshold K m) j k) := by
  letI := L.prob
  have hb : k+2 ≤ n+2 := by omega
  have he : L.layers.occ p (k+2) j = occupation m p k (Chart.flux (n+2) m) j :=
    L.layers.formula (table m (k+2)) L.radial hb hj p
  have ht : L.layers.occ p (n+2) j = filled m p n j :=
    L.layers.formula (table m (n+2)) L.radial le_rfl hj p
  rw [← he,← ht]
  refine ⟨L.layers.occ_range p hb hj,?_⟩
  intro hn
  exact L.layers.occupations (fun x y ↦ congrArg (√(n+2:ℕ) * ·) (L.F.P.sphere.symm x y))
    (L.F.P.total.interaction _ _ zero_le_one le_rfl)
    (Electronic.threshold_pos L.F.P.M.one_le) (L.gap hm) (by omega) p hn hb

end PolarLab

/-- The angular version of Systems. As in Systems the index n counts
electrons minus two. -/
def PolarSystems (B : Axes μ d R) (m : ℕ) :=
  ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ n in atTop, ∀ a, Nonempty (PolarLab B a m n K)

namespace PolarSystems
variable (H : PolarSystems B m)
include H

omit [IsProbabilityMeasure μ] in
theorem base (a : X) (hm : m ≤ 1) : Systems B m := by
  obtain ⟨K,hk,h⟩ := H
  refine ⟨B.full,K,hk,?_⟩
  filter_upwards [h] with n hn
  intro A _
  have he : ∃ x, A = fun _ ↦ x := by
    rcases Nat.eq_zero_or_pos m with h₀|hp
    · subst m; exact ⟨a,funext fun i ↦ Fin.elim0 i⟩
    exact ⟨A ⟨0,hp⟩,funext fun i ↦ congrArg A (Fin.ext (by omega))⟩
  obtain ⟨x,hx⟩ := he
  rw [hx]
  exact (hn x).map PolarLab.F

theorem uniform (a : X) (hm : m ≤ 1) :
    ∃ g, Uniform m (common m) g := by
  obtain ⟨K,hk,h⟩ := H
  refine ⟨Electronic.threshold K m,common_large _,Electronic.threshold_pos hk,?_⟩
  filter_upwards [h] with n hn
  obtain ⟨L⟩ := hn a
  exact fun p _ hj _ hi ↦ L.sample hm p hj hi

end PolarSystems
end Laughlin.Rim
