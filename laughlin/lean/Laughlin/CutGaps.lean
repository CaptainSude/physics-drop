import Laughlin.CutMatch

/-! # Uniform collision gap and lower bound off a shrinking collision tube -/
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

def Bounds (N : ℕ) (d : X → X → ℝ) (A : Fin m → X) (p : Fin m → Pair) (C : ℝ) :=
  (∀ w, defect (zero p (flux N m)) w ^ 2 ≤ C * energyAt p (flux N m) w) ∧
  (∀ ε : ℝ, 0 < ε → ε ≤ 1 → (∀ i j, i ≠ j → ε ≤ √N * d (A i) (A j)) →
    ∀ w, ε^(2*(m-1)) * defect (zero p (flux N m)) w ^ 2 ≤
      C * ordinaryCost (flux N m) p w)

include D₀ g in
theorem gaps (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N in atTop, ∀ A : Fin m → X, Bounds N d A (rays B o A) C := by
  obtain ⟨r,_,hr⟩ := bundles o D₀ g m
  let K := Vacancy.constant
  let L := releaseCost m (uniformCost m K r)
  have hK : 1 ≤ K := Vacancy.positive
  have hL : 0 < L := by
    have hu := zero_lt_one.trans_le (uniform_ge m r hK)
    unfold L releaseCost
    positivity
  have hc : L^2 ≤ softCost m K r :=
    le_mul_of_one_le_right (sq_nonneg L) (comparison_ge m)
  refine ⟨_,(pow_pos hL 2).trans_le hc,?_⟩
  filter_upwards [hr,eventually_ge_atTop (m+2)] with N h hn
  intro A
  have hq : 2 ≤ flux N m := by unfold flux; omega
  have hu := length_units (show 0 < N by omega)
  refine ⟨fun w ↦ (jet B o hq h A w).trans (mul_le_mul_of_nonneg_right hc ?_),
    fun ε he he' hs w ↦ tube B o (by omega) (by unfold flux; omega) h he he' ?_ w⟩
  · exact add_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _) (sum_nonneg fun _ _ ↦ sq_nonneg _)
  intro i j hij
  exact (le_div_iff₀ hu.pos).mp ((hs i j hij).trans_eq (hu.scaled _).symm)

end Laughlin.Occupied.Cut
