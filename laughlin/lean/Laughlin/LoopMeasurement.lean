import Laughlin.LoopDevice

/-! # A unique measured amplitude along the whole braid -/
noncomputable section
namespace Laughlin.Occupied.Lab
open Chart MeasureTheory Filter Real
open scoped Topology ComplexConjugate InnerProductSpace
variable {N n m q k : ℕ} {z v : ℝ → Config m} {r b T : ℝ} {a c : ℂ}
open Transport Transport.Assembly Finset
variable {X Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {d : X → X → ℝ} {R : Sphere.Angle ν} {B : Sphere.Axes μ d R}
  (D : Sphere.Regular B) (o : X)
attribute [local instance] Assembly.Sample.normed Assembly.Sample.inner Assembly.Sample.finite
  Assembly.Sample.measX Assembly.Sample.measΘ Assembly.Sample.probX Assembly.Sample.probΘ

variable {K u : ℝ} (h : 2 ≤ flux (n+2) m) (g : Gap (flux (n+2) m))
  (H : Orbital.Single (sample D o (n+2) m h g).T K)
open Braid
variable (P : Loop z) {C ε : ℝ}
  (L : Spin.Arc.Rates ((sample D o (n+2) m h g).medium.H ∘ z)
    (C*√(n+2:ℕ)) (C*(n+2:ℕ))) (ht : 0 < T)

theorem record_loop :
    let U := sample D o (n+2) m h g
    braid (n+2) z T a ↔ a = U.medium.overlapAt U.occupied H P L ht := by
  let U := sample D o (n+2) m h g
  let A := U.medium.drive U.occupied H P L
  have hw : A.w 0 ∈ U.V := U.medium.along_mem U.occupied z 0
  have hz : U.medium.H (z 0) (A.w 0) = 0 := A.ground 0
  dsimp only [braid]
  rw [← flux_value h]
  refine on_device (N := n+2) (q := spinIndex (n+2) m+2) A ht rfl
    (fun t ↦ H_all D o h g (z t)) hw ?_
  intro x hx he
  rw [← H_all D o h g] at he
  obtain ⟨a,b,ha⟩ := U.medium.span (z 0) H (P.distinct 0) hw hz (A.unit 0) (u := x) hx he
  refine ⟨⟨a,b⟩,?_⟩
  rw [scalar]
  exact ha

include H P L ht in
theorem measured_loop : ∃! a, braid (n+2) z T a := by
  let U := sample D o (n+2) m h g
  exact ⟨U.medium.overlapAt U.occupied H P L ht,
    (record_loop D o h g H P L ht).mpr rfl,
    fun _ ha ↦ (record_loop D o h g H P L ht).mp ha⟩

theorem loop_result :
    let U := sample D o (n+2) m h g
    result (n+2) z T = U.medium.overlapAt U.occupied H P L ht := by
  have hm := measured_loop D o h g H P L ht
  rw [result,dif_pos hm]
  exact (record_loop D o h g H P L ht).mp hm.exists.choose_spec

end Laughlin.Occupied.Lab
