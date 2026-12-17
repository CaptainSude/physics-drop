import Laughlin.ScalarLimit
import Laughlin.NearOptimizer

/-! # Compactness of the limiting resolvent -/
noncomputable section
namespace Laughlin.Weighted
open MeasureTheory Filter Forms Set Metric
open scoped Topology

variable {Y L : Type*} [MeasurableSpace Y] {ν : Measure Y} {m p : ℕ}
  [NormedAddCommGroup L] [InnerProductSpace ℝ L]
  {ρ : Y → Y → ℝ} {S : Sobolev ν m} {W : Y → ℝ}
  {c D K : ℝ} {J : L →ₗᵢ[ℝ] Lp ℂ 2 ν} {B : Form L (Y → ℂ)}

def graphBall (S : Sobolev ν m) (W : Y → ℝ) (B : Form L (Y → ℂ)) (C : ℝ) :=
  {x | ∃ u, S.Domain W u ∧ B.state u = x ∧ S.total W u ≤ C}

variable [IsFiniteMeasure ν] (A : S.Green ρ p) (R : S.Rellich)
  (G : Space ν ρ p) (H : Window ν ρ p W c D K W) (M : Model S W J B)
include A R G H M

theorem compact_ball (C : ℝ) : IsCompact (graphBall S W B C) := by
  apply IsSeqCompact.isCompact
  intro x hx
  choose u hu hstate hC using hx
  have F : Chain ν ρ p W c D K (fun _ ↦ W) :=
    ⟨G,H,fun _ ↦ H,Eventually.of_forall fun _ ↦ tendsto_const_nhds⟩
  obtain ⟨j,hj,v,hv,ht,E,hle,hl⟩ := compact A R F hu hC
  have hl' := (ht.norm.pow 2).add hl
  have hb : ‖vector ν W v‖^2 + E ≤ C := by
    apply le_of_tendsto' hl'
    intro k
    rw [vector_sq H (hu (j k)),← (hu (j k)).split]
    exact hC _
  rw [vector_sq H hv] at hb
  refine ⟨B.state v,⟨v,hv,rfl,?_⟩,j,hj,?_⟩
  · rw [hv.split]; exact (add_le_add le_rfl hle).trans hb
  rw [J.isometry.tendsto_nhds_iff,M.state _ hv]
  apply ht.congr
  intro k
  change _ = J (x (j k))
  rw [← hstate (j k),M.state _ (hu (j k))]

/-- The image of the closed unit ball has compact closure. No extra
regularity of the resolvent is needed. -/
theorem compact_resolvent : IsCompact (closure (B.R '' closedBall (0:L) 1)) := by
  have h := compact_ball A R G H M 6
  apply h.closure_of_subset
  rintro _ ⟨x,hx,rfl⟩
  have hx' := mem_closedBall_zero_iff.mp hx
  obtain ⟨a,ha,hb,ht⟩ := B.approximate x
  apply h.isClosed.mem_of_tendsto ht
  apply Eventually.of_forall
  intro k
  have hd := M.core _ (ha k)
  refine ⟨_,hd,rfl,?_⟩
  rw [hd.split,← vector_sq H hd,← M.state _ hd,J.norm_map,← M.energy _ (ha k)]
  linarith only [hb k, pow_le_pow_left₀ (norm_nonneg _) hx' 2]

end Laughlin.Weighted
