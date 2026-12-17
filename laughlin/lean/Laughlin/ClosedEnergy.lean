import Laughlin.WeakRules
import Laughlin.GraphProjection

/-! # Closedness of the singular scalar form on the full graph domain -/
noncomputable section
namespace Laughlin.Weighted.Sobolev
open MeasureTheory Filter Set Motion Forms
open scoped Topology RealInnerProductSpace

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {m p : ℕ} {W : Y → ℝ}
  {ρ : Y → Y → ℝ} {S : Sobolev ν m} {c D K : ℝ}
  {u : Y → ℂ}

theorem packed_total (H : Window ν ρ p W c D K W) (hu : S.Domain W u) :
    ‖S.pack W u‖^2 = S.total W u := (pack_record H.meas H.positive hu).norm H.positive

theorem packed_metric (H : Window ν ρ p W c D K W) (hu : S.Domain W u) :
    ‖S.pack W u‖^2 = ‖vector ν W u‖^2 + S.energy W u := by
  rw [packed_total H hu,hu.split,vector_sq H hu]

variable [IsFiniteMeasure ν] (G : Space ν ρ p) (H : Window ν ρ p W c D K W)
  (A : S.Green ρ p) (R : S.Rellich) (L : S.Rules)
include G H A R L

theorem closed : IsClosed (L.graph W : Set (Packed ν m)) := by
  apply closed_graph_of_lower (L.graph W) (first ν m) (L.single H.positive)
  intro z hz
  obtain ⟨x,hx,ht⟩ := mem_closure_iff_seq_limit.mp hz
  choose u hu he using fun k ↦ (L.graph_range H.meas H.positive (x k)).mp (hx k)
  obtain ⟨C,hb⟩ := (ht.norm.pow 2).bddAbove_range
  have hC (k) : S.total W (u k) ≤ C := by
    rw [← packed_total H (hu k),he]
    exact hb (Set.mem_range_self k)
  have F : Chain ν ρ p W c D K (fun _ ↦ W) :=
    ⟨G,H,fun _ ↦ H,Eventually.of_forall fun _ ↦ tendsto_const_nhds⟩
  obtain ⟨j,hj,v,hv,hv',e,hl,he'⟩ := compact A R F hu hC
  have ht' := ht.comp hj.tendsto_atTop
  refine ⟨S.pack W v,(L.graph_range H.meas H.positive _).mpr ⟨v,hv,rfl⟩,?_,?_⟩
  · rw [first_pack]
    apply tendsto_nhds_unique hv'
    apply (((first ν m).continuous.tendsto _).comp ht').congr
    intro k
    change first ν m (x (j k)) = _
    rw [← he,first_pack]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [packed_metric H hv]
  apply (add_le_add le_rfl hl).trans_eq
  apply tendsto_nhds_unique ((hv'.norm.pow 2).add he')
  apply (ht'.norm.pow 2).congr
  intro k
  change ‖x (j k)‖^2 = _
  rw [← he,packed_metric H (hu _)]

end Laughlin.Weighted.Sobolev
