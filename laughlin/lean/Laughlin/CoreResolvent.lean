import Laughlin.SmoothCore

/-! # Changing the form core while keeping the resolvent -/
noncomputable section
namespace Laughlin.Weighted.Sobolev
open MeasureTheory Filter Set Forms
open scoped Topology RealInnerProductSpace

variable {Y L : Type*} [MeasurableSpace Y] {ν : Measure Y} {m p : ℕ} {W : Y → ℝ}
  [NormedAddCommGroup L] [InnerProductSpace ℝ L]
  {ρ : Y → Y → ℝ} {S : Sobolev ν m} {c D K : ℝ}
  {u : Y → ℂ} {J : L →ₗᵢ[ℝ] Lp ℂ 2 ν} {test : (Y → ℂ) → Prop}

namespace Sector
variable (T : S.Sector W J) (H : Window ν ρ p W c D K W)

include H in
theorem formula (h : L) (hu : S.Domain W u) :
    score h (T.state u) (S.energy W u) =
      2 * ⟪insert J m h,S.pack W u⟫ - ‖S.pack W u‖^2 := by
  rw [score,packed_metric H hu,insert_inner]
  change _ = 2 * ⟪J h, vector ν W u⟫ - _
  rw [← T.image hu,J.norm_map,J.inner_map_map]
  ring

variable [IsFiniteMeasure ν] (G : Space ν ρ p) (A : S.Green ρ p) (R : S.Rellich)
  (U : S.Rules)

def restricted (C : S.Core W test) : Form L (Y → ℂ) where
  good := test
  state := T.state
  energy := S.energy W
  nonnegative u _ := H.energy_nn S u
  R := (T.effective G H A R U).R
  sym := (T.effective G H A R U).sym
  positive := (T.effective G H A R U).positive
  test h u hu := (T.model G H A R U).domain h u (C.1 u hu)
  supremum h b hb := by
    apply (T.effective G H A R U).supremum
    intro u hu
    change S.Domain W u at hu
    obtain ⟨a,ha,ht⟩ := C.2 u hu
    change score h (T.state u) (S.energy W u) ≤ b
    rw [T.formula H h hu]
    have hi : Tendsto (fun j ↦ ⟪insert J m h,S.pack W (a j)⟫) atTop
        (𝓝 ⟪insert J m h,S.pack W u⟫) := tendsto_const_nhds.inner ht
    apply le_of_tendsto' ((hi.const_mul 2).sub (ht.norm.pow 2))
    intro j
    rw [← T.formula H h (C.1 _ (ha j))]
    exact hb _ (ha _)

theorem restricted_model (C : S.Core W test) : Model S W J (T.restricted H G A R U C) :=
  ⟨C.1,fun _ h ↦ T.image h,fun _ _ ↦ rfl,(T.model G H A R U).domain⟩

end Sector

theorem self_window {w : Y → ℝ} (H : Window ν ρ p W c D K w) : Window ν ρ p w c D K w :=
  ⟨H.cpos,H.factor,H.k_nn,H.positive,H.meas,H.int,H.low,Eventually.of_forall fun x ↦
    le_mul_of_one_le_left (H.positive x).le H.factor,H.box⟩

end Laughlin.Weighted.Sobolev
