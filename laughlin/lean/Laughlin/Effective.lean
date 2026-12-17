import Laughlin.ClosedEnergy

/-! # Construction of the effective Hamiltonian in resolvent form -/
noncomputable section
namespace Laughlin.Weighted.Sobolev
open MeasureTheory Filter Set Forms
open scoped Topology RealInnerProductSpace

variable {Y L : Type*} [MeasurableSpace Y] {ν : Measure Y} {m p : ℕ} {W : Y → ℝ}
  [NormedAddCommGroup L] [InnerProductSpace ℝ L]
  {ρ : Y → Y → ℝ} {S : Sobolev ν m} {c D K : ℝ}
  {u : Y → ℂ} {J : L →ₗᵢ[ℝ] Lp ℂ 2 ν}

/-- The sector contains the transported functions. For the full space
J is the identity. For a permutation sector this follows from invariance
of W. -/
def Sector (S : Sobolev ν m) (W : Y → ℝ) (J : L →ₗᵢ[ℝ] Lp ℂ 2 ν) :=
  ∀ u, S.Domain W u → ∃ x, J x = vector ν W u

theorem full_sector (S : Sobolev ν m) (W : Y → ℝ) :
    S.Sector W (LinearIsometry.id (R := ℝ) (E := Lp ℂ 2 ν)) :=
  fun _ _ ↦ ⟨_,rfl⟩

def insert (J : L →ₗᵢ[ℝ] Lp ℂ 2 ν) (m : ℕ) : L →ₗᵢ[ℝ] Packed ν m where
  toFun h := WithLp.toLp 2 (fun i : Fin (m+1) ↦ if i = 0 then J h else 0)
  map_add' a b := by
    apply PiLp.ext
    intro i
    cases i using Fin.cases <;> simp
  map_smul' r a := by
    apply PiLp.ext
    intro i
    cases i using Fin.cases <;> simp
  norm_map' a := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_succ]
    simp

theorem insert_inner (J : L →ₗᵢ[ℝ] Lp ℂ 2 ν) (x : L) (z : Packed ν m) :
    ⟪insert J m x,z⟫ = ⟪J x,z 0⟫ := by
  rw [PiLp.inner_apply,Fin.sum_univ_succ]
  simp [insert]

namespace Sector
variable (T : S.Sector W J)

def state (u : Y → ℂ) : L := by
  classical
  exact if h : S.Domain W u then (T u h).choose else 0

theorem image (hu : S.Domain W u) : J (T.state u) = vector ν W u := by
  classical
  rw [state,dif_pos hu]
  exact (T u hu).choose_spec

variable [IsFiniteMeasure ν] (G : Space ν ρ p) (H : Window ν ρ p W c D K W)
  (A : S.Green ρ p) (R : S.Rellich) (U : S.Rules)

def graph : Graph L (Packed ν m) (Y → ℂ) where
  dom := S.Domain W
  state := T.state
  energy := S.energy W
  nn u _ := H.energy_nn _ _
  lift := S.pack W
  source := insert J m
  F := U.graph W
  closed := closed G H A R U
  range := U.graph_range H.meas H.positive
  couples h u hu := by
    rw [insert_inner]
    change ⟪J h,vector ν W u⟫ = _
    rw [← T.image hu,J.inner_map_map]
  metric u hu := by
    rw [packed_metric H hu,← T.image hu,J.norm_map]

/-- The effective scalar form is constructed by orthogonal projection on
the entire weighted graph. -/
def effective := (T.graph G H A R U).form

theorem model : Model S W J (T.effective G H A R U) :=
  ⟨fun _ h ↦ h,fun _ h ↦ T.image h,fun _ _ ↦ rfl,(T.graph G H A R U).test⟩

theorem compact : IsCompact (closure ((T.effective G H A R U).R '' Metric.closedBall 0 1)) :=
  compact_resolvent A R G H (T.model G H A R U)

end Sector
end Laughlin.Weighted.Sobolev
