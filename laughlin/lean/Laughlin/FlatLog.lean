import Laughlin.BargmannSection

/-! # The planar logarithmic density as a function of magnetic area -/
noncomputable section
namespace Laughlin.Rim
open Chart Chart.Group MeasureTheory Real Finset Filter
open scoped RealInnerProductSpace Topology
variable {n m : ℕ} {y z : ℂ} {u t : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {V : Submodule ℝ E} {J : E →L[ℝ] E}

def radialSum (T : Table m (n+1)) (u : ℝ) :=
  ∑ e ∈ T.rows, (flat (e 0))⁻¹*(3*u)^(e 0)*(‖T.coeff e‖^2 * volume flat e)

theorem radial_identity (T : Table m (n+1)) (hu : 0 ≤ u) :
    flatProfile m n u = 3*(((n:ℝ)+1)*exp (-(3*u))*radialSum T u/mass plane m (n+1)) := by
  have h := planar_section (e := id) (s := T.rows) (m := m) (n := n) (Set.injOn_id _)
    (a := T.coeff) (fun i hi j hj ↦ (T.sum i hi).trans (T.sum j hj).symm) T.value
  rw [flatProfile,planarDensity,h,flat_radius hu]; rfl

theorem radial_positive (T : Table m (n+1)) (hu : 0 < u) : 0 < radialSum T u := by
  obtain ⟨i,hi,ht⟩ := T.nonzero
  have hp e : 0 < volume (n := n+1) flat e :=
    prod_pos fun _ _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hf j : 0 < flat j := Nat.cast_pos.mpr j.factorial_pos
  exact sum_pos' (fun e _ ↦ mul_nonneg (mul_pos (inv_pos.mpr (hf _)) (by positivity)).le
    (mul_nonneg (sq_nonneg _) (hp _).le)) ⟨i,hi,mul_pos
      (mul_pos (inv_pos.mpr (hf _)) (by positivity))
      (mul_pos (pow_pos (norm_pos_iff.mpr ht) _) (hp _))⟩

theorem flat_pos (m n : ℕ) (hu : 0 < u) : 0 < flatProfile m n u := by
  rw [radial_identity (table m (n+1)) hu.le]
  exact mul_pos (by norm_num) (div_pos (mul_pos (by positivity)
    (radial_positive _ hu)) (mass_pos ..))

theorem flat_diff (m n : ℕ) (hu : 0 < u) : DifferentiableAt ℝ (flatProfile m n) u := by
  let T := table m (n+1)
  have hd : DifferentiableAt ℝ (fun t ↦ 3*(((n:ℝ)+1)*exp (-(3*t))*radialSum T t /
      mass plane m (n+1))) u := by
    unfold radialSum
    fun_prop
  apply hd.congr_of_eventuallyEq
  filter_upwards [le_mem_nhds hu] with t ht
  exact radial_identity T ht

theorem flat_log (m n : ℕ) (hu : 0 < u) :
    HasDerivAt (fun t ↦ log (flatProfile m n t)) (Guest.slope (flatProfile m n) u) u :=
  ((flat_diff m n hu).log (flat_pos m n hu).ne').hasDerivAt

theorem flat_slope_limit {f : ℝ → ℝ} (L : ProfileLimit (flatProfile m) f)
    (hu : 0 < u) (hp : 0 < f u) :
    Tendsto (fun n ↦ Guest.slope (flatProfile m n) u) atTop (𝓝 (Guest.slope f u)) := by
  rw [Guest.slope_eq (L.smooth u) hp]
  exact ((L.first hu).div (L.point hu.le) hp.ne').congr fun n ↦
    (Guest.slope_eq (flat_diff m n hu) (flat_pos m n hu)).symm

end Laughlin.Rim
