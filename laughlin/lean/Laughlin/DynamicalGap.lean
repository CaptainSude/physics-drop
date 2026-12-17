import Laughlin.Microscope

/-!
# The spectral estimate used in time evolution

D bounds the inverse excitation gap. E is still the realification of the
full Fock space. The estimates apply in a fixed number sector, not on an
assumed nondegenerate full Fock ground space.
-/

noncomputable section
open scoped RealInnerProductSpace
namespace Laughlin.Dynamics
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One-dimensional kernel over ℂ. Projecting away from the kernel costs
two real scalar components. -/
def InverseBound (V : Submodule ℝ E) (H : E →L[ℝ] E) (w iw : E) (D : ℝ) :=
  ∀ x ∈ V, ‖x‖ ≤ D * ‖H x‖ + |⟪w,x⟫| + |⟪iw,x⟫|

variable [FiniteDimensional ℝ E] {F : Submodule ℝ E} {n m : ℕ}

theorem projection {L : Sector F n m} {x : E} (hx : x ∈ L.space) :
    F.starProjection x = ⟪L.w,x⟫ • L.w + ⟪L.iw,x⟫ • L.iw := by
  obtain ⟨r, t, h⟩ := L.unique (L.number _ hx) (F.starProjection_apply_mem _)
  have h₁ : ⟪L.w,x⟫ = r := by
    calc
      _ = ⟪L.w,F.starProjection x⟫ := by
        rw [← F.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr L.ground]
      _ = r := by
        rw [h, inner_add_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq, L.ortho, L.unit]
        ring
  have h₂ : ⟪L.iw,x⟫ = t := by
    calc
      _ = ⟪L.iw,F.starProjection x⟫ := by
        rw [← F.inner_starProjection_left_eq_right,
          Submodule.starProjection_eq_self_iff.mpr (L.complex_closed L.ground)]
      _ = t := by
        rw [h, inner_add_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq, real_inner_comm L.w L.iw, L.ortho, L.iunit]
        ring
  rw [h₁, h₂, h]

/-- Convert the form estimate to the inverse bound without spectral calculus. -/
theorem inverse_of_gap {L : Sector F n m} {H : E →L[ℝ] E} {D : ℝ}
    (hD : 0 ≤ D) (hgap : ∀ x ∈ L.space, defect F x ^ 2 ≤ D * ⟪x,H x⟫)
    (hker : ∀ x ∈ F, H x = 0) : InverseBound L.space H L.w L.iw D := by
  intro x hx
  let y := x - F.starProjection x
  have hy : y ∈ L.space := L.space.sub_mem hx (L.number x hx)
  have hHy : H y = H x := by
    unfold y
    rw [map_sub, hker _ (F.starProjection_apply_mem x), sub_zero]
  have hgap' := hgap y hy
  rw [defect, F.starProjection_apply_eq_zero_iff.mpr (F.sub_starProjection_mem_orthogonal x),
    sub_zero, hHy] at hgap'
  have hb : ‖y‖ ≤ D * ‖H x‖ := by
    by_cases hz : y = 0
    · rw [hz, norm_zero]; exact mul_nonneg hD (norm_nonneg _)
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hz)
    calc
      _ = ‖y‖^2 := (sq _).symm
      _ ≤ _ := hgap'
      _ ≤ D * (‖y‖ * ‖H x‖) := mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hD
      _ = _ := by ring
  have hp : ‖F.starProjection x‖ ≤ |⟪L.w,x⟫| + |⟪L.iw,x⟫| := by
    rw [projection hx]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, L.unit, L.iunit,
      mul_one, mul_one]
  rw [add_assoc]
  exact (norm_le_norm_sub_add x (F.starProjection x)).trans (add_le_add hb hp)

variable {α β : Type*} [Fintype α] [Zero α] [Fintype β] [Zero β]
  {s : Scale} {K : ℝ} {L : Lab E α β n m K}

def cost (K : ℝ) (m : ℕ) := 25 * Electronic.cost K m ^ 2

theorem cost_nn (K : ℝ) (m : ℕ) : 0 ≤ cost K m := by unfold cost; positivity

theorem inverse_from_lab (loc : L.Locality s) {H : E →L[ℝ] E}
    (realizes : ∀ x, ⟪x,H x⟫ = L.M.energy Finset.univ x)
    (ker : ∀ x, L.M.energy Finset.univ x = 0 → H x = 0) :
    InverseBound L.sector.space H L.sector.w L.sector.iw (cost K m) := by
  apply inverse_of_gap (L := L.sector) (cost_nn _ _)
  · intro x _
    rw [realizes]
    simpa [cost] using L.M.gap loc.mixed' x
  · exact fun x hx ↦ ker x ((L.M.energy_zero_iff _ _).mpr hx)

end Laughlin.Dynamics
