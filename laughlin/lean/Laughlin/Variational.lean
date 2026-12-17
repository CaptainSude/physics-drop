import Laughlin.Hilbert

/-! # Resolvents and variational tests on a form core -/
noncomputable section
namespace Laughlin.Forms
open scoped RealInnerProductSpace

variable {H L α β : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L]

def score (h x : H) (E : ℝ) := 2*⟪h,x⟫ - ‖x‖^2 - E

def Symmetric (R : H →L[ℝ] H) := ∀ x y, ⟪x,R y⟫ = ⟪R x,y⟫

/-- Standard variational characterization of (1+A)⁻¹, for A given
by a nonnegative closed form with the indicated core. -/
structure Form (H α : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  good : α → Prop
  state : α → H
  energy : α → ℝ
  nonnegative : ∀ a, good a → 0 ≤ energy a
  R : H →L[ℝ] H
  sym : Symmetric R
  positive : ∀ h, 0 ≤ ⟪h,R h⟫
  test : ∀ h a, good a → score h (state a) (energy a) ≤ ⟪h,R h⟫
  supremum : ∀ h C, (∀ a, good a → score h (state a) (energy a) ≤ C) → ⟪h,R h⟫ ≤ C

theorem useful {h x : H} {E : ℝ} (hE : 0 ≤ E) (hu : 0 ≤ score h x E) :
    E ≤ ‖h‖^2 ∧ ‖x‖ ≤ 2*‖h‖ := by
  have hb := real_inner_le_norm h x
  unfold score at hu
  constructor
  · linarith only [hu,hb,sq_nonneg (‖h‖-‖x‖)]
  by_contra! hc
  have hp := (mul_lt_mul_of_pos_right hc
    (show 0 < ‖x‖ from (mul_nonneg (by norm_num) (norm_nonneg _)).trans_lt hc))
  linarith

theorem Form.variational_bound (P : Form H α) (h) : ⟪h,P.R h⟫ ≤ ‖h‖^2 := by
  apply P.supremum
  intro a ha
  unfold score
  linarith only [P.nonnegative a ha,real_inner_le_norm h (P.state a),sq_nonneg (‖h‖-‖P.state a‖)]

/-- Polarization, in the underlying real Hilbert space. -/
theorem norm_by_quadratic {R : H →L[ℝ] H} (hs : Symmetric R)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ x, |⟪x,R x⟫| ≤ c*‖x‖^2) : ‖R‖ ≤ c := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hc
  intro x hx
  by_cases hz : R x = 0
  · simpa [hz] using hc
  let y := ‖R x‖⁻¹ • R x
  have hp := norm_pos_iff.mpr hz
  have hy : ‖y‖ = 1 := by
    unfold y; rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ hp.ne']
  have he : ⟪R x,y⟫ = ‖R x‖ := by
    unfold y; rw [real_inner_smul_right,real_inner_self_eq_norm_sq]; field_simp
  have h₁ := (abs_le.mp (h (x+y))).2
  have h₂ := (abs_le.mp (h (x-y))).1
  rw [map_add,inner_add_left,inner_add_right,inner_add_right,hs x y,real_inner_comm (R x) y,
    he,norm_add_sq_real,hx,hy] at h₁
  rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,hs x y,real_inner_comm (R x) y,
    he,norm_sub_sq_real,hx,hy] at h₂
  linarith only [h₁,h₂]

/-- Isometric identification of a scalar space with a closed subspace,
with the adjoint supplied explicitly. -/
structure Identification (L H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L] where
  up : L →ₗᵢ[ℝ] H
  down : H →L[ℝ] L
  adj : ∀ h x, ⟪h,up x⟫ = ⟪down h,x⟫

namespace Identification
variable (J : Identification L H)

def push (R : L →L[ℝ] L) := J.up.toContinuousLinearMap.comp (R.comp J.down)

theorem push_apply (R : L →L[ℝ] L) (x) : J.push R x = J.up (R (J.down x)) := rfl

theorem bound (x) : ‖J.down x‖ ≤ ‖x‖ := by
  by_cases h : J.down x = 0
  · simp [h]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr h)
  rw [← real_inner_self_eq_norm_mul_norm,← J.adj]
  exact (real_inner_le_norm ..).trans_eq (by rw [J.up.norm_map])

theorem push_bound (R : L →L[ℝ] L) : ‖J.push R‖ ≤ ‖R‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  rw [push_apply,J.up.norm_map]
  exact (R.le_opNorm _).trans (mul_le_mul_of_nonneg_left (J.bound _) (norm_nonneg _))

theorem push_sub (R S : L →L[ℝ] L) : J.push (R-S) = J.push R - J.push S := by
  ext h; simp [push_apply]

theorem push_sym {R : L →L[ℝ] L} (h : Symmetric R) : Symmetric (J.push R) := by
  intro x y
  rw [push_apply,push_apply,J.adj,h,real_inner_comm y (J.up _),J.adj,real_inner_comm]

theorem transfer (h) (x) (a) : score h (J.up x) a = score (J.down h) x a := by
  rw [score,score,J.adj,J.up.norm_map]

end Identification

theorem sym_sub {R T : H →L[ℝ] H} (h : Symmetric R) (g : Symmetric T) : Symmetric (R-T) := by
  intro x y; simp only [ContinuousLinearMap.sub_apply,inner_sub_left,inner_sub_right,h x y,g x y]

end Laughlin.Forms

