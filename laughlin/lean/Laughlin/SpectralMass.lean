import Laughlin.Exponential
import Laughlin.Microscope

/-! # Scalar spectral measures of a pair of vectors -/
noncomputable section
namespace Laughlin.Resolution
open Finset Real
open scoped RealInnerProductSpace Classical

variable {E α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α]
  {H : E → ℝ} {F : Submodule ℝ E} (S : Resolution α H F)
  {g : ℝ} {w : E}

def excited (α : Type*) [Fintype α] [Zero α] := (univ : Finset α).erase 0

theorem excited_gap (gap : S.band g) : ∀ i ∈ excited α, g ≤ S.ω i :=
  fun i hi ↦ gap i (mem_erase.mp hi).1

def atom (x y : E) (i : α) := ⟪x,S.P i y⟫

theorem atom_sym (x y : E) (i) : S.atom x y i = S.atom y x i := by
  rw [atom,atom,← S.sym,real_inner_comm]

theorem atom_pair (x y : E) (i) : S.atom x y i = ⟪S.P i x, S.P i y⟫ := by
  rw [atom,S.sym,S.compose,if_pos rfl]

theorem squares (x : E) : ∑ i, ‖S.P i x‖^2 = ‖x‖^2 := by
  simp_rw [← real_inner_self_eq_norm_sq,← S.atom_pair,atom,← inner_sum,S.complete]

theorem mass (x y : E) : ∑ i, |S.atom x y i| ≤ ‖x‖*‖y‖ := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt univ (fun i ↦ ‖S.P i x‖) (fun i ↦ ‖S.P i y‖)
  rw [S.squares,S.squares,sqrt_sq (norm_nonneg _),sqrt_sq (norm_nonneg _)] at h
  refine le_trans (sum_le_sum ?_) h
  intro i _
  rw [S.atom_pair]
  exact abs_real_inner_le_norm ..

theorem mass_off (x y : E) : ∑ i ∈ excited α, |S.atom x y i| ≤ ‖x‖*‖y‖ :=
  (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ abs_nonneg _)).trans (S.mass x y)

theorem first_moment (x y : E) :
    ∑ i ∈ excited α, |S.atom x y i| * S.ω i ≤ ‖x‖*‖S.generator y‖ := by
  apply le_trans _ (S.mass_off x (S.generator y))
  apply sum_le_sum
  intro i _
  rw [atom,atom,S.generator_project,real_inner_smul_right,abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)

def up (t : ℝ) := if 0 < t then t⁻¹ else 0

theorem up_pos {t : ℝ} (h : 0 < t) : up t * t = 1 := by
  rw [up,if_pos h,inv_mul_cancel₀ h.ne']

theorem up_neg {t : ℝ} (h : 0 < t) : up (-t) = 0 := if_neg (by linarith)

variable (hw : w ∈ F) (A B : E →ₗ[ℝ] E)
  (ha : ∀ x, ⟪w,A x⟫ = ⟪A w,x⟫)
include hw ha

theorem response_matrix (hb : ∀ x, ⟪w,B x⟫ = ⟪B w,x⟫) :
    ⟪w,A (S.transfer (·⁻¹) B w) - S.transfer (·⁻¹) B (A w)⟫ =
      2 * ∑ i ∈ excited α, S.atom (A w) (B w) i / S.ω i := by
  rw [inner_sub_right,S.row _ B hw,S.column _ B hw,ha,inner_sum,excited,sum_erase_eq_sub
    (f := fun i ↦ S.atom (A w) (B w) i / S.ω i) (mem_univ (0:α)),S.atZero,div_zero,sub_zero,
    Finset.mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [hb,real_inner_smul_right,inv_neg,← S.sym i (B w),real_inner_comm (A w),atom]
  ring

theorem connected_matrix (hg : 0 < g) (gap : S.band g)
    (hl : F.starProjection (B w) = ⟪w,B w⟫ • w) :
    ⟪w,A (S.transfer up (S.deriv B) w) - S.transfer up (S.deriv B) (A w)⟫ =
      ∑ i ∈ excited α, S.atom (A w) (B w) i := by
  rw [S.connected gap hw A B hl (fun t ht ↦ up_pos (hg.trans_le ht))
    (fun t ht ↦ up_neg (hg.trans_le ht)),excited,sum_erase_eq_sub (mem_univ (0:α))]
  simp only [atom,S.ground,hl,← inner_sum,S.complete,real_inner_smul_right,ha]
  ring

end Laughlin.Resolution
