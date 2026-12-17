import Laughlin.BargmannTurn

/-! # Transport of inner products under a change of angle -/
noncomputable section
namespace Laughlin.Bargmann
open Finset Real Rim Droplet Chart Filter
open scoped ComplexConjugate Topology InnerProductSpace
variable {n k j q N : ℕ} {s t : ℝ}
open Braid
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

theorem cancel {a : ℂ} (h : ‖a‖ = 1) (x y : F) :
    inner ℂ (a • x) (a • y) = inner ℂ x y := by
  rw [inner_smul_left,inner_smul_right,← mul_assoc,← Complex.normSq_eq_conj_mul_self,
    ← Complex.sq_norm,h,one_pow,Complex.ofReal_one,one_mul]

theorem transfer (t : ℝ) (v w : Rim.Index n → F)
    (h : ∀ e f, inner ℂ (twist t e • v e) (twist t f • v f) = inner ℂ (w e) (w f))
    (x y : exterior n) :
    inner ℂ (Finsupp.linearCombination ℂ v (turn n t x).val)
      (Finsupp.linearCombination ℂ v (turn n t y).val) =
    inner ℂ (Finsupp.linearCombination ℂ w x.val)
      (Finsupp.linearCombination ℂ w y.val) := by
  change inner ℂ (Finsupp.linearCombination ℂ v (shift n t x.val))
    (Finsupp.linearCombination ℂ v (shift n t y.val)) = _
  rw [← page_raw x,← page_raw y,shifted,shifted,form,form]
  simp only [h]

theorem rotation_bound (t : ℝ) (x : exterior n) :
    ‖insert n (turn n t x)‖ = ‖insert n x‖ := by
  apply (sq_eq_sq₀ (_root_.norm_nonneg _) (_root_.norm_nonneg _)).mp
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),← inner_self_eq_norm_sq (𝕜 := ℂ),
    inner_insert,inner_insert]
  apply congrArg
  refine transfer t atom atom ?_ x x
  intro e f
  by_cases h : e = f
  · subst f
    exact cancel (phase_norm _) _ _
  simp only [inner_smul_left,inner_smul_right,atom_inner,Droplet.metric,h,↓reduceIte,
    Complex.ofReal_zero,mul_zero]

theorem inverse (x : exterior n) (t : ℝ) :
    insert n (turn n (-t) (turn n t x)) = insert n x := by
  apply same
  funext z
  change poly n (shift n (-t) (turn n t x).val) z = _
  rw [turn_value]
  change _ * poly n (shift n t x.val) _ = _
  rw [turn_value,smul_smul,← phase_add,← mul_assoc,character,character,← phase_add]
  ring_nf
  simp

end Laughlin.Bargmann
