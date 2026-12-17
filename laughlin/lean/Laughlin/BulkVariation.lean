import Laughlin.MovingMass
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # A commutator equation with a source

No positivity or spectral information is needed for the cut generator.
-/
noncomputable section
namespace Laughlin.Bulk
open Transport MeasureTheory Real Finset
open scoped RealInnerProductSpace
variable {E α I X Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α]
  {H : E → ℝ} {F : Submodule ℝ E} {S : Resolution α H F}
  {C c d g r t s v a b : ℝ} {U : Flow S} {O : Orbitals U I X C}
  [MeasurableSpace Y] {ν : Measure Y} {J K A B W : Op E}

open NormedSpace (exp_zero)
variable {M : ℝ} {f f' : ℝ → Op E}

theorem unitary_bound (h : star W = -W) (x : ℝ) :
    ‖NormedSpace.exp ℝ (x • W)‖ ≤ 1 := by
  have he : x • W ∈ skewAdjoint (Op E) := by
    rw [skewAdjoint.mem_iff,star_smul,h,star_trivial,smul_neg]
  rcases subsingleton_or_nontrivial (Op E) with hh|hh
  · rw [Subsingleton.elim (NormedSpace.exp ℝ (x • W)) 0,norm_zero]; exact zero_le_one
  exact (CStarRing.norm_of_mem_unitary
    (NormedSpace.exp_mem_unitary_of_mem_skewAdjoint ℝ he)).le

def moving (W : Op E) (t : ℝ) (f : ℝ → Op E) (s : ℝ) :=
  NormedSpace.exp ℝ ((t-s) • W) * f s * NormedSpace.exp ℝ ((s-t) • W)

theorem moving_at (W : Op E) (t : ℝ) (hf : HasDerivAt f A s) :
    HasDerivAt (moving W t f) (moving W t (fun x ↦ A - minus W (f x)) s) s := by
  have h₁ := (hasDerivAt_exp_smul_const W (t-s)).scomp s ((hasDerivAt_id' s).const_sub t)
  have h₂ := (hasDerivAt_exp_smul_const' W (s-t)).scomp s ((hasDerivAt_id' s).sub_const t)
  refine ((h₁.fun_mul hf).fun_mul h₂).congr_deriv ?_
  simp only [Function.comp_apply,neg_one_smul,one_smul,moving,minus]
  noncomm_ring

theorem variation (hw : star W = -W) (hz : f 0 = 0)
    (hf : ∀ x, HasDerivAt f (f' x) x)
    (hb : ∀ x, |x| ≤ |t| → ‖f' x - minus W (f x)‖ ≤ M) :
    ‖f t‖ ≤ M*|t| := by
  let g x := moving W t (fun y ↦ f' x - minus W (f y)) x
  have hd (x) (_ : x ∈ Set.Icc (-|t|) |t|) :
      HasDerivWithinAt (moving W t f) (g x) (Set.Icc (-|t|) |t|) x :=
    (moving_at W t (hf x)).hasDerivWithinAt
  have he (x) (hx : x ∈ Set.Icc (-|t|) |t|) : ‖g x‖ ≤ M := by
    apply (product_bound (product_bound (unitary_bound hw (t-x)) (hb x (abs_le.mpr hx)))
      (unitary_bound hw (x-t))).trans_eq
    ring
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd he (convex_Icc _ _)
    (abs_le.mp (show |(0:ℝ)| ≤ |t| by simp)) (abs_le.mp (le_refl |t|))
  simpa only [moving,hz,sub_self,zero_smul,NormedSpace.exp_zero,mul_zero,zero_mul,one_mul,mul_one,
    sub_zero,Real.norm_eq_abs] using h

end Laughlin.Bulk

