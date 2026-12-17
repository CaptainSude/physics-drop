import Laughlin.FlatLeakage
import Laughlin.Adiabatic

/-!
# Adiabatic motion from a low energy estimate

The proof will average the actual solution over short windows in
rescaled time. The space may be infinite-dimensional. No reduced
inverse or regularity of the whole ground space is required.
-/
noncomputable section
namespace Laughlin.Droplet.Drive
open MeasureTheory Filter Real Set
open scoped Topology RealInnerProductSpace ComplexConjugate
attribute [local instance] InnerProductSpace.complexToReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {H : ℝ → E →L[ℂ] E} {w v u : ℝ → E} {T L M b ε a t z : ℝ}

theorem distance {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ℝ → F} (h : a ≤ z)
    (hd : ∀ t ∈ Icc a z, HasDerivAt f (g t) t)
    (hb : ∀ t ∈ Icc a z, ‖g t‖ ≤ b) :
    ‖f z - f a‖ ≤ b*(z-a) := by
  have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ (hd t ht).hasDerivWithinAt) hb (convex_Icc _ _)
    (left_mem_Icc.mpr h) (right_mem_Icc.mpr h)
  rwa [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h)] at he

theorem same (x y : E) : ⟪Complex.I • x,Complex.I • y⟫ = ⟪x,y⟫ := by
  rw [real_inner_eq_re_inner ℂ,real_inner_eq_re_inner ℂ,inner_smul_left,inner_smul_right,
    Complex.conj_I,← mul_assoc,neg_mul,Complex.I_mul_I,neg_neg,one_mul]

theorem skew (x y : E) : ⟪Complex.I • x,y⟫ = -⟪x,Complex.I • y⟫ := by
  rw [← same x (Complex.I • y),smul_smul Complex.I Complex.I,Complex.I_mul_I,neg_one_smul,
    inner_neg_right,neg_neg]

structure Track (H : ℝ → E →L[ℂ] E) (w v : ℝ → E) (L M b ε : ℝ) : Prop where
  self : ∀ t x y, ⟪x,H t y⟫ = ⟪H t x,y⟫
  unit : ∀ t, ‖w t‖ = 1
  zero : ∀ t, H t (w t) = 0
  derivative : ∀ t, HasDerivAt w (v t) t
  bound : ∀ t y, |⟪v t,y⟫| ≤ ε * ‖y‖ + b * √⟪y,H t y⟫
  change : ∀ a t x y, |⟪x,H a y⟫ - ⟪x,H t y⟫| ≤ L * |t-a| * ‖x‖ * ‖y‖
  smooth : ∀ a t, ‖v t - v a‖ ≤ M * |t-a|
  pos : 0 ≤ L ∧ 0 ≤ M ∧ 0 ≤ b ∧ 0 ≤ ε

structure Solution (H : ℝ → E →L[ℂ] E) (w u : ℝ → E) (T : ℝ) : Prop where
  pos : 0 < T
  init : u 0 = w 0
  continuous : Continuous u
  ode : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt u (-(T • (Complex.I • H t (u t)))) t

variable (A : Track H w v L M b ε) (S : Solution H w u T)
include A S

theorem norm (ht : t ∈ Icc (0:ℝ) 1) : ‖u t‖ = 1 := by
  have hq : ‖⟪u t,u t⟫ - ⟪u 0,u 0⟫‖ ≤ 0*(t-0) := by
    refine distance (f := fun z ↦ ⟪u z,u z⟫) (g := fun _ ↦ 0) ht.1 ?_ (by simp)
    intro x hx
    have hd := S.ode x ⟨hx.1,hx.2.trans ht.2⟩
    have he : ⟪u x,Complex.I • H x (u x)⟫ = -⟪Complex.I • H x (u x),u x⟫ := by
      rw [skew,neg_neg,← map_smul,A.self]
    have h := Dynamics.inner_deriv hd hd
    simp only [inner_neg_right,inner_neg_left,real_inner_smul_right,real_inner_smul_left,
      he,mul_neg,neg_neg,add_neg_cancel] at h
    exact h
  rw [zero_mul,S.init,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,A.unit] at hq
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (sub_eq_zero.mp (norm_le_zero_iff.mp hq))

end Laughlin.Droplet.Drive
