import Laughlin.DynamicalGap

/-!
# Differentiating the ground state equation

Smoothness of the isolated line and its reduced resolvent is standard Kato
perturbation theory. We assume their differentiability, not derivative norm
bounds. The reduced resolvent is represented only by the vector h satisfying
Hh = w' and orthogonal to the kernel.
-/

noncomputable section
open scoped RealInnerProductSpace
open Set
namespace Laughlin.Dynamics
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem inner_deriv {f g : ℝ → E} {u v : E} {t : ℝ} (hf : HasDerivAt f u t)
    (hg : HasDerivAt g v t) :
    HasDerivAt (fun x ↦ ⟪f x, g x⟫) (⟪f t,v⟫ + ⟪u,g t⟫) t :=
  ContinuousLinearMap.hasDerivAt_of_bilinear (B := innerSL ℝ) hf hg

theorem deriv_ortho {f g : ℝ → E} {u v : E} {t : ℝ} (hf : HasDerivAt f u t)
    (hg : HasDerivAt g v t) (hz : ∀ x, ⟪f x,g x⟫ = 0) :
    |⟪f t,v⟫| ≤ ‖u‖ * ‖g t‖ := by
  have h := inner_deriv hf hg
  rw [show (fun x ↦ ⟪f x, g x⟫) = fun _ ↦ (0:ℝ) from funext hz] at h
  rw [add_eq_zero_iff_eq_neg.mp (h.unique (hasDerivAt_const t _)), abs_neg]
  exact abs_real_inner_le_norm _ _

/-- The Hamiltonian and parallel state are defined on a smooth extension of
the paths. Only the interval [0,1] enters the bounds. J is multiplication by i. -/
structure Motion (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  V : Submodule ℝ E
  J : E →L[ℝ] E
  iso : ∀ x, ‖J x‖ = ‖x‖
  square : ∀ x, J (J x) = -x
  H : ℝ → E →L[ℝ] E
  dH : ℝ → E →L[ℝ] E
  ddH : ℝ → E →L[ℝ] E
  comm : ∀ t x, H t (J x) = J (H t x)
  skew : ∀ t x, ⟪x, J (H t x)⟫ = 0
  w : ℝ → E
  dw : ℝ → E
  ddw : ℝ → E
  h : ℝ → E
  dh : ℝ → E
  d₁ : ∀ t, HasDerivAt H (dH t) t
  d₂ : ∀ t, HasDerivAt dH (ddH t) t
  d₃ : ∀ t, HasDerivAt w (dw t) t
  d₄ : ∀ t, HasDerivAt dw (ddw t) t
  d₅ : ∀ t, HasDerivAt h (dh t) t
  ground : ∀ t, H t (w t) = 0
  reduced : ∀ t, H t (h t) = dw t
  unit : ∀ t, ‖w t‖ = 1
  parallel : ∀ t, ⟪w t,dw t⟫ = 0
  parallelI : ∀ t, ⟪J (w t),dw t⟫ = 0
  perp : ∀ t, ⟪w t,h t⟫ = 0
  perpI : ∀ t, ⟪J (w t),h t⟫ = 0
  mem : ∀ t, dw t ∈ V ∧ ddw t ∈ V ∧ h t ∈ V ∧ dh t ∈ V

namespace Motion
variable (A : Motion E)

theorem first (t : ℝ) : A.dH t (A.w t) + A.H t (A.dw t) = 0 := by
  have h := (A.d₁ t).clm_apply (A.d₃ t)
  rw [show (fun x ↦ A.H x (A.w x)) = fun _ ↦ 0 from funext A.ground] at h
  exact h.unique (hasDerivAt_const _ _)

theorem second (t : ℝ) : A.ddH t (A.w t) + A.dH t (A.dw t) +
    (A.dH t (A.dw t) + A.H t (A.ddw t)) = 0 := by
  have h := ((A.d₂ t).clm_apply (A.d₃ t)).add ((A.d₁ t).clm_apply (A.d₄ t))
  rw [show ((fun x ↦ A.dH x (A.w x)) + (fun x ↦ A.H x (A.dw x))) = fun _ ↦ 0 from funext A.first] at h
  exact h.unique (hasDerivAt_const _ _)

theorem reduced_deriv (t : ℝ) : A.dH t (A.h t) + A.H t (A.dh t) = A.ddw t := by
  have h := (A.d₁ t).clm_apply (A.d₅ t)
  rw [show (fun x ↦ A.H x (A.h x)) = A.dw from funext A.reduced] at h
  exact h.unique (A.d₄ t)

/-- M and L control the first and second derivatives. -/
structure Bounds (D M L : ℝ) : Prop where
  inv : ∀ t ∈ Icc (0:ℝ) 1, InverseBound A.V (A.H t) (A.w t) (A.J (A.w t)) D
  first : ∀ t ∈ Icc (0:ℝ) 1, ‖A.dH t‖ ≤ M
  second : ∀ t ∈ Icc (0:ℝ) 1, ‖A.ddH t‖ ≤ L
  gap : 0 ≤ D
  speed : 0 ≤ M
  accel : 0 ≤ L

namespace Bounds
variable {A : Motion E} {D M L t : ℝ} (b : A.Bounds D M L)
include b

theorem dw (ht : t ∈ Icc (0:ℝ) 1) : ‖A.dw t‖ ≤ D * M := by
  have h := b.inv t ht _ (A.mem t).1
  rw [A.parallel, A.parallelI, abs_zero, add_zero, add_zero,
    eq_neg_of_add_eq_zero_right (A.first t), norm_neg] at h
  have he := (A.dH t).le_of_opNorm_le (b.first _ ht) (A.w t)
  rw [A.unit, mul_one] at he
  exact h.trans (mul_le_mul_of_nonneg_left he b.gap)

theorem h (ht : t ∈ Icc (0:ℝ) 1) : ‖A.h t‖ ≤ D^2 * M := by
  have h := b.inv t ht _ (A.mem t).2.2.1
  rw [A.perp, A.perpI, abs_zero, add_zero, add_zero, A.reduced] at h
  exact (h.trans (mul_le_mul_of_nonneg_left (b.dw ht) b.gap)).trans_eq (by ring)

theorem second_image (ht : t ∈ Icc (0:ℝ) 1) :
    ‖A.H t (A.ddw t)‖ ≤ L + 2*M*(D*M) := by
  have he := (A.ddH t).le_of_opNorm_le (b.second _ ht) (A.w t)
  rw [A.unit, mul_one] at he
  have hx := ((A.dH t).le_of_opNorm_le (b.first _ ht) (A.dw t)).trans
    (mul_le_mul_of_nonneg_left (b.dw ht) b.speed)
  have hz := A.second t
  rw [← add_assoc] at hz
  rw [eq_neg_of_add_eq_zero_right hz, norm_neg]
  exact (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add he hx)) hx).trans_eq (by ring))

theorem normal_part {g : ℝ → E} {v : E} (ht : t ∈ Icc (0:ℝ) 1)
    (hg : HasDerivAt g v t) (hv : v ∈ A.V)
    (hr : ∀ x, ⟪A.w x,g x⟫ = 0) (hi : ∀ x, ⟪A.J (A.w x),g x⟫ = 0) :
    ‖v‖ ≤ D * ‖A.H t v‖ + 2 * (D*M) * ‖g t‖ := by
  have h₁ := deriv_ortho (A.d₃ t) hg hr
  have h₂ := deriv_ortho (A.J.hasFDerivAt.comp_hasDerivAt t (A.d₃ t)) hg hi
  rw [A.iso] at h₂
  have hx := mul_le_mul_of_nonneg_right (b.dw ht) (norm_nonneg (g t))
  have h := b.inv t ht v hv
  change |⟪A.J (A.w t),v⟫| ≤ _ at h₂
  linarith only [h₁, h₂, hx, h]

theorem ddw (ht : t ∈ Icc (0:ℝ) 1) : ‖A.ddw t‖ ≤ D*L + 4*D^2*M^2 := by
  have hp := b.normal_part ht (A.d₄ t) (A.mem t).2.1 A.parallel A.parallelI
  have h₁ := mul_le_mul_of_nonneg_left (b.second_image ht) b.gap
  have h₂ := mul_le_mul_of_nonneg_left (b.dw ht)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (mul_nonneg b.gap b.speed))
  linarith only [hp, h₁, h₂]

theorem dh (ht : t ∈ Icc (0:ℝ) 1) : ‖A.dh t‖ ≤ D^2*L + 7*D^3*M^2 := by
  have hp := b.normal_part ht (A.d₅ t) (A.mem t).2.2.2 A.perp A.perpI
  have he : A.H t (A.dh t) = A.ddw t - A.dH t (A.h t) := by
    rw [← A.reduced_deriv t]; abel
  have hx := ((A.dH t).le_of_opNorm_le (b.first _ ht) (A.h t)).trans
    (mul_le_mul_of_nonneg_left (b.h ht) b.speed)
  have h₁ := mul_le_mul_of_nonneg_left
    ((norm_sub_le _ _).trans (add_le_add (b.ddw ht) hx)) b.gap
  have h₂ := mul_le_mul_of_nonneg_left (b.h ht)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (mul_nonneg b.gap b.speed))
  rw [he] at hp
  linarith only [hp, h₁, h₂]

end Bounds
end Motion
end Laughlin.Dynamics
