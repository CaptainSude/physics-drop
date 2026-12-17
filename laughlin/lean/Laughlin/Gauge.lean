import Laughlin.Adiabatic
import Laughlin.Exchange

/-!
# Parallel transport, a single-valued frame, and complex return amplitudes

The two-dimensional real presentation retains the imaginary part of the
amplitude. We verify the sign of the parallel transport equation.
-/

noncomputable section
open scoped RealInnerProductSpace
open MeasureTheory Set Complex
namespace Laughlin.Dynamics
open Braid

theorem scalar_transport {f : ℝ → ℂ} {b : ℝ → ℝ} (hb : Continuous b)
    (h0 : f 0 = 1) (hf : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f ((b t:ℂ) * I * f t) t) :
    f 1 = phase (angle b) := by
  let F := fun t ↦ ∫ s in (0:ℝ)..t, b s
  let g := fun t ↦ phase (F t)
  have dg : ∀ t, HasDerivAt g (g t * ((b t:ℂ) * I)) t := by
    intro t
    have hF : HasDerivAt F (b t) t := intervalIntegral.integral_hasDerivAt_right
      (hb.intervalIntegrable _ _) (hb.stronglyMeasurableAtFilter _ _) hb.continuousAt
    exact (hF.ofReal_comp.mul_const I).cexp
  have hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt (f / g) (0:ℂ) (Icc 0 1) t := by
    intro t ht
    have hn : g t ≠ 0 := Complex.exp_ne_zero _
    have h := (hf t ht).div (dg t) hn
    convert h.hasDerivWithinAt using 1
    ring
  have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := fun _ ↦ (0:ℂ))
    hd (C := 0) (by simp) (convex_Icc _ _) (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one)
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero, Pi.div_apply, Pi.div_apply,
    h0, show g 0 = 1 by simp [g, F], div_one] at he
  exact (div_eq_one_iff_eq (show g 1 ≠ 0 from Complex.exp_ne_zero _)).mp he

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Complex overlap with the reference vector a, using ia = i a. -/
def overlap (a ia x : E) : ℂ := (⟪a,x⟫:ℂ) + (⟪ia,x⟫:ℂ) * I

theorem overlap_le {a ia : E} (ha : ‖a‖ = 1) (hi : ‖ia‖ = 1) (horth : ⟪a,ia⟫ = 0)
    (x : E) : ‖overlap a ia x‖ ≤ ‖x‖ := by
  let r := ⟪a,x⟫
  let t := ⟪ia,x⟫
  have h := sq_nonneg ‖r • a + t • ia - x‖
  rw [norm_sub_sq_real, norm_add_sq_real, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, horth,
    norm_smul, norm_smul, ha, hi, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs] at h
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [Complex.sq_norm, overlap, ← Complex.mk_eq_add_mul_I, normSq_apply]
  unfold r t at h
  dsimp
  linarith only [h]

theorem overlap_sub (a ia x y : E) :
    overlap a ia x - overlap a ia y = overlap a ia (x-y) := by
  simp only [overlap, inner_sub_right, Complex.ofReal_sub]
  ring

/-- The frame is the normalized holomorphic section, closed also on the
exchange path since the hole factors are symmetric. -/
structure Frame (A : Motion E) where
  e : ℝ → E
  de : ℝ → E
  derivative : ∀ t, HasDerivAt e (de t) t
  continuous : Continuous de
  unit : ∀ t, ‖e t‖ = 1
  initial : e 0 = A.w 0
  closed : e 1 = e 0
  skewJ : ∀ x y, ⟪A.J x,y⟫ = -⟪x,A.J y⟫

namespace Frame
variable {A : Motion E} (F : Frame A)

def berry (t : ℝ) := -⟪A.J (F.e t),F.de t⟫
def read (t : ℝ) := overlap (F.e t) (A.J (F.e t)) (A.w t)

/-- Coordinates of the chart section in the parallel frame. -/
def a (t : ℝ) := ⟪A.w t,F.e t⟫
def b (t : ℝ) := ⟪A.J (A.w t),F.e t⟫
def InLine (t : ℝ) :=
  F.e t = F.a t • A.w t + F.b t • A.J (A.w t)

theorem cont : Continuous F.berry := by
  have he : Continuous F.e := continuous_iff_continuousAt.mpr fun t ↦
    (F.derivative t).continuousAt
  exact ((A.J.continuous.comp he).inner F.continuous).neg

theorem norm_coords {t : ℝ} (h : F.InLine t) : F.a t ^ 2 + F.b t ^ 2 = 1 := by
  have he := congrArg (fun x ↦ ⟪x,F.e t⟫) h
  dsimp only at he
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, F.unit] at he
  unfold a b at *
  linarith only [he]

theorem unit_tangent (t : ℝ) : ⟪F.e t,F.de t⟫ = 0 := by
  have h := inner_deriv (F.derivative t) (F.derivative t)
  have he : (fun x ↦ ⟪F.e x,F.e x⟫) = fun _ ↦ (1:ℝ) := by
    funext x; rw [real_inner_self_eq_norm_sq, F.unit, one_pow]
  rw [he, real_inner_comm (F.e t) (F.de t)] at h
  linarith only [h.unique (hasDerivAt_const _ _)]

theorem read_eq : F.read = fun t ↦ (F.a t:ℂ) - (F.b t:ℂ)*I := by
  funext t
  unfold read overlap a b
  rw [real_inner_comm (A.w t) (F.e t), F.skewJ, real_inner_comm (A.J (A.w t)) (F.e t),
    ofReal_neg, neg_mul, sub_eq_add_neg]

theorem read_deriv {t : ℝ} (h : F.InLine t) :
    HasDerivAt F.read ((F.berry t:ℂ)*I*F.read t) t := by
  let x := ⟪A.w t,F.de t⟫
  let y := ⟪A.J (A.w t),F.de t⟫
  have hx : HasDerivAt F.a x t := by
    have hd := inner_deriv (A.d₃ t) (F.derivative t)
    have hz : ⟪A.dw t,F.e t⟫ = 0 := by
      rw [real_inner_comm (F.e t), h, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        A.parallel, A.parallelI, mul_zero, mul_zero, add_zero]
    rw [hz, add_zero] at hd
    exact hd
  have hy : HasDerivAt F.b y t := by
    have hd := inner_deriv (A.J.hasFDerivAt.comp_hasDerivAt t (A.d₃ t)) (F.derivative t)
    have hz : ⟪A.J (A.dw t),F.e t⟫ = 0 := by
      rw [F.skewJ, real_inner_comm (A.J (F.e t)), h, map_add, map_smul, map_smul, A.square,
        inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_neg_left, A.parallel,
        A.parallelI]
      ring
    rw [hz, add_zero] at hd
    exact hd
  have h₁ : F.a t * x + F.b t * y = 0 := by
    have he := F.unit_tangent t
    rw [h, inner_add_left, real_inner_smul_left, real_inner_smul_left] at he
    exact he
  have h₂ : F.berry t = F.b t * x - F.a t * y := by
    unfold berry
    rw [h, map_add, map_smul, map_smul, A.square, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, inner_neg_left]
    unfold x y; ring
  have hu := F.norm_coords h
  have xeq : x = F.berry t * F.b t := by
    linear_combination -x * hu + F.a t * h₁ - F.b t * h₂
  have yeq : y = -(F.berry t * F.a t) := by
    linear_combination -y * hu + F.b t * h₁ + F.a t * h₂
  rw [F.read_eq]
  have hd := hx.ofReal_comp.sub (hy.ofReal_comp.mul_const I)
  convert hd using 1
  rw [xeq, yeq, ofReal_mul, ofReal_neg, ofReal_mul]
  linear_combination -(F.berry t:ℂ) * (F.b t:ℂ) * I_sq

include F in
theorem orthogonal (x : E) : ⟪x,A.J x⟫ = 0 := by
  have h := F.skewJ x x
  rw [real_inner_comm x (A.J x)] at h
  linarith

theorem holonomy (h : ∀ t ∈ Icc (0:ℝ) 1, F.InLine t) :
    overlap (A.w 0) (A.J (A.w 0)) (A.w 1) = phase (angle F.berry) := by
  have h0 : F.read 0 = 1 := by
    unfold read overlap
    rw [F.initial, real_inner_self_eq_norm_sq, A.unit, real_inner_comm (A.w 0), F.orthogonal]
    simp
  have he := scalar_transport F.cont h0 (fun t ht ↦ F.read_deriv (h t ht))
  unfold read at he
  rw [F.closed, F.initial] at he
  exact he

end Frame
end Laughlin.Dynamics
