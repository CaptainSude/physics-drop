import Laughlin.SectionNorm

/-!
# Normalization and sign of the Berry connection

Use the identically vanishing imaginary overlap of the normalized frame
with its unnormalized section. This removes the need to differentiate a
normalizing square root.
-/
noncomputable section
open MeasureTheory Complex Filter
open scoped RealInnerProductSpace Topology
namespace Laughlin.Chart
open Dynamics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : Dynamics.Motion E} (F : Dynamics.Frame A) {t : ℝ} {f : ℝ → E} {x : E}

def Aligned (F : Dynamics.Frame A) (f : ℝ → E) (t : ℝ) :=
  ∀ᶠ r in 𝓝 t, f r = ‖f r‖ • F.e r

theorem angular_derivative (hf : HasDerivAt f x t) (h : Aligned F f t) :
    ⟪A.J (f t),x⟫ = -(‖f t‖^2) * F.berry t := by
  have he := inner_deriv (A.J.hasFDerivAt.comp_hasDerivAt t (F.derivative t)) hf
  have hz : (fun r ↦ ⟪A.J (F.e r),f r⟫) =ᶠ[𝓝 t] fun _ ↦ 0 := by
    filter_upwards [h] with u hu
    rw [hu,real_inner_smul_right,real_inner_comm,F.orthogonal,mul_zero]
  have hh := he.unique ((hasDerivAt_const t 0).congr_of_eventuallyEq hz)
  have ht : f t = ‖f t‖ • F.e t := by unfold Aligned at h; exact h.self_of_nhds
  change ⟪A.J (F.e t),x⟫ + ⟪A.J (F.de t),f t⟫ = 0 at hh
  rw [ht,real_inner_smul_right,F.skewJ (F.de t) (F.e t),real_inner_comm (A.J (F.e t))] at hh
  calc
    _ = ‖f t‖ * ⟪A.J (F.e t),x⟫ := by
      conv => lhs; rw [ht,map_smul,real_inner_smul_left]
    _ = _ := by rw [Dynamics.Frame.berry]; linarith only [congrArg (‖f t‖ * ·) hh]

theorem imaginary_derivative (hf : HasDerivAt f x t) (h : Aligned F f t) (hn : 0 < ‖f t‖^2) :
    -(overlap (f t) (A.J (f t)) x).im / ‖f t‖^2 = F.berry t := by
  rw [overlap,← mk_eq_add_mul_I]
  change -⟪A.J (f t),x⟫ / _ = _
  rw [angular_derivative F hf h,neg_mul,neg_neg,mul_div_cancel_left₀ _ hn.ne']

variable [FiniteDimensional ℝ E] {n m : ℕ}
  (S : Section A.V A.J n m) {z a : ℝ → Config m} {v : Config m} {r : ℝ}

def Section.matrix (S : Section A.V A.J n m) (z : ℝ → Config m) (t : ℝ) :=
  overlap (S.vector (z t)) (A.J (S.vector (z t))) (↑(deriv (S.f ∘ z) t) : E)

include F in
theorem rotated_log (h : velocity z v t) (ha : velocity a (rotate v) r)
    (he : a r = z t) (hn : 0 < ‖S.vector (z t)‖^2) :
    HasDerivAt (fun u ↦ Real.log (‖S.vector (a u)‖^2))
      (2 * (I * S.matrix z t).re / ‖S.vector (z t)‖^2) r := by
  have hd := S.cauchy_riemann h ha he
  have he' := inner_deriv hd hd
  simp only [real_inner_self_eq_norm_sq,he] at he'
  have hh := he'.log (by rw [he]; exact hn.ne')
  refine hh.congr_deriv ?_
  rw [he,Section.matrix,overlap,← mk_eq_add_mul_I,I_mul_re]
  rw [real_inner_comm (A.J _),← two_mul,F.skewJ,real_inner_comm (A.J (S.vector (z t)))]

end Laughlin.Chart
