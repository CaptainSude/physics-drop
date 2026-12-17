import Laughlin.DrivePicard

/-! # Norm conservation, uniqueness, and removal of the cutoff -/
noncomputable section
namespace Laughlin.Dynamics.Unitary
open MeasureTheory Set Filter
open scoped RealInnerProductSpace NNReal Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X : ℝ → E →L[ℝ] E} {x y : E} {t K : ℝ}

theorem conserve {u v : ℝ → E} (hu : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt u (v s) s)
    (hh : ∀ s ∈ Icc (0:ℝ) 1, ⟪u s,v s⟫ = 0) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖u t‖ = ‖u 0‖ := by
  have hi (s) (hs : s ∈ Icc (0:ℝ) 1) :
      HasDerivWithinAt (fun a ↦ ⟪u a,u a⟫) 0 (Icc (0:ℝ) 1) s := by
    have h := (hu s hs).inner ℝ (hu s hs)
    rw [real_inner_comm (u s),hh s hs,zero_add] at h
    exact h.hasDerivWithinAt
  have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := fun _ ↦ (0:ℝ))
    hi (C := 0) (by simp) (convex_Icc _ _) (left_mem_Icc.mpr zero_le_one) ht
  rw [zero_mul,norm_le_zero_iff,sub_eq_zero,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq] at he
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

variable (skew : ∀ t x, ⟪x, X t x⟫ = 0)
include skew

theorem solve [CompleteSpace E] (hX : Continuous X) (hx : ‖x‖ = 1) :
    ∃ u : ℝ → E, u 0 = x ∧ ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt u (X t (u t)) t := by
  obtain ⟨u,hu,hd⟩ := picard hX x
  have hn (t) (_ : t ∈ Icc (0:ℝ) 1) : ⟪u t, X t (saturate (u t))⟫ = 0 := by
    rw [saturate,map_smul,real_inner_smul_right,skew,mul_zero]
  refine ⟨u,hu,fun t ht ↦ ?_⟩
  have he : ‖u t‖ = 1 := by rw [conserve hd hn ht,hu,hx]
  simpa only [fixed he] using hd t ht

theorem unique {u v : ℝ → E} (hu : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt u (X t (u t)) t)
    (hv : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt v (X t (v t)) t)
    (he : u 0 = v 0) (ht : t ∈ Icc (0:ℝ) 1) : u t = v t := by
  have hd (s) (hs : s ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun r ↦ u r - v r) (X s (u s - v s)) s := by
    rw [map_sub]
    exact (hu s hs).sub (hv s hs)
  have h := conserve hd (fun s _ ↦ skew s _) ht
  rw [he,sub_self,norm_zero,norm_eq_zero,sub_eq_zero] at h
  exact h

end Laughlin.Dynamics.Unitary
