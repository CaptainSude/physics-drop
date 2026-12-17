import Laughlin.TimeAverage
import Laughlin.DriveConservation

/-! # A continuous representative without changing either endpoint derivative -/
noncomputable section
namespace Laughlin.Droplet.Drive
open MeasureTheory Filter Real Set
open scoped Topology RealInnerProductSpace ComplexConjugate NNReal
attribute [local instance] InnerProductSpace.complexToReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {H : ℝ → E →L[ℂ] E} {w v u : ℝ → E} {T L M b ε a t z : ℝ}
variable [CompleteSpace E]

theorem extend {X : ℝ → E →L[ℝ] E} (h : Continuous X)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt u (X t (u t)) t) :
    ∃ v : ℝ → E, v 0 = u 0 ∧ Continuous v ∧
      ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt v (X t (v t)) t := by
  let c (t : ℝ) := max 0 (min t 1)
  have hc : Continuous c := by unfold c; fun_prop
  have hr (t : ℝ) : c t ∈ Icc (0:ℝ) 1 :=
    ⟨le_max_left _ _,max_le zero_le_one (min_le_right ..)⟩
  have hu : ContinuousOn u (Icc (0:ℝ) 1) := fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt
  let g t := X t (u (c t))
  have hg : Continuous g := h.clm_apply (hu.comp_continuous hc hr)
  have he (t) (ht : t ∈ Icc (0:ℝ) 1) : g t = X t (u t) := by
    rw [show g t = X t (u (c t)) from rfl,show c t = t from
      (congrArg (max 0) (min_eq_left ht.2)).trans (max_eq_right ht.1)]
  let v t := primitive g 0 t + u 0
  have hf (t) : HasDerivAt v (g t) t := (derivative hg 0 t).add_const _
  refine ⟨v,by simp [v],continuous_iff_continuousAt.mpr (fun t ↦ (hf _).continuousAt),
    fun t ht ↦ ?_⟩
  have hs (r) (hr : r ∈ uIcc (0:ℝ) t) : HasDerivAt u (g r) r := by
    rw [uIcc_of_le ht.1] at hr
    have hr' : r ∈ Icc (0:ℝ) 1 := ⟨hr.1,hr.2.trans ht.2⟩
    rw [he r hr']
    exact hd _ hr'
  have hv : v t = u t := by
    rw [show v t = primitive g 0 t + u 0 from rfl,primitive,intervalIntegral.integral_eq_sub_of_hasDerivAt hs
      (hg.intervalIntegrable _ _),sub_add_cancel]
  rw [hv,← he t ht]
  exact hf _

end Laughlin.Droplet.Drive
