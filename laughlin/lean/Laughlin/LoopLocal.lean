import Laughlin.LoopCut
import Laughlin.BraidStatistics

/-! # Distinctness and smoothness need only hold during the experiment -/
noncomputable section
namespace Laughlin.Braid
open Chart Filter MeasureTheory Set Real
open scoped Topology ComplexConjugate
variable {m n N : ℕ} {z w : ℝ → Config m} {t r : ℝ}

structure Closed (z : ℝ → Config m) : Prop where
  smooth : ∀ t ∈ Set.Icc (0:ℝ) 1, ContDiffAt ℝ 2 z t
  distinct : ∀ t ∈ Set.Icc (0:ℝ) 1, Function.Injective (z t)
  closed : ∃ e : Equiv.Perm (Fin m), z 1 = z 0 ∘ e

namespace Closed
variable (P : Closed z)
include P

theorem near (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∀ᶠ s in 𝓝 t, ContDiffAt ℝ 2 z s ∧ Function.Injective (z s) := by
  refine ((P.smooth _ ht).eventually (by norm_num)).and ?_
  have hc (i : Fin m) : ContinuousAt (fun s ↦ z s i) t :=
    (continuous_apply i).continuousAt.comp (P.smooth _ ht).continuousAt
  have h : ∀ᶠ s in 𝓝 t, ∀ i j : Fin m, z s i = z s j → i = j := by
    refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ _ ↦ hij
    have hv : z t i - z t j ≠ 0 := sub_ne_zero.mpr (fun he ↦ hij (P.distinct _ ht he))
    filter_upwards [((hc i).sub (hc j)).eventually_ne hv] with s hs
    exact fun he ↦ (hs (sub_eq_zero.mpr he)).elim
  exact h.mono fun _ hs i j ↦ hs i j

theorem extend :
    ∃ w, Loop w ∧ ∀ t ∈ Set.Icc (0:ℝ) 1, w =ᶠ[𝓝 t] z := by
  have h₀ := left_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  have h₁ := right_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  obtain ⟨a,ha,ga⟩ := Metric.eventually_nhds_iff.mp (P.near h₀)
  obtain ⟨b,hb,gb⟩ := Metric.eventually_nhds_iff.mp (P.near h₁)
  let δ := min a b
  have hd : 0 < δ := lt_min ha hb
  let f := extendTime δ
  have h (s : ℝ) : ContDiffAt ℝ 2 z (f s) ∧ Function.Injective (z (f s)) := by
    have he : f s ∈ Set.Ioo (-δ) (1+δ) := extendTime_mem hd s
    rcases le_or_gt 0 (f s) with hs|hs
    · rcases le_or_gt (f s) 1 with hu|hu
      · exact ⟨P.smooth _ ⟨hs,hu⟩,P.distinct _ ⟨hs,hu⟩⟩
      apply gb; rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hu)]
      linarith only [he.2,show δ ≤ b from min_le_right ..]
    apply ga; rw [Real.dist_eq,sub_zero,abs_of_neg hs]
    linarith only [he.1,show δ ≤ a from min_le_left ..]
  have hw : ContDiff ℝ 2 (z ∘ f) := contDiff_iff_contDiffAt.mpr fun s ↦
    (h s).1.comp s (extendTime_smooth.contDiffAt)
  have he (s) (hs : s ∈ Set.Icc (0:ℝ) 1) : z ∘ f =ᶠ[𝓝 s] z :=
    (extendTime_eq hd hs).mono fun t ht ↦ congrArg z ht
  refine ⟨z ∘ f,⟨contDiff_pi.mp hw,fun s ↦ (h s).2,?_⟩,he⟩
  rw [(he 1 h₁).eq_of_nhds,(he 0 h₀).eq_of_nhds]
  exact P.closed

end Closed
end Laughlin.Braid
