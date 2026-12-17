import Laughlin.DriveCutoff

/-! # A solution on a neighborhood of the closed time interval -/
noncomputable section
namespace Laughlin.Dynamics.Unitary
open MeasureTheory Set Filter
open scoped RealInnerProductSpace NNReal Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X : ℝ → E →L[ℝ] E} {x y : E} {t K : ℝ}

theorem picard [CompleteSpace E] (hX : Continuous X) (x : E) :
    ∃ u : ℝ → E, u 0 = x ∧ ∀ t ∈ Icc (0:ℝ) 1,
      HasDerivAt u (X t (saturate (u t))) t := by
  let I := Icc (-1:ℝ) 2
  let o : I := ⟨0,by constructor <;> norm_num⟩
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := I) hX.continuousOn
  have hk : 0 ≤ K := (norm_nonneg _).trans (hK 0 o.property)
  let b : ℝ≥0 := ⟨4*K,by positivity⟩
  let a : ℝ≥0 := ⟨2*K,by positivity⟩
  have he : IsPicardLindelof (fun t y ↦ X t (saturate y)) o x b 0 a b := by
    constructor
    · intro t ht
      apply LipschitzWith.lipschitzOnWith
      apply LipschitzWith.of_dist_le_mul
      intro u v
      rw [dist_eq_norm,dist_eq_norm,← map_sub]
      exact ((X t).le_of_opNorm_le (hK t ht) _).trans
        ((mul_le_mul_of_nonneg_left (lipschitz u v) hk).trans_eq (by
          change K*(4*‖u-v‖) = 4*K*‖u-v‖
          ring))
    · intro y _
      exact (hX.clm_apply continuous_const).continuousOn
    · intro t ht y _
      apply ((X t).le_of_opNorm_le (hK t ht) _).trans
      exact (mul_le_mul_of_nonneg_left (size y) hk).trans_eq (mul_comm _ _)
    · norm_num [a,b,o]
      linarith
  obtain ⟨u,hu,hd⟩ := he.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨u,hu,fun t ht ↦ ?_⟩
  have hm : I ∈ 𝓝 t := Icc_mem_nhds (by linarith only [ht.1]) (by linarith only [ht.2])
  exact (hd t (mem_of_mem_nhds hm)).hasDerivAt hm

end Laughlin.Dynamics.Unitary
