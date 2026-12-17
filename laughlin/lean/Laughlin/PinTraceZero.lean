import Laughlin.SoftGap

/-! # Ordinary pinning has the same zero energy as the compressed problem -/
noncomputable section
namespace Laughlin.Jets
open MeasureTheory Finset Tracer

variable {S V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] {d : S → S → ℝ} {q m : ℕ} {A : Fin m → S}

theorem Evaluation.pin_zero {F : Evaluation V q d A} {x : V} (h : F.projection x = 0) :
    F.pin x = 0 := by
  have he : x = (LinearMap.ker F.ev).starProjection x :=
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h))
  have hh : F.ev x = 0 := LinearMap.mem_ker.mp
    (Submodule.starProjection_eq_self_iff.mp he.symm)
  simp [pin,hh]

variable {E Y H Z : Type*} [MeasurableSpace S] {μ : Measure S}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {N : ℕ} {T : E →ₗ[ℝ] Y} {L : Lift μ m T H Z}

attribute [local instance] Ordinary.normed Ordinary.inner Ordinary.finite

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ H] in
theorem Ordinary.vanish (P : Ordinary d N A L) {x : H} (hx : x ∈ L.zeroSpace) :
    P.energy x = 0 := by
  have h := (L.kernel x).mpr hx
  rw [Lift.jetEnergy] at h
  have he : L.occ.jet L.p x = 0 :=
    le_antisymm (by linarith only [h,sq_nonneg ‖L.D 1 x‖]) (L.jet_nn x)
  obtain ⟨k,v,hv,hu⟩ := P.trace x
  have hz : ∀ i : Fin k, P.one.projection (v i) = 0 := by
    intro i
    apply le_antisymm _ (sq_nonneg _)
    rw [← he,hv]
    exact single_le_sum (f := fun j ↦ P.one.projection (v j)) (fun _ _ ↦ sq_nonneg _) (mem_univ i)
  rw [energy,hu,sum_eq_zero (fun i _ ↦ Evaluation.pin_zero (hz i)),← he,h,he]

end Laughlin.Jets
