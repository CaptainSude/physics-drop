import Laughlin.RadialFrame

/-!
# The lifted angle is continuous from zero at contact

This fixes the branch of the angle for the overshoot statements.
-/
noncomputable section
namespace Laughlin.Chart.Group
open MeasureTheory Real Filter Tracer Tracer.Plasma Sphere Finset
open scoped RealInnerProductSpace ComplexConjugate Topology

variable {n m : ℕ} {z w : ℂ} {u t : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {V : Submodule ℝ E} {J : E →L[ℝ] E}
  {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} [IsProbabilityMeasure μ] {d : X → X → ℝ}
  {ν : Measure Θ} [IsProbabilityMeasure ν] {P : Angle ν} {B : Axes μ d P}
  {C : Affine μ d} (S : Section V J n (m+3)) (U : Isometry C S)
  (skew : ∀ x y, ⟪J x,y⟫ = -⟪x,J y⟫)
open Set
variable [FiniteDimensional ℝ E]

include U skew in
theorem stat_zero (G : SphereArea μ d) : statistical S 0 0 = 0 := by
  have he := connection_eq S U skew G 0 0 0
  have hf : unit S 0 0 = fun _ ↦ unit S 0 0 0 := by
    funext x
    simp [unit,state,orbit,turn]
  unfold connection at he
  rw [hf] at he
  simp [turn] at he
  simp [statistical,← he,smooth,R]

include U skew in
theorem as_initial (B : Axes μ d P) (hu : u ∈ Ioo (0:ℝ) ↑(n+1:ℕ))
    (he : ↑(n+1:ℕ)*chord z w = u) {T : ℝ} (ht : T ≠ 0) :
    angle S z w T / T = statistical S z w := by
  rw [evaluate S U skew B (C.point 0) hu he,mul_div_cancel_left₀ _ ht,
    identity S U skew B (C.point 0) hu he]

theorem axial_cont : ContinuousOn (fun u ↦ √(u/(1-u))) (Ico (0:ℝ) 1) := by
  apply ContinuousOn.sqrt
  exact continuousOn_id.div (continuousOn_const.sub continuousOn_id)
    (fun _ hu ↦ (sub_pos.mpr hu.2).ne')

theorem symmetric_cont :
    ContinuousOn (fun u ↦ √(((1-√(1-u))/2)/(1-(1-√(1-u))/2))) (Icc (0:ℝ) 1) := by
  apply ContinuousOn.sqrt
  have h : Continuous (fun u : ℝ ↦ (1-√(1-u))/2) := by fun_prop
  exact h.continuousOn.div (continuousOn_const.sub h.continuousOn) fun u _ ↦
    (by linarith only [sqrt_nonneg (1-u)])

theorem ratio_cont (n : ℕ) : Continuous (fun u : ℝ ↦ u/(↑(n+1:ℕ):ℝ)) :=
  continuous_id'.div_const _

include U skew in
theorem continuous_winding (B : Axes μ d P) :
    ContinuousOn (axialAngle S) (Ico (0:ℝ) ↑(n+1:ℕ)) := by
  have h := (continuous_stat S U B.area 0 1).comp_continuousOn axial_cont
  simp only [Function.comp_def,mul_zero,mul_one] at h
  have ht : MapsTo (fun x : ℝ ↦ x/(↑(n+1:ℕ):ℝ)) (Ico (0:ℝ) ↑(n+1:ℕ)) (Ico (0:ℝ) 1) :=
    fun _ hx ↦ ⟨div_nonneg hx.1 (by positivity),(div_lt_one (by positivity)).mpr hx.2⟩
  apply (h.comp (ratio_cont n).continuousOn ht).congr
  intro x hx
  simp only [Function.comp_apply]
  rcases hx.1.eq_or_lt with hx'|hx'
  · rw [← hx',axial_contact,zero_div]
    simpa [axial] using (stat_zero S U skew B.area).symm
  exact as_initial S U skew B ⟨hx',hx.2⟩
    (by rw [(axial_props (ht hx)).1,mul_div_cancel₀ _ (by positivity)]) (by positivity)

include skew in
theorem continuous_exchange (B : Axes μ d P) (S : Section V J n (3+3)) (U : Isometry C S) :
    ContinuousOn (exchangeAngle S) (Ico (0:ℝ) ↑(n+1:ℕ)) := by
  have h := (continuous_stat S U B.area 1 (-1)).comp_continuousOn symmetric_cont
  simp only [Function.comp_def,mul_neg_one,mul_one] at h
  have ht : MapsTo (fun x : ℝ ↦ x/(↑(n+1:ℕ):ℝ)) (Ico (0:ℝ) ↑(n+1:ℕ)) (Icc (0:ℝ) 1) :=
    fun x hx ↦ Guest.normalized n ⟨hx.1,hx.2.le⟩
  apply (h.comp (ratio_cont n).continuousOn ht).congr
  intro x hx
  simp only [Function.comp_apply]
  rcases hx.1.eq_or_lt with hx'|hx'
  · rw [← hx',exchange_contact,zero_div]
    simpa using (stat_zero S U skew B.area).symm
  exact as_initial S U skew B ⟨hx',hx.2⟩
    (by rw [(symmetric_props (ht hx)).1,mul_div_cancel₀ _ (by positivity)]) pi_ne_zero

end Laughlin.Chart.Group
