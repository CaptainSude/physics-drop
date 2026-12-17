import Laughlin.FrameSmooth

/-!
# A closed frame for the unordered exchange

Label exchange leaves the polynomial section invariant. The phase of
the solution of parallel transport need not return to its initial value.
-/
noncomputable section
namespace Laughlin.Chart
open MeasureTheory Real Tracer Dynamics Braid
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem unit_vector {j : WithTop ℕ∞} {f : ℝ → E} (h : ContDiff ℝ j f) (hp : ∀ t, 0 < ‖f t‖) :
    ContDiff ℝ j (fun t ↦ ‖f t‖⁻¹ • f t) := by
  have hi : ContDiff ℝ j (fun t ↦ ⟪f t,f t⟫) :=
    (((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).contDiff).comp h).clm_apply h
  simp only [real_inner_self_eq_norm_sq] at hi
  have he := hi.sqrt (fun t ↦ (pow_pos (hp t) 2).ne')
  simp_rw [sqrt_sq (norm_nonneg _)] at he
  exact (he.inv (fun t ↦ (hp t).ne')).smul h

theorem Motion_skew (A : Motion E) (x y : E) : ⟪A.J x,y⟫ = -⟪x,A.J y⟫ := by
  let T : E →ₗᵢ[ℝ] E := ⟨A.J.toLinearMap,A.iso⟩
  have he := T.inner_map_map x (A.J y)
  change ⟪A.J x,A.J (A.J y)⟫ = _ at he
  rw [A.square,inner_neg_right] at he
  exact (neg_eq_iff_eq_neg.mp he)

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {d : X → X → ℝ} {C : Affine μ d} {A : Motion E} [FiniteDimensional ℝ E]
  {n : ℕ} {r R : ℝ} {z v : ℝ → Config 2} {S : Section A.V A.J n 2}

def Section.framePoint (S : Section A.V A.J n 2) (a : Config 2) : E :=
  ‖S.vector a‖⁻¹ • S.vector a

theorem Section.unit_smooth (S : Section A.V A.J n 2) (U : Isometry C S) (G : SphereArea μ d)
    (h : Track r R z v) : ContDiff ℝ 1 (fun t ↦ S.framePoint (z t)) := by
  apply unit_vector _ (fun _ ↦ U.norm_pos G _)
  apply A.V.subtypeL.contDiff.comp (f := S.f ∘ z)
  apply smooth_complex S.read
  · intro x hx
    exact S.faithful _ _ fun i ↦ by rw [hx,map_zero]
  intro x
  simp only [Function.comp_apply,S.section_eq]
  exact wave_smooth h.circular x

def periodic (S : Section A.V A.J n 2) (U : Isometry C S) (G : SphereArea μ d)
    (h : Track r R z v) (init : S.framePoint (z 0) = A.w 0) : Frame A where
  e t := S.framePoint (z t)
  de := deriv (fun t ↦ S.framePoint (z t))
  derivative := fun t ↦ ((S.unit_smooth U G h).differentiable le_rfl t).hasDerivAt
  continuous := (S.unit_smooth U G h).continuous_deriv le_rfl
  unit t := by
    rw [Section.framePoint,norm_smul,Real.norm_of_nonneg
      (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (U.norm_pos G _).ne']
  initial := init
  closed := by
    obtain ⟨e,he⟩ := h.closes
    rw [Section.framePoint,Section.framePoint,he,S.symmetric]
  skewJ := Motion_skew _

theorem periodic_aligned (U : Isometry C S) (G : SphereArea μ d)
    (h : Track r R z v) (init : S.framePoint (z 0) = A.w 0) (t : ℝ) :
    Aligned (periodic S U G h init) (fun u ↦ S.vector (z u)) t :=
  Filter.Eventually.of_forall fun u ↦ (smul_inv_smul₀ (U.norm_pos G (z u)).ne' _).symm

end Laughlin.Chart
