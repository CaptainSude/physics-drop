import Laughlin.StatisticalAngles
import Laughlin.FrameSmooth

/-! # Continuity of the angular connection through contact -/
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

def dilate {k : ℕ} (z : Config k) (r : ℝ) : Config k := fun i ↦ (r:ℂ)*z i

theorem coord_smooth {k : ℕ} (z : Config k) (i) :
    ContDiff ℝ 1 (fun r ↦ dilate z r i) := Complex.ofRealCLM.contDiff.mul contDiff_const

theorem angular_smooth {k : ℕ} (z : Config k) (x : Config n) :
    ContDiff ℝ 1 (fun r ↦ dwave (dilate z r) (rotate (dilate z r)) x) := by
  simp only [dwave,dhole,holes,rotate,Polynomial.eval_prod,Polynomial.eval_sub,
    Polynomial.eval_C,Polynomial.eval_X]
  apply contDiff_const.mul
  apply ContDiff.sum
  intro i _
  apply ContDiff.mul
  · exact contDiff_prod (fun j _ ↦ contDiff_prod
      (fun l _ ↦ contDiff_const.sub (coord_smooth z l)))
  exact ContDiff.sum fun j _ ↦
    (contDiff_prod fun l _ ↦ contDiff_const.sub (coord_smooth z l)).mul
      (contDiff_const.mul (coord_smooth z j)).neg

variable [FiniteDimensional ℝ E]
theorem consistent (z : Config (m+3)) :
    Continuous (fun r ↦ S.vector (dilate z r)) ∧
    Continuous (fun r ↦ (S.rate (dilate z r) (rotate (dilate z r)) : E)) := by
  have hf (x : V) (h : ∀ i, S.read i x = 0) : x = 0 :=
    S.faithful _ _ fun i ↦ by rw [h,map_zero]
  have h₁ : ContDiff ℝ 1 (fun r ↦ S.f (dilate z r)) := by
    apply smooth_complex S.read hf
    intro x
    simp only [S.section_eq,wave,holes,Polynomial.eval_prod,Polynomial.eval_sub,
      Polynomial.eval_C,Polynomial.eval_X]
    exact contDiff_const.mul (contDiff_prod (fun i _ ↦ contDiff_prod
      (fun l _ ↦ contDiff_const.sub (coord_smooth z l))))
  have h₂ : ContDiff ℝ 1 (fun r ↦ S.rate (dilate z r) (rotate (dilate z r))) := by
    apply smooth_complex S.read hf
    intro x
    simp_rw [Section.rate,fun z v ↦ S.evaluate (straight_velocity z v 0) x,straight_zero]
    exact angular_smooth z x
  exact ⟨V.subtypeL.continuous.comp h₁.continuous,V.subtypeL.continuous.comp h₂.continuous⟩

omit [FiniteDimensional ℝ E] in
theorem R_cont : Continuous R := by
  unfold R metric
  simp only [Complex.normSq_eq_norm_sq]
  exact (continuous_norm.pow 2).div (continuous_const.add (continuous_norm.pow 2)) fun z ↦
    (by positivity)

include U in
theorem continuous_stat (G : SphereArea μ d) (z w : ℂ) :
    Continuous (fun r : ℝ ↦ statistical S (r*z) (r*w)) := by
  have he (r : ℝ) : clusters m (r*z) (r*w) = dilate (clusters m z w) r := by
    funext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;>
      simp [clusters,poles,dilate]
  have h₁ := consistent S (clusters m z w)
  simp only [statistical,raw,Section.connection,he,smooth]
  apply Continuous.sub
  · exact (((J.continuous.comp h₁.1).inner h₁.2).neg).div (h₁.1.norm.pow 2)
      (fun r ↦ (U.nonzero G _).ne')
  have hh (w : ℂ) : Continuous (fun r : ℝ ↦ R (r*w)) :=
    R_cont.comp (Complex.continuous_ofReal.mul continuous_const)
  exact ((continuous_const.mul (hh z)).add (continuous_const.mul (hh w))).neg

end Laughlin.Chart.Group
