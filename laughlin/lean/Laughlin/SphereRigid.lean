import Laughlin.SphereLatitude

/-!
# Orthogonal congruence from the half-chord matrix

This includes repeated points, antipodes and configurations on a
single meridian. No independent sphere rigidity input is needed.
-/
noncomputable section
namespace Laughlin.Sphere
open MeasureTheory Real Filter Tracer Tracer.Six Set
open scoped ENNReal ComplexConjugate

variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {x y a : X} {z w : ℂ} {r s : ℝ}

namespace Regular
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
   (D : Regular B) {ι : Type*} {u v : ι → X}

include D

theorem align (a : X) (hu : ∀ i, d a (u i) = d a (v i))
    (h : ∀ i j, d (u i) (u j) = d (v i) (v j)) :
    ∃ e : X → X, MeasurePreserving e μ μ ∧ (∀ x y, d (e x) (e y) = d x y) ∧
      ∀ i, e (u i) = v i := by
  have hh (i j) : pairing (equator B a (u i)) (equator B a (u j)) =
      pairing (equator B a (v i)) (equator B a (v j)) := by
    have he := B.dot_formula a (u i) (u j)
    rw [hu,hu,h] at he
    linarith only [he,B.dot_formula a (v i) (v j)]
  obtain ⟨z,hz,he⟩ := Planar.align (x := fun i ↦ equator B a (u i))
    (y := fun i ↦ equator B a (v i)) hh
  obtain ⟨t,rfl⟩ := R.covers hz
  rcases he with he|he
  · exact ⟨B.rot a t,B.preserve a t,B.turn a t,fun i ↦
      D.matching ((B.dist _ _ _).trans (hu i)) ((B.arrow_turn ..).trans (he i).symm)⟩
  refine ⟨B.rot a t ∘ mirror B a,(B.preserve a t).comp (D.mirror_area a),?_,?_⟩
  · intro x y
    simp only [Function.comp_apply,B.turn,reflection]
  intro i
  exact D.matching ((B.dist _ _ _).trans ((data B a _).1.trans (hu i))) (by
    rw [Function.comp_apply,B.arrow_turn,B.arrow_reflect,he])

theorem congruent (o : ι) (h : ∀ i j, d (u i) (u j) = d (v i) (v j)) :
    ∃ e : X → X, MeasurePreserving e μ μ ∧ (∀ x y, d (e x) (e y) = d x y) ∧
      ∀ i, e (u i) = v i := by
  obtain ⟨a,t,ht⟩ := B.transitive (u o) (v o)
  have hu (i) : d (v o) (B.rot a t (u i)) = d (v o) (v i) := by
    exact (at_zero B.area ht _).symm.trans ((B.turn _ _ _ _).trans (h o i))
  obtain ⟨e,he,hd,hv⟩ := D.align (u := B.rot a t ∘ u) (v := v) (v o) hu
    (fun i j ↦ (B.turn a t _ _).trans (h i j))
  exact ⟨e ∘ B.rot a t,he.comp (B.preserve a t),fun i j ↦
    (hd _ _).trans (B.turn _ _ _ _),hv⟩

theorem rigid : Plasma.RigidSphere μ d := by
  intro u v h
  apply D.congruent (0 : Fin 6)
  intro i j
  by_cases hij : i = j
  · subst i; rw [B.area.self,B.area.self]
  simpa only [Tracer.matrix,if_neg hij] using congrFun (congrFun h i) j

end Regular
end Laughlin.Sphere
