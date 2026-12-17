import Laughlin.DiscSize

/-! # Metric on the six-point stereographic chart -/
noncomputable section
namespace Laughlin.Sphere
open MeasureTheory Real Filter Tracer Tracer.Six
open scoped ENNReal ComplexConjugate

variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {x y a : X} {z w : ℂ} {r s : ℝ}

namespace Stereo

theorem matrix_cons {n : ℕ} (z : ℂ) (v : Fin n → ℂ) :
    matrix separation (Fin.cons z v) =
    attachVertex (matrix separation v) (separation z ∘ v) := by
  funext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [matrix,attachVertex,separation,norm_sub_rev, Ne.symm (Fin.succ_ne_zero _)]

def vertices (x : Disc ℂ) := pair (1:ℂ) 0 x

theorem anchored_matrix (x : Disc ℂ) :
    matrix separation (vertices x) = anchored separation 0 1 x := by
  rw [vertices,pair,matrix_cons,matrix_cons,anchored]
  congr 1
  funext i
  cases i using Fin.cases <;> simp [separation]

theorem radius_vector (x : Disc ℂ) (i : Fin 6) :
    ‖vertices x i‖ = radii separation 0 x i := by
  change ‖pair (1:ℂ) 0 x (i : Fin (4+2))‖ = _
  cases i using Fin.cases with
  | zero => simp [pair,radii]
  | succ j =>
    cases j using Fin.cases <;> simp [pair,radii,separation]

def atScale (B : Axes μ d R) (a : X) (z : ℂ) (p : Chart ℂ) :=
  place B a (exp p.1) z ∘ vertices p.2

theorem chart_distance (B : Axes μ d R) (a : X) (hz : ‖z‖ = 1) (p : Chart ℂ) :
    matrix d (atScale B a z p) = distances separation 0 1 p := by
  rw [distances,← anchored_matrix]
  funext i j
  by_cases h : i = j
  · simp [matrix,chord,h]
  rw [matrix,if_neg h,chord,if_neg h,matrix,if_neg h,atScale,Function.comp_apply,
    Function.comp_apply,separated B a (exp_pos _) hz,radius_vector,radius_vector]

theorem chart_meas (D : Regular B) (a : X) (z : ℂ) : Measurable (atScale B a z) := by
  apply measurable_pi_lambda
  intro i
  have hi : Measurable (fun p : Chart ℂ ↦ vertices p.2 i) := by
    cases i using Fin.cases with
    | zero => simp [vertices,pair]
    | succ i =>
      cases i using Fin.cases with
      | zero => simp [vertices,pair]
      | succ j =>
        simp only [vertices,pair,Fin.cons_succ]
        exact (measurable_pi_apply j).comp measurable_snd
  exact (measurable D a).comp
    ((measurable_fst.exp.complex_ofReal.mul measurable_const).mul hi)

theorem recover {l : ℝ} (hp : place B a (exp l) z 1 = y) (u : Disc ℂ) :
    pair y a (place B a (exp l) z ∘ u) = atScale B a z (l,u) := by
  funext i
  cases i using Fin.cases with
  | zero => simp [atScale,vertices,pair,hp]
  | succ i =>
    cases i using Fin.cases <;> simp [atScale,vertices,pair,place,project]

end Stereo
end Laughlin.Sphere
