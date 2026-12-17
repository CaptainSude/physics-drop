import Laughlin.SphereCongruence
import Laughlin.UniformScreening

/-! # Two marked points with arbitrary multiplicities -/
noncomputable section
namespace Laughlin.Tracer.Plasma
open MeasureTheory Sphere
variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  (B : Axes μ d R) {x y a b : X}
variable {n m N : ℕ} [IsProbabilityMeasure μ]

def poles (m n : ℕ) (x y : X) : Fin (m+n) → X :=
  Fin.append (fun _ : Fin m ↦ x) (fun _ : Fin n ↦ y)

omit [MeasurableSpace X] in
theorem kernel_poles (d : X → X → ℝ) (m n : ℕ) (x y : X) (z : Fin N → X) :
    kernel d (poles m n x y) z =
      reservoir d z * (insertion d x z ^ m * insertion d y z ^ n) := by
  rw [kernel,Fin.prod_univ_add]
  simp [poles]

theorem Z_map (G : SphereArea μ d) (N : ℕ) {e : X → X}
    (he : MeasurePreserving e μ μ) (hd : ∀ x y, d (e x) (e y) = d x y)
    {A A' : Fin m → X} (h : ∀ i, d (e (A i)) (A' i) = 0) :
    Z μ d N A' = Z μ d N A := by
  have hp : MeasurePreserving (fun x ↦ e ∘ x) (configMeasure μ N) (configMeasure μ N) :=
    measurePreserving_pi _ _ (fun _ ↦ he)
  have hk (x : Fin N → X) : kernel d A' (e ∘ x) = kernel d A x := by
    simp only [kernel,reservoir,insertion,Function.comp_apply,← fun i ↦ at_zero G (h i),hd]
  have h' := (kernel_int G N A').aestronglyMeasurable
  rw [← hp.map_eq] at h'
  have ht := integral_map hp.measurable.aemeasurable h'
  rw [hp.map_eq] at ht
  simp_rw [hk] at ht
  exact ht

variable [IsProbabilityMeasure ν]
include B

theorem Z_single (N k : ℕ) (x y : X) :
    Z μ d N (fun _ : Fin k ↦ y) = Z μ d N (fun _ : Fin k ↦ x) := by
  obtain ⟨a,t,h⟩ := B.transitive x y
  exact Z_map B.area N (B.preserve a t) (B.turn a t) (fun _ ↦ h)

theorem Z_poles (N m n : ℕ) (h : d x y = d a b) :
    Z μ d N (poles m n a b) = Z μ d N (poles m n x y) := by
  obtain ⟨c,t,ht⟩ := B.transitive x a
  have hy : d a (B.rot c t y) = d a b := by
    rw [← at_zero B.area ht,B.turn,h]
  obtain ⟨v,hv⟩ := B.latitude hy
  apply Z_map B.area N ((B.preserve a v).comp (B.preserve c t))
    (by intro i j; simp only [Function.comp_apply,B.turn])
  intro i
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) i
  · simp only [poles,Fin.append_left,Function.comp_apply]
    rw [B.area.symm,B.dist,B.area.symm,ht]
  simpa only [poles,Fin.append_right,Function.comp_apply] using hv

end Laughlin.Tracer.Plasma
