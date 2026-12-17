import Laughlin.PolarSection

/-! # The stationary unpinned and singly pinned kernels -/
noncomputable section
namespace Laughlin.Occupied.Polar
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
open Chart Transport
variable {x y : Space n} {w : Space (q+1)} {r L : ℕ}
open Transport.Orbital Sphere MeasureTheory
variable {X Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} {d : X → X → ℝ} {R : Angle ν}
  {B : Axes μ d R} {s : ℝ} {c z : ℂ}
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
open Assembly
attribute [local instance] Assembly.Sample.normed Assembly.Sample.inner Assembly.Sample.finite
  Assembly.Sample.measX Assembly.Sample.measΘ Assembly.Sample.probX Assembly.Sample.probΘ
variable (D : Regular B) (o : X) {N : ℕ}
  (h : 2 ≤ flux (n+2) m) (g : Gap (flux (n+2) m)) {K : ℝ}
  (H : Orbital.Single (Occupied.sample D o (n+2) m h g).T K)

omit [IsProbabilityMeasure ν] in
theorem centered (m : ℕ) :
    (Orbital.chart D o).point ∘ (0 : Config m) = fun _ ↦ o := by
  funext i
  change Sphere.project B o 0 = o
  exact if_pos rfl

theorem survivors (hm : m ≤ 1) :
    let A := Occupied.sample D o (n+2) m h g
    (A.medium.electronic H 0).survivors univ = kernelAt (spinIndex (n+2) m+2) m := by
  intro A
  let k := spinIndex (n+2) m
  ext x
  change x ∈ (system B o k).null ∧
    (∀ i ∈ univ, (system B o k).down (((Orbital.chart D o).point ∘ (0 : Config m)) i) x = 0)
      ↔ x ∈ kernelAt (k+2) m
  rw [Occupied.null,centered,in_kernel]
  refine and_congr_right fun _ ↦ ⟨?_,?_⟩
  · intro he i hi
    obtain rfl : i = 0 := Fin.ext (by change i.val = 0; omega)
    rw [← at_pole B o k]
    exact he ⟨_,hi⟩ (mem_univ _)
  intro he i _
  rw [at_pole]
  exact he _ (by change 0 < m; have hi := i.isLt; omega)

include o D in
theorem model : PolynomialModel (spinIndex (n+2) m+2) :=
  polynomial o D

end Laughlin.Occupied.Polar
