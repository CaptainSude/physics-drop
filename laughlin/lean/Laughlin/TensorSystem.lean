import Laughlin.TensorFieldsCAR

/-! # Assembling both coherent systems from one representation -/
noncomputable section
namespace Laughlin.Transport.Orbital
open MeasureTheory Sphere Finset Real
open scoped ComplexConjugate Topology
variable {k q : ℕ} {z w : ℂ}
  {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ] {μ : Measure X}
  {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν} {B : Axes μ d R} {a x y : X}
open scoped RealInnerProductSpace
variable {E α I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α] {H : E → ℝ} {F : Submodule ℝ E}
  {S : Resolution α H F} {U : Flow S} {A D : Op E}
variable {m : ℕ} {p : Fin m → X} {r : ℝ}
namespace Fields
variable (T : Fields E B a k)

def term (p : Fin m → X) : X ⊕ Fin m → Op E := Sum.elim T.pair (T.pin ∘ p)

theorem measurable_term (p : Fin m → X) : StronglyMeasurable (T.term p) := by
  letI : MeasurableSpace (Op E) := borel _
  letI : BorelSpace (Op E) := ⟨rfl⟩
  exact (T.pair_meas.measurable.sumElim (measurable_of_finite (T.pin ∘ p))).stronglyMeasurable

omit [FiniteDimensional ℝ E] in
theorem local_term (p : Fin m → X) (y) :
    Word T.f (fun i ↦ i.point = atSite p y) (T.term p y) := by
  cases y with
  | inl x =>
    exact Word.four (i:=atPoint true false x) (j:=atPoint true true x)
      (k:=atPoint false true x) (l:=atPoint false false x) rfl rfl rfl rfl
  | inr i =>
    exact Word.two (i:=atPoint true false (p i)) (j:=atPoint false false (p i)) rfl rfl

def interaction := multiplicity k • (∫ x, T.pair x ∂μ)
def withPins (p : Fin m → X) (r : ℝ) := T.interaction + r • ∑ j, T.pin (p j)

def system (U : Flow S) (hu : U.J = T.J) (p : Fin m → X) (r : ℝ)
    (h : hamiltonian S = T.withPins p r) : CoherentSystem S (Label X) μ d p k r where
  U := U
  f := T.f
  center := Label.point
  complex i := by rw [hu,T.complex]
  norm := T.bounded U hu
  scalar i j := ⟨_,_,by rw [hu]; exact T.car i j⟩
  spin := T.matrix U hu
  term := T.term p
  measurable := T.measurable_term p
  localTerm := T.local_term p
  resolution := h

end Fields
end Laughlin.Transport.Orbital
