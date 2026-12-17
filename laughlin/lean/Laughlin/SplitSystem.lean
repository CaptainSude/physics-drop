import Laughlin.ContactResponse

/-!
# Contact data in the two-hole model

The full Fock space E is common to all number sectors and all values of s.
The input for the gap is made of one-particle charts and the same
separated reference systems as for the mobile problem.
-/
noncomputable section
namespace Laughlin.Split
open Rim Finset Real Chart Filter
open scoped Topology
variable {n k i j q N : ℕ} {s t R u : ℝ}
open MeasureTheory Transport
variable {C K r L : ℝ}

structure Lab (N : ℕ) (C K r : ℝ) where
  X : Type
  [meas : MeasurableSpace X]
  μ : Measure X
  d : X → X → ℝ
  V : Type
  Y : Type
  Z : Type
  [normV : NormedAddCommGroup V]
  [innerV : InnerProductSpace ℝ V]
  [finV : FiniteDimensional ℝ V]
  [normY : NormedAddCommGroup Y]
  [spaceY : NormedSpace ℝ Y]
  [normZ : NormedAddCommGroup Z]
  [spaceZ : NormedSpace ℝ Z]
  ℓ : ℝ
  D : (Fin 2 → X) → V →ₗ[ℝ] Y
  jets : Jets.Bundle μ d N K r ℓ D
  E : Type
  [normE : NormedAddCommGroup E]
  [innerE : InnerProductSpace ℝ E]
  [finE : FiniteDimensional ℝ E]
  α : Type
  [finA : Fintype α]
  [zeroA : Zero α]
  H : E → ℝ
  F : Submodule ℝ E
  S : Resolution α H F
  U : Flow S
  I : Type
  O : Orbitals U I X C
  sym : ∀ x y, O.d x y = O.d y x
  p : X
  T : Type
  [obs : MeasurableSpace T]
  ν : Measure T
  interaction : Interaction O ν
  disk : Measure ℂ
  [prob : IsProbabilityMeasure disk]
  radial : Radial disk
  layers : Stack O p disk 2 N
  B : Op E
  sectors : Sectors layers B
  matchJet : ∀ s, Nonempty (Match μ D Z B (flux N 2) (length N) (input layers.modes) s)

attribute [local instance] Lab.meas Lab.normV Lab.innerV Lab.finV Lab.normY Lab.spaceY
  Lab.normZ Lab.spaceZ Lab.normE Lab.innerE Lab.finE Lab.finA Lab.zeroA Lab.obs Lab.prob

namespace Lab
variable (P : Lab N C K r)

theorem gap : Gap P.B (flux N 2) (length N) (input P.layers.modes) (inverseCost K r) :=
  through_contact P.jets (by unfold flux; omega) P.matchJet

include P in
theorem cost : 1 ≤ inverseCost K r := inverseCost_ge P.jets.single r

end Lab

def Family := ∃ C K r : ℝ, ∀ᶠ N in atTop, Nonempty (Lab N C K r)

end Laughlin.Split
