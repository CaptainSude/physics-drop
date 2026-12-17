import Laughlin.CoherentSystem

/-!
# The spherical Hamiltonian with a list of coherent pins

A model specifies the two standard spin representations on the same
Fock space and the observations to be made. D measures separation
in half chords multiplied by the square root of the particle number.
-/
noncomputable section
namespace Laughlin.Transport
open MeasureTheory Real Filter
open scoped RealInnerProductSpace Topology

def light (m : ℕ) := envelope (common_large m)

variable {E α β I X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α] [Fintype β] [Zero β] [MeasurableSpace X]
  {σ : Measure X} {d : X → X → ℝ} {n m : ℕ} {p : Fin m → X}
  {K D : ℝ} {s : Scale} {L : Lab E α β n m K}

abbrev spinIndex (n m : ℕ) := 3*(n-1) + m - 2

structure SpinModel (L : Lab E α β n m K) (I : Type*) (σ : Measure X)
    (d : X → X → ℝ) (p : Fin m → X) (D : ℝ) where
  large : 3 ≤ n
  count : m ≤ n + 3
  sphere : Tracer.SphereArea σ d
  bulk : CoherentSystem L.free I σ d p (spinIndex n m) 0
  allPins : CoherentSystem L.pinned I σ d p (spinIndex n m) 1
  free : ∀ i j, i ≠ j → ∃ a b, lower L.M i = bulk.f a ∧ raise L.M j = bulk.f b ∧
    D ≤ √n * d (bulk.center b) (bulk.center a)
  pin : ∀ l u A B, L.moving l u A B →
    D ≤ l ∧ 0 ≤ u ∧ Measurement (allPins.orbitals sphere (flux_range large count))
      l u A.toContinuousLinearMap B.toContinuousLinearMap
  pair : ∀ l A B z, L.pairs l A B z →
    D ≤ l ∧ Factorial (allPins.orbitals sphere (flux_range large count))
      L.sector.w l A.toContinuousLinearMap B.toContinuousLinearMap z

namespace SpinModel
variable [IsProbabilityMeasure σ] (M : SpinModel L I σ d p D) (hd : 1 ≤ D)

def sample : Sample L (common m) D I X (X ⊕ Fin m) where
  U := M.bulk.U
  V := M.allPins.U
  O := M.bulk.orbitals M.sphere (flux_range M.large M.count)
  P := M.allPins.orbitals M.sphere (flux_range M.large M.count)
  μ := mixed σ m (multiplicity (spinIndex n m)) 0
  ν := mixed σ m (multiplicity (spinIndex n m)) 1
  bulk := M.bulk.interaction _ _ le_rfl zero_le_one
  total := M.allPins.interaction _ _ zero_le_one le_rfl
  far := hd
  free := M.free
  pin := M.pin
  pair := M.pair

variable (mix : Electronic.mixing (light m) D ≤ Electronic.tolerance K m)
  (budget : (light m).error (Electronic.threshold K m) D ≤ s.δ)
include M hd mix

theorem gap : L.pinned.band (Electronic.threshold K m) := (M.sample hd).gap mix

def locality : L.Locality s := (M.sample hd).locality mix budget

include budget in
theorem decay : L.tests.Decay s := (M.locality hd mix budget).decay

end SpinModel
end Laughlin.Transport
