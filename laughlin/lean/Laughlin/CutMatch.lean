import Laughlin.CutDouble

/-! # Matching the intrinsic Hamiltonian with the lifted model -/
noncomputable section
namespace Laughlin.Occupied.Cut
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
open Transport.Orbital Sphere MeasureTheory
variable {X : Type} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} {d : X → X → ℝ} {R : Angle ν}
  {x y : X}
variable (B : Axes μ d R) (o : X)
open Chart Transport
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {N : ℕ} {K : ℝ} {A : Fin m → X}
open Filter Tracer
open scoped Topology
variable {r ε : ℝ}

def device (hq : 2 ≤ q) (hm : m ≤ q) (A : Fin m → X) :=
  lift B o (kept q m) (basis B o q hm A) hq (codimension hm) (compression_sq B o hq hm A)

theorem exact_energy (hq : 2 ≤ q) (hm : m ≤ q) (A : Fin m → X) (x) :
    (device B o hq hm A).jetEnergy x = energyAt (rays B o A) q x := by
  rw [device,lifted_energy,energyAt,penalty_eq (basis_ok B o hm A)]

theorem exact_zero (hq : 2 ≤ q) (hm : m ≤ q) (A : Fin m → X) :
    (device B o hq hm A).zeroSpace = zero (rays B o A) q := by
  ext w
  rw [← Lift.kernel,exact_energy,zero_iff]

theorem jet (hq : 2 ≤ flux N m) (h : Bundle μ d N K r (length N) (column B o N m))
    (A : Fin m → X) (x) :
    defect (zero (rays B o A) (flux N m)) x ^ 2 ≤
      releaseCost m (uniformCost m K r) ^ 2 * energyAt (rays B o A) (flux N m) x := by
  have hm : m ≤ flux N m := by unfold flux; omega
  rw [← exact_zero B o hq hm A,← exact_energy B o hq hm A]
  exact uniform_jet_gap h A _ x

def ordinaryCost (q : ℕ) (A : Fin m → Pair) (w : Space (q+1)) :=
  H q w + pin A q w

theorem tube (hn : 2 ≤ N) (hm : 2*m ≤ flux N m)
    (h : Bundle μ d N K r (length N) (column B o N m))
    (he : 0 < ε) (he' : ε ≤ 1) (hA : Apart d (ε*length N) A) (w) :
    ε^loss m * defect (zero (rays B o A) (flux N m)) w ^ 2 ≤
      softCost m K r * ordinaryCost (flux N m) (rays B o A) w := by
  have hq : 2 ≤ flux N m := by unfold flux; omega
  have hm' : m ≤ flux N m := by omega
  have hd : Different d A := fun i j hij ↦ (mul_pos he h.positive).trans_le (hA i j hij)
  let F := ordinary hq hm hd (basis_ok B o hm' A) rfl (compression_sq B o hq hm' A)
  rw [← exact_zero B o hq hm' A]
  apply (soft_gap h hn hm F he he' hA w).trans_eq
  exact congrArg (softCost m K r * ·) (congrArg₂ (· + ·) (bulk B o _ hq w) rfl)

end Laughlin.Occupied.Cut
