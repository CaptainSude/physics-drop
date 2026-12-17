import Laughlin.MobileInclusion

/-! # Identifying the microscopic potential with the ordinary pin energy -/
noncomputable section
namespace Laughlin.Occupied.Mobile
open Real Finset MeasureTheory Sphere Chart
open Transport.Orbital Cut
open scoped ComplexConjugate InnerProductSpace
variable {n q k m N : ℕ} {X Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} {d : X → X → ℝ} {R : Angle ν}
  {A : Fin m → X}
variable (B : Axes μ d R) (o : X)

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {B} (D : Regular B)

theorem read_pin (hq : 2 ≤ q) (he : q = flux N m) (hm : 2*m ≤ q)
    (hd : Different d A) (x : Space (q+1)) :
    (ordinary hq hm hd (basis_ok B o (by omega) A) he
      (compression_sq B o hq (by omega) A)).point x = pin (rays B o A) q x := by
  subst q
  rfl

include D in
theorem put (hq : 2 ≤ q) (he : q = flux N m) (hm : 2*m ≤ q)
    (hd : Different d A) :
    Nonempty (Motion.Insertion μ d N A (compression B o q (by omega) A)
      (state B o N q A) (cost B o q A)) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hq
  have h : m ≤ k+2 := by omega
  let P := basis B o (k+2) h A
  let U := ordinary hq hm hd (basis_ok B o h A) he (compression_sq B o hq h A)
  have hx := exact B o (complete o D he A)
  obtain ⟨S,hs,hw,hi⟩ := positioned o D he _ hx (exact_zero B o hq h A)
  refine ⟨{
    H := Space (k+2+1)
    Z := RowSpace (k+2) (k+2+1)
    L := device B o hq h A
    ordinary := U
    sector := S
    map := inclusion S _ hs hw hi
    energy := fun v ↦ ?_
  }⟩
  have hu := bulk B o P hq v.val
  exact congrArg₂ (· + ·) hu.symm (read_pin o hq he hm hd v.val).symm

end Laughlin.Occupied.Mobile
