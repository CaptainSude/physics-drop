import Laughlin.CutTrace

/-! # The ordinary point comparison in the physical occupation space -/
noncomputable section
namespace Laughlin.Occupied.Cut
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
open Transport.Orbital Sphere MeasureTheory
variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} {d : X → X → ℝ} {R : Angle ν}
  {x y : X}
variable (B : Axes μ d R) (o : X)
open Polynomial Axis
variable {S : ℝ} {p : ℂ[X]} {r : Pair} {A : Fin m → X}
variable {P : Columns (q+1)} {B o}

def pin (A : Fin m → Pair) (q : ℕ) (x : Space (q+1)) :=
  ∑ i, ‖lower (points A q i) x‖^2

theorem sum_projection (hq : 0 < q) (hm : 2*m ≤ q) (hd : Different d A)
    (ha : Adapted (rays B o A) P) (w : Space (q+1)) :
    cost (kept q m) P w = ∑ I, (evaluation B o hq hd).projection (reduced w I) := by
  simp_rw [projection_formula hq hm hd ha,row_probe,cost,norm_sq]
  rw [sum_comm]

theorem sum_point (B : Axes μ d R) (o : X) (hq : 0 < q) (hd : Different d A)
    (w : Space (q+1)) :
    pin (rays B o A) q w = ∑ I, (evaluation B o hq hd).pin (reduced w I) := by
  rw [pin]
  simp_rw [norm_sq,Jets.Evaluation.pin]
  rw [sum_comm]
  exact sum_congr rfl fun I _ ↦ sum_congr rfl fun i _ ↦
    congrArg (fun z : ℂ ↦ ‖z‖^2) (row_probe w (points (rays B o A) q i) I).symm

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {N : ℕ}
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {T : Space (q-m+1) →ₗ[ℝ] Y}

theorem codimension (hm : m ≤ q) : q+1-(q-m+1) = m := by omega

def ordinary (hq : 2 ≤ q) (hm : 2*m ≤ q) (hd : Different d A)
    (ha : Adapted (rays B o A) P) (hf : q = Chart.flux N m)
    (hr : ∀ x, ‖T x‖^2 = H q (J (kept q m) P x)) :
    Ordinary d N A (lift B o (kept q m) P hq (codimension (by omega)) hr) := by
  subst q
  let F := evaluation B o (show 0 < Chart.flux N m by omega) hd
  refine { V := OneBody (Chart.flux N m+1)
           one := F
           point := pin (rays B o A) (Chart.flux N m)
           trace := ?_ }
  intro w
  let e := Fintype.equivFin (Occupation (Chart.flux N m+1))
  refine ⟨_,reduced w ∘ e.symm,?_,?_⟩
  · refine (count _ _ _ _).trans ((sum_projection (by omega) hm hd ha w).trans ?_)
    exact Fintype.sum_equiv e _ _ fun I ↦ by simp [F]
  refine (sum_point B o (by omega) hd w).trans ?_
  exact Fintype.sum_equiv e _ _ fun I ↦ by simp [F]

end Laughlin.Occupied.Cut
