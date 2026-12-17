import Laughlin.CutDistinct

/-! # The one-particle orthogonal projection in the adapted basis -/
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

theorem independent (B : Axes μ d R) (o : X) (hq : 0 < q) (hm : 2*m ≤ q)
    (hd : Different d A) : Function.Injective (combine (points (rays B o A) q)) :=
  unique_probes (duals B o hq hm hd)

theorem tail_excluded {a : Fin m → Pair} (ha : Adapted a P)
    (j : Fin (q+1)) (hj : j ∈ tail (kept q m)) : Excluded a (P.U j) := by
  apply (excluded ha _).mpr
  intro i
  exact (P.axes _ _).trans (if_neg fun he ↦
    (mem_sdiff.mp hj).2 (mem_map.mpr ⟨i,mem_univ _,he⟩))

theorem kernel_discard (hq : 0 < q) (hm : 2*m ≤ q) (hd : Different d A)
    (ha : Adapted (rays B o A) P) {w : OneBody (q+1)}
    (hw : w ∈ LinearMap.ker (readAt B o q A)) (j) (hj : j ∈ tail (kept q m)) :
    probeAt w (P.U j) = 0 := by
  obtain ⟨x,hx⟩ := fill (by omega : m ≤ q) ha (point_excluded _ _)
    (independent B o hq hm hd) (tail_excluded ha j hj)
  rw [← hx,probe_sum]
  exact sum_eq_zero fun i _ ↦ mul_eq_zero_of_right _
    (congrFun (LinearMap.mem_ker.mp hw) i)

theorem inner_probe (u : Fin n → ℂ) (v : OneBody n) :
    inner ℂ (flip u) v = probeAt v u := by
  rw [herm,Occupied.dot,probeAt]
  exact sum_congr rfl fun i _ ↦ by simp [flip,one]

theorem probe_norm (P : Columns n) (v : OneBody n) :
    (∑ j, ‖probeAt v (P.U j)‖^2) = ‖v‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,← P.mix (fun j ↦ v j)]
  exact sum_congr rfl fun _ _ ↦ rfl

end Laughlin.Occupied.Cut
