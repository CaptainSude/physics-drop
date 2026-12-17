import Laughlin.CutRepole

/-! # The microscopic atlas for all lists of pins, constructed from the sphere -/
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
open MeasureTheory Chart
variable {N : ℕ}

def basis (q : ℕ) (hm : m ≤ q) (A : Fin m → X) : Columns (q+1) :=
  (provision B o hm A).choose

theorem basis_ok (hm : m ≤ q) (A : Fin m → X) :
    Adapted (rays B o A) (basis B o q hm A) := (provision B o hm A).choose_spec

def compression (q : ℕ) (hm : m ≤ q) (A : Fin m → X) :=
  D (CG q (restricted (kept q m) (basis B o q hm A))) 1

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem compression_sq (hq : 2 ≤ q) (hm : m ≤ q) (A : Fin m → X) (w) :
    ‖compression B o q hm A w‖^2 = H q (J (kept q m) (basis B o q hm A) w) :=
  energy hq (full B o _ _ (by omega)) _

theorem choose_chart (hq : 2 ≤ q) (hm : m ≤ q) (A : Fin m → X) (c : X)
    (P : Columns (q+1)) (ha : Adapted (rays B c A) P) :
    ∃ U : Switch (q-m+1), ∀ x, ‖compression B o q hm A x‖^2 = H q (J (kept q m) P (U x)) := by
  obtain ⟨T,hT⟩ := Turn.repole B c o
  have h : Moves T (rays B o A) (rays B c A) := by
    intro i
    obtain ⟨z,_,hz⟩ := hT (A i)
    exact ⟨z,hz⟩
  obtain ⟨U,hU⟩ := change T hq h (basis_ok B o hm A) ha
  exact ⟨U,fun x ↦ (compression_sq B o hq hm A x).trans (hU x)⟩

def atlas (hq : 3 ≤ flux N m) (hm : m ≤ flux N m) :
    Atlas μ d N (compression B o (flux N m) hm) where
  Θ := Θ
  ν := ν
  R := R
  B := B
  large := hq
  count := hm
  table c A p hp ho := by
    obtain ⟨P,hP⟩ := adapted (kept (flux N m) m) (by positivity) ho
    have ha : Adapted (rays B c A) P := by
      intro i
      rw [hP]
      exact satisfies hm (hp i)
    obtain ⟨U,hU⟩ := choose_chart B o (by omega) hm A c P ha
    exact ⟨table B c _ P (by omega) hP U hU⟩

end Laughlin.Occupied.Cut
