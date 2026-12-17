import Laughlin.PolarLow
import Laughlin.PolarZero

/-! # Exact characterization of every lower droplet in the common Fock space -/
noncomputable section
namespace Laughlin.Occupied.Polar
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
open Transport.Orbital Sphere MeasureTheory
variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} {d : X → X → ℝ} {R : Angle ν}
  {x y : X}
variable (B : Axes μ d R) (o : X)
open Chart Cut
variable {p : Config m} 
variable {B} (D₀ : Regular B)
  {w : Space (k+2+1)} {v : Space (k+2+1)}
open Transport
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

include o D₀ in
theorem of_extra (hm : m ≤ k+2) (hw : w ∈ sector _ n)
    (hp : Extra p (k+2) (Cut.chart _ n w)) :
    w ∈ Cut.zero (sites p) (k+2) := by
  constructor
  · by_cases hn : n ≤ 1
    · exact no_pair hn hw
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
    rw [← Occupied.null B o k]
    apply (vac B o k (r+2)).extra_interaction (p := p) D₀ (oriented B o k) (exterior B o k)
      ((mem_sector _ (r+2)).mp hw)
    have he := funext (affine_read o D₀ w (n := r+2))
    rw [he] at hp
    exact hp
  intro u hu
  cases n with
  | zero => exact vacuum_lower hw _
  | succ n =>
    apply detects o D₀ (number_lower hw u)
    intro y
    obtain ⟨T,ht,_,hd,hj⟩ := hp (Fin.cons (0:ℂ) y) 0
    refine read_zero (w := w) hm ht hd (imaginary _ y) (fun t ↦ ?_) hu
    rw [← hj t,Fin.update_cons_zero,at_front]

include o D₀ in
theorem ideal (hm : m ≤ k+2) (hw : w ∈ sector _ n) :
    w ∈ Cut.zero (sites p) (k+2) ↔ Extra p (k+2) (Cut.chart _ n w) :=
  ⟨extra o D₀ hm,of_extra o D₀ hm hw⟩

end Laughlin.Occupied.Polar
