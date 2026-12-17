import Laughlin.DualPair

/-! # Parity is a choice of basis for the geometric jet projector -/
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
  (B : Axes μ d R) (o : X) {s t : ℝ} {c z : ℂ}

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
open Cut

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem rows (hq : 1 ≤ q) (hz : z^2 = (↑(s*t:ℝ):ℂ)) (ht : 0 < t) :
    Rows (projective B o (pair z)) (fun i : Fin 2 ↦ testRow q t i.val s)
      (fun i ↦ Split.lengthSq q t i.val s) := by
  constructor
  · exact fun i ↦ (site_excluded B o _ _).mp (row_excluded hq hz ht i)
  · exact fun i ↦ zero_lt_one.trans_le (Split.baseline (by omega : i.val ≤ q) _ _)
  intro i j
  rw [pair_gram (by omega : i.val ≤ 1) (by omega : j.val ≤ 1)]
  simp [Fin.ext_iff]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem two_cost (hq : 2 ≤ q) (hz : z^2 = (↑(s*t:ℝ):ℂ)) (ht : 0 < t) (w : Space (q+1)) :
    Cut.penalty (projective B o (pair z)) q w = Split.testEnergy q t (ann q) s w := by
  have he := basis_ok B o hq (Sphere.project B o ∘ pair z)
  rw [(rows B o (by omega : 1 ≤ q) hz ht).penalty hq he,Fin.sum_univ_two,
    row_lower,row_lower]
  rfl

theorem device_form (hq : 2 ≤ q) (a : Fin 2 → X) (w : Space (q+1)) :
    ‖(device B o hq hq a).D 1 w‖^2 = inner ℝ w (interaction q w) :=
  (Cut.bulk B o (basis B o q hq a) hq w).trans (Source.expectation w).symm

theorem pin_match (hq : 2 ≤ q) (ht : 0 < t) (s : ℝ) :
    Nonempty (Split.Match μ (compression B o q hq) (RowSpace q (q+1))
      (interaction q) q t (ann q) s) := by
  obtain ⟨z,hz⟩ := square_root (s*t)
  let a := Sphere.project B o ∘ pair z
  refine ⟨⟨a,device B o hq hq a,device_form B o hq a,zero_iff,fun w ↦ ?_⟩⟩
  have he := exact_energy B o hq hq a w
  rw [Lift.jetEnergy,device_form,energyAt,
    show inner ℝ w (interaction q w) = _ from Source.expectation w] at he
  exact (add_left_cancel he).trans (two_cost B o hq hz ht w)

end Laughlin.Occupied.Polar
