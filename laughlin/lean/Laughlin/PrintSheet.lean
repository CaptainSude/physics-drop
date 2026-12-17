import Laughlin.PrintComplete

/-! # Every admissible planar polynomial is a vector in the correct sector -/
noncomputable section
namespace Laughlin.Occupied.Print
open Finset Real Chart
open Transport Transport.Orbital Sphere MeasureTheory
open scoped ComplexConjugate InnerProductSpace
variable {n q k N : ℕ} {X Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} {d : X → X → ℝ} {R : Angle ν}
  {B : Axes μ d R} (o : X) (D : Regular B)
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

open Cut
set_option maxHeartbeats 500000 in
include o D in
theorem realize (hn : n ≤ k+2+1) {A : Droplet.Sheet n}
    (h : Alternating A.eval) (hf : A.fits (k+2)) :
    ∃ x : Space (k+2+1), Reads (k+2) x A.rows id A.coeff := by
  let W := vac B o k n
  obtain ⟨u,hu,hnz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (exists_sector hn)
  have hi := W.create_vacuum (oriented B o k) hu hnz
  let p (z : Config n) := A.eval ((√(k+2:ℕ):ℂ) • z)
  have hp : Alternating p := fun z i j hij ↦ h ((√(k+2:ℕ):ℂ) • z) i j hij
  have hc : Fits (k+2) A.rows id := fun _ hi j ↦ hf _ hi j
  have hx := generate (W.readings (oriented B o k) (exterior B o k) (north D o))
    (W.start (oriented B o k) (exterior B o k) _ hi)
    (W.raise D (oriented B o k) (exterior B o k)) (a := A.coeff) hp hc (fun z ↦ by simp only [p,Droplet.Sheet.eval,power,id_eq])
  obtain ⟨w,hw,_,he⟩ := hx
  refine ⟨Polar.count n • w,(sector _ _).smul_mem _ ((mem_sector w n).mpr hw),hc,fun z ↦ ?_⟩
  rw [Polar.evaluation,LinearMap.smul_apply,map_smul,
    inv_smul_smul₀ (Polar.count_pos n).ne']
  exact (Cut.affine_read o D w z).trans (he z)

theorem select {S : Droplet.Core n} (H : ∀ A ∈ S.sheets, Alternating A.eval)
    (L : ∀ A : Droplet.Sheet n, Alternating A.eval → A.fits q →
      ∃ x : Space (q+1), Reads q x A.rows id A.coeff) :
    ∃ v : Droplet.Sheet n → Space (q+1), ∀ A ∈ S.sheets, A.fits q →
      Reads q (v A) A.rows id A.coeff := by
  classical
  have he (A : Droplet.Sheet n) : ∃ x : Space (q+1), A ∈ S.sheets → A.fits q →
      Reads q x A.rows id A.coeff := by
    by_cases h : A ∈ S.sheets ∧ A.fits q
    · obtain ⟨x,hx⟩ := L A (H A h.1) h.2
      exact ⟨x,fun _ _ ↦ hx⟩
    exact ⟨0,fun hm hf ↦ (h ⟨hm,hf⟩).elim⟩
  exact Classical.axiomOfChoice he

end Laughlin.Occupied.Print
