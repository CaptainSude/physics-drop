import Laughlin.PrintLab

/-! # Polynomial comparison at common flux for all sufficiently large spheres -/
noncomputable section
namespace Laughlin.Occupied.Print
open Finset Real Chart
open Transport Transport.Orbital Sphere MeasureTheory
open scoped ComplexConjugate InnerProductSpace
variable {n q k N : ℕ} {X Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} {d : X → X → ℝ} {R : Angle ν}
  {B : Axes μ d R} (o : X) (D : Regular B)
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
open Cut Polar Filter
include o D in
theorem laboratories (G : BulkGap) :
    ∃ C K r, ∀ᶠ N in atTop, ∃ W : Split.Lab N C K r, Projects W := by
  obtain ⟨r,_,H⟩ := Cut.bundles o D G 2
  refine ⟨common 2,Vacancy.constant,r,?_⟩
  filter_upwards [H,eventually_ge_atTop (G.threshold+3)] with N hN hn
  let k := spinIndex N 2
  have he : k+2 = flux N 2 := flux_value (by unfold flux; omega)
  have ha : Transport.Range N k := flux_range (by omega : 3 ≤ N) (by omega : 2 ≤ N+3)
  have A : Center (coherent B o k).U (Rim.orbitalMeasure R (k+2)) 2 :=
    ⟨polynomial o D,Rim.orbital_moments R _,Rim.orbital_radial R _,rfl,rfl⟩
  have hf : Fields (orbitals (B := B) o k ha) B o N := ⟨rfl,rfl,fun _ _ ↦ rfl⟩
  obtain ⟨P,hP⟩ := assemble_stack A hf he
  have ht := (coherent B o k).interaction B.area ha zero_le_one le_rfl
  refine laboratory he (by omega) hN ?_ ht (Rim.orbital_radial R _) P
    (sectors A hP he (contact (by omega) _)) hP ?_
  · intro x y
    change √N*d x y = √N*d y x
    rw [B.area.symm x y]
  intro n hu S hS
  exact select hS (fun _ ↦ realize o D (by unfold flux at he; omega))

include o D in
theorem pool (G : BulkGap) :
    ∃ P : Droplet.Pool, ∀ n, 1 ≤ n → ∀ S : Droplet.Core n,
      (∀ A ∈ S.sheets, Alternating A.eval) → Droplet.Visible P S := by
  obtain ⟨C,K,r,H⟩ := laboratories o D G
  have L : ∀ᶠ N in atTop, Nonempty (Split.Lab N C K r) := H.mono fun _ h ↦
    ⟨h.choose⟩
  refine ⟨⟨C,K,r,L⟩,fun n hn S hS ↦ ⟨hn,?_⟩⟩
  filter_upwards [H,eventually_ge_atTop n] with N h hu
  obtain ⟨W,hW⟩ := h
  exact ⟨hu,W,hW L n hn hu S hS⟩

end Laughlin.Occupied.Print
