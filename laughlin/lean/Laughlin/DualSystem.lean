import Laughlin.DualLocal
import Laughlin.DualSectors

/-! # Coherent interaction and an angular stack with a double pin -/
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
  (B : Axes μ d R) (o : X) {s : ℝ} {c z : ℂ}

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (k : ℕ)

def coherent : CoherentSystem (spectralData (by omega : 1 ≤ k+2)) (Label X) μ d
    (fun _ : Fin 2 ↦ o) k 1 where
  U := motion (by omega : 1 ≤ k+2)
  f := operator B o (k+2)
  center := Label.point
  complex := (system B o k).complex
  norm := (system B o k).bounded (motion (by omega : 1 ≤ k+2)) rfl
  scalar i j := ⟨_,_,(system B o k).car i j⟩
  spin := (system B o k).matrix (motion (by omega : 1 ≤ k+2)) rfl
  term := terms B o k
  measurable := measurable B o k
  localTerm := locality B o k
  resolution := (Diagonal.operator _ _ _).trans (local_expansion B o k)

variable {B} (D : Regular B) {N : ℕ}

def orbitals (G : Transport.Range N k) :=
  (coherent B o k).orbitals B.area G

include D in
theorem dual_stack (G : Transport.Range N k) (he : k+2 = flux N 2) :
    ∃ P : Rim.Stack (orbitals (B := B) o k G) o (Rim.orbitalMeasure R (k+2)) 2 N,
      Split.Sectors P (interaction (k+2)) ∧ Split.input P.modes = ann (k+2) := by
  have A : Center (coherent B o k).U (Rim.orbitalMeasure R (k+2)) 2 :=
    ⟨polynomial o D,Rim.orbital_moments R _,Rim.orbital_radial R _,rfl,rfl⟩
  have hf : Fields (orbitals (B := B) o k G) B o N := ⟨rfl,rfl,fun _ _ ↦ rfl⟩
  obtain ⟨P,hP⟩ := assemble_stack A hf he
  exact ⟨P,sectors A hP he (contact (by omega) _),hP.input⟩

end Laughlin.Occupied.Polar
