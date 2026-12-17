import Laughlin.DualPole
import Laughlin.DualContact

/-! # A local decomposition with both modes at the same point -/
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

variable (k : ℕ)

def terms : X ⊕ Fin 2 → Op (Space (k+2+1)) :=
  Sum.elim (system B o k).pair (fun j ↦ pinMode (k+2) j.val)

theorem measurable : StronglyMeasurable (terms B o k) := by
  letI : MeasurableSpace (Op (Space (k+2+1))) := borel _
  letI : BorelSpace (Op (Space (k+2+1))) := ⟨rfl⟩
  exact ((system B o k).pair_meas.measurable.sumElim
    (measurable_of_finite (fun j : Fin 2 ↦ pinMode (k+2) j.val))).stronglyMeasurable

theorem locality (y) : Word (operator B o (k+2))
    (fun i ↦ i.point = atSite (fun _ : Fin 2 ↦ o) y) (terms B o k y) := by
  cases y with
  | inl x => exact (system B o k).local_term (fun _ : Fin 2 ↦ o) (.inl x)
  | inr i =>
    change Word (operator B o (k+2)) (fun j : Label X ↦ j.point = o) (pinMode _ i.val)
    fin_cases i
    · change Word (operator B o (k+2)) (fun j : Label X ↦ j.point = o) (letter (k+2) true 0 1 * letter (k+2) false 0 1)
      rw [← at_pole B o,← at_pole B o]
      exact Word.two (i:=atPoint true false o) (j:=atPoint false false o) rfl rfl
    change Word (operator B o (k+2)) (fun j : Label X ↦ j.point = o) (letter (k+2) true 1 1 * letter (k+2) false 1 1)
    rw [← on_pole B o _ (by omega),← on_pole B o _ (by omega)]
    exact Word.two (i:=atPoint true true o) (j:=atPoint false true o) rfl rfl

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem local_expansion : double (k+2) =
    Transport.multiplicity k • (∫ x, terms B o k (.inl x) ∂μ) + (1:ℝ) • ∑ j, terms B o k (.inr j) := by
  have he : (system B o k).interaction = interaction (k+2) :=
    ContinuousLinearMap.ext (Lab.bulk_eq (B := B) o k)
  rw [one_smul,Fin.sum_univ_two,double,add_assoc (interaction _),← he]
  rfl

end Laughlin.Occupied.Polar
