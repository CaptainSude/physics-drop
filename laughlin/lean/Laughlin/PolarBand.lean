import Laughlin.PolarCertificate
import Laughlin.Droplet

/-! # Constructing each polar droplet together with its reading map -/
noncomputable section
namespace Laughlin.Occupied.Polar
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
open Chart Transport
variable {x y : Space n} {w : Space (q+1)} {r L : ℕ}
open MeasureTheory
variable {α : Type} [Fintype α] [Zero α]
  {H : Space (q+1) → ℝ} {F : Submodule ℝ (Space (q+1))}
  {S : Resolution α H F} {U : Flow S} {μ : Measure ℂ}

structure Center (U : Flow S) (μ : Measure ℂ) (m : ℕ) : Prop where
  model : PolynomialModel q
  moment : Rim.Moments μ q
  radial : Rim.Radial μ
  field : U.J = Occupied.J _
  base : F = kernelAt q m

namespace Center
variable [IsProbabilityMeasure μ] (A : Center U μ m)

def band (hq : flux n m ≤ q) : Rim.Band U μ q m n where
  space := sector _ n
  eval := evaluation _ n
  faithful := A.model.faithful n
  imaginary x hx := by
    rw [A.field]
    exact ⟨Cut.charge hx _,fun z ↦ evaluated_scale _ _ _⟩
  hilbert _ hx := metric A.moment A.radial hx
  constraints _ hx := by
    rw [A.base]
    exact A.model.space (by unfold flux at hq; omega) hx
  symmetry u hu hd := by
    rw [A.base]
    exact A.model.angular hu hd _
  w := (A.model.normalized hq).choose
  norm := (A.model.normalized hq).choose_spec.choose_spec.2.1
  mem := (A.model.normalized hq).choose_spec.choose_spec.1
  R := (A.model.normalized hq).choose_spec.choose
  pos := (A.model.normalized hq).choose_spec.choose_spec.2.2.1
  section_eq := (A.model.normalized hq).choose_spec.choose_spec.2.2.2

theorem preserve (h : flux n m ≤ q) (i : Fin (q+1)) :
    Rim.Invariant (A.band h) ((put i).restrictScalars ℝ * (erase i).restrictScalars ℝ) := by
  intro w hw hd
  obtain ⟨hn,hf⟩ := occupied (show w ∈ sector _ n from hw) (A.model.pure hw hd) i
  exact ⟨hn,fixed_pure hf _⟩

theorem action (h : flux (n+1) m ≤ q) (h' : flux n m ≤ q) (i : Fin (q+1)) :
    Rim.Action (A.band h) (A.band h') ((erase i).restrictScalars ℝ) i.val where
  maps _ hx := erase_sector hx _
  formula _ _ _ _ hh := removal i hh

end Center
end Laughlin.Occupied.Polar
