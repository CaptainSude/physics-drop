import Laughlin.PluralRead
import Laughlin.ExcessFlux

/-! # The full ideal of zero modes with excess flux -/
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
variable [IsProbabilityMeasure μ]

include o D₀ in
theorem extra (hm : m ≤ k+2) (hw : w ∈ Cut.zero (sites p) (k+2)) :
    Extra p (k+2) (Cut.chart _ n w) := by
  let L := encoding B o k
  let C := north D₀ o
  let E := exterior B o k
  let V := vacuum (k+2+1)
  have hf : linearPhase (system B o k).J V := fun _ ↦ rfl
  have hh : w ∈ (system B o k).null := null_of_rows B o _ w hw.1
  cases n with
  | zero => exact fun _ i ↦ Fin.elim0 i
  | succ n =>
    intro x i
    obtain ⟨D,hj,hd⟩ := place_one (E.swap C) (E.col_complex C) x i
    obtain ⟨T,ht,he⟩ := L.polynomial C w (hf.after hj)
    have h (t) : Cut.chart _ (n+1) w (Function.update x i t) = T.eval t := by
      rw [affine_read o D₀,Orbital.evaluate,hd]
      exact he t
    refine ⟨T,ht,?_,?_,h⟩
    · intro j hj'
      cases n with
      | zero => exact False.elim (hj' (Fin.ext (by omega)))
      | succ n =>
        obtain ⟨U,hu⟩ := place_two (E.swap C) (E.col_complex C) x hj'
        apply E.cubic C (oriented B o k) hh (V.comp U)
        intro t
        rw [← h,affine_read o D₀,Orbital.evaluate,hu]
        rfl
    refine divisible_slice (affine_basis B o hm p) hw.2 (hf.after hj) ?_
    intro t
    rw [← h,affine_read o D₀,Orbital.evaluate,hd,ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.comp_apply]
    change V (D ((encoding B o k).col (north D₀ o) t w)) = _
    rw [← affine_annihilate]
    rfl

end Laughlin.Occupied.Polar
