import Laughlin.MobileSector

/-! # Choosing the chart and the phase for an arbitrary pin list -/
noncomputable section
namespace Laughlin.Occupied.Mobile
open Real Finset MeasureTheory Sphere Chart
open Transport.Orbital Cut
open scoped ComplexConjugate InnerProductSpace
variable {n q k m N : ℕ} {X Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} {d : X → X → ℝ} {R : Angle ν}
  {A : Fin m → X}
variable (B : Axes μ d R) (o : X)

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {B} (D : Regular B)

include D in
theorem frame (he : k+2 = flux n m)
    {w : Space (k+2+1)} (hw : w ∈ Cut.zero (rays B o A) (k+2))
    (hn : w ∈ sector _ n) (hu : ‖w‖ = 1) :
    ∃ T : Jets.NumberSector (Cut.zero (rays B o A) (k+2)) n m,
      T.space = sector _ n ∧ T.w = w ∧ T.iw = Complex.I • w := by
  obtain ⟨C,p,z,_,ht⟩ := finite_chart (spin B o A)
  obtain ⟨S,hs,_,hi,-⟩ := charge_sector o D he p
  have ht' : Moves C (rays B o A) (sites p) := fun i ↦ ⟨_,ht i⟩
  let L := C.Γ (k+2)
  have hm (x : Space (k+2+1)) (hx : x ∈ sector _ n) :
      L x ∈ sector _ n := ((C.power _).Y_sector x).mpr hx
  have hz (x) (hx : x ∈ Cut.zero (rays B o A) (k+2)) :
      L x ∈ Cut.zero (sites p) (k+2) := send_zero (by omega) ht' hx
  have ha := S.projection (u := L w) (by rw [hs]; exact hm _ hn)
  rw [Submodule.starProjection_eq_self_iff.mpr (hz _ hw),Jets.NumberSector.project,hi,
    complex_projection] at ha
  let c := inner ℂ S.w (L w)
  have hc : c ≠ 0 := by
    intro e
    change L w = c • S.w at ha
    rw [e,zero_smul] at ha
    exact one_ne_zero (hu.symm.trans ((L.norm_map w).symm.trans (by rw [ha,norm_zero])))
  refine transport S hs hi (c⁻¹ • L.toLinearEquiv.toLinearMap)
    (fun _ _ h ↦ L.injective (smul_right_injective _ (inv_ne_zero hc) h))
    (fun _ h ↦ Cut.charge (hm _ h) _) (fun _ h ↦ Cut.neutral (hz _ h) _) hw hn ?_ hu
  change c⁻¹ • L w = S.w
  exact (congrArg (c⁻¹ • ·) ha).trans (inv_smul_smul₀ hc _)

end Laughlin.Occupied.Mobile
