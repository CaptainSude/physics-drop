import Laughlin.BallLaw
import Laughlin.GlobeAxes

/-! # Unitary invariance from uniqueness of additive Haar measure -/
noncomputable section
namespace Laughlin.Occupied.Globe
open MeasureTheory Real Transport.Orbital Turn
open scoped ComplexConjugate
local notation "br" => Transport.Orbital.inner
variable {r t : ℝ} (A : Turn) {p : V} (x : Point)
open scoped ENNReal

def coords : V ≃ₗ[ℂ] Pair where
  toFun x := pair x.2 x.1
  invFun v := (v true,v false)
  left_inv _ := rfl
  right_inv v := by funext i; cases i <;> rfl
  map_add' _ _ := by funext i; cases i <;> rfl
  map_smul' _ _ := by funext i; cases i <;> rfl

def mapV : V ≃ₗ[ℂ] V :=
  (coords.trans (LinearEquiv.ofBijective A.f
    ⟨Function.LeftInverse.injective A.recover,A.onto⟩)).trans coords.symm

theorem coords_map (p : V) : coords (mapV A p) = A.f (coords p) :=
  coords.apply_symm_apply _

theorem coords_sq (p : V) : br (coords p) (coords p) = (size p:ℂ) := Turn.square (coords p)

theorem size_map (p : V) : size (mapV A p) = size p := by
  apply Complex.ofReal_injective
  rw [← coords_sq,← coords_sq,coords_map,A.metric]

theorem map_ball : mapV A ⁻¹' ball4 = ball4 := by
  ext p
  change size (mapV A p) ≤ 1 ↔ size p ≤ 1
  rw [size_map]

theorem map_meas : Measurable (mapV A) := (mapV A).toContinuousLinearEquiv.continuous.measurable

theorem map_volume : Measure.map (mapV A) vol = vol := by
  letI := Measure.MapLinearEquiv.isAddHaarMeasure vol (mapV A)
  have he := Measure.addHaarMeasure_unique (Measure.map (mapV A) vol) body
  have he' := Measure.addHaarMeasure_unique vol body
  change Measure.map (mapV A) vol =
    Measure.map (mapV A) vol ball4 • Measure.addHaarMeasure body at he
  rw [Measure.map_apply (map_meas _) measurable_ball4,map_ball] at he
  exact he.trans he'.symm

theorem map_uniform : MeasurePreserving (mapV A) uniform uniform := by
  refine ⟨map_meas _,?_⟩
  rw [uniform,Measure.map_smul]
  have he := Measure.restrict_map (μ := vol) (map_meas A) measurable_ball4
  rw [map_volume,map_ball] at he
  rw [← he]

end Laughlin.Occupied.Globe
