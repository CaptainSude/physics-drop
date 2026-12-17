import Laughlin.CapEdge

/-! # The product metric and the volume of its balls -/
noncomputable section
namespace Laughlin.Weighted
open MeasureTheory Real Finset Function
open Tracer Motion

variable {X : Type*} {d : X → X → ℝ} {m : ℕ} [NeZero m]

def ρ (d : X → X → ℝ) (m : ℕ) [NeZero m] (x y : Config X m) :=
  univ.sup' univ_nonempty fun i ↦ d (x i) (y i)

theorem rho_le {x y : Config X m} {r} : ρ d m x y ≤ r ↔ Nearby d r x y := by
  exact ⟨fun h i ↦ (le_sup' (s := univ) (fun j ↦ d (x j) (y j)) (mem_univ i)).trans h,
    fun h ↦ sup'_le _ _ fun i _ ↦ h i⟩

variable [MeasurableSpace X] {μ : Measure X} (G : SphereArea μ d)
include G

theorem rho_sym (x y : Config X m) : ρ d m x y = ρ d m y x := by
  have he : (fun i ↦ d (x i) (y i)) = fun i ↦ d (y i) (x i) := funext fun _ ↦ G.symm _ _
  unfold ρ; rw [he]

theorem rho_nn (x y : Config X m) : 0 ≤ ρ d m x y :=
  ((G.area (x 0)).nn (y 0)).trans (rho_le.mp le_rfl 0)

theorem rho_unit (x y : Config X m) : ρ d m x y ≤ 1 := rho_le.mpr fun _ ↦ G.unit _ _

theorem rho_meas (m : ℕ) [NeZero m] : Measurable (uncurry (ρ d m)) := by
  let f := fun i (p : Config X m × Config X m) ↦ d (p.1 i) (p.2 i)
  have hp (i) : Measurable (fun p : Config X m × Config X m ↦ (p.1 i,p.2 i)) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)
  have hm : ∀ i ∈ univ, Measurable (f i) := fun i _ ↦ G.meas.comp (hp i)
  have he : uncurry (ρ d m) = univ.sup' univ_nonempty f := by
    ext p; rw [Finset.sup'_apply]; rfl
  rw [he]; exact Finset.measurable_sup' univ_nonempty hm

theorem rho_meas_left (y : Config X m) : Measurable (ρ d m y) :=
  (rho_meas G m).comp (measurable_const.prodMk measurable_id)

theorem rho_ball (y : Config X m) (r : ℝ) : MeasurableSet {x | ρ d m y x ≤ r} :=
  measurableSet_le (rho_meas_left G y) measurable_const

theorem rho_volume [IsFiniteMeasure μ] (y : Config X m) {r} (hr : 0 < r) :
    (configMeasure μ m).real {x | ρ d m y x ≤ r} ≤ r^(2*m) := by
  have he : {x | ρ d m y x ≤ r} = Set.univ.pi (fun i ↦ cap d (y i) r) := by
    ext x
    rw [Set.mem_setOf_eq,rho_le]
    exact ⟨fun h i _ ↦ h i,fun h i ↦ h i (Set.mem_univ i)⟩
  rw [he,Measure.real_def,configMeasure,Measure.pi_pi,ENNReal.toReal_prod,pow_mul]
  refine le_trans (b := ∏ _i : Fin m, r^2) ?_ ?_
  · exact prod_le_prod (fun _ _ ↦ ENNReal.toReal_nonneg) (fun i _ ↦ cap_bound G (y i) hr)
  simp

end Laughlin.Weighted

