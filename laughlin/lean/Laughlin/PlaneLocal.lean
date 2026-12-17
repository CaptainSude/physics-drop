import Laughlin.PlaneLiquid

/-! # Local readouts insensitive to all remote holes -/
noncomputable section
namespace Laughlin.Plane
open MeasureTheory Real Finset Filter
open scoped Topology

variable {A B C e b u a g h r s d t x y : ℝ} {i j k l m n N : ℕ} {P : Precision}

open scoped ComplexConjugate
variable {z w v u₀ u₁ : ℂ} {μ : Measure ℂ} {X : List ℂ}

variable {A J K : Fin m → ℂ} {o : ℂ}


variable {F : Probe m} {k' n' : ℕ}

variable {c : ℝ} {G : Fluid m}

namespace Windows
variable (W : Windows G a b c i) (hj : i ≤ j) (hn : level j ≤ n)
  (hA : Inside b n A) (hz : ‖z‖ ≤ rim b n)

include W hj

theorem central : Steps a b (128*c) j (G.point 0) := by
  have he := W.slow.room hj
  exact W.near j hj 0 (by rw [norm_zero]; positivity)

theorem small (p : ℕ) (hp : p ≤ 128) :
    (zoom (128*c) j).e 2 ≤ (zoom c j).e p :=
  ((zoom (128*c) j).weaker (by decide : 1 ≤ 2)).trans
    ((W.slow.slow hj).trans_le ((zoom c j).weaker hp))

include hn hA hz

theorem move (hK : Inside b n' K) (h₁ : level j ≤ n') (hw : ‖w‖ ≤ rim b n')
    (he : ∀ l, A l-z = K l-w ∨
      (length a j ≤ dist (A l) z ∧ length a j ≤ dist (K l) w)) :
    |G.ρ n A z - G.ρ n' K w| ≤ (zoom c j).e 128 := by
  have hh := (W.central hj).compare W.fast hj hn (hA.view hz) h₁ (hK.view hw)
    (fun l ↦ by simpa only [chart,dist_eq_norm] using he l)
  simpa only [Fluid.point,from_chart,zero_point,W.slow.slow hj] using hh

theorem recenter :
    |G.ρ n A z - G.ρ (level j) (cropped (length a j) (chart z A)) 0| ≤ (zoom c j).e 128 := by
  have hh := (W.central hj).reduce W.fast hj hn (hA.view hz)
  simpa only [Fluid.point,origin,from_chart,to_origin,zero_point] using
    hh.trans (W.small hj 128 le_rfl)

theorem second (hw : dist w z ≤ length a j/4) :
    |G.ρ n A w - G.ρ (level j) (cropped (length a j) (chart z A)) (w-z)| ≤
      (zoom c j).e 128 := by
  rw [dist_eq_norm] at hw
  have hh := (W.near j hj _ hw).reduce W.fast hj hn (hA.view hz)
  simpa only [Fluid.point,origin,from_chart,to_origin,direct,from_zero] using
    hh.trans (W.small hj 128 le_rfl)

theorem both (hw : dist w z ≤ length a j/4) :
    |G.pair n A z w - G.pair (level j) (cropped (length a j) (chart z A)) 0 (w-z)| ≤
      (zoom c j).e 128 := by
  rw [dist_eq_norm] at hw
  have hh := (W.pair j hj _ hw).reduce W.fast hj hn (hA.view hz)
  simpa only [Fluid.joint,origin,from_chart,to_origin,direct,from_zero] using
    hh.trans (W.small hj 128 le_rfl)

end Windows
end Laughlin.Plane

