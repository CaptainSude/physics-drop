import Laughlin.MonopoleCoordinates

/-! # Exact synthesis of the joint polynomial inside the magnetic ground band -/
noncomputable section
namespace Laughlin.Occupied.Mobile
open Chart Finset MeasureTheory Filter Tracer
open Transport.Orbital
open scoped ComplexConjugate Topology
variable {n m k q : ℕ}
open Globe
variable {A : Fin m → Point}
variable {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ}
  (R : Sphere.Angle ν)
local notation "B" => round.axes R
local notation "D" => round.regular R

def bathTable (n m : ℕ) : Table n m := fun j ↦
  volumeFactor n (node j) • Ω B Globe.pole n m (patch R (node j))

def trial (n m : ℕ) : SectionSpace n m := synth (bathTable R n m)

theorem trial_free (n m) : trial R n m ∈ band n m 0 := synth_mem _

variable [IsProbabilityMeasure ν]

theorem accurate (hn : 2 ≤ flux n m) (j : Nodes n m) (x : Config n) :
    coefficient (flux n m) n * read x (bathTable R n m j) = wave (node j) x := by
  let a := patch R (node j)
  have he : Section B Globe.pole a (Ω B Globe.pole n m a) :=
    exact B Globe.pole (every Globe.pole D hn a)
  rw [bathTable,map_smul,smul_eq_mul,read_apply,← mul_assoc,mul_comm (coefficient _ _)]
  exact chart_rule B Globe.pole (p := node j) rfl _ he x

theorem matched (hn : 2 ≤ flux n m) :
    ∀ᵐ a ∂configMeasure law m, trial R n m a = Ω B Globe.pole n m a := by
  filter_upwards [on_sphere R (bathTable R n m),recovery D Globe.pole m] with a ha hp
  apply separates Globe.pole D hn
  funext x
  apply mul_left_cancel₀ (factor_ne (q := flux n m) (n := n) (coords D Globe.pole a))
  have he : Section B Globe.pole a (Ω B Globe.pole n m a) :=
    exact B Globe.pole (every Globe.pole D hn a)
  rw [trial,ha,chart_rule B Globe.pole hp _ he,expansion]
  simp_rw [accurate R hn]
  exact reconstruct (wave_lowest x) _

end Laughlin.Occupied.Mobile
