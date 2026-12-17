import Laughlin.MonopoleChart

/-! # Holomorphic representatives of all free zero modes -/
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

def expansion (V : Table n m) (p : Config m) (x : Config n) :=
  ∑ j, table j p * (coefficient (flux n m) n * read x (V j))

theorem expansion_low (V : Table n m) : Lowest (expansion V) := by
  intro x
  exact degree.sum univ (fun j p ↦ table j p * (coefficient (flux n m) n * read x (V j)))
    (fun j ↦ (table_degree j).mul _)

theorem expanded (V : Table n m) (p : Config m) (x : Config n) :
    factorAt (flux n m) n p * read x (polynomial V (spins (patch R p))) = expansion V p x := by
  have h : factorAt (flux n m) n p = coefficient (flux n m) n * volumeFactor n p := mul_comm _ _
  rw [h,mul_assoc,← smul_eq_mul (volumeFactor n p),← map_smul,table_form,map_sum,mul_sum]
  exact sum_congr rfl fun j _ ↦ by rw [map_smul,smul_eq_mul,mul_left_comm]

theorem on_sphere (V : Table n m) :
    ∀ᵐ a ∂configMeasure law m, ∀ x,
      factorAt (flux n m) n (coords D Globe.pole a) * Cut.chart _ n (synth V a).val x =
        expansion V (coords D Globe.pole a) x := by
  filter_upwards [representative (polynomial V),recovery D Globe.pole m] with a ha hp
  intro x
  change synth V a = _ at ha
  change patch R (coords D Globe.pole a) = a at hp
  rw [ha,← read_apply,← expanded R,hp]

theorem holomorphic {x : SectionSpace n m} (hx : x ∈ band n m 0) :
    LowestSection Globe.pole D n m x := by
  rw [band_eq] at hx
  obtain ⟨V,rfl⟩ := hx
  exact ⟨_,expansion_low V,on_sphere R V⟩

end Laughlin.Occupied.Mobile
