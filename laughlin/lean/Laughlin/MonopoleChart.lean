import Laughlin.MonopoleFree

/-! # Spherical interpolation and the laboratory spinor gauge -/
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

def patch (p : Config m) := Sphere.project B Globe.pole ∘ p

include R in
theorem pole_spin (x : Point) : ray B Globe.pole x = x.val :=
  (in_chart Globe.pole x).symm.trans (congrArg Subtype.val (Globe.at_pole x))

include R in
theorem mark_frame (a : Fin m → Point) : Cut.rays B Globe.pole a = spins a :=
  funext fun i ↦ pole_spin R (a i)

theorem lifted (p : Config m) (i : Fin m) :
    (Sphere.normFactor (p i):ℂ) • spins (patch R p) i = Cut.site (p i) := by
  rw [← mark_frame R,Cut.site_val,scale_ray B Globe.pole]
  rfl

def volumeFactor (n : ℕ) (p : Config m) :=
  (∏ i, (Sphere.normFactor (p i) : ℂ))^n

theorem amplify (p : Config m) (j : Nodes n m) (v : Bath n m) :
    volumeFactor n p • primary j v (spins (patch R p)) = table j p • v := by
  rw [primary_apply,smul_smul,volumeFactor,← prod_pow,← prod_mul_distrib]
  refine congrArg (· • v) (prod_congr rfl fun i _ ↦ ?_)
  rw [← base_scale,lifted,base_site]

theorem table_form (V : Table n m) (p : Config m) :
    volumeFactor n p • polynomial V (spins (patch R p)) = ∑ j, table j p • V j := by
  change volumeFactor n p • (∑ j, primary j (V j)) (spins (patch R p)) = _
  rw [ContinuousMap.sum_apply,smul_sum]
  exact sum_congr rfl fun j _ ↦ amplify R p j (V j)

def read (y : Config n) : Bath n m →ₗ[ℂ] ℂ :=
  (Cut.sampleAt (flux n m) (Cut.sites y)).toLinearMap.comp (carrier _ _).subtype

theorem read_apply (y : Config n) (v : Bath n m) :
    read y v = Cut.chart (flux n m) n v.val y := Cut.affine_sample y v.val

end Laughlin.Occupied.Mobile
