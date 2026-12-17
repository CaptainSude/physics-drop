import Laughlin.PluralAllowed

/-! # Affine and normalized spinors give identical multiplicity conditions -/
noncomputable section
namespace Laughlin.Occupied.Cut
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
open Transport.Orbital Sphere MeasureTheory
variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} {d : X → X → ℝ} {R : Angle ν}
  {x y : X}
variable (B : Axes μ d R) (o : X)
open Chart
variable {p : Config m} {P : Columns (q+1)}

def projective (B : Axes μ d R) (o : X) (p : Config m) := rays B o (Sphere.project B o ∘ p)

theorem site_val (z) : site z = Transport.Orbital.change e₀ e₁ z := by
  funext b
  cases b <;> simp [Transport.Orbital.change,site,Turn.pair,e₀,e₁]

theorem site_allowed (u : Fin (q+1) → ℂ) (p : Config m) :
    Allowed (sites p) u ↔ Allowed (projective B o p) u := by
  let t i := (normFactor (p i):ℂ)
  have ht (i) : t i ≠ 0 := Complex.ofReal_ne_zero.mpr (Stereo.positive _).ne'
  have he : sites p = fun i ↦ t i • projective B o p i := by
    funext i
    rw [sites,site_val,scale_ray B o]
    rfl
  rw [he]
  exact rescale _ _ ht

theorem site_excluded (v : Fin (q+1) → ℂ) (p : Config m) :
    Excluded (sites p) v ↔ Excluded (projective B o p) v := by
  simp only [Excluded,site_allowed B o]

theorem site_zero (p : Config m) (q) :
    zero (sites p) q = zero (projective B o p) q := by
  ext w
  change w ∈ Z q ∧ (∀ v, Excluded (sites p) v → lower v w = 0) ↔
    w ∈ Z q ∧ (∀ v, Excluded (projective B o p) v → lower v w = 0)
  simp only [site_excluded B o]

theorem site_poly (p : Config m) (q) :
    polynomials (sites p) q = polynomials (projective B o p) q := by
  ext w
  change (∀ v, Excluded (sites p) v → probeAt w v = 0) ↔
    (∀ v, Excluded (projective B o p) v → probeAt w v = 0)
  simp only [site_excluded B o]

theorem affine_basis (hm : m ≤ q) (p : Config m) :
    Adapted (sites p) (basis B o q hm (Sphere.project B o ∘ p)) :=
  fun i ↦ (site_allowed B o _ _).mpr (basis_ok B o _ _ i)

end Laughlin.Occupied.Cut
