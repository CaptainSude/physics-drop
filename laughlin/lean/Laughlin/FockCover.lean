import Laughlin.FockChart

/-! # One chart containing every pin and both measurement points -/
noncomputable section
namespace Laughlin.Transport.Orbital
open MeasureTheory Sphere Finset Real
open scoped ComplexConjugate Topology
variable {k q : ℕ} {z w : ℂ}
  {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ] {μ : Measure X}
  {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν} {B : Axes μ d R} {a x y : X}
open Chart
variable {C : Affine μ d} {u v : Pair}
open Filter Tracer
open scoped Topology
variable [IsProbabilityMeasure μ] {o : X} {n m : ℕ}

omit [IsProbabilityMeasure μ] in
theorem injection (G : SphereArea μ d) (C : Affine μ d) : Function.Injective C.point := by
  intro z w he
  have hh := C.distance w z
  rw [he,G.self] at hh
  simpa [sub_eq_zero] using hh

theorem cover (D : Regular B) (a : X) (p : Fin m → X) (x y : X) :
    ∃ (C : Affine μ d) (_ : Columns B a C) (b : Config m) (s t : ℂ),
      C.point ∘ b = p ∧ C.point s = x ∧ C.point t = y := by
  have hg : ∀ᵐ o ∂μ, ∀ i, d (p i) o < 1 := ae_all_iff.mpr fun i ↦ off_pole B (p i)
  obtain ⟨o,hp,hx,hy⟩ := (hg.and ((off_pole B x).and (off_pole B y))).exists
  let C := chart D o
  have he (u : X) (h : d u o < 1) : C.point (C.coord u) = u :=
    projective D o u (by rwa [B.area.symm])
  have hc : Pointed B C := ⟨o,orientation D o⟩
  exact ⟨C,(columns a hc).some,C.coord ∘ p,C.coord x,C.coord y,
    funext (fun i ↦ he _ (hp i)),he _ hx,he _ hy⟩

end Laughlin.Transport.Orbital
