import Laughlin.VacantRotate

/-! # The estimate at the spin origin suffices for the uniform pin inequality -/
noncomputable section
namespace Laughlin.Transport.Orbital
open MeasureTheory Sphere Finset Real
open scoped ComplexConjugate Topology
variable {k q : ℕ} {z w : ℂ}
  {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ] {μ : Measure X}
  {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν} {B : Axes μ d R} {a x y : X}
open scoped RealInnerProductSpace
variable {E α I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α] {H : E → ℝ} {F : Submodule ℝ E}
  {S : Resolution α H F} {U : Flow S} {A D : Op E}
variable {m n : ℕ} {p : Fin m → X} {K : ℝ} {T : Fields E B a k}
open Tracer
namespace Vacancy
variable (T : Fields E B a k) (L : Encoding T (k+2)) (G : Bulk T α)
  {u w : E}

include G in
theorem spread {t : ℝ} {Q : Rotor t} (Y : Rotation T a Q) (s : ℝ)
    (hx : Q.carries B a s a x) (u : E) :
    defect (T.null ⊓ LinearMap.ker (T.down x).toLinearMap) u ≤
      defect (T.null ⊓ LinearMap.ker (T.down a).toLinearMap) (Y.Y s u) := by
  let F := T.null ⊓ LinearMap.ker (T.down a).toLinearMap
  let w := (Y.Y s).symm (F.starProjection (Y.Y s u))
  have hw : Y.Y s w ∈ F := by rw [show w = _ from rfl,(Y.Y s).apply_symm_apply]; exact F.starProjection_apply_mem _
  have h₁ := (same_null T Y s w).mp hw.1
  have h₂ : T.down a (Y.Y s w) = 0 := hw.2
  have h₃ : T.down x w = 0 := by
    rw [← norm_eq_zero,← norm_pin T G Y s hx w,h₂,norm_zero]
  apply (defect_le (F := T.null ⊓ LinearMap.ker (T.down x).toLinearMap) (w:=w) ⟨h₁,h₃⟩ u).trans
  rw [← (Y.Y s).norm_map (u-w),map_sub,show Y.Y s w = _ from (Y.Y s).apply_symm_apply _]
  exact le_rfl

variable [IsProbabilityMeasure μ]
include G L in
theorem from_origin (P : Rows T a)
    (rotate : ∀ Q : Rotor 0, Nonempty (Rotation T a Q)) : Single T constant where
  one_le := positive
  single x u hu := by
    obtain ⟨Q,s,hx⟩ := meridian_to B a x
    obtain ⟨Y⟩ := rotate Q
    refine (spread T G Y s hx u).trans ?_
    rw [← norm_pin T G Y s hx]
    exact estimate T L G P ((same_null T Y s u).mpr hu)

end Vacancy
end Laughlin.Transport.Orbital
