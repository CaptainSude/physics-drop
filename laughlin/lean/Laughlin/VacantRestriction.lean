import Laughlin.VacantEnergy

/-! # Compression to the unoccupied sector needs only the ordinary row formula -/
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
open Deletion Jets

/-- The remaining q orbitals in an adapted basis at x are the ordinary
occupation space at flux q−1. The first equality is the restricted
Hamiltonian at flux q. The inequality is the unpinned gap at q−1. -/
structure Rows (T : Fields E B a k) (x : X) where
  F : Fock (k+2) (LinearMap.ker (T.down x).toLinearMap)
  form : ∀ v, ‖F.col (cg (k+2)) v‖^2 = T.energy v
  adjacent : Lower (F.col (old (k+2))) 5

namespace Rows
variable (P : Rows T x)
include G P

theorem project (u : E) :
    ∃ w : E, w ∈ T.null ⊓ LinearMap.ker (T.down x).toLinearMap ∧
      ‖empty T x u - w‖^2 ≤ compressed^2 * T.energy (empty T x u) := by
  let v : LinearMap.ker (T.down x).toLinearMap := ⟨empty T x u,kill T x u⟩
  let D := P.F.col (cg (k+2))
  let w := (LinearMap.ker D).starProjection v
  have hz : D w = 0 := (LinearMap.ker D).starProjection_apply_mem v
  have he : T.energy w = 0 := by rw [← P.form]; exact by change ‖D w‖^2 = 0; rw [hz]; simp
  have hd : defect T.null w = 0 := sq_eq_zero_iff.mp
    (le_antisymm (by simpa only [he,mul_zero] using G.bound w) (sq_nonneg _))
  have hh := Submodule.starProjection_eq_self_iff.mp (sub_eq_zero.mp (norm_eq_zero.mp hd)).symm
  refine ⟨w,⟨hh,w.property⟩,?_⟩
  have hl := pow_le_pow_left₀ (show 0 ≤ defect (LinearMap.ker D) v from norm_nonneg _)
    (P.F.gap P.adjacent v) 2
  rw [mul_pow,P.form] at hl
  exact hl

end Rows
end Vacancy
end Laughlin.Transport.Orbital
