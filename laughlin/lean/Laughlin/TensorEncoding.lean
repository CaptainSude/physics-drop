import Laughlin.TensorCoordinates

/-! # The one-particle map from tensor coordinates into Fock space -/
noncomputable section
namespace Laughlin.Transport.Orbital
open MeasureTheory Sphere Finset Real
open scoped ComplexConjugate Topology
variable {k q : ℕ} {z w : ℂ}
  {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ] {μ : Measure X}
  {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν} {B : Axes μ d R} {a x y : X}
open scoped RealInnerProductSpace
variable {E α I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α] {H : E → ℝ} {F : Submodule ℝ E}
  {S : Resolution α H F} {U : Flow S} {A D : Op E}
variable {β : Type*} [Fintype β] [Zero β] {n m : ℕ} {p : Fin m → X} {K : ℝ}
variable {T : Fields E B a k} {s : ℂ} {e : Label X}

/-- The creation and annihilation maps on the full spin tensor space
are applied after orthogonal projection onto its symmetric part. -/
structure Encoding (T : Fields E B a k) (q : ℕ) where
  degree : k+2 = q
  b : Laughlin.Spin.Fields q E
  c : Laughlin.Spin.Fields q E
  proj : Block q → Block q
  orthogonal : ∀ v, Laughlin.Spin.lengthSq q (proj v) + Laughlin.Spin.lengthSq q (v-proj v) =
    Laughlin.Spin.lengthSq q v
  car : ∀ v u, ‖b v u‖^2 + ‖c v u‖^2 = Laughlin.Spin.lengthSq q (proj v) * ‖u‖^2
  adj : ∀ v u w, ⟪c v u,w⟫ = ⟪u,b v w⟫
  scale : ∀ (z : ℂ) v u, c (z • v) u = z.re • c v u + z.im • T.J (c v u)
  act : ∀ (i : Label X), i.create = false →
    c (i.phase • mode q (ray B a i.point) i.first) = T.f i

namespace Encoding
variable (L : Encoding T q)

omit [FiniteDimensional ℝ E] in
theorem create (i : Label X) (hi : i.create = true) :
    L.b (i.phase • mode q (ray B a i.point) i.first) = T.f i := by
  ext v
  apply ext_inner_left ℝ
  intro u
  rw [← L.adj]
  have hh := L.act i.star (by simp [Label.star,hi])
  have he : i.star.star = i := by simp [Label.star]
  change L.c (i.phase • mode q (ray B a i.point) i.first) = _ at hh
  rw [hh,T.adj,he]

omit [FiniteDimensional ℝ E] in
theorem down (x : X) : L.c (ground q (ray B a x)) = T.down x := by
  simpa only [mode,Bool.false_eq_true,↓reduceIte,atPoint,one_smul,Fields.down]
    using L.act (atPoint false false x) rfl

omit [FiniteDimensional ℝ E] in
theorem up (x : X) : L.b (ground q (ray B a x)) = T.up x := by
  simpa only [mode,Bool.false_eq_true,↓reduceIte,atPoint,one_smul,Fields.up]
    using L.create (atPoint true false x) rfl

omit [FiniteDimensional ℝ E] in
theorem combined (v : Block q) (u : E) :
    ‖L.b v u‖^2 + ‖L.c v u‖^2 ≤ Laughlin.Spin.lengthSq q v * ‖u‖^2 := by
  rw [L.car]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [← L.orthogonal v]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ sq_nonneg _)

end Encoding
end Laughlin.Transport.Orbital
