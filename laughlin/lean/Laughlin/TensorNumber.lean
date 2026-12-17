import Laughlin.TensorSystem

/-! # Pair observables in the original number sector -/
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
variable {m : ℕ} {p : Fin m → X} {r : ℝ}
namespace Fields
variable (T : Fields E B a k)

variable {V : Submodule ℝ E}

omit [FiniteDimensional ℝ E] in
theorem conjugate (x : X) (u v : E) :
    ⟪T.down x u,v⟫ = ⟪u,T.up x v⟫ := T.adj (atPoint false false x) u v

omit [FiniteDimensional ℝ E] in
theorem number (hJ : ∀ u ∈ V, T.J u ∈ V)
    (h : ∀ x y u, u ∈ V → T.up x (T.down y u) ∈ V) (x y : X) (u : E) (hu : u ∈ V) :
    T.up x (T.up y (T.down y (T.down x u))) ∈ V := by
  let z := Label.car B a k (atPoint true false y) (atPoint false false y)
  have he : T.up y (T.down y (T.down x u)) + T.down y (T.up y (T.down x u)) =
      z.re • T.down x u + z.im • T.J (T.down x u) :=
    congrArg (fun M : Op E ↦ M (T.down x u)) (T.car _ _)
  have hi : T.up x (T.J (T.down x u)) = T.J (T.up x (T.down x u)) :=
    congrArg (fun M : Op E ↦ M (T.down x u)) (T.complex (atPoint true false x)).symm
  rw [eq_sub_of_add_eq he,map_sub,map_add,map_smul,map_smul,hi]
  exact V.sub_mem (V.add_mem (V.smul_mem _ (h x x _ hu)) (V.smul_mem _ (hJ _ (h x x _ hu))))
    (h x y _ (h y x _ hu))

omit [FiniteDimensional ℝ E] in
theorem adjoint (x : X) (u v : E) :
    ⟪u,T.pin x v⟫ = ⟪T.down x u,T.down x v⟫ :=
  (T.conjugate x u (T.down x v)).symm

omit [FiniteDimensional ℝ E] in
theorem pin_form (x : X) (u : E) : ⟪u,T.pin x u⟫ = ‖T.down x u‖^2 := by
  rw [T.adjoint,real_inner_self_eq_norm_sq]

end Fields
end Laughlin.Transport.Orbital
