import Laughlin.RotorLift
import Laughlin.Born

/-! # The action on occupations follows from the action on the field -/
noncomputable section
namespace Laughlin.Transport.Column
open MeasureTheory Sphere Real Filter
open scoped ComplexConjugate Topology RealInnerProductSpace
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {d : X → X → ℝ} {m n : ℕ}
   {E α β I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
   [FiniteDimensional ℝ E] [Fintype α] [Zero α] [Fintype β] [Zero β]
   {A : Fin m → X} {K : ℝ}
variable {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {u t : ℝ} {a x : X} {Q : Rotor t} {P : Apparatus E α β I μ d A n K}

/-- A unitary spinor rotation in the Fock representation. Only the
transformation law of a single annihilator is needed, up to phase. -/
structure Representation (P : Apparatus E α β I μ d A n K) (B : Axes μ d R)
    (a : X) {t : ℝ} (Q : Rotor t) where
  Y : ℝ → (E ≃ₗᵢ[ℝ] E)
  initial : ∀ y, Y t y = y
  smooth : ∀ y, DifferentiableAt ℝ (fun u ↦ Y u y) t
  bulk : ∀ u y, Y u (hamiltonian P.free y) = hamiltonian P.free (Y u y)
  orbital : ∀ u x z, Q.carries B a u x z → ∃ r, ∀ y,
    Y u (P.down z y) = P.total.U.R r (P.down x (Y u y))

theorem phase_down (P : Apparatus E α β I μ d A n K) (x : X) (r : ℝ) (y : E) :
    P.down x (P.total.U.R r y) = P.total.U.R r (P.down x y) := by
  have he : P.down x (P.total.U.J y) = P.total.U.J (P.down x y) :=
    congrArg (fun M : Op E ↦ M y) (P.total.complex (P.c x)).symm
  rw [P.total.U.apply_R,map_add,map_smul,map_smul,he,P.total.U.apply_R]

namespace Representation
variable (T : Representation P B a Q) {z x' z' : X}

theorem single (hc : Q.carries B a u x z) (y : E) :
    T.Y u (P.occupation z y) = P.occupation x (T.Y u y) := by
  obtain ⟨r,hr⟩ := T.orbital u x z hc
  apply ext_inner_left ℝ
  intro w
  obtain ⟨w,rfl⟩ := (T.Y u).surjective w
  rw [LinearIsometryEquiv.inner_map_map,P.occupation_form,P.occupation_form,
    ← (T.Y u).inner_map_map (P.down z w) (P.down z y),hr,hr,P.total.U.R_adj,
    P.total.U.R_group,neg_add_cancel,P.total.U.R_zero]

theorem pair (hc : Q.carries B a u x z) (hd : Q.carries B a u x' z') (y : E) :
    T.Y u (P.ordered z z' y) = P.ordered x x' (T.Y u y) := by
  obtain ⟨r,hr⟩ := T.orbital u x z hc
  obtain ⟨s,hs⟩ := T.orbital u x' z' hd
  have ht (y) : T.Y u (P.down z' (P.down z y)) =
      P.total.U.R (s+r) (P.down x' (P.down x (T.Y u y))) := by
    rw [hs,hr,phase_down,P.total.U.R_group]
  apply ext_inner_left ℝ
  intro w
  obtain ⟨w,rfl⟩ := (T.Y u).surjective w
  rw [LinearIsometryEquiv.inner_map_map,P.ordered_form,P.ordered_form,
    ← (T.Y u).inner_map_map (P.down z' (P.down z w)) (P.down z' (P.down z y)),
    ht,ht,P.total.U.R_adj,P.total.U.R_group,neg_add_cancel,P.total.U.R_zero]

end Representation
end Laughlin.Transport.Column
