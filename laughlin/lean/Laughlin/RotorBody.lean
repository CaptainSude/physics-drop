import Laughlin.RotorFields
import Laughlin.Body

/-! # Constructing the rotational input for screening -/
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

def Representation.action (T : Representation P B a Q) (hB : Full B)
    (hF : ∀ x, Nonempty (Frame P B x)) : Action P B a Q where
  Y := T.Y
  initial := T.initial
  smooth := T.smooth
  bulk := T.bulk
  single _ _ _ hc := T.single hc
  pair _ _ _ _ _ hc hd := T.pair hc hd
  inverse := Q.back hB a
  start := Q.start hB a
  back := Q.carries_back hB a
  tangent x := ((hF x).some.lift Q hB a).some

/-- Standard spin basis about every point, and the unpinned unitary
representation. In particular there is no assumption here on the
speed, locality or differentiability of the moving pin. -/
structure Model (P : Apparatus E α β I μ d A n K) (B : Axes μ d R) : Prop where
  full : Full B
  basis : ∀ x, Nonempty (Frame P B x)
  rotate : ∀ a (t : ℝ) (Q : Rotor t), Nonempty (Representation P B a Q)

theorem Model.covariant (M : Model P B) : Covariant P B :=
  fun a t Q ↦ ⟨(M.rotate a t Q).some.action M.full M.basis⟩

theorem Model.body {S : Apparatus E α β I μ d A (n+2) K}
    (M : Model S B) (h : Evaluation S) : Body S B :=
  ⟨M.full,M.covariant,h⟩

end Laughlin.Transport.Column
