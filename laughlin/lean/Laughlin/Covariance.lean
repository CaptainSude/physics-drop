import Laughlin.Rotor

/-!
# Rotational covariance of the Fock representation

An element of U(2) acts on every symmetric power, and hence on the
exterior algebra. Occupation and ordered products are independent of
the phases of their orbitals. We use this rotation identity only for
curves of two by two unitary matrices based at the identity.
-/
noncomputable section
namespace Laughlin.Transport
open MeasureTheory Sphere Filter
open scoped Topology
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {d : X → X → ℝ} {m n : ℕ}
   {E α β I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
   [FiniteDimensional ℝ E] [Fintype α] [Zero α] [Fintype β] [Zero β]
   {A : Fin m → X} {K : ℝ}
variable {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {s : Scale} {r ℓ D : ℝ}

structure Action (P : Apparatus E α β I μ d A n K) (B : Axes μ d R) (a : X)
    {t : ℝ} (Q : Rotor t) where
  Y : ℝ → (E ≃ₗᵢ[ℝ] E)
  initial : ∀ y, Y t y = y
  smooth : ∀ y, DifferentiableAt ℝ (fun u ↦ Y u y) t
  bulk : ∀ u y, Y u (hamiltonian P.free y) = hamiltonian P.free (Y u y)
  single : ∀ u x z, Q.carries B a u x z → ∀ y,
    Y u (P.occupation z y) = P.occupation x (Y u y)
  pair : ∀ u x z x' z', Q.carries B a u x z → Q.carries B a u x' z' → ∀ y,
    Y u (P.ordered z z' y) = P.ordered x x' (Y u y)
  inverse : ℝ → X → X
  start : ∀ x, inverse t x = x
  back : ∀ u x, Q.carries B a u (inverse u x) x
  tangent : ∀ x, Lift P (fun u ↦ inverse u x) t (Q.speed B a x)

def Covariant (P : Apparatus E α β I μ d A n K) (B : Axes μ d R) :=
  ∀ a (t : ℝ) (Q : Rotor t), Nonempty (Action P B a Q)

namespace Action
variable {P : Apparatus E α β I μ d A n K} {t : ℝ} {Q : Rotor t} {a : X}
   (G : Action P B a Q)

def turn (o : ℝ → Spot X)
    (h : ∀ᶠ u in 𝓝 t, ∀ y, G.Y u (P.observe (o u) y) = P.observe (o t) (G.Y u y)) :
    Turn P o t where
  Y := G.Y
  initial := G.initial
  smooth := G.smooth
  bulk := Eventually.of_forall G.bulk
  frame := h
  pin i u := G.inverse u (A i)
  anchor i := G.start (A i)
  through := Eventually.of_forall fun u i ↦ G.single u _ _ (G.back u (A i))
  v i := Q.speed B a (A i)
  lift i := G.tangent (A i)

def one {z : ℝ → X} (hz : ∀ᶠ u in 𝓝 t, Q.carries B a u (z t) (z u)) :
    Turn P (fun u ↦ .one (z u)) t :=
  G.turn _ (by
    filter_upwards [hz] with u hu y
    simp only [Apparatus.observe,Apparatus.amount,Apparatus.product,
      ContinuousLinearMap.smul_apply,map_smul,G.single _ _ _ hu])

def two {x z : ℝ → X} (hx : ∀ᶠ u in 𝓝 t, Q.carries B a u (x t) (x u))
    (hz : ∀ᶠ u in 𝓝 t, Q.carries B a u (z t) (z u)) :
    Turn P (fun u ↦ .pair (x u) (z u)) t :=
  G.turn _ (by
    filter_upwards [hx,hz] with u hu hv y
    simp only [Apparatus.observe,Apparatus.amount,Apparatus.product,
      ContinuousLinearMap.smul_apply,map_smul,G.pair _ _ _ _ _ hu hv])

end Action
end Laughlin.Transport
