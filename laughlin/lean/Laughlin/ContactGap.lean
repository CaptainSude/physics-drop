import Laughlin.PinControl

/-! # From the common jet gap to radial control in every sector -/
noncomputable section
namespace Laughlin.Split
open Rim
open Transport MeasureTheory Real Chart Finset
open scoped RealInnerProductSpace

variable {E α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α]
  {H : E → ℝ} {F : Submodule ℝ E} {S : Resolution α H F}
  {U : Flow S} {μ : Measure ℂ} {n m q j : ℕ}

variable {k i l : ℕ} {s t : ℝ} {D : Band U μ q 2 n} {B M : Op E}
  {b c : ℕ → Op E} {x : ℕ → E}
variable {L R : ℝ} {W : Submodule ℝ E}

/-- The Hamiltonian at coincidence is the bulk Hamiltonian with
orbital occupations zero and one added. The last two fields specify
its zero space and its energy form. -/
structure Contact (S : Resolution α H F) (B : Op E)
    (q : ℕ) (t : ℝ) (b c : ℕ → Op E) : Prop where
  free : hamiltonian S = B + b 0*c 0 + b 1*c 1
  atZero : F = kernel B q t c 0
  energy : ∀ x, H x = form B q t c 0 x

theorem Contact.band (J : Contact S B q t b c)
    (hL : 0 < L) (h : Gap B q t c L) : S.band (L^2)⁻¹ := by
  apply S.gap (by positivity)
  intro x
  rw [J.energy,J.atZero]
  exact h 0 x

theorem Stability.control (D' : Stability B M q t c L)
    (J : Contact S B q t b c) (A : Angular D M) (P : Particle D.space W B q c)
    (R) : RadialControl D.space (kernel B q t c) M (motionCost L R) R where
  self := A.self
  nn := by have := D'.pos; unfold motionCost; positivity
  start _ hv hf := A.nonpos hv (J.atZero.symm ▸ hf)
  number s _ _ hx := P.number t s hx
  slide _ hs _ hu _ hx := D'.slide hs hu hx
  turn _ hs _ hx := D'.turn hs hx

theorem Components.in_kernel (P : Components D B t x) (h : Tests D c) (s) :
    state n x s ∈ kernel B q t c s :=
  membership.mpr ⟨P.zero s,P.test h s (by decide : 0 ≤ 1),P.test h s le_rfl⟩

theorem Components.ceiling (P : Components D B t x) (h : Tests D c)
    (D' : Stability B M q t c L) (J : Contact S B q t b c)
    (A : Angular D M) (P' : Particle D.space W B q c) (hs : 0 ≤ s) :
    ‖state n x s‖^2 ≤ exp (3*(motionCost L s)^2*s) :=
  P.upper A (D'.control J A P' s) (fun u _ ↦ P.in_kernel h u) ⟨hs,le_rfl⟩

end Laughlin.Split
