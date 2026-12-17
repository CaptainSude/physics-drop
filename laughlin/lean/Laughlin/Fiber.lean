import Laughlin.PeriodicFrame

/-!
# A common Hilbert space for state, observable and evolution

The sector's evaluation map can include a nonzero phase and a change
of units of the many-electron norm. The fixed chart readout belongs
to the same number sector throughout the experiment.
-/
noncomputable section
namespace Laughlin.Transport
open Chart MeasureTheory Sphere Tracer.Plasma Dynamics Finset
open scoped RealInnerProductSpace
variable {E X Θ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {C : Affine μ d}
  {K t ℓ r D : ℝ} {n : ℕ} {z v : ℝ → Config 2} {A : Motion E} {S : Section A.V A.J (n+2) 2}
  {H : Op E} {O : ℂ → Op E}

structure Fiber (B : Axes μ d R) (C : Affine μ d) (A : Motion E)
    (S : Section A.V A.J (n+2) 2) (H : Op E) (O : ℂ → Op E)
    (x : Config 2) (K t : ℝ) where
  α : Type
  β : Type
  I : Type
  [finA : Fintype α]
  [finB : Fintype β]
  [zeroA : Zero α]
  [zeroB : Zero β]
  P : Apparatus E α β I μ d (C.point ∘ x) (n+2) K
  body : Body P B
  free : hamiltonian P.free = H
  form : ∀ u, ⟪u,H u⟫ = P.M.H u
  pins : ∀ i, P.occupation (C.point (x i)) = O (x i)
  positions : P.sector.a = x
  sector : P.sector.space = A.V
  state : P.sector.w = A.w t
  imaginary : P.total.U.J = A.J
  convention : ∃ c : ℂ, ∀ u : A.V, ∀ y, P.sector.eval u y = c*S.read y u

attribute [local instance] Fiber.finA Fiber.finB Fiber.zeroA Fiber.zeroB

namespace Fiber
variable {x : Config 2} (Y : Fiber B C A S H O x K t)
  (he : A.H t = H + ∑ i, O (x i))

theorem identification : Y.P.sector.iw = A.J (A.w t) := by
  rw [Y.P.imaginary,Y.state,Y.imaginary]

theorem chart : ∃ c : ℂ, ∀ y, Y.P.sector.eval (S.framePoint x) y = c*wave x y := by
  obtain ⟨c,h⟩ := Y.convention
  refine ⟨(‖S.vector x‖⁻¹:ℝ)*c,fun y ↦ ?_⟩
  rw [Section.framePoint,map_smul,Pi.smul_apply,Section.vector,h,S.section_eq,Complex.real_smul]
  simp [mul_assoc]

include he

theorem ham : A.H t = hamiltonian Y.P.pinned := by
  rw [he,Y.P.resolve,Y.free]
  simp only [Function.comp_apply,Y.pins]

theorem energy (u) : ⟪u,A.H t u⟫ = Y.P.M.energy univ u := by
  rw [Y.ham he,Y.P.resolve,Y.free,ContinuousLinearMap.add_apply,inner_add_right,Y.form,
    ContinuousLinearMap.sum_apply,inner_sum,Electronic.energy]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Y.P.occupation_form,real_inner_self_eq_norm_sq,Apparatus.down,Y.P.cPin]
  rfl

include Y in
theorem positive (u) (hz : ⟪u,A.H t u⟫ = 0) : A.H t u = 0 := by
  rw [Y.energy he] at hz
  rw [Y.ham he,ham_apply]
  exact Y.P.pinned.generator_ground ((Y.P.M.energy_zero_iff _ _).mp hz)

end Fiber
end Laughlin.Transport
