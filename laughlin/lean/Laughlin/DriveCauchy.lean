import Laughlin.DriveGenerator

/-! # A unique final state from the rescaled evolution equation -/
noncomputable section
namespace Laughlin.Droplet.Drive
open MeasureTheory Filter Real Set
open scoped Topology RealInnerProductSpace ComplexConjugate NNReal
attribute [local instance] InnerProductSpace.complexToReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {H : ℝ → E →L[ℂ] E} {w v u : ℝ → E} {T L M b ε a t z : ℝ}

theorem solve [CompleteSpace E] (hp : 0 < T) (hx : ‖w 0‖ = 1)
    (hh : ∀ t x y, ⟪x,H t y⟫ = ⟪H t x,y⟫)
    (hl : 0 ≤ L)
    (h : ∀ a t x y, |⟪x,H a y⟫ - ⟪x,H t y⟫| ≤ L * |t-a| * ‖x‖ * ‖y‖) :
    ∃ u, Solution H w u T := by
  have hc := continuous_generator hl h T
  obtain ⟨u,hu,hd⟩ := Dynamics.Unitary.solve (anti hh T) hc hx
  obtain ⟨v,hv,hc',hd'⟩ := extend hc hd
  exact ⟨v,hp,hv.trans hu,hc',hd'⟩

theorem unique (hh : ∀ t x y, ⟪x,H t y⟫ = ⟪H t x,y⟫) (hu : Solution H w u T)
    (hv : Solution H w v T) (ht : t ∈ Icc (0:ℝ) 1) : u t = v t :=
  Dynamics.Unitary.unique (anti hh T) hu.ode hv.ode (hu.init.trans hv.init.symm) ht

end Laughlin.Droplet.Drive
