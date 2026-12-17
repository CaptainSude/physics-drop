import Laughlin.Device
import Laughlin.Transition
import Laughlin.Levels

/-!
# The microscopic model for all sufficiently large electron numbers

Data at finitely many initial indices do not affect the conclusions.
The constants K,r are independent of the system size and of the test
state. No derivative bounds or uniform spectral statements for the
coupled system are among the hypotheses.
-/
noncomputable section
namespace Laughlin.Motion
open Sphere Transport MeasureTheory Tracer Tracer.Plasma Forms Filter Real
open scoped Topology

variable {X L : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} [IsProbabilityMeasure μ] {d : X → X → ℝ}
  {ν : Measure Θ} [IsProbabilityMeasure ν] {R : Angle ν} {B : Axes μ d R}
  [NormedAddCommGroup L] [InnerProductSpace ℝ L]
  {n : ℕ} {A : Calculus μ d (n+1) L} {g : ℕ → ℝ}

structure Matter (B : Axes μ d R) (A : Calculus μ d (n+1) L) (g : ℕ → ℝ) where
  systems : Systems B (n+1)
  K : ℝ
  r : ℝ
  H : ℕ → Type
  V : ℕ → Type
  [normed : ∀ N, NormedAddCommGroup (H N)]
  [inner : ∀ N, InnerProductSpace ℝ (H N)]
  [fiber : ∀ N, NormedAddCommGroup (V N)]
  [electrons : ∀ N, InnerProductSpace ℂ (V N)]
  [real : ∀ N, NormedSpace ℝ (V N)]
  [tower : ∀ N, IsScalarTower ℝ ℂ (V N)]
  P : ∀ N, Form (H N) (Config X (n+1) → V N)
  J : ∀ N, Identification L (H N)
  read : ∀ N, H N → Config X (n+1) → V N
  model : ∀ᶠ N in atTop, ∃ D : Device B A N K r (g N) (P N) (J N),
    D.coordinates.read = read N

attribute [local instance] Matter.normed Matter.inner Matter.fiber Matter.electrons
  Matter.real Matter.tower

def later {N : ℕ → ℕ} (F : Family μ d N (n+1)) (j : ℕ) :
    Family μ d (fun k ↦ N (k+j)) (n+1) where
  ref := F.ref
  L k := F.L (k+j)
  start _ := F.start _
  grows := F.grows.comp (tendsto_add_atTop_nat j)
  b := F.b
  R := F.R
  scales := F.scales
  Q := F.Q
  system k := F.system (k+j)

namespace Matter
variable (D : Matter B A g) (hg : ∀ᶠ N in atTop, 0 < g N)
def labels (N : ℕ) := Config X (n+1) → D.V N
def ground (N) (x : D.H N) := (D.P N).R x = x ∧ ‖x‖ = 1
def density (x : ∀ N, D.H N) (N) (a) := ‖D.read N (x N) a‖^2

include hg
theorem prepared :
    ∃ (j : ℕ) (F : Family μ d (fun k ↦ k+j) (n+1)),
      ∀ k, 0 < g (k+j) ∧
      A.AtSize (H := fun i ↦ D.H (i+j)) (α := fun i ↦ D.labels (i+j))
        F k D.K D.r (g (k+j)) (D.P (k+j)) (D.J (k+j)) := by
  obtain ⟨j,⟨F⟩⟩ := D.systems.family
  obtain ⟨l,h⟩ := eventually_atTop.mp (hg.and D.model)
  let Q : Family μ d (fun k ↦ k+(l+j)) (n+1) := by
    simp only [← Nat.add_assoc]
    exact later F l
  refine ⟨l+j,Q,fun k ↦ ?_⟩
  obtain ⟨hp,C,_⟩ := h (k+(l+j)) (by omega)
  have ht := C.splitAt (k := k) Q
  exact ⟨hp,ht.pure,ht.decompose⟩

set_option maxHeartbeats 850000 in
theorem observed :
    ∀ᶠ N in atTop, ∀ x : D.H N, D.ground N x → ∀ᵐ a ∂configMeasure μ (n+1),
      ‖D.read N x a‖^2 = normalized (configMeasure μ (n+1)) (Z μ d N) a := by
  obtain ⟨j,⟨F⟩⟩ := D.systems.family
  filter_upwards [D.model,hg,eventually_ge_atTop j] with N h hp hN
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hN
  obtain ⟨C,hC⟩ := h
  intro x hx
  rw [← hC]
  exact C.distribution (k := k) F hp hx.1 hx.2

end Matter
end Laughlin.Motion
