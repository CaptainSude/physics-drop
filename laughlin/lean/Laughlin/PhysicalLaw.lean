import Laughlin.MobileLimit

/-!
# Ground-state size transition for the full Hamiltonian

All densities in the limits are obtained by reading the actual state.
Only positivity of the eventual coupling is needed for these laws.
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

attribute [local instance] Matter.normed Matter.inner Matter.fiber Matter.electrons
  Matter.real Matter.tower

namespace Matter
variable (D : Matter B A g)
variable (hg : ∀ᶠ N in atTop, 0 < g N) {x : ∀ N, D.H N}
  (hx : ∀ᶠ N in atTop, D.ground N (x N))

local notation "σ" => configMeasure μ (n+1)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
include hx in
theorem unit_mass : ∀ᶠ N in atTop, (∫ a, D.density x N a ∂σ) = 1 := by
  filter_upwards [hx,D.model] with N hN h
  obtain ⟨C,hC⟩ := h
  rw [show D.density x N = fun a ↦ ‖C.coordinates.read (x N) a‖^2 by rw [hC]; rfl,
    ← C.coordinates.length,hN.2,one_pow]

include hg hx

theorem probabilities : ∀ᶠ N in atTop, ∀ E,
    probability σ (D.density x N) E = probability σ (Z μ d N) E := by
  filter_upwards [D.unit_mass hx,D.observed hg,hx] with N hu h hN
  intro E
  rw [probability,hu,div_one]
  refine (integral_congr_ae (ae_restrict_of_ae (h _ hN))).trans ?_
  exact integral_div _ _

theorem diffuse (hm : n+1 < 6) :
    Integrable (fun x ↦ weight (matrix d x)) σ ∧
    0 < (∫ x, weight (matrix d x) ∂σ) ∧
    Tendsto (fun N ↦ ∫ a, |D.density x N a -
      normalized σ (fun y ↦ weight (matrix d y)) a| ∂σ) atTop (𝓝 0) := by
  obtain ⟨hi,hp,h⟩ := D.systems.diffuse hm
  refine ⟨hi,hp,h.congr' ?_⟩
  filter_upwards [D.observed hg,hx] with N ha hN
  apply integral_congr_ae
  filter_upwards [ha _ hN] with y hy
  simp only [density,hy]

theorem concentrated (hm : 6 < n+1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      (∀ M : ℝ, 1 ≤ M →
        probability σ (D.density x N) {a | M/√N < size d a} ≤ C * M^((2:ℝ)-↑(n+1)/3)) ∧
      (∀ b : ℝ, 0 < b → b ≤ 1 →
        probability σ (D.density x N) {a | size d a < b/√N} ≤ C * b^(2*n)) := by
  obtain ⟨C,hC,h⟩ := D.systems.concentrated hm
  refine ⟨C,hC,?_⟩
  filter_upwards [D.probabilities hg hx,h] with N he hN
  simp only [he]
  exact hN

end Matter

theorem Matter.critical {A : Calculus μ d 6 L}
    (D : Matter (n := 5) B A g) (hg : ∀ᶠ N in atTop, 0 < g N) {x : ∀ N, D.H N}
    (hx : ∀ᶠ N in atTop, D.ground N (x N))
    {Y : Type*} [MeasurableSpace Y] {σ : Measure Y} [IsProbabilityMeasure σ]
    {e : Y → Y → ℝ} {a b : Y} {C : ℝ}
    (atlas : Six.Atlas μ d σ e a b C) (rigid : RigidSphere μ d) :
    CriticalLaw μ d (fun N : ℕ ↦ log (N:ℝ)/2) (D.density x) := by
  have h := D.systems.transition atlas rigid
  have he := D.probabilities hg hx
  exact ⟨fun z ↦ (h.uniform z).congr' (he.mono fun _ e ↦ (e _).symm),
    fun ε hε ↦ (h.collapse ε hε).congr' (he.mono fun _ e ↦ (e _).symm),
    fun M ↦ (h.escape M).congr' (he.mono fun _ e ↦ (e _).symm)⟩

end Laughlin.Motion
