import Laughlin.SmallOrbit

/-! # Uniform bounds on both derivatives of the moving Hamiltonian -/
noncomputable section
namespace Laughlin.Spin
open Chart Transport Finset Braid Real
variable {q n : ℕ} {p s t ω : ℝ} {z : ℂ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {T : Fields q E} {O : ℂ → Op E}

theorem contraction.tight_rates (h : contraction T) (hw : |ω| ≤ 8)
    (hq : q * prob z ≤ s) :
    TwoRates (fun t ↦ T (centered q z ω t)) (8*√s) (accelCost s) := by
  have he : deriv (fun t ↦ T (centered q z ω t)) = fun t ↦ T (tangent q z ω t) :=
    funext fun t ↦ (field_deriv T z ω t).deriv
  refine ⟨fun t ↦ (field_deriv T z ω t).differentiableAt,?_,?_,?_⟩
  · rw [he]; exact fun t ↦ (field_second T z ω t).differentiableAt
  · rw [he]; exact fun t ↦ le_of_sq_le_sq ((h _).trans (first_local hq hw t)) (by positivity)
  intro t
  rw [he,(field_second T z ω t).deriv]
  exact le_of_sq_le_sq ((h _).trans (second_local hq hw t)) (by unfold accelCost; positivity)

def fieldCost (s : ℝ) := 2*accelCost s + 2*(8*√s)^2

theorem field_nn (s) : 0 ≤ fieldCost s := by unfold fieldCost accelCost; positivity

namespace TensorFields
variable (G : TensorFields q O)
include G

theorem tight_rates (hw : |ω| ≤ 8) (hq : q * prob z ≤ s) :
    TwoRates (fun t ↦ O (orbit z ω t)) (2*(8*√s)) (fieldCost s) := by
  have he t : O (orbit z ω t) =
      G.b (centered q z ω t) * G.c (centered q z ω t) := by
    rw [show centered q z ω t = _ from funext (remove_phase z ω t)]
    exact G.occupation _ _ (by rw [norm_pow,phase_norm,one_pow])
  simp_rw [he]
  exact (G.up.tight_rates hw hq).mul (G.down.tight_rates hw hq)
    (fun t ↦ G.up.value z t ω) (fun t ↦ G.down.value z t ω)

def Small (q : ℕ) (s : ℝ) (p : ℝ → Config 2) :=
  ∀ i, (∃ (u : ℂ) (ω : ℝ), |ω| ≤ 8 ∧ q * prob u ≤ s ∧ ∀ t, p t i = orbit u ω t)
    ∨ (∃ u, ∀ t, p t i = u)

def M (s : ℝ) := 2*(2*(8*√s))
def L (s : ℝ) := 2*fieldCost s

theorem two_local {p : ℝ → Config 2} (m : Small q s p) (H : Op E) :
    TwoRates (fun t ↦ H+∑ i, O (p t i)) (M s) (L s) := by
  have hr i : TwoRates (fun t ↦ O (p t i)) (2*(8*√s)) (fieldCost s) := by
    rcases m i with ⟨u,ω,hw,hq,he⟩|⟨u,he⟩
    · simp_rw [he]; exact G.tight_rates hw hq
    simp_rw [he]
    refine ⟨fun t ↦ differentiableAt_const _,?_,?_,?_⟩
    · simp
    · intro t; simp
    intro t; simpa using field_nn s
  simp only [Fin.sum_univ_two]
  exact (hr 0).plus (hr 1) H

theorem moving {p : ℝ → Config 2} (m : Small q s p) {A : Dynamics.Motion E} (H : Op E)
    (he : ∀ t, A.H t = H+∑ i, O (p t i)) (t) :
    ‖A.dH t‖ ≤ M s ∧ ‖A.ddH t‖ ≤ L s := by
  have hh := G.two_local m H
  rw [← funext he] at hh
  have hd : deriv A.H = A.dH := funext fun u ↦ (A.d₁ u).deriv
  rw [← (A.d₂ t).deriv,← hd]
  exact ⟨hh.speed t, hh.accel t⟩

end TensorFields
end Laughlin.Spin
